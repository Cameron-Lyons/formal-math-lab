"""Discover Lean 4 Lake packages, compute CI matrices, and run strict builds."""

from __future__ import annotations

import argparse
import json
import os
import posixpath
import signal
import subprocess
import sys
import tomllib
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from collections.abc import Iterable

REPO_ROOT = Path(__file__).resolve().parents[2]
PACKAGES_CONFIG_PATH = Path(__file__).resolve().with_name("packages.toml")
EXCLUDED_ROOT_DIRS: frozenset[str] = frozenset(
    {".git", ".lake", ".ruff_cache", ".venv"}
)
# Lake `[leanOptions]` values are Lean `-D` options, not Package/LeanLib fields.
# Commit 2c70aea had to move `precompileModules` out of `[leanOptions]` on
# height-14; keep an allowlist so that class of mistake fails CI immediately.
ALLOWED_LEAN_OPTIONS: frozenset[str] = frozenset({"warningAsError", "autoImplicit"})


def load_package_config(path: Path = PACKAGES_CONFIG_PATH) -> dict[str, Any]:
    """Load declarative CI package overrides from ``packages.toml``."""
    return tomllib.loads(path.read_text(encoding="utf-8"))


_CONFIG = load_package_config()
_PKG_OVERRIDES: dict[str, dict[str, Any]] = {
    str(k): dict(v)
    for k, v in _CONFIG.get("packages", {}).items()
    if isinstance(v, dict)
}

CANARY_PACKAGE: str = str(_CONFIG["canary"])
CONFIGURED_PACKAGES: frozenset[str] = frozenset(_PKG_OVERRIDES)
HEAVY_PACKAGES: frozenset[str] = frozenset(
    pkg for pkg, cfg in _PKG_OVERRIDES.items() if cfg.get("heavy") is True
)
EXTENDED_TIMEOUT_PACKAGES: frozenset[str] = frozenset(
    pkg for pkg, cfg in _PKG_OVERRIDES.items() if cfg.get("extended_timeout") is True
)
THIRD_PARTY_WARNING_PACKAGES: frozenset[str] = frozenset(
    pkg
    for pkg, cfg in _PKG_OVERRIDES.items()
    if cfg.get("third_party_warnings") is True
)
SEQUENTIAL_PREBUILD_TARGETS: dict[str, tuple[str, ...]] = {
    pkg: tuple(str(t) for t in cfg["prebuild_targets"])
    for pkg, cfg in _PKG_OVERRIDES.items()
    if cfg.get("prebuild_targets")
}
EXTRA_LEAN_CHECK_FILES: dict[str, tuple[str, ...]] = {
    pkg: tuple(str(f) for f in cfg["extra_check_files"])
    for pkg, cfg in _PKG_OVERRIDES.items()
    if cfg.get("extra_check_files")
}
FRESH_LEANCHECKER_ROOTS: dict[str, tuple[str, ...]] = {
    pkg: tuple(str(r) for r in cfg["fresh_leanchecker_roots"])
    for pkg, cfg in _PKG_OVERRIDES.items()
    if cfg.get("fresh_leanchecker_roots")
}
NON_LEAN_DIRS: dict[str, tuple[str, ...]] = {
    pkg: tuple(str(d).strip("/") for d in cfg["non_lean_dirs"])
    for pkg, cfg in _PKG_OVERRIDES.items()
    if cfg.get("non_lean_dirs")
}

CI_TRIGGER_PATHS: tuple[str, ...] = (
    ".github/actions/build-lean-package/",
    ".github/workflows/ci.yml",
    ".github/workflows/lean-full.yml",
    "scripts/ci/",
)
# Files inside a Lean package directory that cannot affect `lake build` or
# `leanchecker` outputs.
NON_LEAN_SUFFIXES: tuple[str, ...] = (
    ".md",
    ".pdf",
    ".py",
    ".c",
    ".cpp",
    ".h",
    ".hpp",
    ".sh",
    ".patch",
    ".gp",
    ".weights",
    ".tsv",
    ".gz",
)
NON_LEAN_FILENAMES: frozenset[str] = frozenset(
    {
        ".gitignore",
        "LICENSE",
        "LICENSE_SCOPE.txt",
        "CC-BY-4.0.txt",
        "SHA256SUMS",
    }
)
ZERO_SHA = "0" * 40


@dataclass(frozen=True, slots=True)
class LeanPackage:
    """Metadata for a single Lean 4 Lake package in the repository."""

    path: str
    toolchain: str
    uses_mathlib_cache: bool
    heavy: bool
    warning_as_error: bool
    local_deps: tuple[str, ...]
    default_targets: tuple[str, ...]
    prebuild_targets: tuple[str, ...]
    extra_check_files: tuple[str, ...]
    fresh_leanchecker_roots: tuple[str, ...]
    non_lean_dirs: tuple[str, ...]
    lib_roots: tuple[str, ...]


def _extract_lib_roots(lakefile_data: dict[str, object]) -> tuple[str, ...]:
    libs = lakefile_data.get("lean_lib", [])
    if not isinstance(libs, list):
        return ()
    roots: list[str] = []
    for lib in libs:
        if not isinstance(lib, dict):
            continue
        explicit_roots = lib.get("roots")
        if isinstance(explicit_roots, list) and explicit_roots:
            for item in explicit_roots:
                if isinstance(item, str) and item not in roots:
                    roots.append(item)
        else:
            name = lib.get("name")
            if isinstance(name, str) and name not in roots:
                roots.append(name)
    return tuple(roots)


def _extract_local_deps(
    pkg_rel: str, lakefile_data: dict[str, object]
) -> tuple[str, ...]:
    requires = lakefile_data.get("require", [])
    if not isinstance(requires, list):
        return ()
    deps: list[str] = []
    for req in requires:
        if not isinstance(req, dict):
            continue
        raw_path = req.get("path")
        if isinstance(raw_path, str):
            norm = posixpath.normpath(posixpath.join(pkg_rel, raw_path))
            if norm not in deps:
                deps.append(norm)
    return tuple(deps)


def _manifest_has_mathlib(manifest_path: Path) -> bool:
    if not manifest_path.is_file():
        return False
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages = data.get("packages", [])
    if not isinstance(packages, list):
        return False
    return any(
        isinstance(entry, dict) and entry.get("name") == "mathlib" for entry in packages
    )


def _load_package(repo_root: Path, pkg_rel: str) -> LeanPackage:
    pkg_dir = repo_root / pkg_rel
    toolchain = (pkg_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    lakefile_data = tomllib.loads(
        (pkg_dir / "lakefile.toml").read_text(encoding="utf-8")
    )
    raw_defaults = lakefile_data.get("defaultTargets", [])
    default_targets = (
        tuple(t for t in raw_defaults if isinstance(t, str))
        if isinstance(raw_defaults, list)
        else ()
    )
    lean_options = lakefile_data.get("leanOptions", {})
    warning_as_error = (
        isinstance(lean_options, dict) and lean_options.get("warningAsError") is True
    )
    return LeanPackage(
        path=pkg_rel,
        toolchain=toolchain,
        uses_mathlib_cache=_manifest_has_mathlib(pkg_dir / "lake-manifest.json"),
        heavy=pkg_rel in HEAVY_PACKAGES,
        warning_as_error=warning_as_error,
        local_deps=_extract_local_deps(pkg_rel, lakefile_data),
        default_targets=default_targets,
        prebuild_targets=SEQUENTIAL_PREBUILD_TARGETS.get(pkg_rel, ()),
        extra_check_files=EXTRA_LEAN_CHECK_FILES.get(pkg_rel, ()),
        fresh_leanchecker_roots=FRESH_LEANCHECKER_ROOTS.get(pkg_rel, ()),
        non_lean_dirs=NON_LEAN_DIRS.get(pkg_rel, ()),
        lib_roots=_extract_lib_roots(lakefile_data),
    )


def _tracked_package_dirs(repo_root: Path) -> list[str] | None:
    if not (repo_root / ".git").exists():
        return None
    res = subprocess.run(
        ["git", "ls-files", "-z"],
        cwd=repo_root,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        return None
    dir_files: dict[str, set[str]] = {}
    for rel in res.stdout.decode("utf-8").split("\0"):
        if not rel:
            continue
        parts = Path(rel).parts
        if len(parts) < 2:
            continue
        if any(part in EXCLUDED_ROOT_DIRS for part in parts[:-1]):
            continue
        name = parts[-1]
        if name in {"lean-toolchain", "lakefile.toml"}:
            parent = Path(*parts[:-1]).as_posix()
            dir_files.setdefault(parent, set()).add(name)
    return sorted(
        pkg_rel
        for pkg_rel, files in dir_files.items()
        if {"lean-toolchain", "lakefile.toml"} <= files
    )


def discover_packages(
    repo_root: Path = REPO_ROOT,
    *,
    tracked_only: bool = True,
) -> dict[str, LeanPackage]:
    """Discover all tracked Lean 4 Lake packages under ``repo_root``."""
    if tracked_only:
        tracked_dirs = _tracked_package_dirs(repo_root)
        if tracked_dirs is not None:
            return {
                pkg_rel: _load_package(repo_root, pkg_rel)
                for pkg_rel in tracked_dirs
                if (repo_root / pkg_rel / "lean-toolchain").is_file()
                and (repo_root / pkg_rel / "lakefile.toml").is_file()
            }

    packages: dict[str, LeanPackage] = {}
    for current, dirs, files in os.walk(repo_root):
        rel_dir = Path(current).relative_to(repo_root)
        dirs[:] = sorted(
            d
            for d in dirs
            if d not in EXCLUDED_ROOT_DIRS and d != ".lake" and d != "__pycache__"
        )
        if "lean-toolchain" not in files or "lakefile.toml" not in files:
            continue
        if rel_dir == Path():
            continue
        pkg_rel = rel_dir.as_posix()
        packages[pkg_rel] = _load_package(repo_root, pkg_rel)
    return dict(sorted(packages.items()))


def check_lean_option_keys(
    repo_root: Path = REPO_ROOT,
    packages: dict[str, LeanPackage] | None = None,
    *,
    allowed: frozenset[str] = ALLOWED_LEAN_OPTIONS,
) -> list[str]:
    """Reject Lake Package/LeanLib fields misplaced under ``[leanOptions]``.

    ``precompileModules``, ``srcDir``, and similar keys belong at package or
    ``[[lean_lib]]`` level. Under ``[leanOptions]`` Lake treats them as Lean
    ``-D`` flags, so the intended setting is silently ignored (see fix-up
    commit ``2c70aea`` for height-14).
    """
    pkgs = packages if packages is not None else discover_packages(repo_root)
    errors: list[str] = []
    for pkg_rel in sorted(pkgs):
        lakefile = repo_root / pkg_rel / "lakefile.toml"
        try:
            data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError:
            continue
        lean_opts = data.get("leanOptions", {})
        if not isinstance(lean_opts, dict):
            errors.append(
                f"{pkg_rel}/lakefile.toml: `[leanOptions]` must be a table of "
                f"Lean `-D` options (allowed: {', '.join(sorted(allowed))})"
            )
            continue
        allowed_list = ", ".join(sorted(allowed))
        errors.extend(
            f"{pkg_rel}/lakefile.toml: `{key}` is not a Lean option; "
            "move it out of `[leanOptions]` to the package root or "
            f"`[[lean_lib]]` (allowed leanOptions: {allowed_list})"
            for key in sorted(lean_opts)
            if key not in allowed
        )
    return errors


def _affects_lean_build(rel_path: str) -> bool:
    name = posixpath.basename(rel_path)
    if name in NON_LEAN_FILENAMES or name.startswith("LICENSE-"):
        return False
    return not name.endswith(NON_LEAN_SUFFIXES)


def _owner_package(file_path: str, package_paths: Iterable[str]) -> str | None:
    norm = file_path.strip().removeprefix("./")
    best: str | None = None
    for pkg in package_paths:
        if (norm == pkg or norm.startswith(f"{pkg}/")) and (
            best is None or len(pkg) > len(best)
        ):
            best = pkg
    return best


def affected_packages(
    packages: dict[str, LeanPackage],
    changed_files: Iterable[str],
) -> list[str]:
    """Return sorted packages affected by ``changed_files`` (including dependents)."""
    changed_list = [f.strip().removeprefix("./") for f in changed_files if f.strip()]
    direct: set[str] = set()
    for changed in changed_list:
        if not _affects_lean_build(changed):
            continue
        owner = _owner_package(changed, packages)
        if owner is not None:
            rel_in_pkg = changed[len(owner) + 1 :]
            if any(
                rel_in_pkg == d or rel_in_pkg.startswith(f"{d}/")
                for d in packages[owner].non_lean_dirs
            ):
                continue
            direct.add(owner)

    if not direct:
        ci_touched = any(
            any(
                changed == prefix or changed.startswith(prefix)
                for prefix in CI_TRIGGER_PATHS
            )
            for changed in changed_list
        )
        if ci_touched and CANARY_PACKAGE in packages:
            return [CANARY_PACKAGE]
        return []

    reverse_deps: dict[str, list[str]] = {pkg: [] for pkg in packages}
    for pkg_path, pkg in packages.items():
        for dep in pkg.local_deps:
            if dep in reverse_deps:
                reverse_deps[dep].append(pkg_path)

    selected: set[str] = set(direct)
    queue: deque[str] = deque(sorted(direct))
    while queue:
        current = queue.popleft()
        for dependent in reverse_deps.get(current, ()):
            if dependent not in selected:
                selected.add(dependent)
                queue.append(dependent)
    return sorted(selected)


def _git_rev_exists(repo_root: Path, rev: str) -> bool:
    res = subprocess.run(
        ["git", "rev-parse", "--verify", f"{rev}^{{object}}"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    return res.returncode == 0


def _git_fetch_revs(repo_root: Path, *revs: str) -> None:
    """Best-effort fetch of commit SHAs that force-pushes may have dropped from tips."""
    missing = [
        rev
        for rev in revs
        if rev and rev != ZERO_SHA and not _git_rev_exists(repo_root, rev)
    ]
    if not missing:
        return
    # Prefer a full fetch so merge-base / three-dot diffs still work when the
    # recovered commit shares history with HEAD. Fall back to a shallow fetch.
    for args in (
        ["git", "fetch", "--no-tags", "origin", *missing],
        ["git", "fetch", "--no-tags", "--depth=1", "origin", *missing],
    ):
        subprocess.run(
            args,
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        if all(_git_rev_exists(repo_root, rev) for rev in missing):
            return


def _git_diff_name_only(repo_root: Path, *args: str) -> list[str] | None:
    res = subprocess.run(
        ["git", "diff", "--name-only", *args],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0:
        return res.stdout.splitlines()
    return None


def git_changed_files(repo_root: Path, base: str, head: str) -> list[str]:
    """Return paths changed between ``base`` and ``head``.

    Push events set ``base`` to ``github.event.before``. After a force-push that
    SHA can be absent from the fetched branch tips, and a naive ``git diff``
    exits 128 and aborts Lean package detection. Recover by fetching the
    missing SHAs, then fall back to ``head~1`` when the old tip is gone.
    """
    if not base or base == ZERO_SHA:
        if _git_rev_exists(repo_root, f"{head}~1"):
            files = _git_diff_name_only(repo_root, f"{head}~1", head)
            if files is not None:
                return files
        res = subprocess.run(
            ["git", "diff-tree", "--no-commit-id", "--name-only", "-r", head],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            return res.stdout.splitlines()
        msg = f"unable to list changes for head `{head}`"
        raise RuntimeError(msg)

    files = _git_diff_name_only(repo_root, f"{base}...{head}")
    if files is not None:
        return files
    files = _git_diff_name_only(repo_root, base, head)
    if files is not None:
        return files

    _git_fetch_revs(repo_root, base, head)
    files = _git_diff_name_only(repo_root, f"{base}...{head}")
    if files is not None:
        return files
    files = _git_diff_name_only(repo_root, base, head)
    if files is not None:
        return files

    if _git_rev_exists(repo_root, f"{head}~1"):
        print(
            f"warning: git base `{base}` is unavailable after fetch; "
            f"falling back to `{head}~1`..`{head}`",
            file=sys.stderr,
            flush=True,
        )
        files = _git_diff_name_only(repo_root, f"{head}~1", head)
        if files is not None:
            return files

    msg = f"unable to diff base `{base}` against head `{head}`"
    raise RuntimeError(msg)


def build_matrix(
    packages: dict[str, LeanPackage],
    selected: Iterable[str],
) -> list[dict[str, object]]:
    """Build GitHub Actions matrix entries for the selected packages."""
    entries: list[dict[str, object]] = []
    for pkg_path in selected:
        if pkg_path not in packages:
            msg = f"Unknown Lean package: {pkg_path}"
            raise ValueError(msg)
        pkg = packages[pkg_path]
        timeout_minutes = (
            180 if pkg.heavy else 90 if pkg.path in EXTENDED_TIMEOUT_PACKAGES else 45
        )
        entries.append(
            {
                "pkg": pkg.path,
                "toolchain": pkg.toolchain,
                "mathlib": pkg.uses_mathlib_cache,
                "heavy": pkg.heavy,
                "timeout_minutes": timeout_minutes,
            }
        )
    return entries


def _run_cmd(cmd: list[str], cwd: Path) -> None:
    print(f"+ ({cwd}) {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=cwd, check=True)


def _is_sigsegv(returncode: int) -> bool:
    return returncode in (-signal.SIGSEGV, 128 + signal.SIGSEGV)


def _run_leanchecker(cwd: Path, lib_roots: tuple[str, ...]) -> None:
    # Cap Lean's worker threads so `leanchecker` does not load many Mathlib
    # environments simultaneously and exhaust runner RAM, and check each root
    # in its own process to avoid Lean 4.36's multi-module `freeRegions` crash.
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    for root in lib_roots:
        cmd = ["lake", "env", "leanchecker", root]
        print(f"+ ({cwd}) LEAN_NUM_THREADS=1 {' '.join(cmd)}", flush=True)
        res = subprocess.run(cmd, cwd=cwd, env=env, check=False)
        if res.returncode == 0:
            continue
        if not _is_sigsegv(res.returncode):
            raise subprocess.CalledProcessError(res.returncode, cmd)

        # A root with submodules can still hit Lean 4.36's multi-module
        # `env.freeRegions` SIGSEGV; fall back to `--fresh` kernel replay so
        # every reachable declaration is still strictly re-checked.
        print(
            f"leanchecker exited with SIGSEGV ({res.returncode}) on {root}; "
            "retrying with isolated --fresh kernel replay",
            flush=True,
        )
        fresh_cmd = ["lake", "env", "leanchecker", "--fresh", root]
        print(f"+ ({cwd}) LEAN_NUM_THREADS=1 {' '.join(fresh_cmd)}", flush=True)
        subprocess.run(fresh_cmd, cwd=cwd, env=env, check=True)


def run_build(
    repo_root: Path,
    pkg_path: str,
    *,
    run_leanchecker: bool = False,
) -> None:
    """Strictly build a Lean package with warnings treated as errors."""
    norm_pkg = posixpath.normpath(pkg_path.strip().removeprefix("./"))
    packages = discover_packages(repo_root)
    pkg = packages.get(norm_pkg)
    if pkg is None:
        candidate = repo_root / norm_pkg
        if (candidate / "lakefile.toml").is_file() and (
            candidate / "lean-toolchain"
        ).is_file():
            pkg = _load_package(repo_root, norm_pkg)
        else:
            msg = f"Unknown Lean package: {pkg_path}"
            raise SystemExit(msg)
    pkg_dir = repo_root / pkg.path

    if pkg.uses_mathlib_cache:
        _run_cmd(["lake", "exe", "cache", "get"], cwd=pkg_dir)

    if not pkg.warning_as_error:
        msg = f"{pkg.path}/lakefile.toml must set `[leanOptions] warningAsError = true`"
        raise SystemExit(msg)

    build_prefix = (
        ["lake", "build"]
        if pkg.path in THIRD_PARTY_WARNING_PACKAGES
        else ["lake", "--wfail", "build"]
    )

    for target in pkg.prebuild_targets:
        _run_cmd([*build_prefix, target], cwd=pkg_dir)

    _run_cmd(build_prefix, cwd=pkg_dir)

    for extra_file in pkg.extra_check_files:
        _run_cmd(
            ["lake", "env", "lean", "-DwarningAsError=true", extra_file], cwd=pkg_dir
        )

    if run_leanchecker and pkg.fresh_leanchecker_roots:
        for root in pkg.fresh_leanchecker_roots:
            _run_cmd(["lake", "env", "leanchecker", "--fresh", root], cwd=pkg_dir)
    elif run_leanchecker and not pkg.heavy and pkg.lib_roots:
        _run_leanchecker(pkg_dir, pkg.lib_roots)


def _write_github_outputs(path: Path, entries: list[dict[str, object]]) -> None:
    matrix_json = json.dumps({"include": entries}, separators=(",", ":"))
    has_packages = "true" if entries else "false"
    with path.open("a", encoding="utf-8") as handle:
        handle.write(f"matrix={matrix_json}\n")
        handle.write(f"has_packages={has_packages}\n")
        handle.write(f"count={len(entries)}\n")


def _parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    matrix_parser = subparsers.add_parser(
        "matrix", help="Compute a GitHub Actions matrix of Lean packages."
    )
    matrix_parser.add_argument(
        "--mode",
        choices=("changed", "standard", "heavy", "all"),
        required=True,
    )
    matrix_parser.add_argument("--base", default="")
    matrix_parser.add_argument("--head", default="HEAD")
    matrix_parser.add_argument(
        "--filter",
        default="",
        help="Optional comma-separated package paths overriding --mode selection.",
    )
    matrix_parser.add_argument("--github-output", type=Path, default=None)

    build_parser = subparsers.add_parser(
        "build", help="Strictly build one Lean package."
    )
    build_parser.add_argument("package", help="Relative path to the Lake package.")
    build_parser.add_argument(
        "--leanchecker",
        action="store_true",
        help="Run bundled `lake env leanchecker` on non-heavy package library roots.",
    )

    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint."""
    args = _parse_args(sys.argv[1:] if argv is None else argv)
    if args.command == "build":
        run_build(REPO_ROOT, args.package, run_leanchecker=args.leanchecker)
        return 0

    packages = discover_packages(REPO_ROOT)
    filter_raw = str(args.filter).strip()
    if filter_raw:
        selected = [p.strip() for p in filter_raw.split(",") if p.strip()]
    elif args.mode == "changed":
        changed = git_changed_files(REPO_ROOT, args.base, args.head)
        selected = affected_packages(packages, changed)
    elif args.mode == "standard":
        selected = [p for p, info in packages.items() if not info.heavy]
    elif args.mode == "heavy":
        selected = [p for p, info in packages.items() if info.heavy]
    else:
        selected = list(packages)

    entries = build_matrix(packages, selected)
    if args.github_output is not None:
        _write_github_outputs(args.github_output, entries)
    print(json.dumps({"include": entries}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
