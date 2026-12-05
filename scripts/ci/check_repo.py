"""Strict static integrity checks for the repository and all Lean 4 proofs."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tomllib
from collections import Counter
from pathlib import Path
from typing import TYPE_CHECKING

from scripts.ci.packages import (
    CANARY_PACKAGE,
    CONFIGURED_PACKAGES,
    EXTRA_LEAN_CHECK_FILES,
    REPO_ROOT,
    LeanPackage,
    discover_packages,
)

if TYPE_CHECKING:
    from collections.abc import Collection, Iterable

DOMAIN_DIRS: tuple[str, ...] = (
    "combinatorics",
    "erdos",
    "etp",
    "number-theory",
    "oeis",
)
SNAKE_CASE_NAME_RE = re.compile(r"^[a-z][a-z0-9_]*$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?$")
GIT_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_LINE_RE = re.compile(r"^([0-9a-f]{64})\s+\*?(.+)$")
FORBIDDEN_WORD_RE = re.compile(r"\b(sorry|admit)\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
CLAIMS_NO_NATIVE_RE = re.compile(r"no\s+`?native_decide`?", re.IGNORECASE)
AXIOM_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s+([^\s:(]+)"
)
UNSAFE_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*unsafe\s+"
    r"(?:def|theorem|axiom|opaque|instance|structure|inductive)\b"
)
TRUST_ATTR_RE = re.compile(r"@\[[^\]]*\b(?:implemented_by|extern)\b")
LEAN_IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+?)(?:\s*--.*)?$"
)
MD_LINK_RE = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
HEADING_RE = re.compile(r"^#{1,6}\s+(.*)$")
ACTIONLINT_PIN_RE = re.compile(
    r"docker://rhysd/actionlint@sha256:[0-9a-f]{64}\s+#\s*v?(\d+(?:\.\d+)+)"
)
ACTIONLINT_NOTE_RE = re.compile(r"#.*\bactionlint\s+v?(\d+(?:\.\d+)+)")
ACTIONLINT_LABELS_RE = re.compile(
    r"^self-hosted-runner:[ \t]*\n[ \t]+labels:[ \t]*\n((?:[ \t]+-[ \t]*\S+[ \t]*(?:\n|$))+)",
    re.MULTILINE,
)
RUNS_ON_RE = re.compile(r"^\s*runs-on:\s*([\w.-]+)\s*$", re.MULTILINE)

ALLOWED_AXIOMS: frozenset[tuple[str, str]] = frozenset(
    {
        (
            "combinatorics/queen-domination-48/sat/Certified48.lean",
            "formulas_48_24_unsat",
        ),
    }
)

ALLOWED_SRC_DIR_PACKAGES: frozenset[str] = frozenset(
    {
        "combinatorics/three-color-t-boards",
    }
)

# Trusted checkers whose dependencies may only be core Lean (with Std) and
# local path packages, so no Mathlib or other external code enters their base.
CORE_ONLY_PACKAGES: frozenset[str] = frozenset(
    {
        "combinatorics/queen-domination-48/sat-checker",
    }
)

FORBIDDEN_ARTIFACT_SUFFIXES: tuple[str, ...] = (
    ".olean",
    ".ilean",
    ".o",
    ".a",
    ".so",
    ".pyc",
)
FORBIDDEN_PATH_PARTS: frozenset[str] = frozenset(
    {".lake", ".ruff_cache", "__pycache__", ".venv", ".DS_Store"}
)


def strip_lean_comments_and_strings(source: str) -> str:
    """Remove Lean line comments, nested block comments, and string literals.

    Newlines are preserved so line numbers match the original source.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('""')
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == '"':
            in_string = True
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_lean_source(
    rel_path: str,
    source: str,
    *,
    allowed_axioms: frozenset[tuple[str, str]] = ALLOWED_AXIOMS,
) -> tuple[list[str], set[tuple[str, str]]]:
    """Check one Lean source file for forbidden constructs."""
    errors: list[str] = []
    seen_allowed: set[tuple[str, str]] = set()
    stripped = strip_lean_comments_and_strings(source)

    for lineno, line in enumerate(stripped.splitlines(), 1):
        errors.extend(
            f"{rel_path}:{lineno}: forbidden proof placeholder `{match.group(1)}`"
            for match in FORBIDDEN_WORD_RE.finditer(line)
        )

        axiom_match = AXIOM_DECL_RE.match(line)
        if axiom_match is not None:
            key = (rel_path, axiom_match.group(1))
            if key in allowed_axioms:
                seen_allowed.add(key)
            else:
                errors.append(
                    f"{rel_path}:{lineno}: unallowlisted axiom `{axiom_match.group(1)}`"
                )

        if UNSAFE_DECL_RE.match(line):
            errors.append(f"{rel_path}:{lineno}: forbidden `unsafe` declaration")

        if TRUST_ATTR_RE.search(line):
            errors.append(
                f"{rel_path}:{lineno}: forbidden `@[implemented_by]` or `@[extern]` attribute"
            )

    return errors, seen_allowed


def extract_lean_imports(source: str) -> list[str]:
    """Return imported module names from a Lean 4 source file."""
    imports: list[str] = []
    for line in source.splitlines():
        match = LEAN_IMPORT_RE.match(line)
        if match is None:
            continue
        for tok in match.group(1).split():
            if tok.startswith("--"):
                break
            if tok not in {"public", "private", "meta", "all"}:
                imports.append(tok)
    return imports


def _github_heading_slugs(markdown_text: str) -> set[str]:
    """Compute GitHub-style heading anchors for a Markdown document."""
    slugs: set[str] = set()
    counts: Counter[str] = Counter()
    in_fence = False
    for line in markdown_text.splitlines():
        stripped = line.lstrip()
        if stripped.startswith(("```", "~~~")):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        match = HEADING_RE.match(line)
        if match is None:
            continue
        heading = match.group(1).strip()
        heading = re.sub(r"`([^`]*)`", r"\1", heading)
        heading = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)
        heading = heading.lower()
        heading = re.sub(r"[^\w\s-]", "", heading)
        slug = re.sub(r"\s+", "-", heading).strip("-")
        if counts[slug]:
            slugs.add(f"{slug}-{counts[slug]}")
        else:
            slugs.add(slug)
        counts[slug] += 1
    return slugs


def check_markdown_links(repo_root: Path, tracked: Iterable[str]) -> list[str]:
    """Verify every relative Markdown link and `#anchor` in tracked `.md` files."""
    errors: list[str] = []
    slug_cache: dict[Path, set[str]] = {}

    def get_slugs(path: Path) -> set[str]:
        if path not in slug_cache:
            slug_cache[path] = _github_heading_slugs(
                path.read_text(encoding="utf-8", errors="replace")
            )
        return slug_cache[path]

    for rel in sorted(tracked):
        if not rel.endswith(".md"):
            continue
        md_path = (repo_root / rel).resolve()
        if not md_path.is_file():
            continue
        text = md_path.read_text(encoding="utf-8", errors="replace")
        in_fence = False
        for lineno, line in enumerate(text.splitlines(), 1):
            if line.lstrip().startswith(("```", "~~~")):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            for match in MD_LINK_RE.finditer(line):
                target = match.group(1).strip()
                if target.startswith(("http://", "https://", "mailto:")):
                    continue
                if "#" in target:
                    path_part, fragment = target.split("#", 1)
                else:
                    path_part, fragment = target, ""

                if path_part:
                    resolved = (md_path.parent / path_part).resolve()
                    if not resolved.exists():
                        errors.append(
                            f"{rel}:{lineno}: broken relative Markdown link `{target}`"
                        )
                        continue
                else:
                    resolved = md_path

                if fragment:
                    anchor_file = (
                        resolved / "README.md" if resolved.is_dir() else resolved
                    )
                    if (
                        anchor_file.is_file()
                        and anchor_file.suffix == ".md"
                        and fragment not in get_slugs(anchor_file)
                    ):
                        errors.append(
                            f"{rel}:{lineno}: broken Markdown anchor `{target}`"
                        )
    return errors


def check_sha256sums(repo_root: Path, tracked: Iterable[str]) -> list[str]:
    """Verify every tracked `SHA256SUMS` file matches the files on disk."""
    errors: list[str] = []
    for rel in sorted(tracked):
        if Path(rel).name != "SHA256SUMS":
            continue
        sums_path = repo_root / rel
        if not sums_path.is_file():
            continue
        for lineno, raw_line in enumerate(
            sums_path.read_text(encoding="utf-8").splitlines(), 1
        ):
            line = raw_line.strip()
            if not line or line.startswith("#"):
                continue
            match = SHA256_LINE_RE.fullmatch(line)
            if match is None:
                errors.append(f"{rel}:{lineno}: malformed SHA256SUMS entry `{line}`")
                continue
            expected, target_rel = match.groups()
            candidate = sums_path.parent / target_rel
            if not candidate.is_file() and target_rel.startswith(
                f"{sums_path.parent.name}/"
            ):
                candidate = sums_path.parent.parent / target_rel
            if not candidate.is_file():
                errors.append(
                    f"{rel}:{lineno}: checksummed file `{target_rel}` does not exist"
                )
                continue
            with candidate.open("rb") as handle:
                actual = hashlib.file_digest(handle, "sha256").hexdigest()
            if actual != expected:
                errors.append(
                    f"{rel}:{lineno}: SHA-256 mismatch for `{target_rel}` "
                    f"(expected {expected}, got {actual})"
                )
    return errors


def check_native_decide_disclosure(
    repo_root: Path,
    packages: dict[str, LeanPackage],
    tracked: Iterable[str],
) -> list[str]:
    """Ensure every package invoking `native_decide` discloses it in its README."""
    errors: list[str] = []
    tracked_lean = [rel for rel in tracked if rel.endswith(".lean")]

    for pkg_rel in sorted(packages):
        pkg_lean = [rel for rel in tracked_lean if rel.startswith(f"{pkg_rel}/")]
        uses_native = False
        for rel in pkg_lean:
            stripped = strip_lean_comments_and_strings(
                (repo_root / rel).read_text(encoding="utf-8", errors="replace")
            )
            if NATIVE_DECIDE_RE.search(stripped):
                uses_native = True
                break
        if not uses_native:
            continue
        readme = repo_root / pkg_rel / "README.md"
        if not readme.is_file():
            continue
        text = readme.read_text(encoding="utf-8", errors="replace")
        if "native_decide" not in text and "lrat" not in text.lower():
            errors.append(
                f"{pkg_rel}/README.md: package uses `native_decide` but README "
                "does not disclose `native_decide` or LRAT runtime trust"
            )
        if CLAIMS_NO_NATIVE_RE.search(text):
            errors.append(
                f"{pkg_rel}/README.md: README claims no `native_decide`, "
                "but Lean sources invoke `native_decide`"
            )
    return errors


def check_lean_reachability(
    repo_root: Path,
    packages: dict[str, LeanPackage],
    tracked: Iterable[str],
) -> list[str]:
    """Verify every tracked `.lean` file in a Lake package is reachable by CI builds."""
    errors: list[str] = []
    tracked_lean = [rel for rel in tracked if rel.endswith(".lean")]

    for pkg_rel in sorted(packages):
        pkg_dir = repo_root / pkg_rel
        lf_data = tomllib.loads((pkg_dir / "lakefile.toml").read_text(encoding="utf-8"))
        pkg_lean = [rel for rel in tracked_lean if rel.startswith(f"{pkg_rel}/")]

        src_dirs: set[str] = {str(lf_data.get("srcDir", ""))}
        libs = lf_data.get("lean_lib", [])
        exes = lf_data.get("lean_exe", [])
        if isinstance(libs, list):
            for lib in libs:
                if isinstance(lib, dict) and isinstance(lib.get("srcDir"), str):
                    src_dirs.add(lib["srcDir"])
        if isinstance(exes, list):
            for exe in exes:
                if isinstance(exe, dict) and isinstance(exe.get("srcDir"), str):
                    src_dirs.add(exe["srcDir"])

        mod_to_file: dict[str, str] = {}
        for rel in pkg_lean:
            sub = rel[len(pkg_rel) + 1 :]
            matched = False
            for sd in sorted(src_dirs, key=len, reverse=True):
                prefix = f"{sd.rstrip('/')}/" if sd else ""
                if not prefix or sub.startswith(prefix):
                    mod = sub[len(prefix) : -5].replace("/", ".")
                    mod_to_file[mod] = rel
                    matched = True
            if not matched:
                mod_to_file[sub[:-5].replace("/", ".")] = rel

        seeds: set[str] = set()
        defaults = lf_data.get("defaultTargets", [])
        default_names = (
            {t for t in defaults if isinstance(t, str)}
            if isinstance(defaults, list)
            else set()
        )

        if isinstance(libs, list):
            for lib in libs:
                if not isinstance(lib, dict) or lib.get("name") not in default_names:
                    continue
                explicit_roots = lib.get("roots")
                if isinstance(explicit_roots, list) and explicit_roots:
                    for item in explicit_roots:
                        if isinstance(item, str) and item in mod_to_file:
                            seeds.add(mod_to_file[item])
                elif isinstance(lib.get("name"), str) and lib["name"] in mod_to_file:
                    seeds.add(mod_to_file[lib["name"]])
                globs = lib.get("globs")
                if isinstance(globs, list):
                    for g in globs:
                        if not isinstance(g, str):
                            continue
                        if g.endswith(".+"):
                            pref = g[:-2]
                            for m, f in mod_to_file.items():
                                if m == pref or m.startswith(f"{pref}."):
                                    seeds.add(f)
                        elif g.endswith(".*"):
                            pref = g[:-2]
                            for m, f in mod_to_file.items():
                                if (
                                    m.startswith(f"{pref}.")
                                    and "." not in m[len(pref) + 1 :]
                                ):
                                    seeds.add(f)
                        elif g in mod_to_file:
                            seeds.add(mod_to_file[g])

        if isinstance(exes, list):
            for exe in exes:
                if not isinstance(exe, dict) or exe.get("name") not in default_names:
                    continue
                root_mod = exe.get("root", exe.get("name"))
                if isinstance(root_mod, str) and root_mod in mod_to_file:
                    seeds.add(mod_to_file[root_mod])

        for extra_file in EXTRA_LEAN_CHECK_FILES.get(pkg_rel, ()):
            extra_rel = f"{pkg_rel}/{extra_file}"
            if extra_rel in pkg_lean:
                seeds.add(extra_rel)

        for other_rel, other_pkg in packages.items():
            if pkg_rel not in other_pkg.local_deps:
                continue
            for rel in tracked_lean:
                if rel.startswith(f"{other_rel}/"):
                    src = (repo_root / rel).read_text(
                        encoding="utf-8", errors="replace"
                    )
                    for imp in extract_lean_imports(src):
                        if imp in mod_to_file:
                            seeds.add(mod_to_file[imp])

        visited: set[str] = set()
        stack = list(seeds)
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            src = (repo_root / cur).read_text(encoding="utf-8", errors="replace")
            for imp in extract_lean_imports(src):
                target = mod_to_file.get(imp)
                if target is not None and target not in visited:
                    stack.append(target)

        errors.extend(
            f"{orphan}: Lean module is unreachable from `{pkg_rel}` default targets"
            for orphan in sorted(set(pkg_lean) - visited)
        )

    return errors


def check_core_only_packages(
    repo_root: Path,
    packages: dict[str, LeanPackage],
    core_only: Iterable[str] = CORE_ONLY_PACKAGES,
) -> list[str]:
    """Reject any non-path dependency of a core-only package or its local deps."""
    errors: list[str] = []
    for root in sorted(core_only):
        if root not in packages:
            errors.append(
                f"scripts/ci/check_repo.py: stale CORE_ONLY_PACKAGES entry `{root}`"
            )
            continue
        closure: set[str] = set()
        stack = [root]
        while stack:
            pkg_rel = stack.pop()
            if pkg_rel in closure or pkg_rel not in packages:
                continue
            closure.add(pkg_rel)
            stack.extend(packages[pkg_rel].local_deps)

        reason = f"`{root}` may use only core Lean and local path packages"
        for pkg_rel in sorted(closure):
            pkg_dir = repo_root / pkg_rel
            lakefile = tomllib.loads(
                (pkg_dir / "lakefile.toml").read_text(encoding="utf-8")
            )
            requires = lakefile.get("require", [])
            errors.extend(
                f"{pkg_rel}/lakefile.toml: requires non-path package "
                f"`{req.get('name') if isinstance(req, dict) else req}`; {reason}"
                for req in (requires if isinstance(requires, list) else [requires])
                if not (isinstance(req, dict) and isinstance(req.get("path"), str))
            )
            manifest_path = pkg_dir / "lake-manifest.json"
            if not manifest_path.is_file():
                continue
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            errors.extend(
                f"{pkg_rel}/lake-manifest.json: locks non-path package "
                f"`{dep.get('name')}`; {reason}"
                for dep in manifest.get("packages", [])
                if isinstance(dep, dict) and dep.get("type") != "path"
            )
    return errors


def check_actionlint_config(repo_root: Path) -> list[str]:
    """Tie the actionlint runner-label override to the pinned actionlint version.

    The override exists only because the pinned actionlint does not yet know a
    GitHub-hosted runner label. Each overridden label must still be a workflow
    `runs-on` value, and the version named in the config's note must match the
    pin in `ci.yml`, so bumping actionlint forces the override to be rechecked.
    """
    config_path = repo_root / ".github" / "actionlint.yaml"
    if not config_path.is_file():
        return []
    config = config_path.read_text(encoding="utf-8")
    labels_block = ACTIONLINT_LABELS_RE.search(config)
    if labels_block is None:
        return []
    labels = re.findall(r"-[ \t]*(\S+)", labels_block.group(1))

    workflows = sorted((repo_root / ".github" / "workflows").glob("*.y*ml"))
    runs_on = {
        label
        for workflow in workflows
        for label in RUNS_ON_RE.findall(workflow.read_text(encoding="utf-8"))
    }
    errors = [
        f".github/actionlint.yaml: runner label `{label}` is not used by any "
        "workflow `runs-on`; remove it"
        for label in labels
        if label not in runs_on
    ]

    ci_path = repo_root / ".github" / "workflows" / "ci.yml"
    pin = (
        ACTIONLINT_PIN_RE.search(ci_path.read_text(encoding="utf-8"))
        if ci_path.is_file()
        else None
    )
    note = ACTIONLINT_NOTE_RE.search(config)
    if pin is None:
        errors.append(
            ".github/workflows/ci.yml: no `rhysd/actionlint@sha256:… # <version>` "
            "pin found to check the runner-label override against"
        )
    elif note is None or note.group(1) != pin.group(1):
        checked = f"actionlint {note.group(1)}" if note else "an unnamed version"
        errors.append(
            f".github/actionlint.yaml: runner-label override was checked against "
            f"{checked}, but ci.yml pins actionlint {pin.group(1)}; drop the "
            "override if that version knows the labels, else update the note"
        )
    return errors


def _git_tracked_files(repo_root: Path) -> list[str]:
    out = subprocess.check_output(
        ["git", "ls-files", "-z"],
        cwd=repo_root,
    )
    return [p for p in out.decode("utf-8").split("\0") if p]


def check_root_config(repo_root: Path, tracked: Collection[str]) -> list[str]:
    """Require a valid root `pyproject.toml` and a git-tracked `uv.lock`."""
    errors: list[str] = []
    pyproject_path = repo_root / "pyproject.toml"
    if not pyproject_path.is_file():
        errors.append("pyproject.toml: missing root project configuration")
    else:
        try:
            tomllib.loads(pyproject_path.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError as exc:
            errors.append(f"pyproject.toml: invalid TOML ({exc})")
    if "uv.lock" not in tracked:
        errors.append("uv.lock: lockfile must be tracked in git")
    return errors


def check_tracked_artifacts(repo_root: Path, tracked: Iterable[str]) -> list[str]:
    """Reject tracked build/cache paths, compiled artifacts, and broken symlinks."""
    errors: list[str] = []
    for rel in tracked:
        full = repo_root / rel
        parts = Path(rel).parts
        if any(part in FORBIDDEN_PATH_PARTS for part in parts):
            errors.append(f"{rel}: forbidden build/cache path tracked in git")
        if rel.endswith(FORBIDDEN_ARTIFACT_SUFFIXES):
            errors.append(f"{rel}: forbidden compiled artifact tracked in git")
        if full.is_symlink() and not full.exists():
            errors.append(f"{rel}: broken symlink tracked in git")
    return errors


def read_domain_readmes(
    repo_root: Path, readme_text: str
) -> tuple[dict[str, str], list[str]]:
    """Read every domain index README and check the root README links each domain.

    A missing domain README is reported and read as empty text.
    """
    errors: list[str] = []
    domain_readmes: dict[str, str] = {}
    for domain in DOMAIN_DIRS:
        domain_readme_path = repo_root / domain / "README.md"
        if not domain_readme_path.is_file():
            errors.append(f"{domain}/README.md: missing domain index README")
            domain_readmes[domain] = ""
        else:
            domain_readmes[domain] = domain_readme_path.read_text(encoding="utf-8")
            if f"{domain}/" not in readme_text:
                errors.append(f"README.md: domain directory `{domain}/` is not linked")
    return domain_readmes, errors


def check_package_config(packages: dict[str, LeanPackage]) -> list[str]:
    """Check that packages exist and `packages.toml` names only real packages."""
    errors: list[str] = []
    if not packages:
        errors.append("No Lean packages discovered in repository")

    if CANARY_PACKAGE not in packages:
        errors.append(
            f"scripts/ci/packages.toml: canary package `{CANARY_PACKAGE}` does not exist"
        )
    errors.extend(
        f"scripts/ci/packages.toml: stale package entry `{cfg_pkg}`"
        for cfg_pkg in sorted(CONFIGURED_PACKAGES)
        if cfg_pkg not in packages
    )
    return errors


def check_lakefile(pkg_rel: str, lakefile_path: Path) -> list[str]:
    """Check a package's name, `warningAsError` setting, and source layout."""
    errors: list[str] = []
    try:
        lf_data = tomllib.loads(lakefile_path.read_text(encoding="utf-8"))
        pkg_name = lf_data.get("name")
        if not isinstance(pkg_name, str) or not SNAKE_CASE_NAME_RE.fullmatch(pkg_name):
            errors.append(
                f"{pkg_rel}/lakefile.toml: `name` must be snake_case, got `{pkg_name}`"
            )
        lean_opts = lf_data.get("leanOptions", {})
        if not (
            isinstance(lean_opts, dict) and lean_opts.get("warningAsError") is True
        ):
            errors.append(
                f"{pkg_rel}/lakefile.toml: must set `[leanOptions] warningAsError = true`"
            )
        if pkg_rel not in ALLOWED_SRC_DIR_PACKAGES:
            has_src_dir = "srcDir" in lf_data or any(
                isinstance(entry, dict) and "srcDir" in entry
                for section in ("lean_lib", "lean_exe")
                for entry in lf_data.get(section, [])
                if isinstance(lf_data.get(section, []), list)
            )
            if has_src_dir:
                errors.append(
                    f"{pkg_rel}/lakefile.toml: custom `srcDir` is disallowed; "
                    "use Lake's default root layout"
                )
    except tomllib.TOMLDecodeError as exc:
        errors.append(f"{pkg_rel}/lakefile.toml: invalid TOML ({exc})")
    return errors


def check_manifest(pkg_rel: str, manifest_path: Path) -> list[str]:
    """Require a valid `lake-manifest.json` whose git dependencies pin full SHAs."""
    if not manifest_path.is_file():
        return [f"{pkg_rel}/lake-manifest.json: missing manifest"]
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"{pkg_rel}/lake-manifest.json: invalid JSON ({exc})"]
    errors: list[str] = []
    for dep in manifest.get("packages", []):
        if not isinstance(dep, dict):
            continue
        if dep.get("type") == "git":
            rev = dep.get("rev", "")
            if not isinstance(rev, str) or not GIT_SHA_RE.fullmatch(rev):
                errors.append(
                    f"{pkg_rel}/lake-manifest.json: dependency "
                    f"`{dep.get('name')}` has unpinned rev `{rev}`"
                )
    return errors


def check_lean_package(
    repo_root: Path,
    pkg_rel: str,
    pkg: LeanPackage,
    packages: dict[str, LeanPackage],
    readme_text: str,
    domain_readmes: dict[str, str],
) -> list[str]:
    """Check one Lean package's metadata, dependencies, layout, and README coverage."""
    errors: list[str] = []
    pkg_dir = repo_root / pkg_rel
    if not TOOLCHAIN_RE.fullmatch(pkg.toolchain):
        errors.append(
            f"{pkg_rel}/lean-toolchain: invalid pinned toolchain `{pkg.toolchain}`"
        )

    errors.extend(check_lakefile(pkg_rel, pkg_dir / "lakefile.toml"))
    errors.extend(check_manifest(pkg_rel, pkg_dir / "lake-manifest.json"))

    errors.extend(
        f"{pkg_rel}/lakefile.toml: local path dependency `{dep_path}` "
        "does not resolve to a Lean package"
        for dep_path in pkg.local_deps
        if dep_path not in packages
    )

    errors.extend(
        f"{pkg_rel}/{extra_file}: configured EXTRA_LEAN_CHECK_FILES entry missing"
        for extra_file in pkg.extra_check_files
        if not (pkg_dir / extra_file).is_file()
    )

    errors.extend(
        f"{pkg_rel}: nested Lean package inside `{other}` is forbidden"
        for other in packages
        if other != pkg_rel and pkg_rel.startswith(f"{other}/")
    )

    if not (pkg_dir / "README.md").is_file():
        errors.append(f"{pkg_rel}/README.md: missing package README")

    domain = pkg_rel.split("/", 1)[0]
    sub_rel = pkg_rel.split("/", 1)[1] if "/" in pkg_rel else pkg_rel
    if (
        domain in domain_readmes
        and sub_rel not in domain_readmes[domain]
        and pkg_rel not in readme_text
    ):
        errors.append(f"{domain}/README.md: Lean package `{pkg_rel}` is not listed")
    return errors


def check_problem_directories_listed(
    tracked: Iterable[str],
    packages: dict[str, LeanPackage],
    domain_readmes: dict[str, str],
) -> list[str]:
    """Require each non-Lean problem directory to be listed in its domain README."""
    errors: list[str] = []
    for rel in sorted(tracked):
        if not rel.endswith("/README.md"):
            continue
        dir_rel = str(Path(rel).parent)
        parts = Path(dir_rel).parts
        if len(parts) < 2 or parts[0] not in DOMAIN_DIRS:
            continue
        if dir_rel in packages:
            continue
        if any(dir_rel.startswith(f"{pkg}/") for pkg in packages):
            continue
        domain = parts[0]
        sub_rel = "/".join(parts[1:])
        if sub_rel not in domain_readmes[domain]:
            errors.append(
                f"{domain}/README.md: problem directory `{dir_rel}` is not listed"
            )
    return errors


def check_lean_proof_hygiene(repo_root: Path, tracked: Iterable[str]) -> list[str]:
    """Scan every tracked `.lean` file and report stale `ALLOWED_AXIOMS` entries."""
    errors: list[str] = []
    lean_files = sorted(rel for rel in tracked if rel.endswith(".lean"))
    seen_allowed_axioms: set[tuple[str, str]] = set()
    for rel in lean_files:
        source = (repo_root / rel).read_text(encoding="utf-8", errors="replace")
        file_errors, file_allowed = scan_lean_source(rel, source)
        errors.extend(file_errors)
        seen_allowed_axioms.update(file_allowed)

    stale_axioms = sorted(ALLOWED_AXIOMS - seen_allowed_axioms)
    for rel, name in stale_axioms:
        errors.append(
            f"scripts/ci/check_repo.py: stale ALLOWED_AXIOMS entry `{rel}:{name}`"
        )
    return errors


def check_repository(repo_root: Path = REPO_ROOT) -> list[str]:
    """Run all strict static repository and Lean proof checks."""
    tracked = _git_tracked_files(repo_root)

    errors = check_root_config(repo_root, set(tracked))
    errors.extend(check_tracked_artifacts(repo_root, tracked))

    readme_text = (repo_root / "README.md").read_text(encoding="utf-8")
    domain_readmes, domain_errors = read_domain_readmes(repo_root, readme_text)
    errors.extend(domain_errors)

    packages = discover_packages(repo_root)
    errors.extend(check_package_config(packages))
    for pkg_rel, pkg in packages.items():
        errors.extend(
            check_lean_package(
                repo_root, pkg_rel, pkg, packages, readme_text, domain_readmes
            )
        )

    errors.extend(check_problem_directories_listed(tracked, packages, domain_readmes))
    errors.extend(check_lean_proof_hygiene(repo_root, tracked))
    errors.extend(check_lean_reachability(repo_root, packages, tracked))
    errors.extend(check_native_decide_disclosure(repo_root, packages, tracked))
    errors.extend(check_markdown_links(repo_root, tracked))
    errors.extend(check_sha256sums(repo_root, tracked))
    errors.extend(check_core_only_packages(repo_root, packages))
    errors.extend(check_actionlint_config(repo_root))

    return errors


def main() -> int:
    """CLI entrypoint."""
    errors = check_repository(REPO_ROOT)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(
            f"\nRepository integrity check failed with {len(errors)} error(s).",
            file=sys.stderr,
        )
        return 1

    packages = discover_packages(REPO_ROOT)
    lean_count = sum(1 for p in _git_tracked_files(REPO_ROOT) if p.endswith(".lean"))
    print(
        f"Repository integrity OK: {len(packages)} Lean packages, "
        f"{lean_count} Lean files, 0 violations."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
