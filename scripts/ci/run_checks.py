"""Discover and run all tracked Python unit tests and fast standalone verifiers."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

from scripts.ci.packages import REPO_ROOT, check_lean_option_keys

FAST_VERIFIERS: tuple[tuple[tuple[str, ...], str], ...] = (
    ((sys.executable, "-m", "evidence.verify.replay"), "combinatorics/three-stacks"),
    ((sys.executable, "combinatorics/grid-snakes/height-13/construct_snake.py"), "."),
    ((sys.executable, "combinatorics/grid-snakes/height-15/construct_snake.py"), "."),
    ((sys.executable, "erdos/311-unit-fractions/scripts/verify_four_records.py"), "."),
    ((sys.executable, "erdos/311-unit-fractions/scripts/verify_grid.py"), "."),
    ((sys.executable, "erdos/160-four-term-ap/scripts/verify_deletions.py"), "."),
    (
        (
            sys.executable,
            "erdos/160-four-term-ap/scripts/verify_progression_families.py",
        ),
        ".",
    ),
    ((sys.executable, "erdos/160-four-term-ap/scripts/verify_growth.py"), "."),
    ((sys.executable, "erdos/475-graham-rearrangement/scripts/paired_triple.py"), "."),
    ((sys.executable, "erdos/677-equal-lcms/cubic/elliptic_height.py"), "."),
)


def discover_test_files(repo_root: Path = REPO_ROOT) -> list[Path]:
    """Return sorted tracked `test_*.py` files across the repository."""
    out = subprocess.check_output(["git", "ls-files", "-z"], cwd=repo_root)
    return sorted(
        Path(rel)
        for rel in out.decode("utf-8").split("\0")
        if rel and Path(rel).name.startswith("test_") and rel.endswith(".py")
    )


def main() -> int:
    """Run every discovered unittest suite and fast deterministic verifier."""
    lakefile_errors = check_lean_option_keys(REPO_ROOT)
    if lakefile_errors:
        for err in lakefile_errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(
            f"\nLake leanOptions check failed with {len(lakefile_errors)} error(s).",
            file=sys.stderr,
        )
        return 1

    test_files = discover_test_files(REPO_ROOT)
    for rel_test in test_files:
        if rel_test.parts[:2] == ("scripts", "ci"):
            cmd = [sys.executable, "-m", "unittest", str(rel_test), "-v"]
            cwd = REPO_ROOT
        else:
            cmd = [sys.executable, "-m", "unittest", rel_test.name, "-v"]
            cwd = REPO_ROOT / rel_test.parent
        print(f"+ ({cwd.relative_to(REPO_ROOT)}) {' '.join(cmd)}", flush=True)
        subprocess.run(cmd, cwd=cwd, check=True)

    for cmd_tuple, rel_cwd in FAST_VERIFIERS:
        cwd = REPO_ROOT / rel_cwd
        print(f"+ ({rel_cwd}) {' '.join(cmd_tuple)}", flush=True)
        subprocess.run(list(cmd_tuple), cwd=cwd, check=True)

    print(
        f"All Python checks passed: {len(test_files)} test suite(s), "
        f"{len(FAST_VERIFIERS)} fast verifier(s)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
