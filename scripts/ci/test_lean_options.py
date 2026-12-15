"""Tests for the Lake `[leanOptions]` allowlist."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from scripts.ci.packages import (
    ALLOWED_LEAN_OPTIONS,
    REPO_ROOT,
    check_lean_option_keys,
    discover_packages,
)


class LeanOptionsAllowlistTests(unittest.TestCase):
    def test_repo_packages_use_only_allowed_lean_options(self) -> None:
        errors = check_lean_option_keys(REPO_ROOT)
        self.assertEqual(errors, [])

    def test_catches_precompile_modules_under_lean_options(self) -> None:
        """Reproduce commit 2c70aea: height-14 put precompileModules in leanOptions."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "demo"
            pkg.mkdir()
            (pkg / "lean-toolchain").write_text(
                "leanprover/lean4:v4.36.0\n", encoding="utf-8"
            )
            (pkg / "lakefile.toml").write_text(
                'name = "demo"\n'
                'version = "0.1.0"\n'
                'defaultTargets = ["Main"]\n'
                "\n"
                "[leanOptions]\n"
                "warningAsError = true\n"
                "precompileModules = true\n"
                "\n"
                "[[lean_lib]]\n"
                'name = "Main"\n',
                encoding="utf-8",
            )
            packages = discover_packages(root, tracked_only=False)
            errors = check_lean_option_keys(root, packages)
            self.assertEqual(len(errors), 1)
            self.assertIn("precompileModules", errors[0])
            self.assertIn("move it out of `[leanOptions]`", errors[0])

    def test_allows_current_height_14_package_root_placement(self) -> None:
        pkg = "combinatorics/grid-snakes/height-14"
        packages = {pkg: discover_packages(REPO_ROOT)[pkg]}
        self.assertEqual(check_lean_option_keys(REPO_ROOT, packages), [])
        self.assertEqual(
            ALLOWED_LEAN_OPTIONS, frozenset({"warningAsError", "autoImplicit"})
        )


if __name__ == "__main__":
    unittest.main()
