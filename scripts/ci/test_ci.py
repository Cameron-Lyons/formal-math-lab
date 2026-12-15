"""Unit tests for repository CI scripts."""

from __future__ import annotations

import hashlib
import tempfile
import unittest
from pathlib import Path

from scripts.ci.check_c_cpp import (
    EXTERNAL_DEP_FILES,
    classify_sources,
)
from scripts.ci.check_repo import (
    CORE_ONLY_PACKAGES,
    check_actionlint_config,
    check_core_only_packages,
    check_lean_reachability,
    check_markdown_links,
    check_native_decide_disclosure,
    check_sha256sums,
    scan_lean_source,
    strip_lean_comments_and_strings,
)
from scripts.ci.packages import (
    CANARY_PACKAGE,
    EXTENDED_TIMEOUT_PACKAGES,
    EXTRA_LEAN_CHECK_FILES,
    FRESH_LEANCHECKER_ROOTS,
    HEAVY_PACKAGES,
    REPO_ROOT,
    SEQUENTIAL_PREBUILD_TARGETS,
    THIRD_PARTY_WARNING_PACKAGES,
    affected_packages,
    build_matrix,
    discover_packages,
)


class LeanScannerTests(unittest.TestCase):
    def test_ignores_comments_and_strings(self) -> None:
        source = """
-- sorry admit axiom fake
/-
  nested /- sorry -/
  admit
  axiom inside_block : False
-/
def msg : String := "sorry admit axiom fake \\"quoted\\""
theorem ok : True := trivial
"""
        errors, seen = scan_lean_source("Demo/Ok.lean", source)
        self.assertEqual(errors, [])
        self.assertEqual(seen, set())

    def test_catches_sorry_admit_and_unallowlisted_axiom(self) -> None:
        source = """
theorem bad1 : True := by sorry
theorem bad2 : True := by admit
axiom sneaky : False
unsafe def escape : Nat := 0
@[implemented_by escape] def wrapper : Nat := 0
"""
        errors, _ = scan_lean_source("Demo/Bad.lean", source)
        self.assertEqual(len(errors), 5)
        self.assertIn("sorry", errors[0])
        self.assertIn("admit", errors[1])
        self.assertIn("sneaky", errors[2])
        self.assertIn("unsafe", errors[3])
        self.assertIn("implemented_by", errors[4])

    def test_allows_only_allowlisted_axiom(self) -> None:
        source = "axiom formulas_48_24_unsat : True\n"
        errors, seen = scan_lean_source(
            "combinatorics/queen-domination-48/sat/Certified48.lean", source
        )
        self.assertEqual(errors, [])
        self.assertEqual(
            seen,
            {
                (
                    "combinatorics/queen-domination-48/sat/Certified48.lean",
                    "formulas_48_24_unsat",
                )
            },
        )

    def test_preserves_line_numbers(self) -> None:
        source = "/-\nline 2\nline 3\n-/\ntheorem bad : True := by\n  sorry\n"
        stripped = strip_lean_comments_and_strings(source)
        self.assertEqual(len(stripped.splitlines()), len(source.splitlines()))
        errors, _ = scan_lean_source("Demo/Lines.lean", source)
        self.assertEqual(len(errors), 1)
        self.assertTrue(errors[0].startswith("Demo/Lines.lean:6:"))


class StaticLinkChecksumAndReachabilityTests(unittest.TestCase):
    def test_detects_broken_relative_markdown_link_and_anchor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "target.md").write_text("# Valid Heading\n", encoding="utf-8")
            (root / "README.md").write_text(
                "[ok](target.md#valid-heading) [ext](https://example.com) "
                "[missing](missing.md#sec) [bad-anchor](target.md#nope)\n",
                encoding="utf-8",
            )
            errors = check_markdown_links(root, ["README.md", "target.md"])
            self.assertEqual(len(errors), 2)
            self.assertIn("missing.md#sec", errors[0])
            self.assertIn("target.md#nope", errors[1])

    def test_verifies_sha256sums(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "data.bin").write_bytes(b"hello")
            digest = hashlib.sha256(b"hello").hexdigest()
            (root / "SHA256SUMS").write_text(f"{digest}  data.bin\n", encoding="utf-8")
            self.assertEqual(check_sha256sums(root, ["SHA256SUMS", "data.bin"]), [])
            (root / "data.bin").write_bytes(b"tampered")
            errors = check_sha256sums(root, ["SHA256SUMS", "data.bin"])
            self.assertEqual(len(errors), 1)
            self.assertIn("SHA-256 mismatch", errors[0])

    def test_detects_undisclosed_native_decide(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "demo"
            pkg.mkdir()
            (pkg / "lean-toolchain").write_text(
                "leanprover/lean4:v4.36.0\n", encoding="utf-8"
            )
            (pkg / "lakefile.toml").write_text(
                'name = "demo"\ndefaultTargets = ["Main"]\n\n'
                "[leanOptions]\nwarningAsError = true\n\n"
                '[[lean_lib]]\nname = "Main"\n',
                encoding="utf-8",
            )
            (pkg / "Main.lean").write_text(
                "theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8"
            )
            (pkg / "README.md").write_text(
                "# Demo\nPure kernel proof, no native_decide.\n", encoding="utf-8"
            )
            packages = discover_packages(root, tracked_only=False)
            errors = check_native_decide_disclosure(root, packages, ["demo/Main.lean"])
            self.assertEqual(len(errors), 1)
            self.assertIn("claims no `native_decide`", errors[0])

    def test_detects_unreachable_lean_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "demo"
            pkg.mkdir()
            (pkg / "lean-toolchain").write_text(
                "leanprover/lean4:v4.36.0\n", encoding="utf-8"
            )
            (pkg / "lakefile.toml").write_text(
                'name = "demo"\ndefaultTargets = ["Main"]\n\n'
                "[leanOptions]\nwarningAsError = true\n\n"
                '[[lean_lib]]\nname = "Main"\n',
                encoding="utf-8",
            )
            (pkg / "Main.lean").write_text("import Helper\n", encoding="utf-8")
            (pkg / "Helper.lean").write_text("def x := 1\n", encoding="utf-8")
            (pkg / "Orphan.lean").write_text("def y := 2\n", encoding="utf-8")
            packages = discover_packages(root, tracked_only=False)
            errors = check_lean_reachability(
                root,
                packages,
                ["demo/Main.lean", "demo/Helper.lean", "demo/Orphan.lean"],
            )
            self.assertEqual(len(errors), 1)
            self.assertIn("demo/Orphan.lean", errors[0])

    def test_core_only_package_rejects_external_dependency_of_local_dep(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, extra in (
                ("checker", '\n[[require]]\nname = "enc"\npath = "../enc"\n'),
                ("enc", ""),
            ):
                pkg = root / name
                pkg.mkdir()
                (pkg / "lean-toolchain").write_text(
                    "leanprover/lean4:v4.36.0\n", encoding="utf-8"
                )
                (pkg / "lakefile.toml").write_text(
                    f'name = "{name}"\n\n[leanOptions]\nwarningAsError = true\n{extra}',
                    encoding="utf-8",
                )
                (pkg / "lake-manifest.json").write_text(
                    '{"packages": []}', encoding="utf-8"
                )
            packages = discover_packages(root, tracked_only=False)
            self.assertEqual(check_core_only_packages(root, packages, ["checker"]), [])

            with (root / "enc" / "lakefile.toml").open("a", encoding="utf-8") as f:
                f.write(
                    '\n[[require]]\nname = "mathlib"\n'
                    'git = "https://github.com/leanprover-community/mathlib4"\n'
                )
            (root / "enc" / "lake-manifest.json").write_text(
                '{"packages": [{"type": "git", "name": "mathlib", "rev": "'
                + "0" * 40
                + '"}]}',
                encoding="utf-8",
            )
            errors = check_core_only_packages(root, packages, ["checker"])
            self.assertEqual(len(errors), 2)
            self.assertTrue(errors[0].startswith("enc/lakefile.toml:"))
            self.assertTrue(errors[1].startswith("enc/lake-manifest.json:"))
            for err in errors:
                self.assertIn("`mathlib`", err)
                self.assertIn("`checker`", err)

            self.assertIn(
                "stale CORE_ONLY_PACKAGES entry `gone`",
                check_core_only_packages(root, packages, ["gone"])[0],
            )

    def test_core_only_packages_include_lrat_checker(self) -> None:
        self.assertIn(
            "combinatorics/queen-domination-48/sat-checker", CORE_ONLY_PACKAGES
        )

    def test_actionlint_override_must_match_pinned_version(self) -> None:
        pin = "docker://rhysd/actionlint@sha256:" + "a" * 64
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            workflows = root / ".github" / "workflows"
            workflows.mkdir(parents=True)
            config = root / ".github" / "actionlint.yaml"
            config.write_text(
                "# actionlint 1.7.12 does not yet list this label.\n"
                "self-hosted-runner:\n  labels:\n    - ubuntu-26.04\n",
                encoding="utf-8",
            )
            ci = workflows / "ci.yml"
            ci.write_text(
                "jobs:\n  lint:\n    runs-on: ubuntu-26.04\n"
                f"    steps:\n      - uses: {pin} # 1.7.12\n",
                encoding="utf-8",
            )
            self.assertEqual(check_actionlint_config(root), [])

            ci.write_text(
                ci.read_text(encoding="utf-8").replace("1.7.12", "1.7.13"),
                encoding="utf-8",
            )
            errors = check_actionlint_config(root)
            self.assertEqual(len(errors), 1)
            self.assertIn("actionlint 1.7.12", errors[0])
            self.assertIn("pins actionlint 1.7.13", errors[0])

            ci.write_text(
                f"jobs:\n  lint:\n    runs-on: ubuntu-24.04\n"
                f"    steps:\n      - uses: {pin} # 1.7.12\n",
                encoding="utf-8",
            )
            errors = check_actionlint_config(root)
            self.assertEqual(len(errors), 1)
            self.assertIn("runner label `ubuntu-26.04` is not used", errors[0])


class PackageDiscoveryTests(unittest.TestCase):
    def test_discovers_all_repo_packages(self) -> None:
        packages = discover_packages(REPO_ROOT)
        self.assertGreaterEqual(len(packages), 40)
        self.assertIn("number-theory/unit-fractions", packages)
        self.assertIn("combinatorics/manabe-subtraction", packages)
        self.assertIn("combinatorics/grid-snakes/height-14", packages)
        self.assertIn("etp/common", packages)
        self.assertIn("combinatorics/queen-domination-48/sat", packages)
        self.assertIn("combinatorics/queen-domination-48/sat-encoder", packages)
        self.assertIn("combinatorics/queen-domination-48/sat-checker", packages)
        self.assertTrue(packages["oeis/a026019-binomial-recurrence"].uses_mathlib_cache)
        self.assertFalse(packages["number-theory/unit-fractions"].uses_mathlib_cache)
        for pkg in packages.values():
            self.assertTrue(pkg.warning_as_error, f"{pkg.path} missing warningAsError")
        for heavy in HEAVY_PACKAGES:
            self.assertTrue(packages[heavy].heavy)
        for pkg_name in THIRD_PARTY_WARNING_PACKAGES:
            self.assertIn(pkg_name, packages)
        for pkg_name in EXTENDED_TIMEOUT_PACKAGES:
            self.assertIn(pkg_name, packages)
            self.assertFalse(packages[pkg_name].heavy)
        for pkg_name, targets in SEQUENTIAL_PREBUILD_TARGETS.items():
            self.assertIn(pkg_name, packages)
            self.assertEqual(packages[pkg_name].prebuild_targets, targets)
            for target in targets:
                mod_file = REPO_ROOT / pkg_name / f"{target.replace('.', '/')}.lean"
                self.assertTrue(mod_file.is_file(), f"Missing {mod_file}")
        for pkg_name, extra_files in EXTRA_LEAN_CHECK_FILES.items():
            self.assertIn(pkg_name, packages)
            self.assertEqual(packages[pkg_name].extra_check_files, extra_files)
            for extra in extra_files:
                self.assertTrue((REPO_ROOT / pkg_name / extra).is_file())
        for pkg_name, roots in FRESH_LEANCHECKER_ROOTS.items():
            self.assertIn(pkg_name, packages)
            self.assertEqual(packages[pkg_name].fresh_leanchecker_roots, roots)

    def test_reverse_dependencies_propagate(self) -> None:
        packages = discover_packages(REPO_ROOT)
        self.assertEqual(
            affected_packages(packages, ["etp/common/Order10Sat/Cubes.lean"]),
            ["etp/common", "etp/e670-order-10", "etp/e677-e255-order-9"],
        )
        self.assertEqual(
            affected_packages(packages, ["etp/e670-order-10/E670/Basic.lean"]),
            ["etp/e670-order-10"],
        )
        self.assertEqual(
            affected_packages(
                packages,
                [
                    "combinatorics/queen-domination-48/sat-encoder/QueenDomSat.lean",
                ],
            ),
            [
                "combinatorics/queen-domination-48/sat",
                "combinatorics/queen-domination-48/sat-checker",
                "combinatorics/queen-domination-48/sat-encoder",
            ],
        )

    def test_non_lean_files_do_not_trigger_lean_builds(self) -> None:
        packages = discover_packages(REPO_ROOT)
        self.assertEqual(
            affected_packages(
                packages,
                [
                    "combinatorics/queen-domination-48/sat/README.md",
                    "erdos/272-ap-intersections/thirteen/scripts/verify.cpp",
                    "erdos/677-equal-lcms/search/height.py",
                    "erdos/677-equal-lcms/cubic/ellipticGroups.gp",
                    "erdos/272-ap-intersections/sixteen/scripts/rank.weights",
                    "etp/e1486-order-15/LICENSE",
                    "combinatorics/three-color-t-boards/sources/LICENSE_SCOPE.txt",
                    "combinatorics/three-stacks/evidence/results.tar.gz",
                    "combinatorics/three-stacks/evidence/SHA256SUMS",
                    "combinatorics/three-stacks/evidence/verify/published/deletions.txt",
                    "combinatorics/three-stacks/evidence/verify/n19-projection-columns.txt",
                ],
            ),
            [],
        )
        self.assertEqual(
            affected_packages(
                packages,
                [
                    "erdos/835-coloring-subsets/certificates/order17-19.json",
                    "combinatorics/ramsey-3-10/certificates/two-orbits.lrat",
                    "erdos/160-four-term-ap/data/progression_families.txt",
                ],
            ),
            [
                "combinatorics/ramsey-3-10",
                "erdos/160-four-term-ap",
                "erdos/835-coloring-subsets",
            ],
        )

    def test_ci_change_triggers_canary_only(self) -> None:
        packages = discover_packages(REPO_ROOT)
        self.assertEqual(
            affected_packages(packages, [".github/workflows/ci.yml"]),
            [CANARY_PACKAGE],
        )
        self.assertEqual(
            affected_packages(
                packages, [".github/actions/build-lean-package/action.yml"]
            ),
            [CANARY_PACKAGE],
        )
        self.assertEqual(
            affected_packages(packages, ["scripts/ci/packages.toml"]),
            [CANARY_PACKAGE],
        )
        self.assertEqual(affected_packages(packages, ["README.md"]), [])

    def test_matrix_timeouts(self) -> None:
        packages = discover_packages(REPO_ROOT)
        matrix = build_matrix(
            packages,
            [
                "number-theory/unit-fractions",
                "erdos/556-cycle-ramsey",
                "etp/e670-order-10",
            ],
        )
        self.assertEqual(matrix[0]["timeout_minutes"], 45)
        self.assertEqual(matrix[1]["timeout_minutes"], 90)
        self.assertEqual(matrix[2]["timeout_minutes"], 180)


class CCppClassificationTests(unittest.TestCase):
    def test_classifies_new_files_automatically(self) -> None:
        tracked = [
            *sorted(EXTERNAL_DEP_FILES),
            "demo/new_tool.c",
            "demo/new_search.cpp",
        ]
        result = classify_sources(tracked)
        self.assertEqual(result.stale_exclusions, ())
        self.assertEqual(result.c_files, ("demo/new_tool.c",))
        self.assertEqual(result.cpp_files, ("demo/new_search.cpp",))
        self.assertEqual(len(result.skipped_external_deps), len(EXTERNAL_DEP_FILES))


if __name__ == "__main__":
    unittest.main()
