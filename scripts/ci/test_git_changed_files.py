"""Tests for resilient Lean change detection across missing git base SHAs."""

from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path

from scripts.ci.packages import git_changed_files


def _git(cwd: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=check,
    )


def _commit(cwd: Path, rel_path: str, contents: str, message: str) -> str:
    path = cwd / rel_path
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(contents, encoding="utf-8")
    _git(cwd, "add", rel_path)
    _git(cwd, "commit", "-m", message)
    return _git(cwd, "rev-parse", "HEAD").stdout.strip()


class GitChangedFilesTests(unittest.TestCase):
    def test_lists_changes_for_ordinary_base_and_head(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init")
            _git(root, "config", "user.email", "ci@example.com")
            _git(root, "config", "user.name", "CI")
            base = _commit(root, "a.txt", "one\n", "base")
            head = _commit(root, "b.txt", "two\n", "head")
            self.assertEqual(git_changed_files(root, base, head), ["b.txt"])

    def test_recovers_when_force_push_drops_before_sha(self) -> None:
        """Reproduce main CI failure after #21: `github.event.before` is gone.

        GitHub push events set base to the previous tip. A force-push can leave
        that SHA absent from fetched branch tips; the old ``git diff`` then
        exited 128 and aborted Lean package detection.
        """
        with tempfile.TemporaryDirectory() as tmp:
            remote = Path(tmp) / "remote.git"
            work = Path(tmp) / "work"
            clone = Path(tmp) / "clone"
            _git(Path(tmp), "init", "--bare", str(remote))
            # Match GitHub: allow fetching a SHA that is no longer on any tip.
            _git(remote, "config", "uploadpack.allowAnySHA1InWant", "true")

            work.mkdir()
            _git(work, "init")
            _git(work, "config", "user.email", "ci@example.com")
            _git(work, "config", "user.name", "CI")
            _git(work, "checkout", "-b", "main")
            first = _commit(work, "keep.txt", "keep\n", "first")
            dropped = _commit(work, "old.txt", "old\n", "dropped tip")
            _git(work, "remote", "add", "origin", str(remote))
            _git(work, "push", "-u", "origin", "main")

            # Rewrite main so `dropped` is no longer on any tip (force-push).
            _git(work, "reset", "--hard", first)
            _commit(work, "new.txt", "new\n", "replacement tip")
            _git(work, "push", "--force", "origin", "main")

            _git(Path(tmp), "clone", "-b", "main", str(remote), str(clone))
            # Clones may still receive packed unreachable objects; prune so the
            # working tree matches CI after a tip-only branch fetch.
            _git(clone, "prune")
            missing = _git(clone, "cat-file", "-t", dropped, check=False)
            self.assertNotEqual(
                missing.returncode,
                0,
                "force-pushed tip must be absent after prune",
            )

            # Origin still serves the dangling SHA; the hardened helper fetches
            # it instead of crashing with exit 128 as the old path did.
            changed = git_changed_files(clone, dropped, "HEAD")
            self.assertIn("new.txt", changed)

    def test_falls_back_to_parent_when_base_cannot_be_fetched(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init")
            _git(root, "config", "user.email", "ci@example.com")
            _git(root, "config", "user.name", "CI")
            _commit(root, "a.txt", "one\n", "base")
            head = _commit(root, "b.txt", "two\n", "head")
            missing = "0123456789abcdef0123456789abcdef01234567"
            changed = git_changed_files(root, missing, head)
            self.assertEqual(changed, ["b.txt"])

    def test_old_helper_crashed_on_missing_base(self) -> None:
        """The pre-fix path raised CalledProcessError on a missing base SHA."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _git(root, "init")
            _git(root, "config", "user.email", "ci@example.com")
            _git(root, "config", "user.name", "CI")
            _commit(root, "a.txt", "one\n", "base")
            head = _commit(root, "b.txt", "two\n", "head")
            missing = "0123456789abcdef0123456789abcdef01234567"
            crashed = subprocess.run(
                ["git", "diff", "--name-only", missing, head],
                cwd=root,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(crashed.returncode, 128)


if __name__ == "__main__":
    unittest.main()
