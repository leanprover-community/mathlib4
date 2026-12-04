import importlib.util
import io
import json
import subprocess
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

SCRIPT_PATH = Path(__file__).resolve().parent.parent / "migrate_to_fork.py"
SPEC = importlib.util.spec_from_file_location("migrate_to_fork", SCRIPT_PATH)
assert SPEC is not None and SPEC.loader is not None
migrate_to_fork = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(migrate_to_fork)


def _proc(returncode=0, stdout="", stderr=""):
    return subprocess.CompletedProcess(
        args=[], returncode=returncode, stdout=stdout, stderr=stderr
    )


class TestMigrateToFork(unittest.TestCase):
    def test_preserves_body_and_labels_without_typeerror(self):
        old_pr = {
            "number": 12345,
            "title": "feat: example",
            "url": "https://github.com/leanprover-community/mathlib4/pull/12345",
            "isDraft": False,
        }
        calls = []

        def fake_subprocess_run(cmd, capture_output=True, text=True, encoding="utf8", check=True):
            calls.append(cmd)
            if cmd[:3] == ["gh", "pr", "view"]:
                payload = {
                    "body": "Original PR summary.\n\nDetails here.",
                    "labels": [
                        {"id": "1", "name": "t-analysis"},
                        {"id": "2", "name": "easy"},
                        {"id": "3", "name": "t-analysis"},
                    ],
                }
                return _proc(stdout=json.dumps(payload))
            if cmd[:3] == ["gh", "pr", "create"]:
                return _proc(
                    stdout="https://github.com/leanprover-community/mathlib4/pull/99999\n"
                )
            if cmd[:3] == ["gh", "pr", "edit"]:
                return _proc()
            if cmd[:3] == ["gh", "pr", "comment"]:
                return _proc()
            raise AssertionError(f"Unexpected command: {cmd}")

        buf = io.StringIO()
        with (
            mock.patch.object(subprocess, "run", side_effect=fake_subprocess_run),
            mock.patch.object(
                migrate_to_fork, "get_pr_comments_summary", return_value=None
            ),
            redirect_stdout(buf),
        ):
            pr_url = migrate_to_fork.create_new_pr_from_fork(
                "feature-branch", "alice", old_pr
            )

        self.assertEqual(
            pr_url, "https://github.com/leanprover-community/mathlib4/pull/99999"
        )
        create_cmd = next(c for c in calls if c[:3] == ["gh", "pr", "create"])
        body_arg = create_cmd[create_cmd.index("--body") + 1]
        self.assertIn("Original PR summary.", body_arg)
        self.assertIn(
            "*Original PR: https://github.com/leanprover-community/mathlib4/pull/12345*",
            body_arg,
        )

        added_labels = [
            c[c.index("--add-label") + 1]
            for c in calls
            if c[:3] == ["gh", "pr", "edit"]
        ]
        self.assertEqual(
            added_labels, ["t-analysis", "easy", "migrated-from-branch"]
        )
        self.assertNotIn("Could not fetch full PR details", buf.getvalue())

    def test_edit_permission_failure_falls_back_to_comments_for_remaining_labels(self):
        old_pr = {
            "number": 42,
            "title": "fix: test",
            "url": "https://github.com/leanprover-community/mathlib4/pull/42",
            "isDraft": True,
        }
        calls = []

        def fake_subprocess_run(cmd, capture_output=True, text=True, encoding="utf8", check=True):
            calls.append(cmd)
            if cmd[:3] == ["gh", "pr", "view"]:
                return _proc(
                    stdout=json.dumps(
                        {"body": "", "labels": [{"name": "t-meta"}]}
                    )
                )
            if cmd[:3] == ["gh", "pr", "create"]:
                return _proc(
                    stdout="https://github.com/leanprover-community/mathlib4/pull/77\n"
                )
            if cmd[:3] == ["gh", "pr", "edit"]:
                label = cmd[cmd.index("--add-label") + 1]
                if label == "t-meta":
                    return _proc(returncode=0)
                if check:
                    raise subprocess.CalledProcessError(1, cmd, stderr="forbidden")
                return _proc(returncode=1, stderr="forbidden")
            if cmd[:3] == ["gh", "pr", "comment"]:
                return _proc()
            raise AssertionError(f"Unexpected command: {cmd}")

        with (
            mock.patch.object(subprocess, "run", side_effect=fake_subprocess_run),
            mock.patch.object(
                migrate_to_fork, "get_pr_comments_summary", return_value=None
            ),
            redirect_stdout(io.StringIO()),
        ):
            migrate_to_fork.create_new_pr_from_fork("branch", "alice", old_pr)

        create_cmd = next(c for c in calls if c[:3] == ["gh", "pr", "create"])
        self.assertIn("--draft", create_cmd)
        comments = [
            c[c.index("--body") + 1]
            for c in calls
            if c[:3] == ["gh", "pr", "comment"]
        ]
        self.assertEqual(comments, ["migrated-from-branch"])

    def test_sync_fork_reports_nonzero_exit_as_warning(self):
        def fake_subprocess_run(cmd, capture_output=True, text=True, encoding="utf8", check=True):
            if cmd[:3] == ["gh", "repo", "view"]:
                return _proc(returncode=0)
            if cmd[:3] == ["gh", "repo", "sync"]:
                return _proc(returncode=1, stderr="branch master has diverged")
            raise AssertionError(f"Unexpected command: {cmd}")

        buf = io.StringIO()
        with (
            mock.patch.object(
                migrate_to_fork, "check_ssh_github_access", return_value=False
            ),
            mock.patch.object(subprocess, "run", side_effect=fake_subprocess_run),
            redirect_stdout(buf),
        ):
            url = migrate_to_fork.check_and_create_fork("alice", auto_accept=True)

        self.assertEqual(url, "https://github.com/alice/mathlib4.git")
        out = buf.getvalue()
        self.assertNotIn("Fork synchronized with upstream", out)
        self.assertIn("Failed to sync fork automatically", out)
        self.assertIn("branch master has diverged", out)


if __name__ == "__main__":
    unittest.main()
