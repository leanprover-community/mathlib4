"""Predict the PR runner from changed paths and the checked-out Lean sources.

Run in the PR checkout. Stdin is a JSON list of paths per change, with both
paths for a rename. The only argument is the trusted Lean executable.
"""

import json
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

LARGE_MODULES = 2000
REBUILD_ALL = {"lean-toolchain", "lakefile.lean", "lake-manifest.json"}


def module(path):
    return path.removesuffix(".lean").replace("/", ".")


def importers(lean):
    # Parse all headers in one process. No Lake configuration or oleans are needed.
    files = ["Mathlib.lean", *(str(p) for p in Path("Mathlib").rglob("*.lean"))]
    if any("\n" in p or "\r" in p for p in files):
        raise ValueError("Lean file names must fit on one line")
    data = subprocess.check_output(
        [lean, "--deps-json", "--stdin"], input="\n".join(files) + "\n", text=True
    )
    headers = json.loads(data)["imports"]
    if len(headers) != len(files):
        raise ValueError("Incomplete Lean header scan")
    graph = defaultdict(set)
    for path, header in zip(files, headers):
        for dep in header["result"]["imports"]:
            graph[dep["module"]].add(module(path))
    return graph


def predict(changes, lean):
    # GitHub caps the compare response at 300 files.
    if len(changes) >= 300:
        return "pr-large", "300 or more changed files"
    paths = {path for change in changes for path in change}
    if config := paths & REBUILD_ALL:
        return "pr-large", f"{min(config)} changed"

    seen = {module(p) for p in paths if p.startswith("Mathlib/") and p.endswith(".lean")}
    if seen:
        graph = importers(lean)
        pending = list(seen)
        while pending:
            new = graph[pending.pop()] - seen
            seen.update(new)
            pending.extend(new)

    runner = "pr-large" if len(seen) >= LARGE_MODULES else "pr"
    return runner, f"{len(seen)} Mathlib modules"


if __name__ == "__main__":
    runner, reason = predict(json.load(sys.stdin), sys.argv[1])
    print(f"Predicted runner: {runner} ({reason})")
