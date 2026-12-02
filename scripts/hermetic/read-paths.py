#!/usr/bin/python3 -I
"""Print the value of HERMETIC_RO_PATHS (see `lean-shim.py`) for a build of the given
library roots.

Usage: read-paths.py SHIM_SYSROOT PACKAGE_DIR ROOT...

`lean` gets read access to:
  * the system libraries and the toolchain;
  * the shim sysroot;
  * the build outputs and the dependencies (`PACKAGE_DIR/.lake`);
  * the sources of each library ROOT (`ROOT.lean` and `ROOT/`);
  * each `key` and `read` path in `PACKAGE_DIR/Cache/build-inputs.json`.
It gets no access to the rest of PACKAGE_DIR.
"""

import json
import os
import sys


def listed_paths(inputs_file):
    """The `key` and `read` paths of the build inputs file, or none if it does not exist."""
    if not os.path.exists(inputs_file):
        return []
    with open(inputs_file, encoding="utf-8") as f:
        inputs = json.load(f)
    paths = []
    for kind in ("key", "read"):
        entries = inputs.get(kind) if isinstance(inputs, dict) else None
        if not isinstance(entries, list) or not all(isinstance(e, str) for e in entries):
            sys.exit(f"{inputs_file}: `{kind}` must be a list of strings")
        paths += entries
    for path in paths:
        if not path or os.path.isabs(path) or ".." in path.split("/"):
            sys.exit(f"{inputs_file}: not a path inside the repository: {path!r}")
    return paths


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: read-paths.py SHIM_SYSROOT PACKAGE_DIR ROOT...")
    shim = os.path.realpath(sys.argv[1])
    pkg = os.path.realpath(sys.argv[2])
    paths = ["/usr", "/etc/timezone", os.path.realpath(os.path.join(shim, "real-sysroot")),
             shim, os.path.join(pkg, ".lake")]
    for root in sys.argv[3:]:
        paths += [os.path.join(pkg, root + ".lean"), os.path.join(pkg, root)]
    paths += [os.path.join(pkg, p) for p in listed_paths(os.path.join(pkg, "Cache", "build-inputs.json"))]
    print(":".join(paths))


if __name__ == "__main__":
    main()
