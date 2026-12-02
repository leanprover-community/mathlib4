#!/usr/bin/env bash
# Print the value of HERMETIC_RO_PATHS (see `lean-shim.py`) for a build of the given
# library roots.
#
# Usage: read-paths.sh SHIM_SYSROOT PACKAGE_DIR ROOT...
#
# `lean` gets read access to:
#   * the system libraries and the toolchain;
#   * the shim sysroot;
#   * the build outputs and the dependencies (`PACKAGE_DIR/.lake`);
#   * the sources of each library ROOT (`ROOT.lean` and `ROOT/`);
#   * each path in `PACKAGE_DIR/Cache/build-inputs.txt`.
# It gets no access to the rest of PACKAGE_DIR.
set -euo pipefail

shim="$(readlink -f "${1:?usage: read-paths.sh SHIM_SYSROOT PACKAGE_DIR ROOT...}")"
pkg="$(readlink -f "${2:?usage: read-paths.sh SHIM_SYSROOT PACKAGE_DIR ROOT...}")"
shift 2

paths=(/usr /etc/timezone "$(readlink -f "$shim/real-sysroot")" "$shim" "$pkg/.lake")
for root in "$@"; do
  paths+=("$pkg/$root.lean" "$pkg/$root")
done

inputs="$pkg/Cache/build-inputs.txt"
if [ -f "$inputs" ]; then
  while read -r kind path _; do
    case "$kind" in
      ''|'#'*) continue ;;
      key|read) ;;
      *) echo "build-inputs.txt: unknown kind: $kind" >&2; exit 1 ;;
    esac
    case "/$path/" in
      '//'*|*'/../'*) echo "build-inputs.txt: not a path inside the repository: $path" >&2; exit 1 ;;
    esac
    paths+=("$pkg/$path")
  done < "$inputs"
fi

(IFS=:; echo "${paths[*]}")
