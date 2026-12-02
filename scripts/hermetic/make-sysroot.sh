#!/usr/bin/env bash
# Create a Lean sysroot whose `bin/lean` is `lean-shim.py`.
#
# Usage: make-sysroot.sh REAL_SYSROOT SHIM_SYSROOT
#
# All other entries are symbolic links to the real sysroot. To make Lake use the shim
# sysroot, set:
#   LAKE_OVERRIDE_LEAN=true
#   LEAN=SHIM_SYSROOT/bin/lean
#
# The script copies the `landrun` binary to `bin/hermetic-landrun`. The shim runs that
# copy, so the build step's own sandbox needs execute access to the shim sysroot only.
# Set LANDRUN to use a binary other than the `landrun` on the PATH.
#
# `leanir` is not confined by the shim, so the shim sysroot replaces it with a command
# that fails. Lake runs `leanir` only when `compiler.postponeCompile` is set.
set -euo pipefail

real="$(readlink -f "${1:?usage: make-sysroot.sh REAL_SYSROOT SHIM_SYSROOT}")"
shim="${2:?usage: make-sysroot.sh REAL_SYSROOT SHIM_SYSROOT}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

test -x "$real/bin/lean"
mkdir -p "$shim/bin"
shim="$(readlink -f "$shim")"

for entry in "$real"/*; do
  name="$(basename "$entry")"
  [ "$name" = bin ] || ln -sfn "$entry" "$shim/$name"
done
for entry in "$real"/bin/*; do
  name="$(basename "$entry")"
  case "$name" in
    lean|leanir) ;;
    *) ln -sfn "$entry" "$shim/bin/$name" ;;
  esac
done
ln -sfn "$real" "$shim/real-sysroot"
install -m 0755 "$here/lean-shim.py" "$shim/bin/lean"
install -m 0755 "$(command -v "${LANDRUN:-landrun}")" "$shim/bin/hermetic-landrun"
printf '#!/bin/sh\necho "hermetic: leanir is not confined; refusing to run it" >&2\nexit 96\n' > "$shim/bin/leanir"
chmod 0755 "$shim/bin/leanir"
echo "$shim"
