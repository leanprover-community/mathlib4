#!/usr/bin/env bash
# Rebuild a sample of modules with `lean-shim.py` and compare the result with the
# outputs that were there before.
#
# Usage: rebuild-sample.sh SHIM_SYSROOT SOURCE_DIR...
#
# Run it from the package root, after the build outputs are in place (for example
# after `lake exe cache get`). For each `.lean` file below a SOURCE_DIR, the script
# deletes the module's build outputs and rebuilds the module. It does this two times:
# with the shim, then without it, to compare the wall-clock time.
#
# The script fails if a build fails. It reports, but does not fail on, outputs that
# differ from the original ones.
set -euo pipefail

shim_sysroot="$(readlink -f "${1:?usage: rebuild-sample.sh SHIM_SYSROOT SOURCE_DIR...}")"
shift
: "${HERMETIC_RO_PATHS:?HERMETIC_RO_PATHS is not set}"

lib=.lake/build/lib/lean
ir=.lake/build/ir
stems=()
while IFS= read -r file; do
  stems+=("${file%.lean}")
done < <(find "$@" -name '*.lean' | sort)
targets=()
for stem in "${stems[@]}"; do
  targets+=("+${stem//\//.}")
done
echo "sample: ${#stems[@]} modules from $*"

hashes() {
  for stem in "${stems[@]}"; do
    for ext in olean olean.server olean.private ilean; do
      [ -f "$lib/$stem.$ext" ] && sha256sum "$lib/$stem.$ext"
    done
  done
  return 0
}
delete_outputs() {
  for stem in "${stems[@]}"; do
    rm -f -- "$lib/$stem".* "$ir/$stem".*
  done
}
# Seconds of wall-clock time for one command. The command's output goes to a log file.
timed() {
  local start end
  start=$(date +%s%N)
  "$@" > .lake/hermetic-rebuild.log 2>&1 || {
    tail -n 60 .lake/hermetic-rebuild.log >&2
    echo "REBUILD FAILED: $1 ${2:-} ..." >&2
    exit 1
  }
  end=$(date +%s%N)
  echo $(( (end - start) / 1000000000 ))
}

original="$(hashes)"
[ -n "$original" ] || { echo "no build outputs for the sample; get the cache first" >&2; exit 1; }

delete_outputs
shim_time=$(LAKE_OVERRIDE_LEAN=true LEAN="$shim_sysroot/bin/lean" timed lake build "${targets[@]}")
shim="$(hashes)"

delete_outputs
plain_time=$(timed lake build "${targets[@]}")
plain="$(hashes)"

count_diff() { diff <(echo "$1") <(echo "$2") | grep -c '^>' || true; }
echo "time with the shim:    ${shim_time}s"
echo "time without the shim: ${plain_time}s"
echo "files:                 $(echo "$original" | wc -l)"
echo "shim vs original:      $(count_diff "$original" "$shim") files differ"
echo "plain vs original:     $(count_diff "$original" "$plain") files differ"
echo "shim vs plain:         $(count_diff "$plain" "$shim") files differ"
leftover="$(find .lake/hermetic-scratch -mindepth 1 2>/dev/null | head -5)"
[ -z "$leftover" ] || { echo "scratch directories remain: $leftover" >&2; exit 1; }
echo "SAMPLE REBUILD PASSED"
