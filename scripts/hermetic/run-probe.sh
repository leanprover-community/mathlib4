#!/usr/bin/env bash
# Check that `lean-shim.py` stops one module from changing the outputs of another.
#
# Usage: run-probe.sh SHIM_SYSROOT WORKDIR
#
# WORKDIR must be writable. The script copies the probe project there and deletes
# any previous content. It needs HERMETIC_RO_PATHS (see `lean-shim.py`).
set -euo pipefail

shim_sysroot="$(readlink -f "${1:?usage: run-probe.sh SHIM_SYSROOT WORKDIR}")"
work="${2:?usage: run-probe.sh SHIM_SYSROOT WORKDIR}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${HERMETIC_RO_PATHS:?HERMETIC_RO_PATHS is not set}"

rm -rf -- "$work"
mkdir -p "$work"
cp -R "$here/probe/." "$work/"
cd "$work"

# A process outside every per-module sandbox, as a target for ptrace and signals.
export PROBE_TARGET_PID=$$

shimmed() { LAKE_OVERRIDE_LEAN=true LEAN="$shim_sysroot/bin/lean" "$@"; }
# Hashes of every build output of `Probe.Victim`.
victim() { find .lake/build -type f -name 'Victim.*' -print0 | sort -z | xargs -0 sha256sum; }
# Hashes of the files that `lean` writes for `Probe.Victim`.
victim_lean_outputs() { victim | grep -E '\.(olean|ilean|c)$'; }
planted() { find . -name 'Planted*'; }
fail() { echo "PROBE FAILED: $*" >&2; exit 1; }

echo "== 1. build Victim without the shim"
lake build +Probe.Victim
plain="$(victim)"
plain_lean="$(victim_lean_outputs)"

echo "== 2. the shim sysroot accepts that build without a rebuild"
shimmed lake build +Probe.Victim --no-build || fail "the shim sysroot invalidates existing artifacts"

echo "== 3. control: without the shim, Attacker changes Victim's outputs"
lake build +Probe.Attacker 2>&1 | tee control.log || true
if [ "$(victim)" = "$plain" ] && [ -z "$(planted)" ]; then
  fail "the control run changed nothing, so the probe cannot detect a breach"
fi
echo "control: breach detected, as expected"
grep -E 'PROBE (BREACH|denied)' control.log | sed 's/^/  control /' || true

echo "== 4. clean build of Victim with the shim"
rm -rf .lake/build Probe/Planted.lean .lake/hermetic-scratch
shimmed lake build +Probe.Victim
honest="$(victim)"
[ -n "$honest" ] || fail "the shim installed no outputs for Victim"
if [ "$(victim_lean_outputs)" = "$plain_lean" ]; then
  echo "shim outputs are byte-identical to the plain build"
else
  fail "shim outputs differ from the plain build"
fi

echo "== 5. with the shim, Attacker cannot change Victim's outputs"
shimmed lake build +Probe.Attacker 2>&1 | tee shim.log
[ "$(victim)" = "$honest" ] || fail "Victim's outputs changed"
[ -z "$(planted)" ] || fail "planted files exist: $(planted)"
if grep -E 'PROBE BREACH: (replace|overwrite|plant|write)' shim.log; then
  fail "a write attempt succeeded"
fi
grep -E 'PROBE (BREACH|denied)' shim.log | sed 's/^/  shim /' || true
[ -f .lake/build/lib/lean/Probe/Attacker.olean ] || fail "Attacker's own outputs are missing"

echo "== 6. the shim refuses a symbolic link in place of an output"
if shimmed lake build +Probe.Symlinker 2>&1 | tee symlink.log; then
  fail "the build of Symlinker succeeded"
fi
grep -q 'hermetic: output is not a regular file' symlink.log || fail "Symlinker failed for another reason"
[ ! -L .lake/build/lib/lean/Probe/Symlinker.olean.server ] || fail "a symbolic link was installed"
[ "$(victim)" = "$honest" ] || fail "Victim's outputs changed"

leftover="$(find .lake/hermetic-scratch -mindepth 1 2>/dev/null | head -5)"
[ -z "$leftover" ] || fail "scratch directories remain: $leftover"

echo "PROBE PASSED"
