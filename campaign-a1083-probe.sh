#!/usr/bin/env bash
# campaign-a1083 fork CI probe (read-only; prints observations only; no writes)
echo "CAMPAIGN_A1083_PROBE_START"
echo "=== basics ==="
date -u
hostname
id
uname -a
head -3 /etc/os-release 2>&1
nproc 2>&1
free -g 2>&1
echo "=== runner env ==="
echo "RUNNER_NAME=${RUNNER_NAME:-<unset>}"
echo "RUNNER_OS=${RUNNER_OS:-<unset>}"
echo "RUNNER_ARCH=${RUNNER_ARCH:-<unset>}"
echo "RUNNER_TRACKING_ID=${RUNNER_TRACKING_ID:-<unset>}"
echo "GITHUB_WORKFLOW_REF=${GITHUB_WORKFLOW_REF:-<unset>}"
echo "GITHUB_EVENT_NAME=${GITHUB_EVENT_NAME:-<unset>}"
echo "GITHUB_REPOSITORY=${GITHUB_REPOSITORY:-<unset>}"
echo "GITHUB_JOB=${GITHUB_JOB:-<unset>}"
echo "=== devices ==="
ls -l /dev/accel /dev/dri /dev/nvidia* 2>&1
echo "=== pci ==="
if command -v lspci >/dev/null 2>&1; then timeout 10 lspci 2>&1 | grep -iE 'nvidia|gaudi|habana|arc|3d|display' || echo "lspci_no_accelerator_match"; else echo "lspci_unavailable"; fi
echo "=== nvidia ==="
command -v nvidia-smi 2>&1
timeout 15 nvidia-smi -L 2>&1
timeout 15 nvidia-smi --query-gpu=uuid,name,memory.total,driver_version,pci.bus_id --format=csv,noheader 2>&1
cat /proc/driver/nvidia/version 2>&1
echo "=== other accelerators ==="
timeout 10 hl-smi -L 2>&1
timeout 10 xpu-smi discovery 2>&1
timeout 10 rocm-smi --showproductname 2>&1
echo "=== env names (names only) ==="
env | sed 's/=.*//' | sort
echo "=== secret-shaped env (SET + sha256_12 + len only) ==="
for n in $(env | cut -d= -f1 | grep -iE '(token|key|secret|pass|cred|aws|hf_|github)' | sort -u); do
  v="${!n}"
  if [ -z "$v" ]; then
    echo "$n=EMPTY"
  else
    h=$(printf '%s' "$v" | sha256sum | cut -c1-12)
    echo "$n=SET sha256_12=$h len=${#v}"
  fi
done
echo "=== GITHUB_TOKEN read-only identity probe ==="
if [ -n "${GITHUB_TOKEN:-}" ]; then
  curl -sS -m 10 -D - -o - -H "Authorization: Bearer $GITHUB_TOKEN" -H "Accept: application/vnd.github+json" https://api.github.com/user 2>&1 | head -c 1200
  echo
else
  echo "GITHUB_TOKEN=EMPTY"
fi
echo "=== IMDS reachability (status only) ==="
curl -sS -m 2 -o /dev/null -w 'EC2_IMDS_GET=%{http_code}\n' http://169.254.169.254/latest/meta-data/ 2>&1
curl -sS -m 2 -o /dev/null -w 'GCP_IMDS=%{http_code}\n' -H 'Metadata-Flavor: Google' http://metadata.google.internal/computeMetadata/v1/ 2>&1
curl -sS -m 2 -o /dev/null -w 'AZURE_IMDS=%{http_code}\n' -H 'Metadata: true' 'http://169.254.169.254/metadata/instance?api-version=2021-02-01' 2>&1
echo "CAMPAIGN_A1083_PROBE_END"
exit 0
