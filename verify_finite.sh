#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py

# The original verifier exits 10 on both a failed control and a successful fault test.
status=0
result=$(python3 verify.py --self-test) || status=$?
printf '%s\n' "$result"
test "$status" -eq 10
grep -qx 'CONTROL_OK' <<<"$result"
grep -q '^VIOLATION: self-test planted faults all detected' <<<"$result"

cd packets

python3 317_local/verify.py
python3 317_local/verify.py --self-test

cd e317_camp40_compute
output=$(mktemp)
trap 'rm -f "$output"' EXIT
python3 verify_317_compute.py --write-constants "$output"
diff -u constants.json "$output"
python3 verify_317_compute.py --self-test
