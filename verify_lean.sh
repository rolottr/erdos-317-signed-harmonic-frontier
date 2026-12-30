#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"

if grep -nE '\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|ofReduceBool|trustCompiler)\b|decide *\+native' *.lean; then
    echo "Forbidden proof shortcut or axiom in local sources" >&2
    exit 1
fi

lean --version
lake build
lake env leanchecker Local317
output=$(mktemp)
trap 'rm -f "$output"' EXIT
lake env lean Audit.lean | tee "$output"

python3 - "$output" <<'PY'
from pathlib import Path
import re
import sys

source = Path("Local317.lean").read_text()
expected = {"Local317." + name for name in re.findall(r"^theorem (\w+)", source, re.M)}
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
if len(expected) != 19 or len(reports) != 19 or {name for name, _ in reports} != expected:
    sys.exit("Expected one report for each of the 19 public theorems")
for name, axioms in reports:
    if {a.strip() for a in axioms.split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit(f"Unexpected axiom set for {name}: {axioms}")
print("All 19 axiom audits passed.")
PY
