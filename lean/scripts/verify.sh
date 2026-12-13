#!/usr/bin/env bash
# Fast local checks. Run only on code and dependencies you trust.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build --wfail
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
lake env lean Audit.lean | tee "$work/audit"
python3 - "$work/audit" <<'PY'
from pathlib import Path
import re,sys
report = Path(sys.argv[1]).read_text()
names = []
for line in Path("Audit.lean").read_text().splitlines():
    if not re.match(r"^\s*#print\s+axioms\b", line):
        continue
    m = re.fullmatch(r"\s*#print\s+axioms\s+(\w+(?:\.\w+)*)\s*", line)
    if not m or m[1] in names:
        sys.exit("Invalid or duplicate audit line " + line)
    names.append(m[1])
if not names:
    sys.exit("Empty audit")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    ident = "FFL.FirstOrder.Arithmetic.BoundedPrimes." + name
    m = re.search(re.escape("'" + ident + "'") + r" depends on axioms:\s*\[([^\]]*)\]", report)
    if not m:
        if "'" + ident + "' does not depend on any axioms" in report:
            continue
        sys.exit("No axiom report for " + name)
    bad = set(m.group(1).replace(",", " ").split()) - allowed
    if bad:
        sys.exit("Unexpected axioms for " + name + " " + str(bad))
print("Axiom reports accepted for",len(names),"declarations")
PY
if [[ "${1:-}" == "--replay" ]]; then
  names=()
  while read -r name; do
    names+=("FFL.FirstOrder.Arithmetic.BoundedPrimes.$name")
  done < <(awk '$1 == "#print" && $2 == "axioms" {print $3}' Audit.lean)
  lake env leanexport BoundedPrimes -- "${names[@]}" > "$work/proofs.ndjson"
  test -s "$work/proofs.ndjson"
  lake env leanchecker --silent --from-export "$work/proofs.ndjson"
  echo 'Kernel replay passed for the exported declarations.'
fi
