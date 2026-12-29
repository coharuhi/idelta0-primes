#!/usr/bin/env bash
# Generate a tree and compare the ordinary and fully unshared measurements.
set -euo pipefail
ulimit -s 262144
here=$(cd "$(dirname "$0")" && pwd)
d=$(realpath "$1")
t=$ORBIT_TOOLS
f="$d/padded-set"
g="$d/short/padded.goal"
"$t/set-trace" "$g" "$f.lk" 3>"$f.trace"
python3 -B "$here/../tools/tree.py" "$f.trace" "$f.lk" "$d/tree.lk" 2 36
"$t/setcheck" "$g" "$d/tree.lk"
"$t/set-trace" "$g" "$d/tree.lk" 3>"$d/tree.trace"
"$t/measure" full <"$d/tree.trace" | tee "$d/tree.txt"
"$t/measure" R <"$d/tree.trace" | tee "$d/tree-R.txt"
PYTHONPATH="$here/../tools" python3 -B - "$d/tree.trace" "$d/tree.lk" <<'PY'
from tree import Proof
import sys
P=Proof(*sys.argv[1:])
assert set(P.users[1:-1])=={1} and P.users[-1]==0
print("Each inference other than the conclusion has exactly one use.")
PY
