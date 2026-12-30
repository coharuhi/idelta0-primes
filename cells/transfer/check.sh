#!/usr/bin/env bash
# No network, external proof libraries or proof generator needed.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
# Keep the moving-digit target tied to the published free-relation goal.
# The separate replay.sh moving_wphp command checks the full derivation.
cmp ../../lk/certs/wphp.goal moving_wphp/statement.goal
python3 -B audit_moving_wphp.py moving_wphp/statement.goal
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++17 -O2 -DSTRICT_LK ../Two-ranks/literal/flatcheck.cpp -o "$tmp/strict"
for case in merge design lookup; do
    python3 -B audit.py "$case" "$case"
    xz -dc "$case/strict.xz" | "$tmp/strict" "$case/target.bin" | tee "$tmp/$case"
    cmp "$case/strict.txt" "$tmp/$case"
done
