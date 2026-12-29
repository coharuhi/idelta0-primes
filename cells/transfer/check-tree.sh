#!/usr/bin/env bash
# Check the one-use set proof and project the direct strict expansion.
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B audit_unshift.py unshift/statement.goal
src=../../primitive/set/setcheck.cpp
xz -dc unshift/tree.lk.xz > "$tmp/tree.lk"
# Run the stock set checker before the separate single-use and size audit.
"${CXX:-g++}" -std=c++17 -O2 "$src" -o "$tmp/check"
"$tmp/check" unshift/statement.goal "$tmp/tree.lk"
sed '/^int main(/,$d' "$src" > "$tmp/measure.cpp"
cat tree_cost.cpp >> "$tmp/measure.cpp"
"${CXX:-g++}" -std=c++17 -O2 "$tmp/measure.cpp" -o "$tmp/measure"
"$tmp/measure" unshift/statement.goal "$tmp/tree.lk" | tee "$tmp/results"
cmp unshift/tree-cost.txt "$tmp/results"
if [[ ${1:-} == --reduce ]]; then
    sed '/^void countTree(/,$d' "$tmp/measure.cpp" > "$tmp/reduce.cpp"
    cat reduce.cpp >> "$tmp/reduce.cpp"
    "${CXX:-g++}" -std=c++17 -O2 "$tmp/reduce.cpp" -o "$tmp/reduce"
    "$tmp/reduce" unshift/statement.goal "$tmp/tree.lk" "$tmp/smaller.lk"
    "$tmp/check" unshift/statement.goal "$tmp/smaller.lk"
    "$tmp/measure" unshift/statement.goal "$tmp/smaller.lk" | tee "$tmp/reduced"
    cmp unshift/reduced-cost.txt "$tmp/reduced"
fi
