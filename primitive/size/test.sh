#!/usr/bin/env bash
# Hand-countable cases covering syntax and proof sharing, keeps and both calculi.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++17 -O3 measure.cpp -lgmpxx -lgmp -o "$tmp/measure"
cat > "$tmp/goal" <<'EOF'
1
+ 1 1
= 2 2
| -3 -3
goal -4
EOF
cat > "$tmp/proof" <<'EOF'
1
+ 1 1
= 2 2
refl 2
keep 1 1
and 1 2 3 3
end 3
EOF
# F = (1+1 = 1+1) costs 7. The conclusion costs 1+1+2*(1+7)=18.
# After replacing each operand by one token these become 3 and 10.
for src in ../../lk/leanless/orbit/linecheck.cpp ../set/setcheck.cpp; do
    python3 trace.py "$src" > "$tmp/check.cpp"
    "${CXX:-g++}" -std=c++17 -O3 "$tmp/check.cpp" -o "$tmp/check"
    "$tmp/check" "$tmp/goal" "$tmp/proof" 3>"$tmp/data"
    "$tmp/measure" <"$tmp/data" > "$tmp/log"
    grep -qx 'formula 18 at 2 rank 0' "$tmp/log"
    grep -qx 'all_sequents 25' "$tmp/log"
    grep -qx 'tree_inferences 3' "$tmp/log"
    grep -qx 'tree_sequents 32' "$tmp/log"
    "$tmp/measure" flat <"$tmp/data" | grep -x 'tree_sequents 16'
done
# A syntactic induction instance. Its matrix R(x,x) has three symbols.
# R(0,0) costs 3, R(x+1,x+1) costs 7, and all x R(x,x) costs 7.
# The step costs 16. Its negation costs 15, so the total is 1+4+1+15+7 = 28.
cat > "$tmp/goal" <<'EOF'
v 0
0
1
+ 1 3
R 1 1
R 2 2
R 4 4
| -5 7
E 1 -8
E 1 -5
| 9 -10
| -6 11
goal 12
EOF
printf 'v 0\nR 1 1\nind 1 2\nend 1\n' >"$tmp/proof"
"$tmp/check" "$tmp/goal" "$tmp/proof" 3>"$tmp/data"
"$tmp/measure" <"$tmp/data" >"$tmp/log"
grep -qx 'matrix 3 at 1 rank 0' "$tmp/log"
grep -qx 'induction_axiom 28 at 1 rank 1' "$tmp/log"
"$tmp/measure" R <"$tmp/data" | grep -x 'tree_sequents 4'
echo 'Size tests passed'
