#!/usr/bin/env bash
# Compare checked one-use set trees and the two literal strict projections.
# Start with a retained replay.sh directory. No strict tree is emitted.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "$here/../..")
proof=$(realpath "$2")
name=$1
case "$name" in
    terminal|compact_paths|applied) ;;
    *) echo "Choose terminal, compact_paths or applied" >&2; exit 2 ;;
esac
g="$here/terminal/statement.goal"
cmp "$g" "$proof/short/padded.goal"
python3 "$here/audit_terminal.py" "$g"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=$repo/cells/Two-ranks
if [[ -z ${ORBIT_TOOLS:-} ]]; then
    export ORBIT_TOOLS="$tmp/tools"
    t=$ORBIT_TOOLS
    mkdir "$t"
    (
        cd "$repo/lk"
        bash leanless/orbit/buildtools.sh "$t"
        python3 -m leanless.orbit.setwise "$t"
    )
    for n in setwrite setslice setcheck; do
        g++ -std=c++17 -O2 "$t/$n.cpp" -o "$t/$n"
    done
    for ed in set strict; do
        src="$repo/primitive/set/setcheck.cpp"
        if [[ $ed == strict ]]; then src="$repo/lk/leanless/orbit/linecheck.cpp"; fi
        python3 "$repo/primitive/size/trace.py" "$src" > "$t/$ed-trace.cpp"
        g++ -std=c++17 -O2 "$t/$ed-trace.cpp" -o "$t/$ed-trace"
    done
    g++ -std=c++17 -O2 "$repo/primitive/size/measure.cpp" -lgmpxx -lgmp -o "$t/measure"
fi
t=$ORBIT_TOOLS
mkdir "$tmp/short"
ln -s "$proof/short/padded.lk" "$tmp/short/padded.lk"
ln -s "$g" "$tmp/short/padded.goal"
bash "$base/lk/countsize.sh" "$tmp" padded
for ed in set strict; do cmp "$tmp/padded-$ed.txt" "$here/$name/padded-$ed.txt"; done
f=$tmp/padded-set
"$t/set-trace" "$g" "$f.lk" 3>"$f.trace"
# Skip cyclic garbage collection while building a large temporary tree.
python3 -c 'import gc,runpy,sys;gc.disable();sys.argv.pop(0);runpy.run_path(sys.argv[0],run_name="__main__")' \
    "$base/tools/tree.py" "$f.trace" "$f.lk" "$tmp/tree.lk" 2 36
src=$repo/primitive/set/setcheck.cpp
g++ -std=c++17 -O2 "$src" -o "$tmp/check"
sed '/^int main(/,$d' "$src" > "$tmp/cost.cpp"
cat "$here/tree_cost.cpp" >> "$tmp/cost.cpp"
sed '/^void countTree(/,$d' "$tmp/cost.cpp" > "$tmp/reduce.cpp"
cat "$here/reduce.cpp" >> "$tmp/reduce.cpp"
g++ -std=c++17 -O2 "$tmp/cost.cpp" -o "$tmp/cost"
g++ -std=c++17 -O2 "$tmp/reduce.cpp" -o "$tmp/reduce"
for which in tree reduced; do
    if [[ $which == reduced ]]; then "$tmp/reduce" "$g" "$tmp/tree.lk" "$tmp/reduced.lk"; fi
    "$tmp/check" "$g" "$tmp/$which.lk"
    "$tmp/cost" "$g" "$tmp/$which.lk" | tee "$tmp/$which-cost.txt"
    cmp "$tmp/$which-cost.txt" "$here/$name/$which-cost.txt"
done
if [[ -f $here/$name/paired-cost.txt ]]; then
    g++ -std=c++17 -O2 -DPAIR_FIRST "$tmp/cost.cpp" -o "$tmp/paired"
    "$tmp/paired" "$g" "$tmp/reduced.lk" | tee "$tmp/paired-cost.txt"
    cmp "$tmp/paired-cost.txt" "$here/$name/paired-cost.txt"
fi
