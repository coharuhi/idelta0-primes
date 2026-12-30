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
    terminal|compact_paths|applied|collision) ;;
    *) echo "Choose terminal, compact_paths, applied or collision" >&2; exit 2 ;;
esac
ratio=${3:-2}
minimum=${4:-36}
variant=0
case "$name $ratio $minimum" in
    *" 2 36") ;;
    "applied 1 16"|"applied 3 36"|"applied 5 90") variant=1 ;;
    *) echo "Unsupported cut parameters" >&2; exit 2 ;;
esac
spec=terminal
if [[ $name == collision ]]; then spec=collision; fi
g="$here/$spec/statement.goal"
cmp "$g" "$proof/short/padded.goal"
python3 "$here/audit_$spec.py" "$g"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=$repo/cells/Two-ranks
if [[ -z ${ORBIT_TOOLS:-} ]]; then
    export ORBIT_TOOLS="$tmp/tools"
    t=$ORBIT_TOOLS
    mkdir "$t"
    (
        cd "$repo/lk"
        # Build just the trimming utilities. No linking, attachment or
        # certificate generation is needed to measure an existing replay.
        sed 's/4096/8192/g;s/j<12/j<13/g;s/j=11/j=12/g;s/n=128/n=256/g;s/128 words/256 words/' \
            leanless/compact.hpp > "$t/compact.hpp"
        python3 -m leanless.blocks_check "$t/sources"
        sed 's/4096/8192/g;s/Map=array<U,8>/Map=array<U,16>/' \
            "$t/sources/strict.cpp" > "$t/strict.cpp"
        for p in collector redirect setwise; do python3 -m leanless.orbit."$p" "$t"; done
        cp leanless/orbit/{slice,linecheck}.cpp "$t/"
    )
    for n in reuse slice linecheck shrink setwrite setslice setcheck; do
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
    "$base/tools/tree.py" "$f.trace" "$f.lk" "$tmp/tree.lk" "$ratio" "$minimum"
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
    if (( !variant )); then cmp "$tmp/$which-cost.txt" "$here/$name/$which-cost.txt"; fi
done
if [[ -f $here/$name/paired-cost.txt ]]; then
    g++ -std=c++17 -O2 -DPAIR_FIRST "$tmp/cost.cpp" -o "$tmp/paired"
    "$tmp/paired" "$g" "$tmp/reduced.lk" | tee "$tmp/paired-cost.txt"
    if (( variant )); then
        awk -v key="parameters $ratio $minimum" '/^parameters /{active=($0==key); next} active' \
            "$here/$name/cut-choices.txt" > "$tmp/reference"
        cat "$tmp/tree-cost.txt" "$tmp/reduced-cost.txt" "$tmp/paired-cost.txt" | cmp - "$tmp/reference"
    else
        cmp "$tmp/paired-cost.txt" "$here/$name/paired-cost.txt"
    fi
fi
