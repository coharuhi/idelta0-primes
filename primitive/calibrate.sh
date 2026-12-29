#!/usr/bin/env bash
# Measure a single counter, with both optimization passes and independent replay.
# First install the generator inputs as described in README.md.
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")/../lk"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
t="$d/tools"
export ORBIT_TOOLS="$t" PYTHONDONTWRITEBYTECODE=1
bash leanless/orbit/buildtools.sh "$t"
python3 -m leanless.orbit.setwise "$t"
cmp "$t/setcheck.cpp" ../primitive/set/setcheck.cpp
for tool in setwrite setslice setcheck; do
    g++ -std=c++17 -O3 "$t/$tool.cpp" -o "$t/$tool"
done

for depth in 11 15 17; do
    f="$d/d$depth"
    echo "Original strict proof, depth $depth"
    python3 -m leanless.orbit.context "$f.lk" "$depth"
    "$t/linecheck" "$f.goal" "$f.lk"
    "$t/shrink" encode 0 0 <"$f.lk" >"$f.bin"
    for edition in strict set; do
        echo "Pruned $edition proof, depth $depth"
        if [[ $edition == strict ]]; then
            writer=reuse
            slice=slice
            checker=linecheck
        else
            writer=setwrite
            slice=setslice
            checker=setcheck
        fi
        out="$d/$edition-$depth"
        mkdir "$out"
        # This proof has just one fragment and needs no reclamation plan.
        "$t/$writer" "$f.goal" "$f.lk" /dev/null "$out"
        "$t/$slice" mark "$out" 1 <"$f.bin"
        test "$(head -1 "$out/needed")" = '0 0'
        "$t/$slice" rewrite "$out" 1 <"$f.bin" |
            "$t/shrink" decode |
            "$t/$checker" "$f.goal" /dev/stdin
    done
done
