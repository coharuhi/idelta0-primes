#!/usr/bin/env bash
# Build and measure the original strict counter and the 512-level variant.
# The same goal is used after both pruning passes.
set -euo pipefail
ulimit -s 262144
here=$(cd "$(dirname "$0")" && pwd)
d=$(realpath -m "${1:?pass a fresh output directory}")
mkdir "$d"
cd "$here/../../lk"
export ORBIT_TOOLS="$d/tools" PYTHONDONTWRITEBYTECODE=1
t=$ORBIT_TOOLS
bash leanless/orbit/buildtools.sh "$t"
python3 -m leanless.orbit.setwise "$t"
cmp "$t/setcheck.cpp" "$here/../set/setcheck.cpp"
for tool in setwrite setslice setcheck; do
    g++ -std=c++17 -O3 "$t/$tool.cpp" -o "$t/$tool"
done
g++ -std=c++17 -O3 "$here/measure.cpp" -lgmpxx -lgmp -o "$t/measure"
for edition in strict set; do
    src=leanless/orbit/linecheck.cpp
    if [[ $edition == set ]]; then src=$here/../set/setcheck.cpp; fi
    python3 "$here/trace.py" "$src" >"$t/$edition-trace.cpp"
    g++ -std=c++17 -O3 "$t/$edition-trace.cpp" -o "$t/$edition-trace"
done
inspect() {
    local edition=$1 goal=$2 proof=$3 output=$4
    "$t/$edition-trace" "$goal" "$proof" 3>&1 1>&2 |
        "$t/measure" full > "$output"
    cat "$output"
}
bash leanless/orbit/counters.sh "$d/original"
inspect strict "$d/original/padded.goal" "$d/original/padded.lk" "$d/original.txt"
bash leanless/orbit/counters.sh "$d/short" --short
for name in frame padded; do
    f="$d/short/$name"
    inspect strict "$f.goal" "$f.lk" "$d/$name-raw.txt"
    "$t/shrink" encode 0 0 <"$f.lk" >"$f.bin"
    for edition in strict set; do
        if [[ $edition == strict ]]; then
            writer=reuse
            slice=slice
            checker=linecheck
        else
            writer=setwrite
            slice=setslice
            checker=setcheck
        fi
        out="$d/$name-$edition"
        mkdir "$out"
        "$t/$writer" "$f.goal" "$f.lk" /dev/null "$out"
        "$t/$slice" mark "$out" 1 <"$f.bin"
        test "$(head -1 "$out/needed")" = '0 0'
        "$t/$slice" rewrite "$out" 1 <"$f.bin" | "$t/shrink" decode >"$out.lk"
        "$t/$checker" "$f.goal" "$out.lk"
        inspect "$edition" "$f.goal" "$out.lk" "$out.txt"
    done
done
cmp "$here/padded.goal" "$d/short/padded.goal"
python3 -B "$here/../counters/check.py" "$here/padded.goal" - < "$d/padded-strict.lk"
for report in original {frame,padded}-{raw,strict,set}; do
    echo "$report.txt"
    cat "$d/$report.txt"
done > "$d/counter-results.txt"
diff -u "$here/counter-results.txt" "$d/counter-results.txt"
