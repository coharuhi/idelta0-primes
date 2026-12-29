#!/bin/bash
# Optional translation from a checked multiset derivation. Use from lk/.
# The original proof and both original checkers are left intact.
set -euo pipefail
ulimit -s 262144
sourcefile=$(realpath "${1:?directory with the multiset proof}")
mkdir "${2:?fresh output directory}"
d=$(realpath "$2")
t=${ORBIT_TOOLS:?point ORBIT_TOOLS to the output of buildtools.sh}
t=$(realpath "$t")
export ORBIT_TOOLS=$t
mkdir "$d/marks" "$d/slicer"
python3 -m leanless.orbit.setwise "$t"
for n in setcompact setcheck setwrite setslice;do
    g++ -std=c++17 -O3 "$t/$n.cpp" -o "$t/$n"
done
python3 -m leanless.orbit.settests "$t/setcheck" plain
python3 -m leanless.orbit.settests "$t/setcompact"
bash leanless/orbit/stream.sh "$sourcefile" |
    "$t/setwrite" certs/wphp.goal /dev/stdin "$sourcefile/live.txt" "$d/marks"
ln -s "$t/setslice" "$d/slicer/slice"
ORBIT_TOOLS="$d/slicer" bash leanless/orbit/slice.sh "$sourcefile" "$d/result" "$d/marks"
bash leanless/orbit/stream.sh "$d/result" |
    "$t/setcompact" certs/wphp.goal /dev/stdin "$d/result/live.txt"
bash leanless/orbit/stream.sh "$d/result" |
    "$t/setcheck" certs/wphp.goal /dev/stdin
date -u
