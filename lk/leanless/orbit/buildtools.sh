#!/bin/bash
# Increase the range of variable names for hygienic, ordinary binders.
set -euo pipefail
out=${1:-/tmp/lk6/tools}
mkdir -p "$out"
sed 's/4096/8192/g;s/j<12/j<13/g;s/j=11/j=12/g;s/n=128/n=256/g;s/128 words/256 words/' leanless/compact.hpp >"$out/compact.hpp"
sed 's/,11,true/,12,true/g;s/\[128\]/[256]/g' leanless/fastwriter.cpp >"$out/fastwriter.cpp"
g++ -std=c++17 -O3 -fPIC -shared $(python3-config --includes) "$out/fastwriter.cpp" -o "$out/_writer.so"
python3 -m leanless.blocks_check "$out/sources"
sed 's/4096/8192/g;s/Map=array<U,8>/Map=array<U,16>/' "$out/sources/strict.cpp" > "$out/strict.cpp"
g++ -std=c++17 -O3 "$out/strict.cpp" -o "$out/strict"
sed 's/if(op!="S")/if(op!="S"\&\&op!="G")/;s/op=="sum"\&\&calls/(op=="sum"||op=="wide")\&\&calls/' leanless/attach.cpp >"$out/attach.cpp"
g++ -std=c++17 -O3 "$out/attach.cpp" -o "$out/attach"
sed -e 's/FILE \*dest=fopen.*/FILE *dest=stdout;/' -e 's/cout<</cerr<</g' "$out/attach.cpp" >"$out/link.cpp"
for n in outline shrink slice linecheck; do
    g++ -std=c++17 -O3 "leanless/orbit/$n.cpp" -o "$out/$n"
done
g++ -std=c++17 -O3 "$out/link.cpp" -o "$out/link"
python3 -m leanless.orbit.collector "$out"
g++ -std=c++17 -O3 "$out/recycle.cpp" -o "$out/recycle"
python3 -m leanless.orbit.redirect "$out"
g++ -std=c++17 -O3 "$out/reuse.cpp" -o "$out/reuse"
