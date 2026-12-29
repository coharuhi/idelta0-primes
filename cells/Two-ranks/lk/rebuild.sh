#!/usr/bin/env bash
# Run from a checkout with the generator inputs installed.
# Arguments give the upstream checkout root and a fresh output directory.
set -euo pipefail
ulimit -s 262144
source_root=$(realpath "$1")
work=$(realpath -m "$2")
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$work"
tar -C "$source_root" --exclude=lk/regeneration --exclude=__pycache__ -cf - lk | tar -C "$work" -xf -
cd "$work/lk"
cp -r "$here/scaled/"* leanless/
if [[ ${4:-ordinary} == terminal ]]; then cp "$here/finish/reply.py" leanless/orbit/; fi
export PYTHONDONTWRITEBYTECODE=1
if [[ -z "${ORBIT_TOOLS:-}" ]]; then
    export ORBIT_TOOLS="$work/tools"
    bash leanless/orbit/buildtools.sh "$ORBIT_TOOLS"
    python3 -m leanless.orbit.setwise "$ORBIT_TOOLS"
    for tool in setwrite setslice setcheck; do
        g++ -std=c++17 -O3 "$ORBIT_TOOLS/$tool.cpp" -o "$ORBIT_TOOLS/$tool"
    done
    g++ -std=c++17 -O3 "$source_root/primitive/size/measure.cpp" -lgmpxx -lgmp -o "$ORBIT_TOOLS/measure"
    for edition in strict set; do
        src=leanless/orbit/linecheck.cpp
        if [[ $edition == set ]]; then src=$source_root/primitive/set/setcheck.cpp; fi
        python3 "$source_root/primitive/size/trace.py" "$src" >"$ORBIT_TOOLS/$edition-trace.cpp"
        g++ -std=c++17 -O3 "$ORBIT_TOOLS/$edition-trace.cpp" -o "$ORBIT_TOOLS/$edition-trace"
    done
fi
for name in total rules; do
    f=certs/log_"${name}"_full
    PYTHONPATH=$PWD:$PWD/proof/capacity python3 "$here/adjacent.py" "$f.lk" "$name"
    "$ORBIT_TOOLS/linecheck" "$f.goal" "$f.lk"
    "$ORBIT_TOOLS/strict-trace" "$f.goal" "$f.lk" 3>&1 1>&2 |
        "$ORBIT_TOOLS/measure" full >"$work/log-$name.txt"
done
python3 "$here/audit_log.py" certs
python3 "$here/variant.py" "${3:-9}"
if [[ ${4:-ordinary} == radix* ]]; then
    (( $3 <= 9 ))
    cp -r "$here/radix/"* leanless/
    sed -i 's/h=aux_height(u)/h=u/' leanless/orbit/weighted.py
    sed -i "s/LEVELS_LOG=7/LEVELS_LOG=$3/" leanless/scale.py
    sed -i "s/squares(x,5)/squares(x,$(($3-2)))/; s/squares(p,5)/squares(p,$(($3-2)))/" leanless/orbit/logspace.py
    sed -i "s/y=repeat(mul,x,$(($3-3)))/y=repeat(mul,x,$(($3-2)))/; s/power=$((3*2**($3-3))) if short/power=$((3*2**($3-2))) if short/; s/h=add(add(M,mul(r,inc(r))),inc(inc(add(M,M))))/h=u/" leanless/orbit/claimcount.py
    if [[ ${4} == radix-finish ]]; then cp "$here/finish/reply.py" leanless/orbit/; fi
    if [[ ${4} == radix-positive ]]; then cp "$here/positive/context.py" leanless/orbit/; fi
    if [[ ${4} == radix-slim ]]; then cp "$here/slim/context.py" leanless/orbit/; fi
fi
bash leanless/orbit/counters.sh "$work/short" --short
bash "$here/countsize.sh" "$work" padded
bash "$here/treelike.sh" "$work"
python3 -B "$source_root/primitive/counters/check.py" "$work/short/padded.goal" - <"$work/padded-strict.lk"
