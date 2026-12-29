#!/usr/bin/env bash
# Compare the raw strict goals. With ORBIT_TOOLS, also re-export the trees.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
base=$here/../Two-ranks
repo=$(realpath "$here/../..")
out=$(realpath -m "$1")
mkdir "$out"
export PYTHONPATH=$repo/lk:$base/cells:$base/tools
export PYTHONDONTWRITEBYTECODE=1
export WPHP_WORK=$out/objects
"${CXX:-g++}" -std=c++17 -O2 "$repo/lk/leanless/orbit/linecheck.cpp" -o "$out/check"
for case in merge design lookup; do
    d="$out/$case"
    mkdir -p "$d/short"
    p="$d/short/padded"
    python3 "$here/$case.py" "$p.lk"
    cmp "$p.goal" "$here/$case/statement.goal"
    "$out/check" "$p.goal" "$p.lk"
    if [[ -n ${ORBIT_TOOLS:-} ]]; then
        bash "$base/lk/countsize.sh" "$d" padded
        bash "$base/lk/treelike.sh" "$d"
        python3 "$base/literal/emit.py" --strict --trim "$d/tree.trace" "$d/tree.lk" "$p.goal" "$d/target.bin" > "$d/strict.bin"
        cmp "$d/target.bin" "$here/$case/target.bin"
        xz -dc "$here/$case/strict.xz" | cmp "$d/strict.bin" -
    fi
done
