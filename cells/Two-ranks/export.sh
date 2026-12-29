#!/usr/bin/env bash
# Regenerate a literal stream from an untrusted, one-use input tree.
# The same checker validates the generated stream and the original.
set -euo pipefail
ulimit -s 262144
dest=$(realpath -m "$3")
mkdir "$dest"
cd "$(dirname "$0")"
d=$1
m=$2
[[ "$d" =~ ^[a-z]+$ && -f "proofs/$d/set.zst" ]]
flags=()
if [[ "$m" == strict ]]; then
    flags+=(--strict)
    case "$d" in merge|agree|sampling) ;; *) flags+=(--trim);; esac
elif [[ "$m" == set ]]; then
    if [[ "$d" == decoded ]]; then flags+=(--trim); fi
else
    echo "Expected set or strict" >&2
    exit 2
fi
p=proofs/$d
if [[ ! -f "$p/$m.zst" ]]; then
    echo "This theorem has no bundled $m stream. Its expansion could be very large." >&2
fi
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [[ "$m" == strict && "$d" == decoded && "${DIRECT_ZSTD:-0}" == 1 ]]; then
    python3 literal/zipstream.py "$p/tree.trace" "$p/tree.lk" "$p/statement.goal" "$dest/target.bin" "$dest/$m.zst"
else
    python3 literal/emit.py "${flags[@]}" "$p/tree.trace" "$p/tree.lk" "$p/statement.goal" "$dest/target.bin" |
        zstd -3 --long=24 -T2 -c > "$dest/$m.zst"
fi
cmp "$dest/target.bin" "$p/target.bin"
opts=()
if [[ "$m" == strict ]]; then opts+=(-DSTRICT_LK); fi
if [[ "${DIRECT_ZSTD:-0}" == 1 ]]; then
    "${CXX:-g++}" -std=c++17 -O3 "${opts[@]}" literal/compressed.cpp -lzstd -o "$dest/check"
    "$dest/check" "$dest/target.bin" "$dest/$m.zst" | tee "$dest/result.txt"
else
    "${CXX:-g++}" -std=c++17 -O3 "${opts[@]}" literal/flatcheck.cpp -o "$dest/check"
    zstd -qdc "$dest/$m.zst" | "$dest/check" "$dest/target.bin" | tee "$dest/result.txt"
fi
if [[ -f "$p/$m.zst" ]]; then
    python3 tools/compare_counts.py counts.tsv "$d" "$m" "$dest/result.txt"
fi
