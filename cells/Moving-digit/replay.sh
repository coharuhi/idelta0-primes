#!/bin/bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
if [[ ! -f moved/set.zst ]]; then
    echo "Missing proof data. Run bash cells/prepare.sh from the repository root with a new destination, then use the assembled kit." >&2
    exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export PYTHONPATH=$PWD/tools
python3 finite.py
"${CXX:-g++}" -std=c++17 -O3 literal/flatcheck.cpp -o "$tmp/set"
"${CXX:-g++}" -std=c++17 -O3 -DSTRICT_LK literal/flatcheck.cpp -o "$tmp/strict"
for d in moved movedpack; do
    python3 audit_digit.py wphp.goal "$d/assumption.goal" "$d/statement.goal" 2
    python3 tools/audit_binary.py "$d"
    for m in set strict; do
        zstd -qdc "$d/$m.zst" | "$tmp/$m" "$d/target.bin" | tee "$tmp/result"
        cmp "$tmp/result" "$d/$m.txt"
    done
done
echo 'All four conditional proof streams passed.'
