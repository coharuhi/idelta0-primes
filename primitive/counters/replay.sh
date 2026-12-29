#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 262144
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check";rmdir "$tmp"' EXIT
mode=${1:-plain}
case $mode in
   plain) "${CXX:-g++}" -std=c++17 -O3 linecheck.cpp -o "$tmp/check" ;;
   python) ;;
   *) echo 'usage: bash replay.sh [plain|python] [padded|count|weights]' >&2; exit 2 ;;
esac
python3 -B claimcount.py log_total_full.goal {weights,count,padded}.goal
if [[ $# -ge 2 ]]; then case $2 in padded|count|weights) files=("$2");; *) exit 2;; esac
else files=(weights count padded);fi
for k in "${files[@]}";do
    echo "$k"
    if [[ $mode == plain ]]; then
        xz -dc "$k.lk.xz" | "$tmp/check" "$k.goal" /dev/stdin
    else
        xz -dc "$k.lk.xz" | python3 -B check.py "$k.goal" -
    fi
done
