#!/usr/bin/env bash
# Self-contained check. The replay does not run the derivation generators.
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
what=${1:-quick}
mode=${2:-both}
if [[ "$what" != audit && ! -f proofs/merge/set.zst ]]; then
    echo "Missing proof data. Run bash cells/prepare.sh from the repository root with a new destination, then use the assembled kit." >&2
    exit 2
fi
case $mode in set|strict|both) ;; *) echo "Use set, strict or both" >&2; exit 2;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
build() {
    local m=$1
    local opts=()
    if [ "$m" == strict ]; then opts=(-DSTRICT_LK); fi
    "${CXX:-g++}" -std=c++17 -O3 "${opts[@]}" literal/flatcheck.cpp -o "$tmp/$m"
    if [ "$m" == strict ]; then
        python3 literal/tests.py "$tmp/$m" --strict
    else
        python3 literal/tests.py "$tmp/$m"
    fi
    if [[ "${DIRECT_ZSTD:-0}" == 1 ]]; then
        "${CXX:-g++}" -std=c++17 -O3 "${opts[@]}" literal/compressed.cpp -lzstd -o "$tmp/direct-$m"
    fi
}
if [[ "$what" == audit || "$what" == all ]]; then
    python3 lk/audit_log.py proofs
    python3 tools/audit_reader.py proofs/log_total_full.goal proofs/reader/statement.goal proofs/decoded/statement.goal
    python3 tools/audit_records.py proofs
    python3 tools/audit_prefix.py --short proofs/log_total_full.goal proofs/weights.goal proofs/count.goal proofs/prefix/statement.goal
    python3 tools/audit_php.py proofs/log_total_full.goal proofs/php/statement.goal
    for script in transpose select; do
        python3 "tools/audit_$script.py" proofs/log_total_full.goal proofs/rectangle/statement.goal "proofs/$script/statement.goal"
    done
    for d in route bundle light shallow square pair; do
        deg=3
        if [[ "$d" == square || "$d" == pair ]]; then deg=2; fi
        python3 tools/audit_outer.py proofs/wphp.goal "proofs/$d/assumption.goal" "proofs/$d/statement.goal" "$deg"
    done
    python3 experiments/cell_test.py
    python3 experiments/encoding_test.py
fi
case "$what" in
    audit) python3 tools/audit_binary.py proofs/*/; exit 0 ;;
    quick) cases="merge agree bridge square" ;;
    all) cases=$(awk -F '\t' 'NR>1 && $2=="set"{print $1}' counts.tsv) ;;
    *) [[ "$what" =~ ^[a-z]+$ && -f "proofs/$what/set.zst" ]] || { echo "Unknown theorem $what" >&2; exit 2; }; cases=$what ;;
esac
for m in set strict; do
    if [[ "$mode" == "$m" || "$mode" == both ]]; then build "$m"; fi
done
runs=0
for d in $cases; do
    p=proofs/$d
    python3 tools/audit_binary.py "$p"
    for m in set strict; do
        if [[ "$mode" != "$m" && "$mode" != both ]]; then continue; fi
        if [[ ! -f "$p/$m.zst" ]]; then echo "$d has no distributed $m stream"; continue; fi
        echo "Replaying $d ($m)"
        if [[ "${DIRECT_ZSTD:-0}" == 1 ]]; then
            "$tmp/direct-$m" "$p/target.bin" "$p/$m.zst" | tee "$tmp/out"
        else
            zstd -qdc "$p/$m.zst" | "$tmp/$m" "$p/target.bin" | tee "$tmp/out"
        fi
        python3 tools/compare_counts.py counts.tsv "$d" "$m" "$tmp/out"
        runs=$((runs+1))
    done
done
if [[ $runs == 0 ]]; then echo "No requested stream found" >&2; exit 2; fi
echo "$runs literal replays passed."
