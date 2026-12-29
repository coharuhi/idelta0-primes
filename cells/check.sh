#!/usr/bin/env bash
# Small offline check of statements and of the new shared reader proof.
# This never fetches data or replays the separate literal streams.
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=Two-ranks
extra=Moving-digit
goal=../lk/certs/wphp.goal
cmp "$goal" "$base/proofs/wphp.goal"
cmp "$goal" "$extra/wphp.goal"
bash "$base/replay.sh" audit
for d in moved movedpack; do
    PYTHONPATH=$extra/tools python3 "$extra/audit_digit.py" "$goal" \
        "$extra/$d/assumption.goal" "$extra/$d/statement.goal" 2
    python3 "$base/tools/audit_binary.py" "$extra/$d"
done
python3 "$extra/finite.py"
reader=$extra/reader
python3 "$base/tools/audit_reader.py" "$base/proofs/log_total_full.goal" \
    "$base/proofs/reader/statement.goal" "$reader/statement.goal" moving
for edition in strict set; do
    if [[ $edition == strict ]]; then
        source=../lk/leanless/orbit/linecheck.cpp
        expected="OK  108565 inferences, 14 bounded inductions,"
    else
        source=../primitive/set/setcheck.cpp
        expected="OK SET  52809 inferences, 14 bounded inductions,"
    fi
    "${CXX:-g++}" -std=c++17 -O2 "$source" -o "$tmp/$edition"
    xz -dc "$reader/$edition.lk.xz" > "$tmp/$edition.lk"
    "$tmp/$edition" "$reader/statement.goal" "$tmp/$edition.lk" | tee "$tmp/$edition.log"
    grep -Fq "$expected" "$tmp/$edition.log"
done
echo 'The statement audits and both moving-digit reader proofs passed.'
