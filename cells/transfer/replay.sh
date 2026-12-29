#!/usr/bin/env bash
# Build the proof from two small prefix inputs and check the whole result.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "$here/../..")
case=$1
case "$case" in
    packing) audit=audit_packing.py ;;
    digit_step) audit=audit_digit.py ;;
    mask) audit=audit_mask.py ;;
    endpoint) audit=audit_endpoint.py ;;
    drift) audit=audit_drift.py ;;
    freed) audit=audit_freed.py ;;
    agreement) audit=audit_agreement.py ;;
    isolate) audit=audit_isolate.py ;;
    *) echo "Use packing, digit_step, mask, endpoint, drift, freed, agreement or isolate" >&2; exit 2 ;;
esac
if [[ $# == 1 ]]; then
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
else
    out=$(realpath -m "$2")
    mkdir "$out"
fi
mkdir "$out/inputs" "$out/short"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH=$repo/lk
export WPHP_WORK=$out/objects
for item in capacity frame; do
    cp "$here/inputs/$item.goal" "$out/inputs/"
    xz -dc "$here/inputs/$item.lk.xz" > "$out/inputs/$item.lk"
done
c++ -O2 -std=c++17 "$repo/lk/leanless/orbit/linecheck.cpp" -o "$out/check"
target="$here/$case/statement.goal"
python3 "$here/$audit" "$target"
python3 "$here/$case.py" "$out/inputs" "$out/short/padded.lk"
cmp "$target" "$out/short/padded.goal"
"$out/check" "$target" "$out/short/padded.lk"
