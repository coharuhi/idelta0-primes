#!/bin/bash
# Build the auxiliary counting proofs from the lk directory.
set -euo pipefail
ulimit -s 262144
mkdir "${1:?pass a fresh output directory}"
d=$(realpath "$1")
export WPHP_WORK="$d"
if [[ -z "${ORBIT_TOOLS:-}" ]];then
    export ORBIT_TOOLS="$d/tools"
    bash leanless/orbit/buildtools.sh "$ORBIT_TOOLS"
fi
check() {
    "$ORBIT_TOOLS/linecheck" "$d/$1.goal" "$d/$1.lk"
}
python3 -um leanless.orbit.context "$d/frame.lk" 11
check frame
for job in logspace:capacity weighted:weights indicator:count jump:jump padded:padded;do
    python3 -um "leanless.orbit.${job%:*}"
    check "${job#*:}"
done
python3 -B -m leanless.orbit.claimcount certs/log_total_full.goal "$d"/{weights,count,padded}.goal
