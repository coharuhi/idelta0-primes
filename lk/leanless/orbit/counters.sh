#!/bin/bash
# Build the auxiliary counting proofs from the lk directory.
set -euo pipefail
ulimit -s 262144
depth=11
jump=jump
options=()
case ${2:-} in
    --short) depth=9; jump=named; options=(--short) ;;
    '') ;;
    *) echo 'usage: counters.sh NEW_DIRECTORY [--short]' >&2; exit 2 ;;
esac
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
python3 -um leanless.orbit.context "$d/frame.lk" "$depth"
check frame
if [[ $depth == 9 ]]; then
    # Keep the new first-crossing certificate separate from the original.
    mkdir -p "$d/certs/narrow"
    (export PYTHONPATH="$PWD"; cd "$d"; python3 -um leanless.scale --short)
    check certs/narrow/scale_logs
fi
for job in logspace:capacity weighted:weights indicator:count "$jump:jump" padded:padded;do
    python3 -um "leanless.orbit.${job%:*}" "${options[@]}"
    check "${job#*:}"
done
python3 -B -m leanless.orbit.claimcount "${options[@]}" certs/log_total_full.goal "$d"/{weights,count,padded}.goal
