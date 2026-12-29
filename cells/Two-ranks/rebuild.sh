#!/usr/bin/env bash
# Optional regeneration from the arithmetic project. For direct replay
# of the distributed certificates run replay.sh instead.
set -euo pipefail
ulimit -s 262144
sources=$(realpath "$1")
out=$(realpath -m "$2")
root=$(cd "$(dirname "$0")" && pwd)
mkdir "$out"
cd "$out"
export PYTHONDONTWRITEBYTECODE=1
unset ORBIT_TOOLS
bash "$root/lk/rebuild.sh" "$sources" prefix 4 radix-slim
export ORBIT_TOOLS=$out/prefix/tools
export PYTHONPATH=$out/prefix/lk
export WPHP_WORK=$out/objects
bash "$root/lk/rectangle.sh" prefix rectangle 4 positive
finish() {
    local d="$1"
    "$ORBIT_TOOLS/linecheck" "$d/short/padded.goal" "$d/short/padded.lk"
    bash "$root/lk/countsize.sh" "$d" padded
    bash "$root/lk/treelike.sh" "$d"
}
mkdir -p php/short transpose/short select/short
python3 "$root/tools/smallphp.py" prefix/short php/short/padded.lk
finish php
python3 "$root/tools/audit_php.py" prefix/lk/certs/log_total_full.goal php/short/padded.goal
python3 "$root/tools/transpose.py" rectangle/short transpose/short/padded.lk
finish transpose
python3 "$root/tools/audit_transpose.py" prefix/lk/certs/log_total_full.goal rectangle/short/padded.goal transpose/short/padded.goal
python3 "$root/tools/select_mask.py" transpose/short select/short/padded.lk
finish select
python3 "$root/tools/audit_select.py" prefix/lk/certs/log_total_full.goal rectangle/short/padded.goal select/short/padded.goal
for item in merge:local agree:pins sampling:sampling bridge:bridge; do
    d=${item%:*}
    mkdir -p "$d/short"
    python3 "$root/cells/${item#*:}.py" "$d/short/padded.lk"
    finish "$d"
done
mkdir -p reader/short decoded/short
python3 -m leanless.orbit.logmono reader/short/mono.lk
"$ORBIT_TOOLS/linecheck" reader/short/mono.goal reader/short/mono.lk
python3 -m leanless.orbit.liftrow reader/short/padded.lk
finish reader
python3 "$root/cells/reader.py" reader/short decoded/short/padded.lk
finish decoded
for item in route bundle light shallow square pair; do
    d=$item
    mkdir -p "$d/short"
    case $item in
        route) prog=route; args=() ;;
        bundle) prog=route; args=(--pack) ;;
        light) prog=low; args=() ;;
        shallow) prog=low; args=(--level 46) ;;
        square) prog=square; args=() ;;
        pair) prog=square; args=(--level 42) ;;
    esac
    python3 "$root/cells/$prog.py" prefix/short/weights.goal "$d/short" "${args[@]}"
    cmp "$d/short/target.goal" prefix/lk/certs/wphp.goal
    degree=3
    if [[ "$prog" == square ]]; then degree=2; fi
    python3 "$root/tools/audit_outer.py" prefix/lk/certs/wphp.goal "$d/short/assumption.goal" "$d/short/padded.goal" "$degree"
    finish "$d"
done
echo "All arithmetic derivations regenerated and replayed."
if [[ -d "$root/proofs" ]]; then
    for d in prefix rectangle php transpose select merge agree sampling bridge reader decoded route bundle light shallow square pair; do
        cmp "$d/short/padded.goal" "$root/proofs/$d/statement.goal"
    done
    echo "All rebuilt goals match the distributed statements."
fi
