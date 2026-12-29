#!/bin/bash
# Run in lk/ from the source distribution with the included input proofs.
# The receipt is the rechecked file, regardless of which writer was used.
set -euo pipefail
ulimit -s 262144
test -f certs/wphp.goal
case ${2:-columns} in
  columns) mode=ORBIT_CONTEXT ;;
  context) mode=ORBIT_CONTEXT ;;
  reply) mode=ORBIT_REPLY ;;
  spine) mode=ORBIT_SPINE ;;
  tape) mode=ORBIT_TAPE ;;
  *) echo "choose columns, context, reply, spine or tape" >&2; exit 2 ;;
esac
unset ORBIT_TAPE ORBIT_GUARD ORBIT_REPLY ORBIT_SPINE ORBIT_CONTEXT ORBIT_COLUMNS
export "$mode=1"
if [[ ${2:-columns} == columns ]]; then export ORBIT_COLUMNS=1; fi
mkdir "${1:?supply a fresh output directory}"
d=$(realpath "$1")
export ORBIT_WORK="$d/library" ORBIT_TOOLS="$d/tools" WPHP_WORK="$d/interval"
mkdir "$WPHP_WORK"
cp seeds/{balance,supply}.{lk,goal} "$WPHP_WORK/"
python3 -m leanless.orbit.claim certs/wphp.goal
bash leanless/orbit/buildtools.sh "$ORBIT_TOOLS"
python3 -m leanless.orbit.reject "$ORBIT_TOOLS/linecheck" plain
python3 -m leanless.orbit.reject "$ORBIT_TOOLS/recycle"
python3 -um leanless.orbit.shortindex 15
"$ORBIT_TOOLS/linecheck" "$WPHP_WORK/index15.goal" "$WPHP_WORK/index15.lk"
python3 -um leanless.orbit.impact base
python3 -um leanless.orbit.compile
sourcefile="$ORBIT_WORK/doubling/doubling_full.lk"
bash leanless/orbit/expand.sh "$sourcefile" "$d/raw"
mkdir "$d/marks"
bash leanless/orbit/stream.sh "$d/raw" |
  "$ORBIT_TOOLS/reuse" certs/wphp.goal /dev/stdin "$d/raw/live.txt" "$d/marks"
bash leanless/orbit/slice.sh "$d/raw" "$d/trim" "$d/marks"
bash leanless/orbit/stream.sh "$d/trim" |
  "$ORBIT_TOOLS/recycle" certs/wphp.goal /dev/stdin "$d/trim/live.txt"
date -u
