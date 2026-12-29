#!/bin/bash
# Test only the integration of an intermediate result. The diagnostic
# ends in 1=1 by an additional cut using the goal, with both polarities.
set -euo pipefail
ulimit -s 262144
sourcefile=$1
goal=$2
folder=$3
k=$(wc -l <"$folder/plan.txt")
at="$folder/$k"
tool=${ORBIT_TOOLS:-/tmp/lk6/tools}
read -r s p <"$at/adapter.txt"
if ! test -f "$at/comparison.sxz"; then
    python3 -m leanless.orbit.compare "$sourcefile" "$goal" emit |
        "$tool/link" /dev/stdin "$at" |
        "$tool/shrink" encode "$s" "$p" | xz -T1 -1 -c >"$at/check.sxz"
    mv "$at/check.sxz" "$at/comparison.sxz"
fi
printf '1\n= 1 1\ngoal 2\n' >"$folder/comparison.goal"
python3 -m leanless.orbit.collector "$folder" "$k" >"$folder/comparison.live"
echo "Checking proof, including a cut on the translation of the original intermediate goal"
date -u
{ for ((i=1;i<=k;i++)); do
    xz -dc "$folder/$i/body.sxz"|"$tool/shrink" decode
  done
  xz -dc "$at/comparison.sxz"|"$tool/shrink" decode
} | "$tool/recycle" "$folder/comparison.goal" /dev/stdin "$folder/comparison.live"
date -u
