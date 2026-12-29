#!/bin/bash
# Test only the indicated prefix. The last line proves 1=1.
# This checks local inference correctness without claiming a WPHP conclusion.
set -euo pipefail
ulimit -s 262144
folder=$1
k=$2
tool=${ORBIT_TOOLS:-/tmp/lk6/tools}
python3 -m leanless.orbit.collector "$folder" "$k" >"$folder/$k/probe.live"
printf '1\n= 1 1\ngoal 2\n' >"$folder/$k/probe.goal"
read -r s p <"$folder/$k/adapter.txt"
date -u
{ for ((i=1;i<=k;i++)); do
    xz -dc "$folder/$i/body.sxz"|"$tool/shrink" decode
  done
  printf '1\nrefl %s\nend %s\n' "$((s+1))" "$((p+1))"
} | "$tool/recycle" "$folder/$k/probe.goal" /dev/stdin "$folder/$k/probe.live"
date -u
