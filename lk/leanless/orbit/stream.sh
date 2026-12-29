#!/bin/bash
# Decompress a concatenation of ordinary LK lines to stdout.
set -euo pipefail
folder=$1
k=$(wc -l <"$folder/plan.txt")
tool=${ORBIT_TOOLS:-/tmp/lk6/tools}
for ((i=1;i<=k;i++)); do
    xz -dc "$folder/$i/body.sxz"|"$tool/shrink" decode
done
xz -dc "$folder/$k/suffix.sxz"|"$tool/shrink" decode
