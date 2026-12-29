#!/bin/bash
# Expand the private interface and short sum laws into a fresh output directory.
# No private opcode is legal in the result.
set -euo pipefail
ulimit -s 262144
sourcefile=$1
folder=$2
tool=${ORBIT_TOOLS:-/tmp/lk6/tools}
mkdir -p "$folder"
cmp "${sourcefile%.lk}.goal" certs/wphp.goal
test ! -e "$folder/plan.txt"
date -u
"$tool/outline" "$sourcefile" "$folder"
cat "$folder/plan.txt"
awk '{sum+=$3+1} END{print "slots",sum; if (sum>1900) exit 1}' "$folder/plan.txt"
n=$(wc -l <"$folder/plan.txt")
bash leanless/orbit/write.sh "$folder" 1 "$n"
bash leanless/orbit/wire.sh "$sourcefile" "$folder"
date -u
