#!/bin/bash
# Attach the transformed main proof. All references are to earlier syntax
# declarations and to derived sequents. The codec rejects new opcodes.
set -euo pipefail
ulimit -s 262144
sourcefile=$1
if [[ ! -f $sourcefile && -f $sourcefile.gz ]]; then sourcefile=$sourcefile.gz; fi
folder=$2
k=$(wc -l <"$folder/plan.txt")
at="$folder/$k"
tool=${ORBIT_TOOLS:-/tmp/lk6/tools}
read -r s p <"$at/adapter.txt"
test ! -f "$at/suffix.sxz"
python3 -m leanless.orbit.collector "$folder" "$k" >"$folder/live.txt"
emit(){
    if [[ $sourcefile == *.gz ]]; then
        gzip -dc "$sourcefile" | "$tool/link" /dev/stdin "$at"
    else
        "$tool/link" "$sourcefile" "$at"
    fi
}
emit | "$tool/shrink" encode "$s" "$p" | xz -T1 -1 -c >"$at/partial.sxz"
mv "$at/partial.sxz" "$at/suffix.sxz"
ls -lh "$at/suffix.sxz"
