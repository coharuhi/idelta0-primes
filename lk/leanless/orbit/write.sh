#!/bin/bash
# Stream the ordinary textual LK proof through lossless binary and xz filters.
set -euo pipefail
ulimit -s 262144
folder=$1
export ORBIT_TOOLS=${ORBIT_TOOLS:-/tmp/lk6/tools}
export WPHP_WORK=${WPHP_WORK:-/tmp/lk6}
for ((k=$2;k<=$3;k++));do
    at=$folder/$k
    test ! -f "$at/body.sxz"
    mkdir -p "$at"
    if ((k==1));then s=0;p=0
    else read -r s p <"$folder/$((k-1))/adapter.txt";fi
    date -u
    echo "Preparing layer $k"
    python3 -um leanless.orbit.bridge "$folder" "$k" 17 /dev/fd/3 3>&1 1>"$at/writer.log" 2>&1 |
      "$ORBIT_TOOLS/shrink" encode "$s" "$p" |xz -T1 -1 -c >"$at/part.sxz"
    mv "$at/part.sxz" "$at/body.sxz"
    tail -3 "$at/writer.log"
    ls -lh "$at/body.sxz"
    date -u
done
