#!/bin/bash
# At each depth the previous core is retained by an ordinary keep list.
set -euo pipefail
f=certs/regular
g=certs/short3
test -x "$g/delta"
for ((i=$1;i<=$2;i++)); do
    date -u
    out="$f/$i"
    mkdir -p "$out"
    time python3 -u -m leanless.regular "$i" 17 /dev/fd/3 3>&1 1>"$out/writer.log" | "$g/delta" encode | xz -T2 -1 -c >"$out/body.lk.dxz"
    date -u
    tail -3 "$out/writer.log"
done
