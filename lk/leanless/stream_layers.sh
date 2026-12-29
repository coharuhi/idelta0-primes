#!/bin/bash
set -euo pipefail
export LC_ALL=C
k=$1
test "$k" -ge 4 && test "$k" -le 6
f=certs/regular
g=certs/short3
decode() {
    xz -dc "$1.lk.dxz" | "$g/delta" decode
}
bash leanless/stream3.sh prefix | sed '$s/$/ '"$(cat "$f/4/carry.txt")"'/'
for ((i=4;i<k;i++)); do
    decode "$f/$i/body" | sed '$s/$/ '"$(cat "$f/$((i+1))/carry.txt")"'/'
done
decode "$f/$k/body"
case "$2" in
    prefix) ;;
    joint) cat "$f/$k/close.lk" ;;
    wphp) decode "$f/$k/suffix" ;;
    *) exit 2 ;;
esac
