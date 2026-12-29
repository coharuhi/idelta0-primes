#!/bin/bash
set -euo pipefail
d=certs/large
e=certs/deeper
f=certs/short3
head -c "$(cat "$d/prefix.bytes")" "$d/leaves.lk"
LC_ALL=C sed '$s/$/ 2/' "$d/adapter.lk"
LC_ALL=C sed '$s/$/ '"$(cat "$f/carry.txt")"'/' "$e/nested.lk"
xz -dc "$f/third.lk.dxz" | "$f/delta" decode
case "${1:-}" in
    prefix) ;;
    joint) cat "$f/close.lk" ;;
    wphp) xz -dc "$f/suffix.lk.dxz" | "$f/delta" decode ;;
    *) exit 2 ;;
esac
