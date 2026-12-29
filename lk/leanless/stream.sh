#!/bin/bash
# Stream the full primitive prefix, optionally followed by either conclusion.
set -euo pipefail
d=certs/large
e=certs/deeper
head -c "$(cat "$d/prefix.bytes")" "$d/leaves.lk"
# Carry the one identity needed to print the lower graph in the next proof.
LC_ALL=C sed '$s/$/ 2/' "$d/adapter.lk"
cat "$e/nested.lk"
case "${1:-}" in
    prefix) ;;
    joint) cat "$e/close.lk" ;;
    wphp) cat "$e/suffix.lk" ;;
    *) exit 2 ;;
esac
