#!/bin/bash
# Called from lk after the second-layer proof and the two sets of links exist.
set -euo pipefail
d=certs/large
e=certs/deeper
"$d/attach" certs/wphp.lk "$e"
bash leanless/stream.sh prefix | "$e/joint" "$e" "$(awk '$1=="bundle"&&$2=="number" {print $3}' "$1")"
