#!/bin/bash
# Called from the lk directory after generating leaves, adapter and the link files.
set -euo pipefail
d=certs/large
"$d/attach" certs/wphp.lk "$d"
{
    head -c "$(cat "$d/prefix.bytes")" "$d/leaves.lk"
    cat "$d/adapter.lk" "$d/suffix.lk"
} > "$d/one-layer.lk"
"$d/verify" "$d/S.rule" "$d/G.rule" certs/wphp.goal "$d/one-layer.lk" --wphp
