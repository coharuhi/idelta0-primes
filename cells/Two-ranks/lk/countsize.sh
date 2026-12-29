#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
work=$(realpath "$1")
name=$2
f="$work/short/$name"
t=$ORBIT_TOOLS
"$t/shrink" encode 0 0 <"$f.lk" >"$f.bin"
for edition in strict set; do
    if [[ $edition == strict ]]; then
        writer=reuse
        slice=slice
        checker=linecheck
    else
        writer=setwrite
        slice=setslice
        checker=setcheck
    fi
    out="$work/$name-$edition"
    mkdir "$out"
    "$t/$writer" "$f.goal" "$f.lk" /dev/null "$out"
    "$t/$slice" mark "$out" 1 <"$f.bin"
    test "$(head -1 "$out/needed")" = '0 0'
    "$t/$slice" rewrite "$out" 1 <"$f.bin" | "$t/shrink" decode >"$out.lk"
    "$t/$checker" "$f.goal" "$out.lk"
    "$t/$edition-trace" "$f.goal" "$out.lk" 3>&1 1>&2 |
        "$t/measure" full >"$out.txt"
    cat "$out.txt"
done
