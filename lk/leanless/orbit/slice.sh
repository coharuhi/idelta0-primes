#!/bin/bash
# Compute actual reachability before renumbering. Backwards across chunks,
# backwards within each chunk, then rewrite forwards to a new directory.
set -euo pipefail
tool=${ORBIT_TOOLS:-/tmp/lk6/tools}
src=$1
out=$2
state=$3
mkdir -p "$state" "$out"
test ! -e "$out/live.txt"
cp "$src/plan.txt" "$out/"
k=$(wc -l <"$src/plan.txt")
for ((j=1;j<=k;j++));do mkdir -p "$out/$j";done
name(){
    if (( $1<=k ));then echo "$1/body.sxz"
    else echo "$k/suffix.sxz";fi
}
date -u
for ((j=k+1;j>=1;j--));do
    xz -dc "$src/$(name "$j")"|"$tool/slice" mark "$state" "$j"
done
test "$(head -1 "$state/needed")" = '0 0'
date -u
for ((j=1;j<=k+1;j++));do
    file=$(name "$j")
    xz -dc "$src/$file"|"$tool/slice" rewrite "$state" "$j"|xz -T1 -1c >"$out/$file.part"
    mv "$out/$file.part" "$out/$file"
done
for ((j=2;j<=k+1;j++));do cat "$state/$j.hint";done > "$out/live.txt"
date -u
