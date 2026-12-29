#!/bin/bash
set -euo pipefail
d=certs/large
e=certs/deeper
f=certs/short3
g++ -std=c++17 -O3 leanless/close_many.cpp -o "$f/close"
first=$(awk '{print $1}' "$e/core.txt")
second=$(tail -3 "$e/close.lk" | awk 'NR==1{print $3}')
third=$(awk '$1=="bundle"&&$2=="number" {print -$5}' "$f/third.log")
test "$third" -gt "$second"
bash leanless/stream3.sh prefix | "$f/close" "$f" "$first" 170 "$second" 68 "$third" 184
xz -T2 -1 -c "$f/joint.goal" > "$f/joint.goal.xz"
# Use a private staging directory. Keep the uncompressed suffix off disk.
mkdir -p "$f/pipe"
cp "$f/links.txt" "$f/adapter.txt" "$f/pipe/"
if ! test -p "$f/pipe/suffix.lk"; then mkfifo "$f/pipe/suffix.lk"; fi
("$f/delta" encode < "$f/pipe/suffix.lk" | xz -T2 -1 -c >"$f/suffix.lk.dxz") &
job=$!
"$d/attach" certs/wphp.lk "$f/pipe"
wait "$job"
