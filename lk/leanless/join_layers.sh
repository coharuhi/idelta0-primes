#!/bin/bash
# Write both endings. Use separate named pipes for large temporary text files.
set -euo pipefail
k=$1
test "$k" -ge 4 && test "$k" -le 6
r=certs/regular
g=certs/short3
f="$r/$k"
s=certs/large
roots=("$(awk '{print $1}' certs/deeper/core.txt)" 170 "$(tail -3 certs/deeper/close.lk | awk 'NR==1{print $3}')" 68 "$(awk '$1=="bundle"&&$2=="number" {print -$5}' "$g/third.log")" 184)
for ((i=4;i<=k;i++)); do
    read x y < "$r/$i/root.txt"
    roots+=("$x" "$y")
done
mkdir -p "$f/pipe"
cp "$f/links.txt" "$f/adapter.txt" "$f/pipe/"
for t in suffix.lk joint.goal; do
    if ! test -p "$f/pipe/$t"; then mkfifo "$f/pipe/$t"; fi
done
write_tail() {
    "$g/delta" encode <"$f/pipe/suffix.lk" | xz -T1 -1 -c >"$f/suffix.lk.dxz" &
    sub=$!
    "$s/attach" certs/wphp.lk "$f/pipe"
    wait "$sub"
}
write_tail &
suffix=$!
xz -T1 -1 -c <"$f/pipe/joint.goal" >"$f/joint.goal.xz" &
goal=$!
bash leanless/stream_layers.sh "$k" prefix | "$g/close" "$f/pipe" "${roots[@]}"
wait "$goal"
cp "$f/pipe/close.lk" "$f/close.lk"
wait "$suffix"
