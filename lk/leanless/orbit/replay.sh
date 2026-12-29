#!/usr/bin/env bash
# Use from an unpacked proof kit. Only binaries in the temporary directory
# are created. The ordinary proof is read through a pipe.
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 262144
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{check,shrink}; rmdir "$tmp"' EXIT
mode=${1:-compact}
cxx=${CXX:-g++}
stream() {
    "$cxx" -std=c++17 -O3 shrink.cpp -o "$tmp/shrink"
    for f in proof/{01..15}.sxz proof/16.sxz; do
        xz -dc "$f" | "$tmp/shrink" decode
    done
}
case "$mode" in
  text) stream; exit ;;
  java)
    python3 claim.py wphp.goal
    stream | java -Dsets=false -XX:ActiveProcessorCount=2 -XX:+UseSerialGC \
      -XX:NewSize=64m -XX:MaxNewSize=96m -Xss128m -Xmx2700m \
      Replay.java wphp.goal /dev/stdin
    exit ;;
  compact) src=recycle.cpp; args=(proof/live.txt); tests=() ;;
  plain|row|estimates|edit) src=linecheck.cpp; args=(); tests=(plain) ;;
  *) echo "usage: bash replay.sh [compact|plain|java|row|estimates|edit|text]" >&2; exit 2 ;;
esac
python3 claim.py wphp.goal
"$cxx" -std=c++17 -O3 "$src" -o "$tmp/check"
if [[ $mode == row ]]; then
    xz -dc row/logrow.lk.xz | "$tmp/check" row/logrow.goal /dev/stdin
    exit
fi
if [[ $mode == edit ]]; then
    python3 claimedit.py row/{orderedrow,editing}.goal
    python3 claimreading.py row/reading.goal
    for name in orderedrow editing reading; do
        echo "Checking $name"
        xz -dc "row/$name.lk.xz" | "$tmp/check" "row/$name.goal" /dev/stdin
    done
    exit
fi
if [[ $mode == estimates ]]; then
    python3 claimcs.py estimates/cs.goal
    python3 claimgram.py estimates/gram.goal
    python3 claimgram.py estimates/bessel.goal combine
    python3 claimpivot.py estimates/pivot.goal
    for name in cs gram bessel pivot; do
        echo "Checking $name"
        xz -dc "estimates/$name.lk.xz" | "$tmp/check" "estimates/$name.goal" /dev/stdin
    done
    exit
fi
python3 reject.py "$tmp/check" "${tests[@]}"
stream | "$tmp/check" wphp.goal /dev/stdin "${args[@]}"
