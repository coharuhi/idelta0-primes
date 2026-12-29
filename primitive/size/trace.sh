#!/usr/bin/env bash
# Replay the certificate, saving a compressed trace of the sequents.
set -euo pipefail
ulimit -s 262144
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
src=$root/lk/leanless/orbit
data=$(realpath "${1:?usage: bash trace.sh DATA_DIRECTORY strict|set OUTPUT.zst}")
edition=${2:?edition}
out=$(realpath -m "${3:?output}")
case "$edition" in
  strict) checker="$src/linecheck.cpp" ;;
  set) checker="$root/primitive/set/setcheck.cpp" ;;
  *) exit 2 ;;
esac
test ! -e "$out"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{checker,expand,checker.cpp}; rmdir "$tmp"' EXIT
cd "$data/$edition"
sha256sum --strict -c "$root/primitive/$edition/SHA256SUMS"
python3 "$here/trace.py" "$checker" >"$tmp/checker.cpp"
"${CXX:-g++}" -std=c++17 -O3 "$tmp/checker.cpp" -o "$tmp/checker"
"${CXX:-g++}" -std=c++17 -O3 "$src/shrink.cpp" -o "$tmp/expand"
{
    for part in {01..15}.sxz; do
        xz -dc "$part" | "$tmp/expand" decode
    done
    cat 16.sxz.[0-9][0-9][0-9] | xz -dc | "$tmp/expand" decode
} | "$tmp/checker" "$root/lk/certs/wphp.goal" /dev/stdin 3>&1 1>&2 | zstd -1 -T1 -o "$out"
