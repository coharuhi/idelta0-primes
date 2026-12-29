#!/usr/bin/env bash
# The data checkout supplies only bytes. All code and the statement live here.
set -euo pipefail
ulimit -s 262144
root=$(cd "$(dirname "$0")/.." && pwd)
data=$(realpath "${1:?usage: bash primitive/check.sh DATA_DIRECTORY [strict|set]}")
edition=${2:-strict}
src=$root/lk/leanless/orbit
goal=$root/lk/certs/wphp.goal
case "$edition" in
  strict) checker="$src/linecheck.cpp"; tests="$src/reject.py"; expected='OK  115472649' ;;
  set) checker="$root/primitive/set/setcheck.cpp"; tests="$src/settests.py"; expected='OK SET  42463810' ;;
  *) echo 'Choose strict or set' >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{checker,expand,result}; rmdir "$tmp"' EXIT

python3 "$src/claim.py" "$goal"
cd "$data/$edition"
sha256sum --strict -c "$root/primitive/$edition/SHA256SUMS"
"${CXX:-g++}" -std=c++17 -O3 "$checker" -o "$tmp/checker"
"${CXX:-g++}" -std=c++17 -O3 "$src/shrink.cpp" -o "$tmp/expand"
python3 "$tests" "$tmp/checker" plain
# Each fragment has its own two initial reference counts. Fragment 16
# has been split for transport and is one compressed file.
{
  for part in {01..15}.sxz; do
    xz -dc "$part" | "$tmp/expand" decode
  done
  cat 16.sxz.[0-9][0-9][0-9] | xz -dc | "$tmp/expand" decode
} | "$tmp/checker" "$goal" /dev/stdin | tee "$tmp/result"
grep -q "^$expected inferences, 2948 bounded inductions," "$tmp/result"
