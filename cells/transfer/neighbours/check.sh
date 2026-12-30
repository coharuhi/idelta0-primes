#!/usr/bin/env bash
# Run from any directory. The literal path needs no proof generator.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
dir=$(cd "$(dirname "$0")" && pwd)
here=$(dirname "$dir")
repo=$(realpath "$here/../..")
base=$repo/cells/Two-ranks
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH=$repo/lk WPHP_WORK=$tmp/build
proof=neighbours
audit=()
if [[ ${1:-} == --pair ]]; then
    proof=row_pair
    dir=$here/row_pair
    audit=(--pair)
    shift
fi
if (( $# > 1 )); then echo 'Too many arguments' >&2; exit 2; fi
goal=$dir/statement.goal
python3 "$here/audit_neighbours.py" "${audit[@]}" "$goal" "$tmp/expected.bin"
compile() { "${CXX:-g++}" -std=c++17 -O2 "$@"; }

case "${1:-}" in
    --literal|--size)
        xz -dc "$dir/tree.lk.xz" > "$tmp/tree.lk"
        python3 "$repo/primitive/size/trace.py" "$repo/primitive/set/setcheck.cpp" > "$tmp/trace.cpp"
        compile "$tmp/trace.cpp" -o "$tmp/trace"
        "$tmp/trace" "$goal" "$tmp/tree.lk" 3>"$tmp/tree.trace"
        if [[ $1 == --size ]]; then
            PYTHONPATH=$base/literal:$base/tools python3 - "$tmp/tree.trace" "$tmp/tree.lk" <<'PYTHON'
import sys
import emit, strict, trim
from tree import Proof

p = Proof(*sys.argv[1:])
trim.run(p)
steps, sequents, args = strict.expand(p, None, None, emit.tag, emit.small, stats_only=True)
print(f"Projected literal strict tree: {steps} inferences, {sequents} sequent tokens, {args} argument tokens")
PYTHON
            exit 0
        fi
        compile -DSTRICT_LK "$base/literal/flatcheck.cpp" -o "$tmp/flat"
        python3 "$base/literal/emit.py" --trim --strict "$tmp/tree.trace" "$tmp/tree.lk" \
            "$goal" "$tmp/generated.bin" | "$tmp/flat" "$tmp/expected.bin" | tee "$tmp/result"
        cmp "$tmp/generated.bin" "$tmp/expected.bin"
        cmp "$tmp/result" "$dir/strict.txt"
        ;;
    ''|--rebuild)
        mkdir "$tmp/build" "$tmp/short"
        xz -dc "$here/inputs/capacity.lk.xz" > "$tmp/capacity.lk"
        python3 "$here/design.py" "$tmp/build/design.lk"
        python3 "$here/$proof.py" "$tmp/capacity.lk" "$tmp/short/padded.lk" "$tmp/build"
        cmp "$goal" "$tmp/short/padded.goal"
        compile "$repo/lk/leanless/orbit/linecheck.cpp" -o "$tmp/check"
        "$tmp/check" "$goal" "$tmp/short/padded.lk"
        if [[ ${1:-} == --rebuild ]]; then
            : "${ORBIT_TOOLS:?Set ORBIT_TOOLS to the absolute path of the compiled orbit tools}"
            bash "$base/lk/countsize.sh" "$tmp" padded
            bash "$base/lk/treelike.sh" "$tmp"
            for report in padded-strict padded-set tree; do
                cmp "$tmp/$report.txt" "$dir/$report.txt"
            done
            xz -dc "$dir/tree.lk.xz" | cmp "$tmp/tree.lk" -
        fi
        ;;
    *) echo "Usage: bash check.sh [--pair] [--size|--literal|--rebuild]" >&2; exit 2 ;;
esac
