#!/usr/bin/env bash
# Stream the full strict tree to the stock literal checker.
set -euo pipefail
ulimit -s 262144
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
case ${1:-} in
    seed_action|row_shift|layout|placement|last_digit|requests_lk|padded_rows|survivors|windows) name=$1 ;;
    *) echo "Choose seed_action, row_shift, layout, placement, last_digit, requests_lk, padded_rows, survivors or windows" >&2; exit 2 ;;
esac
dir=$here/$name
expected=$dir/strict.txt
flags=()
if [[ $# -gt 1 ]]; then
    [[ $# == 2 && $2 == --pair-first && -s $dir/paired.txt ]] || {
        echo "No such literal replay for $name" >&2
        exit 2
    }
    flags+=(--pair-first)
    expected=$dir/paired.txt
fi
repo=$(realpath "$here/../..")
base=$repo/cells/Two-ranks
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
goal=$dir/statement.goal
python3 "$here/audit_$name.py" "$goal"
PYTHONPATH=$base/tools python3 - "$goal" "$tmp/expected.bin" <<'PY'
from audit_binary import expand
from pathlib import Path
import sys
Path(sys.argv[2]).write_bytes(expand(sys.argv[1]))
PY
xz -dc "$dir/tree.lk.xz" > "$tmp/tree.lk"
python3 "$repo/primitive/size/trace.py" "$repo/primitive/set/setcheck.cpp" > "$tmp/trace.cpp"
"${CXX:-g++}" -std=c++17 -O2 "$tmp/trace.cpp" -o "$tmp/trace"
"$tmp/trace" "$goal" "$tmp/tree.lk" 3>"$tmp/tree.trace"
"${CXX:-g++}" -std=c++17 -O2 -DSTRICT_LK "$base/literal/flatcheck.cpp" -o "$tmp/flat"
python3 "$base/literal/emit.py" --trim --strict "${flags[@]}" "$tmp/tree.trace" "$tmp/tree.lk" \
    "$goal" "$tmp/generated.bin" | "$tmp/flat" "$tmp/expected.bin" | tee "$tmp/result"
cmp "$tmp/generated.bin" "$tmp/expected.bin"
cmp "$tmp/result" "$expected"
