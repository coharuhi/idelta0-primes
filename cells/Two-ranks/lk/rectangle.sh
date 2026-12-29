#!/usr/bin/env bash
# Run after rebuild.sh UPSTREAM RADIX 7 radix-finish. Arguments are RADIX
# and a fresh output directory for the two-dimensional certificate.
set -euo pipefail
ulimit -s 262144
radix=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
d=$(realpath -m "$2")
mkdir "$d"
mkdir "$d/short"
cd "$d"
export ORBIT_TOOLS=${ORBIT_TOOLS:-"$radix/tools"}
export WPHP_WORK="$d"
export PYTHONPATH="$radix/lk"
export PYTHONDONTWRITEBYTECODE=1
check() {
    "$ORBIT_TOOLS/linecheck" "$1.goal" "$1.lk"
}
depth=${3:-7}
options=()
if [[ ${4:-} == positive ]];then
    options=(positive)
else
python3 -u "$here/../tools/request.py" req.lk "$radix/short/count.goal"
check req
python3 -u "$here/../tools/request.py" outer.lk "$radix/short/weights.goal"
check outer
fi
# Reuse the generic trimming and tree scripts. "padded" is just their
# standard basename. The audited rectangle theorem retains the log bound.
python3 -u "$here/../tools/rectangle.py" short/padded.lk . "$radix/short" "$depth" "${options[@]}"
check short/padded
python3 "$here/../tools/audit_rectangle.py" "$radix/lk/certs/log_total_full.goal" short/padded.goal "$depth"
bash "$here/countsize.sh" "$d" padded
bash "$here/treelike.sh" "$d"
