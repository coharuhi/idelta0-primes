#!/usr/bin/env bash
# Replay the eleven small certificates with this checkout's code.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
data=$(realpath "$1")/extras
(cd "$data" && sha256sum --strict -c "$here/extras.sha256")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/decoder" "$here/counters" "$tmp/"
cp "$data"/decoder/row/*.lk.xz "$tmp/decoder/row/"
cp "$data"/decoder/estimates/*.lk.xz "$tmp/decoder/estimates/"
cp "$data"/counters/*.lk.xz "$tmp/counters/"
python3 -B "$tmp/decoder/smallcheck.py"
python3 -B "$tmp/decoder/records.py"
bash "$tmp/counters/replay.sh"
