#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-all} in
  row) python3 -B smallcheck.py logrow;;
  edit) python3 -B smallcheck.py orderedrow editing reading;;
  estimates) python3 -B smallcheck.py cs gram bessel pivot;;
  all) python3 -B smallcheck.py;;
  *) echo 'usage: bash replay.sh [all|row|edit|estimates]' >&2; exit 2;;
esac
