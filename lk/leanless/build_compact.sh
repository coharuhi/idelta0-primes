#!/bin/bash
set -euo pipefail
f=${1:-certs/compact}
python3 -m leanless.compact_check "$f"
g++ -std=c++17 -O3 "$f/strict.cpp" -o "$f/strict"
g++ -std=c++17 -O3 "$f/prime_verify.cpp" -o "$f/verify"
python3 -m leanless.controls "$f/strict" certs/regular/strict
"$f/strict" certs/narrow/localtree.goal certs/narrow/localtree.lk
