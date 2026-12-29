#!/bin/bash
set -euo pipefail
f=certs/regular
python3 -m leanless.packed "$f"
g++ -std=c++17 -O3 "$f/strict.cpp" -o "$f/strict"
g++ -std=c++17 -O3 "$f/prime_verify.cpp" -o "$f/verify"
python3 -m leanless.controls "$f/strict" certs/short3/strict
"$f/strict" certs/narrow/stripes.goal certs/narrow/stripes.lk
"$f/strict" certs/narrow/quarters.goal certs/narrow/quarters.lk
