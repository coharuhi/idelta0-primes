#!/bin/bash
set -eo pipefail
f=certs/short3
python3 -m leanless.small_ram "$f"
g++ -std=c++17 -O3 "$f/strict.cpp" -o "$f/strict"
g++ -std=c++17 -O3 "$f/prime_verify.cpp" -o "$f/verify"
date -u
time bash leanless/stream3.sh joint | "$f/strict" "$f/joint.goal" /dev/stdin
date -u
time bash leanless/stream3.sh wphp | "$f/verify" certs/large/S.rule certs/large/G.rule certs/wphp.goal /dev/stdin --wphp
date -u
