#!/bin/bash
set -eo pipefail
out=certs/short3
mkdir -p "$out"
g++ -std=c++17 -O3 leanless/delta.cpp -o "$out/delta"
time python3 -u -m leanless.third 17 50 /dev/fd/3 fast parallel 3>&1 1>"$out/third.log" | "$out/delta" encode | xz -T2 -1 -c >"$out/third.lk.dxz"
