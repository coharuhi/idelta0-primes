#!/bin/bash
set -eu
mkdir -p certs/third
g++ -std=c++17 -O3 -fPIC -shared $(python3-config --includes) leanless/fastwriter.cpp -o certs/third/_writer.so
