#!/usr/bin/env bash
# Use only with a trusted archive. Preserve any existing local builds.
set -euo pipefail
cd "$(dirname "$0")/.."
archive=cache/bounded-primes-v15-linux-x86_64.tgz
if [[ ! -f "$archive" || "$(uname -sm)" != 'Linux x86_64' ]]; then
  echo 'No matching project cache. Lake will build any missing targets.'
  exit 0
fi
if [[ -d .lake/build/lib/lean/BoundedPrimes ]]; then
  echo 'Keeping the existing Lake build. Changed modules will be rebuilt as needed.'
  exit 0
fi
if [[ "$(lean --version)" != "$(cat cache/lean-version.txt)" ]]; then
  echo 'Different Lean toolchain. Skipping the prebuilt project cache.'
  exit 0
fi
sha256sum -c cache/SHA256SUMS
lake unpack "$archive"
