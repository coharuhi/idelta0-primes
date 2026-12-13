#!/usr/bin/env bash
# Check a closed proof export without building or loading the project oleans.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-nanoda}" in
  nanoda)
    tool="${NANODA_BIN:-$(command -v nanoda_bin || true)}"
    if [[ -z "$tool" ]] && command -v lean >/dev/null; then
      tool="$(lean --print-prefix)/bin/nanoda_bin"
    fi
    if [[ ! -x "$tool" ]]; then
      echo 'Set NANODA_BIN to the path of nanoda_bin or use bash scripts/check-certificate.sh lean.' >&2
      exit 1
    fi
    tool="$(realpath "$tool")"
    ;;
  lean)
    tool="$(lean --print-prefix)/bin/leanchecker"
    ;;
  *) echo "Usage: bash scripts/check-certificate.sh [nanoda|lean]" >&2; exit 2 ;;
esac
(
  cd certificate
  sha256sum -c SHA256SUMS
)
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
gzip -dc certificate/endpoints.ndjson.gz > "$work/endpoints.ndjson"
cp certificate/check.json "$work/"
(
  cd "$work"
  if [[ "${1:-nanoda}" = nanoda ]]; then
    "$tool" check.json | tee output.txt
    for n in primes_target unbounded_primes_idelta0 primes_expanded prime_bound_idelta0 pigeon_idelta0 double_pigeonhole_idelta0; do
      grep -Fq "theorem FFL.FirstOrder.Arithmetic.BoundedPrimes.$n " output.txt || {
        echo "Missing theorem in checker output: $n" >&2; exit 1; }
    done
    grep -Eq 'Checked [0-9]+ declarations with no errors' output.txt
  else
    "$tool" --from-export endpoints.ndjson
  fi
)

