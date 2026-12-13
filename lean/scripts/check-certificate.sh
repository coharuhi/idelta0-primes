#!/usr/bin/env bash
# Run after a successful Lake build. Check a fresh export of all ten conclusions.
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
# Export the compiled project once. The same list drives both the export and
# the declaration-presence checks. No archived proof can mask a source change.
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp scripts/nanoda.json "$work/check.json"
mapfile -t names < <(python3 -c 'import json; print(*json.load(open("scripts/nanoda.json"))["pp_declars"], sep="\n")')
test "${#names[@]}" -eq 10
lake env leanexport BoundedPrimes -- "${names[@]}" > "$work/endpoints.ndjson"
test -s "$work/endpoints.ndjson"
(
  cd "$work"
  if [[ "${1:-nanoda}" = nanoda ]]; then
    "$tool" check.json | tee output.txt
    for name in "${names[@]}"; do
      grep -Fq "theorem $name " output.txt || {
        echo "Missing theorem in checker output: $name" >&2
        exit 1
      }
    done
    grep -Eq 'Checked [0-9]+ declarations with no errors' output.txt
  else
    "$tool" --silent --from-export endpoints.ndjson
    echo 'Lean kernel replay passed for the ten conclusions.'
  fi
)
