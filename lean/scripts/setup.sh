#!/usr/bin/env bash
# Run from the extracted archive. Requires Elan, Git, curl and Python 3.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
for cmd in lake lean git curl python3; do
  command -v "$cmd" >/dev/null || { echo "Missing command $cmd" >&2; exit 1; }
done
lean --version
case "${1:-}" in
  "") ;;
  --skip-project-cache) ;;
  *) echo "Usage: bash scripts/setup.sh [--skip-project-cache]" >&2; exit 2 ;;
esac
# Use the manifest as supplied. No lake update or changes to your global Lean default.
# Only the transitive dependencies of the imports used by this revision.
mapfile -t imports < scripts/mathlib-imports.txt
lake exe cache get "${imports[@]}"
# Foundation publishes a separate cache. If unavailable, Lake can compile from source.
if [[ -f .lake/packages/Foundation/lake-cache.toml ]]; then
  LAKE_CONFIG=.lake/packages/Foundation/lake-cache.toml lake cache get \
    --service ffl --package Foundation --repo FormalizedFormalLogic/Foundation \
    --rev 14119ba5988abb0b18853362c94f7cde76673b50 \
    || echo 'Foundation cache unavailable. Trying a source build.' >&2
fi
if [[ "${1:-}" != "--skip-project-cache" ]]; then
  bash scripts/restore-cache.sh
fi
bash scripts/verify.sh --replay
