#!/usr/bin/env bash
# Build the one-shear manuscript, its addendum and the LK verification guide.
set -euo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for source in lk/leanless/{OneShear,Label,orbit/Guide}.tex; do
    name=$(basename "$source" .tex)
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
        -output-directory="$build" "$source" > "$build/build.log" || {
        tail -40 "$build/build.log"
        exit 1
    }
    if grep -E 'Missing character|Overfull|undefined references|undefined citations|^!' "$build/$name.log"; then
        exit 1
    fi
    grep 'Output written' "$build/build.log"
done
cp "$build/OneShear.pdf" idelta0-primes-proof.pdf
cp "$build/Label.pdf" two-numbers.pdf
cp "$build/Guide.pdf" primitive/guide.pdf
