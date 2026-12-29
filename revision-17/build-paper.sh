#!/usr/bin/env bash
# Build the paper with Pandoc 3 and pdfLaTeX, without touching the Lean build.
set -euo pipefail
cd "$(dirname "$0")"
paper=idelta0-primes-proof
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
pandoc -f markdown-implicit_figures -t latex --wrap=none \
    --template=../scripts/paper.tex --lua-filter=../scripts/paper.lua \
    "$paper.md" -o "$build/$paper.tex"
(
    cd "$build"
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$paper.tex" > build.log || {
            tail -40 build.log
            exit 1
        }
    done
    if grep -E 'Missing character|Overfull|undefined references|undefined citations|Rerun to get|^!' "$paper.log"; then
        exit 1
    fi
    grep 'Output written' build.log
)
cp "$build/$paper.pdf" "$paper.pdf"
