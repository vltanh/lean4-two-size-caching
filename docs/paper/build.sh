#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex >build.log ||
    { tail -32 build.log; exit 1; }
done
if grep -E 'Overfull|undefined references|undefined citations|LaTeX Warning' build.log; then
  exit 1
fi
grep 'Output written' build.log
