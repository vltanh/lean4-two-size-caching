set -e
for round in 1 2; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error two_size_caching.tex >build.log || { tail -32 build.log; exit 1; }
done
grep -E 'Overfull|Warning|Output written' build.log || true
