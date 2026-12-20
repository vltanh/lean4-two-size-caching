#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -nwE 'sorry|admit|axiom|native_decide|implemented_by' \
    TwoSizeCaching.lean TwoSizeCaching/*.lean Palomar/Solution.lean; then
  exit 1
fi
export OPENBLAS_NUM_THREADS=1
python3 -c "import sys; sys.exit('Enable assertions for these checks') if not __debug__ else None"
python3 scripts/check_encoding.py
python3 scripts/check_solver.py
python3 scripts/verify.py | diff -u scripts/results.csv -
echo "Trace fixtures agree with the recorded results."
