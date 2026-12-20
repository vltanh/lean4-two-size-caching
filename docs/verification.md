# Verification

## Lean

Run from the repository root with Elan, Python and bubblewrap on Linux. The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin Lean and Mathlib to `v4.37.1`.

| Command | Check |
| --- | --- |
| `lake exe cache get` | Fetch Mathlib's compiled modules. |
| `lake build` | Compile the library, [Challenge](../Palomar/Challenge.lean) and [Solution](../Palomar/Solution.lean). |
| `lake env lean scripts/Audit.lean` | Inspect declarations in the proof modules and Solution, including private helpers. Record the compared names in `.lake/compared.txt`. |
| `python3 scripts/check_sync.py` | Verify the shared definitions, statements, audit imports, target names, metadata alignment and result map. |
| `lake env lake comparator --config=Palomar/comparator.json` | Compare the exported statements and replay the solution with Lean and NanoDa. |

The deliberate `sorry` proofs are confined to the Challenge. The audit permits `propext`, `Classical.choice` and `Quot.sound`. The standalone Challenge imports Mathlib. Its definitions come from [Defs.lean](../TwoSizeCaching/Defs.lean). To regenerate the statement file and Comparator configuration from the definitions and Solution, run `python3 scripts/check_sync.py --write` and inspect the diff.

## Reproducing the experiments

Use Python 3.12 or later with assertions enabled. The graph verifier runs SciPy's HiGHS backend. The CNF check needs only the standard library.

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r scripts/requirements.txt
bash scripts/check.sh
```

| Driver | Reference | Comparison |
| --- | --- | --- |
| [check_solver.py](../scripts/check_solver.py) | Dynamic programming over physical cache contents | Test the exact optimum and the next smaller budget with the unassisted MILP under each policy. |
| [check_encoding.py](../scripts/check_encoding.py) | Exhaustive gap assignments with repeated requests and direct replay | Evaluate every gate, check clause width and compare satisfaction with the physical capacity and budget tests. |
| [verify.py](../scripts/verify.py) | Exhaustive graph coloring | Reconstruct the live columns, verify block credits, mark ordering, guard sizes and request tally. Replay coloring witnesses, solve both policies and compare output byte for byte with [results.csv](../scripts/results.csv). |

The CSV records input sizes `a,b`, prices `p,q`, capacity, request count, budget, graph colorability, use of cut bounds, the solver decisions and peak load under forced service. `W6` has a five-cycle and a universal hub. `W6-e` omits a spoke. `K4-e` omits one edge. An empty witness field means the graph has no proper coloring.

### A trace and a budget

Run these examples from the repository root with `PYTHONPATH=scripts`. Page and vertex identifiers start at zero.

```python
from itertools import combinations
from reduction import reduce_graph
from solver import decide

edges = list(combinations(range(4), 2))
trace = reduce_graph(4, edges, a=1, b=2, p=1, q=1)
assert (len(trace.requests), trace.capacity, trace.budget) == (37992, 35, 19676)
assert not decide(trace, forced=True)
```

[reduction.py](../scripts/reduction.py) builds the trace without a coloring. For a colorable graph, `witness` maps colors to pages and `replay` computes actual cost and peak occupancy. The number of snapshots per row is the least common multiple of $p$ and $q$. Large coprime prices can therefore make the trace long.

[solver.py](../scripts/solver.py) recovers intervals from requests. At each service it removes the incoming selection before checking whether the current page fits. A feasible assignment must pass replay. Infeasibility is a numerical result. A timeout raises an exception. Pass `seconds=` to `decide` to change the per-solve limit.

### Cut bounds

A hint specifies only cut indices. For one family of cuts, let $r_i$ be the number spanned by page $i$ and $h_t$ the maximum number of live pages fitting at cut $t$, computed by taking the smallest pages first. The verifier checks $r_i\le c_i$ for every price $c_i$. For selection bits $x_i$,

$$
\sum_i c_i x_i
=\sum_t\sum_{i\text{ live at }t}x_i+\sum_i(c_i-r_i)x_i
\le\sum_t h_t+\sum_i(c_i-r_i).
$$

If the right side equals the target, every cut saturates and every page with positive remainder is selected. The verifier checks each family separately. `use_bounds=False` omits these constraints.

### DIMACS output

```python
from encode import encode

cnf, gaps = encode([0, 1, 1, 0], [2, 1], [2, 1], 2, 4, forced=False)
for line in cnf.dimacs():
    print(line)
```

Variable 1 is true. Gap $j$ uses variable $j+2$ in the returned order, starting at zero. Remaining variables are gate outputs. The example has optimum four with bypass and five under forced service. The [encoder](../scripts/encode.py) uses the input coefficients directly. The [manuscript](paper/sections/encoding.tex) treats binary weights at fixed dimension.

## Palomar

| Field | Value |
| --- | --- |
| Repository | [vltanh/lean4-two-size-caching](https://github.com/vltanh/lean4-two-size-caching) |
| Project root | `.` |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Formalization metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Statement and proof modules | `Palomar.Challenge` and `Palomar.Solution` |

The [manual preflight](../.github/workflows/palomar-preflight.yml) runs the [pinned verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92) on the public commit selected for the workflow. Its report applies to that commit. The [local checks](../.github/workflows/lean.yml) cover the repository's build, examples, axiom audit and comparison.
