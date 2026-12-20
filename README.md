# Offline caching with any two page sizes

[Read the manuscript](two_size_caching.pdf) · [LaTeX source](two_size_caching.tex) · [Verification results](results.csv)

This research draft addresses [Question 1.2 of Folwarczný and Sgall](https://iuuk.mff.cuni.cz/~sgall/ps/hardness_small_pages.pdf). It gives a reduction from graph 3-colorability to exact offline caching for any two fixed positive integer page sizes and any fixed positive integer miss cost per size. Each page occurs exactly twice. The proof covers forced loading and optional bypass, including both the fault and bit models.

The proof is by hand and independent of the Python checks. The repository currently contains the manuscript and reproducible experiments. A Lean formalization is outside the scope of this contribution.

## Build the paper

Use a normal TeX Live installation with AMS-LaTeX, Latin Modern, geometry, hyperref, microtype, booktabs and graphicx. Run `bash build.sh` or compile `two_size_caching.tex` twice with pdfLaTeX. The included vector diagram `states.pdf` suffices. Its optional generator `diagram.py` uses ReportLab and the system DejaVu fonts.

## Reproduce the checks

Python 3.12.16, SciPy 1.17.0 and NumPy 2.3.5 were used. Run with assertions enabled.

```sh
python3 -m pip install -r requirements.txt
python3 check_solver.py
python3 check_encoding.py
OPENBLAS_NUM_THREADS=1 python3 verify.py > reproduced.csv
diff -u results.csv reproduced.csv
```

The solver checks a decision threshold. A HiGHS timeout raises an exception. On slower machines the per-solve limit can be raised in solver.py. A reported infeasibility is numerical evidence. The proof in the paper applies independently.

- `reduction.py` builds sizes, costs, the full request trace, capacity, budget and optional verification hints. It takes no coloring as input. The function `witness` converts a coloring to a set of pages kept between requests. The function `replay` checks loads, hits, total cost and peak usage.
- `solver.py` reconstructs all live intervals from the requests. The binary variable for a page indicates that the page stays through its second request. The model enforces size limits after starts, and under forced service also enforces room for the request in addition to all strictly spanning retained intervals. Every feasible solver output is replayed against the literal trace.
- `verify.py` checks 19 graph and parameter combinations, each under both policies. It uses exhaustive coloring as an independent answer for the graph. It checks both feasible and infeasible traces, and replays the coloring-based witnesses separately. The graph W6 is the five-cycle with a universal hub. W6-e deletes one spoke. The file `results.csv` contains all 38 policy decisions. The 19 instances include 6 negative instances and 13 positive instances.
- `check_solver.py` also compares the generic solver without hints to exhaustive dynamic programming over physical cache states on 100 short traces. For each policy it tests the exact minimum cost and the next smaller integer. All 400 decisions agreed, including 37 traces for which the two policies have different optimum costs.

## Calling the construction

```python
from itertools import combinations
from reduction import reduce_graph
from solver import decide
edges = list(combinations(range(4), 2))
d = reduce_graph(4, edges, a=1, b=2, p=1, q=1)
print(len(d.requests), d.capacity, d.budget)   # 37992 35 19676
print(decide(d, forced=True))                 # False
```

Vertex and page identifiers are zero-based. `a,b` are fixed positive integer sizes in increasing order. `p,q` are the fixed miss costs in the same order. The fault model sets both costs to one. The bit model sets the costs equal to the sizes. The construction uses lcm(p,q) snapshots per row, so large coprime costs can make the literal trace large. The polynomial bound in the paper treats the two costs as constants.

## What the optional cut hints do

For each of several families of cuts, the verifier sweeps the raw trace and records the live pages at each proposed cut. The first two families use cuts at the two guard groups of each snapshot. Other families shift the observation to a boundary between whole triples in each transition. Hints specify only cut indices. They supply no colors, graph edges, selected pages, or asserted right-hand sides.

For one such family let r(i) be the number of its cuts spanned by page i. The verifier checks r(i) <= cost(i). Let h(t) be the number of smallest live pages one can simultaneously fit at cut t. For binary page selection x, the total savings are

    sum_t sum_{i live at t} x(i) + sum_i (cost(i)-r(i)) x(i)
    <= sum_t h(t) + sum_i (cost(i)-r(i)).

The verifier checks that the right side equals the decision target. Thus every solution attaining the target must attain every local bound and must select each page with positive remainder. Each family is checked independently with integer arithmetic. The resulting constraints reduce the MILP size before the numerical decision. Setting use_bounds=False ignores the hints. The first two instances of verify.py do so.

## Linear-size SAT encoding

Theorem 6 allows more than two requests per page. Run the following example to write the generated clauses in DIMACS format.

```python
from encode import encode
cnf, gaps = encode(requests=[0,1,1,0], sizes=[2,1], costs=[2,1],
                   capacity=2, budget=4, forced=False)
with open('cache.cnf','w') as out:
    for line in cnf.dimacs():
        print(line,file=out)
print(gaps)
```

Variable 1 is a constant constrained to true. Gap j has variable j+2, with j starting at zero. Each other variable is the output of a gate and is uniquely determined by the gap variables. In the example the best cost is 4 under bypass and 5 under forced service.

The file `encode.py` uses ordinary binary counters. For bounded sizes and costs its number of variables and clauses is linear in the trace length. Large numerical coefficients can increase that implementation's gate count. The fixed-dimensional compression for arbitrary binary values in Theorem 6 is proved separately in the manuscript. The code generates 3-CNF, leaving the general-purpose counting algorithm to the cited work.

The file `check_encoding.py` tests 60 traces, including repeated requests. It enumerates all choices of retained gaps under both policies at three budgets, evaluates the encoded gates and checks all clauses against literal replay. All 3,666 comparisons agreed. This check uses only the standard library.

## Scope

The input capacity can grow. The theorem concerns exact offline optimization. It makes no assumption about trace distributions and no claim of a constant approximation gap. Theorem 6 uses the 2026 sparse counting algorithm described in the references. No hardness result in the paper depends on an exponential running-time conjecture.
