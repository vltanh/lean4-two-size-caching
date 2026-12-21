# Offline caching with any two page sizes, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-two-size-caching/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-two-size-caching/actions/workflows/lean.yml?query=branch%3Amain)

How much harder does offline caching become when pages come in two sizes? With one size, an interval linear program finds the optimum. For **any fixed positive integer sizes $a<b$** and **positive integer miss costs $p,q$** fixed by size, the manuscript proves strong NP-completeness. Capacity is part of the input. Every page is requested exactly twice, and the same construction works with forced loading or bypass.

For **arbitrary request traces** with a fixed number of page types, [`Caching.encoding`](TwoSizeCaching/Encoding.lean) gives a linear-size 3-CNF for either policy. Each satisfying assignment specifies exactly which gaps between consecutive requests to a page are retained. Every feasible retention set within budget has exactly one satisfying assignment, even when sizes and prices are part of the input.

[Manuscript (PDF)](docs/paper/main.pdf) · [Manuscript source](docs/paper/) · [Question 1.2 of Folwarczný and Sgall](https://iuuk.mff.cuni.cz/~sgall/ps/hardness_small_pages.pdf#page=3) · [Result map](docs/results.md)

![The selected positions move right as a triple's missing label decreases from 3 to 2 to 1.](docs/figures/states.svg)

*Dark positions represent pages kept between requests. The omitted position represents a color. In a saturated trace the omitted label can only decrease.*

## Definitions

A hit is free. The miss cost $c_z$ of page $z$ is $p$ for size $a$ and $q$ for size $b$. **Forced loading** requires room for the page during service, even if it is evicted immediately. **Bypass** allows the cache to serve a miss without inserting the page.

Let $W=\sum_z c_z$ and let $A$ be the set of pages kept between their requests. Each page is requested twice, so the total cost is

$$
2W-\sum_{z\in A} c_z.
$$

The fault model sets $p=q=1$. The bit model sets $(p,q)=(a,b)$. For sizes $1,2$ the construction uses capacity $8n+3$ on a graph with $n$ vertices. [Definitions](TwoSizeCaching/Defs.lean) · [Trace construction](docs/paper/sections/trace.tex)

## Results

The [Challenge](Palomar/Challenge.lean) states the comparisons in the namespace `Caching`. The [Solution](Palomar/Solution.lean) proves them from the library.

| Declaration | Statement |
| --- | --- |
| `reduction` | The weighted savings threshold in the cut formulation is attainable exactly when the input graph is 3-colorable. |
| `lock` | Nonincreasing omitted labels pass the ordered tests exactly for 3-colorable graphs. |
| `core_credit`, `checks_iff_service` | Snapshot credits equal retained block prices. Guard constraints coincide with serving the literal guard requests. |
| `saturation`, `chain` | Equality forces full snapshots and zero guard loss. Mixed cuts then determine nonincreasing omitted labels. |
| `trace_bound` | The request tally is at most $(108n+8)S$ for $S$ snapshots. |
| `interval_service`, `path` | On ordered request pairs, service is equivalent to interval inequalities. Bypass gives a uniform-capacity path problem with distinct endpoints. |
| `gap_tu`, `state_bound` | The one-size matrix is totally unimodular. Feasible live subsets satisfy width and capacity bounds. |
| `profit_transfer` | A savings approximation gives the same factor for miss cost on traces with one reuse per page. |
| `root_checks`, `level_bound` | The load and savings trees check feasibility and budget. Quadratic cost in the level index sums to linear cost in the leaves. |
| `compress`, `gate_unique` | Bounded comparisons admit small integer weights in fixed dimension. A gap assignment determines a unique extension to the gate clauses. |
| `encoding` | For $N$ requests and $d$ types, the formula has at most $K_d\max(N,1)$ variables and at most that many clauses. Projecting away auxiliary bits gives the bijection. |

Lean proves the reduction on the snapshot and column cuts and the interval characterization on request traces. The [manuscript](docs/paper/main.pdf) supplies the conversion from rows to the full trace, the complexity classifications and the running time analysis for constructing the formula and counting its models. [Scope by result](docs/results.md)

## Proof outline

Give each vertex a pair of triples. Their omitted labels start at three and finish at one. Opening tests force the sum to be at most four. Closing tests force it to be at least four. Monotonicity fixes both labels during the edge tests, which forbid equal colors at adjacent vertices.

| Stage | Lean |
| --- | --- |
| Encode and recover a coloring | [Lock](TwoSizeCaching/Lock.lean), [Reduction](TwoSizeCaching/Reduction.lean) |
| Count credits and bound guard losses | [Blocks](TwoSizeCaching/Blocks.lean), [Guards](TwoSizeCaching/Guards.lean), [Accounting](TwoSizeCaching/Accounting.lean) |
| Follow a left-to-right replacement | [Prefix](TwoSizeCaching/Prefix.lean), [Chain](TwoSizeCaching/Chain.lean), [Transitions](TwoSizeCaching/Transitions.lean) |
| Relate requests to cuts, paths and costs | [Group](TwoSizeCaching/Group.lean), [Path](TwoSizeCaching/Path.lean), [Approximation](TwoSizeCaching/Approximation.lean) |
| Bound states and analyze the one-size program | [Width](TwoSizeCaching/Width.lean), [Integrality](TwoSizeCaching/Integrality.lean) |
| Route gap bits and check signed changes | [GapSteps](TwoSizeCaching/GapSteps.lean), [Circuit](TwoSizeCaching/Circuit.lean) |
| Build the weighted trees | [Compression](TwoSizeCaching/Compression.lean), [Comparison](TwoSizeCaching/Comparison.lean), [Aggregation](TwoSizeCaching/Aggregation.lean) |
| Form clauses and project satisfying assignments | [Clauses](TwoSizeCaching/Clauses.lean), [Encoding](TwoSizeCaching/Encoding.lean) |

## Prior work

[Chrobak et al.](https://doi.org/10.1007/s00453-011-9502-9) proved strong NP-completeness for variable page sizes. [Folwarczný and Sgall](https://doi.org/10.1007/s00453-016-0185-0) restricted sizes to $1,2,3$ and asked about $1,2$. The path corollary answers the corresponding [question of Bonsma, Schulz and Wiese](https://arxiv.org/pdf/1102.3643#page=34) about demands $1,2$. [Literature and formal precedents](docs/prior-work.md)

## Verification

Lean and Mathlib are pinned to `v4.37.1`. Run from the repository root with an active Python environment. [Verification guide](docs/verification.md) · [Experiment results](scripts/results.csv)

```sh
lake exe cache get
lake build
python3 -m pip install -r scripts/requirements.txt
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
TwoSizeCaching/  cut reduction, service rules, path packing and circuit proofs
Palomar/         Challenge, Solution, Comparator configuration and metadata
docs/            manuscript, figures, result map, prior work and verification guide
scripts/         axiom audit, synchronization checks, trace solver and SAT encoder
```

[Library entry point](TwoSizeCaching.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
