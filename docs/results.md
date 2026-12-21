# Result map

The numbering follows the [manuscript](paper/main.pdf). Names beginning with `Caching.` are the [Comparator targets](../Palomar/Solution.lean). The [library](../TwoSizeCaching.lean) uses the namespace `TwoSizeCaching`.

## Theorem 1 and the reduction

| Manuscript | Lean result | Scope |
| --- | --- | --- |
| [Theorem 1](paper/sections/introduction.tex) | [`Caching.reduction`](../TwoSizeCaching/Reduction.lean) | For positive integer sizes $a<b$, positive integer prices $p,q$ and either policy, set the row length to the least common multiple of $p$ and $q$. Then `Meets` holds exactly when the graph is 3-colorable. |
| [Lemma 2](paper/sections/tests.tex) | [`Caching.lock`](../TwoSizeCaching/Lock.lean) | Every passing monotone sequence yields a coloring. A coloring gives constant passing labels. |
| [Savings and intervals](paper/sections/trace.tex) | [`savings` and `Caching.interval_service`](../TwoSizeCaching/Path.lean) | A permutation of ordered request pairs induces the hit and retention events. The bill plus savings is $2W$. Forced service counts the current page once. |
| [Blocks and prices](paper/sections/trace.tex) | [`Caching.core_credit`](../TwoSizeCaching/Blocks.lean) | For every positive period dividing the row length, summing the selected columns over snapshots counts the price of each retained block exactly once. |
| [Guard groups](paper/sections/trace.tex) | [`Caching.checks_iff_service`](../TwoSizeCaching/Group.lean) | The capacity test at a mark is equivalent to serving each guard group in order, including partial selections under forced service. |
| [Lemma 3](paper/sections/threshold.tex) | [`room`, `excess`, `Caching.saturation`](../TwoSizeCaching/Guards.lean), [`tight`, `paid`](../TwoSizeCaching/Accounting.lean) | Each excess selection costs at least one guard in each group. The total bound forces all guards and exactly $4n$ selected positions at every snapshot. |
| [Lemma 4](paper/sections/threshold.tex) | [`prefix_state`, `state_mono`](../TwoSizeCaching/Prefix.lean), [`Caching.chain`](../TwoSizeCaching/Chain.lean) | The boundary counts of complete triples stay fixed between the endpoint rows. Within each triple the missing position can only move left. |
| [Reverse direction](paper/sections/threshold.tex) | [`mix_pass`](../TwoSizeCaching/Transitions.lean), [`encode`](../TwoSizeCaching/Reduction.lean) | The coloring witness selects a light page whenever both are live. The corresponding cuts fit even under forced service. |
| [Size estimate](paper/sections/threshold.tex) | [`Caching.trace_bound`](../TwoSizeCaching/Blocks.lean) | The formula for $P$ core pages satisfies $2P+8(2P+S)\le(108n+8)S$. The actual tally is checked on the [fixtures](../scripts/verify.py). |

### Reading the cut formulation

The graph is an indexed family of loopless edges. Repeated edges are allowed. The paper labels positions $1,2,3$ and the code uses `Fin 3`, so a complementary pair sums to two in Lean. Both endpoint rows offer exactly the columns of the corresponding endpoint state. Intermediate rows offer all columns. A block keeps one decision bit throughout its lifetime.

[`Meets`](../TwoSizeCaching/Defs.lean) subtracts the full guard savings from the target and charges the loss of each unselected guard. It indexes snapshots and every prefix boundary separately, including unchanged configurations and the final stationary step. In the literal trace a mark follows each core request and each snapshot. At equality every guard hits, so repeated checks of a configuration have zero debit. A boundary without a new request has the same configuration as the preceding mark. Intermediate ends, initial starts and final ends restrict the adjacent configuration to a subset of its columns. [`restrict_cut`](../TwoSizeCaching/Cuts.lean) proves that such a restriction preserves the full-guard rule.

The conversion of the complete row construction into a permutation of paired requests and its polynomial running time are arguments in the paper. The formal comparison separates that construction from the theorem about arbitrary permutations. It makes no assertion about the cost of a suboptimal physical schedule under duplicate marks. The NP-completeness conclusion uses the NP-hardness of 3-colorability and polynomial certificate verification. Fixed rational prices follow in the paper by clearing denominators. Taking consecutive large sizes makes $b/a$ approach one, and increasing $n$ with fixed sizes makes $b/C$ approach zero.

## Optimization and Corollary 5

| [Section 5](paper/sections/consequences.tex) | Lean result | Interpretation |
| --- | --- | --- |
| One size | [`Caching.gap_tu`](../TwoSizeCaching/Width.lean), [`binary_gaps`](../TwoSizeCaching/Integrality.lean) | The interval matrix with signed unit bounds is totally unimodular. A basic solution with integral right side in the unit box is binary. The LP algorithm and attainment argument are external. |
| Corollary 5 | [`Caching.path`](../TwoSizeCaching/Path.lean) | For any ordered request pairs, optional feasibility at budget $K$ is equivalent to packing tasks on a uniform path for profit at least $2W-K$, truncated at zero. Endpoints are injective. The paper derives strong NP-completeness. |
| Profit and cost | [`Caching.profit_transfer`](../TwoSizeCaching/Approximation.lean) | For $r>0$, retaining at least $r/(r+s)$ of a reference saving gives a bill at most $(r+s)/r$ times the reference bill. The path approximation scheme is external. |
| Sweep algorithm | [`Caching.state_bound`](../TwoSizeCaching/Width.lean) | With live width $w$ and $h=\lfloor C/a\rfloor$, at most $\min(2^w,(h+1)(w+1)^h)$ retained subsets fit. The transition algorithm and its time analysis are in the paper. |

## Theorem 6

[`Caching.encoding`](../TwoSizeCaching/Encoding.lean) starts with a trace of $N$ requests, a type for each page, a size and miss cost for each type, a loading policy, a capacity and an integer budget. For fixed type count $d$ it constructs a 3-CNF whose variable and clause counts are each at most $K_d\max(N,1)$. The constant is independent of the sizes, costs and thresholds. The bound allows a constant formula even when an empty trace has a negative budget.

Each satisfying assignment maps to the set of gaps whose bits are true. [`Feasible`](../TwoSizeCaching/Defs.lean) checks service from an empty cache and charges the miss cost at each request without an incoming retained gap. Every feasible set within budget determines a unique assignment of the gap and auxiliary bits. Counting models therefore counts each retention set once, even if several eviction schedules realize it.

| [Section 6](paper/sections/encoding.tex) | Lean result | Interpretation |
| --- | --- | --- |
| Gap variables | [`gap_endpoint`, `gap_steps`](../TwoSizeCaching/GapSteps.lean) | A nonfinal occurrence identifies a gap. Its variable controls the outgoing flag at that request and the incoming flag at the next request to the page. Missing flags are zero. |
| Signed changes and trees | [`signed_changes`, `tree_summary`, `Caching.root_checks`](../TwoSizeCaching/Circuit.lean) | For supplied incoming and outgoing bits the maximum load prefix and the savings sum implement the service and budget inequalities. Zero padding is harmless. |
| Binary weights | [`Caching.compress`, `compress_compare`, `compress_threshold`](../TwoSizeCaching/Compression.lean) | Sign preservation for radius $B$ in dimension $d$ uses coordinate elimination with bound $(2(d+2)B)^{3^{d+1}}$. The paper uses a vertex and determinants for a tighter $O_d(B^d)$ bound. Both yield logarithmic bit length at fixed dimension. |
| Arithmetic | [Binary operations](../TwoSizeCaching/Arithmetic.lean), [`weighted_le`](../TwoSizeCaching/Comparison.lean), [count vectors](../TwoSizeCaching/Counts.lean) | At level $j$, adding a bias of $2^j$ stores each signed count in $j+2$ bits. Biases cancel in differences. With the compressed weights hardwired, multiplication and comparison cost $O_d((j+1)^2)$ gates per node. |
| Balanced trees | [`tests`](../TwoSizeCaching/Aggregation.lean), [`Caching.level_bound`](../TwoSizeCaching/Circuit.lean) | Empty leaves contribute zero. Each node stores the sum and a vector attaining the maximum prefix weight, taking the left candidate on ties. Summing $(j+1)^2$ per node costs at most $12\cdot2^h$ on a tree of height $h$. |
| Gate clauses | [`Caching.gate_unique`](../TwoSizeCaching/Circuit.lean) | A topologically ordered network of binary Boolean functions has exactly one satisfying extension of each input assignment to its gate equations. Output constraints select the accepting assignments. |
| Formula construction | [`Build`](../TwoSizeCaching/Network.lean), [`to_formula`](../TwoSizeCaching/Clauses.lean) | Each binary gate gets a fresh output and its full truth table. Unit clauses fix the constants and require acceptance. Including these units, the formula has at most $4n$ clauses for $n$ auxiliary variables. |

Lean constructs the formula as a witness to an existence theorem. The [reference encoder](../scripts/encode.py) uses the original coefficients directly and is tested separately. The manuscript analyzes construction time, optimization, counting and witness recovery using the external [CNF counting algorithm](prior-work.md#encoding-and-exact-counting).

[Recorded experiments](../scripts/results.csv) · [Reproduction and verification](verification.md)
