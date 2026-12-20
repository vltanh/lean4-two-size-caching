# Prior work

## The question about sizes 1 and 2

[Folwarczný and Sgall, Question 1.2](https://iuuk.mff.cuni.cz/~sgall/ps/hardness_small_pages.pdf#page=3) ask whether offline caching stays strongly NP-hard for sizes $\{1,2\}$, and whether either the fault or the bit model has a polynomial algorithm in that case. Their [Algorithmica paper](https://doi.org/10.1007/s00453-016-0185-0) proves strong hardness for sizes $\{1,2,3\}$ under forced service and bypass. The [2015 preprint](https://arxiv.org/abs/1506.07905) and the journal version describe the same line of work.

[Theorem 1](paper/sections/introduction.tex) specializes to their question by taking $a=1$, $b=2$, and either $(p,q)=(1,1)$ or $(1,2)$. More generally, the sizes can be any fixed positive integers $a<b$, with a fixed positive miss price for each size. Capacity grows with the graph. Every page has exactly one opportunity to save its price, and the same trace and budget work for either policy.

| Source | Problem and result | Relation to the reduction |
| --- | --- | --- |
| [Bélády, IBM Systems Journal (1966)](https://doi.org/10.1147/sj.52.0078) | For ordinary paging, the offline rule evicts a page whose next request is farthest away. | Equal sizes and equal costs make every occupied slot interchangeable. |
| [Albers, Arora and Khanna, SODA (1999)](https://www14.informatik.tu-muenchen.de/personen/albers/papers/soda99a.pdf) | Their discussion of bit-model hardness points to the limitations of a reduction from Partition. [Chrobak et al., p. 782](https://link.springer.com/content/pdf/10.1007/s00453-011-9502-9.pdf#page=2) credit this argument to Fiat (1997, unpublished). | Encoding large numbers as sizes leaves open what happens with bounded sizes. |
| [Chrobak, Woeginger, Makino and Xu, Algorithmica (2012)](https://doi.org/10.1007/s00453-011-9502-9) | Strong NP-completeness for fault and bit costs, each under forced and optional service. | Their instances permit pages occupying a substantial fraction of the cache. Here $b/C=b/(4bn+a+b)$ tends to zero. |
| [Folwarczný and Sgall, Theorem 1.1 (2017)](https://iuuk.mff.cuni.cz/~sgall/ps/hardness_small_pages.pdf#page=3) | An independent-set reduction uses ordered blocks with small pages. Their Appendix A treats general costs with two distinct prices. | The number of distinct prices can be small even if the prices depend on the input. The [test rows](paper/sections/tests.tex) use the same price for every page of the same size. |

The reduction starts from [graph 3-colorability](https://doi.org/10.1016/0304-3975(76)90059-1) (Garey, Johnson and Stockmeyer, 1976). A color is the missing label in a triple. The opening and closing tests force paired labels to sum to four throughout the edge phase. Moving either label down would decrease that sum. The [guard calculation](paper/sections/threshold.tex) turns a surplus at a snapshot into a loss in each guard group, and the order of replacement turns capacity into monotonicity. This explains the roles of the repeated guards and complementary labels.

## Intervals and paths

With one size, each reuse gap occupies a consecutive run of capacity constraints. [Fulkerson and Gross, §8 (1965)](https://msp.org/pjm/1965/15-3/pjm-v15-n3-p11-p.pdf#page=20) discuss total unimodularity of interval matrices. [Mandarapu and Kunkunuru, §2, equation (2)](https://arxiv.org/pdf/2606.20539v2#page=2) use an integral interval program with heterogeneous retrieval charges in their 2026 preprint. The [one-size result](../TwoSizeCaching/Width.lean) interleaves cut rows with service rows for forced loading. Only gaps strictly spanning a request use its service row.

For optional caching, a selected reuse interval is a task on a path. Its demand is page size, its profit is saved cost and the path edges are cuts between requests. The same optimization appears as temporal knapsack with fixed entry and exit times. [Clautiaux, Detienne and Guillot](https://www.math.u-bordeaux.fr/~bdetienn/documents/ClautiauxDetienneGuillot2021.pdf) develop an exact dynamic program based on relaxing and restoring state information.

| Source | Result | Which restriction matters |
| --- | --- | --- |
| [Bonsma, Schulz and Wiese, Theorem 6.10](https://arxiv.org/pdf/1102.3643#page=34) ([journal version](https://doi.org/10.1137/120868360)) | Strong NP-hardness on a path with uniform capacities and demands in $\{1,2,3\}$. | [Corollary 5](paper/sections/consequences.tex) uses any fixed pair of demands, a prescribed profit per demand and pairwise distinct endpoints. |
| [Ganian, Rocton and Unterberger, Theorem 1](https://arxiv.org/pdf/2410.16964#page=2) | For unary capacities, their 2024 preprint gives an XP algorithm parameterized jointly by maximum capacity, treewidth and maximum degree. | On a path the structural parameters are bounded. A fixed capacity thus permits polynomial time. The manuscript's sweep instead exposes the dependence on live width $w$. |
| [Grandoni, Mömke and Wiese, STOC (2022)](https://doi.org/10.1145/3519935.3519959) | A polynomial-time approximation scheme maximizes profit on [paths with arbitrary edge capacities](https://people.idsia.ch/~grandoni/Pubblicazioni/GMW22stoc.pdf). | The optional construction has uniform capacity. Under forced service, additional edges reserve the current page's size. |
| [Cristi and Wiese, STACS (2020)](https://doi.org/10.4230/LIPIcs.STACS.2020.44) | In the bit model, resource augmentation permits comparison with the optimal cost at the original capacity. | Their guarantee allows extra capacity. The reduction uses the same capacity for every request and every candidate solution. |

[Bonsma, Schulz and Wiese, §7](https://arxiv.org/pdf/1102.3643#page=34) ask specifically whether demands $\{1,2\}$ are hard. Taking $a=1$ and $b=2$ in Corollary 5 gives that case even for unit profits. Their separate question about a profit approximation scheme is answered by Grandoni, Mömke and Wiese.

**From savings to costs.** With two requests per page, the compulsory first misses cost $W$. The optimal saving $P^*$ is at most $W$, so the optimal bill $2W-P^*$ is at least $W$. Achieving $P^*/(1+\epsilon)$ in profit suffices for a $1+\epsilon$ approximation to the bill. [The transfer inequality](../TwoSizeCaching/Approximation.lean) applies to arbitrary page prices. With unrestricted reuse, savings can exceed the cost of the compulsory first misses. A single unit-cost page requested $N$ times has optimal bill one and optimal saving $N-1$.

## Practical offline bounds

[Berger, Beckmann and Harchol-Balter](https://arxiv.org/abs/1711.03709) model fractional retention by a flow and use FOO and PFOO to bound the offline optimum on variable-size traces. Tight bounds on observed data can coexist with hard worst cases for indivisible pages. The [decision solver](../scripts/solver.py) uses binary variables for whole gaps. It checks upper bounds on savings from the actual intervals, then replays a proposed solution against every request. Numerical infeasibility is evidence about a fixture. The general hardness argument is combinatorial.

## Encoding and exact counting

| Ingredient | Literature | Use in [Theorem 6](paper/sections/encoding.tex) |
| --- | --- | --- |
| Sign preservation | [Frank and Tardos (1987)](https://doi.org/10.1007/BF02579200), as stated in [Etscheid, Kratsch, Mnich and Röglin, Theorem 1](https://arxiv.org/pdf/1507.03439#page=4), give weight reduction for bounded integer comparisons. | At each scale, only bounded differences of type counts matter. A threshold is an additional coordinate. The paper uses tight constraints and determinants. [Lean](../TwoSizeCaching/Compression.lean) uses coordinate elimination and a larger polynomial bound. |
| Definitional clauses | The Tseitin transformation assigns variables to intermediate Boolean operations. [Möhle, Sebastiani and Biere, §2.5 (2025)](https://pure.mpg.de/rest/items/item_3632284_2/component/file_3632285/content#page=8) explain the unique extension property. | Full truth tables make the gate extension unique. This keeps the model count equal to the number of gap choices, even if many eviction schedules realize the same hits. |
| Counting fixed-width CNF | The [October 2026 preprint, Proposition 6.4 and Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf) gives deterministic counting bounds. | Proposition 6.4 yields the displayed exponent $O(N(\log\log N)^2/\sqrt{\log N})$. Theorem 1.1 gives $O(N/\sqrt{\log N})$ in the exponent at bounded clause density. |

The sharper bound applies because each gate adds one variable and at most four clauses. Output checks add a constant number of clauses. Even during witness recovery at most one unit clause per gap is needed. A budget query therefore has bounded clause density as well as linear size. Binary search over the budget takes polynomially many queries in the input bit length.

## Formal precedents and search scope

The independent [Lean development for fixed-width SAT counting](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/378.md) states the Proposition 6.4 exponent for canonically encoded formulas. Its [comparison statements](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/SubexponentialSAT.lean) concern counting. This project imports Mathlib and proves the caching and circuit results in its [result map](results.md). The counting development is an external reference.

The literature search on 19 December 2026 covered arXiv abstracts and full text, publisher and author copies, Semantic Scholar citations of [the small-pages paper](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s00453-016-0185-0/citations?fields=title,year), GitHub and Palomar. Search terms included general caching, forced loading, optional bypass, two sizes, fault and bit models, temporal knapsack, interval packing, uniform paths, two demands, sparse counting and parsimonious encodings. The comparison focuses on exact complexity, policy, numerical restrictions and formal statements. Searches located no earlier resolution of Question 1.2 for the stated restrictions, matching formalization, or correction to this manuscript. This is a dated search result, with no claim of priority.
