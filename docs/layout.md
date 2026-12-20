# Repository layout

Import the library through [TwoSizeCaching.lean](../TwoSizeCaching.lean). The [result map](results.md) follows the manuscript's numbering.

| Path | Contents |
| --- | --- |
| [TwoSizeCaching/Defs.lean](../TwoSizeCaching/Defs.lean) | Graph tests, snapshots, guard charges, request events, path tasks, interval matrices and gate clauses |
| [TwoSizeCaching/](../TwoSizeCaching/) | Proofs of the reduction, interval and path equivalences, one-size and width bounds, and circuit results |
| [Palomar/](../Palomar/) | Standalone statements, proof entry points, Comparator configuration and registry metadata |
| [docs/paper/](paper/) | Manuscript PDF, AMS source, sections, references and print figure |
| [docs/figures/](figures/) | Omission diagram and its generator |
| [docs/prior-work.md](prior-work.md) | Earlier results, restricted models, approximation guarantees and formal precedents |
| [scripts/](../scripts/) | Axiom and synchronization checks, trace construction, MILP solver, CNF encoder and test drivers |
| [scripts/results.csv](../scripts/results.csv) | Graph and price parameters, budgets, decisions and peak forced load of witnesses |

[Verification](verification.md) · [Credits](CREDITS.md)
