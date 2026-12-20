# Strong NP-completeness of offline caching with any two page sizes

[Manuscript (PDF)](main.pdf) · [LaTeX source](main.tex) · [References](references.tex) · [Lean result map](../results.md)

| Section | Contents |
| --- | --- |
| [The problem and the result](sections/introduction.tex) | Policies, costs, Theorem 1 and prior work |
| [Ordered tests](sections/tests.tex) | Complementary labels and the locking lemma |
| [Trace construction](sections/trace.tex) | Core blocks, snapshots, guards and the target budget |
| [Exact threshold](sections/threshold.tex) | Saturation, prefix inequalities and both directions of the reduction |
| [Consequences](sections/consequences.tex) | Uniform sizes, uniform paths, approximation and the live-width algorithm |
| [Encoding](sections/encoding.tex) | Signed events, weight compression, exact counting and implementation checks |

Run `bash docs/paper/build.sh` from the repository root with pdfLaTeX, AMS classes and fonts, Latin Modern, geometry, microtype, graphicx, xcolor, booktabs and hyperref. The build uses the [vector diagram](figures/states.pdf) and writes `docs/paper/main.pdf`.
