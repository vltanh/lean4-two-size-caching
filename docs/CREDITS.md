# Credits

The-Anh Vu-Le maintains the repository. The manuscript, diagram, solver, encoder and recorded experiments come from [PR #1](https://github.com/vltanh/lean4-two-size-caching/pull/1).

## Development and review on 19 December 2026

The integration session began at 19:39 Pacific time. The local comparison and literature review took about 23 minutes. OpenAI Codex CLI 0.178.0 with GPT-6 used the [formalize-math-paper workflow](https://github.com/vltanh/formalize-math-paper) version 4.8.1, Lean 4.37.1, Mathlib, Python and pdfLaTeX.

Parallel sessions covered ordered tests and traces, saturation and interval matrices, prefix counts, circuit semantics and sign compression. Separate automated checks reviewed the proof arguments and the interpretation of the literature. The library and Solution were audited for axioms. Lean, NanoDa and con-ron accepted the local comparison. The verification scripts reproduced the benchmark table and checked the SAT and solver outputs against exhaustive references.

Review was automated. Aggregate agent time, token use, expenditure and time spent on the original manuscript were not tracked.
