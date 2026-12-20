# Omission states

[states.svg](states.svg) is the README diagram. [states.pdf](../paper/figures/states.pdf) is its print version. Dark positions are retained and the light position is omitted.

Run from the repository root with ReportLab, Fontconfig, DejaVu Sans and Poppler.

```sh
python3 docs/figures/diagram.py
pdftocairo -svg docs/paper/figures/states.pdf docs/figures/states.svg
```
