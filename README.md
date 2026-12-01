# The connected covering number CC(8,5,4) is 20

CS Z and GPT6.2 Astra · 30 November 2026 · Research note v1.0.0

Twenty five-element blocks cover every four-subset of eight points and form a connected graph under four-point intersection. This attains the known ordinary lower bound and answers Proposition 3.7 of [Chappelon et al.](https://doi.org/10.1002/jcd.21425). Three of the six known optimal ordinary isomorphism classes are connected. Our witness is entry 3 in Markström's catalogue after relabelling.

[Download the English paper and source](https://github.com/1421682322-cpu/connected-covering-8-5-4/releases/tag/v1.0.0) · [Editable manuscript](paper/main.tex) · [Priority audit](PRIOR_ART.md) · [Verification runs](https://github.com/1421682322-cpu/connected-covering-8-5-4/actions)

## Reproduce

Use Python 3.10 or later. The checks use only its standard library.

```sh
python check.py
python enumerate_covers.py
python check_catalog.py
```

The first check tests the twenty five-point blocks directly. The second generates all extremal systems, eliminating vertex relabellings. The third compares with the independent six-entry source catalogue and requires the public catalogue URL or a local copy (see `--help`).

With the Lean version specified in `lean-toolchain` on PATH, run `python audit_lean.py`. The declaration `CC854.exactMinimum` includes a connected twenty-block witness and a universal lower bound for connected coverings. Its seven-point sublemma uses finite Boolean reasoning. The audit prints the actual axiom dependencies. The six-class census is checked by Python.

Run `python build_paper.py --engine xelatex` (or `--engine tectonic`) to build the English PDF from its zipped source. Tagged release assets include the PDF, editable TeX source and a reproducibility bundle. The byline credits GPT6.2 Astra as an AI system. This is a research note without external peer review.
