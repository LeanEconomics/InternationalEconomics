# Price, productivity and terms-of-trade indexes in Lean

This is the `Feenstra/IndexNumbers/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Appendix A, "Price, Productivity, and Terms of Trade Indexes" (pp. 410–428). The
library contains **138 theorems**.

Headline results, in the namespace `Feenstra.IndexNumbers`:
* **Index formulas**: Laspeyres, Paasche, Fisher and Törnqvist indexes, with homogeneity and time
  reversal, and the bounds of input price indexes by Paasche and Laspeyres.
* **Exact and superlative indexes**: Diewert's (1976) Theorem 1, the Fisher index is exact for a
  quadratic unit cost (for every symmetric matrix), and the bounds that need concavity; Diewert's
  (1983) Theorem 2 by the intermediate value theorem (with the continuity it needs).
* **The translog quadratic identity** `f(z¹) − f(z⁰) = ½(∇f(z¹) + ∇f(z⁰))·(z¹ − z⁰)` for any
  quadratic with a symmetric matrix (`translog_quadratic_identity`), and from it the
  Caves–Christensen–Diewert (1982) Theorems 3 and 4: the Törnqvist index is exact for translog cost
  and GDP functions.
* **Productivity and the terms of trade**: dual TFP, the GDP price index with its reversed bounds,
  the terms-of-trade index, and Diewert and Morrison's (1986) Theorem 5, which needs common
  second-order parameters in both periods and factor prices equal to the GDP gradient
  (`theorem_5_printed_false`, `theorem_5_without_factorPrices_false`).

The GDP function of this repository's `TwoSectorModels` project (Chapter 1) is an instance of the
appendix's GDP function. See the [source map](docs/source-map.md) for the correspondence with the
book and [corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
