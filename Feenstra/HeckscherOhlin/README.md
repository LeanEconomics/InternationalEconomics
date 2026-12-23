# The Heckscher–Ohlin model in Lean

This is the `Feenstra/HeckscherOhlin/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 2, "The Heckscher–Ohlin Model" (pp. 31–63), with the analytic problems. The
empirical tests (tables, regressions and the computer exercises) are listed in the source map but
not formalised. The library contains **122 theorems**.

Headline results, in the namespace `Feenstra.HeckscherOhlin`:
* **The Heckscher–Ohlin theorem** in the 2×2×2 model with identical homothetic tastes: unique
  autarky equilibria ranked by relative factor abundance, a unique free-trade price between them,
  the trade pattern, balanced trade, and the gains of the abundant factor (`heckscherOhlin`,
  `heckscherOhlin_freeTrade_exists`, `heckscherOhlin_stolperSamuelson`).
* **Heckscher–Ohlin–Vanek**: the factor content of trade `AT = V − sVʷ` (2.1), Leamer's (1980)
  comparison and its robustness to trade imbalance, Brecher–Choudhri, the partial tests (2.4)–(2.6)
  with positive-definite `AA′` and an explicit sign reversal, Trefler's (1993a) productivity
  parameters (unique for every dataset with nonzero endowments), Trefler (1998), Deardorff's
  revealed-preference inequality and Helpman's (1984a) factor-content comparisons.

The results build on this repository's `TwoSectorModels` project (Chapter 1) and on MWG's
two-by-two model and factor markets from
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics). See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
