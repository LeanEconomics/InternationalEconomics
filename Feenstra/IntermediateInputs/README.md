# Trade in intermediate inputs and wages in Lean

This is the `Feenstra/IntermediateInputs/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 4, "Trade in Intermediate Inputs and Wages" (pp. 99–136), with the analytic
problems. The empirical studies (tables, figures, regressions) are listed in the source map but not
formalised. The library contains **88 theorems**.

Headline results, in the namespace `Feenstra.IntermediateInputs`:
* **Deardorff–Staiger** (4.1) in revealed-preference form, with an example showing that the
  factor-by-factor reading does not follow.
* **The simple model of outsourcing**: the revenue function, the hat algebra (4.6) for any number of
  factors, and the ranking of final-good price changes.
* **The Feenstra–Hanson continuum of inputs**: the nested cost duality, single crossing of the home
  and foreign cost curves (corrected to a strictly increasing skill ratio), specialisation, the
  capital-market identity (4.13), relative demand for skilled labour falling in the relative wage,
  and the first round of a capital flow; relative wages move together across countries in the
  direction of the cutoff.
* **Estimation and zero profits**: the translog share equations, dual total factor productivity
  exactly equal to the Hicks-neutral shift for a translog cost function, and least squares on the
  zero-profit condition recovering average factor-price changes.

The results build on this repository's `TwoSectorModels` project (Chapter 1) and the
Dornbusch–Fischer–Samuelson cutoff lemmas of `RealExchangeRate`. See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
