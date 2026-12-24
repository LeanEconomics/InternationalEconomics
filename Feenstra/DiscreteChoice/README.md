# Discrete choice models in Lean

This is the `Feenstra/DiscreteChoice/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Appendix B, "Discrete Choice Models" (pp. 429–441). The library contains
**163 theorems**.

Headline results, in the namespace `Feenstra.DiscreteChoice`:
* **The Gumbel distribution** on Mathlib's measures: its density, distribution function and mean
  (Euler's constant γ), and location shifts.
* **The logit theorem**: with independent Gumbel errors, the probability of choosing `j` is
  `e^{V_j}/Σ e^{V_k}` (`logitChoiceProbability`), and the expected maximum utility is
  `ln Σ e^{V_k} + γ` (`expectedMaximum_logit`).
* **McFadden's Theorem 1** for generalised extreme value models: for any linearly homogeneous
  generating function the choice probabilities are the log-derivatives `∂ ln H/∂ ln y_j`, with the
  logit and nested-logit cases; logit and nested-logit pricing conditions, inclusive values and
  independence of irrelevant alternatives.
* **Discrete choice with continuous quantities** (Theorem 2): demand by Roy's identity; the CES
  demand system as a representative-consumer logit with elasticity `σ = 1 + α`, and nested CES with
  within- and between-group elasticities.

The general GEV probability law for an arbitrary generating function is not built; see
[corrections](docs/corrections.md) for this and for the printed errors, and the
[source map](docs/source-map.md) for the correspondence with the book.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
