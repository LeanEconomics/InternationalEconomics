# Discrete choice models in Lean

This is the `Feenstra/DiscreteChoice/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Appendix B, "Discrete Choice Models" (pp. 429–441). The library contains
**228 theorems**.

Headline results, in the namespace `Feenstra.DiscreteChoice`:
* **The Gumbel distribution** on Mathlib's measures: its density, distribution function and mean
  (Euler's constant γ), and location shifts.
* **The logit theorem**: with independent Gumbel errors, the probability of choosing `j` is
  `e^{V_j}/Σ e^{V_k}` (`logitChoiceProbability`), and the expected maximum utility is
  `ln Σ e^{V_k} + γ` (`expectedMaximum_logit`).
* **McFadden's Theorem 1** for generalised extreme value models, in full (`mcfadden_theorem1`): for
  every generating function satisfying the theorem's conditions there is exactly one probability law
  with distribution function `exp(-H(e^{-ε}))`, the choice probabilities under it are the
  log-derivatives `∂ ln H/∂ ln y_j`, and the expected maximum utility is `ln H + γ`. Logit and
  nested logit satisfy the conditions, and their pricing conditions, inclusive values and
  independence of irrelevant alternatives are proved.
* **Discrete choice with continuous quantities** (Theorem 2), from the same conditions: demand by
  Roy's identity; the CES demand system
  as a representative-consumer logit with elasticity `σ = 1 + α`, and nested CES with
  within- and between-group elasticities.

See [corrections](docs/corrections.md) for the printed errors, and the
[source map](docs/source-map.md) for the correspondence with the book.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
