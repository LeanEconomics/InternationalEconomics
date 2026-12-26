# Increasing returns and the gravity equation in Lean

This is the `Feenstra/GravityIncreasingReturns/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 5, "Increasing Returns and the Gravity Equation" (pp. 137–173), with the
appendix and Problems 5.1–5.4. The estimates are listed in the source map but not formalised. The
library contains **187 theorems**.

Headline results, in the namespace `Feenstra.GravityIncreasingReturns`:
* **Krugman's (1979) monopolistic competition**: the price and zero-profit conditions, a unique
  equilibrium, and the effects of trade as an increase in market size; the CES case with markup
  `σ/(σ−1)` (from Tirole's Dixit–Stiglitz results).
* **The gravity equation** from identical homothetic demand, and **Helpman's dispersion theorem**
  for any number of countries.
* **Border effects and multilateral resistance**: the C-country CES demand system, the
  Anderson–van Wincoop theorem, and existence (by Brouwer's theorem) and uniqueness of the
  multilateral-resistance system (5.32).
* **The home market effect**: the Krugman (1980) theorem, from technology, demand and market
  clearing, with the numbers of firms proved to be differentiable in market size;
  invertibility of the trade-cost matrix for two and three countries, and a counterexample for four
  or more (`homeMarket_invertible_printed_false`).
* **The appendix lemma** on the geometric mean of border effects, with the book's step corrected.

The results reuse Tirole's product-differentiation results from
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics), Brouwer's
theorem from [LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics), and the
CES lemmas of this repository's `RealExchangeRate` project. See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
