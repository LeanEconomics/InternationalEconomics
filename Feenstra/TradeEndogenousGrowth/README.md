# Trade and endogenous growth in Lean

This is the `Feenstra/TradeEndogenousGrowth/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 10, "Trade and Endogenous Growth" (pp. 338–370), with Problems 10.1–10.5. The
empirical evidence is listed in the source map but not formalised. The library contains
**227 theorems**.

Headline results, in the namespace `Feenstra.TradeEndogenousGrowth`:
* **Productivity measurement** with markups and returns to scale (Hall, Roeger).
* **Immiserizing growth**: Bhagwati's (1958) theorem with a concrete immiserizing economy, and the
  Findlay–Grubert magnification of technical progress from the convexity of the GDP function.
* **Endogenous growth with product variety**: the autarky growth rate from the Euler equation,
  markup pricing and no-arbitrage; trade with knowledge spillovers as a larger economy; and the
  Feenstra (1996) theorem without spillovers, with the asymptotic hypotheses it needs made explicit
  (`feenstra1996`, `feenstra1996_without_hypothesis_false`), and an equilibrium with `L > L*` that
  satisfies them shown to exist for all parameter values (`feenstra1996_exists`).
* **Solution paths**: outputs, the export price, wages, varieties and growth rates are proved
  differentiable from the equilibrium conditions rather than assumed so (`bhagwati_solved`,
  `equation_10_25_solved`, `feenstra1996_solved`).
* **Measuring product variety**: the Sato–Vartia exact CES price index with logarithmic-mean weights,
  and Feenstra's (1994) adjustment of the price index for new goods.

The results build on this repository's `TwoSectorModels`, `GravityIncreasingReturns` and
`IndexNumbers` projects. See the [source map](docs/source-map.md) for the correspondence with the
book and [corrections](docs/corrections.md) for where the printed text is wrong or imprecise
(including a possible reversal in footnote 18 that is not yet checked against the original paper).

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
