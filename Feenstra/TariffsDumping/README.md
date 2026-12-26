# Import tariffs and dumping in Lean

This is the `Feenstra/TariffsDumping/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 7, "Import Tariffs and Dumping" (pp. 209–253), with Problems 7.1–7.9. The
empirical studies are listed in the source map but not formalised. The library contains
**267 theorems**.

Headline results, in the namespace `Feenstra.TariffsDumping`:
* **Social welfare and tariffs** with quasilinear utility: for a small country free trade is the
  unique critical point and a strict global maximum, with the deadweight loss; for a large country
  a small tariff raises welfare, and the optimal tariff is the inverse export-supply elasticity.
* **Tariffs under imperfect competition**: a foreign monopoly (pass-through below or above one,
  Brander–Spencer), Cournot duopoly (reaction-curve shifts, the welfare decomposition and free
  entry) and Bertrand duopoly with homogeneous-of-degree-zero demands (pass-through below one and a
  terms-of-trade gain).
* **Dumping**: the Japanese trucks pass-through model, reciprocal dumping with its share system and
  the conditions for positive trade, and the effects of antidumping duties.

All comparative statics are exact derivatives along equilibrium paths, with the second-order and
stability conditions as hypotheses and explicit instances. The theorems with the suffix `_solved`
prove the differentiability of the equilibrium path from primitives and the equilibrium conditions,
and those with the suffix `_exists` start from a single free-trade equilibrium. See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
