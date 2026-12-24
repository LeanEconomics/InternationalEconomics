# Multinationals and the organization of the firm in Lean

This is the `Feenstra/Multinationals/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 11, "Multinationals and Organization of the Firm" (pp. 371–409), with Problems
11.1–11.6. The empirical studies are listed in the source map but not formalised. The library
contains **176 theorems**.

Headline results, in the namespace `Feenstra.Multinationals`:
* **Capital flows**: the gains from a capital inflow in a one-sector economy, and Mundell's (1957)
  result that factor movements substitute for trade, with the precise end state.
* **Vertical multinationals** (Helpman 1984): the factor-price-equalisation set enlarged from the
  parallelogram to the zonotope of the three activity vectors, and the resulting trade pattern.
* **Horizontal multinationals** (Markusen–Venables): exporting against a second plant, and their
  theorem, whose part (c) needs equal cost terms for the "more similar GDPs" claim
  (`markusenVenables_c_similarity_printed_false`).
* **Matching of firms across countries** (Rauch–Trindade): the envelope labour demand, a unique
  equilibrium relative wage on the correct domain, and the comparative statics in the matching
  probability (`rauchTrindade_a`, `rauchTrindade_c`, `rauchTrindade_d`). The elasticity of relative
  wages is computed from the equilibrium condition, and shown to rise with `k`
  (`rauchTrindade_d_deriv_solved`, `rauchTrindade_d_elasticity_strictMono_k`).
* **A capital inflow in autarky** (Problem 11.2, Brecher–Díaz-Alejandro): goods prices, factor
  prices and welfare solved from a two-by-two general equilibrium (`problem_11_2_solved_global`,
  `problem_11_2_solved`).

The results build on this repository's `TwoSectorModels` and `GravityIncreasingReturns` projects.
See the [source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
