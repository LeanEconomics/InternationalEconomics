# Many goods and factors in Lean

This is the `Feenstra/ManyGoodsFactors/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 3, "Many Goods and Factors" (pp. 64–98), with the analytic problems. The
empirical estimates are listed in the source map but not formalised. The library contains
**246 theorems**.

Headline results, in the namespace `Feenstra.ManyGoodsFactors`:
* **The Gale–Nikaido univalence theorem** in full generality: a map differentiable on a rectangle
  of any finite dimension whose Jacobian is a P-matrix there is injective
  (`univalence_galeNikaido`). It gives factor price insensitivity with N goods and N factors; the
  book's existence claim is false as printed (`factorPriceInsensitivity_printed_false`).
* **GDP functions** with N goods and M factors: `G_p = y`, `G_V = w` and reciprocity, the N × N
  FPE set, weak Stolper–Samuelson and weak Rybczynski (with the missing hypothesis), and the
  Jones–Scheinkman theorem (every factor has a natural enemy), also from the zero-profit conditions
  alone (`jonesScheinkman_realReturn_solved`).
* **The specific-factors model**: equilibrium by the intermediate value theorem, no factor price
  equalisation, and the magnification and comparative statics of (3.13)–(3.14′), with the
  derivatives of wages and rentals proved to exist (`equation_3_14_prime_solved`).
* **The translog GDP function**: homogeneity restrictions, share equations and elasticities as
  exact derivatives, and the parameter counts of the footnotes as dimensions.
* **More goods than factors**: indeterminate outputs, the zonotope FPE set, and the
  Bernstein–Weinstein relation `AB = I`, which holds identically under full employment and so
  cannot detect indeterminacy (`bernsteinWeinstein_test_printed_false`).
* **The Heckscher–Ohlin continuum** (Dornbusch–Fischer–Samuelson 1980): single crossing of the cost
  curves, proved where the book only expects it, specialisation, trade balance and the chain of
  factor intensities; and the bilateral HOV identity.

The results reuse MWG's factor-market and duality results from
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics). See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
