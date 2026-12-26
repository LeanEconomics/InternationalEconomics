# Two-sector models in Lean

This is the `Feenstra/TwoSectorModels/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 1, "Preliminaries: Two-Sector Models" (pp. 1–30), with the appendix on the
Lerner diagram and the end-of-chapter problems. The library contains **275 theorems**.

Headline results, in the namespace `Feenstra.TwoSectorModels`:
* **The Ricardian model.** Specialisation by comparative advantage, the stair-step world relative
  supply, the trade pattern, wages set by absolute advantage, and the gains from trade
  (`ricardo_tradePattern`, `footnote_2`, `ricardo_gainsFromTrade`).
* **Duality.** The production possibility set is convex and the frontier concave; competitive
  outputs maximise GDP and `∂G/∂pᵢ = yᵢ`; unit-cost derivatives are factor requirements (Shephard);
  reciprocity `∂yᵢ/∂L = ∂w/∂pᵢ` from the symmetry of second derivatives (`problem_1_4_c`).
* **Factor prices.** Factor price insensitivity and equalisation (Samuelson 1949), with a
  counterexample when a good is not produced (`factorPriceInsensitivity_needs_both_goods`).
* **Stolper–Samuelson and Rybczynski**, both in Jones's hat algebra as exact derivatives along
  price and endowment paths and as global comparisons, with the magnification effects, the cone of
  diversification, the Rybczynski lines and the factor-price-equalisation set of the integrated
  world equilibrium. Factor prices and outputs are proved to respond differentiably to prices and
  endowments (`SolutionPaths`, `DifferentiablePaths`; theorems with the suffix `_solved`).
* **Factor-intensity reversals and the Lerner diagram**: opposite factor-price movements across
  cones, non-monotone outputs (Problem 1.5), and the CES iso-cost curves, where the book's claim on
  p. 28 is false as printed and the corrected statement (elasticities on both sides of one) is
  proved (`lerner_ces_twice`).

The results reuse MWG's two-by-two general-equilibrium model and duality results from
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics) by a pinned
`git` require, and the CES price index of this repository's `RealExchangeRate` project by a `path`
require. See the [source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly elaborates every module, and audits each named
declaration's axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed).
