# The political economy of trade policy in Lean

This is the `Feenstra/PoliticalEconomy/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 9, "Political Economy of Trade Policy" (pp. 300–337), with Problems 9.1–9.4.
The empirical studies are listed in the source map but not formalised. The library contains
**275 theorems**.

Headline results, in the namespace `Feenstra.PoliticalEconomy`:
* **The median voter tariff**, signed by the median voter's capital ownership through
  Stolper–Samuelson, and the median voter as a Condorcet winner (from MWG's social choice results).
* **Protection for sale** (Grossman–Helpman 1994): the lobbying game with truthful contribution
  schedules, the equilibrium tariff formula, and endogenous lobby formation. The Bernheim–Whinston
  truthful equilibrium, which the book accepts without conditions, is proved for any finite set of
  lobbies under conditions that are necessary and sufficient (`bernheimWhinston_equilibrium_iff`);
  the p. 309 free-trade claim needs owners in every industry.
* **Trade agreements** (Bagwell–Staiger): Nash tariffs are inefficient, reciprocity, and politically
  optimal tariffs are efficient under the hypothesis that each government's tariff maximises its
  objective at a fixed world price; the first-order conditions alone do not suffice
  (`bagwellStaiger_b_foc_printed_false`).
* **Regional agreements** (Levy 1997): the voting game, and bilateral agreements blocking
  multilateral free trade, which needs strict quasi-convexity (`levy_a_needs_strict`).
* **Foreign investment in China**: the entry condition and its comparative statics, which the book
  asserts, proved under explicit hypotheses.

The theorems with the suffix `_solved` prove the differentiability of factor prices, outputs, the
world price, tariffs and entry from primitives and the equilibrium conditions, where the original
versions assume it; those with the suffix `_exists` start from a single equilibrium. In this form
the median voter's tariff is signed in `medianVoter_optimalTariff_pos_solved`, and Nash tariffs are
shown to be inefficient in `bagwellStaiger_a_book_solved`, with a fully worked tariff war in
`bagwellStaiger_tariffWar_example`.

See the [source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
