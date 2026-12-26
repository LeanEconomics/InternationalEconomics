# Gains from trade and regional agreements in Lean

This is the `Feenstra/GainsFromTrade/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 6, "Gains from Trade and Regional Agreements" (pp. 174–208), with Problems
6.1–6.3. The empirical evidence and the GATT narrative are listed in the source map but not
formalised. The library contains **87 theorems**.

Headline results, in the namespace `Feenstra.GainsFromTrade`:
* **Gains from trade with heterogeneous households**: lump-sum transfers that leave every household
  able to afford its autarky bundle, with nonnegative net revenue, and commodity taxes and a poll
  subsidy as an alternative.
* **Partial tariff reform**: the Grinols–Wong and Ju–Krishna theorem and its corollaries.
* **Regional agreements**: the Kemp–Wan theorem for customs unions and the Krishna–Panagariya theorem
  for free-trade areas. The printed proofs omit the change in intra-union prices; Kemp–Wan holds
  with corrected intra-union transfers, and Krishna–Panagariya with an extra hypothesis
  (`kempWan_printed_false`, `krishnaPanagariya_printed_false`).
* **Imperfect competition and increasing returns**: Grinols's (1991) theorem and its corollary,
  with the constant-returns markup formula corrected.
* **Samuelson's social utility function**, quasi-concave when the household utilities are concave
  but not, in general, when they are only quasi-concave.

The results use MWG's profit and support functions from
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics) and the
GDP function of this repository's `TwoSectorModels` project. See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
