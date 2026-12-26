# Import quotas and export subsidies in Lean

This is the `Feenstra/QuotasSubsidies/` proof project in
[LeanEconomics/InternationalEconomics](https://github.com/LeanEconomics/InternationalEconomics).
Run the commands below from this directory. [Return to the library index](../../README.md).

A checked formalisation of Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence*, Chapter 8, "Import Quotas and Export Subsidies" (pp. 254–299), with Problems 8.1–8.5. The
empirical studies are listed in the source map but not formalised. The library contains
**221 theorems**.

Headline results, in the namespace `Feenstra.QuotasSubsidies`:
* **Tariffs and quotas**: equivalence under perfect competition with the welfare cost of each rent
  allocation, and nonequivalence under domestic monopoly (Bhagwati) and Bertrand competition
  (Harris).
* **Quality upgrading under export restraints**: the characteristics model, the multiproduct CES
  markup, and the voluntary export restraint, under which quality rises with the shadow price of
  the restraint while an ad valorem tariff leaves it unchanged.
* **Export subsidies**: the welfare cost under perfect competition, Itoh–Kiyono targeted subsidies
  in the Dornbusch–Fischer–Samuelson continuum, and strategic trade policy in a third market: the
  Brander–Spencer case for a subsidy under Cournot and the Eaton–Grossman case for an export tax
  under Bertrand, with the slope and stability conditions the book omits. The theorems with the
  suffix `_solved` prove that the equilibrium path is differentiable, from demands, costs and profit
  maximisation; those with the suffix `_exists` start from a single free-trade Nash equilibrium.
* **Commercial aircraft**: logit and nested-logit market shares (from this repository's
  `DiscreteChoice` project), with the outside good the printed formula leaves out.

The results reuse Tirole's monopoly and Stackelberg results from
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics). See the
[source map](docs/source-map.md) for the correspondence with the book and
[corrections](docs/corrections.md) for where the printed text is wrong or imprecise.

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```
