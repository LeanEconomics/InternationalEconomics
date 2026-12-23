# Corrections and departures: Feenstra Chapter 2

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 2, "The Heckscher-Ohlin Model", pp. 31–63. Pages are the printed pages. Lean names
are relative to `Feenstra.HeckscherOhlin`; names from other projects are qualified. Every book item
is located in the [source map](source-map.md).

## Corrections

1. **p. 40, false as printed without balanced trade.** Printed: since the consumption point AD^i
   lies on the diagonal, it must be to the right of and below the endowment point V^i. True: this
   holds when L^i/L^w < s^i < K^i/K^w. Balanced trade at positive factor prices gives this, since
   then s^i = (wL + rK)/(wL^w + rK^w). With a trade surplus s^i can be below both endowment shares.
   The consumption point is then to the left of and below V^i, and both factors are exported. This
   is the US-1947 case of fn 7. Counterexample `leamer_diagram_printed_false` (L = 1, K = 2, L^w =
   K^w = 10, s = 1/20). Corrected `leamer_diagram_balanced`, `leamer_diagram_of_share`;
   `leamer_both_exported`. The ratio comparison (2.3), which is what the text uses next, is
   unaffected (`leamer1980_robust_imbalance`).
2. **p. 50, understatement in Theorem (Trefler 1993a).** Printed: a solution exists "for almost all
   datasets". True: for each factor, the reduced system (non-US equations, π^US = 1) has coefficient
   matrix (I − s̃1ᵀ)diag(Ṽ). Its determinant is (1 − Σ_{i≠US}s^i)∏Ṽ = s^US ∏_{i≠US}V^i. So the
   system is nonsingular for **every** dataset with s^US ≠ 0 and all non-US endowments nonzero;
   positivity is not needed. With the US equation kept, the solution exists exactly because Σ_iF^i =
   0 (`trefler1993a`), and it is unique. Lean: `trefler1993a`, `trefler1993a_all_factors`,
   `trefler1993a_reduced_det`, `trefler1993a_reduced_isUnit`. The hypotheses are needed:
   `trefler1993a_not_unique_zero_endowment` (V^i = 0) and `trefler1993a_not_unique_zero_share` (s^US
   = 0) are counterexamples to uniqueness.
3. **p. 43, missing hypothesis (minor).** (AA′)⁻¹ is called "certainly" positive definite. This
   needs A (M×N) to have full row rank, M ≤ N with linearly independent factor rows. Without it AA′
   is singular. Lean: `partialTests_gram_posDef` and `partialTests_gram_inv_posDef` take
   `Function.Injective A.vecMul`. No counterexample is formalised: the book implicitly assumes the
   rank (it inverts AA′).
4. **p. 54, misprint (not formalised).** "(column 3 in table 2.6)" should be Table 2.5. There is no
   Table 2.6.

## Modelling choices

* Technology: MWG `TwoByTwo` with `IsModel` and `FactorIntensity` (good 1 labour intensive at all
  factor prices, so no FIR), the same in both countries. Index 0 = good 1 / labour, 1 = good 2 /
  capital.
* Demand primitive: identical homothetic tastes, given as a common relative demand `d(p) = c₁/c₂`
  that is positive, strictly decreasing and continuous on `p > 0` (`hoRelDemand`). Consumption is
  the point on that ray on the budget line through production (`hoConsumption1/2`,
  `hoConsumption_unique`). Cobb–Douglas gives `d(p) = α/((1-α)p)`, with expenditure shares α, 1-α
  (`hoCobbDouglas_relDemand`, `hoCobbDouglas_consumption`).
* Supply: equilibria where both goods are produced are parametrised by the relative factor price `ω
  = w/r`, with `p(ω) = c₁(ω,1)/c₂(ω,1)` (`hoPrice`, strictly increasing) and Cramer outputs
  (`hoOutput`). These are exactly Chapter 1's interior `IsFactorEqm` equilibria
  (`hoOutput_isFactorEqm`, `hoOutput_eq_of_isFactorEqm`). Excess demand is continuous in ω, so the
  IVT is applied in ω and carried over to p through strict monotonicity.
* Relative supply is monotone (`hoOutput_mono`). This is revealed GDP maximisation, derived from
  cost minimisation (MWG `c_le`). It gives the uniqueness of autarky and of free trade, which the
  book uses but does not prove; here it is proved, not assumed.
* Scope: specialisation is not modelled. Hypotheses: foreign is diversified at the home autarky
  factor price, which is Fig. 2.1's point B and is needed for H1. For existence, home is also
  diversified at the foreign autarky factor price. This is the book's "endowments inside the cone of
  diversification" (p. 32). Diversification at every ω in between then follows
  (`hoOutput_zero_pos_of_le`, `hoOutput_one_pos_of_le`, from MWG `intensity_antitone`).

## Not formalised and limitations

* Specialised (corner) equilibria are not modelled. With specialisation the HO theorem still holds,
  but the outputs are no longer the Cramer formulas. All results assume diversification as above.
* Demand comes from the relative-demand primitive (with Cobb–Douglas as an instance), not from a
  general homothetic utility maximisation. The MWG demand-theory chapters are not dependencies of
  this project.
* A Cobb–Douglas technology instance was not built; the Leontief instance (MWG `leontiefModel`)
  covers non-vacuity.
* Deardorff's tariff extension (p. 57) is stated without proof in the book. It is not formalised.
* Gains from trade (Ch 6) enter only as hypotheses: the revealed-preference inequality in
  `equation_2_14`/`deardorff_equation_2_15`, and strict utility gains in
  `deardorff_equation_2_15_model`. Each has a proved instance (`deardorff_instance`).
* Helpman is grounded in MWG 15.D: identical concave CRS technologies, each country in
  `IsFactorEqm`, and exports a share λ_k of output. This is a special case of the book's "any
  feasible exports" (X^{ij} produced with the exporter's technique), which is enough for (2.16).

