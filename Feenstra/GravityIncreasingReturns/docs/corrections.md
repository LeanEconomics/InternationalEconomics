# Corrections and departures: Feenstra Chapter 5

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 5, "Increasing Returns and the Gravity Equation", pp. 137–173. Pages are the printed
pages. Lean names are relative to `Feenstra.GravityIncreasingReturns`; names from other projects are
qualified. Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 144, homotheticity.** The book says CES is homothetic and that this "will not hold for any
   other choice of v(cᵢ)" in (5.1). This is false. `v = log` is increasing and strictly concave, and
   `Σ log cᵢ` is homothetic. `log` is not of the form `a c^ρ + b`. Corrected or true parts:
   `ces_homothetic`, `ces_log_homothetic`, `ces_log_not_power`. Counterexample:
   `ces_homotheticOnly_printed_false`.
2. **p. 151, the size in the Canada–U.S. example.** The text says the U.S. is "10 times bigger", but
   then uses 10%/90% (Canada) and 10%/90% (U.S.). Those figures are exactly the 9:1 case. Under
   frictionless gravity the home share equals the world share. Balanced trade, before the border
   (0.9 Y_CA = 0.1 Y_US) and after it (0.45 Y_CA = 0.05 Y_US), forces Y_US = 9 Y_CA. With 10:1,
   Canada's home share is 1/11. Proved: `border_example_sizes`. Counterexample:
   `border_example_ten_printed_false`. Redoing the example with exact 10:1 sizes gives ratios 12 and
   21/10 (`border_example_ten_exact`). The book's conclusion is unaffected.
3. **p. 146, typo.** The book prints "sⁱᴬ = Yʲ/Yᴬ"; it should be Yⁱ/Yᴬ. For two countries this is
   harmless, because the formula is symmetric in i and j. For a region with more than two countries
   the printed definition is meaningless. The theorem is stated with the correct definition
   (`helpman_equation_5_17`, `helpman_two_country`). There is no separate counterexample.
4. **p. 146, gap rather than error.** The text proves (5.17) only for two countries and attributes
   the general case to Helpman. The general finite-region case is proved here
   (`helpman_equation_5_17`).
5. **p. 163, misreference.** "Demand for each differentiated product is still given by (5.25)"
   should cite (5.24); (5.25) is the price index.
6. Minor typo, p. 153: "The representative consumer in country maximizes" is missing the "j". No
   formal content.
6. **p. 157, AvW proof, false step.** The text derives (5.32) from (5.34) by "summing this over i =
   1, …, C". The displayed equation still carries the index `i`. It follows by *dividing* (5.34) by
   `sⁱ`, using `Yʲ = sʲYʷ`, plus symmetry of `T`. Summing gives a single aggregate equation, which
   does not imply the per-`i` one. Corrected step: `avw_divide_step`. Theorem: `andersonVanWincoop`.
   Counterexample to the summing step: `avw_summing_step_printed_false`.
7. **p. 171, Appendix proof, false step.** "Taking the geometric mean of (5.48′) and (5.49′), and
   dividing by the square of (5.50′), we obtain e^{−γ̂}". The correct divisor is (5.50′) itself:
   each country effect is (5.48′)/(5.50′) or (5.49′)/(5.50′), and the geometric mean of the two is
   `√((5.48′)(5.49′))/(5.50′)`. Corrected: `borderLemma`. Counterexample with the book's 10 and 30
   regions: `borderLemma_square_printed_false`.
8. **p. 164, invertibility of Φ, false as stated for C ≥ 4.** "This will be true, for example, if
   φⁱⁱ > φⁱʲ for i ≠ j". This holds for two countries (`homeMarket_det_pos_two`, `equation_5_46`).
   It also holds for **three** countries: `det Φ = (φ¹¹−φ¹³)(φ²²−φ²³) − (φ¹²−φ¹³)(φ²¹−φ²³) > 0`, by
   cases on the signs. The case where both second factors are negative uses the third row's
   conditions. Proved as `homeMarket_det_pos_three`; nonnegativity is not even needed. It fails for
   four countries. `homeMarketPhi4` has positive exact-rational entries with columns summing to one
   and each `φⁱⁱ` the strict row maximum, and `Φ(1, 12, −3, −10)ᵀ = 0`. Found by
   `scratch/c4search.py`: three grid columns, the fourth an affine combination of them.
   Counterexample: `homeMarket_invertible_printed_false`. For every `C = 4 + m`, `½·diag(Φ₄, I) +
   J/(2C)` is a positive counterexample, because the kernel vector sums to zero:
   `homeMarket_singular_of_four_le`. The counterexample has strictly positive shares, as CES shares
   always are.
   For two countries with `Tⁱⁱ = 1`, `T¹²T²¹ > 1` and `σ > 1` the condition `φⁱⁱ > φⁱʲ` always holds
   (`homeMarket_share_lt`).
9. **p. 165, misprint.** "country 1 will become a net exporter of the differentiated good to country
   2, X²¹ > X¹²". With `Xⁱʲ = Nⁱpⁱʲcⁱʲ` the exports from `i` to `j`, as the same paragraph defines
   them, it should read `X¹² > X²¹`. Proved: `krugman1980`. The printed inequality fails near
   symmetry: `krugman1980_netExporter_printed_false`.
   The same from primitives: `krugman1980_solved`, `krugman1980_netExporter_printed_false_solved`.
10. **Misreferences and misprints (no formal content beyond the corrected statement).**
   - p. 163: "demand … is still given by (5.25)" should be (5.24). Confirmed; also noted by G1.
     `homeMarket_footnote16` uses (5.24).
   - p. 154: "GDP in country i is Yʲ = Nⁱpⁱȳ" should read `Yⁱ` (`equation_5_26_prime`).
   - p. 164: "φⁱʲ = Nⁱʲ(pⁱʲ/Pʲ)^{1−σ}" should read `Nⁱ` (`equation_5_43`).
   - p. 158: "a formula for the transportation costs such as (5.29′)". There is no (5.29′); it is
     (5.29).
11. **fn 11, p. 158.** The footnote
   says the solution of (5.32) "involves a normalization on the absolute level of prices". (5.32)
   itself has a unique positive solution for positive shares and costs (`multilateral_unique`). No
   rescaling `λP̃`, `λ ≠ 1`, of a solution is a solution (`multilateral_level_pinned`). So (5.32)
   leaves no level to normalise. Any normalisation must enter elsewhere, e.g. through the prices
   (5.31) and nominal GDP. The footnote is not formally false, because "normalization" is not
   defined.
12. **Uniqueness for (5.32).** A min/max-ratio argument suffices (no contraction is needed): `F` is
   antitone and homogeneous of degree −1, and `t > 0` makes the inequality strict
   (`multilateral_unique_x`). Neither existence nor uniqueness needs symmetric `T`.
13. **Problem 5.4(c), reading.** `η = 1 − bᵢᵢ/sᵢ` is the elasticity of the demand `qᵢ = sᵢY/pᵢ`
   at fixed income `Y`, which is how `problem_5_4_c` states it. Differentiating the Hicksian demand
   `sᵢE/pᵢ` instead, with `E` varying with `pᵢ`, would add `sᵢ`.

## Modelling choices

* (5.3): λ is held fixed (the large-N approximation). It enters as the hypothesis that the demand
  function satisfies `v'(c(p)) = λp` for a constant λ. `equation_5_3` and `equation_5_4` assume that
  `c` is differentiable, as the text does. `equation_5_3_solved` and `equation_5_4_solved` prove it
  from `v'' < 0`, and `krugmanDemand_exists` proves that the demand function exists.
* Equilibrium existence (Fig. 5.2) is proved under an explicit continuity hypothesis and an explicit
  sign change (IVT). Uniqueness needs no such hypothesis. The hypotheses are shown to hold in a
  concrete linear-demand instance with rational equilibria (`krugman_linear_example`). The
  equilibrium is a differentiable function of `L` when `η` is differentiable with `η' < 0` and
  `η > 1` (`krugman_equilibrium_path_exists`, `krugman_equilibrium_solved`).
* "Trade = doubling L" is the modelling step of the text. `krugman_trade_effects` covers any L < L′,
  and `krugman_trade_doubling` covers L′ = 2L.
* (5.13): full specialisation is encoded by indexing products by their producer, `(i, k)`. Identical
  homothetic demand at common prices means every country spends the same share `bᵢₖ` of its
  expenditure on product `(i, k)`.
* (5.24)–(5.25): the two-good Obstfeld–Rogoff `CESIndex` was generalised locally to any finite set
  of source countries with weights `Nⁱ`. It reuses `ces_rpow_le_tangent`. The CES markup and
  zero-profit output reuse Tirole's `eq_7_19` and `eq_7_20`.

## Existence of (5.32): method

Existence uses **Brouwer** (`LeanEconomics.FixedPoint.brouwer`). Work in `x = (P̃)^{1−σ}`, where the
system is `x = F(x)`, `F(x)ʲ = Σᵢ sⁱtⁱʲ/xⁱ`. The map `y ↦ F(y)/ΣF(y)` sends `K = {y : Σy = 1, y ≥
ε}`, with `ε = t_min/(C t_max)`, into itself, and `K` is compact, convex and nonempty. A fixed point
satisfies `F(y) = Sy`, and `x = √S·y` then solves the system. Uniqueness uses the ratio argument
above. Both are stated in the book's form (5.32) for `P̃` with `σ ≠ 1`, via
`multilateral_system_iff`.

## Not formalised and limitations

* Uniqueness of the CES optimum in (5.24) (strict concavity) is not proved. Only optimality
  (maximisation) is.
* Empirical items: (5.19)–(5.20), Tables 5.1–5.2, and the exponentiated coefficients.
* **Problem 5.3, the last question** (fixed costs in different proportions): formalised only in
  part. The markup price is still `σMC/(σ−1)`, so the price–cost relation and Stolper–Samuelson use
  marginal-cost intensities. Firm output `(σ−1)FC/MC` then varies with factor prices
  (`problem_5_3_c`, `problem_5_3_c_example`). The general claim, that Stolper–Samuelson and
  Rybczynski "need not" survive because the two intensity rankings (marginal vs. total input per
  firm) can differ, is not stated as a theorem. SS and Rybczynski are proved directly in Leontief
  form. They do not go through MWG's `TwoByTwo.proposition_15_D_1/2`, whose `IsModel` bundle would
  need a CRS technology instance for the markup-scaled cost.
* **(5.41)** is the definition `homeMarketEquilibrium`. The text guesses that `cⁱʲ` stays fixed when
  labour forces change. This is proved when the matrix `(Tⁱʲ)^{1−σ}` is nonsingular
  (`homeMarket_consumption_fixed`), which is equivalent to `Φ` being invertible
  (`homeMarket_share_det_ne_zero_iff`).
* **Krugman (1980)**: `krugman1980` is local, from symmetry, with the derivatives of `Nⁱ` given and
  solving (5.44), and exports `Nⁱ(t)·v` with `v` fixed. `krugman1980_solved` derives all of this from
  technology, CES demand, iceberg costs and market clearing. The path `N(t)` exists, is locally unique
  and is differentiable (`krugman1980_path_exists`; any number of countries:
  `homeMarket_path_exists`). `krugman1980_global_solved` removes the restriction to small changes. An
  equilibrium in which both countries produce the differentiated good exists iff
  `τ^{1−σ} < L¹/L² < τ^{σ−1}` (`krugman1980_exists_iff`); corner equilibria are not treated. Wages of
  one are assumed, as in the text; `krugman1980_solved` checks near symmetry that both countries keep
  labour for the homogeneous good, `krugman1980_global_solved` does not check it.
* Empirical items (regressions, estimates, σ-conversions, 10.5/2.6/5.2 arithmetic) are listed as not
  formalised.



