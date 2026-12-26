import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import FeenstraTwoSectorModels.StolperSamuelson
import FeenstraTwoSectorModels.FactorPrices
import FeenstraTwoSectorModels.FPESet
import Mathlib.Data.Matrix.Mul
import FeenstraGravityIncreasingReturns.BorderEffects
import FeenstraGravityIncreasingReturns.CESMonopolisticCompetition
import FeenstraGravityIncreasingReturns.Dispersion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib
import FeenstraTwoSectorModels.Ricardo
import FeenstraTwoSectorModels.DifferentiablePaths
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Capital flows in a one-sector economy (Feenstra, Chapter 11, pp. 376–377)

MacDougall (1960): one good, `y = f(L, K)` linearly homogeneous and concave, product price one.
Labour `L` is fixed, so output is a function `y(K)` of capital with derivative the rental
`r = f_K(K)`, and concavity makes `f_K` decreasing. The home capital stock is `K₀`, the foreign
inflow `K*`; the rental falls from `r₀ = f_K(K₀)` to `r₁ = f_K(K₀ + K*)`.

* (11.1): the rise in GDP is `Δy = ∫_{K₀}^{K₀+K*} f_K dK = A + B`, with `B = r₁K*` the payment
  to foreign capital and `A = ∫ (f_K − r₁) dK` (`equation_11_1`).
* The net welfare gain to the home country is `A` (`capitalFlow_welfareGain`); it is
  nonnegative for a decreasing `f_K` and strictly positive when `f_K` is strictly decreasing
  (`f_KK < 0`) and `K* > 0` (`capitalFlow_netGain_nonneg`, `capitalFlow_netGain_pos`).
* The rental falls, so area `C = (r₀ − r₁)K₀ ≥ 0` (`capitalFlow_rental_falls`).
* Footnote 3: with Euler's identities `y₀ = w₀L + r₀K₀`, `y₁ = w₁L + r₁(K₀ + K*)`, the wage bill
  rises by `A + C` (`footnote_11_3`), so labour gains, capital loses `C`
  (`footnote_11_3_labour_gains`).
* Instance: `f(L, K) = √(LK)` with `L = 1`, `K₀ = 1`, `K* = 3`: `Δy = 1`, `B = 3/4`,
  `A = 1/4 > 0`, `C = 1/4`, and the wage rises from `1/2` to `1` (`capitalFlow_instance`).
-/

namespace Feenstra.Multinationals

open Set MeasureTheory intervalIntegral

/-- Feenstra, Figure 11.3, p. 377: area `A`, the net welfare gain, `∫_{K₀}^{K₀+K*} (f_K − r₁)`
with `r₁ = f_K(K₀ + K*)`. -/
noncomputable def capitalFlowNetGain (fK : ℝ → ℝ) (K₀ Ks : ℝ) : ℝ :=
  ∫ K in K₀..K₀ + Ks, (fK K - fK (K₀ + Ks))

/-- Feenstra, Figure 11.3, p. 377: area `B`, the payment `r₁K*` to foreign capital. -/
def capitalFlowForeignPayment (fK : ℝ → ℝ) (K₀ Ks : ℝ) : ℝ := fK (K₀ + Ks) * Ks

/-- Feenstra, Figure 11.3, p. 377: area `C = (r₀ − r₁)K₀`, the income redistributed from home
capital to labour. -/
def capitalFlowRedistribution (fK : ℝ → ℝ) (K₀ Ks : ℝ) : ℝ := (fK K₀ - fK (K₀ + Ks)) * K₀

/-- Feenstra, (11.1), p. 376: if output `y(K)` has derivative `f_K` on `[K₀, K₀ + K*]` and `f_K`
is decreasing there (concave `f`), the increase in GDP from the capital inflow is
`Δy = ∫_{K₀}^{K₀+K*} f_K dK = A + B`. -/
theorem equation_11_1 {y fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 ≤ Ks)
    (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) :
    y (K₀ + Ks) - y K₀ = ∫ K in K₀..K₀ + Ks, fK K ∧
      ∫ K in K₀..K₀ + Ks, fK K =
        capitalFlowNetGain fK K₀ Ks + capitalFlowForeignPayment fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  have hint : IntervalIntegrable fK volume K₀ (K₀ + Ks) :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hle])
  refine ⟨?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hle]) hint]
  · rw [capitalFlowNetGain, capitalFlowForeignPayment,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Feenstra, p. 376: subtracting the payment `B = r₁K*` to foreign capital, home national
income rises by exactly area `A`. -/
theorem capitalFlow_welfareGain {y fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 ≤ Ks)
    (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) :
    y (K₀ + Ks) - capitalFlowForeignPayment fK K₀ Ks - y K₀ = capitalFlowNetGain fK K₀ Ks := by
  obtain ⟨h1, h2⟩ := equation_11_1 hKs hderiv hanti
  linarith

/-- Feenstra, p. 376: with `f_K` decreasing (concave `f`), the net gain `A` is nonnegative. -/
theorem capitalFlow_netGain_nonneg {fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 ≤ Ks)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) : 0 ≤ capitalFlowNetGain fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  refine intervalIntegral.integral_nonneg hle fun K hK => ?_
  have := hanti hK ⟨hle, le_rfl⟩ hK.2
  linarith

/-- Feenstra, p. 376, "the inflow of foreign capital creates a welfare gain": with `f_KK < 0`
(`f_K` strictly decreasing) and a positive inflow `K* > 0`, the net gain `A` is strictly
positive. -/
theorem capitalFlow_netGain_pos {fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 < Ks)
    (hanti : StrictAntiOn fK (Icc K₀ (K₀ + Ks))) : 0 < capitalFlowNetGain fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  have hint : IntervalIntegrable fK volume K₀ (K₀ + Ks) :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hle]; exact hanti.antitoneOn)
  refine intervalIntegral_pos_of_pos_on (hint.sub intervalIntegrable_const) (fun K hK => ?_)
    (by linarith)
  have := hanti (Ioo_subset_Icc_self hK) ⟨hle, le_rfl⟩ hK.2
  linarith

/-- Feenstra, p. 376: the capital inflow depresses the rental, `r₁ ≤ r₀`, so area
`C = (r₀ − r₁)K₀` is nonnegative for `K₀ ≥ 0`. -/
theorem capitalFlow_rental_falls {fK : ℝ → ℝ} {K₀ Ks : ℝ} (hK₀ : 0 ≤ K₀) (hKs : 0 ≤ Ks)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) :
    fK (K₀ + Ks) ≤ fK K₀ ∧ 0 ≤ capitalFlowRedistribution fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  exact ⟨h, mul_nonneg (by linarith) hK₀⟩

/-- Feenstra, footnote 3, p. 376: with Euler's identities (linear homogeneity)
`y₀ = w₀L + r₀K₀` and `y₁ = w₁L + r₁(K₀ + K*)`, `r₀ = f_K(K₀)`, `r₁ = f_K(K₀ + K*)`, the wage
bill rises by `(w₁ − w₀)L = A + C`. -/
theorem footnote_11_3 {y fK : ℝ → ℝ} {K₀ Ks L w₀ w₁ : ℝ} (hKs : 0 ≤ Ks)
    (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks)))
    (heuler₀ : y K₀ = w₀ * L + fK K₀ * K₀)
    (heuler₁ : y (K₀ + Ks) = w₁ * L + fK (K₀ + Ks) * (K₀ + Ks)) :
    (w₁ - w₀) * L = capitalFlowNetGain fK K₀ Ks + capitalFlowRedistribution fK K₀ Ks := by
  have h := capitalFlow_welfareGain hKs hderiv hanti
  rw [capitalFlowForeignPayment] at h
  rw [capitalFlowRedistribution]
  linarith

/-- Feenstra, p. 376: "area A is the net welfare gain, and it accrues to labor": the wage bill
rises by at least `A` and home capital income `r K₀` falls by `C`. -/
theorem footnote_11_3_labour_gains {y fK : ℝ → ℝ} {K₀ Ks L w₀ w₁ : ℝ} (hK₀ : 0 ≤ K₀)
    (hKs : 0 ≤ Ks) (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks)))
    (heuler₀ : y K₀ = w₀ * L + fK K₀ * K₀)
    (heuler₁ : y (K₀ + Ks) = w₁ * L + fK (K₀ + Ks) * (K₀ + Ks)) :
    capitalFlowNetGain fK K₀ Ks ≤ (w₁ - w₀) * L ∧
      fK (K₀ + Ks) * K₀ = fK K₀ * K₀ - capitalFlowRedistribution fK K₀ Ks := by
  rw [footnote_11_3 hKs hderiv hanti heuler₀ heuler₁]
  refine ⟨by linarith [(capitalFlow_rental_falls hK₀ hKs hanti).2], ?_⟩
  rw [capitalFlowRedistribution]
  ring

/-- The marginal product of capital of `f(1, K) = √K` is strictly decreasing on `[1, 4]`. -/
theorem capitalFlow_sqrt_strictAnti :
    StrictAntiOn (fun K : ℝ => 1 / (2 * Real.sqrt K)) (Icc 1 (1 + 3)) := by
  intro a ha b hb hab
  have ha0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith [ha.1])
  have hlt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (by linarith [ha.1]) hab
  simp only
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Non-vacuity of (11.1) and footnote 3: `f(L, K) = √(LK)` with `L = 1`, `K₀ = 1`, `K* = 3`.
Output rises from `1` to `2`; the rental falls from `1/2` to `1/4`, so `B = 3/4`, the net gain is
`A = 1/4 > 0`, `C = 1/4`, and the wage `w = √K/2` rises from `1/2` to `1`, by `A + C`. -/
theorem capitalFlow_instance :
    (Real.sqrt (1 + 3) - Real.sqrt 1 =
        capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 +
          capitalFlowForeignPayment (fun K => 1 / (2 * Real.sqrt K)) 1 3) ∧
      capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 ∧
      0 < capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 ∧
      capitalFlowRedistribution (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 ∧
      ((1 : ℝ) - 1 / 2) * 1 =
        capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 +
          capitalFlowRedistribution (fun K => 1 / (2 * Real.sqrt K)) 1 3 := by
  have h4 : Real.sqrt (1 + 3) = 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hderiv : ∀ K ∈ Icc (1 : ℝ) (1 + 3),
      HasDerivAt Real.sqrt ((fun K => 1 / (2 * Real.sqrt K)) K) K :=
    fun K hK => Real.hasDerivAt_sqrt (by linarith [hK.1])
  have hanti := capitalFlow_sqrt_strictAnti
  obtain ⟨h1, h2⟩ := equation_11_1 (by norm_num) hderiv hanti.antitoneOn
  have hB : capitalFlowForeignPayment (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 3 / 4 := by
    simp only [capitalFlowForeignPayment, h4]; norm_num
  have hC : capitalFlowRedistribution (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 := by
    simp only [capitalFlowRedistribution, h4, Real.sqrt_one]; norm_num
  have hA : capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 := by
    rw [h4, Real.sqrt_one] at h1
    linarith
  refine ⟨by rw [h1, h2], hA, by rw [hA]; norm_num, hC, by rw [hA, hC]; norm_num⟩

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Capital flows in the two-sector Heckscher–Ohlin model: Mundell (1957)
(Feenstra, Chapter 11, pp. 378–380)

Two countries with identical technologies (MWG's 2 × 2 model `TwoByTwo`, factor `0` labour,
factor `1` capital) and identical homothetic tastes trade freely with endowments in the FPE set.
Good 1 (index `0`) is capital intensive.

* A specific import tariff `t > 0` on good 1 in country 1 raises its rental:
  `r(p₁ + t, p₂) > r(p₁, p₂)`, and also the real rental in terms of both goods, while the wage
  falls (Stolper–Samuelson, Chapter 1's `stolperSamuelson` applied to the model with the goods
  relabelled) (`mundell_tariff_raises_rental`). So with a wedge `t > 0` the rentals can never be
  equal (`mundell_rentals_differ`). Instance in the relabelled Leontief model
  (`mundell_tariff_instance`).
* At fixed goods prices (fixed unit requirements), capital flowing into country 1 raises its
  output of good 1 and lowers its output of good 2 (Rybczynski); with national income, and so
  consumption, unchanged (the foreign capital's earnings are repatriated), imports of good 1 and
  exports of good 2 both fall (`mundell_inflow_reduces_trade`, instance
  `mundell_inflow_instance`).
* The flow ends on the diagonal: the inflow `K* = (L¹/Lʷ)Kʷ − K¹` equalises the capital/labour
  ratios of both countries with the world's, and it is positive exactly when country 1 is labour
  abundant (`mundell_diagonal_inflow`).
* The end state (`mundell_end_state`): with the endowment `λVʷ` (`λ = L¹/Lʷ`), the outputs
  `λYʷ` and `(1 − λ)Yʷ` fully employ both countries at the free-trade prices; country 1's GDP is
  the share `λ` of world GDP, so with identical homothetic tastes total absorption in country 1
  equals its production: both economies are in autarky. Country 1's residents' income, after
  paying `rK*` to foreign capital, is its original GDP `wL¹ + rK¹` (footnote 5), so they consume
  their original bundle; what flows abroad is the payment to foreign capital, a bundle
  proportional to `Yʷ`, so country 1 imports neither good and the tariff collects nothing.
* Product prices are then the free-trade prices, so the rental and the wage are unchanged
  (factor price insensitivity, Chapter 1) (`mundell_rental_unchanged`).

What is derived, precisely: the end state is an equilibrium at the free-trade prices in which
country 1 imports nothing, so the tariff is redundant (it drives no wedge and raises no revenue);
the text's "autarky" is autarky in absorption (production equals the spending located in each
country); the only international flow is the factor payment `rK*`, which is matched by a
proportional bundle of both goods.
-/

namespace Feenstra.Multinationals

open MWG.ConsumerChoice MWG.GeneralEquilibriumExamples Feenstra.TwoSectorModels

/-- Unit costs in the model with the goods relabelled are the original unit costs, swapped. -/
theorem mundell_swap_c (M : TwoByTwo) (v : Fin 2 → ℝ) :
    (twoSectorSwapGoods M).c 0 v = M.c 1 v ∧ (twoSectorSwapGoods M).c 1 v = M.c 0 v :=
  ⟨rfl, rfl⟩

/-- Feenstra, Mundell (1957), p. 378: good 1 capital intensive (`a₁L/a₁K < a₂L/a₂K`), a
specific import tariff `t > 0` on good 1 raises its domestic price to `p₁ + t`; by Stolper–Samuelson
the rental rises, `r(p₁, p₂) < r(p₁ + t, p₂)`; the real rental rises in terms of both goods and
the wage falls (`(w, r)` and `(w', r')` the factor prices at which both goods break even at
`(p₁, p₂)` and `(p₁ + t, p₂)`). -/
theorem mundell_tariff_raises_rental {M : TwoByTwo} (hM : M.IsModel)
    (hKint : ∀ v, StrictlyPositive v → M.a 0 v 0 / M.a 0 v 1 < M.a 1 v 0 / M.a 1 v 1)
    {p₁ p₂ t w r w' r' : ℝ} (ht : 0 < t) (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w')
    (hr' : 0 < r') (h : twoSectorZeroProfit M ![p₁, p₂] w r)
    (h' : twoSectorZeroProfit M ![p₁ + t, p₂] w' r') :
    r < r' ∧ r / p₁ < r' / (p₁ + t) ∧ r / p₂ < r' / p₂ ∧ w' < w := by
  set S := twoSectorSwapGoods M
  have hS : S.IsModel := twoSectorSwapGoods_isModel hM
  have hFI : S.FactorIntensity := hKint
  have hv := twoSector_factorPrices_pos hw hr
  have hv' := twoSector_factorPrices_pos hw' hr'
  have hp₁ : 0 < p₁ := by
    have := h 0
    simp only [Matrix.cons_val_zero, twoSectorUnitCost] at this
    rw [this]; exact TwoByTwo.c_pos hM 0 hv
  have hp₂ : 0 < p₂ := by
    have := h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, twoSectorUnitCost] at this
    rw [this]; exact TwoByTwo.c_pos hM 1 hv
  -- new situation first, old second, in the relabelled model
  have hnew : ∀ j, S.c j ![w', r'] = ![p₂, p₁ + t] j := by
    intro j; fin_cases j
    · simpa [S, mundell_swap_c, twoSectorUnitCost] using (h' 1).symm
    · simpa [S, mundell_swap_c, twoSectorUnitCost] using (h' 0).symm
  have hold : ∀ j, S.c j ![w, r] = ![p₂, p₁] j := by
    intro j; fin_cases j
    · simpa [S, mundell_swap_c, twoSectorUnitCost] using (h 1).symm
    · simpa [S, mundell_swap_c, twoSectorUnitCost] using (h 0).symm
  have hp : (![p₂, p₁] : Fin 2 → ℝ) 1 / (![p₂, p₁ + t] : Fin 2 → ℝ) 1 <
      (![p₂, p₁] : Fin 2 → ℝ) 0 / (![p₂, p₁ + t] : Fin 2 → ℝ) 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_self hp₂.ne']
    rw [div_lt_one (by linarith)]; linarith
  obtain ⟨h1, -, h3, h4⟩ := stolperSamuelson hS hFI hv' hv hnew hold hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h3 h4
  refine ⟨?_, h4, h3, ?_⟩
  · rwa [div_lt_div_iff_of_pos_right hp₂] at h3
  · rwa [div_lt_div_iff_of_pos_right hp₂] at h1

/-- Feenstra, p. 378: with the tariff wedge `t > 0` the rentals of the two countries (at
domestic prices `(p₁ + t, p₂)` and `(p₁, p₂)`) can never be equalised. -/
theorem mundell_rentals_differ {M : TwoByTwo} (hM : M.IsModel)
    (hKint : ∀ v, StrictlyPositive v → M.a 0 v 0 / M.a 0 v 1 < M.a 1 v 0 / M.a 1 v 1)
    {p₁ p₂ t w r w' r' : ℝ} (ht : 0 < t) (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w')
    (hr' : 0 < r') (h : twoSectorZeroProfit M ![p₁, p₂] w r)
    (h' : twoSectorZeroProfit M ![p₁ + t, p₂] w' r') : r ≠ r' :=
  (mundell_tariff_raises_rental hM hKint ht hw hr hw' hr' h h').1.ne

/-- Non-vacuity of `mundell_tariff_raises_rental`: MWG's Leontief model with the goods
relabelled, so good 1 has `a₁ = (1, 2)` (capital intensive) and good 2 `a₂ = (2, 1)`. At
`(p₁, p₂) = (3, 3)` the factor prices are `(1, 1)`; a tariff `t = 1` gives `(4, 3)` and factor
prices `(2/3, 5/3)`: the rental rises from `1` to `5/3`. -/
theorem mundell_tariff_instance :
    (twoSectorSwapGoods leontiefModel).IsModel ∧
      (∀ v, StrictlyPositive v →
        (twoSectorSwapGoods leontiefModel).a 0 v 0 / (twoSectorSwapGoods leontiefModel).a 0 v 1 <
          (twoSectorSwapGoods leontiefModel).a 1 v 0 /
            (twoSectorSwapGoods leontiefModel).a 1 v 1) ∧
      twoSectorZeroProfit (twoSectorSwapGoods leontiefModel) ![3, 3] 1 1 ∧
      twoSectorZeroProfit (twoSectorSwapGoods leontiefModel) ![3 + 1, 3] (2 / 3) (5 / 3) ∧
      (1 : ℝ) < 5 / 3 := by
  refine ⟨twoSectorSwapGoods_isModel leontiefModel_isModel, fun v _ => ?_, fun j => ?_,
    fun j => ?_, by norm_num⟩
  · simp [twoSectorSwapGoods, leontiefModel]; norm_num
  · fin_cases j <;>
      simp [twoSectorUnitCost, TwoByTwo.c, twoSectorSwapGoods, leontiefModel, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;>
      simp [twoSectorUnitCost, TwoByTwo.c, twoSectorSwapGoods, leontiefModel, dotProduct,
        Fin.sum_univ_two] <;> norm_num

/-- Feenstra, p. 379: at fixed product prices (so fixed unit requirements `aᵢL`, `aᵢK`), good 1
capital intensive (`a₁L/a₁K < a₂L/a₂K`), an inflow `δ > 0` of capital into country 1 raises its
output of good 1 and lowers its output of good 2 (Rybczynski). Its residents' consumption `D`
is unchanged (the foreign capital's earnings are paid abroad), so its imports of good 1,
`D₁ − y₁`, and its exports of good 2, `y₂ − D₂`, both fall: trade is reduced. -/
theorem mundell_inflow_reduces_trade {a1L a1K a2L a2K L K δ y1 y2 y1' y2' D1 D2 : ℝ}
    (h1L : 0 < a1L) (h1K : 0 < a1K) (h2L : 0 < a2L) (h2K : 0 < a2K)
    (hKint : a1L / a1K < a2L / a2K) (hδ : 0 < δ)
    (hfeL : a1L * y1 + a2L * y2 = L) (hfeK : a1K * y1 + a2K * y2 = K)
    (hfeL' : a1L * y1' + a2L * y2' = L) (hfeK' : a1K * y1' + a2K * y2' = K + δ) :
    y1 < y1' ∧ y2' < y2 ∧ D1 - y1' < D1 - y1 ∧ y2' - D2 < y2 - D2 := by
  rw [div_lt_div_iff₀ h1K h2K] at hKint
  -- the changes solve `a1L Δ1 + a2L Δ2 = 0`, `a1K Δ1 + a2K Δ2 = δ`
  have hd : 0 < a2L * a1K - a1L * a2K := by linarith
  have e1 : (y1' - y1) * (a2L * a1K - a1L * a2K) = a2L * δ := by
    linear_combination a2L * hfeK' - a2L * hfeK - a2K * hfeL' + a2K * hfeL
  have e2 : (y2 - y2') * (a2L * a1K - a1L * a2K) = a1L * δ := by
    linear_combination a1L * hfeK' - a1L * hfeK - a1K * hfeL' + a1K * hfeL
  have p1 : 0 < y1' - y1 := by
    by_contra hc
    nlinarith [mul_pos h2L hδ, not_lt.mp hc]
  have p2 : 0 < y2 - y2' := by
    by_contra hc
    nlinarith [mul_pos h1L hδ, not_lt.mp hc]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Non-vacuity of `mundell_inflow_reduces_trade`: `a₁ = (1, 2)`, `a₂ = (2, 1)`, `(L, K) = (3, 3)`
gives `y = (1, 1)`; one more unit of capital gives `y' = (5/3, 2/3)`. -/
theorem mundell_inflow_instance :
    (1 : ℝ) / 2 < 2 / 1 ∧ (1 : ℝ) * 1 + 2 * 1 = 3 ∧ (2 : ℝ) * 1 + 1 * 1 = 3 ∧
      (1 : ℝ) * (5 / 3) + 2 * (2 / 3) = 3 ∧ (2 : ℝ) * (5 / 3) + 1 * (2 / 3) = 3 + 1 := by
  norm_num

/-- Feenstra, p. 379: capital flows until the endowment reaches the diagonal. The inflow
`K* = (L¹/Lʷ)Kʷ − K¹` gives country 1 and country 2 the world capital/labour ratio
(`0 < L¹ < Lʷ`), and it is positive exactly when country 1 is labour abundant,
`K¹/L¹ < Kʷ/Lʷ`. -/
theorem mundell_diagonal_inflow {L1 K1 Lw Kw : ℝ} (hL1 : 0 < L1) (hL1w : L1 < Lw) :
    (K1 + (L1 / Lw * Kw - K1)) / L1 = Kw / Lw ∧
      (Kw - (K1 + (L1 / Lw * Kw - K1))) / (Lw - L1) = Kw / Lw ∧
      (0 < L1 / Lw * Kw - K1 ↔ K1 / L1 < Kw / Lw) := by
  have hLw : 0 < Lw := by linarith
  have hd : 0 < Lw - L1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · rw [div_eq_div_iff hd.ne' hLw.ne']; field_simp; ring
  · rw [div_lt_div_iff₀ hL1 hLw, sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hLw]
    constructor <;> intro h <;> linarith

/-- Feenstra, pp. 379–380 and footnote 5, the end state with capital mobility. Unit requirements
`a j` (factor `l` per unit of good `j`) at the free-trade factor prices `(w, r)`; world outputs
`Yʷ` fully employ the world endowment `(Lʷ, Kʷ)` and equal world consumption; country 1 has
labour `L¹`, capital `K¹`, the inflow `K*`, and its endowment `(L¹, K¹ + K*) = λ(Lʷ, Kʷ)`.
Then:
(i) the outputs `λYʷ` and `(1 − λ)Yʷ` fully employ both countries;
(ii) country 1's GDP is `λ` times world GDP, so with identical homothetic tastes the spending
located in country 1, `(GDP¹/GDPʷ)Yʷ`, equals its production (autarky, no imports);
(iii) footnote 5: after paying `rK*` to foreign capital, residents' income is the original GDP
`wL¹ + rK¹`;
(iv) the residents' consumption `((wL¹ + rK¹)/GDPʷ)Yʷ` falls short of production by the
bundle `(rK*/GDPʷ)Yʷ` paid abroad, so with `K* ≥ 0` country 1 imports neither good and the
tariff `t` collects no revenue. -/
theorem mundell_end_state {a : Fin 2 → Fin 2 → ℝ} {Yw : Fin 2 → ℝ}
    {Lw Kw L1 K1 Ks w r t lam : ℝ} (hw : 0 < w) (hr : 0 < r) (hLw : 0 < Lw) (hKw : 0 < Kw)
    (hYw : ∀ j, 0 ≤ Yw j) (hKs : 0 ≤ Ks)
    (hfeL : Yw 0 * a 0 0 + Yw 1 * a 1 0 = Lw) (hfeK : Yw 0 * a 0 1 + Yw 1 * a 1 1 = Kw)
    (hL1 : L1 = lam * Lw) (hK1 : K1 + Ks = lam * Kw) :
    ((lam * Yw 0) * a 0 0 + (lam * Yw 1) * a 1 0 = L1 ∧
      (lam * Yw 0) * a 0 1 + (lam * Yw 1) * a 1 1 = K1 + Ks ∧
      ((1 - lam) * Yw 0) * a 0 0 + ((1 - lam) * Yw 1) * a 1 0 = Lw - L1 ∧
      ((1 - lam) * Yw 0) * a 0 1 + ((1 - lam) * Yw 1) * a 1 1 = Kw - (K1 + Ks)) ∧
    (w * L1 + r * (K1 + Ks)) / (w * Lw + r * Kw) = lam ∧
    (∀ j, (w * L1 + r * (K1 + Ks)) / (w * Lw + r * Kw) * Yw j - lam * Yw j = 0) ∧
    w * L1 + r * (K1 + Ks) - r * Ks = w * L1 + r * K1 ∧
    (∀ j, (w * L1 + r * K1) / (w * Lw + r * Kw) * Yw j - lam * Yw j =
        -(r * Ks / (w * Lw + r * Kw) * Yw j) ∧
      (w * L1 + r * K1) / (w * Lw + r * Kw) * Yw j - lam * Yw j ≤ 0) ∧
    t * ((w * L1 + r * (K1 + Ks)) / (w * Lw + r * Kw) * Yw 0 - lam * Yw 0) = 0 := by
  have hG : 0 < w * Lw + r * Kw := by positivity
  have hshare : (w * L1 + r * (K1 + Ks)) / (w * Lw + r * Kw) = lam := by
    rw [div_eq_iff hG.ne', hL1, hK1]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hshare, fun j => by rw [hshare]; ring, by ring, fun j => ⟨?_, ?_⟩,
    by rw [hshare]; ring⟩
  · rw [hL1, ← hfeL]; ring
  · rw [hK1, ← hfeK]; ring
  · rw [hL1, ← hfeL]; ring
  · rw [hK1, ← hfeK]; ring
  · have : lam = (w * L1 + r * (K1 + Ks)) / (w * Lw + r * Kw) := hshare.symm
    rw [this]; field_simp; ring
  · have : lam = (w * L1 + r * (K1 + Ks)) / (w * Lw + r * Kw) := hshare.symm
    have e : (w * L1 + r * K1) / (w * Lw + r * Kw) * Yw j - lam * Yw j =
        -(r * Ks / (w * Lw + r * Kw) * Yw j) := by rw [this]; field_simp; ring
    rw [e, neg_nonpos]
    exact mul_nonneg (div_nonneg (mul_nonneg hr.le hKs) hG.le) (hYw j)

/-- Non-vacuity of `mundell_end_state`: `a₁ = (1, 2)`, `a₂ = (2, 1)`, `Yʷ = (2, 2)`, so
`(Lʷ, Kʷ) = (6, 6)`; country 1 has `(L¹, K¹) = (3, 2)` (labour abundant), the inflow is `K* = 1`,
`λ = 1/2`; at `(w, r) = (1, 1)` its GDP is `6 = λ · 12`, residents' income is `5`, and the
bundle paid abroad is `(1/12)(2, 2)`. -/
theorem mundell_end_state_instance :
    ((1 / 2 * (2 : ℝ)) * 1 + (1 / 2 * 2) * 2 = 3 ∧ (1 / 2 * (2 : ℝ)) * 2 + (1 / 2 * 2) * 1 = 2 + 1)
      ∧ ((1 : ℝ) * 3 + 1 * (2 + 1)) / (1 * 6 + 1 * 6) = 1 / 2 ∧
      ((1 : ℝ) * 3 + 1 * 2) / (1 * 6 + 1 * 6) * 2 - 1 / 2 * 2 = -(1 * 1 / (1 * 6 + 1 * 6) * 2) := by
  norm_num

/-- Feenstra, p. 379: at the end state the tariff is redundant, both countries face the
free-trade prices `p` and produce both goods, so (factor price insensitivity, Chapter 1) their
factor prices are those of the original free-trade equilibrium: the rental and the wage are
unchanged. -/
theorem mundell_rental_unchanged {M : TwoByTwo} (hM : M.IsModel) (hNo : twoSectorNoFIR M)
    {p : Fin 2 → ℝ} {w r w' r' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r')
    (horig : twoSectorZeroProfit M p w r) (hend : twoSectorZeroProfit M p w' r') :
    w = w' ∧ r = r' :=
  factorPriceInsensitivity hM hNo hw hr hw' hr' horig hend

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vertical multinationals: Helpman (1984c) (Feenstra, Chapter 11, pp. 380–386)

Two factors, unskilled labour `L` and skilled labour `H` (vectors are `(L, H)`). Sector 1 makes
a homogeneous good with unit requirements `(a₁L, a₁H)`; a variety of the differentiated good 2
needs `α` units of `H` (headquarters, fixed cost) and `βȳ` units of `L` (production, at the
zero-profit output `ȳ`). With `Yʲ = (y₁ʲ, N₂ʲ)` (output of good 1, number of varieties) full
employment is `AYʲ = Vʲ` with `A = [[a₁L, βȳ], [a₁H, α]]` (`equation_vertical_AY`). Integrated
world equilibrium: world outputs `(Yʷ, Nʷ)` employ `Vʷ = Yʷ(a₁L, a₁H) + Nʷ(βȳ, α)`.

* Without fragmentation the FPE set is the parallelogram spanned by `Yʷ(a₁L, a₁H)` and
  `Nʷ(βȳ, α)` (Chapter 1's `fpeSet`): `V` lies in it iff both countries are fully employed at
  the integrated equilibrium's techniques with nonnegative outputs (`vertical_parallelogram_iff`,
  from Chapter 1's `fpeSet_iff`).
* With fragmentation, headquarters `(0, α)` and production `(βȳ, 0)` can be located in
  different countries; only sector 2's activity splits (`vertical_sector2_splits`). The FPE set
  becomes the zonotope `verticalZonotope` of the three vectors `Nʷ(βȳ, 0)`, `Yʷ(a₁L, a₁H)`,
  `Nʷ(0, α)` (Dixit–Norman): `V` lies in it iff both countries can be fully employed by some
  split of the world's three activities (`vertical_zonotope_iff`).
* "Vertical multinationals enlarge the FPE set": the parallelogram is contained in the zonotope
  (`vertical_parallelogram_subset_zonotope`), strictly — the corner `Nʷ(βȳ, 0)` (point `R` of
  Figure 11.6) is in the zonotope but not in the parallelogram
  (`vertical_zonotope_strictly_larger`).
* Figure 11.5, p. 382: with industry 1 unskilled-labour intensive (`a₁L/a₁H > βȳ/α`) and the
  trade balanced (`V` and `ADʲ` on a line of slope `−w/q`), a country whose endowment lies above
  its consumption point in skilled labour imports good 1 and is a net exporter of the
  differentiated good (`vertical_trade_pattern`).
* p. 385 and footnote 9: in region `0¹S′Q′` country 1 makes no good 1, so it imports it; its
  multinationals' plants abroad use `L* = βȳN*` unskilled labour, so `N* = L*/(βȳ)`, and their
  headquarters use `αN* = αL*/(βȳ)` of country 1's skilled labour (the segment `C′V′`)
  (`vertical_hq_export`); with zero profits per variety, country 1's goods trade deficit equals
  its "invisible export" `qαN*` of headquarters services (`vertical_current_account`).
* Footnote 7: each country consumes its GDP share of world varieties (`footnote_11_7`).
* Instances (`vertical_instance`).

The figure-reading claims about the minimum-trade selection (balanced intra-industry trade in the
illustrated case, footnote 8, footnote 10, region `0²R′S′Q′`) are not formalised.
-/

namespace Feenstra.Multinationals

open Feenstra.TwoSectorModels

/-- Feenstra, p. 381: factor use `AY = Y₁(a₁L, a₁H) + N₂(βȳ, α)` of outputs `Y = (y₁, N₂)`. -/
def verticalFactorUse (a1L a1H βy α : ℝ) (Y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Y 0 • ![a1L, a1H] + Y 1 • ![βy, α]

/-- Feenstra, p. 383, Figure 11.6: the FPE set with fragmentation, the zonotope (sum of
segments) of the three activity vectors at their world levels: production `Nʷ(βȳ, 0)`, the
homogeneous good `Yʷ(a₁L, a₁H)`, headquarters `Nʷ(0, α)`. -/
def verticalZonotope (a1L a1H βy α Yw Nw : ℝ) : Set (Fin 2 → ℝ) :=
  {V | ∃ s₁ s₂ s₃ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧ 0 ≤ s₃ ∧ s₃ ≤ 1 ∧
    V = s₁ • (Nw • ![βy, 0]) + s₂ • (Yw • ![a1L, a1H]) + s₃ • (Nw • ![0, α])}

/-- Feenstra, p. 381: full employment `AYʲ = Vʲ`, with `A = [[a₁L, βȳ], [a₁H, α]]`. -/
theorem equation_vertical_AY (a1L a1H βy α : ℝ) (Y : Fin 2 → ℝ) :
    (!![a1L, βy; a1H, α] : Matrix (Fin 2) (Fin 2) ℝ).mulVec Y =
      verticalFactorUse a1L a1H βy α Y := by
  funext i
  fin_cases i <;>
    simp [verticalFactorUse, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Feenstra, p. 383: only sector 2's activity fragments: production `(βȳ, 0)` plus
headquarters `(0, α)` is the variety's requirement `(βȳ, α)`; sector 1 keeps the single vector
`(a₁L, a₁H)`. -/
theorem vertical_sector2_splits (βy α : ℝ) : ![βy, 0] + ![0, α] = (![βy, α] : Fin 2 → ℝ) := by
  funext i; fin_cases i <;> simp

/-- Feenstra, p. 381, Figure 11.5: with no fragmentation the FPE set is the parallelogram
spanned by `Yʷ(a₁L, a₁H)` and `Nʷ(βȳ, α)`: `V` lies in it iff, at the integrated equilibrium's
techniques, outputs `Y¹, Y² ≥ 0` fully employ `V` and `Vʷ − V` (Chapter 1's `fpeSet_iff`). -/
theorem vertical_parallelogram_iff {a1L a1H βy α Yw Nw : ℝ} (hdet : a1L * α - βy * a1H ≠ 0)
    (hYw : 0 < Yw) (hNw : 0 < Nw) (V : Fin 2 → ℝ) :
    V ∈ fpeSet (Yw • ![a1L, a1H]) (Nw • ![βy, α]) ↔ ∃ Y Y' : Fin 2 → ℝ, (∀ j, 0 ≤ Y j) ∧
      (∀ j, 0 ≤ Y' j) ∧ verticalFactorUse a1L a1H βy α Y = V ∧
      verticalFactorUse a1L a1H βy α Y' = Yw • ![a1L, a1H] + Nw • ![βy, α] - V := by
  have h := fpeSet_iff (a := ![![a1L, a1H], ![βy, α]]) (D := ![Yw, Nw])
    (by simpa using hdet) (fun j => by fin_cases j <;> simpa) V
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] at h
  simpa [verticalFactorUse] using h

/-- Feenstra, p. 383: fragmentation enlarges the FPE set: the parallelogram is contained in the
zonotope (use the production and headquarters segments in equal proportions). -/
theorem vertical_parallelogram_subset_zonotope (a1L a1H βy α Yw Nw : ℝ) :
    fpeSet (Yw • ![a1L, a1H]) (Nw • ![βy, α]) ⊆ verticalZonotope a1L a1H βy α Yw Nw := by
  rintro V ⟨s₁, s₂, h1, h1', h2, h2', rfl⟩
  refine ⟨s₂, s₁, s₂, h2, h2', h1, h1', h2, h2', ?_⟩
  funext i
  fin_cases i
  · simp; ring
  · simp

/-- Feenstra, p. 383, "This FPE region is clearly larger than the original parallelogram":
with positive requirements and world outputs, the corner `Nʷ(βȳ, 0)` (point `R` of Figure 11.6,
all world production of varieties, no headquarters) lies in the zonotope but not in the
parallelogram. -/
theorem vertical_zonotope_strictly_larger {a1L a1H βy α Yw Nw : ℝ} (ha1H : 0 < a1H)
    (hβy : 0 < βy) (hα : 0 < α) (hYw : 0 < Yw) (hNw : 0 < Nw) :
    Nw • ![βy, 0] ∈ verticalZonotope a1L a1H βy α Yw Nw ∧
      Nw • ![βy, 0] ∉ fpeSet (Yw • ![a1L, a1H]) (Nw • ![βy, α]) := by
  refine ⟨⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩, ?_⟩
  rintro ⟨s₁, s₂, h1, -, h2, -, hV⟩
  have e0 := congrFun hV 0
  have e1 := congrFun hV 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero] at e0 e1
  have t1 := mul_nonneg h1 (mul_pos hYw ha1H).le
  have t2 := mul_nonneg h2 (mul_pos hNw hα).le
  have hs₁ : s₁ * (Yw * a1H) = 0 := by linarith
  have hs₂ : s₂ * (Nw * α) = 0 := by linarith
  have z1 : s₁ = 0 := by
    rcases mul_eq_zero.mp hs₁ with h | h
    · exact h
    · exact absurd h (mul_pos hYw ha1H).ne'
  have z2 : s₂ = 0 := by
    rcases mul_eq_zero.mp hs₂ with h | h
    · exact h
    · exact absurd h (mul_pos hNw hα).ne'
  rw [z1, z2] at e0
  have := mul_pos hNw hβy
  linarith

/-- Feenstra, p. 383 (Dixit–Norman FPE set with three activities): `V` lies in the zonotope iff
the world's three activities can be split between the countries, country 1 doing `y₁ ≤ Yʷ` of
good 1, production of `n_P ≤ Nʷ` varieties and headquarters for `n_H ≤ Nʷ` varieties, so that
country 1 is fully employed at `V` and country 2 at `Vʷ − V`, all at the integrated
equilibrium's factor prices. -/
theorem vertical_zonotope_iff {a1L a1H βy α Yw Nw : ℝ} (hYw : 0 < Yw) (hNw : 0 < Nw)
    (V : Fin 2 → ℝ) :
    V ∈ verticalZonotope a1L a1H βy α Yw Nw ↔ ∃ y₁ nP nH : ℝ, 0 ≤ y₁ ∧ y₁ ≤ Yw ∧ 0 ≤ nP ∧
      nP ≤ Nw ∧ 0 ≤ nH ∧ nH ≤ Nw ∧ y₁ • ![a1L, a1H] + nP • ![βy, 0] + nH • ![0, α] = V ∧
      (Yw - y₁) • ![a1L, a1H] + (Nw - nP) • ![βy, 0] + (Nw - nH) • ![0, α] =
        Yw • ![a1L, a1H] + Nw • ![βy, α] - V := by
  constructor
  · rintro ⟨s₁, s₂, s₃, h1, h1', h2, h2', h3, h3', rfl⟩
    refine ⟨s₂ * Yw, s₁ * Nw, s₃ * Nw, mul_nonneg h2 hYw.le, by nlinarith,
      mul_nonneg h1 hNw.le, by nlinarith, mul_nonneg h3 hNw.le, by nlinarith, ?_, ?_⟩
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
  · rintro ⟨y₁, nP, nH, hy, hy', hP, hP', hH, hH', hV, -⟩
    refine ⟨nP / Nw, y₁ / Yw, nH / Nw, div_nonneg hP hNw.le, (div_le_one hNw).2 hP',
      div_nonneg hy hYw.le, (div_le_one hYw).2 hy', div_nonneg hH hNw.le,
      (div_le_one hNw).2 hH', ?_⟩
    rw [← hV]
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp

/-- Feenstra, p. 382, Figure 11.5: industry 1 unskilled-labour intensive (`a₁L/a₁H > βȳ/α`,
written `βȳ a₁H < a₁L α`), production `Y` employs `V = Y₁a₁ + Y₂a₂`, consumption `D` embodies
`AD = D₁a₁ + D₂a₂`, trade is balanced (`w(V_L − AD_L) + q(V_H − AD_H) = 0`, the line of slope
`−w/q`), and the endowment has more skilled labour than consumption embodies (`AD_H < V_H`).
Then the country imports good 1 (`Y₁ < D₁`) and is a net exporter of the differentiated good
(`D₂ < Y₂`). -/
theorem vertical_trade_pattern {a1L a1H βy α w q Y1 Y2 D1 D2 : ℝ} (ha1L : 0 < a1L)
    (ha1H : 0 < a1H) (hβy : 0 < βy) (hα : 0 < α) (hint : βy * a1H < a1L * α)
    (hw : 0 < w) (hq : 0 < q)
    (hbal : w * ((Y1 * a1L + Y2 * βy) - (D1 * a1L + D2 * βy)) +
      q * ((Y1 * a1H + Y2 * α) - (D1 * a1H + D2 * α)) = 0)
    (hH : D1 * a1H + D2 * α < Y1 * a1H + Y2 * α) : Y1 < D1 ∧ D2 < Y2 := by
  set u := Y1 - D1
  set v := Y2 - D2
  have hdH : 0 < u * a1H + v * α := by simp only [u, v]; linarith
  have hdL : u * a1L + v * βy < 0 := by
    have e : w * (u * a1L + v * βy) = -(q * (u * a1H + v * α)) := by
      simp only [u, v]; linarith
    by_contra hc
    nlinarith [not_lt.mp hc, mul_pos hq hdH]
  have hd : 0 < a1L * α - βy * a1H := by linarith
  have eu : u * (a1L * α - βy * a1H) = α * (u * a1L + v * βy) - βy * (u * a1H + v * α) := by
    ring
  have ev : v * (a1L * α - βy * a1H) = a1L * (u * a1H + v * α) - a1H * (u * a1L + v * βy) := by
    ring
  have hud : u * (a1L * α - βy * a1H) < 0 := by
    rw [eu]; nlinarith [mul_neg_of_pos_of_neg hα hdL, mul_pos hβy hdH]
  have hvd : 0 < v * (a1L * α - βy * a1H) := by
    rw [ev]; nlinarith [mul_neg_of_pos_of_neg ha1H hdL, mul_pos ha1L hdH]
  constructor
  · have : u < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.mp hc) hd.le
      linarith
    simp only [u] at this; linarith
  · have : 0 < v := by
      by_contra hc
      have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) hd.le
      linarith
    simp only [v] at this; linarith

/-- Feenstra, p. 385 and footnote 9, region `0¹S′Q′` of Figure 11.6: country 1 makes no good 1
but world consumption of it is positive, so it imports good 1 (its consumption `s¹Yʷ > 0`).
Its firms make `n_P` varieties at home and run headquarters for `n_H ≥ n_P` varieties; the
`N* = n_H − n_P` plants abroad use `L* = βȳN*` of country 2's unskilled labour. Then
`N* = L*/(βȳ)`, the headquarters services exported use `αN* = αL*/(βȳ)` of country 1's skilled
labour, and country 1's endowment is `n_P(βȳ, α) + (0, αN*)`: the vertical segment `C′V′` has
length `αN*`. -/
theorem vertical_hq_export {βy α nP nH s Yw : ℝ} (hβy : 0 < βy) (hs : 0 < s) (hYw : 0 < Yw) :
    (0 : ℝ) < s * Yw - 0 ∧ (βy * (nH - nP)) / βy = nH - nP ∧
      α * (nH - nP) = α * (βy * (nH - nP)) / βy ∧
      (0 : ℝ) • ![(0 : ℝ), 0] + nP • ![βy, 0] + nH • ![0, α] =
        nP • ![βy, α] + ![0, α * (nH - nP)] := by
  refine ⟨by simpa using mul_pos hs hYw, by field_simp, by field_simp, ?_⟩
  funext i
  fin_cases i
  · simp
  · simp; ring

/-- Feenstra, p. 385: the current account of country 1 in region `0¹S′Q′`. With factor prices
`w` (unskilled) and `q` (skilled), endowment `(L¹, H¹) = n_P(βȳ, α) + (0, αN*)`, zero profits
per variety (`p ȳ = wβȳ + qα`), and spending equal to income `wL¹ + qH¹`, the excess of spending
over the value `n_P p ȳ` of goods produced at home (its balance-of-trade deficit) equals the
"invisible export" `qαN*` of headquarters services. -/
theorem vertical_current_account {w q p ybar βy α nP Ns L1 H1 : ℝ}
    (hL : L1 = nP * βy) (hH : H1 = nP * α + α * Ns) (hzp : p * ybar = w * βy + q * α) :
    (w * L1 + q * H1) - nP * (p * ybar) = q * α * Ns := by
  rw [hL, hH, hzp]; ring

/-- Feenstra, footnote 7, p. 382: country `j` consumes `Dʲ = (d₁ʲ, (N¹ + N²)sʲ)`, its GDP share
of world varieties; with shares summing to one the countries' variety consumption adds up to
world varieties. -/
theorem footnote_11_7 {N1 N2 s1 s2 : ℝ} (hs : s1 + s2 = 1) :
    (N1 + N2) * s1 + (N1 + N2) * s2 = N1 + N2 := by
  rw [← mul_add, hs, mul_one]

/-- Non-vacuity: `a₁ = (2, 1)`, `(βȳ, α) = (1, 2)` (industry 1 unskilled intensive,
`1 · 1 < 2 · 2`), `Yʷ = Nʷ = 1`: the point `(1, 0)` is in the zonotope but not in the
parallelogram. -/
theorem vertical_instance :
    (1 : ℝ) • ![(1 : ℝ), 0] ∈ verticalZonotope 2 1 1 2 1 1 ∧
      (1 : ℝ) • ![(1 : ℝ), 0] ∉ fpeSet ((1 : ℝ) • ![2, 1]) ((1 : ℝ) • ![1, 2]) :=
  vertical_zonotope_strictly_larger (a1L := 2) (a1H := 1) (βy := 1) (α := 2)
    (Yw := 1) (Nw := 1) one_pos one_pos two_pos one_pos one_pos

/-- Non-vacuity of `vertical_trade_pattern`: `a₁ = (2, 1)`, `(βȳ, α) = (1, 2)`; production
`Y = (0, 1)` employs `V = (1, 2)`, consumption `D = (1/2, 1/2)` embodies `(3/2, 3/2)`, trade
balances at `w = q = 1` and `V_H = 2 > 3/2`: the country imports good 1 (`0 < 1/2`) and exports
varieties (`1/2 < 1`). -/
theorem vertical_trade_pattern_instance : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 :=
  vertical_trade_pattern (a1L := 2) (a1H := 1) (βy := 1) (α := 2) (w := 1) (q := 1)
    two_pos one_pos one_pos two_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num)

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Horizontal multinationals: Markusen–Venables (Feenstra, Chapter 11, pp. 386–390)

A firm in country `i` already sells at home and chooses between exporting to `j` (iceberg cost
`Tⁱʲ ≥ 1`, f.o.b. price `pⁱ`, c.i.f. price `pⁱʲ = Tⁱʲpⁱ`) and opening a second plant in `j`
(plant fixed cost `αʲ` paid at the wage `wʲ`). Labour is the only factor, marginal labour `β`.

* (11.2)–(11.3): CES demand `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` with price index
  `Pʲ = (Σᵢ Nⁱ(pⁱʲ)^{1−σ})^{1/(1−σ)}`: Chapter 5's (5.24)–(5.25) (`borderDemand`,
  `borderPriceIndex`) at the c.i.f. prices; the demands maximise utility, exhaust the budget and
  `Pʲ` is the utility price index (`equation_11_2`, `equation_11_3`).
* (11.4): export profit `pⁱyⁱ − wⁱβyⁱ = (pⁱ − wⁱβ)Tⁱʲcⁱʲ` (`equation_11_4`); it is the monopoly
  profit for the demand `k p^{−σ}`, `k = (Tⁱʲ)^{1−σ}(Pʲ)^{σ−1}Yʲ`
  (`horizontalExportProfit_eq_priceProfit`), so the optimal price is `pⁱ(1 − 1/σ) = βwⁱ`, the
  unique maximiser (`horizontal_optimal_price`, from Chapter 5's `equation_5_10_markup`).
* (11.5): the maximised export profit is `pⁱyⁱ/σ = (1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ` (`equation_11_5`).
* (11.2′), (11.5′): plant profit `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ` (`equation_11_5_prime`). The
  printed (11.5′) has `wⁱαʲ`: false whenever `wⁱ ≠ wʲ` and `αʲ ≠ 0`
  (`equation_11_5_prime_printed_false`).
* (11.6), (11.6′): plant beats export (`horizontalPlantBeatsExport`), equivalent to comparing the
  profits (11.5′) and (11.5) (`equation_11_6`).
* (11.7): (11.6) and (11.6′) imply the product condition (`equation_11_7`); it is necessary but
  not sufficient (`equation_11_7_not_sufficient`).
* **Markusen–Venables theorem**, with prices, price indexes and wages held fixed (the text's own
  reading, footnotes 12–13): (a) higher transport costs preserve (11.6), (11.6′) and (11.7)
  (`markusenVenables_a`), and footnote 12's monotonicity of the two sides of (11.7) in `T`
  (`footnote_11_12_transport`); (b) lower plant fixed costs preserve them
  (`markusenVenables_b`, `footnote_11_12_fixedCost`); (c) scaling both GDPs up (shares fixed)
  preserves (11.6), (11.6′) and (11.7) (`markusenVenables_c_size`), and with symmetric cost
  terms more similar GDPs (sum fixed) preserve (11.7) (`markusenVenables_c_similar_symmetric`).
  As stated without the symmetry, "more similar GDPs" is false: with fixed costs differing
  across countries, equalising GDPs at a fixed total destroys both (11.6) and (11.6′)
  (`markusenVenables_c_similarity_printed_false`) and also (11.7)
  (`markusenVenables_c_similarity_11_7_printed_false`).
* (11.8): `YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ = (Yⁱ + Yʲ)²[1 − (sⁱ)² − (sʲ)²]/2`, and the dispersion index is
  at most `1/2`, with equality iff the shares are equal (Chapter 5's `helpmanDispersion`)
  (`equation_11_8`, `markusenVenables_dispersion_le`, `markusenVenables_dispersion_eq_half_iff`);
  (11.7′) is (11.7) divided by `Yⁱ + Yʲ` (`equation_11_7_prime`).
-/

namespace Feenstra.Multinationals

open Real Finset Feenstra.GravityIncreasingReturns TIO.Monopoly

/-- Feenstra, (11.2), p. 387: with the c.i.f. prices `pⁱʲ = Tⁱʲpⁱ`, `σ > 1`, positive varieties
and prices, the CES demands `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` maximise `Σᵢ Nⁱ cᵢ^{(σ−1)/σ}` over
bundles within the budget `Yʲ`, and they exhaust it (Chapter 5's (5.24)). -/
theorem equation_11_2 {ι : Type*} [Fintype ι] [Nonempty ι] {N p T : ι → ℝ} {σ Y : ℝ}
    (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hT : ∀ i, 0 < T i) (hσ : 1 < σ) (hY : 0 < Y) :
    (∀ c' : ι → ℝ, (∀ i, 0 ≤ c' i) → ∑ i, N i * (T i * p i) * c' i ≤ Y →
      ∑ i, N i * c' i ^ ((σ - 1) / σ) ≤
        ∑ i, N i * borderDemand N (fun i => T i * p i) σ Y i ^ ((σ - 1) / σ)) ∧
      ∑ i, N i * (T i * p i) * borderDemand N (fun i => T i * p i) σ Y i = Y := by
  have hc : ∀ i, 0 < T i * p i := fun i => mul_pos (hT i) (hp i)
  exact ⟨fun c' hc' hbud => equation_5_24 hN hc hσ hY c' hc' hbud,
    border_demand_budget Y hN hc (by linarith)⟩

/-- Feenstra, (11.3), p. 387: `(Pʲ)^{1−σ} = Σᵢ Nⁱ(pⁱʲ)^{1−σ}`, and `Pʲ` is the utility price
index: at the demands (11.2) utility is `(Yʲ/Pʲ)^{(σ−1)/σ}` (Chapter 5's (5.25)). -/
theorem equation_11_3 {ι : Type*} [Fintype ι] [Nonempty ι] {N p : ι → ℝ} {σ Y : ℝ}
    (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hY : 0 < Y) :
    borderPriceIndex N p σ ^ (1 - σ) = ∑ i, N i * p i ^ (1 - σ) ∧
      ∑ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) =
        (Y / borderPriceIndex N p σ) ^ ((σ - 1) / σ) :=
  ⟨borderPriceIndex_rpow hN hp (by linarith),
    equation_5_25 hN hp (by linarith) (by linarith) hY⟩

/-- Feenstra, (11.4), p. 387: the export profit at the f.o.b. price `pⁱ`,
`(pⁱ − wⁱβ)Tⁱʲcⁱʲ` with `cⁱʲ = (Tⁱʲpⁱ/Pʲ)^{−σ}(Yʲ/Pʲ)`. -/
noncomputable def horizontalExportProfit (σ β wi Tij Pj Yj pi : ℝ) : ℝ :=
  (pi - wi * β) * Tij * ((Tij * pi / Pj) ^ (-σ) * (Yj / Pj))

/-- Feenstra, (11.5′), p. 388: the profit of a plant in `j` selling locally at `pʲ`,
`pʲyʲ − wʲ(βyʲ + αʲ)` with `yʲ = cʲ = (pʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` (11.2′). -/
noncomputable def horizontalPlantProfit (σ β wj αj Pj Yj pj : ℝ) : ℝ :=
  pj * ((pj / Pj) ^ (-σ) * (Yj / Pj)) - wj * (β * ((pj / Pj) ^ (-σ) * (Yj / Pj)) + αj)

/-- Feenstra, (11.6), p. 388: a second plant in `j` is at least as profitable as exporting
from `i`: `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ ≥ (1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ`. With the roles of `i` and `j`
exchanged this is (11.6′). -/
def horizontalPlantBeatsExport (σ wj αj pj Pj Yj pi Tij : ℝ) : Prop :=
  (1 / σ) * (pi * Tij / Pj) ^ (1 - σ) * Yj ≤ (1 / σ) * (pj / Pj) ^ (1 - σ) * Yj - wj * αj

/-- Feenstra, (11.7), p. 389: the product condition
`[1 − (TⁱʲTʲⁱ)^{1−σ}]YⁱYʲ(pⁱpʲ/PⁱPʲ)^{1−σ} ≥ σwⁱαⁱYʲ(pⁱTⁱʲ/Pʲ)^{1−σ} +
σwʲαʲYⁱ(pʲTʲⁱ/Pⁱ)^{1−σ} + σ²wⁱαⁱwʲαʲ`. -/
def horizontalProductCondition (σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj : ℝ) : Prop :=
  σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) + σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ) +
      σ ^ 2 * wi * αi * wj * αj ≤
    (1 - (Tij * Tji) ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ)

/-- Feenstra, (11.4), p. 387: with output `yⁱ = cⁱʲTⁱʲ` (iceberg costs), revenue less variable
cost is `pⁱyⁱ − wⁱβyⁱ = (pⁱ − wⁱβ)Tⁱʲcⁱʲ`. -/
theorem equation_11_4 (pi wi β Tij c : ℝ) :
    pi * (c * Tij) - wi * β * (c * Tij) = (pi - wi * β) * Tij * c := by ring

/-- The export profit is Tirole's monopoly profit for the demand `k p^{−σ}` in the f.o.b. price,
`k = (Tⁱʲ)^{1−σ}(Pʲ)^{σ−1}Yʲ`, with linear cost `βwⁱ q`. -/
theorem horizontalExportProfit_eq_priceProfit {σ β wi Tij Pj Yj pi : ℝ} (hT : 0 < Tij)
    (hP : 0 < Pj) (hp : 0 < pi) :
    horizontalExportProfit σ β wi Tij Pj Yj pi =
      priceProfit (fun x => Tij ^ (1 - σ) * Pj ^ (σ - 1) * Yj * x ^ (-σ))
        (fun q => β * wi * q) pi := by
  have e1 : (Tij * pi / Pj) ^ (-σ) = Tij ^ (-σ) * pi ^ (-σ) / Pj ^ (-σ) := by
    rw [div_rpow (mul_pos hT hp).le hP.le, mul_rpow hT.le hp.le]
  have e2 : Tij ^ (1 - σ) = Tij * Tij ^ (-σ) := by
    rw [sub_eq_add_neg, rpow_add hT, rpow_one]
  have e3 : Pj ^ (σ - 1) = Pj ^ σ / Pj := rpow_sub_one hP.ne' σ
  have e4 : Pj ^ (-σ) = (Pj ^ σ)⁻¹ := rpow_neg hP.le σ
  have h5 : 0 < Pj ^ σ := rpow_pos_of_pos hP σ
  rw [horizontalExportProfit, priceProfit, e1, e2, e3, e4]
  field_simp

/-- Feenstra, p. 388: for `σ > 1` and `βwⁱ > 0`, the export profit (11.4) is maximised over
`pⁱ > 0` by `pⁱ = σβwⁱ/(σ − 1)`, i.e. `pⁱ(1 − 1/σ) = βwⁱ`, and by no other price (Chapter 5's
`equation_5_10_markup`). -/
theorem horizontal_optimal_price {σ β wi Tij Pj Yj : ℝ} (hσ : 1 < σ) (hβw : 0 < β * wi)
    (hT : 0 < Tij) (hP : 0 < Pj) (hY : 0 < Yj) :
    (0 < σ * (β * wi) / (σ - 1) ∧ ∀ p, 0 < p →
      horizontalExportProfit σ β wi Tij Pj Yj p ≤
        horizontalExportProfit σ β wi Tij Pj Yj (σ * (β * wi) / (σ - 1))) ∧
      (∀ pm, 0 < pm → (∀ p, 0 < p → horizontalExportProfit σ β wi Tij Pj Yj p ≤
        horizontalExportProfit σ β wi Tij Pj Yj pm) → pm = σ * (β * wi) / (σ - 1)) ∧
      σ * (β * wi) / (σ - 1) * (1 - 1 / σ) = β * wi := by
  have hk : 0 < Tij ^ (1 - σ) * Pj ^ (σ - 1) * Yj :=
    mul_pos (mul_pos (rpow_pos_of_pos hT _) (rpow_pos_of_pos hP _)) hY
  obtain ⟨⟨hpos, hmax⟩, huniq⟩ := equation_5_10_markup hk hβw hσ
  refine ⟨⟨hpos, fun p hp => ?_⟩, fun pm hpm hmaxm => ?_, ?_⟩
  · rw [horizontalExportProfit_eq_priceProfit hT hP hp,
      horizontalExportProfit_eq_priceProfit hT hP hpos]
    exact hmax p hp
  · refine huniq pm ⟨hpm, fun p hp => ?_⟩
    have := hmaxm p hp
    rwa [horizontalExportProfit_eq_priceProfit hT hP hp,
      horizontalExportProfit_eq_priceProfit hT hP hpm] at this
  · have : σ - 1 ≠ 0 := by linarith
    have : σ ≠ 0 := by linarith
    field_simp

/-- Feenstra, (11.5), p. 388: at the optimal price `pⁱ(1 − 1/σ) = βwⁱ` the export profit is
`pⁱyⁱ/σ = (pⁱTⁱʲ/σ)(pⁱTⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ) = (1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ`. -/
theorem equation_11_5 {σ β wi Tij Pj Yj pi : ℝ} (hT : 0 < Tij) (hP : 0 < Pj)
    (hp : 0 < pi) (hopt : pi * (1 - 1 / σ) = β * wi) :
    horizontalExportProfit σ β wi Tij Pj Yj pi =
        pi * (Tij * ((pi * Tij / Pj) ^ (-σ) * (Yj / Pj))) / σ ∧
      pi * (Tij * ((pi * Tij / Pj) ^ (-σ) * (Yj / Pj))) / σ =
        pi * Tij / σ * (pi * Tij / Pj) ^ (-σ) * (Yj / Pj) ∧
      pi * Tij / σ * (pi * Tij / Pj) ^ (-σ) * (Yj / Pj) =
        1 / σ * (pi * Tij / Pj) ^ (1 - σ) * Yj := by
  have hm : pi - wi * β = pi / σ := by
    have : pi - pi / σ = β * wi := by rw [← hopt]; ring
    linarith
  have hv := border_value_identity (σ := σ) (Y := Yj) (mul_pos hp hT) hP
  refine ⟨?_, by ring, ?_⟩
  · rw [horizontalExportProfit, hm, mul_comm Tij pi]; ring
  · have : pi * Tij / σ * (pi * Tij / Pj) ^ (-σ) * (Yj / Pj) =
        1 / σ * (pi * Tij * ((pi * Tij / Pj) ^ (-σ) * (Yj / Pj))) := by ring
    rw [this, hv]; ring

/-- Feenstra, (11.5′), p. 388, corrected: at the optimal price `pʲ(1 − 1/σ) = βwʲ` the plant
profit is `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ` (the fixed cost is paid at country `j`'s wage). -/
theorem equation_11_5_prime {σ β wj αj Pj Yj pj : ℝ} (hP : 0 < Pj) (hp : 0 < pj)
    (hopt : pj * (1 - 1 / σ) = β * wj) :
    horizontalPlantProfit σ β wj αj Pj Yj pj = 1 / σ * (pj / Pj) ^ (1 - σ) * Yj - wj * αj := by
  have hm : pj - wj * β = pj / σ := by
    have : pj - pj / σ = β * wj := by rw [← hopt]; ring
    linarith
  have hv := border_value_identity (σ := σ) (Y := Yj) hp hP
  have : horizontalPlantProfit σ β wj αj Pj Yj pj =
      1 / σ * (pj * ((pj / Pj) ^ (-σ) * (Yj / Pj))) - wj * αj := by
    rw [horizontalPlantProfit]
    have : pj * ((pj / Pj) ^ (-σ) * (Yj / Pj)) -
        wj * (β * ((pj / Pj) ^ (-σ) * (Yj / Pj)) + αj) =
        (pj - wj * β) * ((pj / Pj) ^ (-σ) * (Yj / Pj)) - wj * αj := by ring
    rw [this, hm]; ring
  rw [this, hv]; ring

/-- Feenstra, (11.5′), p. 388, as printed with `wⁱαʲ` in place of `wʲαʲ`, is false: `σ = 2`,
`β = 1`, `wʲ = 1`, `pʲ = 2` (optimal), `Pʲ = 2`, `Yʲ = 2`, `αʲ = 1` give plant profit `0`, while
the printed right side with `wⁱ = 2` is `−1`. -/
theorem equation_11_5_prime_printed_false :
    ¬ ∀ σ β wi wj αj Pj Yj pj : ℝ, 1 < σ → 0 < Pj → 0 < pj → pj * (1 - 1 / σ) = β * wj →
      horizontalPlantProfit σ β wj αj Pj Yj pj = 1 / σ * (pj / Pj) ^ (1 - σ) * Yj - wi * αj := by
  intro h
  have h1 := h 2 1 2 1 1 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := equation_11_5_prime (σ := 2) (β := 1) (wj := 1) (αj := 1) (Pj := 2) (Yj := 2)
    (pj := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [h2] at h1
  norm_num at h1

/-- Feenstra, (11.6), p. 388: at optimal prices, the plant profit (11.5′) is at least the export
profit (11.5) iff the condition (11.6) holds. -/
theorem equation_11_6 {σ β wi wj αj Tij Pj Yj pi pj : ℝ} (hT : 0 < Tij)
    (hP : 0 < Pj) (hpi : 0 < pi) (hpj : 0 < pj) (hopti : pi * (1 - 1 / σ) = β * wi)
    (hoptj : pj * (1 - 1 / σ) = β * wj) :
    horizontalExportProfit σ β wi Tij Pj Yj pi ≤ horizontalPlantProfit σ β wj αj Pj Yj pj ↔
      horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij := by
  obtain ⟨e1, e2, e3⟩ := equation_11_5 (Yj := Yj) hT hP hpi hopti
  rw [e1, e2, e3, equation_11_5_prime hP hpj hoptj, horizontalPlantBeatsExport]

/-- Feenstra, (11.7), p. 389: (11.6) and (11.6′) together imply the product condition (11.7)
(move the fixed costs right, multiply by `σ`, multiply the two inequalities). -/
theorem equation_11_7 {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj : ℝ} (hσ : 0 < σ)
    (hTij : 0 < Tij) (hTji : 0 < Tji) (hYi : 0 < Yi) (hYj : 0 < Yj) (hpi : 0 < pi)
    (hpj : 0 < pj) (hPi : 0 < Pi) (hPj : 0 < Pj) (hwαi : 0 ≤ wi * αi) (hwαj : 0 ≤ wj * αj)
    (h6 : horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij)
    (h6' : horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji) :
    horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj := by
  unfold horizontalPlantBeatsExport at h6 h6'
  unfold horizontalProductCondition
  have e : ∀ x : ℝ, σ * (1 / σ * x) = x := fun x => by field_simp
  have hj : (pi * Tij / Pj) ^ (1 - σ) * Yj + σ * (wj * αj) ≤ (pj / Pj) ^ (1 - σ) * Yj := by
    have := mul_le_mul_of_nonneg_left h6 hσ.le
    rw [mul_sub, mul_assoc (1 / σ), mul_assoc (1 / σ), e, e] at this
    linarith
  have hi : (pj * Tji / Pi) ^ (1 - σ) * Yi + σ * (wi * αi) ≤ (pi / Pi) ^ (1 - σ) * Yi := by
    have := mul_le_mul_of_nonneg_left h6' hσ.le
    rw [mul_sub, mul_assoc (1 / σ), mul_assoc (1 / σ), e, e] at this
    linarith
  have hBj : 0 ≤ (pi * Tij / Pj) ^ (1 - σ) * Yj := mul_nonneg (rpow_nonneg (by positivity) _) hYj.le
  have hBi : 0 ≤ (pj * Tji / Pi) ^ (1 - σ) * Yi := mul_nonneg (rpow_nonneg (by positivity) _) hYi.le
  have hprod := mul_le_mul hi hj (by positivity) (le_trans (by positivity) hi)
  have k0 : (pi / Pi) ^ (1 - σ) * (pj / Pj) ^ (1 - σ) = (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
    rw [← mul_rpow (div_pos hpi hPi).le (div_pos hpj hPj).le]
    congr 1; field_simp
  have key : pj * Tji / Pi * (pi * Tij / Pj) = Tij * Tji * (pi * pj / (Pi * Pj)) := by
    field_simp
  have k1 : (pj * Tji / Pi) ^ (1 - σ) * (pi * Tij / Pj) ^ (1 - σ) =
      (Tij * Tji) ^ (1 - σ) * (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
    rw [← mul_rpow (by positivity : (0 : ℝ) ≤ pj * Tji / Pi)
        (by positivity : (0 : ℝ) ≤ pi * Tij / Pj),
      ← mul_rpow (mul_pos hTij hTji).le (by positivity : (0 : ℝ) ≤ pi * pj / (Pi * Pj)), key]
  have eA : (pi / Pi) ^ (1 - σ) * Yi * ((pj / Pj) ^ (1 - σ) * Yj) =
      (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
    rw [← k0]; ring
  have eB : (pj * Tji / Pi) ^ (1 - σ) * Yi * ((pi * Tij / Pj) ^ (1 - σ) * Yj) =
      (Tij * Tji) ^ (1 - σ) * ((Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ)) := by
    have : (pj * Tji / Pi) ^ (1 - σ) * Yi * ((pi * Tij / Pj) ^ (1 - σ) * Yj) =
        ((pj * Tji / Pi) ^ (1 - σ) * (pi * Tij / Pj) ^ (1 - σ)) * (Yi * Yj) := by ring
    rw [this, k1]; ring
  nlinarith [hprod, eA, eB]

/-- Feenstra, p. 389: (11.7) is only a necessary condition. With `σ = 2`, `Tⁱʲ = Tʲⁱ = 2`, all
prices, price indexes and wages one, `αⁱ = 1`, `αʲ = 0`, `Yⁱ = 2`, `Yʲ = 1`, (11.7) holds
(`3/2 ≥ 1`) but (11.6′) fails (`0 < 1/2`). -/
theorem equation_11_7_not_sufficient :
    horizontalProductCondition 2 2 2 2 1 1 1 1 1 1 1 1 0 ∧
      ¬ horizontalPlantBeatsExport 2 1 1 1 1 2 1 2 := by
  unfold horizontalProductCondition horizontalPlantBeatsExport
  norm_num [rpow_neg_one]

/-- Feenstra, footnote 12, p. 389, transport costs: for `σ > 1`, with prices and price indexes
fixed, raising `Tⁱʲ` and `Tʲⁱ` raises the left side of (11.7) and lowers its right side. -/
theorem footnote_11_12_transport {σ Tij Tji Tij' Tji' Yi Yj pi pj Pi Pj wi wj αi αj : ℝ}
    (hσ : 1 < σ) (hTij : 0 < Tij) (hTji : 0 < Tji) (hij : Tij ≤ Tij') (hji : Tji ≤ Tji')
    (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi) (hPj : 0 < Pj)
    (hwαi : 0 ≤ wi * αi) (hwαj : 0 ≤ wj * αj) :
    (1 - (Tij * Tji) ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) ≤
        (1 - (Tij' * Tji') ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) ∧
      σ * wi * αi * Yj * (pi * Tij' / Pj) ^ (1 - σ) +
          σ * wj * αj * Yi * (pj * Tji' / Pi) ^ (1 - σ) ≤
        σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) +
          σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ) := by
  have hz : 1 - σ ≤ 0 := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hT : (Tij' * Tji') ^ (1 - σ) ≤ (Tij * Tji) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (mul_pos hTij hTji) (mul_le_mul hij hji hTji.le (by linarith)) hz
  have h1 : (pi * Tij' / Pj) ^ (1 - σ) ≤ (pi * Tij / Pj) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij hpi.le) hPj.le) hz
  have h2 : (pj * Tji' / Pi) ^ (1 - σ) ≤ (pj * Tji / Pi) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hji hpj.le) hPi.le) hz
  have hX : 0 ≤ (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) :=
    mul_nonneg (mul_nonneg hYi hYj) (rpow_nonneg (by positivity) _)
  have ci : 0 ≤ σ * (wi * αi) * Yj := mul_nonneg (mul_nonneg hσ0 hwαi) hYj
  have cj : 0 ≤ σ * (wj * αj) * Yi := mul_nonneg (mul_nonneg hσ0 hwαj) hYi
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hT hX]
  · nlinarith [mul_le_mul_of_nonneg_left h1 ci, mul_le_mul_of_nonneg_left h2 cj]

/-- Feenstra, footnote 12, p. 389, fixed costs: the right side of (11.7) is increasing in the
plant fixed costs `αⁱ`, `αʲ` (given nonnegative wages, GDPs and fixed costs). -/
theorem footnote_11_12_fixedCost {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj αi' αj' : ℝ}
    (hσ : 0 ≤ σ) (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hαi : 0 ≤ αi')
    (hαj : 0 ≤ αj') (hi : αi' ≤ αi) (hj : αj' ≤ αj) (hpi : 0 < pi) (hpj : 0 < pj)
    (hPi : 0 < Pi) (hPj : 0 < Pj) (hTij : 0 < Tij) (hTji : 0 < Tji) :
    σ * wi * αi' * Yj * (pi * Tij / Pj) ^ (1 - σ) + σ * wj * αj' * Yi * (pj * Tji / Pi) ^ (1 - σ) +
        σ ^ 2 * wi * αi' * wj * αj' ≤
      σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) + σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ) +
        σ ^ 2 * wi * αi * wj * αj := by
  have h1 : 0 ≤ σ * wi * Yj * (pi * Tij / Pj) ^ (1 - σ) := by positivity
  have h2 : 0 ≤ σ * wj * Yi * (pj * Tji / Pi) ^ (1 - σ) := by positivity
  have h3 : 0 ≤ σ ^ 2 * wi * wj := by positivity
  have h4 : αi' * αj' ≤ αi * αj := mul_le_mul hi hj hαj (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hi h1, mul_le_mul_of_nonneg_left hj h2,
    mul_le_mul_of_nonneg_left h4 h3]

/-- **Markusen–Venables theorem (a)**, p. 389 (Markusen and Venables 1998, 2000; Markusen 2002),
with prices, price indexes and wages held fixed: for `σ > 1`, if horizontal multinationals pay
(both (11.6) and (11.6′) hold) at transport costs `(Tⁱʲ, Tʲⁱ)`, they still pay at higher
transport costs; and the necessary condition (11.7) is preserved too. -/
theorem markusenVenables_a {σ Tij Tji Tij' Tji' Yi Yj pi pj Pi Pj wi wj αi αj : ℝ}
    (hσ : 1 < σ) (hTij : 0 < Tij) (hTji : 0 < Tji) (hij : Tij ≤ Tij') (hji : Tji ≤ Tji')
    (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi) (hPj : 0 < Pj)
    (hwαi : 0 ≤ wi * αi) (hwαj : 0 ≤ wj * αj) :
    (horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij →
        horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij') ∧
      (horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji →
        horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji') ∧
      (horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj →
        horizontalProductCondition σ Tij' Tji' Yi Yj pi pj Pi Pj wi wj αi αj) := by
  have hz : 1 - σ ≤ 0 := by linarith
  have hσ0 : 0 < 1 / σ := by positivity
  have h1 : (pi * Tij' / Pj) ^ (1 - σ) ≤ (pi * Tij / Pj) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij hpi.le) hPj.le) hz
  have h2 : (pj * Tji' / Pi) ^ (1 - σ) ≤ (pj * Tji / Pi) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hji hpj.le) hPi.le) hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hσ0.le, mul_nonneg hσ0.le hYj]
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ0.le, mul_nonneg hσ0.le hYi]
  · unfold horizontalProductCondition at h ⊢
    obtain ⟨hl, hr⟩ := footnote_11_12_transport (αi := αi) (αj := αj) (wi := wi) (wj := wj) hσ
      hTij hTji hij hji hYi hYj hpi hpj hPi hPj hwαi hwαj
    linarith

/-- **Markusen–Venables theorem (b)**, p. 389, with prices, price indexes and wages fixed: lower
plant fixed costs preserve (11.6), (11.6′) and (11.7). -/
theorem markusenVenables_b {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj αi' αj' : ℝ}
    (hσ : 0 ≤ σ) (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hαi : 0 ≤ αi')
    (hαj : 0 ≤ αj') (hi : αi' ≤ αi) (hj : αj' ≤ αj) (hpi : 0 < pi) (hpj : 0 < pj)
    (hPi : 0 < Pi) (hPj : 0 < Pj) (hTij : 0 < Tij) (hTji : 0 < Tji) :
    (horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij →
        horizontalPlantBeatsExport σ wj αj' pj Pj Yj pi Tij) ∧
      (horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji →
        horizontalPlantBeatsExport σ wi αi' pi Pi Yi pj Tji) ∧
      (horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj →
        horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi' αj') := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hj hwj]
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hi hwi]
  · unfold horizontalProductCondition at h ⊢
    have := footnote_11_12_fixedCost hσ hwi hwj hYi hYj hαi hαj hi hj hpi hpj hPi hPj hTij hTji
      (Tij := Tij) (Tji := Tji)
    linarith

/-- **Markusen–Venables theorem (c)**, higher GDPs, p. 390, with prices, price indexes and wages
fixed: scaling both GDPs up by `k ≥ 1` (shares fixed) preserves (11.6), (11.6′) and (11.7). -/
theorem markusenVenables_c_size {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj k : ℝ} (hσ : 0 < σ)
    (hk : 1 ≤ k) (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi)
    (hPj : 0 < Pj) (hTij : 0 < Tij) (hTji : 0 < Tji) (hwαi : 0 ≤ wi * αi)
    (hwαj : 0 ≤ wj * αj) :
    (horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij →
        horizontalPlantBeatsExport σ wj αj pj Pj (k * Yj) pi Tij) ∧
      (horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji →
        horizontalPlantBeatsExport σ wi αi pi Pi (k * Yi) pj Tji) ∧
      (horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj →
        horizontalProductCondition σ Tij Tji (k * Yi) (k * Yj) pi pj Pi Pj wi wj αi αj) := by
  have hk0 : 0 ≤ k - 1 := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold horizontalPlantBeatsExport at h ⊢
    -- the gap `(1/σ)(A − B)Yʲ − wʲαʲ` is affine in `Yʲ` with nonnegative slope
    have hg : 0 ≤ 1 / σ * (pj / Pj) ^ (1 - σ) * Yj - 1 / σ * (pi * Tij / Pj) ^ (1 - σ) * Yj := by
      linarith
    nlinarith [mul_nonneg hk0 hg]
  · unfold horizontalPlantBeatsExport at h ⊢
    have hg : 0 ≤ 1 / σ * (pi / Pi) ^ (1 - σ) * Yi - 1 / σ * (pj * Tji / Pi) ^ (1 - σ) * Yi := by
      linarith
    nlinarith [mul_nonneg hk0 hg]
  · unfold horizontalProductCondition at h ⊢
    set L := (1 - (Tij * Tji) ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ)
    set R1 := σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) +
      σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ)
    set K := σ ^ 2 * wi * αi * wj * αj
    have hR1 : 0 ≤ R1 := by
      have : 0 ≤ σ * (wi * αi) * Yj * (pi * Tij / Pj) ^ (1 - σ) := by positivity
      have : 0 ≤ σ * (wj * αj) * Yi * (pj * Tji / Pi) ^ (1 - σ) := by positivity
      simp only [R1]; nlinarith
    have hK : 0 ≤ K := by
      have : K = σ ^ 2 * (wi * αi) * (wj * αj) := by simp only [K]; ring
      rw [this]; positivity
    have eL : (1 - (Tij * Tji) ^ (1 - σ)) * (k * Yi * (k * Yj)) * (pi * pj / (Pi * Pj)) ^ (1 - σ)
        = k ^ 2 * L := by simp only [L]; ring
    have eR : σ * wi * αi * (k * Yj) * (pi * Tij / Pj) ^ (1 - σ) +
        σ * wj * αj * (k * Yi) * (pj * Tji / Pi) ^ (1 - σ) = k * R1 := by simp only [R1]; ring
    rw [eL, eR]
    have hk1 : k ≤ k ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hk1 hR1, mul_le_mul_of_nonneg_left h
      (by positivity : (0 : ℝ) ≤ k ^ 2), mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ k ^ 2) hK]

/-- **Markusen–Venables theorem (c)**, more similar GDPs, p. 390, under symmetric cost terms
(`σwⁱαⁱ(pⁱTⁱʲ/Pʲ)^{1−σ} = σwʲαʲ(pʲTʲⁱ/Pⁱ)^{1−σ} = a`, so the right side of (11.7) is
`a(Yⁱ + Yʲ) + σ²wⁱαⁱwʲαʲ`) and `(TⁱʲTʲⁱ)^{1−σ} ≤ 1`: moving to GDPs with the same sum and a
larger product (more similar sizes) preserves (11.7). -/
theorem markusenVenables_c_similar_symmetric
    {σ Tij Tji Yi Yj Yi' Yj' pi pj Pi Pj wi wj αi αj : ℝ}
    (hsym : σ * wi * αi * (pi * Tij / Pj) ^ (1 - σ) = σ * wj * αj * (pj * Tji / Pi) ^ (1 - σ))
    (hT : (Tij * Tji) ^ (1 - σ) ≤ 1) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi)
    (hPj : 0 < Pj) (hsum : Yi' + Yj' = Yi + Yj) (hprod : Yi * Yj ≤ Yi' * Yj')
    (h : horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj) :
    horizontalProductCondition σ Tij Tji Yi' Yj' pi pj Pi Pj wi wj αi αj := by
  unfold horizontalProductCondition at h ⊢
  have hX : 0 ≤ (1 - (Tij * Tji) ^ (1 - σ)) * (pi * pj / (Pi * Pj)) ^ (1 - σ) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have e : ∀ a b : ℝ, σ * wi * αi * b * (pi * Tij / Pj) ^ (1 - σ) +
      σ * wj * αj * a * (pj * Tji / Pi) ^ (1 - σ) =
      σ * wi * αi * (pi * Tij / Pj) ^ (1 - σ) * (a + b) := by
    intro a b
    have : σ * wj * αj * a * (pj * Tji / Pi) ^ (1 - σ) =
        σ * wj * αj * (pj * Tji / Pi) ^ (1 - σ) * a := by ring
    rw [this, ← hsym]; ring
  rw [e] at h ⊢
  rw [hsum]
  nlinarith [mul_le_mul_of_nonneg_left hprod hX]

/-- Feenstra, p. 389, **Markusen–Venables theorem (c)** read literally ("GDPs more similar"),
is false without symmetry of costs across countries (footnote 13 concedes that share changes
move the right side). With `σ = 2`, `Tⁱʲ = Tʲⁱ = 2`, prices, price indexes and wages one, and
fixed costs `αⁱ = 13/100`, `αʲ = 1/100`, GDPs `(Yⁱ, Yʲ) = (3/5, 2/5)` support a horizontal
multinational ((11.6) and (11.6′) hold), but the more similar `(1/2, 1/2)`, with the same total,
does not ((11.6′) fails). -/
theorem markusenVenables_c_similarity_printed_false :
    (horizontalPlantBeatsExport 2 1 (1 / 100) 1 1 (2 / 5) 1 2 ∧
        horizontalPlantBeatsExport 2 1 (13 / 100) 1 1 (3 / 5) 1 2) ∧
      ¬ (horizontalPlantBeatsExport 2 1 (1 / 100) 1 1 (1 / 2) 1 2 ∧
        horizontalPlantBeatsExport 2 1 (13 / 100) 1 1 (1 / 2) 1 2) ∧
      (3 / 5 : ℝ) + 2 / 5 = 1 / 2 + 1 / 2 ∧ |(1 / 2 : ℝ) - 1 / 2| < |(3 / 5 : ℝ) - 2 / 5| := by
  unfold horizontalPlantBeatsExport
  norm_num [rpow_neg_one, abs_of_pos]

/-- The same failure for the necessary condition (11.7): with `σ = 2`, `Tⁱʲ = 2`, `Tʲⁱ = 1`,
prices, price indexes and wages one, `αⁱ = 1/5`, `αʲ = 7/500`, (11.7) holds at
`(Yⁱ, Yʲ) = (4/5, 1/5)` but fails at the more similar `(1/2, 1/2)`. -/
theorem markusenVenables_c_similarity_11_7_printed_false :
    horizontalProductCondition 2 2 1 (4 / 5) (1 / 5) 1 1 1 1 1 1 (1 / 5) (7 / 500) ∧
      ¬ horizontalProductCondition 2 2 1 (1 / 2) (1 / 2) 1 1 1 1 1 1 (1 / 5) (7 / 500) := by
  unfold horizontalProductCondition
  norm_num [rpow_neg_one]

/-- Feenstra, (11.8), p. 389: with `sⁱ = Yⁱ/(Yⁱ + Yʲ)`, `sʲ = Yʲ/(Yⁱ + Yʲ)`,
`YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ = (Yⁱ + Yʲ)²[1 − (sⁱ)² − (sʲ)²]/2`, the bracket being Chapter 5's size
dispersion index. -/
theorem equation_11_8 {Yi Yj : ℝ} (h : 0 < Yi + Yj) :
    Yi * Yj = (Yi + Yj) ^ 2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) ∧
      (Yi + Yj) ^ 2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) =
        (Yi + Yj) ^ 2 * helpmanDispersion ![Yi / (Yi + Yj), Yj / (Yi + Yj)] / 2 := by
  have hne := h.ne'
  refine ⟨by field_simp, ?_⟩
  simp only [helpmanDispersion, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Feenstra, p. 389: for two countries the dispersion index `1 − (sⁱ)² − (sʲ)²` is at most `1/2`
(Chapter 5's `helpmanDispersion_le`). -/
theorem markusenVenables_dispersion_le {si sj : ℝ} (hs : si + sj = 1) :
    helpmanDispersion ![si, sj] ≤ 1 / 2 := by
  have := helpmanDispersion_le ![si, sj] (by simpa [Fin.sum_univ_two] using hs)
  norm_num at this ⊢
  linarith

/-- Feenstra, p. 389: the dispersion index takes its highest value `1/2` exactly when the
countries are the same size (Chapter 5's `helpmanDispersion_eq_max_iff`). -/
theorem markusenVenables_dispersion_eq_half_iff {si sj : ℝ} (hs : si + sj = 1) :
    helpmanDispersion ![si, sj] = 1 / 2 ↔ si = sj := by
  have h := helpmanDispersion_eq_max_iff ![si, sj] (by simpa [Fin.sum_univ_two] using hs)
  norm_num [Fin.forall_fin_two] at h
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
  · intro e; constructor <;> linarith

/-- Feenstra, (11.7′), p. 390: dividing (11.7) by `Yⁱ + Yʲ > 0`: (11.7) holds iff
`[1 − (TⁱʲTʲⁱ)^{1−σ}](Yⁱ + Yʲ)(Dⁱʲ/2)(pⁱpʲ/PⁱPʲ)^{1−σ} ≥ σwⁱαⁱsʲ(pⁱTⁱʲ/Pʲ)^{1−σ} +
σwʲαʲsⁱ(pʲTʲⁱ/Pⁱ)^{1−σ} + σ²wⁱαⁱwʲαʲ/(Yⁱ + Yʲ)`, with `Dⁱʲ` the dispersion index. -/
theorem equation_11_7_prime {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj : ℝ} (h : 0 < Yi + Yj) :
    horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj ↔
      σ * wi * αi * (Yj / (Yi + Yj)) * (pi * Tij / Pj) ^ (1 - σ) +
          σ * wj * αj * (Yi / (Yi + Yj)) * (pj * Tji / Pi) ^ (1 - σ) +
          σ ^ 2 * wi * αi * wj * αj / (Yi + Yj) ≤
        (1 - (Tij * Tji) ^ (1 - σ)) * (Yi + Yj) *
          (helpmanDispersion ![Yi / (Yi + Yj), Yj / (Yi + Yj)] / 2) *
          (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
  obtain ⟨e1, e2⟩ := equation_11_8 h
  have eprod : Yi * Yj =
      (Yi + Yj) * ((Yi + Yj) * helpmanDispersion ![Yi / (Yi + Yj), Yj / (Yi + Yj)] / 2) := by
    rw [e1, e2]; ring
  unfold horizontalProductCondition
  rw [← div_le_div_iff_of_pos_right h]
  have hne := h.ne'
  rw [eprod]
  constructor <;> intro hh <;>
    · convert hh using 1 <;> field_simp

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the knowledge-capital model (Feenstra, Chapter 11, pp. 390–396)

The regression (11.9) of Carr, Markusen and Maskus (2001): real affiliate sales of a parent in
`i` with an affiliate in `j` on the GDP sum, the squared GDP difference, the skill difference,
its interaction with the GDP difference, investment and trade costs, and distance. Only the
sign predictions are formalised, as definitions and algebra; the estimates (and Tables
11.2–11.3) are data.

* The regression function (`knowledgeCapitalSales`), the horizontal sign pattern
  `β₁ > 0, β₂ < 0, β₃ < 0, β₄ < 0` (`knowledgeCapitalHorizontal`) and the vertical pattern
  `β₁ = β₂ = 0, β₃ > 0, β₄ > 0` (`knowledgeCapitalVertical`); the two patterns are exclusive, so
  the test discriminates (`knowledgeCapital_predictions_exclusive`).
* Horizontal pattern: sales rise with the GDP sum at a fixed GDP difference
  (`knowledgeCapital_horizontal_sum`), fall with the GDP dispersion at a fixed sum when skills
  are equal (`knowledgeCapital_horizontal_dispersion`), and fall with the skill difference when
  the parent country is the larger one (`knowledgeCapital_horizontal_skill`).
* Vertical pattern: the GDP sum does not matter (`knowledgeCapital_vertical_sum`), and sales rise
  with the skill difference when the parent country is the larger one and the trade-cost
  interaction does not offset it (`knowledgeCapital_vertical_skill`).
* Instances of both patterns (`knowledgeCapital_instances`).
-/

namespace Feenstra.Multinationals

/-- Feenstra, (11.9), p. 391: the regression function of real affiliate sales, coefficients
`β 0, …, β 9`, with `GDPᵢ, GDPⱼ` (parent, host), skills, host investment cost `αⱼ`, trade costs
`τⱼ, τᵢ` and distance. -/
def knowledgeCapitalSales (β : Fin 10 → ℝ) (GDPi GDPj Skilli Skillj αj τj τi dist : ℝ) : ℝ :=
  β 0 + β 1 * (GDPi + GDPj) + β 2 * (GDPi - GDPj) ^ 2 + β 3 * (Skilli - Skillj) +
    β 4 * (GDPi - GDPj) * (Skilli - Skillj) + β 5 * αj + β 6 * τj +
    β 7 * τj * (Skilli - Skillj) ^ 2 + β 8 * τi + β 9 * dist

/-- Feenstra, p. 392: the signs predicted by the horizontal model:
`β₁ > 0`, `β₂ < 0`, `β₃ < 0`, `β₄ < 0`. -/
def knowledgeCapitalHorizontal (β : Fin 10 → ℝ) : Prop :=
  0 < β 1 ∧ β 2 < 0 ∧ β 3 < 0 ∧ β 4 < 0

/-- Feenstra, p. 392: the signs predicted by the vertical (Helpman) model:
`β₁ = β₂ = 0`, `β₃ > 0`, `β₄ > 0`. -/
def knowledgeCapitalVertical (β : Fin 10 → ℝ) : Prop :=
  β 1 = 0 ∧ β 2 = 0 ∧ 0 < β 3 ∧ 0 < β 4

/-- Feenstra, p. 392: the horizontal and vertical sign patterns are mutually exclusive (already
on `β₁`, and again on `β₃`). -/
theorem knowledgeCapital_predictions_exclusive (β : Fin 10 → ℝ) :
    ¬ (knowledgeCapitalHorizontal β ∧ knowledgeCapitalVertical β) := by
  rintro ⟨⟨h1, -, -, -⟩, ⟨h1', -, -, -⟩⟩
  linarith

/-- Feenstra, p. 392: under the horizontal pattern, raising both GDPs by `d > 0` (the GDP sum
rises by `2d`, the difference is unchanged) raises affiliate sales, by `2dβ₁`. -/
theorem knowledgeCapital_horizontal_sum {β : Fin 10 → ℝ} (hH : knowledgeCapitalHorizontal β)
    {GDPi GDPj Skilli Skillj αj τj τi dist d : ℝ} (hd : 0 < d) :
    knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist -
        knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist = 2 * d * β 1 ∧
      knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist <
        knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist := by
  have e : knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist -
      knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist = 2 * d * β 1 := by
    unfold knowledgeCapitalSales; ring
  refine ⟨e, ?_⟩
  have : 0 < 2 * d * β 1 := by have := hH.1; positivity
  linarith

/-- Feenstra, p. 392: under the horizontal pattern, with equal skills (so the interaction term
is off), a larger squared GDP difference at the same GDP sum lowers affiliate sales. -/
theorem knowledgeCapital_horizontal_dispersion {β : Fin 10 → ℝ}
    (hH : knowledgeCapitalHorizontal β) {GDPi GDPj GDPi' GDPj' Skill αj τj τi dist : ℝ}
    (hsum : GDPi' + GDPj' = GDPi + GDPj) (hdisp : (GDPi - GDPj) ^ 2 < (GDPi' - GDPj') ^ 2) :
    knowledgeCapitalSales β GDPi' GDPj' Skill Skill αj τj τi dist <
      knowledgeCapitalSales β GDPi GDPj Skill Skill αj τj τi dist := by
  unfold knowledgeCapitalSales
  rw [hsum]
  have := mul_lt_mul_of_neg_left hdisp hH.2.1
  simp only [sub_self, mul_zero, zero_pow two_ne_zero]
  linarith

/-- Feenstra, p. 392: under the horizontal pattern, if the parent country is at least as large
(`GDPᵢ ≥ GDPⱼ`) and the trade-cost interaction does not raise sales (`β₇τⱼ ≤ 0`), a larger
(nonnegative) skill difference lowers affiliate sales. -/
theorem knowledgeCapital_horizontal_skill {β : Fin 10 → ℝ} (hH : knowledgeCapitalHorizontal β)
    {GDPi GDPj s s' αj τj τi dist : ℝ} (hG : GDPj ≤ GDPi) (h7 : β 7 * τj ≤ 0) (hs : 0 ≤ s)
    (hss : s < s') :
    knowledgeCapitalSales β GDPi GDPj s' 0 αj τj τi dist <
      knowledgeCapitalSales β GDPi GDPj s 0 αj τj τi dist := by
  unfold knowledgeCapitalSales
  have h3 := mul_lt_mul_of_neg_left hss hH.2.2.1
  have h4 : β 4 * (GDPi - GDPj) * s' ≤ β 4 * (GDPi - GDPj) * s :=
    mul_le_mul_of_nonpos_left hss.le (mul_nonpos_of_nonpos_of_nonneg hH.2.2.2.le (by linarith))
  have hsq : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs hss.le 2
  have h7' : β 7 * τj * s' ^ 2 ≤ β 7 * τj * s ^ 2 := mul_le_mul_of_nonpos_left hsq h7
  simp only [sub_zero]
  linarith

/-- Feenstra, p. 392: under the vertical pattern the GDP sum does not affect affiliate sales
(raising both GDPs by `d` leaves them unchanged). -/
theorem knowledgeCapital_vertical_sum {β : Fin 10 → ℝ} (hV : knowledgeCapitalVertical β)
    (GDPi GDPj Skilli Skillj αj τj τi dist d : ℝ) :
    knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist =
      knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist := by
  unfold knowledgeCapitalSales
  rw [hV.1, hV.2.1]
  ring

/-- Feenstra, p. 392: under the vertical pattern, if the parent country is at least as large and
the trade-cost interaction does not lower sales (`β₇τⱼ ≥ 0`), a larger (nonnegative) skill
difference raises affiliate sales. -/
theorem knowledgeCapital_vertical_skill {β : Fin 10 → ℝ} (hV : knowledgeCapitalVertical β)
    {GDPi GDPj s s' αj τj τi dist : ℝ} (hG : GDPj ≤ GDPi) (h7 : 0 ≤ β 7 * τj) (hs : 0 ≤ s)
    (hss : s < s') :
    knowledgeCapitalSales β GDPi GDPj s 0 αj τj τi dist <
      knowledgeCapitalSales β GDPi GDPj s' 0 αj τj τi dist := by
  unfold knowledgeCapitalSales
  have h3 := mul_lt_mul_of_pos_left hss hV.2.2.1
  have h4 : β 4 * (GDPi - GDPj) * s ≤ β 4 * (GDPi - GDPj) * s' :=
    mul_le_mul_of_nonneg_left hss.le (mul_nonneg hV.2.2.2.le (by linarith))
  have hsq : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs hss.le 2
  have h7' : β 7 * τj * s ^ 2 ≤ β 7 * τj * s' ^ 2 := mul_le_mul_of_nonneg_left hsq h7
  simp only [sub_zero]
  linarith

/-- Non-vacuity: coefficient vectors with the horizontal and the vertical sign patterns. -/
theorem knowledgeCapital_instances :
    knowledgeCapitalHorizontal ![0, 1, -1, -1, -1, 0, 0, 0, 0, 0] ∧
      knowledgeCapitalVertical ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Joint-venture profits in the Rauch–Trindade matching model (Feenstra, Chapter 11, pp. 400–401)

Two producers at arc-distance `z` on the unit circle form a joint venture with output
`f(L, z)`, `f` homogeneous of degree one. The maximised profit at wage `w` (output price one) is
`g(w, z) = sup_{L ≥ 0} f(L, z) − w L` (11.10).

* (11.10): `g(w, z) = z π(w)` with `π(w) = g(w, 1)` (`equation_11_10`), and the maximiser at `z`
  is `z` times the maximiser at `1` (`matchingJointVenture_argmax_scale`);
* the envelope theorem: labour hired by the venture is `L = −z π′(w)`
  (`matchingJointVenture_envelope`);
* `π` is convex in the wage (`matchingJointVenture_convexOn`);
* the iso-elastic form `π(w) = b w^{−γ}` (`rauchTrindadeProfit`), its derivative
  (`rauchTrindadeProfit_hasDerivAt`), and labour demand `−π′(w) = γ b w^{−γ−1}`
  (`rauchTrindadeLaborDemand`) strictly decreasing in `w` (`rauchTrindadeLaborDemand_strictAntiOn`);
* Problem 11.4: for Cobb–Douglas `f = L^α z^{1−α}` the maximised profit is
  `π(w) = (1−α) α^{α/(1−α)} w^{−α/(1−α)}`, iso-elastic with `b, γ > 0` (`problem_11_4`,
  `problem_11_4_isoElastic`), and the envelope theorem returns the Cobb–Douglas labour demand
  (`problem_11_4_laborDemand`). This is the instance showing the hypotheses of the envelope and
  convexity results hold.
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology Pointwise

/-- Feenstra, (11.10), p. 400: the maximised profit `g(w, z) = sup_{L ≥ 0} f(L, z) − w L` of a
joint venture between producers at distance `z`, with output price one. -/
noncomputable def matchingJointVentureProfit (f : ℝ → ℝ → ℝ) (w z : ℝ) : ℝ :=
  sSup ((fun L => f L z - w * L) '' Ici 0)

/-- The set of attainable joint-venture profits at wage `w` and distance `z` (whose supremum is
(11.10)). -/
def matchingJointVentureProfitSet (f : ℝ → ℝ → ℝ) (w z : ℝ) : Set ℝ :=
  (fun L => f L z - w * L) '' Ici 0

theorem matchingJointVentureProfitSet_scale {f : ℝ → ℝ → ℝ}
    (hf : ∀ t > 0, ∀ L ≥ 0, ∀ z > 0, f (t * L) (t * z) = t * f L z) {z : ℝ} (hz : 0 < z)
    (w : ℝ) : matchingJointVentureProfitSet f w z = z • matchingJointVentureProfitSet f w 1 := by
  ext v
  simp only [matchingJointVentureProfitSet, Set.mem_smul_set, Set.mem_image, Set.mem_Ici,
    smul_eq_mul]
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨f (L / z) 1 - w * (L / z), ⟨L / z, div_nonneg hL hz.le, rfl⟩, ?_⟩
    have h := hf z hz (L / z) (div_nonneg hL hz.le) 1 one_pos
    rw [mul_one, mul_div_cancel₀ L hz.ne'] at h
    rw [mul_sub, ← h]
    field_simp
  · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    refine ⟨z * L, mul_nonneg hz.le hL, ?_⟩
    have h := hf z hz L hL 1 one_pos
    rw [mul_one] at h
    rw [h]; ring

/-- Feenstra, (11.10), p. 400: if `f(L, z)` is homogeneous of degree one, then the maximised
joint-venture profit is homogeneous of degree one in the distance, `g(w, z) = z π(w)` with
`π(w) = g(w, 1)`. -/
theorem equation_11_10 {f : ℝ → ℝ → ℝ}
    (hf : ∀ t > 0, ∀ L ≥ 0, ∀ z > 0, f (t * L) (t * z) = t * f L z) {z : ℝ} (hz : 0 < z)
    (w : ℝ) : matchingJointVentureProfit f w z = z * matchingJointVentureProfit f w 1 := by
  have h := matchingJointVentureProfitSet_scale hf hz w
  unfold matchingJointVentureProfitSet at h
  unfold matchingJointVentureProfit
  rw [h, Real.sSup_smul_of_nonneg hz.le, smul_eq_mul]

/-- Feenstra, p. 400: with `f` homogeneous of degree one, `L₀` maximises `f(L, 1) − w L` over
`L ≥ 0` exactly when `z L₀` maximises `f(L, z) − w L`, and the maximised profit scales by `z`:
an increase in the distance raises labour hired, output and profit in proportion. -/
theorem matchingJointVenture_argmax_scale {f : ℝ → ℝ → ℝ}
    (hf : ∀ t > 0, ∀ L ≥ 0, ∀ z > 0, f (t * L) (t * z) = t * f L z) {z w L₀ : ℝ} (hz : 0 < z)
    (hL₀ : 0 ≤ L₀) :
    (IsGreatest (matchingJointVentureProfitSet f w 1) (f L₀ 1 - w * L₀) ↔
      IsGreatest (matchingJointVentureProfitSet f w z) (f (z * L₀) z - w * (z * L₀))) ∧
      f (z * L₀) z - w * (z * L₀) = z * (f L₀ 1 - w * L₀) := by
  have hval : f (z * L₀) z - w * (z * L₀) = z * (f L₀ 1 - w * L₀) := by
    have h := hf z hz L₀ hL₀ 1 one_pos
    rw [mul_one] at h
    rw [h]; ring
  refine ⟨?_, hval⟩
  rw [matchingJointVentureProfitSet_scale hf hz w, hval]
  constructor
  · intro h
    exact ⟨Set.smul_mem_smul_set h.1, fun v hv => by
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hv
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h.2 hy) hz.le⟩
  · intro h
    refine ⟨⟨L₀, hL₀, rfl⟩, fun v hv => ?_⟩
    have := h.2 (Set.smul_mem_smul_set (a := z) hv)
    simp only [smul_eq_mul] at this
    exact le_of_mul_le_mul_left this hz

/-- Feenstra, envelope theorem, p. 401: let `π(w) = g(w, 1)`. If `L₀ ≥ 0` maximises
`f(L, 1) − w₀ L` at `w₀ > 0`, the profit sets are bounded above at all positive wages, and `π`
is differentiable at `w₀`, then `L₀ = −π′(w₀)`; by (11.10) a venture at distance `z > 0` hires
`z L₀ = −z π′(w₀)`. -/
theorem matchingJointVenture_envelope {f : ℝ → ℝ → ℝ}
    (hbdd : ∀ w > 0, BddAbove (matchingJointVentureProfitSet f w 1)) {w₀ L₀ π' z : ℝ}
    (hw₀ : 0 < w₀) (hL₀ : 0 ≤ L₀)
    (hmax : IsGreatest (matchingJointVentureProfitSet f w₀ 1) (f L₀ 1 - w₀ * L₀))
    (hπ : HasDerivAt (fun w => matchingJointVentureProfit f w 1) π' w₀) :
    L₀ = -π' ∧ z * L₀ = -(z * π') := by
  set φ : ℝ → ℝ := fun w => matchingJointVentureProfit f w 1 - (f L₀ 1 - w * L₀) with hφ
  have hmin : IsLocalMin φ w₀ := by
    have hev : ∀ᶠ w in 𝓝 w₀, 0 < w := Ioi_mem_nhds hw₀
    filter_upwards [hev] with w hw
    have h0 : φ w₀ = 0 := by
      simp only [hφ, matchingJointVentureProfit]
      rw [show (fun L => f L 1 - w₀ * L) '' Ici 0 = matchingJointVentureProfitSet f w₀ 1 from rfl,
        hmax.csSup_eq, sub_self]
    rw [h0]
    simp only [hφ, matchingJointVentureProfit, sub_nonneg]
    exact le_csSup (hbdd w hw) ⟨L₀, hL₀, rfl⟩
  have hd : HasDerivAt φ (π' - (0 - L₀)) w₀ :=
    hπ.sub ((hasDerivAt_const w₀ (f L₀ 1)).sub ((hasDerivAt_id w₀).mul_const L₀ |>.congr_deriv
      (by simp)))
  have := hmin.hasDerivAt_eq_zero hd
  have hL : L₀ = -π' := by linarith
  exact ⟨hL, by rw [hL]; ring⟩

/-- Feenstra, p. 401: `π(w) = g(w, 1)` is convex on the positive wages when the maximum in
(11.10) is attained at every positive wage (it is a supremum of functions affine in `w`). -/
theorem matchingJointVenture_convexOn {f : ℝ → ℝ → ℝ}
    (hatt : ∀ w > 0, ∃ L ≥ 0, IsGreatest (matchingJointVentureProfitSet f w 1) (f L 1 - w * L)) :
    ConvexOn ℝ (Ioi 0) (fun w => matchingJointVentureProfit f w 1) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : 0 < a • x + b • y := by
    rcases ha.lt_or_eq with ha' | ha'
    · simp only [smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb (le_of_lt hy))
    · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hy
  obtain ⟨L, hL, hmax⟩ := hatt _ hxy
  obtain ⟨Lx, -, hmx⟩ := hatt x hx
  obtain ⟨Ly, -, hmy⟩ := hatt y hy
  simp only [matchingJointVentureProfit, smul_eq_mul]
  rw [show (fun L => f L 1 - (a * x + b * y) * L) '' Ici 0 =
      matchingJointVentureProfitSet f (a • x + b • y) 1 by simp [matchingJointVentureProfitSet],
    hmax.csSup_eq]
  have h1 : f L 1 - x * L ≤ sSup ((fun L => f L 1 - x * L) '' Ici 0) :=
    le_csSup hmx.bddAbove ⟨L, hL, rfl⟩
  have h2 : f L 1 - y * L ≤ sSup ((fun L => f L 1 - y * L) '' Ici 0) :=
    le_csSup hmy.bddAbove ⟨L, hL, rfl⟩
  have e : f L 1 - (a • x + b • y) * L = a * (f L 1 - x * L) + b * (f L 1 - y * L) := by
    simp only [smul_eq_mul]
    linear_combination (-f L 1) * hab
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Feenstra, p. 401: the iso-elastic profit function `π(w) = b w^{−γ}` of Rauch and Trindade. -/
noncomputable def rauchTrindadeProfit (b γ w : ℝ) : ℝ := b * w ^ (-γ)

/-- Feenstra, p. 401: labour demand per unit distance, `−π′(w) = γ b w^{−γ−1}`, for the
iso-elastic profit function. -/
noncomputable def rauchTrindadeLaborDemand (b γ w : ℝ) : ℝ := γ * b * w ^ (-γ - 1)

/-- Feenstra, p. 401: `π(w) = b w^{−γ}` has derivative `π′(w) = −γ b w^{−γ−1}` at `w > 0`. -/
theorem rauchTrindadeProfit_hasDerivAt (b γ : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (rauchTrindadeProfit b γ) (-rauchTrindadeLaborDemand b γ w) w := by
  have h := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hw.ne')).const_mul b
  unfold rauchTrindadeProfit rauchTrindadeLaborDemand
  convert h using 1; ring

theorem rauchTrindadeLaborDemand_pos {b γ w : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hw : 0 < w) :
    0 < rauchTrindadeLaborDemand b γ w :=
  mul_pos (mul_pos hγ hb) (Real.rpow_pos_of_pos hw _)

/-- Feenstra, p. 401: with `b, γ > 0` labour demand `−π′(w)` is strictly decreasing in the wage
(`π′′ > 0`: raising the wage reduces labour hired). -/
theorem rauchTrindadeLaborDemand_strictAntiOn {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    StrictAntiOn (rauchTrindadeLaborDemand b γ) (Ioi 0) := by
  intro x hx y _ hxy
  unfold rauchTrindadeLaborDemand
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith))
    (mul_pos hγ hb)

/-- Problem 11.4, the Cobb–Douglas joint-venture technology `f(L, z) = L^α z^{1−α}`. -/
noncomputable def matchingCobbDouglas (α L z : ℝ) : ℝ := L ^ α * z ^ (1 - α)

theorem matchingCobbDouglas_homogeneous {α : ℝ} :
    ∀ t > 0, ∀ L ≥ 0, ∀ z > 0,
      matchingCobbDouglas α (t * L) (t * z) = t * matchingCobbDouglas α L z := by
  intro t ht L hL z hz
  unfold matchingCobbDouglas
  rw [Real.mul_rpow ht.le hL, Real.mul_rpow ht.le hz.le]
  have : t ^ α * t ^ (1 - α) = t := by
    rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  calc t ^ α * L ^ α * (t ^ (1 - α) * z ^ (1 - α))
      = (t ^ α * t ^ (1 - α)) * (L ^ α * z ^ (1 - α)) := by ring
    _ = t * (L ^ α * z ^ (1 - α)) := by rw [this]

/-- Problem 11.4, p. 409: for `f(L, z) = L^α z^{1−α}` with `0 < α < 1` and `w > 0`, the problem
(11.10) at `z = 1` is solved by `L* = (α/w)^{1/(1−α)}` with maximised profit
`π(w) = (1−α) α^{α/(1−α)} w^{−α/(1−α)}`. -/
theorem problem_11_4 {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    IsGreatest (matchingJointVentureProfitSet (matchingCobbDouglas α) w 1)
        (matchingCobbDouglas α ((α / w) ^ (1 / (1 - α))) 1 - w * (α / w) ^ (1 / (1 - α))) ∧
      matchingCobbDouglas α ((α / w) ^ (1 / (1 - α))) 1 - w * (α / w) ^ (1 / (1 - α)) =
        (1 - α) * α ^ (α / (1 - α)) * w ^ (-(α / (1 - α))) := by
  have h1α : 0 < 1 - α := by linarith
  set Ls := (α / w) ^ (1 / (1 - α)) with hLs
  have hαw : 0 < α / w := div_pos hα0 hw
  have hLs0 : 0 < Ls := Real.rpow_pos_of_pos hαw _
  have hf1 : ∀ L, matchingCobbDouglas α L 1 = L ^ α := fun L => by
    simp [matchingCobbDouglas]
  -- `Ls^(α-1) = w/α` and `Ls^α = (α/w)^(α/(1-α))`
  have hpow : ∀ e : ℝ, Ls ^ e = (α / w) ^ (e / (1 - α)) := fun e => by
    rw [hLs, ← Real.rpow_mul hαw.le]; congr 1; field_simp
  have hm1 : Ls ^ (α - 1) = w / α := by
    rw [hpow, show (α - 1) / (1 - α) = -1 by field_simp; ring, Real.rpow_neg_one, inv_div]
  have hLsα : w * Ls = α * Ls ^ α := by
    have : Ls ^ α = Ls ^ (α - 1) * Ls := by
      rw [← Real.rpow_add_one hLs0.ne', sub_add_cancel]
    rw [this, hm1]; field_simp
  have hval : Ls ^ α - w * Ls = (1 - α) * Ls ^ α := by rw [hLsα]; ring
  have hLsα' : Ls ^ α = α ^ (α / (1 - α)) * w ^ (-(α / (1 - α))) := by
    rw [hpow, Real.div_rpow hα0.le hw.le, Real.rpow_neg hw.le, div_eq_mul_inv]
  refine ⟨⟨⟨Ls, hLs0.le, rfl⟩, ?_⟩, ?_⟩
  · rintro v ⟨L, hL, rfl⟩
    simp only [hf1]
    rw [hval]
    -- weighted AM–GM: (L/Ls)^α · 1^(1−α) ≤ α (L/Ls) + (1−α)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le
      (div_nonneg (mem_Ici.1 hL) hLs0.le) zero_le_one (by ring : α + (1 - α) = 1)
    rw [Real.one_rpow, mul_one, Real.div_rpow (mem_Ici.1 hL) hLs0.le] at hamgm
    have hLsαpos : 0 < Ls ^ α := Real.rpow_pos_of_pos hLs0 _
    rw [div_le_iff₀ hLsαpos] at hamgm
    have : (α * (L / Ls) + (1 - α) * 1) * Ls ^ α = (α * Ls ^ α / Ls) * L + (1 - α) * Ls ^ α := by
      field_simp
    rw [this, ← hLsα, mul_div_cancel_right₀ w hLs0.ne'] at hamgm
    linarith
  · simp only [hf1]
    rw [hval, hLsα']; ring

/-- Problem 11.4, p. 409: the Cobb–Douglas maximised profit is iso-elastic, `π(w) = b w^{−γ}`
with `b = (1−α) α^{α/(1−α)} > 0` and `γ = α/(1−α) > 0`. -/
theorem problem_11_4_isoElastic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (1 - α) * α ^ (α / (1 - α)) ∧ 0 < α / (1 - α) ∧
      ∀ w > 0, matchingJointVentureProfit (matchingCobbDouglas α) w 1 =
        rauchTrindadeProfit ((1 - α) * α ^ (α / (1 - α))) (α / (1 - α)) w := by
  have h1α : 0 < 1 - α := by linarith
  refine ⟨mul_pos h1α (Real.rpow_pos_of_pos hα0 _), div_pos hα0 h1α, fun w hw => ?_⟩
  obtain ⟨hg, hv⟩ := problem_11_4 hα0 hα1 hw
  unfold matchingJointVentureProfit rauchTrindadeProfit
  rw [show (fun L => matchingCobbDouglas α L 1 - w * L) '' Ici 0 =
      matchingJointVentureProfitSet (matchingCobbDouglas α) w 1 from rfl, hg.csSup_eq, hv]

/-- Problem 11.4 and the envelope theorem, p. 401: for Cobb–Douglas `f`, the labour hired at
`z = 1`, `L* = (α/w)^{1/(1−α)}`, equals `−π′(w) = γ b w^{−γ−1}` (a non-vacuous instance of
`matchingJointVenture_envelope`). -/
theorem problem_11_4_laborDemand {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    (α / w) ^ (1 / (1 - α)) =
      rauchTrindadeLaborDemand ((1 - α) * α ^ (α / (1 - α))) (α / (1 - α)) w := by
  obtain ⟨-, -, hπ⟩ := problem_11_4_isoElastic hα0 hα1
  have hd : HasDerivAt (fun v => matchingJointVentureProfit (matchingCobbDouglas α) v 1)
      (-rauchTrindadeLaborDemand ((1 - α) * α ^ (α / (1 - α))) (α / (1 - α)) w) w := by
    refine (rauchTrindadeProfit_hasDerivAt _ _ hw).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hw] with v hv
    exact hπ v hv
  have hbdd : ∀ v > 0, BddAbove (matchingJointVentureProfitSet (matchingCobbDouglas α) v 1) :=
    fun v hv => (problem_11_4 hα0 hα1 hv).1.bddAbove
  have h := (matchingJointVenture_envelope (z := 1) hbdd hw
    (Real.rpow_pos_of_pos (div_pos hα0 hw) _).le (problem_11_4 hα0 hα1 hw).1 hd).1
  rw [h, neg_neg]

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matching of firms across countries: Rauch and Trindade (2003) (Feenstra, Ch. 11, pp. 399–405)

Iso-elastic joint-venture profit `π(w) = b w^{−γ}` (`b, γ > 0`), labour demand per unit distance
`D(w) = −π′(w) = γ b w^{−γ−1}`. Write `x = w/w*` for the relative home wage and `u = x^{−γ}`.

* (11.11): the autarky wage solving `−π′(w_a)/4 = L` exists and is unique
  (`equation_11_11`), `L* > L` gives `w_a* < w_a` (`equation_11_11_compare`), and the autarky
  elasticity of `w_a/w_a*` in `L*/L` is `1/(1+γ)` (`equation_11_11_elasticity`);
* (11.12): the break-even distance `z̄ = (1/4)[1 + π(w)/π(w*)]` (`equation_11_12`), with
  `π(w)/π(w*) = x^{−γ}` (`equation_11_12_isoElastic`), and `z̄ ≤ 1/2` iff `w ≥ w*`
  (`rauchTrindadeZbar_le_half_iff`);
* (11.13): the success probability `P = (1 − 2z̄)/k` (`equation_11_13`), in `[0, 1]` iff
  `z̄ ∈ [1/2 − k/2, 1/2]` (`rauchTrindadeProb_mem_Icc_iff`), falling in `z̄` and in `k`
  (`rauchTrindadeProb_antitone`);
* (11.14)–(11.16): the labour market conditions (`rauchTrindadeHomeDemand`,
  `rauchTrindadeForeignDemand`, `rauchTrindadeEquilibrium`) reduce to (11.16)
  `LHS(w/w*) = L*/L` (`equation_11_16`, and the converse `equation_11_16_converse`);
  footnote 22 (`footnote_22`); the closed form of the left side (`rauchTrindadeLHS_eq`);
  the home wage is below autarky (`rauchTrindade_wage_lt_autarky`);
* footnote 23 and the corrected p. 404 claim: the left side of (11.16) is strictly increasing on
  its domain (`rauchTrindadeLHS_strictMonoOn`, `footnote_23`), equals `1` at `w = w*`
  (`rauchTrindadeLHS_one`); its domain is `[1, x̄)` with `x̄ = (1 − 2k)^{−1/γ}` when `k < 1/2`
  (`rauchTrindadeDomain_iff_of_lt_half`) and `[1, ∞)` when `k ≥ 1/2`
  (`rauchTrindadeDomain_iff_of_half_le`); it tends to infinity as `x → x̄⁻` when `k < 1/2`
  (`rauchTrindadeLHS_tendsto_of_lt_half`) and as `x → ∞` when `k ≥ 1/2`
  (`rauchTrindadeLHS_tendsto_of_half_le`). As printed ("approaches infinity as `w/w* → ∞`")
  the claim is false for `k < 1/2`: `rauchTrindadeLHS_printed_false`;
* Theorem (Rauch and Trindade 2003): (a) unique relative wage (`rauchTrindade_a_ratio`) and a
  unique equilibrium `(w, w*)` (`rauchTrindade_a`); (b) `w/w* → 1` as `k → 0`
  (`rauchTrindade_b`, `rauchTrindade_b_exists`); (c) `w` rises and `w*` falls with `k`
  (`rauchTrindade_c`, with `w/w*` rising: `rauchTrindade_c_ratio`); (d) the elasticity of
  `w/w*` in `L*/L` is at most `1/(1+γ)` in arc form (`rauchTrindade_d`) and as a derivative
  (`rauchTrindade_d_deriv`), equals `1/(1+γ)` with `z̄` held fixed
  (`rauchTrindade_d_fixedZbar`), and the arc elasticity tends to `0` as `k → 0`
  (`rauchTrindade_d_limit`). The monotonicity of the elasticity in `k` is not formalised.
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology

/-! ### Autarky, (11.11) -/

theorem rauchTrindade_rpow_solve {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) :
    (A ^ (-1 / (γ + 1))) ^ (-γ - 1) = A := by
  rw [← Real.rpow_mul hA.le, show -1 / (γ + 1) * (-γ - 1) = 1 by field_simp; ring,
    Real.rpow_one]

theorem rauchTrindadeLaborDemand_lt_iff {b γ x y : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hx : 0 < x)
    (hy : 0 < y) : rauchTrindadeLaborDemand b γ x < rauchTrindadeLaborDemand b γ y ↔ y < x :=
  (rauchTrindadeLaborDemand_strictAntiOn hb hγ).lt_iff_gt hx hy

/-- `D(w*) = (w/w*)^{γ+1} D(w)`: the ratio of labour demands is `π′(w*)/π′(w) = (w/w*)^{γ+1}`
(used in (11.16), p. 404). -/
theorem rauchTrindadeLaborDemand_ratio (b γ : ℝ) {w ws : ℝ} (hw : 0 < w) (hws : 0 < ws) :
    rauchTrindadeLaborDemand b γ ws = (w / ws) ^ (γ + 1) * rauchTrindadeLaborDemand b γ w := by
  unfold rauchTrindadeLaborDemand
  rw [Real.div_rpow hw.le hws.le, show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg hw.le,
    Real.rpow_neg hws.le]
  have h1 : 0 < w ^ (γ + 1) := Real.rpow_pos_of_pos hw _
  have h2 : 0 < ws ^ (γ + 1) := Real.rpow_pos_of_pos hws _
  field_simp

/-- Feenstra, (11.11), p. 401: with `b, γ, L > 0` there is a unique autarky wage `w_a > 0` with
labour demand `−π′(w_a)/4 = L` (one half of producers matched at distance `1/2`). -/
theorem equation_11_11 {b γ L : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hL : 0 < L) :
    ∃! wa, 0 < wa ∧ rauchTrindadeLaborDemand b γ wa / 4 = L := by
  have hA : 0 < 4 * L / (γ * b) := by positivity
  refine ⟨(4 * L / (γ * b)) ^ (-1 / (γ + 1)), ⟨Real.rpow_pos_of_pos hA _, ?_⟩, ?_⟩
  · unfold rauchTrindadeLaborDemand
    rw [rauchTrindade_rpow_solve hA hγ]
    field_simp
  · rintro y ⟨hy, hy'⟩
    have hx : 0 < (4 * L / (γ * b)) ^ (-1 / (γ + 1)) := Real.rpow_pos_of_pos hA _
    have hD : rauchTrindadeLaborDemand b γ ((4 * L / (γ * b)) ^ (-1 / (γ + 1))) =
        rauchTrindadeLaborDemand b γ y := by
      unfold rauchTrindadeLaborDemand at hy' ⊢
      rw [rauchTrindade_rpow_solve hA hγ]
      field_simp; linarith
    exact (rauchTrindadeLaborDemand_strictAntiOn hb hγ).injOn hy hx hD.symm

/-- Feenstra, p. 401: if the foreign country has the same technology and more labour, `L* > L`,
its autarky wage is lower, `w_a* < w_a`. -/
theorem equation_11_11_compare {b γ L Ls wa was : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hLLs : L < Ls)
    (hwa : 0 < wa) (hwas : 0 < was) (h : rauchTrindadeLaborDemand b γ wa / 4 = L)
    (hs : rauchTrindadeLaborDemand b γ was / 4 = Ls) : was < wa :=
  (rauchTrindadeLaborDemand_lt_iff hb hγ hwa hwas).1 (by linarith)

/-- Feenstra, p. 405: in autarky `ln(w_a/w_a*) = ln(L*/L)/(1+γ)`, so the elasticity of relative
wages in relative endowments is `1/(1+γ)`. -/
theorem equation_11_11_elasticity {b γ L Ls wa was : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hwa : 0 < wa) (hwas : 0 < was) (h : rauchTrindadeLaborDemand b γ wa / 4 = L)
    (hs : rauchTrindadeLaborDemand b γ was / 4 = Ls) :
    Real.log (wa / was) = Real.log (Ls / L) / (1 + γ) := by
  have hr := rauchTrindadeLaborDemand_ratio b γ hwa hwas
  have hD : 0 < rauchTrindadeLaborDemand b γ wa := rauchTrindadeLaborDemand_pos hb hγ hwa
  have : Ls / L = (wa / was) ^ (γ + 1) := by
    rw [← hs, ← h, hr]; field_simp
  rw [this, Real.log_rpow (div_pos hwa hwas)]
  field_simp; ring

/-! ### (11.12) and (11.13) -/

/-- Feenstra, (11.12), p. 402: the break-even distance `z̄ = (1/4)[1 + x^{−γ}]` as a function of
the relative home wage `x = w/w*` (iso-elastic case). -/
noncomputable def rauchTrindadeZbar (γ x : ℝ) : ℝ := (1 / 4) * (1 + x ^ (-γ))

/-- Feenstra, (11.13), p. 403: the probability `P = (1 − 2z̄)/k` that an international match is
successful (search distance uniform on `[1/2 − k/2, 1/2]`). -/
noncomputable def rauchTrindadeProb (k zbar : ℝ) : ℝ := (1 - 2 * zbar) / k

/-- Feenstra, (11.12), p. 402: an international venture at distance `z` (labour hired abroad)
breaks even with the two domestic status-quo payoffs, `z π(w*) = π(w)/4 + π(w*)/4`, exactly when
`z = (1/4)[1 + π(w)/π(w*)]`. -/
theorem equation_11_12 {πw πws z : ℝ} (h : 0 < πws) :
    z * πws = πw / 4 + πws / 4 ↔ z = (1 / 4) * (1 + πw / πws) := by
  constructor
  · intro hz; field_simp; linarith
  · intro hz; rw [hz]; field_simp; ring

/-- Feenstra, p. 402: with `π(w) = b w^{−γ}`, `π(w)/π(w*) = (w*/w)^γ = x^{−γ}`, so the break-even
distance in (11.12) is `rauchTrindadeZbar γ (w/w*)`. -/
theorem equation_11_12_isoElastic {b γ w ws : ℝ} (hb : 0 < b) (hw : 0 < w) (hws : 0 < ws) :
    rauchTrindadeProfit b γ w / rauchTrindadeProfit b γ ws = (w / ws) ^ (-γ) ∧
      (1 / 4) * (1 + rauchTrindadeProfit b γ w / rauchTrindadeProfit b γ ws) =
        rauchTrindadeZbar γ (w / ws) := by
  have h : rauchTrindadeProfit b γ w / rauchTrindadeProfit b γ ws = (w / ws) ^ (-γ) := by
    unfold rauchTrindadeProfit
    rw [Real.div_rpow hw.le hws.le]
    have : 0 < ws ^ (-γ) := Real.rpow_pos_of_pos hws _
    field_simp
  exact ⟨h, by rw [h, rauchTrindadeZbar]⟩

theorem rauchTrindade_u_le_one {γ x : ℝ} (hγ : 0 < γ) (hx : 1 ≤ x) : x ^ (-γ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)

theorem rauchTrindade_u_lt_one {γ x : ℝ} (hγ : 0 < γ) (hx : 1 < x) : x ^ (-γ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)

theorem rauchTrindade_u_strictAnti {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hxy : x < y) :
    y ^ (-γ) < x ^ (-γ) :=
  Real.rpow_lt_rpow_of_neg hx hxy (by linarith)

/-- Feenstra, p. 402: `z̄ ≤ 1/2` exactly when foreign wages are no higher, `w* ≤ w`. -/
theorem rauchTrindadeZbar_le_half_iff {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    rauchTrindadeZbar γ x ≤ 1 / 2 ↔ 1 ≤ x := by
  unfold rauchTrindadeZbar
  constructor
  · intro h
    by_contra hlt
    have : 1 < x ^ (-γ) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx (not_le.1 hlt) (by linarith)
    linarith
  · intro h
    have := rauchTrindade_u_le_one hγ h
    linarith

/-- Feenstra, (11.13), p. 403: the length of `[z̄, 1/2]` relative to `[1/2 − k/2, 1/2]` is
`(1 − 2z̄)/k`. -/
theorem equation_11_13 (k zbar : ℝ) :
    ((1 / 2) - zbar) / ((1 / 2) - ((1 / 2) - k / 2)) = rauchTrindadeProb k zbar := by
  unfold rauchTrindadeProb
  rw [show (1 / 2 : ℝ) - (1 / 2 - k / 2) = k / 2 by ring, div_div_eq_mul_div]
  congr 1
  ring

/-- Feenstra, p. 403 and footnote 22: `P ∈ [0, 1]` exactly when `z̄ ∈ [1/2 − k/2, 1/2]`. -/
theorem rauchTrindadeProb_mem_Icc_iff {k zbar : ℝ} (hk : 0 < k) :
    (0 ≤ rauchTrindadeProb k zbar ∧ rauchTrindadeProb k zbar ≤ 1) ↔
      (1 / 2 - k / 2 ≤ zbar ∧ zbar ≤ 1 / 2) := by
  unfold rauchTrindadeProb
  rw [div_nonneg_iff, div_le_one hk]
  constructor
  · rintro ⟨h | h, h2⟩
    · constructor <;> linarith [h.1]
    · linarith [h.2]
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨by linarith, hk.le⟩, by linarith⟩

/-- Feenstra, p. 403: the success probability is higher when `z̄` is lower (lower relative
foreign wage) and, for `z̄ < 1/2`, when the uncertainty `k` is lower. -/
theorem rauchTrindadeProb_antitone {k k' z z' : ℝ} (hk : 0 < k) (hkk : k < k') (hzz : z < z')
    (hz : z < 1 / 2) :
    rauchTrindadeProb k z' < rauchTrindadeProb k z ∧
      rauchTrindadeProb k' z < rauchTrindadeProb k z := by
  unfold rauchTrindadeProb
  constructor
  · exact div_lt_div_of_pos_right (by linarith) hk
  · exact div_lt_div_of_pos_left (by linarith) hk hkk

/-! ### The left side of (11.16) and its closed form -/

/-- Feenstra, (11.16), p. 404: the left side
`(w/w*)^{γ+1} [1 + 8/(k(1 − P)) ∫_{z̄}^{1/2} z dz]` as a function of `x = w/w*`. -/
noncomputable def rauchTrindadeLHS (γ k x : ℝ) : ℝ :=
  x ^ (γ + 1) * (1 + 8 / (k * (1 - rauchTrindadeProb k (rauchTrindadeZbar γ x))) *
    ∫ z in rauchTrindadeZbar γ x..(1 / 2), z)

/-- The domain of (11.16): `w ≥ w*` (so `z̄ ≤ 1/2`, p. 402) and `P < 1` (footnote 22), i.e.
`x ≥ 1` and `x^{−γ} + 2k − 1 > 0`. -/
def rauchTrindadeDomain (γ k x : ℝ) : Prop := 1 ≤ x ∧ 0 < x ^ (-γ) + 2 * k - 1

/-- The closed form `(1 − u)(3 + u)/(2(u + 2k − 1))` of `8/(k(1 − P)) ∫_{z̄}^{1/2} z dz` in
`u = x^{−γ}`. -/
noncomputable def rauchTrindadeH (k u : ℝ) : ℝ := (1 - u) * (3 + u) / (2 * (u + 2 * k - 1))

theorem rauchTrindadeProb_zbar {γ k x : ℝ} (hk : k ≠ 0) :
    rauchTrindadeProb k (rauchTrindadeZbar γ x) = (1 - x ^ (-γ)) / (2 * k) := by
  unfold rauchTrindadeProb rauchTrindadeZbar
  field_simp
  ring

theorem rauchTrindade_integral (γ x : ℝ) :
    ∫ z in rauchTrindadeZbar γ x..(1 / 2), z = (1 - x ^ (-γ)) * (3 + x ^ (-γ)) / 32 := by
  rw [integral_id]
  unfold rauchTrindadeZbar
  ring

/-- The closed form of the left side of (11.16): `x^{γ+1} (1 + (1 − u)(3 + u)/(2(u + 2k − 1)))`
with `u = x^{−γ}`. -/
theorem rauchTrindadeLHS_eq {γ k x : ℝ} (hk : k ≠ 0) (hD : x ^ (-γ) + 2 * k - 1 ≠ 0) :
    rauchTrindadeLHS γ k x = x ^ (γ + 1) * (1 + rauchTrindadeH k (x ^ (-γ))) := by
  unfold rauchTrindadeLHS rauchTrindadeH
  rw [rauchTrindadeProb_zbar hk, rauchTrindade_integral]
  have h1 : k * (1 - (1 - x ^ (-γ)) / (2 * k)) = (x ^ (-γ) + 2 * k - 1) / 2 := by
    field_simp; ring
  rw [h1]
  congr 2
  field_simp
  ring

theorem rauchTrindadeDomain_pos {γ k x : ℝ} (h : rauchTrindadeDomain γ k x) : 0 < x :=
  lt_of_lt_of_le one_pos h.1

theorem rauchTrindadeH_nonneg {k u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hD : 0 < u + 2 * k - 1) :
    0 ≤ rauchTrindadeH k u := by
  unfold rauchTrindadeH
  apply div_nonneg _ (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

theorem rauchTrindadeH_pos {k u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hD : 0 < u + 2 * k - 1) :
    0 < rauchTrindadeH k u := by
  unfold rauchTrindadeH
  apply div_pos _ (by linarith)
  exact mul_pos (by linarith) (by linarith)

theorem rauchTrindadeH_strictAnti {k u₁ u₂ : ℝ} (h0 : 0 < u₁) (hD : 0 < u₁ + 2 * k - 1)
    (h12 : u₁ < u₂) (h2 : u₂ ≤ 1) : rauchTrindadeH k u₂ < rauchTrindadeH k u₁ := by
  unfold rauchTrindadeH
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hN2 : 0 ≤ (1 - u₂) * (3 + u₂) := mul_nonneg (by linarith) (by linarith)
  have hN : (1 - u₂) * (3 + u₂) < (1 - u₁) * (3 + u₁) := by nlinarith
  nlinarith

theorem rauchTrindadeH_strictAnti_k {k₁ k₂ u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hD : 0 < u + 2 * k₁ - 1) (hk : k₁ < k₂) : rauchTrindadeH k₂ u < rauchTrindadeH k₁ u := by
  unfold rauchTrindadeH
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hN : 0 < (1 - u) * (3 + u) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem rauchTrindadeDomain_u {γ k x : ℝ} (hγ : 0 < γ) (h : rauchTrindadeDomain γ k x) :
    0 < x ^ (-γ) ∧ x ^ (-γ) ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (rauchTrindadeDomain_pos h) _, rauchTrindade_u_le_one hγ h.1⟩

theorem rauchTrindadeLHS_eq_of_domain {γ k x : ℝ} (hk : 0 < k) (h : rauchTrindadeDomain γ k x) :
    rauchTrindadeLHS γ k x = x ^ (γ + 1) * (1 + rauchTrindadeH k (x ^ (-γ))) :=
  rauchTrindadeLHS_eq hk.ne' h.2.ne'

/-- Feenstra, p. 404: the left side of (11.16) starts at unity when `w = w*`. -/
theorem rauchTrindadeLHS_one (γ k : ℝ) : rauchTrindadeLHS γ k 1 = 1 := by
  have h : rauchTrindadeZbar γ 1 = 1 / 2 := by
    simp only [rauchTrindadeZbar, Real.one_rpow]; norm_num
  simp [rauchTrindadeLHS, h]

/-- Feenstra, footnote 23, p. 404: on the domain, raising `x = w/w*` lowers `z̄` and raises `P`
and the integral `∫_{z̄}^{1/2} z dz`. -/
theorem footnote_23 {γ k x₁ x₂ : ℝ} (hγ : 0 < γ) (hk : 0 < k) (h₁ : rauchTrindadeDomain γ k x₁)
    (h12 : x₁ < x₂) :
    rauchTrindadeZbar γ x₂ < rauchTrindadeZbar γ x₁ ∧
      rauchTrindadeProb k (rauchTrindadeZbar γ x₁) < rauchTrindadeProb k (rauchTrindadeZbar γ x₂) ∧
      (∫ z in rauchTrindadeZbar γ x₁..(1 / 2), z) < ∫ z in rauchTrindadeZbar γ x₂..(1 / 2), z := by
  have hu := rauchTrindade_u_strictAnti hγ (rauchTrindadeDomain_pos h₁) h12
  have hu2 : 0 < x₂ ^ (-γ) := Real.rpow_pos_of_pos (by linarith [rauchTrindadeDomain_pos h₁]) _
  have hu1 := rauchTrindade_u_le_one hγ h₁.1
  refine ⟨?_, ?_, ?_⟩
  · unfold rauchTrindadeZbar; linarith
  · rw [rauchTrindadeProb_zbar hk.ne', rauchTrindadeProb_zbar hk.ne']
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · rw [rauchTrindade_integral, rauchTrindade_integral]
    nlinarith

/-- Feenstra, p. 404 (corrected): the left side of (11.16) is strictly increasing in `w/w*` on
its domain `{x ≥ 1, P < 1}`. -/
theorem rauchTrindadeLHS_strictMonoOn {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    StrictMonoOn (rauchTrindadeLHS γ k) {x | rauchTrindadeDomain γ k x} := by
  intro x₁ h₁ x₂ h₂ h12
  rw [rauchTrindadeLHS_eq_of_domain hk h₁, rauchTrindadeLHS_eq_of_domain hk h₂]
  have hx1 := rauchTrindadeDomain_pos h₁
  have hu := rauchTrindade_u_strictAnti hγ hx1 h12
  obtain ⟨hu20, -⟩ := rauchTrindadeDomain_u hγ h₂
  have hH := rauchTrindadeH_strictAnti hu20 h₂.2 hu (rauchTrindade_u_le_one hγ h₁.1)
  have hH0 := rauchTrindadeH_nonneg hu20 (rauchTrindade_u_le_one hγ h₂.1) h₂.2
  have hX : x₁ ^ (γ + 1) < x₂ ^ (γ + 1) := Real.rpow_lt_rpow hx1.le h12 (by linarith)
  have hX0 : 0 < x₁ ^ (γ + 1) := Real.rpow_pos_of_pos hx1 _
  have hH1 : 0 ≤ rauchTrindadeH k (x₁ ^ (-γ)) :=
    rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ h₁).1 (rauchTrindade_u_le_one hγ h₁.1) h₁.2
  exact mul_lt_mul'' hX (by linarith) hX0.le (by linarith)

/-! ### Domain, unboundedness and part (a) -/

/-- Feenstra, p. 404, footnote 22 (domain, corrected): for `k < 1/2` the domain of (11.16) is
`1 ≤ x < x̄` with `x̄ = (1 − 2k)^{−1/γ}`, where `P` reaches one. -/
theorem rauchTrindadeDomain_iff_of_lt_half {γ k x : ℝ} (hγ : 0 < γ) (hk : k < 1 / 2) :
    rauchTrindadeDomain γ k x ↔ 1 ≤ x ∧ x < (1 - 2 * k) ^ (-1 / γ) := by
  have hc : 0 < 1 - 2 * k := by linarith
  unfold rauchTrindadeDomain
  refine and_congr_right fun hx => ?_
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hx0 _
  rw [show (0 : ℝ) < x ^ (-γ) + 2 * k - 1 ↔ 1 - 2 * k < x ^ (-γ) by
      constructor <;> intro h <;> linarith,
    Real.rpow_neg hx0.le, lt_inv_comm₀ hc hxγ,
    show -1 / γ = -γ⁻¹ by ring, Real.rpow_neg hc.le, ← Real.inv_rpow hc.le,
    Real.lt_rpow_inv_iff_of_pos hx0.le (inv_nonneg.2 hc.le) hγ]

/-- Feenstra, p. 404: for `k ≥ 1/2` the domain of (11.16) is all `x ≥ 1` (`P < 1` always). -/
theorem rauchTrindadeDomain_iff_of_half_le {γ k x : ℝ} (hk : 1 / 2 ≤ k) :
    rauchTrindadeDomain γ k x ↔ 1 ≤ x := by
  unfold rauchTrindadeDomain
  constructor
  · exact fun h => h.1
  · intro hx
    have : 0 < x ^ (-γ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hx) _
    exact ⟨hx, by linarith⟩

theorem rauchTrindadeLHS_continuousOn {γ k : ℝ} (hk : 0 < k) {s : Set ℝ}
    (hs : ∀ x ∈ s, rauchTrindadeDomain γ k x) : ContinuousOn (rauchTrindadeLHS γ k) s := by
  have hpos : ∀ x ∈ s, 0 < x := fun x hx => rauchTrindadeDomain_pos (hs x hx)
  have hu : ContinuousOn (fun x : ℝ => x ^ (-γ)) s :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hX : ContinuousOn (fun x : ℝ => x ^ (γ + 1)) s :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hH : ContinuousOn (fun x : ℝ => 1 + rauchTrindadeH k (x ^ (-γ))) s := by
    unfold rauchTrindadeH
    refine continuousOn_const.add (((continuousOn_const.sub hu).mul
      (continuousOn_const.add hu)).div (continuousOn_const.mul
      ((hu.add continuousOn_const).sub continuousOn_const)) fun x hx => ?_)
    have := (hs x hx).2
    positivity
  exact (hX.mul hH).congr fun x hx => rauchTrindadeLHS_eq_of_domain hk (hs x hx)

/-- Feenstra, p. 404 (corrected): the left side of (11.16) is unbounded above on its domain. -/
theorem rauchTrindadeLHS_unbounded {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (M : ℝ) :
    ∃ x, rauchTrindadeDomain γ k x ∧ M ≤ rauchTrindadeLHS γ k x := by
  set R := max M 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hMR : M ≤ R := le_max_left _ _
  rcases lt_or_ge k (1 / 2) with hk2 | hk2
  · -- `u₀ = 1 − 2k + δ` close to the edge of the domain
    set δ := min k (3 * k / (2 * R)) with hδ
    have hδ0 : 0 < δ := lt_min hk (by positivity)
    have hδk : δ ≤ k := min_le_left _ _
    have hδR : δ ≤ 3 * k / (2 * R) := min_le_right _ _
    set u₀ := 1 - 2 * k + δ with hu₀
    have hu₀0 : 0 < u₀ := by linarith
    have hu₀1 : u₀ < 1 := by linarith
    refine ⟨u₀ ^ (-1 / γ), ?_, ?_⟩
    · have hpow : (u₀ ^ (-1 / γ)) ^ (-γ) = u₀ := by
        rw [← Real.rpow_mul hu₀0.le, show -1 / γ * -γ = 1 by field_simp, Real.rpow_one]
      have hx1 : 1 ≤ u₀ ^ (-1 / γ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₀0 hu₀1.le (by
          rw [div_nonpos_iff]; right; exact ⟨by norm_num, hγ.le⟩)
      exact ⟨hx1, by rw [hpow]; linarith⟩
    · have hpow : (u₀ ^ (-1 / γ)) ^ (-γ) = u₀ := by
        rw [← Real.rpow_mul hu₀0.le, show -1 / γ * -γ = 1 by field_simp, Real.rpow_one]
      have hx1 : 1 ≤ u₀ ^ (-1 / γ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₀0 hu₀1.le (by
          rw [div_nonpos_iff]; right; exact ⟨by norm_num, hγ.le⟩)
      have hdom : rauchTrindadeDomain γ k (u₀ ^ (-1 / γ)) := ⟨hx1, by rw [hpow]; linarith⟩
      rw [rauchTrindadeLHS_eq_of_domain hk hdom, hpow]
      have hX : 1 ≤ (u₀ ^ (-1 / γ)) ^ (γ + 1) := Real.one_le_rpow hx1 (by linarith)
      have hH : R ≤ rauchTrindadeH k u₀ := by
        unfold rauchTrindadeH
        rw [show u₀ + 2 * k - 1 = δ by rw [hu₀]; ring, le_div_iff₀ (by positivity)]
        have h1 : k ≤ 1 - u₀ := by linarith
        have h2 : 3 ≤ 3 + u₀ := by linarith
        have h3 : R * (2 * δ) ≤ 3 * k := by
          rw [le_div_iff₀ (by positivity)] at hδR; linarith
        nlinarith
      have hH0 : 0 ≤ rauchTrindadeH k u₀ := by linarith
      nlinarith
  · refine ⟨R, (rauchTrindadeDomain_iff_of_half_le hk2).2 hR1, ?_⟩
    have hdom : rauchTrindadeDomain γ k R := (rauchTrindadeDomain_iff_of_half_le hk2).2 hR1
    rw [rauchTrindadeLHS_eq_of_domain hk hdom]
    have hX : R ≤ R ^ (γ + 1) := by
      conv_lhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have hH0 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ hdom).1
      (rauchTrindade_u_le_one hγ hR1) hdom.2
    have hX0 : 0 ≤ R ^ (γ + 1) := by linarith
    nlinarith

/-- Feenstra, Theorem (Rauch and Trindade 2003) (a), relative wage, p. 404: for `γ, k > 0` and
`L*/L = R ≥ 1` there is exactly one `x = w/w*` in the domain of (11.16) solving (11.16). -/
theorem rauchTrindade_a_ratio {γ k R : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hR : 1 ≤ R) :
    ∃! x, rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = R := by
  obtain ⟨x₀, hx₀, hRx₀⟩ := rauchTrindadeLHS_unbounded hγ hk R
  have hsub : ∀ x ∈ Icc 1 x₀, rauchTrindadeDomain γ k x := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases hx.2.lt_or_eq with h | h
    · have := rauchTrindade_u_strictAnti hγ (lt_of_lt_of_le one_pos hx.1) h
      linarith [hx₀.2]
    · rw [h]; exact hx₀.2
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hx₀.1 (rauchTrindadeLHS_continuousOn hk hsub)
    ⟨by rw [rauchTrindadeLHS_one]; exact hR, hRx₀⟩
  refine ⟨x, ⟨hsub x hx, hfx⟩, fun y hy => ?_⟩
  exact (rauchTrindadeLHS_strictMonoOn hγ hk).injOn hy.1 (hsub x hx) (hy.2.trans hfx.symm)

/-- Feenstra, p. 404 (corrected): for `k < 1/2` the left side of (11.16) tends to infinity as
`w/w*` rises to `x̄ = (1 − 2k)^{−1/γ}`, the edge of its domain where `P = 1`. -/
theorem rauchTrindadeLHS_tendsto_of_lt_half {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hk2 : k < 1 / 2) :
    Tendsto (rauchTrindadeLHS γ k) (𝓝[<] ((1 - 2 * k) ^ (-1 / γ))) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨x₀, hx₀, hM⟩ := rauchTrindadeLHS_unbounded hγ hk M
  have hlt := ((rauchTrindadeDomain_iff_of_lt_half hγ hk2).1 hx₀).2
  filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
  have hdom : rauchTrindadeDomain γ k x :=
    (rauchTrindadeDomain_iff_of_lt_half hγ hk2).2 ⟨hx₀.1.trans hx.1.le, hx.2⟩
  exact hM.trans ((rauchTrindadeLHS_strictMonoOn hγ hk) hx₀ hdom hx.1).le

/-- Feenstra, p. 404: for `k ≥ 1/2` the left side of (11.16) tends to infinity as `w/w* → ∞`
(the printed claim, which holds in this case). -/
theorem rauchTrindadeLHS_tendsto_of_half_le {γ k : ℝ} (hγ : 0 < γ) (hk2 : 1 / 2 ≤ k) :
    Tendsto (rauchTrindadeLHS γ k) atTop atTop := by
  have hk : 0 < k := by linarith
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hdom : rauchTrindadeDomain γ k x := (rauchTrindadeDomain_iff_of_half_le hk2).2 hx
  rw [rauchTrindadeLHS_eq_of_domain hk hdom]
  have hX : x ≤ x ^ (γ + 1) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hH0 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ hdom).1
    (rauchTrindade_u_le_one hγ hx) hdom.2
  simp only [id]
  nlinarith

/-- Feenstra, p. 404, as printed: "the left side of (11.16) approaches infinity as
`(w/w*) → ∞`" (as a formula in `x`). This is false for `k < 1/2`: with `γ = 1`, `k = 1/4`, the
formula is negative for every `x > 2 = x̄` (there `P > 1`), so it does not tend to infinity. -/
theorem rauchTrindadeLHS_printed_false :
    ¬ (∀ γ k : ℝ, 0 < γ → 0 < k → k ≤ 1 → Tendsto (rauchTrindadeLHS γ k) atTop atTop) := by
  intro h
  have hneg : ∀ x : ℝ, 2 < x → rauchTrindadeLHS 1 (1 / 4) x < 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hu : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
    have hu' : x⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hx0 (by norm_num)]; linarith
    have hu0 : 0 < x⁻¹ := inv_pos.2 hx0
    rw [rauchTrindadeLHS_eq (by norm_num) (by rw [hu]; linarith), hu]
    have hX : 0 < x ^ ((1 : ℝ) + 1) := Real.rpow_pos_of_pos hx0 _
    refine mul_neg_of_pos_of_neg hX ?_
    unfold rauchTrindadeH
    have hD : 2 * (x⁻¹ + 2 * (1 / 4) - 1) < 0 := by linarith
    have : 1 + (1 - x⁻¹) * (3 + x⁻¹) / (2 * (x⁻¹ + 2 * (1 / 4) - 1)) =
        (2 - x⁻¹ ^ 2) / (2 * (x⁻¹ + 2 * (1 / 4) - 1)) := by
      rw [one_add_div hD.ne]; congr 1; ring
    rw [this]
    exact div_neg_of_pos_of_neg (by nlinarith) hD
  have := (h 1 (1 / 4) one_pos (by norm_num) (by norm_num)).eventually (eventually_ge_atTop 0)
  obtain ⟨x, hx⟩ := (this.and (eventually_gt_atTop 2)).exists
  linarith [hneg x hx.2, hx.1]

/-! ### Labour markets (11.14)–(11.16) and the full equilibrium -/

/-- Feenstra, (11.14), p. 403: home labour demand `(1 − P) (−π′(w))/4`, from the home producers
whose international match failed. -/
noncomputable def rauchTrindadeHomeDemand (b γ k w ws : ℝ) : ℝ :=
  (1 - rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws))) * rauchTrindadeLaborDemand b γ w / 4

/-- Feenstra, (11.15), p. 403: foreign labour demand
`(1 − P)(−π′(w*))/4 + (2/k) ∫_{z̄}^{1/2} z (−π′(w*)) dz`. -/
noncomputable def rauchTrindadeForeignDemand (b γ k w ws : ℝ) : ℝ :=
  (1 - rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws))) * rauchTrindadeLaborDemand b γ ws / 4 +
    (2 / k) * ∫ z in rauchTrindadeZbar γ (w / ws)..(1 / 2), z * rauchTrindadeLaborDemand b γ ws

/-- Feenstra, pp. 402–404: a trade equilibrium with international joint ventures: positive wages
with `w ≥ w*` and `P < 1` (the domain of (11.16)), and both labour markets (11.14), (11.15)
clear. -/
def rauchTrindadeEquilibrium (b γ k L Ls w ws : ℝ) : Prop :=
  0 < w ∧ 0 < ws ∧ rauchTrindadeDomain γ k (w / ws) ∧
    rauchTrindadeHomeDemand b γ k w ws = L ∧ rauchTrindadeForeignDemand b γ k w ws = Ls

/-- Closed form of (11.15): foreign demand is `−π′(w*) (1/4 + P(1 + u)/8)`, `u = (w/w*)^{−γ}`. -/
theorem rauchTrindadeForeignDemand_eq {b γ k w ws : ℝ} (hk : k ≠ 0) :
    rauchTrindadeForeignDemand b γ k w ws = rauchTrindadeLaborDemand b γ ws *
      (1 / 4 + rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) * (1 + (w / ws) ^ (-γ)) / 8) := by
  unfold rauchTrindadeForeignDemand
  rw [intervalIntegral.integral_mul_const, rauchTrindade_integral, rauchTrindadeProb_zbar hk]
  field_simp
  ring

/-- Dividing (11.15) by (11.14), p. 404: on the domain, foreign demand equals the left side of
(11.16) times home demand. -/
theorem rauchTrindadeForeignDemand_eq_LHS_mul {b γ k w ws : ℝ} (hk : 0 < k) (hw : 0 < w)
    (hws : 0 < ws) (hdom : rauchTrindadeDomain γ k (w / ws)) :
    rauchTrindadeForeignDemand b γ k w ws =
      rauchTrindadeLHS γ k (w / ws) * rauchTrindadeHomeDemand b γ k w ws := by
  rw [rauchTrindadeForeignDemand_eq hk.ne', rauchTrindadeLHS_eq_of_domain hk hdom,
    rauchTrindadeLaborDemand_ratio b γ hw hws]
  unfold rauchTrindadeHomeDemand rauchTrindadeH
  rw [rauchTrindadeProb_zbar hk.ne']
  have hD := hdom.2.ne'
  have hk0 := hk.ne'
  generalize (w / ws) ^ (-γ) = u at hD ⊢
  field_simp
  ring

/-- Feenstra, (11.16), p. 404: in an equilibrium with `L > 0`, the relative wage solves
`LHS(w/w*) = L*/L`. -/
theorem equation_11_16 {b γ k L Ls w ws : ℝ} (hk : 0 < k) (hL : 0 < L)
    (h : rauchTrindadeEquilibrium b γ k L Ls w ws) : rauchTrindadeLHS γ k (w / ws) = Ls / L := by
  obtain ⟨hw, hws, hdom, hh, hf⟩ := h
  rw [← hf, rauchTrindadeForeignDemand_eq_LHS_mul hk hw hws hdom, hh]
  field_simp

/-- Feenstra, (11.16), p. 404, converse: on the domain, home clearing (11.14) and (11.16) give
foreign clearing (11.15). -/
theorem equation_11_16_converse {b γ k L Ls w ws : ℝ} (hk : 0 < k) (hL : 0 < L) (hw : 0 < w)
    (hws : 0 < ws) (hdom : rauchTrindadeDomain γ k (w / ws))
    (hh : rauchTrindadeHomeDemand b γ k w ws = L) (h16 : rauchTrindadeLHS γ k (w / ws) = Ls / L) :
    rauchTrindadeEquilibrium b γ k L Ls w ws := by
  refine ⟨hw, hws, hdom, hh, ?_⟩
  rw [rauchTrindadeForeignDemand_eq_LHS_mul hk hw hws hdom, hh, h16]
  field_simp

theorem rauchTrindade_one_sub_prob_pos {γ k x : ℝ} (hk : 0 < k) (hdom : rauchTrindadeDomain γ k x) :
    0 < 1 - rauchTrindadeProb k (rauchTrindadeZbar γ x) := by
  rw [rauchTrindadeProb_zbar hk.ne']
  have := hdom.2
  rw [sub_pos, div_lt_one (by positivity)]
  linarith

/-- Feenstra, footnote 22, p. 403: if home labour demand (11.14) equals an endowment `L > 0`
then `P < 1`, i.e. `z̄ > 1/2 − k/2` (otherwise every home producer would match abroad and home
labour demand would be zero). -/
theorem footnote_22 {b γ k L w ws : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hk : 0 < k) (hw : 0 < w)
    (hL : 0 < L) (hh : rauchTrindadeHomeDemand b γ k w ws = L) :
    rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) < 1 ∧
      1 / 2 - k / 2 < rauchTrindadeZbar γ (w / ws) := by
  have hD := rauchTrindadeLaborDemand_pos hb hγ hw
  unfold rauchTrindadeHomeDemand at hh
  have hP : rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) < 1 := by
    by_contra hc
    have : (1 - rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws))) *
        rauchTrindadeLaborDemand b γ w ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) hD.le
    linarith
  refine ⟨hP, ?_⟩
  unfold rauchTrindadeProb at hP
  rw [div_lt_one hk] at hP
  linarith

/-- Feenstra, Theorem (Rauch and Trindade 2003) (a), p. 404: for `b, γ, k > 0` and
`0 < L ≤ L*` there is exactly one trade equilibrium `(w, w*)` with international joint ventures
(with `w ≥ w*` and `P < 1`). -/
theorem rauchTrindade_a {b γ k L Ls : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hk : 0 < k) (hL : 0 < L)
    (hLLs : L ≤ Ls) : ∃! p : ℝ × ℝ, rauchTrindadeEquilibrium b γ k L Ls p.1 p.2 := by
  have hR : 1 ≤ Ls / L := by rw [le_div_iff₀ hL]; linarith
  obtain ⟨x, ⟨hdom, hx⟩, huniq⟩ := rauchTrindade_a_ratio hγ hk hR
  have hx0 := rauchTrindadeDomain_pos hdom
  set A := 1 - rauchTrindadeProb k (rauchTrindadeZbar γ x) with hA
  have hA0 : 0 < A := rauchTrindade_one_sub_prob_pos hk hdom
  have hc : 0 < 4 * L / (A * (γ * b)) := by positivity
  set w := (4 * L / (A * (γ * b))) ^ (-1 / (γ + 1)) with hwdef
  have hw : 0 < w := Real.rpow_pos_of_pos hc _
  have hws : 0 < w / x := div_pos hw hx0
  have hwx : w / (w / x) = x := by field_simp
  have hh : rauchTrindadeHomeDemand b γ k w (w / x) = L := by
    unfold rauchTrindadeHomeDemand rauchTrindadeLaborDemand
    rw [hwx, ← hA, hwdef, rauchTrindade_rpow_solve hc hγ]
    field_simp
  refine ⟨(w, w / x), equation_11_16_converse hk hL hw hws (by rw [hwx]; exact hdom) hh
    (by rw [hwx]; exact hx), ?_⟩
  rintro ⟨w', ws'⟩ he
  have hx' : w' / ws' = x := huniq _ ⟨he.2.2.1, equation_11_16 hk hL he⟩
  obtain ⟨hw', hws', -, hh', -⟩ := he
  have hDw : rauchTrindadeLaborDemand b γ w' = rauchTrindadeLaborDemand b γ w := by
    unfold rauchTrindadeHomeDemand at hh hh'
    rw [hx'] at hh'
    rw [hwx] at hh
    have := hh'.trans hh.symm
    rw [← hA] at this
    field_simp at this
    exact this
  have hww : w' = w := (rauchTrindadeLaborDemand_strictAntiOn hb hγ).injOn hw' hw hDw
  have hwsws : ws' = w / x := by
    rw [← hx', hww] at *
    field_simp
  simp only [Prod.mk.injEq]
  exact ⟨hww, hwsws⟩

/-- Feenstra, p. 403: if `w > w*` in the trade equilibrium (so `P > 0`), home labour demand has
fallen from autarky and the home wage is below its autarky level, `w < w_a`. -/
theorem rauchTrindade_wage_lt_autarky {b γ k L Ls w ws wa : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hk : 0 < k) (h : rauchTrindadeEquilibrium b γ k L Ls w ws) (hx : 1 < w / ws) (hwa : 0 < wa)
    (ha : rauchTrindadeLaborDemand b γ wa / 4 = L) : w < wa := by
  obtain ⟨hw, -, hdom, hh, -⟩ := h
  have hA0 := rauchTrindade_one_sub_prob_pos hk hdom
  have hP0 : 0 < rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) := by
    rw [rauchTrindadeProb_zbar hk.ne']
    have := rauchTrindade_u_lt_one hγ hx
    exact div_pos (by linarith) (by positivity)
  have hD := rauchTrindadeLaborDemand_pos hb hγ hw
  unfold rauchTrindadeHomeDemand at hh
  have : rauchTrindadeLaborDemand b γ wa < rauchTrindadeLaborDemand b γ w := by nlinarith
  exact (rauchTrindadeLaborDemand_lt_iff hb hγ hwa hw).1 this

/-! ### Parts (b), (c), (d) -/

/-- On the domain, a solution of (11.16) with `L*/L = R` has `1 − k·4(R − 1)/3 ≤ x^{−γ} ≤ 1`. -/
theorem rauchTrindade_u_bound {γ k R x : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hdom : rauchTrindadeDomain γ k x) (hx : rauchTrindadeLHS γ k x = R) :
    1 - k * (4 * (R - 1) / 3) ≤ x ^ (-γ) ∧ x ^ (-γ) ≤ 1 := by
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ hdom
  refine ⟨?_, hu1⟩
  rw [rauchTrindadeLHS_eq_of_domain hk hdom] at hx
  have hX : 1 ≤ x ^ (γ + 1) := Real.one_le_rpow hdom.1 (by linarith)
  have hH0 := rauchTrindadeH_nonneg hu0 hu1 hdom.2
  have hHR : rauchTrindadeH k (x ^ (-γ)) ≤ R - 1 := by nlinarith
  have hD := hdom.2
  have hlow : 3 * (1 - x ^ (-γ)) / (4 * k) ≤ rauchTrindadeH k (x ^ (-γ)) := by
    unfold rauchTrindadeH
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : 0 ≤ 1 - x ^ (-γ) := by linarith
    have h2 : 6 * (x ^ (-γ) + 2 * k - 1) ≤ 4 * k * (3 + x ^ (-γ)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]
  have := hlow.trans hHR
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith

/-- Feenstra, Theorem (Rauch and Trindade 2003) (b), p. 404: as the uncertainty `k → 0⁺`, any
solution `w/w*` of (11.16) (in its domain) tends to one: wages equalise. -/
theorem rauchTrindade_b {γ R : ℝ} (hγ : 0 < γ) {xs : ℝ → ℝ}
    (hxs : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs k) ∧ rauchTrindadeLHS γ k (xs k) = R) :
    Tendsto xs (𝓝[>] 0) (𝓝 1) := by
  have hev := hxs.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  have hu : Tendsto (fun k => xs k ^ (-γ)) (𝓝[>] 0) (𝓝 1) := by
    have hg : Tendsto (fun k : ℝ => 1 - k * (4 * (R - 1) / 3)) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun k : ℝ => 1 - k * (4 * (R - 1) / 3)) (𝓝 0)
          (𝓝 (1 - 0 * (4 * (R - 1) / 3))) :=
        (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with k hk
      exact (rauchTrindade_u_bound hγ hk.2 hk.1.1 hk.1.2).1
    · filter_upwards [hev] with k hk
      exact (rauchTrindade_u_bound hγ hk.2 hk.1.1 hk.1.2).2
  have hc : Tendsto (fun k => (xs k ^ (-γ)) ^ (-1 / γ)) (𝓝[>] 0) (𝓝 1) := by
    have := ((Real.continuousAt_rpow_const 1 (-1 / γ) (Or.inl one_ne_zero)).tendsto).comp hu
    rw [Real.one_rpow] at this
    exact this
  refine hc.congr' ?_
  filter_upwards [hev] with k hk
  have hx0 := rauchTrindadeDomain_pos hk.1.1
  rw [← Real.rpow_mul hx0.le, show -γ * (-1 / γ) = 1 by field_simp, Real.rpow_one]

/-- Feenstra, Theorem (b), p. 404, non-vacuity: for `R ≥ 1` the solutions of (11.16) exist for
every `k > 0` and tend to one as `k → 0⁺`. -/
theorem rauchTrindade_b_exists {γ R : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R) :
    ∃ xs : ℝ → ℝ, (∀ k > 0, rauchTrindadeDomain γ k (xs k) ∧ rauchTrindadeLHS γ k (xs k) = R) ∧
      Tendsto xs (𝓝[>] 0) (𝓝 1) := by
  have h : ∀ k : ℝ, ∃ x, 0 < k → rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = R := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨x, hx, -⟩ := rauchTrindade_a_ratio hγ hk hR
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose xs hxs using h
  refine ⟨xs, fun k hk => hxs k hk, rauchTrindade_b (R := R) hγ ?_⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact hxs k hk

/-- Feenstra, Theorem (Rauch and Trindade 2003) (c), relative wage, p. 404: with `L < L*`, the
equilibrium relative wage `w/w*` is strictly increasing in the uncertainty `k`. -/
theorem rauchTrindade_c_ratio {γ k₁ k₂ R x₁ x₂ : ℝ} (hγ : 0 < γ) (hk₁ : 0 < k₁) (hk : k₁ < k₂)
    (hR : 1 < R) (h₁ : rauchTrindadeDomain γ k₁ x₁ ∧ rauchTrindadeLHS γ k₁ x₁ = R)
    (h₂ : rauchTrindadeDomain γ k₂ x₂ ∧ rauchTrindadeLHS γ k₂ x₂ = R) : x₁ < x₂ := by
  have hk₂ : 0 < k₂ := by linarith
  have hx1 : 1 < x₁ := by
    rcases h₁.1.1.lt_or_eq with h | h
    · exact h
    · have := h₁.2; rw [← h, rauchTrindadeLHS_one] at this; linarith
  obtain ⟨hu0, -⟩ := rauchTrindadeDomain_u hγ h₁.1
  have hu1 := rauchTrindade_u_lt_one hγ hx1
  have hdom12 : rauchTrindadeDomain γ k₂ x₁ := ⟨h₁.1.1, by linarith [h₁.1.2]⟩
  have hlt : rauchTrindadeLHS γ k₂ x₁ < rauchTrindadeLHS γ k₁ x₁ := by
    rw [rauchTrindadeLHS_eq_of_domain hk₂ hdom12, rauchTrindadeLHS_eq_of_domain hk₁ h₁.1]
    have hX : 0 < x₁ ^ (γ + 1) := Real.rpow_pos_of_pos (by linarith) _
    have := rauchTrindadeH_strictAnti_k hu0 hu1 h₁.1.2 hk
    nlinarith
  rw [h₁.2, ← h₂.2] at hlt
  exact ((rauchTrindadeLHS_strictMonoOn hγ hk₂).lt_iff_lt hdom12 h₂.1).1 hlt

/-- `x^{γ+1} x^{−γ} = x`. -/
theorem rauchTrindade_X_mul_u {γ x : ℝ} (hx : 0 < x) : x ^ (γ + 1) * x ^ (-γ) = x := by
  rw [← Real.rpow_add hx, show γ + 1 + -γ = 1 by ring, Real.rpow_one]

/-- Feenstra, Theorem (Rauch and Trindade 2003) (c), p. 404: with `L < L*`, raising the
uncertainty from `k₁` to `k₂` raises the home wage and lowers the foreign wage:
`w(k₁) < w(k₂)` and `w*(k₂) < w*(k₁)` (the monotone form of `dw/dk > 0`, `dw*/dk < 0`). -/
theorem rauchTrindade_c {b γ k₁ k₂ L Ls w₁ ws₁ w₂ ws₂ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hL : 0 < L) (hLLs : L < Ls)
    (h₁ : rauchTrindadeEquilibrium b γ k₁ L Ls w₁ ws₁)
    (h₂ : rauchTrindadeEquilibrium b γ k₂ L Ls w₂ ws₂) : w₁ < w₂ ∧ ws₂ < ws₁ := by
  have hk₂ : 0 < k₂ := by linarith
  have hR : 1 < Ls / L := by rw [lt_div_iff₀ hL]; linarith
  have e₁ := equation_11_16 hk₁ hL h₁
  have e₂ := equation_11_16 hk₂ hL h₂
  obtain ⟨hw₁, hws₁, hd₁, hh₁, hf₁⟩ := h₁
  obtain ⟨hw₂, hws₂, hd₂, hh₂, hf₂⟩ := h₂
  have hx12 := rauchTrindade_c_ratio hγ hk₁ hk hR ⟨hd₁, e₁⟩ ⟨hd₂, e₂⟩
  set x₁ := w₁ / ws₁ with hx₁
  set x₂ := w₂ / ws₂ with hx₂
  have hx1p := rauchTrindadeDomain_pos hd₁
  have hx2p := rauchTrindadeDomain_pos hd₂
  set u₁ := x₁ ^ (-γ) with hu₁
  set u₂ := x₂ ^ (-γ) with hu₂
  have hu12 : u₂ < u₁ := rauchTrindade_u_strictAnti hγ hx1p hx12
  obtain ⟨hu10, hu11⟩ := rauchTrindadeDomain_u hγ hd₁
  obtain ⟨hu20, hu21⟩ := rauchTrindadeDomain_u hγ hd₂
  set P₁ := rauchTrindadeProb k₁ (rauchTrindadeZbar γ x₁) with hP₁
  set P₂ := rauchTrindadeProb k₂ (rauchTrindadeZbar γ x₂) with hP₂
  have hP₁e : P₁ = (1 - u₁) / (2 * k₁) := rauchTrindadeProb_zbar hk₁.ne'
  have hP₂e : P₂ = (1 - u₂) / (2 * k₂) := rauchTrindadeProb_zbar hk₂.ne'
  have hA₁ : 0 < 1 - P₁ := rauchTrindade_one_sub_prob_pos hk₁ hd₁
  have hA₂ : 0 < 1 - P₂ := rauchTrindade_one_sub_prob_pos hk₂ hd₂
  have hP₁0 : 0 ≤ P₁ := by rw [hP₁e]; exact div_nonneg (by linarith) (by linarith)
  have hP₂0 : 0 ≤ P₂ := by rw [hP₂e]; exact div_nonneg (by linarith) (by linarith)
  -- `H = (P/(1 − P)) (3 + u)/2`
  have hH : ∀ {k u P : ℝ}, 0 < k → 0 < u + 2 * k - 1 → P = (1 - u) / (2 * k) →
      rauchTrindadeH k u = P / (1 - P) * (3 + u) / 2 := by
    intro k u P hk hD hP
    unfold rauchTrindadeH
    rw [hP]
    have : 1 - (1 - u) / (2 * k) = (u + 2 * k - 1) / (2 * k) := by field_simp; ring
    rw [this]
    field_simp
  have hR₁ := e₁
  have hR₂ := e₂
  rw [rauchTrindadeLHS_eq_of_domain hk₁ hd₁, hH hk₁ hd₁.2 hP₁e] at hR₁
  rw [rauchTrindadeLHS_eq_of_domain hk₂ hd₂, hH hk₂ hd₂.2 hP₂e] at hR₂
  have hXu₁ := rauchTrindade_X_mul_u (γ := γ) hx1p
  have hXu₂ := rauchTrindade_X_mul_u (γ := γ) hx2p
  have hX12 : x₁ ^ (γ + 1) < x₂ ^ (γ + 1) := Real.rpow_lt_rpow hx1p.le hx12 (by linarith)
  have hX1 : 0 < x₁ ^ (γ + 1) := Real.rpow_pos_of_pos hx1p _
  -- the probability of success falls with `k`
  have hPP : P₂ < P₁ := by
    by_contra hc
    have hc' : P₁ ≤ P₂ := not_lt.1 hc
    set c₁ := P₁ / (1 - P₁)
    set c₂ := P₂ / (1 - P₂)
    have hc12 : c₁ ≤ c₂ := by
      rw [div_le_div_iff₀ hA₁ hA₂]; nlinarith
    have hc10 : 0 ≤ c₁ := div_nonneg hP₁0 hA₁.le
    have hlhs : x₁ ^ (γ + 1) * (1 + c₁ * (3 + u₁) / 2) =
        x₁ ^ (γ + 1) + 3 / 2 * (c₁ * x₁ ^ (γ + 1)) + c₁ * (x₁ ^ (γ + 1) * u₁) / 2 := by ring
    have hrhs : x₂ ^ (γ + 1) * (1 + c₂ * (3 + u₂) / 2) =
        x₂ ^ (γ + 1) + 3 / 2 * (c₂ * x₂ ^ (γ + 1)) + c₂ * (x₂ ^ (γ + 1) * u₂) / 2 := by ring
    rw [hXu₁] at hlhs
    rw [hXu₂] at hrhs
    have ha : c₁ * x₁ ^ (γ + 1) ≤ c₂ * x₂ ^ (γ + 1) :=
      mul_le_mul hc12 hX12.le hX1.le (hc10.trans hc12)
    have hb' : c₁ * x₁ ≤ c₂ * x₂ := mul_le_mul hc12 hx12.le hx1p.le (hc10.trans hc12)
    have : x₁ ^ (γ + 1) * (1 + c₁ * (3 + u₁) / 2) < x₂ ^ (γ + 1) * (1 + c₂ * (3 + u₂) / 2) := by
      rw [hlhs, hrhs]; linarith
    rw [hR₁, hR₂] at this
    exact lt_irrefl _ this
  have hD₁ := rauchTrindadeLaborDemand_pos hb hγ hw₁
  have hD₂ := rauchTrindadeLaborDemand_pos hb hγ hw₂
  have hDs₁ := rauchTrindadeLaborDemand_pos hb hγ hws₁
  have hDs₂ := rauchTrindadeLaborDemand_pos hb hγ hws₂
  constructor
  · unfold rauchTrindadeHomeDemand at hh₁ hh₂
    rw [← hx₁, ← hP₁] at hh₁
    rw [← hx₂, ← hP₂] at hh₂
    have : rauchTrindadeLaborDemand b γ w₂ < rauchTrindadeLaborDemand b γ w₁ := by
      by_contra hc
      have h' := not_lt.1 hc
      have : (1 - P₁) * rauchTrindadeLaborDemand b γ w₁ <
          (1 - P₂) * rauchTrindadeLaborDemand b γ w₂ :=
        calc (1 - P₁) * rauchTrindadeLaborDemand b γ w₁
            < (1 - P₂) * rauchTrindadeLaborDemand b γ w₁ :=
              mul_lt_mul_of_pos_right (by linarith) hD₁
          _ ≤ (1 - P₂) * rauchTrindadeLaborDemand b γ w₂ :=
              mul_le_mul_of_nonneg_left h' hA₂.le
      linarith
    exact (rauchTrindadeLaborDemand_lt_iff hb hγ hw₂ hw₁).1 this
  · rw [rauchTrindadeForeignDemand_eq hk₁.ne', ← hx₁, ← hP₁, ← hu₁] at hf₁
    rw [rauchTrindadeForeignDemand_eq hk₂.ne', ← hx₂, ← hP₂, ← hu₂] at hf₂
    have hB : P₂ * (1 + u₂) < P₁ * (1 + u₁) :=
      calc P₂ * (1 + u₂) < P₁ * (1 + u₂) := mul_lt_mul_of_pos_right hPP (by linarith)
        _ ≤ P₁ * (1 + u₁) := mul_le_mul_of_nonneg_left (by linarith) hP₁0
    have hB2 : 0 < 1 / 4 + P₂ * (1 + u₂) / 8 := by
      have : 0 ≤ P₂ * (1 + u₂) := mul_nonneg hP₂0 (by linarith)
      linarith
    have : rauchTrindadeLaborDemand b γ ws₁ < rauchTrindadeLaborDemand b γ ws₂ := by
      by_contra hc
      have h' := not_lt.1 hc
      have : rauchTrindadeLaborDemand b γ ws₂ * (1 / 4 + P₂ * (1 + u₂) / 8) <
          rauchTrindadeLaborDemand b γ ws₁ * (1 / 4 + P₁ * (1 + u₁) / 8) :=
        calc rauchTrindadeLaborDemand b γ ws₂ * (1 / 4 + P₂ * (1 + u₂) / 8)
            ≤ rauchTrindadeLaborDemand b γ ws₁ * (1 / 4 + P₂ * (1 + u₂) / 8) :=
              mul_le_mul_of_nonneg_right h' hB2.le
          _ < rauchTrindadeLaborDemand b γ ws₁ * (1 / 4 + P₁ * (1 + u₁) / 8) :=
              mul_lt_mul_of_pos_left (by linarith) hDs₁
      linarith
    exact (rauchTrindadeLaborDemand_lt_iff hb hγ hws₁ hws₂).1 this

/-- Feenstra, Theorem (Rauch and Trindade 2003) (d), arc form, p. 404: for solutions
`x₁, x₂` of (11.16) at `1 ≤ R₁ ≤ R₂` (same `k`), `0 ≤ ln x₂ − ln x₁ ≤ (ln R₂ − ln R₁)/(1 + γ)`:
the elasticity of `w/w*` in `L*/L` is at most `1/(1 + γ)`. -/
theorem rauchTrindade_d {γ k R₁ R₂ x₁ x₂ : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hR12 : R₁ ≤ R₂)
    (h₁ : rauchTrindadeDomain γ k x₁ ∧ rauchTrindadeLHS γ k x₁ = R₁)
    (h₂ : rauchTrindadeDomain γ k x₂ ∧ rauchTrindadeLHS γ k x₂ = R₂) :
    0 ≤ Real.log x₂ - Real.log x₁ ∧
      Real.log x₂ - Real.log x₁ ≤ (Real.log R₂ - Real.log R₁) / (1 + γ) := by
  have hmono := rauchTrindadeLHS_strictMonoOn hγ hk
  have hx12 : x₁ ≤ x₂ := by
    by_contra hc
    have := hmono h₂.1 h₁.1 (not_le.1 hc)
    rw [h₁.2, h₂.2] at this; linarith
  have hx1 := rauchTrindadeDomain_pos h₁.1
  have hx2 := rauchTrindadeDomain_pos h₂.1
  have hH : rauchTrindadeH k (x₁ ^ (-γ)) ≤ rauchTrindadeH k (x₂ ^ (-γ)) := by
    rcases hx12.lt_or_eq with h | h
    · exact (rauchTrindadeH_strictAnti (rauchTrindadeDomain_u hγ h₂.1).1 h₂.1.2
        (rauchTrindade_u_strictAnti hγ hx1 h) (rauchTrindade_u_le_one hγ h₁.1.1)).le
    · rw [h]
  have hH1 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ h₁.1).1
    (rauchTrindade_u_le_one hγ h₁.1.1) h₁.1.2
  have hlog : ∀ x, rauchTrindadeDomain γ k x → Real.log (rauchTrindadeLHS γ k x) =
      (γ + 1) * Real.log x + Real.log (1 + rauchTrindadeH k (x ^ (-γ))) := by
    intro x hx
    have hx0 := rauchTrindadeDomain_pos hx
    have hH0 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ hx).1
      (rauchTrindade_u_le_one hγ hx.1) hx.2
    rw [rauchTrindadeLHS_eq_of_domain hk hx, Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
      (by linarith), Real.log_rpow hx0]
  have l1 := hlog x₁ h₁.1
  have l2 := hlog x₂ h₂.1
  rw [h₁.2] at l1
  rw [h₂.2] at l2
  have hlogH : Real.log (1 + rauchTrindadeH k (x₁ ^ (-γ))) ≤
      Real.log (1 + rauchTrindadeH k (x₂ ^ (-γ))) :=
    Real.log_le_log (by linarith) (by linarith)
  refine ⟨by linarith [Real.log_le_log hx1 hx12], ?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Feenstra, Theorem (d), derivative form, p. 404: if `xs(R)` solves (11.16) for every
`R ≥ 1` and `s ↦ ln xs(e^s)` has derivative `ε` at `s₀ ≥ 0`, then `0 ≤ ε ≤ 1/(1 + γ)`. -/
theorem rauchTrindade_d_deriv {γ k ε s₀ : ℝ} (hγ : 0 < γ) (hk : 0 < k) {xs : ℝ → ℝ}
    (hxs : ∀ R, 1 ≤ R → rauchTrindadeDomain γ k (xs R) ∧ rauchTrindadeLHS γ k (xs R) = R)
    (hs₀ : 0 ≤ s₀) (hd : HasDerivAt (fun s => Real.log (xs (Real.exp s))) ε s₀) :
    0 ≤ ε ∧ ε ≤ 1 / (1 + γ) := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono s₀ (fun s (hs : s ∈ Ioi s₀) => (Set.mem_Ioi.1 hs).ne'))
  have hb : ∀ s, s₀ < s → 0 ≤ slope (fun s => Real.log (xs (Real.exp s))) s₀ s ∧
      slope (fun s => Real.log (xs (Real.exp s))) s₀ s ≤ 1 / (1 + γ) := by
    intro s hs
    have h0 : 1 ≤ Real.exp s₀ := Real.one_le_exp hs₀
    have h1 : 1 ≤ Real.exp s := Real.one_le_exp (by linarith)
    obtain ⟨d1, d2⟩ := rauchTrindade_d hγ hk (Real.exp_le_exp.2 hs.le) (hxs _ h0) (hxs _ h1)
    rw [Real.log_exp, Real.log_exp] at d2
    rw [slope_def_field]
    have hss : 0 < s - s₀ := by linarith
    constructor
    · exact div_nonneg d1 hss.le
    · rw [div_le_iff₀ hss]
      calc Real.log (xs (Real.exp s)) - Real.log (xs (Real.exp s₀)) ≤ (s - s₀) / (1 + γ) := d2
        _ = 1 / (1 + γ) * (s - s₀) := by ring
  have hev : ∀ᶠ s in 𝓝[>] s₀, 0 ≤ slope (fun s => Real.log (xs (Real.exp s))) s₀ s ∧
      slope (fun s => Real.log (xs (Real.exp s))) s₀ s ≤ 1 / (1 + γ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hb s hs
  exact ⟨ge_of_tendsto ht (hev.mono fun _ h => h.1), le_of_tendsto ht (hev.mono fun _ h => h.2)⟩

/-- Feenstra, p. 405: holding `z̄` (and so `P` and the bracket `C` in (11.16)) fixed,
`x^{γ+1} C = L*/L` gives `ln x = (ln(L*/L) − ln C)/(1 + γ)`, elasticity exactly `1/(1 + γ)`. -/
theorem rauchTrindade_d_fixedZbar {γ C R x : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hx : 0 < x)
    (h : x ^ (γ + 1) * C = R) : Real.log x = (Real.log R - Real.log C) / (1 + γ) := by
  rw [← h, Real.log_mul (Real.rpow_pos_of_pos hx _).ne' hC.ne', Real.log_rpow hx]
  field_simp
  ring

/-- Feenstra, Theorem (d), limit, p. 404: for fixed `1 ≤ R₁ < R₂` the arc elasticity
`(ln x₂ − ln x₁)/(ln R₂ − ln R₁)` of the solutions of (11.16) tends to `0` as `k → 0⁺`
(complete integration of labour markets in the limit). -/
theorem rauchTrindade_d_limit {γ R₁ R₂ : ℝ} (hγ : 0 < γ) {xs₁ xs₂ : ℝ → ℝ}
    (h₁ : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs₁ k) ∧ rauchTrindadeLHS γ k (xs₁ k) = R₁)
    (h₂ : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs₂ k) ∧ rauchTrindadeLHS γ k (xs₂ k) = R₂) :
    Tendsto (fun k => (Real.log (xs₂ k) - Real.log (xs₁ k)) / (Real.log R₂ - Real.log R₁))
      (𝓝[>] 0) (𝓝 0) := by
  have t₁ := ((Real.continuousAt_log one_ne_zero).tendsto).comp (rauchTrindade_b hγ h₁)
  have t₂ := ((Real.continuousAt_log one_ne_zero).tendsto).comp (rauchTrindade_b hγ h₂)
  rw [Real.log_one] at t₁ t₂
  simpa using (t₂.sub t₁).div_const (Real.log R₂ - Real.log R₁)

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 11.1–11.3, 11.5 and 11.6 (Feenstra, Chapter 11, pp. 407–409)

(Problem 11.4 is in `FeenstraMultinationals.MatchingJointVenture`.)

* Problem 11.1 (Brecher and Díaz-Alejandro 1977): at fixed world prices with a tariff `t > 0`
  on the capital-intensive import, national income `I = wL + rK + t[d − y(K + K*)]` falls with
  the capital inflow, `dI/dK* = −t ∂y/∂K < 0`, by the Rybczynski effect of ch. 1
  (`problem_11_1`; the Rybczynski derivative is re-derived locally, as in ch. 1's
  `equation_1_14`, whose module cannot be imported in this build); utility `V(p, I)` with
  `∂V/∂I = 1` falls one for one;
* Problem 11.2: once the country is in autarky, with welfare `ψ(p) + w(p)L + r(p)K`
  (`ψ′ = −d`, Roy), the GDP identity `w′L + r′(K + K*) = y` and autarky `d = y`, welfare has
  derivative `−r′ K* p′`; with `p′ < 0` and `r′ > 0` (Stolper–Samuelson) the rental falls and
  welfare rises (`problem_11_2`, with the instance `problem_11_2_instance`);
* Problem 11.3: welfare decreasing then increasing in the inflow (`problem_11_3`), and at the end
  point the national income at unchanged factor prices equals the original GDP
  (`problem_11_3_endpoint`);
* Problem 11.5: with `F(K, L) = L φ(K/L)` the marginal products are `φ′(k)` and `φ(k) − kφ′(k)`
  (`problem_11_5_marginalProducts`); equal rentals give equal capital–labour ratios
  (`problem_11_5_a`) and equal wages (`problem_11_5_b`); an instance (`problem_11_5_instance`);
* Problem 11.6 (a): one sector, fixed capital: immigration lowers the wage, raises capital income,
  and raises natives' income (the triangle gain) (`problem_11_6_a`); (b) a Ricardian illustration
  (Davis and Weinstein 2002): with complete specialisation and equal Cobb–Douglas spending shares,
  migration to the home country lowers its terms of trade and the welfare of native home workers
  (`problem_11_6_b`, `problem_11_6_b_relSupply`, `problem_11_6_b_marketClearing`,
  `problem_11_6_b_instance`).
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology

/-! ### Problems 11.1–11.3 (Brecher and Díaz-Alejandro 1977) -/

/-- Problem 11.1, p. 408: national income at fixed prices,
`I = wL + rK + t[d − y(K + K*)]`, with `y` the output of the import good as a function of the
capital inflow `K*`. -/
noncomputable def brecherDiazIncome (w r t L K d : ℝ) (y : ℝ → ℝ) (Ks : ℝ) : ℝ :=
  w * L + r * K + t * (d - y Ks)

/-- Problem 11.1, p. 408: at fixed prices (so fixed unit requirements), good 1 labour intensive
and good 2 the capital-intensive import, full employment with labour `L` and capital `K + K*`
near `K*`, the national income `I(K*)` has derivative `−t a1L/|A| < 0`: the capital inflow
raises output of the protected import good (Rybczynski), shrinks imports and tariff revenue, and
lowers welfare (`∂V/∂I = 1`). -/
theorem problem_11_1 {a1L a1K a2L a2K L K w r t d Ks : ℝ} {y1 y2 : ℝ → ℝ}
    (hdet : 0 < a1L * a2K - a2L * a1K) (h1L : 0 < a1L) (ht : 0 < t)
    (hfe : ∀ᶠ s in 𝓝 Ks, a1L * y1 s + a2L * y2 s = L ∧ a1K * y1 s + a2K * y2 s = K + s) :
    HasDerivAt (brecherDiazIncome w r t L K d y2) (-(t * (a1L / (a1L * a2K - a2L * a1K)))) Ks ∧
      -(t * (a1L / (a1L * a2K - a2L * a1K))) < 0 := by
  -- Rybczynski: by Cramer's rule `y2 = (a1L (K + K*) − a1K L)/|A|` near `K*`
  have hy2 : HasDerivAt y2 (a1L / (a1L * a2K - a2L * a1K)) Ks := by
    have h := ((((hasDerivAt_id Ks).const_add K).const_mul a1L).sub_const (a1K * L)).div_const
      (a1L * a2K - a2L * a1K)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    refine hfe.mono fun s hs => ?_
    simp only [id]
    rw [eq_div_iff hdet.ne', ← hs.2, ← hs.1]
    ring
  refine ⟨?_, by
    have : 0 < t * (a1L / (a1L * a2K - a2L * a1K)) := mul_pos ht (div_pos h1L hdet)
    linarith⟩
  have h := ((hasDerivAt_const Ks d).sub hy2).const_mul t |>.const_add (w * L + r * K)
  unfold brecherDiazIncome
  convert h using 1
  ring

/-- Problem 11.2, p. 409: in autarky the relative price `p(K*)` of the capital-intensive good is
endogenous. With welfare `ψ(p) + w(p)L + r(p)K` (quasi-linear, Roy's identity `ψ′ = −d`), the
GDP identity `w′L + r′(K + K*) = y` and autarky `d = y`, welfare has derivative `−r′ K* p′`.
If the inflow lowers `p` (`p′ < 0`) and `r′ > 0` (Stolper–Samuelson), the rental falls (a) and
welfare rises (b). -/
theorem problem_11_2 {p r w ψ d : ℝ → ℝ} {L K Ks p' r' w' y : ℝ}
    (hp : HasDerivAt p p' Ks) (hr : HasDerivAt r r' (p Ks)) (hw : HasDerivAt w w' (p Ks))
    (hψ : HasDerivAt ψ (-d (p Ks)) (p Ks)) (hGDP : w' * L + r' * (K + Ks) = y)
    (haut : d (p Ks) = y) (hp' : p' < 0) (hr' : 0 < r') (hKs : 0 < Ks) :
    HasDerivAt (fun s => r (p s)) (r' * p') Ks ∧ r' * p' < 0 ∧
      HasDerivAt (fun s => ψ (p s) + (w (p s) * L + r (p s) * K)) (-(r' * Ks * p')) Ks ∧
      0 < -(r' * Ks * p') := by
  refine ⟨hr.comp Ks hp, mul_neg_of_pos_of_neg hr' hp', ?_, ?_⟩
  · have h := (hψ.comp Ks hp).add (((hw.comp Ks hp).mul_const L).add
      ((hr.comp Ks hp).mul_const K))
    have : -(r' * Ks * p') = p' * (-y + (w' * L + r' * K)) := by
      rw [← hGDP]; ring
    exact h.congr_deriv (by rw [this, haut]; ring)
  · have : 0 < r' * Ks * (-p') := mul_pos (mul_pos hr' hKs) (by linarith)
    linarith

/-- Problem 11.2, non-vacuity: the hypotheses of `problem_11_2` hold for `p(s) = −s`,
`r(p) = p`, `w = 0`, `ψ(p) = −2p`, `d = 2`, `L = K = K* = 1`. -/
theorem problem_11_2_instance :
    HasDerivAt (fun s : ℝ => -s) (-1) 1 ∧ HasDerivAt (fun q : ℝ => q) 1 ((fun s : ℝ => -s) 1) ∧
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 ((fun s : ℝ => -s) 1) ∧
      HasDerivAt (fun q : ℝ => -2 * q) (-(fun _ : ℝ => (2 : ℝ)) ((fun s : ℝ => -s) 1))
        ((fun s : ℝ => -s) 1) ∧
      (0 : ℝ) * 1 + 1 * (1 + 1) = 2 ∧ (fun _ : ℝ => (2 : ℝ)) ((fun s : ℝ => -s) 1) = 2 ∧
      (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := by
  refine ⟨(hasDerivAt_id 1).neg, hasDerivAt_id _, hasDerivAt_const _ _, ?_, by norm_num,
    rfl, by norm_num, one_pos, one_pos⟩
  have := (hasDerivAt_id ((fun s : ℝ => -s) 1)).const_mul (-2 : ℝ)
  simpa using this

/-- Problem 11.3, p. 409: if welfare is continuous on `[a, c]`, decreasing on `(a, e)` (problem
11.1, inflow at fixed prices) and increasing on `(e, c)` (problem 11.2, autarky), it is
U-shaped with its minimum at the autarky point `e`. -/
theorem problem_11_3 {V : ℝ → ℝ} {a e c : ℝ} (hae : a < e) (hec : e < c)
    (hcont : ContinuousOn V (Icc a c)) (h1 : ∀ s ∈ Ioo a e, deriv V s < 0)
    (h2 : ∀ s ∈ Ioo e c, 0 < deriv V s) :
    StrictAntiOn V (Icc a e) ∧ StrictMonoOn V (Icc e c) ∧ V e < V a ∧ V e < V c := by
  have hA : StrictAntiOn V (Icc a e) :=
    strictAntiOn_of_deriv_neg (convex_Icc a e) (hcont.mono (Icc_subset_Icc le_rfl hec.le))
      (by rw [interior_Icc]; exact h1)
  have hM : StrictMonoOn V (Icc e c) :=
    strictMonoOn_of_deriv_pos (convex_Icc e c) (hcont.mono (Icc_subset_Icc hae.le le_rfl))
      (by rw [interior_Icc]; exact h2)
  exact ⟨hA, hM, hA ⟨le_rfl, hae.le⟩ ⟨hae.le, le_rfl⟩ hae,
    hM ⟨le_rfl, hec.le⟩ ⟨hec.le, le_rfl⟩ hec⟩

/-- Problem 11.3, p. 409, end point: when the full capital flow restores the free-trade factor
prices `(w, r)` (Mundell), national income after paying `r K*` to foreign capital equals the
original free-trade GDP `wL + rK`, so welfare at the end point equals free-trade welfare. -/
theorem problem_11_3_endpoint (w r L K Ks : ℝ) :
    w * L + r * (K + Ks) - r * Ks = w * L + r * K := by ring

/-! ### Problem 11.5 -/

/-- Problem 11.5, p. 409: for `F(K, L) = L φ(K/L)` (CRS) with `L > 0`, the rental is
`∂F/∂K = φ′(K/L)` and the wage is `∂F/∂L = φ(K/L) − (K/L) φ′(K/L)`. -/
theorem problem_11_5_marginalProducts {φ : ℝ → ℝ} {φ' K L : ℝ} (hL : 0 < L)
    (hφ : HasDerivAt φ φ' (K / L)) :
    HasDerivAt (fun K' => L * φ (K' / L)) φ' K ∧
      HasDerivAt (fun L' => L' * φ (K / L')) (φ (K / L) - K / L * φ') L := by
  constructor
  · have h := (hφ.comp K ((hasDerivAt_id K).div_const L)).const_mul L
    exact h.congr_deriv (by field_simp)
  · have hq := (hasDerivAt_const L K).div (hasDerivAt_id L) hL.ne'
    have h := (hasDerivAt_id L).mul (hφ.comp L hq)
    exact h.congr_deriv (by simp only [id, Function.comp_apply]; field_simp; ring)

/-- Problem 11.5 (a), p. 409: with identical technologies whose marginal product of capital
`φ′` is strictly decreasing in `k = K/L`, equal rentals imply equal capital–labour (so equal
labour–capital) ratios. -/
theorem problem_11_5_a {φ' : ℝ → ℝ} (hφ' : StrictAntiOn φ' (Ioi 0)) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hr : φ' k₁ = φ' k₂) : k₁ = k₂ :=
  hφ'.injOn hk₁ hk₂ hr

/-- Problem 11.5 (b), p. 409: therefore wages `φ(k) − kφ′(k)` are equal across countries. -/
theorem problem_11_5_b {φ φ' : ℝ → ℝ} (hφ' : StrictAntiOn φ' (Ioi 0)) {k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hr : φ' k₁ = φ' k₂) :
    φ k₁ - k₁ * φ' k₁ = φ k₂ - k₂ * φ' k₂ := by
  rw [problem_11_5_a hφ' hk₁ hk₂ hr]

/-- Problem 11.5, instance: Cobb–Douglas `φ(k) = k^a`, `0 < a < 1`, has strictly decreasing
marginal product `a k^{a−1}`. -/
theorem problem_11_5_instance {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (fun k : ℝ => a * k ^ (a - 1)) (Ioi 0) ∧
      ∀ k > 0, HasDerivAt (fun k : ℝ => k ^ a) (a * k ^ (a - 1)) k := by
  refine ⟨fun x hx y _ hxy => ?_, fun k hk => Real.hasDerivAt_rpow_const (Or.inl hk.ne')⟩
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) ha

/-! ### Problem 11.6 -/

/-- Problem 11.6 (a), p. 409: one sector, fixed capital, output price one, output `f(N)` with
strictly decreasing marginal product `f′`. Immigration of `M > 0` workers into a labour force
`L > 0` lowers the wage `f′`, raises capital income `f(N) − N f′(N)`, and raises natives' income
(GDP net of the migrants' wages) by the triangle `f(L+M) − f(L) − f′(L+M) M > 0`. -/
theorem problem_11_6_a {f f' : ℝ → ℝ} (hd : ∀ N > 0, HasDerivAt f (f' N) N)
    (hanti : StrictAntiOn f' (Ioi 0)) {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    f' (L + M) < f' L ∧ f L - L * f' L < f (L + M) - (L + M) * f' (L + M) ∧
      f L < f (L + M) - f' (L + M) * M := by
  have hLM : L < L + M := by linarith
  have hw : f' (L + M) < f' L := hanti hL (show (0 : ℝ) < L + M by linarith) hLM
  have hcont : ContinuousOn f (Icc L (L + M)) := fun x hx =>
    (hd x (lt_of_lt_of_le hL hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' hLM hcont
    (fun x hx => hd x (lt_trans hL hx.1))
  have hc' : f' (L + M) < f' c := hanti (lt_trans hL hc.1) (show (0 : ℝ) < L + M by linarith) hc.2
  rw [show L + M - L = M by ring, eq_div_iff hM.ne'] at hfc
  have htri : f L < f (L + M) - f' (L + M) * M := by nlinarith
  refine ⟨hw, ?_, htri⟩
  nlinarith

/-- Problem 11.6 (b): the relative price `p = p₁/p₂` of the home good when home (labour
`L + M`) specialises in good 1 and foreign (labour `L* − M`) in good 2, with equal Cobb–Douglas
spending shares (`p₁Y₁ = p₂Y₂`). -/
noncomputable def problemF2MigrationRelPrice (a₁ a₂' L Ls M : ℝ) : ℝ :=
  ((Ls - M) / a₂') / ((L + M) / a₁)

/-- Problem 11.6 (b): welfare of a native home worker with wage `w` (good 2 the numeraire) and
equal Cobb–Douglas shares, `w/(2√p)`, at the Ricardian wage `max(p/a₁, 1/a₂)` of ch. 1. -/
noncomputable def problemF2NativeWelfare (a₁ a₂ p : ℝ) : ℝ :=
  Feenstra.TwoSectorModels.ricardoWage a₁ a₂ p / (2 * Real.sqrt p)

/-- Problem 11.6 (b): with equal Cobb–Douglas spending shares, demand for good 1 equals supply,
`(p₁Y₁ + p₂Y₂)/(2p₁) = Y₁`, exactly when `p₁Y₁ = p₂Y₂`. -/
theorem problem_11_6_b_marketClearing {p₁ p₂ Y₁ Y₂ : ℝ} (hp₁ : 0 < p₁) :
    (p₁ * Y₁ + p₂ * Y₂) / (2 * p₁) = Y₁ ↔ p₁ * Y₁ = p₂ * Y₂ := by
  rw [div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Problem 11.6 (b): between the autarky prices, the ch. 1 world relative supply at the price
`p(M)` is the single value `((L+M)/a₁)/((L*−M)/a₂*) = 1/p(M)`, equal to the Cobb–Douglas
relative demand `p₂/p₁`. -/
theorem problem_11_6_b_relSupply {a₁ a₂ a₁' a₂' L Ls M : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₂' : 0 < a₂') (hLM : 0 < L + M) (hLsM : 0 < Ls - M)
    (hp : a₁ / a₂ < problemF2MigrationRelPrice a₁ a₂' L Ls M)
    (hp' : problemF2MigrationRelPrice a₁ a₂' L Ls M < a₁' / a₂') :
    Feenstra.TwoSectorModels.ricardoWorldRelSupply a₁ a₂ (L + M) a₁' a₂' (Ls - M)
        (problemF2MigrationRelPrice a₁ a₂' L Ls M) =
      {1 / problemF2MigrationRelPrice a₁ a₂' L Ls M} := by
  rw [Feenstra.TwoSectorModels.ricardo_relSupply_between ha₁ ha₂ hLM ha₂' hLsM hp hp']
  unfold problemF2MigrationRelPrice
  rw [one_div_div]

/-- Problem 11.6 (b), p. 409 (Davis and Weinstein 2002): while home stays specialised in good 1
(`p(M) ≥ a₁/a₂`) for migrations `M ∈ [0, M̄]`, `M̄ < L*`, labour flowing from foreign to home
lowers the home terms of trade `p(M)` and strictly lowers the welfare of native home workers. -/
theorem problem_11_6_b {a₁ a₂ a₂' L Ls Mbar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₂' : 0 < a₂')
    (hL : 0 < L)
    (hMbar : Mbar < Ls)
    (hspec : ∀ M ∈ Icc 0 Mbar, a₁ / a₂ ≤ problemF2MigrationRelPrice a₁ a₂' L Ls M) :
    StrictAntiOn (problemF2MigrationRelPrice a₁ a₂' L Ls) (Icc 0 Mbar) ∧
      StrictAntiOn
        (fun M => problemF2NativeWelfare a₁ a₂ (problemF2MigrationRelPrice a₁ a₂' L Ls M))
        (Icc 0 Mbar) := by
  have hpos : ∀ M ∈ Icc 0 Mbar, 0 < problemF2MigrationRelPrice a₁ a₂' L Ls M := fun M hM => by
    unfold problemF2MigrationRelPrice
    have : 0 < Ls - M := by linarith [hM.2]
    have : 0 < L + M := by linarith [hM.1]
    positivity
  have hanti : StrictAntiOn (problemF2MigrationRelPrice a₁ a₂' L Ls) (Icc 0 Mbar) := by
    intro x hx y hy hxy
    unfold problemF2MigrationRelPrice
    have h1 : 0 < Ls - y := by linarith [hy.2]
    have h2 : 0 < L + x := by linarith [hx.1]
    have h3 : 0 < L + y := by linarith [hy.1]
    have h4 : 0 < Ls - x := by linarith [hx.2]
    rw [div_lt_div_iff₀ (div_pos h3 ha₁) (div_pos h2 ha₁)]
    have : (Ls - y) / a₂' * ((L + x) / a₁) < (Ls - x) / a₂' * ((L + y) / a₁) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith
    exact this
  refine ⟨hanti, fun x hx y hy hxy => ?_⟩
  have hW : ∀ M ∈ Icc 0 Mbar,
      problemF2NativeWelfare a₁ a₂ (problemF2MigrationRelPrice a₁ a₂' L Ls M) =
        Real.sqrt (problemF2MigrationRelPrice a₁ a₂' L Ls M) / (2 * a₁) := by
    intro M hM
    have hp := hpos M hM
    unfold problemF2NativeWelfare Feenstra.TwoSectorModels.ricardoWage
    have hle : 1 / a₂ ≤ problemF2MigrationRelPrice a₁ a₂' L Ls M / a₁ :=
      calc 1 / a₂ = (a₁ / a₂) / a₁ := by field_simp
        _ ≤ problemF2MigrationRelPrice a₁ a₂' L Ls M / a₁ :=
          div_le_div_of_nonneg_right (hspec M hM) ha₁.le
    rw [max_eq_left hle]
    have hs : 0 < Real.sqrt (problemF2MigrationRelPrice a₁ a₂' L Ls M) := Real.sqrt_pos.2 hp
    have hsq := Real.mul_self_sqrt hp.le
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(2 * a₁)) * hsq
  dsimp only
  rw [hW x hx, hW y hy]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (hpos y hy).le (hanti hx hy hxy))
    (by positivity)

/-- Problem 11.6 (b), non-vacuity: with `a₁ = a₂ = a₂* = 1`, `L = 1`, `L* = 3`, home stays
specialised in good 1 for migrations `M ∈ [0, 1]` (`p(M) = (3 − M)/(1 + M) ≥ 1`). -/
theorem problem_11_6_b_instance :
    ∀ M ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 1 ≤ problemF2MigrationRelPrice 1 1 1 3 M := by
  intro M hM
  unfold problemF2MigrationRelPrice
  rw [div_one, div_one, div_one, le_div_iff₀ (by linarith [hM.1])]
  linarith [hM.2]

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Rauch and Trindade (2003): the elasticity of relative wages, solved from (11.16)

`rauchTrindade_d_deriv` bounds the derivative of `ln(w/w*)` in `ln(L*/L)` assuming that it exists.
Here the derivative is proved to exist, and computed, from the equilibrium condition (11.16) alone.

* The left side of (11.16) has elasticity
  `E(x) = γ + 1 + γ u (1 + u/(1 + H))/(u + 2k - 1) > γ + 1` in `x = w/w*` at every point of its
  domain, where `u = x^{-γ}` (`rauchTrindadeLHS_log_hasDerivAt`, `rauchTrindadeLHSElasticity_gt`).
* Theorem (d), derivative form: every solution `x(R)` of (11.16) is differentiable, with
  `d ln x/d ln R = 1/E(x) ∈ (0, 1/(1 + γ))` (`rauchTrindade_d_deriv_solved`). At the corner
  `R = L*/L = 1` the model is defined only for `R ≥ 1`, and the derivative is one-sided; it equals
  `1/(γ + 1 + γ/k)` (`rauchTrindadeElasticity_one`). Existence of the solution path:
  `rauchTrindade_d_deriv_solved_exists`. For equilibria `(w, w*)`:
  `rauchTrindade_d_equilibrium_solved`.
* The elasticity is strictly increasing in `k` (`rauchTrindade_d_elasticity_strictMono_k`) and
  tends to `0` as `k → 0` (`rauchTrindade_d_elasticity_limit`, with the bound
  `rauchTrindadeElasticity_le`).
* A worked instance: `rauchTrindade_d_deriv_solved_instance`.
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology

/-- The elasticity `E(x)` of the left side of (11.16) in `x = w/w*`, with `u = x^{-γ}`:
`E = γ + 1 + γ u (1 + u/(1 + H(u)))/(u + 2k - 1)`. -/
noncomputable def rauchTrindadeLHSElasticity (γ k x : ℝ) : ℝ :=
  γ + 1 + γ * x ^ (-γ) * (1 + x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ)))) /
    (x ^ (-γ) + 2 * k - 1)

/-- The elasticity of the relative wage `w/w*` in the relative endowment `L*/L`, at the relative
wage `x`: the reciprocal of `rauchTrindadeLHSElasticity`. -/
noncomputable def rauchTrindadeElasticity (γ k x : ℝ) : ℝ := (rauchTrindadeLHSElasticity γ k x)⁻¹

/-- The left side of (11.16) is more than unit elastic: `E(x) > γ + 1` on the domain. -/
theorem rauchTrindadeLHSElasticity_gt {γ k x : ℝ} (hγ : 0 < γ) (h : rauchTrindadeDomain γ k x) :
    γ + 1 < rauchTrindadeLHSElasticity γ k x := by
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ h
  have hH := rauchTrindadeH_nonneg hu0 hu1 h.2
  have hm := h.2
  unfold rauchTrindadeLHSElasticity
  have : 0 < γ * x ^ (-γ) * (1 + x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ)))) /
    (x ^ (-γ) + 2 * k - 1) := by positivity
  linarith

/-- The derivative of `H(u) = (1 - u)(3 + u)/(2(u + 2k - 1))`:
`H'(u) = -(1 + u + H(u))/(u + 2k - 1)`. -/
theorem rauchTrindadeH_hasDerivAt {k u : ℝ} (hD : u + 2 * k - 1 ≠ 0) :
    HasDerivAt (rauchTrindadeH k) (-(1 + u + rauchTrindadeH k u) / (u + 2 * k - 1)) u := by
  have hN : HasDerivAt (fun v : ℝ => (1 - v) * (3 + v)) (-1 * (3 + u) + (1 - u) * 1) u :=
    ((hasDerivAt_id u).const_sub 1).mul ((hasDerivAt_id u).const_add 3)
  have hM : HasDerivAt (fun v : ℝ => 2 * (v + 2 * k - 1)) (2 * 1) u :=
    (((hasDerivAt_id u).add_const (2 * k)).sub_const 1).const_mul 2
  have h := hN.div hM (mul_ne_zero two_ne_zero hD)
  refine h.congr_deriv ?_
  unfold rauchTrindadeH
  field_simp
  ring

/-- Feenstra, (11.16), p. 404: on the domain, `ln LHS` is differentiable in `ln x` with derivative
`E(x)`. The derivative is two-sided, also at the corner `x = 1`. -/
theorem rauchTrindadeLHS_log_hasDerivAt {γ k x : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (h : rauchTrindadeDomain γ k x) :
    HasDerivAt (fun y => Real.log (rauchTrindadeLHS γ k (Real.exp y)))
      (rauchTrindadeLHSElasticity γ k x) (Real.log x) := by
  have hx := rauchTrindadeDomain_pos h
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ h
  have hH := rauchTrindadeH_nonneg hu0 hu1 h.2
  have hm := h.2
  have hexp : ∀ y : ℝ, Real.exp y ^ (-γ) = Real.exp (-γ * y) := fun y => by
    rw [← Real.exp_mul, mul_comm]
  have hux : Real.exp (-γ * Real.log x) = x ^ (-γ) := by rw [← hexp, Real.exp_log hx]
  have hu : HasDerivAt (fun y : ℝ => Real.exp (-γ * y)) (x ^ (-γ) * (-γ)) (Real.log x) := by
    have := ((hasDerivAt_id (Real.log x)).const_mul (-γ)).exp
    rw [id, hux] at this
    simpa using this
  have hHd : HasDerivAt (fun y : ℝ => 1 + rauchTrindadeH k (Real.exp (-γ * y)))
      (-(1 + x ^ (-γ) + rauchTrindadeH k (x ^ (-γ))) / (x ^ (-γ) + 2 * k - 1) *
        (x ^ (-γ) * (-γ))) (Real.log x) := by
    have h1 : HasDerivAt (rauchTrindadeH k)
        (-(1 + x ^ (-γ) + rauchTrindadeH k (x ^ (-γ))) / (x ^ (-γ) + 2 * k - 1))
        (Real.exp (-γ * Real.log x)) := by
      rw [hux]; exact rauchTrindadeH_hasDerivAt hm.ne'
    exact (h1.comp (Real.log x) hu).const_add 1
  have hne : 1 + rauchTrindadeH k (Real.exp (-γ * Real.log x)) ≠ 0 := by rw [hux]; positivity
  have hsum := ((hasDerivAt_id (Real.log x)).const_mul (γ + 1)).add (hHd.log hne)
  have hev1 : ∀ᶠ y in 𝓝 (Real.log x), 0 < Real.exp (-γ * y) + 2 * k - 1 := by
    refine ((hu.continuousAt.add_const (2 * k)).sub_const 1).eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hux]; exact hm
  have hev2 : ∀ᶠ y in 𝓝 (Real.log x), 0 < 1 + rauchTrindadeH k (Real.exp (-γ * y)) := by
    refine hHd.continuousAt.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hux]; positivity
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev1, hev2] with y h1 h2
    rw [rauchTrindadeLHS_eq hk.ne' (by rw [hexp]; exact h1.ne'), hexp,
      Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos y) _).ne' h2.ne',
      Real.log_rpow (Real.exp_pos y), Real.log_exp]
    rfl
  · rw [hux]
    unfold rauchTrindadeLHSElasticity
    have : 1 + rauchTrindadeH k (x ^ (-γ)) ≠ 0 := by positivity
    have := hm.ne'
    field_simp
    ring

/-- Feenstra, Theorem (Rauch and Trindade 2003) (d), p. 404, derivative form with the derivative
proved to exist: if `xs(R)` solves (11.16) for every `R ≥ 1`, then for every `s₀ ≥ 0` the function
`s ↦ ln xs(e^s)` has at `s₀`, along `s ≥ 0`, the derivative `ε = 1/E(xs(e^{s₀}))`, and
`0 < ε < 1/(1 + γ)`. For `s₀ > 0` this is an ordinary two-sided derivative; at `s₀ = 0` (`L* = L`)
it is one-sided, since the model has `L* ≥ L`. Neither continuity nor differentiability of `xs` is
assumed. -/
theorem rauchTrindade_d_deriv_solved {γ k s₀ : ℝ} (hγ : 0 < γ) (hk : 0 < k) {xs : ℝ → ℝ}
    (hxs : ∀ R, 1 ≤ R → rauchTrindadeDomain γ k (xs R) ∧ rauchTrindadeLHS γ k (xs R) = R)
    (hs₀ : 0 ≤ s₀) :
    HasDerivWithinAt (fun s => Real.log (xs (Real.exp s)))
        (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) (Ici 0) s₀ ∧
      (0 < s₀ → HasDerivAt (fun s => Real.log (xs (Real.exp s)))
        (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) s₀) ∧
      0 < rauchTrindadeElasticity γ k (xs (Real.exp s₀)) ∧
      rauchTrindadeElasticity γ k (xs (Real.exp s₀)) < 1 / (1 + γ) := by
  have hR : ∀ s, 0 ≤ s → 1 ≤ Real.exp s := fun s hs => Real.one_le_exp hs
  have hdom := (hxs _ (hR s₀ hs₀)).1
  have hE := rauchTrindadeLHSElasticity_gt hγ hdom
  have hE0 : 0 < rauchTrindadeLHSElasticity γ k (xs (Real.exp s₀)) := by linarith
  -- continuity from the arc bound of part (d)
  have hlip : ∀ s ∈ Ici (0 : ℝ),
      dist (Real.log (xs (Real.exp s))) (Real.log (xs (Real.exp s₀))) ≤
        1 / (1 + γ) * dist s s₀ := by
    intro s hs
    have key : ∀ a b, 0 ≤ a → a ≤ b →
        |Real.log (xs (Real.exp b)) - Real.log (xs (Real.exp a))| ≤ 1 / (1 + γ) * |b - a| := by
      intro a b ha hab
      obtain ⟨d1, d2⟩ := rauchTrindade_d hγ hk (Real.exp_le_exp.2 hab) (hxs _ (hR a ha))
        (hxs _ (hR b (ha.trans hab)))
      rw [Real.log_exp, Real.log_exp] at d2
      rw [abs_of_nonneg d1, abs_of_nonneg (sub_nonneg.2 hab)]
      calc _ ≤ (b - a) / (1 + γ) := d2
        _ = 1 / (1 + γ) * (b - a) := by ring
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s₀ s with h | h
    · exact key s₀ s hs₀ h
    · rw [abs_sub_comm, abs_sub_comm s]
      exact key s s₀ hs h
  have hcont : ContinuousWithinAt (fun s => Real.log (xs (Real.exp s))) (Ici 0) s₀ := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) (eventually_mem_nhdsWithin.mono hlip) ?_)
    have : Tendsto (fun s : ℝ => 1 / (1 + γ) * dist s s₀) (𝓝 s₀) (𝓝 (1 / (1 + γ) * 0)) :=
      ((tendsto_iff_dist_tendsto_zero.1 tendsto_id)).const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinv : ∀ s ∈ Ici (0 : ℝ),
      Real.log (rauchTrindadeLHS γ k (Real.exp (Real.log (xs (Real.exp s))))) = s := by
    intro s hs
    obtain ⟨h1, h2⟩ := hxs _ (hR s hs)
    rw [Real.exp_log (rauchTrindadeDomain_pos h1), h2, Real.log_exp]
  have hφ := rauchTrindadeLHS_log_hasDerivAt hγ hk hdom
  have hW : HasDerivWithinAt (fun s => Real.log (xs (Real.exp s)))
      (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) (Ici 0) s₀ := by
    have h := HasFDerivWithinAt.of_local_left_inverse (s := Ici (0 : ℝ)) (t := univ) (a := s₀)
      (f := fun y => Real.log (rauchTrindadeLHS γ k (Real.exp y)))
      (g := fun s => Real.log (xs (Real.exp s)))
      (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hE0.ne'))
      (by rw [nhdsWithin_univ]; exact hcont) hφ.hasFDerivAt.hasFDerivWithinAt hs₀
      (eventually_mem_nhdsWithin.mono hinv)
    refine h.hasDerivWithinAt.congr_deriv ?_
    simp [rauchTrindadeElasticity]
  refine ⟨hW, fun h0 => hW.hasDerivAt (Ici_mem_nhds h0), inv_pos.2 hE0, ?_⟩
  rw [rauchTrindadeElasticity, one_div]
  exact inv_strictAnti₀ (by linarith) (by linarith)

/-- Feenstra, Theorem (a) and (d), p. 404, existence form: (11.16) has a solution path `xs(R)`,
`R = L*/L ≥ 1`, unique by `rauchTrindade_a_ratio`, and `ln xs` is differentiable in `ln R` with
derivative in `(0, 1/(1 + γ))` at every `R ≥ 1` (one-sided at `R = 1`). -/
theorem rauchTrindade_d_deriv_solved_exists {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    ∃ xs : ℝ → ℝ,
      (∀ R, 1 ≤ R → rauchTrindadeDomain γ k (xs R) ∧ rauchTrindadeLHS γ k (xs R) = R) ∧
      ∀ s₀, 0 ≤ s₀ → HasDerivWithinAt (fun s => Real.log (xs (Real.exp s)))
          (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) (Ici 0) s₀ ∧
        0 < rauchTrindadeElasticity γ k (xs (Real.exp s₀)) ∧
        rauchTrindadeElasticity γ k (xs (Real.exp s₀)) < 1 / (1 + γ) := by
  have hex : ∀ R, ∃ x, 1 ≤ R → rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = R := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨x, hx, -⟩ := rauchTrindade_a_ratio hγ hk hR
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose xs hxs using hex
  refine ⟨xs, hxs, fun s₀ hs₀ => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := rauchTrindade_d_deriv_solved hγ hk hxs hs₀
  exact ⟨h1, h3, h4⟩

/-- Feenstra, Theorem (d), p. 404, for the equilibrium wages: let `(w(s), w*(s))` be equilibria of
(11.14)–(11.15) at endowments with `ln(L*(s)/L(s)) = s`, for `s ≥ 0`. Then `ln(w/w*)` is
differentiable in `s` along `s ≥ 0`, with derivative in `(0, 1/(1 + γ))`. -/
theorem rauchTrindade_d_equilibrium_solved {b γ k s₀ : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    {L Ls w ws : ℝ → ℝ} (hL : ∀ s, 0 ≤ s → 0 < L s) (hLs : ∀ s, 0 ≤ s → Ls s = L s * Real.exp s)
    (heq : ∀ s, 0 ≤ s → rauchTrindadeEquilibrium b γ k (L s) (Ls s) (w s) (ws s))
    (hs₀ : 0 ≤ s₀) :
    ∃ ε, HasDerivWithinAt (fun s => Real.log (w s / ws s)) ε (Ici 0) s₀ ∧
      0 < ε ∧ ε < 1 / (1 + γ) := by
  have hxs : ∀ R, 1 ≤ R → rauchTrindadeDomain γ k (w (Real.log R) / ws (Real.log R)) ∧
      rauchTrindadeLHS γ k (w (Real.log R) / ws (Real.log R)) = R := by
    intro R hR
    have h0 : 0 ≤ Real.log R := Real.log_nonneg hR
    refine ⟨(heq _ h0).2.2.1, ?_⟩
    rw [equation_11_16 hk (hL _ h0) (heq _ h0), hLs _ h0, Real.exp_log (by linarith)]
    field_simp [(hL _ h0).ne']
  obtain ⟨h1, -, h3, h4⟩ := rauchTrindade_d_deriv_solved hγ hk hxs hs₀
  refine ⟨_, ?_, h3, h4⟩
  simpa only [Real.log_exp] using h1

/-! ### The elasticity as a function of `k` -/

/-- At `L* = L` (so `w = w*`) the elasticity of the relative wage is `1/(γ + 1 + γ/k)`. -/
theorem rauchTrindadeElasticity_one {γ k : ℝ} (hk : 0 < k) :
    rauchTrindadeElasticity γ k 1 = 1 / (γ + 1 + γ / k) := by
  unfold rauchTrindadeElasticity rauchTrindadeLHSElasticity rauchTrindadeH
  have h1 : 1 + 2 * k - 1 = 2 * k := by ring
  have h2 : γ * 1 * (1 + 1) / (2 * k) = γ / k := by field_simp; ring
  rw [Real.one_rpow, h1, sub_self, zero_mul, zero_div, add_zero, div_one, h2, one_div]

/-- On the solutions of (11.16) at `L*/L = R`, the elasticity `E(x)` of the left side depends on `k`
only through `x`: with `v = x^{-(γ+1)}`, it equals
`γ + 1 + 2γ (R v - 1 + x^{-γ} - x/R)/((1 - x^{-γ})(3 + x^{-γ}))`, for `x > 1`. -/
theorem rauchTrindadeLHSElasticity_eq {γ k R x : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hx1 : 1 < x)
    (h : rauchTrindadeDomain γ k x) (hR : rauchTrindadeLHS γ k x = R) :
    rauchTrindadeLHSElasticity γ k x = γ + 1 + 2 * γ * x ^ (-γ) *
      (R * x ^ (-(γ + 1)) - 1 + x ^ (-γ) - x / R) / ((1 - x ^ (-γ)) * (3 + x ^ (-γ))) := by
  have hx := rauchTrindadeDomain_pos h
  have hu0 := (rauchTrindadeDomain_u hγ h).1
  have hu1 := rauchTrindade_u_lt_one hγ hx1
  have hm := h.2
  have hH := rauchTrindadeH_pos hu0 hu1 hm
  rw [rauchTrindadeLHS_eq_of_domain hk h] at hR
  have hX : 0 < x ^ (γ + 1) := Real.rpow_pos_of_pos hx _
  have hXu := rauchTrindade_X_mul_u (γ := γ) hx
  have hHdef : rauchTrindadeH k (x ^ (-γ)) * (2 * (x ^ (-γ) + 2 * k - 1)) =
      (1 - x ^ (-γ)) * (3 + x ^ (-γ)) := by
    unfold rauchTrindadeH
    field_simp
  have hv : R * x ^ (-(γ + 1)) = 1 + rauchTrindadeH k (x ^ (-γ)) := by
    rw [Real.rpow_neg hx.le, ← hR]
    field_simp
  have hxR : x / R = x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ))) := by
    rw [← hR, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(1 + rauchTrindadeH k (x ^ (-γ))) * hXu
  unfold rauchTrindadeLHSElasticity
  rw [hv, hxR, ← hHdef]
  generalize rauchTrindadeH k (x ^ (-γ)) = H at hH
  generalize x ^ (-γ) = u at *
  have := hm.ne'
  field_simp
  ring

/-- Feenstra, Theorem (Rauch and Trindade 2003) (d), p. 404: the elasticity of `w/w*` in `L*/L` is
strictly increasing in `k`. For `k₁ < k₂` and solutions `x₁`, `x₂` of (11.16) at the same
`L*/L = R ≥ 1`, the elasticity at `(k₁, x₁)` is smaller than at `(k₂, x₂)`. By
`rauchTrindade_d_deriv_solved` these are the derivatives `d ln(w/w*)/d ln(L*/L)`. -/
theorem rauchTrindade_d_elasticity_strictMono_k {γ k₁ k₂ R x₁ x₂ : ℝ} (hγ : 0 < γ) (hk₁ : 0 < k₁)
    (hk : k₁ < k₂) (hR : 1 ≤ R)
    (h₁ : rauchTrindadeDomain γ k₁ x₁ ∧ rauchTrindadeLHS γ k₁ x₁ = R)
    (h₂ : rauchTrindadeDomain γ k₂ x₂ ∧ rauchTrindadeLHS γ k₂ x₂ = R) :
    rauchTrindadeElasticity γ k₁ x₁ < rauchTrindadeElasticity γ k₂ x₂ := by
  have hk₂ : 0 < k₂ := hk₁.trans hk
  unfold rauchTrindadeElasticity
  refine inv_strictAnti₀ (by linarith [rauchTrindadeLHSElasticity_gt hγ h₂.1]) ?_
  rcases hR.eq_or_lt with rfl | hR1
  · -- at `R = 1` both solutions are `x = 1`
    have hone : ∀ {k x}, 0 < k → rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = 1 →
        x = 1 := by
      intro k x hk0 hx
      refine (rauchTrindadeLHS_strictMonoOn hγ hk0).injOn hx.1 ⟨le_rfl, ?_⟩
        (hx.2.trans (rauchTrindadeLHS_one γ k).symm)
      rw [Real.one_rpow]; linarith
    rw [hone hk₁ h₁, hone hk₂ h₂]
    have e : ∀ k, 0 < k → rauchTrindadeLHSElasticity γ k 1 = γ + 1 + γ / k := by
      intro k hk0
      have := rauchTrindadeElasticity_one (γ := γ) hk0
      rwa [rauchTrindadeElasticity, one_div, inv_inj] at this
    rw [e _ hk₁, e _ hk₂]
    have := div_lt_div_of_pos_left hγ hk₁ hk
    linarith
  · have hx : x₁ < x₂ := rauchTrindade_c_ratio hγ hk₁ hk hR1 h₁ h₂
    have h1 : 1 < x₁ := by
      refine lt_of_le_of_ne h₁.1.1 fun h => ?_
      rw [← h, rauchTrindadeLHS_one] at h₁
      linarith [h₁.2]
    have h2 : 1 < x₂ := h1.trans hx
    rw [rauchTrindadeLHSElasticity_eq hγ hk₁ h1 h₁.1 h₁.2,
      rauchTrindadeLHSElasticity_eq hγ hk₂ h2 h₂.1 h₂.2]
    have hu := rauchTrindade_u_strictAnti hγ (by linarith) hx
    have hv : x₂ ^ (-(γ + 1)) < x₁ ^ (-(γ + 1)) :=
      rauchTrindade_u_strictAnti (by linarith) (by linarith) hx
    have hu1 := rauchTrindade_u_lt_one hγ h1
    have hu2 : 0 < x₂ ^ (-γ) := Real.rpow_pos_of_pos (by linarith) _
    have hR0 : 0 < R := by linarith
    have hxR : x₁ / R < x₂ / R := div_lt_div_of_pos_right hx hR0
    have hRv : R * x₂ ^ (-(γ + 1)) < R * x₁ ^ (-(γ + 1)) := mul_lt_mul_of_pos_left hv hR0
    -- the bracket is positive at `x₂`, since the elasticity exceeds `γ + 1`
    have hB2 : 0 < R * x₂ ^ (-(γ + 1)) - 1 + x₂ ^ (-γ) - x₂ / R := by
      have h := rauchTrindadeLHSElasticity_gt hγ h₂.1
      rw [rauchTrindadeLHSElasticity_eq hγ hk₂ h2 h₂.1 h₂.2] at h
      have hden : 0 < (1 - x₂ ^ (-γ)) * (3 + x₂ ^ (-γ)) := mul_pos (by linarith) (by linarith)
      have h' := (lt_div_iff₀ hden).1 (show 0 < 2 * γ * x₂ ^ (-γ) *
        (R * x₂ ^ (-(γ + 1)) - 1 + x₂ ^ (-γ) - x₂ / R) /
          ((1 - x₂ ^ (-γ)) * (3 + x₂ ^ (-γ))) by linarith)
      rw [zero_mul] at h'
      exact pos_of_mul_pos_right h' (by positivity)
    generalize x₁ ^ (-γ) = u₁ at *
    generalize x₂ ^ (-γ) = u₂ at *
    have hnum : 2 * γ * u₂ * (R * x₂ ^ (-(γ + 1)) - 1 + u₂ - x₂ / R) <
        2 * γ * u₁ * (R * x₁ ^ (-(γ + 1)) - 1 + u₁ - x₁ / R) :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left hu (by positivity)) (by linarith) (by positivity) hB2.le
    have hden1 : 0 < (1 - u₁) * (3 + u₁) := mul_pos (by linarith) (by linarith)
    have hden : (1 - u₁) * (3 + u₁) < (1 - u₂) * (3 + u₂) := by nlinarith
    have := div_lt_div₀ hnum hden.le (by linarith [mul_pos (mul_pos (mul_pos two_pos hγ) hu2) hB2])
      hden1
    linarith

/-- For `k < 1/2`, the elasticity of `w/w*` in `L*/L` at a solution of (11.16) with `L*/L = R` is
at most `2kR/(γ(1 - 2k))`. -/
theorem rauchTrindadeElasticity_le {γ k R x : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hk2 : k < 1 / 2)
    (h : rauchTrindadeDomain γ k x) (hR : rauchTrindadeLHS γ k x = R) :
    rauchTrindadeElasticity γ k x ≤ 2 * k * R / (γ * (1 - 2 * k)) := by
  have hx := rauchTrindadeDomain_pos h
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ h
  have hm := h.2
  have hH := rauchTrindadeH_nonneg hu0 hu1 hm
  have hR1 : 1 ≤ R := by
    rw [← hR, rauchTrindadeLHS_eq_of_domain hk h]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h.1 (by linarith)) (by linarith)
  have hc : 0 < 1 - 2 * k := by linarith
  have hlow : γ * (1 - 2 * k) / (2 * k * R) ≤ rauchTrindadeLHSElasticity γ k x := by
    have h1 : γ * (1 - 2 * k) / (2 * k * R) ≤ γ * (1 - 2 * k) / (2 * k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : γ * (1 - 2 * k) / (2 * k) ≤ γ * x ^ (-γ) *
        (1 + x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ)))) / (x ^ (-γ) + 2 * k - 1) := by
      refine div_le_div₀ (by positivity) ?_ hm (by linarith)
      have h3 : γ * (1 - 2 * k) ≤ γ * x ^ (-γ) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
      have h4 : 0 ≤ x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ))) := by positivity
      nlinarith [mul_nonneg (mul_pos hγ hu0).le h4]
    unfold rauchTrindadeLHSElasticity
    linarith
  unfold rauchTrindadeElasticity
  rw [← inv_div]
  exact inv_anti₀ (by positivity) hlow

/-- Feenstra, Theorem (d), limit, p. 404, derivative form: for fixed `L*/L = R` the elasticity of
`w/w*` in `L*/L` tends to `0` as `k → 0⁺` along the solutions of (11.16). -/
theorem rauchTrindade_d_elasticity_limit {γ R : ℝ} (hγ : 0 < γ) {xs : ℝ → ℝ}
    (hxs : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs k) ∧ rauchTrindadeLHS γ k (xs k) = R) :
    Tendsto (fun k => rauchTrindadeElasticity γ k (xs k)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun k : ℝ => 2 * k * R / (γ * (1 - 2 * k))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ => 2 * k * R / (γ * (1 - 2 * k))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hγ.ne')
    have := hc.tendsto
    simp only [mul_zero, zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ k < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk using hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hxs] with k hk
    exact inv_nonneg.2 (by linarith [rauchTrindadeLHSElasticity_gt hγ hk.1])
  · filter_upwards [hxs, hsmall] with k hk hk'
    exact rauchTrindadeElasticity_le hγ hk'.1 hk'.2 hk.1 hk.2

/-- Non-vacuity of the solved theorem, at the corner: with `γ = 1`, `k = 1` the relative wage
solving (11.16) exists for all `L*/L ≥ 1`, and at `L* = L` its one-sided elasticity is
`1/3 < 1/2`. -/
theorem rauchTrindade_d_deriv_solved_instance :
    ∃ xs : ℝ → ℝ, (∀ R, 1 ≤ R → rauchTrindadeDomain 1 1 (xs R) ∧
        rauchTrindadeLHS 1 1 (xs R) = R) ∧
      HasDerivWithinAt (fun s => Real.log (xs (Real.exp s))) (1 / 3) (Ici 0) 0 := by
  obtain ⟨xs, hxs, hd⟩ := rauchTrindade_d_deriv_solved_exists one_pos one_pos
  refine ⟨xs, hxs, ((hd 0 le_rfl).1).congr_deriv ?_⟩
  have h1 := hxs 1 le_rfl
  have hx : xs 1 = 1 := by
    refine (rauchTrindadeLHS_strictMonoOn one_pos one_pos).injOn h1.1 ⟨le_rfl, ?_⟩
      (h1.2.trans (rauchTrindadeLHS_one 1 1).symm)
    rw [Real.one_rpow]; norm_num
  rw [Real.exp_zero, hx, rauchTrindadeElasticity_one one_pos]
  norm_num

end Feenstra.Multinationals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problem 11.2 solved: a capital inflow into an economy in autarky (Feenstra, p. 409)

`problem_11_2` takes the autarky price `p(K*)` and the factor prices `r(p)`, `w(p)` as
differentiable, with `p′ < 0` and `r′ > 0` given. Here all of this is derived from a two-by-two
general equilibrium (`autarkyInflowEquilibrium`):

* technology: the two-by-two model of Chapter 1, good 1 labour intensive (the exportable, taken as
  numeraire) and good 2 capital intensive (the import-competing good), zero profits and full
  employment of labour `L` and capital `K + K*`;
* demand, as the book assumes for these problems: utility `c₁ + u(c₂)`, `u` strictly concave;
* autarky: domestic consumption of good 2 equals its production. Foreign capital is paid `r K*` in
  the numeraire, so the market for good 1 clears by Walras' law (`autarkyInflow_walras`).

Results:

* **Global answer, no derivatives**: with more foreign capital the price of the capital-intensive
  good and the rental are lower, the wage and the welfare of residents higher
  (`problem_11_2_solved_global`), and the equilibrium is unique (`autarkyInflow_unique`). The proof
  compares the two equilibria by cost minimisation.
* **Derivatives**: every path of equilibria is differentiable, with `dp/dK* < 0`, `dr/dK* < 0`,
  `dw/dK* > 0` and `dV/dK* = −K* dr/dK* > 0` (`problem_11_2_solved`); neither continuity nor
  differentiability of the path is assumed. Existence: `problem_11_2_solved_exists`. The equation
  solved is `u′(y₂(ω)) = c₂(ω, 1)/c₁(ω, 1)` for the wage–rental ratio `ω`.
* Instance: Cobb–Douglas technology and logarithmic utility (`problem_11_2_solved_instance`).
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology
open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Feenstra.TwoSectorModels

variable {M : TwoByTwo} {u mu : ℝ → ℝ}

/-! ### The consumer -/

/-- Utility from the import good in Problems 11.1–11.2: `u` has marginal utility `mu`, continuous
and strictly decreasing, at every positive quantity. -/
def autarkyInflowUtility (u mu : ℝ → ℝ) : Prop :=
  (∀ q, 0 < q → HasDerivAt u (mu q) q) ∧ StrictAntiOn mu (Ioi 0) ∧ ContinuousOn mu (Ioi 0)

/-- With strictly decreasing marginal utility, `mu(y) = p` makes `y` the strict maximiser of the
surplus `u(q) - p q`. -/
theorem autarkyInflow_surplus_lt (hu : autarkyInflowUtility u mu) {p y q : ℝ} (hy : 0 < y)
    (hp : mu y = p) (hq : 0 < q) (hne : q ≠ y) : u q - p * q < u y - p * y := by
  have hd : ∀ x, 0 < x → HasDerivAt u (mu x) x := hu.1
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u mu h
      (fun x hx => (hd x (hq.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hq.trans hx.1))
    have := hu.2.1 (hq.trans hc.1) hy hc.2
    rw [hs, hp, lt_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u mu h
      (fun x hx => (hd x (hy.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hy.trans hx.1))
    have := hu.2.1 hy (hy.trans hc.1) hc.1
    rw [hs, hp, div_lt_iff₀ (sub_pos.2 h)] at this
    linarith

/-- First-order condition: a positive maximiser `y` of `u(q) - p q` has `mu(y) = p`. -/
theorem autarkyInflow_foc (hu : autarkyInflowUtility u mu) {p y : ℝ} (hy : 0 < y)
    (hmax : ∀ q, 0 < q → u q - p * q ≤ u y - p * y) : mu y = p := by
  have hd : HasDerivAt (fun q => u q - p * q) (mu y - p * 1) y :=
    (hu.1 y hy).sub ((hasDerivAt_id y).const_mul p)
  have hloc : IsLocalMax (fun q => u q - p * q) y :=
    (lt_mem_nhds hy).mono fun q hq => hmax q hq
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-! ### The equilibrium -/

/-- Problem 11.2, p. 409: autarky equilibrium with labour `L` and total capital `Kt = K + K*`.
Good 1 (labour intensive) is the numeraire, `p` is the price of good 2. Factor prices and outputs
are positive, both goods break even (1.7), both factors are fully employed (1.8), and the quantity
of good 2 that maximises `u(q) - p q` is the quantity produced. -/
def autarkyInflowEquilibrium (M : TwoByTwo) (u : ℝ → ℝ) (L Kt p w r y₁ y₂ : ℝ) : Prop :=
  0 < w ∧ 0 < r ∧ 0 < y₁ ∧ 0 < y₂ ∧ M.c 0 ![w, r] = 1 ∧ M.c 1 ![w, r] = p ∧
    (M.a 0 ![w, r] 0 * y₁ + M.a 1 ![w, r] 0 * y₂ = L ∧
      M.a 0 ![w, r] 1 * y₁ + M.a 1 ![w, r] 1 * y₂ = Kt) ∧
    ∀ q, 0 < q → u q - p * q ≤ u y₂ - p * y₂

/-- Welfare of the residents, who own `L` and `K`: quasi-linear utility `c₁ + u(c₂)` with
`c₂ = y₂` and `c₁ = wL + rK - p y₂`. -/
def autarkyInflowWelfare (u : ℝ → ℝ) (L K p w r y₂ : ℝ) : ℝ := u y₂ - p * y₂ + (w * L + r * K)

/-- Walras' law: the output of the numeraire equals the residents' consumption `wL + rK - p y₂` plus
the payment `r K*` to foreign capital. -/
theorem autarkyInflow_walras {L K Ks p w r y₁ y₂ : ℝ}
    (h : autarkyInflowEquilibrium M u L (K + Ks) p w r y₁ y₂) :
    y₁ = (w * L + r * K - p * y₂) + r * Ks := by
  obtain ⟨-, -, -, -, h1, h2, ⟨hL, hK⟩, -⟩ := h
  rw [jonesUnitCost_eq_sum] at h1 h2
  linear_combination -y₁ * h1 - y₂ * h2 + w * hL + r * hK

/-- Output of good 1 at the wage–rental ratio `ω`, from full employment (1.8). -/
noncomputable def autarkyInflowOutputOne (M : TwoByTwo) (L Kt ω : ℝ) : ℝ :=
  (M.a 1 ![ω, 1] 1 * L - M.a 1 ![ω, 1] 0 * Kt) / zeroProfitDet M ω 1

/-- Output of good 2 at the wage–rental ratio `ω`, from full employment (1.8). -/
noncomputable def autarkyInflowOutputTwo (M : TwoByTwo) (L Kt ω : ℝ) : ℝ :=
  (M.a 0 ![ω, 1] 0 * Kt - M.a 0 ![ω, 1] 1 * L) / zeroProfitDet M ω 1

/-- An equilibrium in terms of its wage–rental ratio `ω = w/r` alone: factor prices and the price of
good 2 from zero profits, outputs from full employment, and `mu(y₂) = p`. -/
theorem autarkyInflow_rel (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂) :
    0 < w / r ∧ w = w / r / M.g 0 (w / r) ∧ r = 1 / M.g 0 (w / r) ∧
      p = M.g 1 (w / r) / M.g 0 (w / r) ∧ y₁ = autarkyInflowOutputOne M L Kt (w / r) ∧
      y₂ = autarkyInflowOutputTwo M L Kt (w / r) ∧ mu y₂ = p := by
  obtain ⟨hw, hr, hy1, hy2, h1, h2, ⟨hL, hK⟩, hmax⟩ := h
  have hω : 0 < w / r := div_pos hw hr
  have hD := zeroProfitDet_pos hM hFI hω one_pos
  have hg : 0 < M.g 0 (w / r) := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  rw [jonesUnitCost_eq_rel hM _ hw hr] at h1 h2
  rw [twoSector_a_eq_rel hM 0 hw hr, twoSector_a_eq_rel hM 1 hw hr] at hL hK
  have hr' : r = 1 / M.g 0 (w / r) := by rw [eq_div_iff hg.ne']; exact h1
  refine ⟨hω, ?_, hr', ?_, ?_, ?_, autarkyInflow_foc hu hy2 hmax⟩
  · have : w = w / r * r := by field_simp
    calc w = w / r * r := this
      _ = w / r * (1 / M.g 0 (w / r)) := by rw [← hr']
      _ = _ := by ring
  · rw [← h2, eq_div_iff hg.ne']
    linear_combination M.g 1 (w / r) * h1
  · rw [autarkyInflowOutputOne, eq_div_iff hD.ne', zeroProfitDet, ← hL, ← hK]
    ring
  · rw [autarkyInflowOutputTwo, eq_div_iff hD.ne', zeroProfitDet, ← hL, ← hK]
    ring

/-- Conversely, a ratio `ω > 0` with positive outputs at which `mu(y₂(ω)) = c₂(ω, 1)/c₁(ω, 1)` gives
an equilibrium. -/
theorem autarkyInflow_of_rel (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt ω : ℝ} (hω : 0 < ω)
    (h1 : 0 < autarkyInflowOutputOne M L Kt ω) (h2 : 0 < autarkyInflowOutputTwo M L Kt ω)
    (hmu : mu (autarkyInflowOutputTwo M L Kt ω) = M.g 1 ω / M.g 0 ω) :
    autarkyInflowEquilibrium M u L Kt (M.g 1 ω / M.g 0 ω) (ω / M.g 0 ω) (1 / M.g 0 ω)
      (autarkyInflowOutputOne M L Kt ω) (autarkyInflowOutputTwo M L Kt ω) := by
  have hD := (zeroProfitDet_pos hM hFI hω one_pos).ne'
  have hg : 0 < M.g 0 ω := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  have hw : 0 < ω / M.g 0 ω := div_pos hω hg
  have hr : 0 < 1 / M.g 0 ω := div_pos one_pos hg
  have hq : ω / M.g 0 ω / (1 / M.g 0 ω) = ω := by field_simp
  refine ⟨hw, hr, h1, h2, ?_, ?_, ⟨?_, ?_⟩, fun q hq0 => ?_⟩
  · rw [jonesUnitCost_eq_rel hM _ hw hr, hq]; field_simp
  · rw [jonesUnitCost_eq_rel hM _ hw hr, hq]; ring
  · rw [twoSector_a_eq_rel hM 0 hw hr, twoSector_a_eq_rel hM 1 hw hr, hq, autarkyInflowOutputOne,
      autarkyInflowOutputTwo, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD,
      zeroProfitDet]
    ring
  · rw [twoSector_a_eq_rel hM 0 hw hr, twoSector_a_eq_rel hM 1 hw hr, hq, autarkyInflowOutputOne,
      autarkyInflowOutputTwo, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD,
      zeroProfitDet]
    ring
  · by_cases hqy : q = autarkyInflowOutputTwo M L Kt ω
    · rw [hqy]
    · exact (autarkyInflow_surplus_lt hu h2 hmu hq0 hqy).le

/-! ### Comparing two equilibria -/

/-- The value of an equilibrium's outputs at the prices of another equilibrium is at most the cost
of its factors there: `y₁ + p′ y₂ ≤ w′ L + r′ Kt` (cost minimisation). -/
theorem autarkyInflow_value_le (hM : M.IsModel) {L Kt p w r y₁ y₂ L' Kt' p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L' Kt' p' w' r' y₁' y₂') :
    y₁ + p' * y₂ ≤ w' * L + r' * Kt := by
  obtain ⟨hw, hr, hy1, hy2, -, -, ⟨hL, hK⟩, -⟩ := h
  obtain ⟨hw', hr', -, -, h1, h2, -, -⟩ := h'
  have e0 := TwoByTwo.c_le hM 0 (twoSector_factorPrices_pos hw hr)
    (twoSector_factorPrices_pos hw' hr')
  have e1 := TwoByTwo.c_le hM 1 (twoSector_factorPrices_pos hw hr)
    (twoSector_factorPrices_pos hw' hr')
  rw [h1, TwoByTwo.dot_two] at e0
  rw [h2, TwoByTwo.dot_two] at e1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have f0 := mul_le_mul_of_nonneg_right e0 hy1.le
  have f1 := mul_le_mul_of_nonneg_right e1 hy2.le
  rw [← hL, ← hK]
  linarith

/-- The value of an equilibrium's outputs at its own prices is its factor income. -/
theorem autarkyInflow_value_eq {L Kt p w r y₁ y₂ : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂) : y₁ + p * y₂ = w * L + r * Kt := by
  have h' : autarkyInflowEquilibrium M u L (Kt + 0) p w r y₁ y₂ := by rwa [add_zero]
  have := autarkyInflow_walras h'
  linarith

/-- Stolper–Samuelson along zero profits with good 1 the numeraire: a higher wage–rental ratio goes
with a higher wage, a lower rental and a lower price of the capital-intensive good. -/
theorem autarkyInflow_prices_of_ratio (hM : M.IsModel) (hFI : M.FactorIntensity) {ω ω' : ℝ}
    (hω : 0 < ω) (hlt : ω < ω') : ω / M.g 0 ω < ω' / M.g 0 ω' ∧ 1 / M.g 0 ω' < 1 / M.g 0 ω ∧
      M.g 1 ω' / M.g 0 ω' < M.g 1 ω / M.g 0 ω := by
  have hω' : 0 < ω' := hω.trans hlt
  have hg : ∀ j {x}, 0 < x → 0 < M.g j x := fun j x hx =>
    TwoByTwo.c_pos hM j (TwoByTwo.relPrice_pos hx)
  refine ⟨TwoByTwo.div_g_strictMono hM 0 hω hω' hlt,
    one_div_lt_one_div_of_lt (hg 0 hω) (TwoByTwo.g_strictMono hM 0 hω hω' hlt), ?_⟩
  have h : M.g 0 ω / M.g 1 ω < M.g 0 ω' / M.g 1 ω' :=
    TwoByTwo.unitCost_ratio_strictMono hM hFI hω hω' hlt
  rw [div_lt_div_iff₀ (hg 1 hω) (hg 1 hω')] at h
  rw [div_lt_div_iff₀ (hg 0 hω') (hg 0 hω)]
  linarith

/-- More capital does not lower the equilibrium wage–rental ratio. -/
theorem autarkyInflow_ratio_le (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ Kt' p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L Kt' p' w' r' y₁' y₂') (hK : Kt ≤ Kt') :
    w / r ≤ w' / r' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨-, -, hr, hp, -, -, hmu⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨hω', -, hr', hp', -, -, hmu'⟩ := autarkyInflow_rel hM hFI hu h'
  obtain ⟨-, hrr, hpp⟩ := autarkyInflow_prices_of_ratio hM hFI hω' hlt
  rw [← hr, ← hr'] at hrr
  rw [← hp, ← hp'] at hpp
  have hy2 : y₂' < y₂ := by
    by_contra hle
    push Not at hle
    have := hu.2.1.antitoneOn h.2.2.2.1 h'.2.2.2.1 hle
    rw [hmu, hmu'] at this
    linarith
  have e1 := autarkyInflow_value_le hM h h'
  have e2 := autarkyInflow_value_le hM h' h
  have e3 := autarkyInflow_value_eq h
  have e4 := autarkyInflow_value_eq h'
  nlinarith [mul_pos (sub_pos.2 hpp) (sub_pos.2 hy2),
    mul_nonneg (sub_pos.2 hrr).le (sub_nonneg.2 hK)]

/-- More capital strictly raises the equilibrium wage–rental ratio. -/
theorem autarkyInflow_ratio_lt (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ Kt' p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L Kt' p' w' r' y₁' y₂') (hK : Kt < Kt') :
    w / r < w' / r' := by
  refine lt_of_le_of_ne (autarkyInflow_ratio_le hM hFI hu h h' hK.le) fun heq => ?_
  obtain ⟨hω, hw, hr, hp, -, hy, hmu⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨-, hw', hr', hp', -, hy', hmu'⟩ := autarkyInflow_rel hM hFI hu h'
  rw [← heq] at hy' hp'
  have hyy : y₂ = y₂' :=
    hu.2.1.injOn h.2.2.2.1 h'.2.2.2.1 (by rw [hmu, hmu', hp, hp'])
  have hD := zeroProfitDet_pos hM hFI hω one_pos
  have ha := hM.a_pos 0 _ 0 (TwoByTwo.relPrice_pos hω)
  rw [hy, hy', autarkyInflowOutputTwo, autarkyInflowOutputTwo, div_left_inj' hD.ne'] at hyy
  have := mul_lt_mul_of_pos_left hK ha
  linarith

/-- The autarky equilibrium with given endowments is unique. -/
theorem autarkyInflow_unique (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L Kt p' w' r' y₁' y₂') :
    p = p' ∧ w = w' ∧ r = r' ∧ y₁ = y₁' ∧ y₂ = y₂' := by
  have heq : w / r = w' / r' := le_antisymm (autarkyInflow_ratio_le hM hFI hu h h' le_rfl)
    (autarkyInflow_ratio_le hM hFI hu h' h le_rfl)
  obtain ⟨-, hw, hr, hp, h1, h2, -⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨-, hw', hr', hp', h1', h2', -⟩ := autarkyInflow_rel hM hFI hu h'
  rw [← heq] at hw' hr' hp' h1' h2'
  exact ⟨hp.trans hp'.symm, hw.trans hw'.symm, hr.trans hr'.symm, h1.trans h1'.symm,
    h2.trans h2'.symm⟩

/-- Feenstra, Problem 11.2, p. 409, solved globally: compare the autarky equilibria with foreign
capital `s ≥ 0` and `s' > s`. With the larger inflow (a) the price of the capital-intensive good and
the rental are lower, and the wage is higher; (b) the residents' welfare is higher. No
differentiability of technology or of equilibrium prices is used. -/
theorem problem_11_2_solved_global (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K s s' p w r y₁ y₂ p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L (K + s) p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L (K + s') p' w' r' y₁' y₂') (hs : 0 ≤ s) (hss : s < s') :
    p' < p ∧ r' < r ∧ w < w' ∧
      autarkyInflowWelfare u L K p w r y₂ < autarkyInflowWelfare u L K p' w' r' y₂' := by
  have hlt := autarkyInflow_ratio_lt hM hFI hu h h' (by linarith)
  obtain ⟨hω, hw, hr, hp, -, -, hmu⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨-, hw', hr', hp', -, -, hmu'⟩ := autarkyInflow_rel hM hFI hu h'
  obtain ⟨hww, hrr, hpp⟩ := autarkyInflow_prices_of_ratio hM hFI hω hlt
  rw [← hw, ← hw'] at hww
  rw [← hr, ← hr'] at hrr
  rw [← hp, ← hp'] at hpp
  refine ⟨hpp, hrr, hww, ?_⟩
  have hne : y₂ ≠ y₂' := by
    rintro rfl
    linarith [hmu.symm.trans hmu']
  have e1 := autarkyInflow_surplus_lt hu h'.2.2.2.1 hmu' h.2.2.2.1 hne
  have e2 := autarkyInflow_value_le hM h h'
  have e3 := autarkyInflow_value_eq h
  unfold autarkyInflowWelfare
  nlinarith [mul_nonneg (sub_pos.2 hrr).le hs]

/-! ### Derivatives of the equilibrium -/

/-- The capital requirement moves against the labour requirement along the isoquant: if
`a_jL(ω, 1)` has derivative `α` at `ω`, then `a_jK(ω, 1)` has derivative `-ω α`. -/
theorem autarkyInflow_capital_hasDerivAt (hM : M.IsModel) (j : Fin 2) {ω α : ℝ} (hω : 0 < ω)
    (hα : HasDerivAt (fun t => M.a j ![t, 1] 0) α ω) :
    HasDerivAt (fun t => M.a j ![t, 1] 1) (-(ω * α)) ω := by
  have h := (TwoByTwo.unitCost_hasDerivAt hM j hω).sub ((hasDerivAt_id ω).mul hα)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.mul_apply, id, TwoByTwo.g_eq]
    ring
  · simp only [id]
    ring

/-- The labour requirement does not increase with the wage–rental ratio, so its derivative is
nonpositive (cost minimisation). -/
theorem autarkyInflow_labour_deriv_nonpos (hM : M.IsModel) (j : Fin 2) {ω α : ℝ} (hω : 0 < ω)
    (hα : HasDerivAt (fun t => M.a j ![t, 1] 0) α ω) : α ≤ 0 := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hα).mono_left
    (nhdsWithin_mono ω (fun t (ht : t ∈ Ioi ω) => (Set.mem_Ioi.1 ht).ne'))
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : ω < t := ht
  have h1 := TwoByTwo.c_le hM j (TwoByTwo.relPrice_pos hω) (TwoByTwo.relPrice_pos (hω.trans ht'))
  have h2 := TwoByTwo.c_le hM j (TwoByTwo.relPrice_pos (hω.trans ht')) (TwoByTwo.relPrice_pos hω)
  simp only [TwoByTwo.c, TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at h1 h2
  rw [slope_def_field]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 ht') hc]

/-- The price of good 2 along zero profits, `P(ω) = c₂(ω, 1)/c₁(ω, 1)`, has derivative
`-|A|/c₁(ω, 1)²`. -/
theorem autarkyInflow_price_hasDerivAt (hM : M.IsModel) {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun t => M.g 1 t / M.g 0 t) (-(zeroProfitDet M ω 1 / M.g 0 ω ^ 2)) ω := by
  have hg : 0 < M.g 0 ω := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  refine ((TwoByTwo.unitCost_hasDerivAt hM 1 hω).div (TwoByTwo.unitCost_hasDerivAt hM 0 hω)
    hg.ne').congr_deriv ?_
  rw [← neg_div]
  congr 1
  rw [TwoByTwo.g_eq, TwoByTwo.g_eq, zeroProfitDet]
  ring

/-- The supply of good 2 at given endowments has derivative
`(a₁K + ω a₁L)(α₁ y₁ + α₂ y₂)/|A| ≤ 0` in the wage–rental ratio, `αⱼ` being the derivatives of the
labour requirements. -/
theorem autarkyInflow_output_hasDerivAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {L Kt ω α₁ α₂ : ℝ} (hω : 0 < ω) (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ ω)
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ ω) :
    HasDerivAt (autarkyInflowOutputTwo M L Kt)
      ((M.a 0 ![ω, 1] 1 + ω * M.a 0 ![ω, 1] 0) * (α₁ * autarkyInflowOutputOne M L Kt ω +
        α₂ * autarkyInflowOutputTwo M L Kt ω) / zeroProfitDet M ω 1) ω := by
  have hD := (zeroProfitDet_pos hM hFI hω one_pos).ne'
  have hκ₁ := autarkyInflow_capital_hasDerivAt hM 0 hω hα₁
  have hκ₂ := autarkyInflow_capital_hasDerivAt hM 1 hω hα₂
  have hn := (hα₁.mul_const Kt).sub (hκ₁.mul_const L)
  have hd := (hα₁.mul hκ₂).sub (hα₂.mul hκ₁)
  refine (hn.div hd hD).congr_deriv ?_
  simp only [autarkyInflowOutputOne, autarkyInflowOutputTwo, zeroProfitDet, Pi.sub_apply,
    Pi.mul_apply] at hD ⊢
  field_simp
  ring

/-- The excess marginal utility `mu(y₂(ω)) - P(ω)`, whose zero is the equilibrium, has the positive
derivative `m′ ∂y₂/∂ω + |A|/c₁²` in `ω` where both outputs are positive (`m′ < 0` is the derivative
of `mu`). -/
theorem autarkyInflow_excess_hasDerivAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {L Kt ω α₁ α₂ m' : ℝ} (hω : 0 < ω) (h1 : 0 < autarkyInflowOutputOne M L Kt ω)
    (h2 : 0 < autarkyInflowOutputTwo M L Kt ω)
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ ω)
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ ω)
    (hm : HasDerivAt mu m' (autarkyInflowOutputTwo M L Kt ω)) (hm' : m' < 0) :
    ∃ b, 0 < b ∧ HasDerivAt
      (fun t => mu (autarkyInflowOutputTwo M L Kt t) - M.g 1 t / M.g 0 t) b ω := by
  have hD := zeroProfitDet_pos hM hFI hω one_pos
  have hg : 0 < M.g 0 ω := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  have hY := autarkyInflow_output_hasDerivAt (L := L) (Kt := Kt) hM hFI hω hα₁ hα₂
  refine ⟨_, ?_, (hm.comp ω hY).sub (autarkyInflow_price_hasDerivAt hM hω)⟩
  have ha := hM.a_pos 0 _ 0 (TwoByTwo.relPrice_pos hω)
  have hb := hM.a_pos 0 _ 1 (TwoByTwo.relPrice_pos hω)
  have n1 := autarkyInflow_labour_deriv_nonpos hM 0 hω hα₁
  have n2 := autarkyInflow_labour_deriv_nonpos hM 1 hω hα₂
  have hneg : (M.a 0 ![ω, 1] 1 + ω * M.a 0 ![ω, 1] 0) * (α₁ * autarkyInflowOutputOne M L Kt ω +
        α₂ * autarkyInflowOutputTwo M L Kt ω) / zeroProfitDet M ω 1 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_) hD.le
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg n1 h1.le)
      (mul_nonpos_of_nonpos_of_nonneg n2 h2.le)
  have h3 := mul_nonneg_of_nonpos_of_nonpos hm'.le hneg
  have h4 : 0 < zeroProfitDet M ω 1 / M.g 0 ω ^ 2 := by positivity
  linarith

/-- The outputs are continuous in endowments and the wage–rental ratio. -/
theorem autarkyInflow_outputs_continuousAt (hM : M.IsModel) (hFI : M.FactorIntensity) {L K : ℝ}
    {v : ℝ × ℝ} (hv : 0 < v.2) :
    ContinuousAt (fun v : ℝ × ℝ => autarkyInflowOutputOne M L (K + v.1) v.2) v ∧
      ContinuousAt (fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2) v := by
  have hD := (zeroProfitDet_pos hM hFI hv one_pos).ne'
  have ha : ∀ j l, ContinuousAt (fun v : ℝ × ℝ => M.a j ![v.2, 1] l) v := fun j l =>
    ContinuousAt.comp (f := Prod.snd) (g := fun t : ℝ => M.a j ![t, 1] l)
      ((hM.a_cont j l).continuousAt (Ioi_mem_nhds hv)) continuousAt_snd
  have hK : ContinuousAt (fun v : ℝ × ℝ => K + v.1) v := by fun_prop
  have hDc : ContinuousAt (fun v : ℝ × ℝ => zeroProfitDet M v.2 1) v :=
    ((ha 0 0).mul (ha 1 1)).sub ((ha 1 0).mul (ha 0 1))
  exact ⟨(((ha 1 1).mul continuousAt_const).sub ((ha 1 0).mul hK)).div hDc hD,
    (((ha 0 0).mul hK).sub ((ha 0 1).mul continuousAt_const)).div hDc hD⟩

/-- Local existence with control: near an equilibrium ratio `ω₀` at the inflow `s₀`, for every
`ε > 0` and all inflows `s` close to `s₀` there is an equilibrium with ratio within `ε` of `ω₀`
(intermediate value theorem for the excess marginal utility). -/
theorem autarkyInflow_local_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K s₀ ω₀ α₁ α₂ m' : ℝ} (hω : 0 < ω₀)
    (h1 : 0 < autarkyInflowOutputOne M L (K + s₀) ω₀)
    (h2 : 0 < autarkyInflowOutputTwo M L (K + s₀) ω₀)
    (h0 : mu (autarkyInflowOutputTwo M L (K + s₀) ω₀) = M.g 1 ω₀ / M.g 0 ω₀)
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ ω₀)
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ ω₀)
    (hm : HasDerivAt mu m' (autarkyInflowOutputTwo M L (K + s₀) ω₀)) (hm' : m' < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∃ ω, |ω - ω₀| < ε ∧ 0 < ω ∧ 0 < autarkyInflowOutputOne M L (K + s) ω ∧
      0 < autarkyInflowOutputTwo M L (K + s) ω ∧
      mu (autarkyInflowOutputTwo M L (K + s) ω) = M.g 1 ω / M.g 0 ω := by
  set F : ℝ × ℝ → ℝ := fun v => mu (autarkyInflowOutputTwo M L (K + v.1) v.2) -
    M.g 1 v.2 / M.g 0 v.2 with hF
  have hFc : ∀ v : ℝ × ℝ, 0 < v.2 → 0 < autarkyInflowOutputTwo M L (K + v.1) v.2 →
      ContinuousAt F v := by
    intro v hv hy
    have hg : ∀ j, ContinuousAt (fun v : ℝ × ℝ => M.g j v.2) v := fun j =>
      ContinuousAt.comp (f := Prod.snd) (g := M.g j)
        (TwoByTwo.unitCost_hasDerivAt hM j hv).continuousAt continuousAt_snd
    refine ContinuousAt.sub ?_ ((hg 1).div (hg 0)
      (TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hv)).ne')
    exact ContinuousAt.comp (f := fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2)
      (g := mu) (hu.2.2.continuousAt (Ioi_mem_nhds hy))
      (autarkyInflow_outputs_continuousAt hM hFI hv).2
  obtain ⟨hc1, hc2⟩ := autarkyInflow_outputs_continuousAt (L := L) (K := K) hM hFI
    (v := (s₀, ω₀)) hω
  have hpos : ∀ᶠ v : ℝ × ℝ in 𝓝 (s₀, ω₀), 0 < v.2 ∧
      0 < autarkyInflowOutputOne M L (K + v.1) v.2 ∧
      0 < autarkyInflowOutputTwo M L (K + v.1) v.2 :=
    (continuousAt_snd.eventually (lt_mem_nhds hω)).and
      ((hc1.eventually (lt_mem_nhds h1)).and (hc2.eventually (lt_mem_nhds h2)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  obtain ⟨b, hb, hder⟩ := autarkyInflow_excess_hasDerivAt hM hFI hω h1 h2 hα₁ hα₂ hm hm'
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hb)
  obtain ⟨δ', hδ', hsl'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsl)
  obtain ⟨e, he0, heε, heδ, heδ'⟩ : ∃ e, 0 < e ∧ e < ε ∧ e < δ ∧ e < δ' := by
    obtain ⟨e, he, he'⟩ := exists_between (lt_min hε (lt_min hδ hδ'))
    exact ⟨e, he, he'.trans_le (min_le_left _ _),
      he'.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      he'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hF0 : F (s₀, ω₀) = 0 := by simp only [hF]; rw [h0, sub_self]
  have hsign : ∀ ω, ω ≠ ω₀ → |ω - ω₀| < δ' → 0 < (ω - ω₀)⁻¹ * F (s₀, ω) := by
    intro ω hne hω'
    have := hsl' (y := ω) (by rwa [Real.dist_eq]) hne
    rw [slope_def_field] at this
    have e1 : mu (autarkyInflowOutputTwo M L (K + s₀) ω₀) - M.g 1 ω₀ / M.g 0 ω₀ = 0 := hF0
    rw [e1, sub_zero, div_eq_inv_mul] at this
    exact this
  have hhi : 0 < F (s₀, ω₀ + e) := by
    have := hsign (ω₀ + e) (by linarith) (by rwa [add_sub_cancel_left, abs_of_pos he0])
    rw [add_sub_cancel_left] at this
    exact pos_of_mul_pos_right this (inv_pos.2 he0).le
  have hlo : F (s₀, ω₀ - e) < 0 := by
    have := hsign (ω₀ - e) (by linarith) (by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos he0])
    rw [sub_sub_cancel_left, inv_neg, neg_mul] at this
    exact neg_of_mul_neg_right (by linarith) (inv_pos.2 he0).le
  have hin : ∀ s ω, |s - s₀| < δ → |ω - ω₀| ≤ e → dist ((s, ω) : ℝ × ℝ) (s₀, ω₀) < δ := by
    intro s ω hs hω'
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hs)
      (by simpa [Real.dist_eq] using hω'.trans_lt heδ)
  have hcs : ∀ ω, |ω - ω₀| ≤ e → ContinuousAt (fun s => F (s, ω)) s₀ := by
    intro ω hω'
    obtain ⟨p1, -, p3⟩ := hball (hin s₀ ω (by simpa using hδ) hω')
    exact ContinuousAt.comp (f := fun s : ℝ => (s, ω)) (g := F) (hFc (s₀, ω) p1 p3) (by fun_prop)
  have ehi := (hcs (ω₀ + e) (by simp [abs_of_pos he0])).eventually (lt_mem_nhds hhi)
  have elo := (hcs (ω₀ - e) (by simp [abs_of_pos he0])).eventually (gt_mem_nhds hlo)
  have enear : ∀ᶠ s in 𝓝 s₀, |s - s₀| < δ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [ehi, elo, enear] with s hs1 hs2 hs3
  have habs : ∀ ω ∈ Icc (ω₀ - e) (ω₀ + e), |ω - ω₀| ≤ e := fun ω hω' =>
    abs_le.2 ⟨by linarith [hω'.1], by linarith [hω'.2]⟩
  have hcont : ContinuousOn (fun ω => F (s, ω)) (Icc (ω₀ - e) (ω₀ + e)) := by
    intro ω hω'
    obtain ⟨p1, -, p3⟩ := hball (hin s ω hs3 (habs ω hω'))
    exact (ContinuousAt.comp (f := fun ω : ℝ => (s, ω)) (g := F) (hFc (s, ω) p1 p3)
      (by fun_prop)).continuousWithinAt
  obtain ⟨ω, hω', hz⟩ := intermediate_value_Icc (by linarith) hcont ⟨hs2.le, hs1.le⟩
  obtain ⟨p1, p2, p3⟩ := hball (hin s ω hs3 (habs ω hω'))
  exact ⟨ω, (habs ω hω').trans_lt heε, p1, p2, p3, sub_eq_zero.1 hz⟩

/-- Feenstra, Problem 11.2, p. 409, solved for the derivatives. Let `(p, w, r, y₁, y₂)(s)` be
autarky equilibria with foreign capital `s` near `K*`, where the labour requirements `a₁L(ω, 1)`,
`a₂L(ω, 1)` are differentiable at the wage–rental ratio at `K*`, and marginal utility `mu = u′` has
a derivative `m′ < 0` at `y₂(K*)`. Then the prices are differentiable at `K*` and
(a) `dp/dK* < 0`, `dr/dK* < 0`, `dw/dK* > 0`;
(b) the residents' welfare has derivative `-K* dr/dK*`, positive when `K* > 0`.
Neither continuity nor differentiability of the path is assumed. -/
theorem problem_11_2_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K Ks α₁ α₂ m' : ℝ} {p w r y₁ y₂ : ℝ → ℝ}
    (heq : ∀ᶠ s in 𝓝 Ks, autarkyInflowEquilibrium M u L (K + s) (p s) (w s) (r s) (y₁ s) (y₂ s))
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ (w Ks / r Ks))
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ (w Ks / r Ks))
    (hm : HasDerivAt mu m' (y₂ Ks)) (hm' : m' < 0) :
    ∃ p' w' r' : ℝ, HasDerivAt p p' Ks ∧ HasDerivAt w w' Ks ∧ HasDerivAt r r' Ks ∧
      p' < 0 ∧ 0 < w' ∧ r' < 0 ∧
      HasDerivAt (fun s => autarkyInflowWelfare u L K (p s) (w s) (r s) (y₂ s)) (-(Ks * r')) Ks ∧
      (0 < Ks → 0 < -(Ks * r')) := by
  have hrel := heq.mono fun s hs => autarkyInflow_rel hM hFI hu hs
  have h0 := heq.self_of_nhds
  obtain ⟨hω, -, -, hp0, hy1, hy2, hmu0⟩ := hrel.self_of_nhds
  set ω : ℝ → ℝ := fun s => w s / r s with hωdef
  have hω0 : 0 < ω Ks := hω
  have hD := zeroProfitDet_pos hM hFI hω0 one_pos
  have hg : 0 < M.g 0 (ω Ks) := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω0)
  have h1 : 0 < autarkyInflowOutputOne M L (K + Ks) (ω Ks) := hy1 ▸ h0.2.2.1
  have h2 : 0 < autarkyInflowOutputTwo M L (K + Ks) (ω Ks) := hy2 ▸ h0.2.2.2.1
  have hm2 : HasDerivAt mu m' (autarkyInflowOutputTwo M L (K + Ks) (ω Ks)) := hy2 ▸ hm
  have hz : mu (autarkyInflowOutputTwo M L (K + Ks) (ω Ks)) = M.g 1 (ω Ks) / M.g 0 (ω Ks) := by
    rw [← hp0, ← hmu0, ← hy2]
  -- continuity of the ratio, from local existence and uniqueness
  have hcont : ContinuousAt ω Ks := by
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    filter_upwards [heq, autarkyInflow_local_exists hM hFI hu hω0 h1 h2 hz hα₁ hα₂ hm2 hm' hε]
      with s hs hex
    obtain ⟨x, hx, hx0, hx1, hx2, hxz⟩ := hex
    have hs' := autarkyInflow_of_rel hM hFI hu hx0 hx1 hx2 hxz
    have hgx : 0 < M.g 0 x := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hx0)
    have hq : x / M.g 0 x / (1 / M.g 0 x) = x := by field_simp
    have hle := autarkyInflow_ratio_le hM hFI hu hs hs' le_rfl
    have hge := autarkyInflow_ratio_le hM hFI hu hs' hs le_rfl
    rw [hq] at hle hge
    have : ω s = x := le_antisymm hle hge
    rw [this, Real.dist_eq]
    exact hx
  -- the scalar equation for the ratio
  obtain ⟨b, hb, hderω⟩ := autarkyInflow_excess_hasDerivAt hM hFI hω0 h1 h2 hα₁ hα₂ hm2 hm'
  have ha0 := hM.a_pos 0 _ 0 (TwoByTwo.relPrice_pos hω0)
  have hders : HasDerivAt (fun s => mu (autarkyInflowOutputTwo M L (K + s) (ω Ks)) -
      M.g 1 (ω Ks) / M.g 0 (ω Ks)) (m' * (M.a 0 ![ω Ks, 1] 0 / zeroProfitDet M (ω Ks) 1)) Ks := by
    have hY : HasDerivAt (fun s => autarkyInflowOutputTwo M L (K + s) (ω Ks))
        (M.a 0 ![ω Ks, 1] 0 / zeroProfitDet M (ω Ks) 1) Ks := by
      have := ((((hasDerivAt_id Ks).const_add K).const_mul (M.a 0 ![ω Ks, 1] 0)).sub_const
        (M.a 0 ![ω Ks, 1] 1 * L)).div_const (zeroProfitDet M (ω Ks) 1)
      exact this.congr_deriv (by rw [mul_one])
    exact (HasDerivAt.comp (h₂ := mu) Ks hm2 hY).sub_const _
  have hκ₁ := autarkyInflow_capital_hasDerivAt hM 0 hω0 hα₁
  have hκ₂ := autarkyInflow_capital_hasDerivAt hM 1 hω0 hα₂
  have hsnd : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' (ω Ks) →
      DifferentiableAt ℝ (fun v : ℝ × ℝ => f v.2) (Ks, ω Ks) := fun {f f'} hf =>
    DifferentiableAt.comp (g := f) (f := Prod.snd) (Ks, ω Ks) hf.differentiableAt
      differentiableAt_snd
  have hYd : DifferentiableAt ℝ (fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2)
      (Ks, ω Ks) := by
    have hKd : DifferentiableAt ℝ (fun v : ℝ × ℝ => K + v.1) (Ks, ω Ks) := by fun_prop
    have hDd : DifferentiableAt ℝ (fun v : ℝ × ℝ => zeroProfitDet M v.2 1) (Ks, ω Ks) :=
      ((hsnd hα₁).mul (hsnd hκ₂)).sub ((hsnd hα₂).mul (hsnd hκ₁))
    have hN := ((hsnd hα₁).mul hKd).sub ((hsnd hκ₁).mul_const L)
    have hQ := hN.mul ((hasDerivAt_inv hD.ne').differentiableAt.comp (Ks, ω Ks) hDd)
    simp only [autarkyInflowOutputTwo, div_eq_mul_inv]
    exact hQ
  have hFd : DifferentiableAt ℝ (fun v : ℝ × ℝ => mu (autarkyInflowOutputTwo M L (K + v.1) v.2) -
      M.g 1 v.2 / M.g 0 v.2) (Ks, ω Ks) :=
    (DifferentiableAt.comp (g := mu)
      (f := fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2) (Ks, ω Ks)
      hm2.differentiableAt hYd).sub (hsnd (autarkyInflow_price_hasDerivAt hM hω0))
  have hω' := scalarPath_hasDerivAt hFd hders hderω hb.ne' hcont (hrel.mono fun s hs => by
    obtain ⟨-, -, -, hs1, -, hs2, hs3⟩ := hs
    change mu (autarkyInflowOutputTwo M L (K + s) (w s / r s)) - _ = 0
    rw [← hs2, hs3, hs1, sub_self])
  set ω' := -(m' * (M.a 0 ![ω Ks, 1] 0 / zeroProfitDet M (ω Ks) 1) / b) with hω'def
  have hωpos : 0 < ω' := by
    rw [hω'def, ← neg_div, ← neg_mul]
    exact div_pos (mul_pos (neg_pos.2 hm') (div_pos ha0 hD)) hb
  -- prices as functions of the ratio
  have hg0 := TwoByTwo.unitCost_hasDerivAt hM 0 hω0
  have hb0 := hM.a_pos 0 _ 1 (TwoByTwo.relPrice_pos hω0)
  have hp : HasDerivAt p (-(zeroProfitDet M (ω Ks) 1 / M.g 0 (ω Ks) ^ 2) * ω') Ks :=
    (HasDerivAt.comp (h₂ := fun t => M.g 1 t / M.g 0 t) Ks
      (autarkyInflow_price_hasDerivAt hM hω0) hω').congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.2.2.1)
  have hw : HasDerivAt w (M.a 0 ![ω Ks, 1] 1 / M.g 0 (ω Ks) ^ 2 * ω') Ks := by
    have hh : HasDerivAt (fun t => t / M.g 0 t) (M.a 0 ![ω Ks, 1] 1 / M.g 0 (ω Ks) ^ 2) (ω Ks) := by
      refine ((hasDerivAt_id (ω Ks)).div hg0 hg.ne').congr_deriv ?_
      congr 1
      rw [TwoByTwo.g_eq, id]
      ring
    exact (HasDerivAt.comp (h₂ := fun t => t / M.g 0 t) Ks hh hω').congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.1)
  have hr : HasDerivAt r (-(M.a 0 ![ω Ks, 1] 0 / M.g 0 (ω Ks) ^ 2) * ω') Ks := by
    have hh : HasDerivAt (fun t => 1 / M.g 0 t) (-(M.a 0 ![ω Ks, 1] 0 / M.g 0 (ω Ks) ^ 2))
        (ω Ks) := by
      refine ((hasDerivAt_const (ω Ks) (1 : ℝ)).div hg0 hg.ne').congr_deriv ?_
      rw [← neg_div]
      congr 1
      ring
    exact (HasDerivAt.comp (h₂ := fun t => 1 / M.g 0 t) Ks hh hω').congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.2.1)
  have hrneg : -(M.a 0 ![ω Ks, 1] 0 / M.g 0 (ω Ks) ^ 2) * ω' < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hωpos
  refine ⟨_, _, _, hp, hw, hr, mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hωpos,
    by positivity, hrneg, ?_, fun hKs => by nlinarith⟩
  -- welfare
  obtain ⟨y₂', hy₂⟩ : ∃ y₂', HasDerivAt y₂ y₂' Ks := by
    have hpair : HasDerivAt (fun s => (s, ω s)) ((1 : ℝ), ω') Ks := (hasDerivAt_id Ks).prodMk hω'
    have hcomp : HasDerivAt (fun s => autarkyInflowOutputTwo M L (K + s) (ω s)) _ Ks :=
      HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2)
        (f := fun s => (s, ω s)) Ks hYd.hasFDerivAt hpair
    exact ⟨_, hcomp.congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.2.2.2.2.1)⟩
  have hud : HasDerivAt u (mu (y₂ Ks)) (y₂ Ks) := hu.1 _ h0.2.2.2.1
  have hV := ((HasDerivAt.comp (h₂ := u) Ks hud hy₂).sub (hp.mul hy₂)).add
    ((hw.mul_const L).add (hr.mul_const K))
  refine hV.congr_deriv ?_
  -- zero profits and full employment: `w′L + r′(K + K*) = p′ y₂`
  obtain ⟨hw0, hr0, -, -, -, -, ⟨hL, hK⟩, -⟩ := h0
  rw [twoSector_a_eq_rel hM 0 hw0 hr0, twoSector_a_eq_rel hM 1 hw0 hr0] at hL hK
  change M.a 0 ![ω Ks, 1] 0 * y₁ Ks + M.a 1 ![ω Ks, 1] 0 * y₂ Ks = L at hL
  change M.a 0 ![ω Ks, 1] 1 * y₁ Ks + M.a 1 ![ω Ks, 1] 1 * y₂ Ks = K + Ks at hK
  have hGDP : M.a 0 ![ω Ks, 1] 1 * L - M.a 0 ![ω Ks, 1] 0 * (K + Ks) =
      -zeroProfitDet M (ω Ks) 1 * y₂ Ks := by
    rw [← hL, ← hK, zeroProfitDet]
    ring
  rw [hmu0]
  linear_combination ω' / M.g 0 (ω Ks) ^ 2 * hGDP

/-- Feenstra, Problem 11.2, p. 409, existence form: from an autarky equilibrium at the inflow `K*`,
under the regularity of `problem_11_2_solved` at that equilibrium, a path of autarky equilibria
passes through it for inflows near `K*`, with the derivatives and signs of `problem_11_2_solved`. -/
theorem problem_11_2_solved_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K Ks α₁ α₂ m' p₀ w₀ r₀ y₁₀ y₂₀ : ℝ}
    (h0 : autarkyInflowEquilibrium M u L (K + Ks) p₀ w₀ r₀ y₁₀ y₂₀)
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ (w₀ / r₀))
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ (w₀ / r₀))
    (hm : HasDerivAt mu m' y₂₀) (hm' : m' < 0) :
    ∃ p w r y₁ y₂ : ℝ → ℝ, p Ks = p₀ ∧ w Ks = w₀ ∧ r Ks = r₀ ∧ y₁ Ks = y₁₀ ∧ y₂ Ks = y₂₀ ∧
      (∀ᶠ s in 𝓝 Ks, autarkyInflowEquilibrium M u L (K + s) (p s) (w s) (r s) (y₁ s) (y₂ s)) ∧
      ∃ p' w' r' : ℝ, HasDerivAt p p' Ks ∧ HasDerivAt w w' Ks ∧ HasDerivAt r r' Ks ∧
        p' < 0 ∧ 0 < w' ∧ r' < 0 ∧
        HasDerivAt (fun s => autarkyInflowWelfare u L K (p s) (w s) (r s) (y₂ s))
          (-(Ks * r')) Ks ∧ (0 < Ks → 0 < -(Ks * r')) := by
  obtain ⟨hω, -, -, hp0, hy1, hy2, hmu0⟩ := autarkyInflow_rel hM hFI hu h0
  have hloc := autarkyInflow_local_exists (L := L) (K := K) (s₀ := Ks) hM hFI hu hω
    (hy1 ▸ h0.2.2.1) (hy2 ▸ h0.2.2.2.1) (by rw [← hp0, ← hmu0, ← hy2]) hα₁ hα₂ (hy2 ▸ hm) hm'
    one_pos
  have hex : ∀ s, ∃ q : ℝ × ℝ × ℝ × ℝ × ℝ,
      (∃ q' : ℝ × ℝ × ℝ × ℝ × ℝ, autarkyInflowEquilibrium M u L (K + s) q'.1 q'.2.1 q'.2.2.1
        q'.2.2.2.1 q'.2.2.2.2) →
      autarkyInflowEquilibrium M u L (K + s) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    intro s
    by_cases h : ∃ q' : ℝ × ℝ × ℝ × ℝ × ℝ, autarkyInflowEquilibrium M u L (K + s) q'.1 q'.2.1
        q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hex
  have hq0 := hq Ks ⟨(p₀, w₀, r₀, y₁₀, y₂₀), h0⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := autarkyInflow_unique hM hFI hu hq0 h0
  have heq : ∀ᶠ s in 𝓝 Ks, autarkyInflowEquilibrium M u L (K + s) (q s).1 (q s).2.1 (q s).2.2.1
      (q s).2.2.2.1 (q s).2.2.2.2 := by
    filter_upwards [hloc] with s hs
    obtain ⟨x, -, hx0, hx1, hx2, hxz⟩ := hs
    exact hq s ⟨(_, _, _, _, _), autarkyInflow_of_rel hM hFI hu hx0 hx1 hx2 hxz⟩
  exact ⟨fun s => (q s).1, fun s => (q s).2.1, fun s => (q s).2.2.1, fun s => (q s).2.2.2.1,
    fun s => (q s).2.2.2.2, e1, e2, e3, e4, e5, heq,
    problem_11_2_solved hM hFI hu heq (by rwa [e2, e3]) (by rwa [e2, e3]) (by rwa [e5]) hm'⟩

/-! ### A worked instance -/

/-- Logarithmic utility `B ln q`, `B > 0`, satisfies `autarkyInflowUtility` with marginal utility
`B/q`. -/
theorem autarkyInflow_log_utility {B : ℝ} (hB : 0 < B) :
    autarkyInflowUtility (fun q => B * Real.log q) (fun q => B / q) := by
  refine ⟨fun q hq => ?_, fun x hx y _ hxy => div_lt_div_of_pos_left hB hx hxy, ?_⟩
  · exact ((Real.hasDerivAt_log hq.ne').const_mul B).congr_deriv (by ring)
  · exact continuousOn_const.div continuousOn_id fun q hq => (Set.mem_Ioi.1 hq).ne'

/-- Non-vacuity of `problem_11_2_solved` and its existence form: Cobb–Douglas technology with labour
exponents `(2/3, 1/3)`, unit cost `C` at factor prices `(1, 1)`, `L = 1`, `K = K* = 1/2`, and
utility `c₁ + ln(c₂)/C`. The equilibrium at `K* = 1/2` has `p = 1`, `w = r = y₁ = y₂ = 1/C`, a path
of equilibria passes through it, and along it a further capital inflow lowers `p` and `r` and raises
`w` and welfare. -/
theorem problem_11_2_solved_instance :
    ∃ C : ℝ, 0 < C ∧ ∃ p w r y₁ y₂ : ℝ → ℝ, p (1 / 2) = 1 ∧
      w (1 / 2) = 1 / C ∧ r (1 / 2) = 1 / C ∧ y₁ (1 / 2) = 1 / C ∧ y₂ (1 / 2) = 1 / C ∧
      (∀ᶠ s in 𝓝 (1 / 2), autarkyInflowEquilibrium (cdTwoByTwo ![2 / 3, 1 / 3])
        (fun q => 1 / C * Real.log q) 1 (1 / 2 + s) (p s) (w s) (r s) (y₁ s) (y₂ s)) ∧
      ∃ p' w' r' : ℝ, HasDerivAt p p' (1 / 2) ∧ HasDerivAt w w' (1 / 2) ∧
        HasDerivAt r r' (1 / 2) ∧ p' < 0 ∧ 0 < w' ∧ r' < 0 ∧
        HasDerivAt (fun s => autarkyInflowWelfare (fun q => 1 / C * Real.log q) 1 (1 / 2)
          (p s) (w s) (r s) (y₂ s)) (-(1 / 2 * r')) (1 / 2) := by
  have hα0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hα1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := by
    intro j; fin_cases j <;> norm_num
  have hM := cdTwoByTwo_isModel hα0 hα1
  have hFI := cdTwoByTwo_factorIntensity hα0 hα1 (by norm_num)
  set C := cdUnitCost (2 / 3) 1 1 with hC
  have hC0 : 0 < C := cdUnitCost_pos (by norm_num) (by norm_num) one_pos one_pos
  have hC' : cdUnitCost (1 / 3) 1 1 = C := by
    rw [hC, cdUnitCost, cdUnitCost, mul_comm]
    norm_num
  have h11 : StrictlyPositive ![(1 : ℝ), 1] := twoSector_factorPrices_pos one_pos one_pos
  have hg0 : (cdTwoByTwo ![2 / 3, 1 / 3]).g 0 1 = C := by
    rw [TwoByTwo.g, cdTwoByTwo_c _ _ h11]; rfl
  have hg1 : (cdTwoByTwo ![2 / 3, 1 / 3]).g 1 1 = C := by
    rw [TwoByTwo.g, cdTwoByTwo_c _ _ h11, ← hC']; rfl
  have a00 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 0 ![1, 1] 0 = 2 / 3 * C := by
    simp [cdTwoByTwo, hC]
  have a01 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 0 ![1, 1] 1 = 1 / 3 * C := by
    simp [cdTwoByTwo, hC]; norm_num
  have a10 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 1 ![1, 1] 0 = 1 / 3 * C := by
    rw [← hC']; simp [cdTwoByTwo]
  have a11 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 1 ![1, 1] 1 = 2 / 3 * C := by
    rw [← hC']; simp [cdTwoByTwo]; norm_num
  have hdet : zeroProfitDet (cdTwoByTwo ![2 / 3, 1 / 3]) 1 1 = 1 / 3 * C ^ 2 := by
    rw [zeroProfitDet, a00, a01, a10, a11]; ring
  have hy1 : autarkyInflowOutputOne (cdTwoByTwo ![2 / 3, 1 / 3]) 1 (1 / 2 + 1 / 2) 1 = 1 / C := by
    rw [autarkyInflowOutputOne, a10, a11, hdet]; field_simp; norm_num
  have hy2 : autarkyInflowOutputTwo (cdTwoByTwo ![2 / 3, 1 / 3]) 1 (1 / 2 + 1 / 2) 1 = 1 / C := by
    rw [autarkyInflowOutputTwo, a00, a01, hdet]; field_simp; norm_num
  have hB : 0 < 1 / C := by positivity
  have hu := autarkyInflow_log_utility hB
  have heq := autarkyInflow_of_rel (L := 1) (Kt := 1 / 2 + 1 / 2) hM hFI hu one_pos
    (by rw [hy1]; exact hB) (by rw [hy2]; exact hB)
    (by rw [hy2, hg0, hg1]; field_simp)
  rw [hy1, hy2, hg0, hg1, div_self hC0.ne'] at heq
  have hq : 1 / C / (1 / C) = 1 := by field_simp
  -- the labour requirements are differentiable
  have hdiff : ∀ j, ∃ α, HasDerivAt (fun t => (cdTwoByTwo ![2 / 3, 1 / 3]).a j ![t, 1] 0) α 1 := by
    intro j
    have hg := TwoByTwo.unitCost_hasDerivAt hM j one_pos
    refine ⟨_, ((hg.const_mul ((![2 / 3, 1 / 3] : Fin 2 → ℝ) j)).div (hasDerivAt_id (1 : ℝ))
      one_ne_zero).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds (one_pos (α := ℝ))] with t ht
    simp only [Pi.div_apply, id, TwoByTwo.g]
    rw [cdTwoByTwo_c _ _ (twoSector_factorPrices_pos ht one_pos)]
    rfl
  obtain ⟨α₁, hα₁⟩ := hdiff 0
  obtain ⟨α₂, hα₂⟩ := hdiff 1
  have hmu : HasDerivAt (fun q : ℝ => 1 / C / q) (-C) (1 / C) :=
    ((hasDerivAt_const (1 / C) (1 / C)).div (hasDerivAt_id (1 / C)) hB.ne').congr_deriv (by
      simp only [id]; field_simp; norm_num)
  obtain ⟨p, w, r, y₁, y₂, e1, e2, e3, e4, e5, hev, p', w', r', d1, d2, d3, s1, s2, s3, dV, -⟩ :=
    problem_11_2_solved_exists hM hFI hu heq (by rwa [hq]) (by rwa [hq]) hmu (neg_neg_of_pos hC0)
  exact ⟨C, hC0, p, w, r, y₁, y₂, e1, e2, e3, e4, e5, hev, p', w', r', d1, d2, d3, s1, s2, s3, dV⟩

end Feenstra.Multinationals

set_option linter.style.longLine false
#print axioms Feenstra.Multinationals.capitalFlowNetGain
#print axioms Feenstra.Multinationals.capitalFlowForeignPayment
#print axioms Feenstra.Multinationals.capitalFlowRedistribution
#print axioms Feenstra.Multinationals.equation_11_1
#print axioms Feenstra.Multinationals.capitalFlow_welfareGain
#print axioms Feenstra.Multinationals.capitalFlow_netGain_nonneg
#print axioms Feenstra.Multinationals.capitalFlow_netGain_pos
#print axioms Feenstra.Multinationals.capitalFlow_rental_falls
#print axioms Feenstra.Multinationals.footnote_11_3
#print axioms Feenstra.Multinationals.footnote_11_3_labour_gains
#print axioms Feenstra.Multinationals.capitalFlow_sqrt_strictAnti
#print axioms Feenstra.Multinationals.capitalFlow_instance
#print axioms Feenstra.Multinationals.mundell_swap_c
#print axioms Feenstra.Multinationals.mundell_tariff_raises_rental
#print axioms Feenstra.Multinationals.mundell_rentals_differ
#print axioms Feenstra.Multinationals.mundell_tariff_instance
#print axioms Feenstra.Multinationals.mundell_inflow_reduces_trade
#print axioms Feenstra.Multinationals.mundell_inflow_instance
#print axioms Feenstra.Multinationals.mundell_diagonal_inflow
#print axioms Feenstra.Multinationals.mundell_end_state
#print axioms Feenstra.Multinationals.mundell_end_state_instance
#print axioms Feenstra.Multinationals.mundell_rental_unchanged
#print axioms Feenstra.Multinationals.verticalFactorUse
#print axioms Feenstra.Multinationals.verticalZonotope
#print axioms Feenstra.Multinationals.equation_vertical_AY
#print axioms Feenstra.Multinationals.vertical_sector2_splits
#print axioms Feenstra.Multinationals.vertical_parallelogram_iff
#print axioms Feenstra.Multinationals.vertical_parallelogram_subset_zonotope
#print axioms Feenstra.Multinationals.vertical_zonotope_strictly_larger
#print axioms Feenstra.Multinationals.vertical_zonotope_iff
#print axioms Feenstra.Multinationals.vertical_trade_pattern
#print axioms Feenstra.Multinationals.vertical_hq_export
#print axioms Feenstra.Multinationals.vertical_current_account
#print axioms Feenstra.Multinationals.footnote_11_7
#print axioms Feenstra.Multinationals.vertical_instance
#print axioms Feenstra.Multinationals.vertical_trade_pattern_instance
#print axioms Feenstra.Multinationals.equation_11_2
#print axioms Feenstra.Multinationals.equation_11_3
#print axioms Feenstra.Multinationals.horizontalExportProfit
#print axioms Feenstra.Multinationals.horizontalPlantProfit
#print axioms Feenstra.Multinationals.horizontalPlantBeatsExport
#print axioms Feenstra.Multinationals.horizontalProductCondition
#print axioms Feenstra.Multinationals.equation_11_4
#print axioms Feenstra.Multinationals.horizontalExportProfit_eq_priceProfit
#print axioms Feenstra.Multinationals.horizontal_optimal_price
#print axioms Feenstra.Multinationals.equation_11_5
#print axioms Feenstra.Multinationals.equation_11_5_prime
#print axioms Feenstra.Multinationals.equation_11_5_prime_printed_false
#print axioms Feenstra.Multinationals.equation_11_6
#print axioms Feenstra.Multinationals.equation_11_7
#print axioms Feenstra.Multinationals.equation_11_7_not_sufficient
#print axioms Feenstra.Multinationals.footnote_11_12_transport
#print axioms Feenstra.Multinationals.footnote_11_12_fixedCost
#print axioms Feenstra.Multinationals.markusenVenables_a
#print axioms Feenstra.Multinationals.markusenVenables_b
#print axioms Feenstra.Multinationals.markusenVenables_c_size
#print axioms Feenstra.Multinationals.markusenVenables_c_similar_symmetric
#print axioms Feenstra.Multinationals.markusenVenables_c_similarity_printed_false
#print axioms Feenstra.Multinationals.markusenVenables_c_similarity_11_7_printed_false
#print axioms Feenstra.Multinationals.equation_11_8
#print axioms Feenstra.Multinationals.markusenVenables_dispersion_le
#print axioms Feenstra.Multinationals.markusenVenables_dispersion_eq_half_iff
#print axioms Feenstra.Multinationals.equation_11_7_prime
#print axioms Feenstra.Multinationals.knowledgeCapitalSales
#print axioms Feenstra.Multinationals.knowledgeCapitalHorizontal
#print axioms Feenstra.Multinationals.knowledgeCapitalVertical
#print axioms Feenstra.Multinationals.knowledgeCapital_predictions_exclusive
#print axioms Feenstra.Multinationals.knowledgeCapital_horizontal_sum
#print axioms Feenstra.Multinationals.knowledgeCapital_horizontal_dispersion
#print axioms Feenstra.Multinationals.knowledgeCapital_horizontal_skill
#print axioms Feenstra.Multinationals.knowledgeCapital_vertical_sum
#print axioms Feenstra.Multinationals.knowledgeCapital_vertical_skill
#print axioms Feenstra.Multinationals.knowledgeCapital_instances
#print axioms Feenstra.Multinationals.matchingJointVentureProfit
#print axioms Feenstra.Multinationals.matchingJointVentureProfitSet
#print axioms Feenstra.Multinationals.matchingJointVentureProfitSet_scale
#print axioms Feenstra.Multinationals.equation_11_10
#print axioms Feenstra.Multinationals.matchingJointVenture_argmax_scale
#print axioms Feenstra.Multinationals.matchingJointVenture_envelope
#print axioms Feenstra.Multinationals.matchingJointVenture_convexOn
#print axioms Feenstra.Multinationals.rauchTrindadeProfit
#print axioms Feenstra.Multinationals.rauchTrindadeLaborDemand
#print axioms Feenstra.Multinationals.rauchTrindadeProfit_hasDerivAt
#print axioms Feenstra.Multinationals.rauchTrindadeLaborDemand_pos
#print axioms Feenstra.Multinationals.rauchTrindadeLaborDemand_strictAntiOn
#print axioms Feenstra.Multinationals.matchingCobbDouglas
#print axioms Feenstra.Multinationals.matchingCobbDouglas_homogeneous
#print axioms Feenstra.Multinationals.problem_11_4
#print axioms Feenstra.Multinationals.problem_11_4_isoElastic
#print axioms Feenstra.Multinationals.problem_11_4_laborDemand
#print axioms Feenstra.Multinationals.rauchTrindade_rpow_solve
#print axioms Feenstra.Multinationals.rauchTrindadeLaborDemand_lt_iff
#print axioms Feenstra.Multinationals.rauchTrindadeLaborDemand_ratio
#print axioms Feenstra.Multinationals.equation_11_11
#print axioms Feenstra.Multinationals.equation_11_11_compare
#print axioms Feenstra.Multinationals.equation_11_11_elasticity
#print axioms Feenstra.Multinationals.rauchTrindadeZbar
#print axioms Feenstra.Multinationals.rauchTrindadeProb
#print axioms Feenstra.Multinationals.equation_11_12
#print axioms Feenstra.Multinationals.equation_11_12_isoElastic
#print axioms Feenstra.Multinationals.rauchTrindade_u_le_one
#print axioms Feenstra.Multinationals.rauchTrindade_u_lt_one
#print axioms Feenstra.Multinationals.rauchTrindade_u_strictAnti
#print axioms Feenstra.Multinationals.rauchTrindadeZbar_le_half_iff
#print axioms Feenstra.Multinationals.equation_11_13
#print axioms Feenstra.Multinationals.rauchTrindadeProb_mem_Icc_iff
#print axioms Feenstra.Multinationals.rauchTrindadeProb_antitone
#print axioms Feenstra.Multinationals.rauchTrindadeLHS
#print axioms Feenstra.Multinationals.rauchTrindadeDomain
#print axioms Feenstra.Multinationals.rauchTrindadeH
#print axioms Feenstra.Multinationals.rauchTrindadeProb_zbar
#print axioms Feenstra.Multinationals.rauchTrindade_integral
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_eq
#print axioms Feenstra.Multinationals.rauchTrindadeDomain_pos
#print axioms Feenstra.Multinationals.rauchTrindadeH_nonneg
#print axioms Feenstra.Multinationals.rauchTrindadeH_pos
#print axioms Feenstra.Multinationals.rauchTrindadeH_strictAnti
#print axioms Feenstra.Multinationals.rauchTrindadeH_strictAnti_k
#print axioms Feenstra.Multinationals.rauchTrindadeDomain_u
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_eq_of_domain
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_one
#print axioms Feenstra.Multinationals.footnote_23
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_strictMonoOn
#print axioms Feenstra.Multinationals.rauchTrindadeDomain_iff_of_lt_half
#print axioms Feenstra.Multinationals.rauchTrindadeDomain_iff_of_half_le
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_continuousOn
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_unbounded
#print axioms Feenstra.Multinationals.rauchTrindade_a_ratio
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_tendsto_of_lt_half
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_tendsto_of_half_le
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_printed_false
#print axioms Feenstra.Multinationals.rauchTrindadeHomeDemand
#print axioms Feenstra.Multinationals.rauchTrindadeForeignDemand
#print axioms Feenstra.Multinationals.rauchTrindadeEquilibrium
#print axioms Feenstra.Multinationals.rauchTrindadeForeignDemand_eq
#print axioms Feenstra.Multinationals.rauchTrindadeForeignDemand_eq_LHS_mul
#print axioms Feenstra.Multinationals.equation_11_16
#print axioms Feenstra.Multinationals.equation_11_16_converse
#print axioms Feenstra.Multinationals.rauchTrindade_one_sub_prob_pos
#print axioms Feenstra.Multinationals.footnote_22
#print axioms Feenstra.Multinationals.rauchTrindade_a
#print axioms Feenstra.Multinationals.rauchTrindade_wage_lt_autarky
#print axioms Feenstra.Multinationals.rauchTrindade_u_bound
#print axioms Feenstra.Multinationals.rauchTrindade_b
#print axioms Feenstra.Multinationals.rauchTrindade_b_exists
#print axioms Feenstra.Multinationals.rauchTrindade_c_ratio
#print axioms Feenstra.Multinationals.rauchTrindade_X_mul_u
#print axioms Feenstra.Multinationals.rauchTrindade_c
#print axioms Feenstra.Multinationals.rauchTrindade_d
#print axioms Feenstra.Multinationals.rauchTrindade_d_deriv
#print axioms Feenstra.Multinationals.rauchTrindade_d_fixedZbar
#print axioms Feenstra.Multinationals.rauchTrindade_d_limit
#print axioms Feenstra.Multinationals.brecherDiazIncome
#print axioms Feenstra.Multinationals.problem_11_1
#print axioms Feenstra.Multinationals.problem_11_2
#print axioms Feenstra.Multinationals.problem_11_2_instance
#print axioms Feenstra.Multinationals.problem_11_3
#print axioms Feenstra.Multinationals.problem_11_3_endpoint
#print axioms Feenstra.Multinationals.problem_11_5_marginalProducts
#print axioms Feenstra.Multinationals.problem_11_5_a
#print axioms Feenstra.Multinationals.problem_11_5_b
#print axioms Feenstra.Multinationals.problem_11_5_instance
#print axioms Feenstra.Multinationals.problem_11_6_a
#print axioms Feenstra.Multinationals.problemF2MigrationRelPrice
#print axioms Feenstra.Multinationals.problemF2NativeWelfare
#print axioms Feenstra.Multinationals.problem_11_6_b_marketClearing
#print axioms Feenstra.Multinationals.problem_11_6_b_relSupply
#print axioms Feenstra.Multinationals.problem_11_6_b
#print axioms Feenstra.Multinationals.problem_11_6_b_instance
#print axioms Feenstra.Multinationals.rauchTrindadeLHSElasticity
#print axioms Feenstra.Multinationals.rauchTrindadeElasticity
#print axioms Feenstra.Multinationals.rauchTrindadeLHSElasticity_gt
#print axioms Feenstra.Multinationals.rauchTrindadeH_hasDerivAt
#print axioms Feenstra.Multinationals.rauchTrindadeLHS_log_hasDerivAt
#print axioms Feenstra.Multinationals.rauchTrindade_d_deriv_solved
#print axioms Feenstra.Multinationals.rauchTrindade_d_deriv_solved_exists
#print axioms Feenstra.Multinationals.rauchTrindade_d_equilibrium_solved
#print axioms Feenstra.Multinationals.rauchTrindadeElasticity_one
#print axioms Feenstra.Multinationals.rauchTrindadeLHSElasticity_eq
#print axioms Feenstra.Multinationals.rauchTrindade_d_elasticity_strictMono_k
#print axioms Feenstra.Multinationals.rauchTrindadeElasticity_le
#print axioms Feenstra.Multinationals.rauchTrindade_d_elasticity_limit
#print axioms Feenstra.Multinationals.rauchTrindade_d_deriv_solved_instance
#print axioms Feenstra.Multinationals.autarkyInflowUtility
#print axioms Feenstra.Multinationals.autarkyInflow_surplus_lt
#print axioms Feenstra.Multinationals.autarkyInflow_foc
#print axioms Feenstra.Multinationals.autarkyInflowEquilibrium
#print axioms Feenstra.Multinationals.autarkyInflowWelfare
#print axioms Feenstra.Multinationals.autarkyInflow_walras
#print axioms Feenstra.Multinationals.autarkyInflowOutputOne
#print axioms Feenstra.Multinationals.autarkyInflowOutputTwo
#print axioms Feenstra.Multinationals.autarkyInflow_rel
#print axioms Feenstra.Multinationals.autarkyInflow_of_rel
#print axioms Feenstra.Multinationals.autarkyInflow_value_le
#print axioms Feenstra.Multinationals.autarkyInflow_value_eq
#print axioms Feenstra.Multinationals.autarkyInflow_prices_of_ratio
#print axioms Feenstra.Multinationals.autarkyInflow_ratio_le
#print axioms Feenstra.Multinationals.autarkyInflow_ratio_lt
#print axioms Feenstra.Multinationals.autarkyInflow_unique
#print axioms Feenstra.Multinationals.problem_11_2_solved_global
#print axioms Feenstra.Multinationals.autarkyInflow_capital_hasDerivAt
#print axioms Feenstra.Multinationals.autarkyInflow_labour_deriv_nonpos
#print axioms Feenstra.Multinationals.autarkyInflow_price_hasDerivAt
#print axioms Feenstra.Multinationals.autarkyInflow_output_hasDerivAt
#print axioms Feenstra.Multinationals.autarkyInflow_excess_hasDerivAt
#print axioms Feenstra.Multinationals.autarkyInflow_outputs_continuousAt
#print axioms Feenstra.Multinationals.autarkyInflow_local_exists
#print axioms Feenstra.Multinationals.problem_11_2_solved
#print axioms Feenstra.Multinationals.problem_11_2_solved_exists
#print axioms Feenstra.Multinationals.autarkyInflow_log_utility
#print axioms Feenstra.Multinationals.problem_11_2_solved_instance
