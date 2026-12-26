/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.StolperSamuelson
import FeenstraTwoSectorModels.FactorPrices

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
