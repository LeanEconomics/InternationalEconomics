/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RealExchangeRate.CESIndex

/-!
# CES technologies in the Lerner diagram: equal elasticities, and the printed "twice" claim

Feenstra (2004), Chapter 1, Appendix, p. 28.

Industry `i` has the CES production function `cesIndex γ_i σ_i L K`
`= [γ^{1/σ} L^{(σ−1)/σ} + (1−γ)^{1/σ} K^{(σ−1)/σ}]^{σ/(σ−1)}` (the Obstfeld–Rogoff index of
`RealExchangeRate.CESIndex`, elasticity of substitution `σ`). Its unit-cost function is
`cesCostFn γ σ w r = [γ w^{1−σ} + (1−γ) r^{1−σ}]^{1/(1−σ)}`:
`cesCost_eq_mul_cesPrice` writes it through the Obstfeld–Rogoff price index and
`cesCost_isLeast` proves (from `cesPrice_isLeast_cost`) that it is the least cost of one unit
of output.

The book's claims (p. 28):

* equal elasticities (and different weights) make it impossible for the isoquants to intersect
  twice. We prove more: the `1/p_i` isoquants meet at most once
  (`lerner_ces_equalSigma_isoquants`), and so do the iso-cost curves `c_i(w, r) = p_i`
  (`lerner_ces_equalSigma_isocost`), so there is no factor intensity reversal. With
  `u = w^{1−σ}`, `v = r^{1−σ}` (or `u = L^ρ`, `v = K^ρ`) both curves are straight lines.
* different elasticities and at least one intersection guarantee a second one. **False as
  printed**: `lerner_ces_twice_printed_false` gives CES technologies with `σ_1 = 1/2`,
  `σ_2 = 1/3` whose unit-value isoquants meet exactly once, at `(L, K) = (1/3, 2/3)`
  (`lerner_ces_isoquant_example`), and `lerner_ces_isocost_twice_printed_false` gives
  technologies with `σ_1 = 1/2`, `σ_2 = 3/4` whose iso-cost curves meet exactly once, at
  `(w, r) = (1/16, 81/16)` (`lerner_ces_isocost_example`). In both examples the elasticities are
  on the same side of one; the true statement for `σ_1 < 1 < σ_2` is in
  `FeenstraTwoSectorModels.LernerCESTwice`.
-/

namespace Feenstra.TwoSectorModels

open Real ObstfeldRogoff.RealExchangeRate.CESIndex

/-- The CES unit-cost function with weight `γ` on labour (wage `w`) and elasticity of
substitution `σ ≠ 1`: `[γ w^{1−σ} + (1−γ) r^{1−σ}]^{1/(1−σ)}`. -/
noncomputable def cesCostFn (γ σ w r : ℝ) : ℝ :=
  (γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ)) ^ (1 / (1 - σ))

/-- The intersections of the iso-cost curves `c_1(w, r) = p_1` and `c_2(w, r) = p_2` of two CES
industries in the positive quadrant (Feenstra, Figure 1.6). -/
def lernerCESIsocostCrossings (γ1 σ1 γ2 σ2 p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ cesCostFn γ1 σ1 q.1 q.2 = p1 ∧ cesCostFn γ2 σ2 q.1 q.2 = p2}

/-- The intersections of the unit-value isoquants `f_1(L, K) = 1/p_1` and `f_2(L, K) = 1/p_2` of
two CES industries in the positive quadrant (Feenstra, Figures 1.13–1.14). -/
def lernerCESIsoquantCrossings (γ1 σ1 γ2 σ2 p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ cesIndex γ1 σ1 q.1 q.2 = 1 / p1 ∧ cesIndex γ2 σ2 q.1 q.2 = 1 / p2}

/-- The CES unit cost through the Obstfeld–Rogoff price index (20): along the ray through
`(w, r)`, `c(w, r) = w · P(r/w)` with `P(p) = [γ + (1−γ) p^{1−σ}]^{1/(1−σ)}`. -/
theorem cesCost_eq_mul_cesPrice {γ σ w r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : σ ≠ 1)
    (hw : 0 < w) (hr : 0 ≤ r) : cesCostFn γ σ w r = w * cesPrice γ σ (r / w) := by
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hwα : 0 < w ^ (1 - σ) := rpow_pos_of_pos hw _
  have hX : 0 ≤ γ + (1 - γ) * (r / w) ^ (1 - σ) := by
    have := rpow_nonneg (div_nonneg hr hw.le) (1 - σ)
    nlinarith
  have hsplit : γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ) =
      w ^ (1 - σ) * (γ + (1 - γ) * (r / w) ^ (1 - σ)) := by
    rw [div_rpow hr hw.le]
    field_simp
  unfold cesCostFn cesPrice
  rw [hsplit, mul_rpow hwα.le hX, ← rpow_mul hw.le, mul_one_div_cancel hα, rpow_one]

/-- The CES unit-cost function is the least cost of one unit of CES output (Feenstra, (1.5),
p. 9, for CES technologies), from the Obstfeld–Rogoff duality `cesPrice_isLeast_cost`: every
interior bundle with `f(L, K) = 1` costs at least `c(w, r)`, and some interior bundle with
`f(L, K) = 1` costs exactly `c(w, r)`. -/
theorem cesCost_isLeast {γ σ w r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hw : 0 < w) (hr : 0 < r) :
    (∀ L K, 0 < L → 0 < K → cesIndex γ σ L K = 1 → cesCostFn γ σ w r ≤ w * L + r * K) ∧
      ∃ L K, 0 < L ∧ 0 < K ∧ cesIndex γ σ L K = 1 ∧ w * L + r * K = cesCostFn γ σ w r := by
  have hp : 0 < r / w := div_pos hr hw
  obtain ⟨hmin, hone, hcost⟩ := cesPrice_isLeast_cost hγ0 hγ1 hσ hσ1 hp
  rw [cesCost_eq_mul_cesPrice hγ0.le hγ1.le hσ1 hw hr.le]
  have hP := cesPrice_pos (θ := σ) hγ0 hγ1 hp
  have hD := cesDenom_pos (θ := σ) hγ0 hγ1 hp
  refine ⟨fun L K hL hK h1 => ?_, ?_⟩
  · have := hmin L K hL hK h1
    have e : w * L + r * K = w * (L + r / w * K) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this hw.le
  · refine ⟨cesDemandT γ σ (r / w) (cesPrice γ σ (r / w)),
      cesDemandN γ σ (r / w) (cesPrice γ σ (r / w)), ?_, ?_, hone, ?_⟩
    · unfold cesDemandT
      positivity
    · unfold cesDemandN
      have : 0 < 1 - γ := by linarith
      have := rpow_pos_of_pos hp (-σ)
      positivity
    · have e : w * cesDemandT γ σ (r / w) (cesPrice γ σ (r / w)) +
          r * cesDemandN γ σ (r / w) (cesPrice γ σ (r / w)) =
          w * (cesDemandT γ σ (r / w) (cesPrice γ σ (r / w)) +
            r / w * cesDemandN γ σ (r / w) (cesPrice γ σ (r / w))) := by
        field_simp
      rw [e, hcost]

/-- On the iso-cost curve `c(w, r) = p`, the variables `u = w^{1−σ}`, `v = r^{1−σ}` satisfy the
linear equation `γ u + (1−γ) v = p^{1−σ}`. -/
theorem cesCost_eq_linear {γ σ w r p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : σ ≠ 1)
    (hw : 0 < w) (hr : 0 < r) (h : cesCostFn γ σ w r = p) :
    γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ) = p ^ (1 - σ) := by
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hX : 0 ≤ γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ) := by
    have := rpow_pos_of_pos hw (1 - σ)
    have := rpow_pos_of_pos hr (1 - σ)
    nlinarith
  rw [← h, cesCostFn, one_div, rpow_inv_rpow hX hα]

/-- On the isoquant `f(L, K) = y` of a CES technology, `u = L^ρ`, `v = K^ρ` with
`ρ = (σ−1)/σ` satisfy the linear equation `γ^{1/σ} u + (1−γ)^{1/σ} v = y^ρ`. -/
theorem cesIndex_eq_linear {γ σ L K y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ0 : 0 < σ)
    (hσ : σ ≠ 1) (hL : 0 < L) (hK : 0 < K) (h : cesIndex γ σ L K = y) :
    γ ^ (1 / σ) * L ^ ((σ - 1) / σ) + (1 - γ) ^ (1 / σ) * K ^ ((σ - 1) / σ) =
      y ^ ((σ - 1) / σ) := by
  have hρ : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hσ) hσ0.ne'
  have hX : 0 ≤ γ ^ (1 / σ) * L ^ ((σ - 1) / σ) + (1 - γ) ^ (1 / σ) * K ^ ((σ - 1) / σ) := by
    have := rpow_nonneg hγ0 (1 / σ)
    have := rpow_nonneg (sub_nonneg.mpr hγ1) (1 / σ)
    have := rpow_pos_of_pos hL ((σ - 1) / σ)
    have := rpow_pos_of_pos hK ((σ - 1) / σ)
    positivity
  have he : σ / (σ - 1) = ((σ - 1) / σ)⁻¹ := (inv_div _ _).symm
  rw [← h, cesIndex, he, rpow_inv_rpow hX hρ]

/-- Two straight lines `g_i u + h_i v = P_i` with `g_1 h_2 − g_2 h_1 ≠ 0` meet at most once. -/
theorem cesCost_linear_unique {g1 h1 g2 h2 P1 P2 u v u' v' : ℝ} (hh1 : h1 ≠ 0)
    (hdet : g1 * h2 - g2 * h1 ≠ 0) (e1 : g1 * u + h1 * v = P1) (e2 : g2 * u + h2 * v = P2)
    (e1' : g1 * u' + h1 * v' = P1) (e2' : g2 * u' + h2 * v' = P2) : u = u' ∧ v = v' := by
  have hu : (u - u') * (g1 * h2 - g2 * h1) = 0 := by
    linear_combination h2 * e1 - h1 * e2 - h2 * e1' + h1 * e2'
  have hu' : u = u' := by
    rcases mul_eq_zero.mp hu with h | h
    · linarith
    · exact absurd h hdet
  refine ⟨hu', ?_⟩
  subst hu'
  have hv : h1 * (v - v') = 0 := by linear_combination e1 - e1'
  rcases mul_eq_zero.mp hv with h | h
  · exact absurd h hh1
  · linarith

/-- Feenstra, p. 28: "if the elasticities are the same across industries, then it is impossible
for the isoquants to intersect twice". For CES technologies with a common elasticity `σ ≠ 1`
and different weights `γ_1 ≠ γ_2`, the iso-cost curves `c_1(w, r) = p_1`, `c_2(w, r) = p_2`
meet at most once: the zero-profit conditions have at most one solution, so there is no factor
intensity reversal. -/
theorem lerner_ces_equalSigma_isocost {γ1 γ2 σ p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hne : γ1 ≠ γ2) (hσ : σ ≠ 1) :
    (lernerCESIsocostCrossings γ1 σ γ2 σ p1 p2).Subsingleton := by
  rintro ⟨w, r⟩ ⟨hw, hr, h1, h2⟩ ⟨w', r'⟩ ⟨hw', hr', h1', h2'⟩
  simp only at hw hr h1 h2 hw' hr' h1' h2'
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hdet : γ1 * (1 - γ2) - γ2 * (1 - γ1) ≠ 0 := by
    intro h
    apply hne
    linarith
  obtain ⟨hu, hv⟩ := cesCost_linear_unique (by linarith) hdet
    (cesCost_eq_linear hγ1.le hγ1'.le hσ hw hr h1) (cesCost_eq_linear hγ2.le hγ2'.le hσ hw hr h2)
    (cesCost_eq_linear hγ1.le hγ1'.le hσ hw' hr' h1')
    (cesCost_eq_linear hγ2.le hγ2'.le hσ hw' hr' h2')
  rw [rpow_left_injOn hα hw.le hw'.le hu, rpow_left_injOn hα hr.le hr'.le hv]

/-- Feenstra, p. 28: with a common elasticity of substitution `σ` (`0 < σ`, `σ ≠ 1`) and
different weights, the unit-value isoquants `f_1(L, K) = 1/p_1`, `f_2(L, K) = 1/p_2` of two CES
technologies meet at most once. -/
theorem lerner_ces_equalSigma_isoquants {γ1 γ2 σ p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hne : γ1 ≠ γ2) (hσ0 : 0 < σ) (hσ : σ ≠ 1) :
    (lernerCESIsoquantCrossings γ1 σ γ2 σ p1 p2).Subsingleton := by
  rintro ⟨L, K⟩ ⟨hL, hK, h1, h2⟩ ⟨L', K'⟩ ⟨hL', hK', h1', h2'⟩
  simp only at hL hK h1 h2 hL' hK' h1' h2'
  have hρ : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hσ) hσ0.ne'
  have hs : 1 / σ ≠ 0 := one_div_ne_zero hσ0.ne'
  have hc1 : 0 < 1 - γ1 := by linarith
  have hc2 : 0 < 1 - γ2 := by linarith
  have hdet : γ1 ^ (1 / σ) * (1 - γ2) ^ (1 / σ) - γ2 ^ (1 / σ) * (1 - γ1) ^ (1 / σ) ≠ 0 := by
    intro h
    rw [← mul_rpow hγ1.le hc2.le, ← mul_rpow hγ2.le hc1.le, sub_eq_zero] at h
    have := rpow_left_injOn hs (mul_nonneg hγ1.le hc2.le) (mul_nonneg hγ2.le hc1.le) h
    apply hne
    linarith
  obtain ⟨hu, hv⟩ := cesCost_linear_unique (rpow_pos_of_pos hc1 _).ne' hdet
    (cesIndex_eq_linear hγ1.le hγ1'.le hσ0 hσ hL hK h1)
    (cesIndex_eq_linear hγ2.le hγ2'.le hσ0 hσ hL hK h2)
    (cesIndex_eq_linear hγ1.le hγ1'.le hσ0 hσ hL' hK' h1')
    (cesIndex_eq_linear hγ2.le hγ2'.le hσ0 hσ hL' hK' h2')
  rw [rpow_left_injOn hρ hL.le hL'.le hu, rpow_left_injOn hρ hK.le hK'.le hv]

/-- The isoquant counterexample: CES technologies with weights and elasticities
`(γ_1, σ_1) = (1/2, 1/2)` and `(γ_2, σ_2) = (1/3, 1/3)` at prices `p = (9/8, 1)`. With
`u = 1/L`, `v = 1/K` the `1/p_1` isoquant is the line `u + v = 9/2` and the `1/p_2` isoquant is
the ellipse `u² + 8v² = 27`; in the positive quadrant they meet only at `(u, v) = (3, 3/2)`,
i.e. `(L, K) = (1/3, 2/3)` (the other root `(5, −1/2)` is outside). -/
theorem lerner_ces_isoquant_example :
    lernerCESIsoquantCrossings (1 / 2) (1 / 2) (1 / 3) (1 / 3) (9 / 8) 1 =
      {((1 : ℝ) / 3, (2 : ℝ) / 3)} := by
  ext ⟨L, K⟩
  simp only [lernerCESIsoquantCrossings, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq, cesIndex]
  norm_num
  constructor
  · rintro ⟨hL, hK, h1, h2⟩
    rw [rpow_neg_one, rpow_neg_one, rpow_neg_one, inv_eq_iff_eq_inv] at h1
    norm_num at h1
    have hY : 0 < 1 / 27 * (L ^ 2)⁻¹ + 8 / 27 * (K ^ 2)⁻¹ := by positivity
    have hY1 : 1 / 27 * (L ^ 2)⁻¹ + 8 / 27 * (K ^ 2)⁻¹ = 1 := by
      have h1mem : (1 : ℝ) ∈ {y : ℝ | 0 ≤ y} := by simp
      exact rpow_left_injOn (show (-(1 / 2) : ℝ) ≠ 0 by norm_num) hY.le h1mem
        (h2.trans (one_rpow _).symm)
    set u := L⁻¹ with hu
    set v := K⁻¹ with hv
    have hu0 : 0 < u := inv_pos.mpr hL
    have hv0 : 0 < v := inv_pos.mpr hK
    rw [← inv_pow, ← inv_pow, ← hu, ← hv] at hY1
    have hsum : u + v = 9 / 2 := by linarith
    have hv' : v = 9 / 2 - u := by linarith
    rw [hv'] at hY1 hv0
    have hq : (u - 3) * (u - 5) = 0 := by nlinarith
    have hu3 : u = 3 := by
      rcases mul_eq_zero.mp hq with h | h
      · linarith
      · linarith
    refine ⟨?_, ?_⟩
    · rw [← inv_inv L, ← hu, hu3]
      norm_num
    · rw [← inv_inv K, ← hv, hv', hu3]
      norm_num
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Feenstra, p. 28, **false as printed**: "if the elasticities of substitution differ across
industries … and the `1/p_i` isoquants intersect at least once, then … they intersect twice."
The CES technologies `(γ, σ) = (1/2, 1/2)` and `(1/3, 1/3)` with `p = (9/8, 1)` have different
elasticities and isoquants that meet exactly once (`lerner_ces_isoquant_example`). -/
theorem lerner_ces_twice_printed_false :
    ¬ (∀ γ1 σ1 γ2 σ2 p1 p2 : ℝ, 0 < γ1 → γ1 < 1 → 0 < γ2 → γ2 < 1 → 0 < σ1 → σ1 ≠ 1 →
      0 < σ2 → σ2 ≠ 1 → σ1 ≠ σ2 → 0 < p1 → 0 < p2 →
      (lernerCESIsoquantCrossings γ1 σ1 γ2 σ2 p1 p2).Nonempty →
      ∃ q ∈ lernerCESIsoquantCrossings γ1 σ1 γ2 σ2 p1 p2,
        ∃ q' ∈ lernerCESIsoquantCrossings γ1 σ1 γ2 σ2 p1 p2, q ≠ q') := by
  intro h
  obtain ⟨q, hq, q', hq', hne⟩ := h (1 / 2) (1 / 2) (1 / 3) (1 / 3) (9 / 8) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lerner_ces_isoquant_example]; exact Set.singleton_nonempty _)
  rw [lerner_ces_isoquant_example, Set.mem_singleton_iff] at hq hq'
  exact hne (hq.trans hq'.symm)

/-- The iso-cost counterexample: CES unit costs `(γ_1, σ_1) = (1/4, 1/2)` and
`(γ_2, σ_2) = (1/2, 3/4)` at prices `p = (49/16, 1)`. With `x = w^{1/4}`, `y = r^{1/4}` the curve
`c_1 = p_1` is the ellipse `x² + 3y² = 7` and `c_2 = p_2` is the line `x + y = 2`; in the
positive quadrant they meet only at `(x, y) = (1/2, 3/2)`, i.e. `(w, r) = (1/16, 81/16)` (the
other root `(5/2, −1/2)` is outside). -/
theorem lerner_ces_isocost_example :
    lernerCESIsocostCrossings (1 / 4) (1 / 2) (1 / 2) (3 / 4) (49 / 16) 1 =
      {((1 : ℝ) / 16, (81 : ℝ) / 16)} := by
  ext ⟨w, r⟩
  simp only [lernerCESIsocostCrossings, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hw, hr, h1, h2⟩
    have e1 := cesCost_eq_linear (by norm_num) (by norm_num) (by norm_num) hw hr h1
    have e2 := cesCost_eq_linear (by norm_num) (by norm_num) (by norm_num) hw hr h2
    norm_num at e1 e2
    -- `x = w^{1/4}`, `y = r^{1/4}`; `w^{1/2} = x²`
    set x := w ^ (1 / 4 : ℝ) with hx
    set y := r ^ (1 / 4 : ℝ) with hy
    have hx0 : 0 < x := rpow_pos_of_pos hw _
    have hy0 : 0 < y := rpow_pos_of_pos hr _
    have hwx : w ^ (1 / 2 : ℝ) = x ^ 2 := by
      rw [hx, ← rpow_natCast, ← rpow_mul hw.le]
      norm_num
    have hry : r ^ (1 / 2 : ℝ) = y ^ 2 := by
      rw [hy, ← rpow_natCast, ← rpow_mul hr.le]
      norm_num
    have hw4 : w = x ^ 4 := by
      rw [hx, ← rpow_natCast, ← rpow_mul hw.le]
      norm_num
    have hr4 : r = y ^ 4 := by
      rw [hy, ← rpow_natCast, ← rpow_mul hr.le]
      norm_num
    rw [hwx, hry] at e1
    have hy' : y = 2 - x := by linarith
    rw [hy'] at e1 hy0
    have hq : (2 * x - 1) * (2 * x - 5) = 0 := by nlinarith
    have hx1 : x = 1 / 2 := by
      rcases mul_eq_zero.mp hq with h | h
      · linarith
      · linarith
    refine ⟨?_, ?_⟩
    · rw [hw4, hx1]
      norm_num
    · rw [hr4, hy', hx1]
      norm_num
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;>
    · unfold cesCostFn
      norm_num

/-- Feenstra, p. 28, **false as printed** for the iso-cost curves of Figure 1.6 ("under exactly
the same conditions, the iso-cost lines … intersect twice"): the CES unit costs
`(γ, σ) = (1/4, 1/2)` and `(1/2, 3/4)` with `p = (49/16, 1)` have different elasticities and
iso-cost curves that meet exactly once (`lerner_ces_isocost_example`). -/
theorem lerner_ces_isocost_twice_printed_false :
    ¬ (∀ γ1 σ1 γ2 σ2 p1 p2 : ℝ, 0 < γ1 → γ1 < 1 → 0 < γ2 → γ2 < 1 → 0 < σ1 → σ1 ≠ 1 →
      0 < σ2 → σ2 ≠ 1 → σ1 ≠ σ2 → 0 < p1 → 0 < p2 →
      (lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2).Nonempty →
      ∃ q ∈ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2,
        ∃ q' ∈ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2, q ≠ q') := by
  intro h
  obtain ⟨q, hq, q', hq', hne⟩ := h (1 / 4) (1 / 2) (1 / 2) (3 / 4) (49 / 16) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lerner_ces_isocost_example]; exact Set.singleton_nonempty _)
  rw [lerner_ces_isocost_example, Set.mem_singleton_iff] at hq hq'
  exact hne (hq.trans hq'.symm)

end Feenstra.TwoSectorModels
