/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Factor intensity reversals: which cone, which factor prices

Feenstra (2004), *Advanced International Trade*, Chapter 1, "Factor Intensity Reversals",
pp. 24–25 (Figures 1.6 and 1.12).

With a factor intensity reversal (FIR) the zero-profit conditions `c_i(w, r) = p_i`, `i = 1, 2`,
have two solutions `A = (w_A, r_A)` and `B = (w_B, r_B)`. At each solution every good has a
cost-minimising technique (input vector per unit of output): `a_i` at `A`, `b_i` at `B`. We use
only what cost minimisation gives: each technique breaks even at its own factor prices and
costs at least `p_i` at the other solution's factor prices (the other technique is feasible).

From these four inequalities alone we prove:

* `fir_factorPrices_opposite`: two distinct solutions have `w` and `r` moving in opposite
  directions (they lie on one downward-sloping iso-cost curve);
* `fir_cones_ordered`: if `w_A < w_B`, every technique at `A` is at least as labour-intensive as
  every technique at `B`, so cone `A` lies on the labour-abundant side of cone `B`
  (Figure 1.12);
* `fir_laborAbundant_lowWage` (the claim on pp. 24–25): an endowment in cone `A` that is more
  labour-abundant than some technique of cone `B` gets the low wage and the high rental,
  `w_A < w_B` and `r_A > r_B`; `fir_capitalAbundant_highWage` is the mirror statement for a
  capital-abundant endowment in cone `B`.

`fir_instance` shows that the hypotheses hold for the activity-analysis technology of
`FeenstraTwoSectorModels.FIROutputs` (Problem 1.5).
-/

namespace Feenstra.TwoSectorModels

/-- Helper for the FIR inequalities: cost minimisation at the second solution together with
zero profit at the first gives `(w_A − w_B) a_iL + (r_A − r_B) a_iK ≤ 0`. -/
theorem fir_revealed_le {wA rA wB rB aL aK p : ℝ} (hz : wA * aL + rA * aK = p)
    (hmin : p ≤ wB * aL + rB * aK) : (wA - wB) * aL + (rA - rB) * aK ≤ 0 := by
  nlinarith

/-- Feenstra, p. 24 (Figure 1.6): two distinct solutions `A ≠ B` of the zero-profit conditions,
each with its cost-minimising techniques, have factor prices moving in opposite directions:
`w_A < w_B ↔ r_B < r_A`. Only good 1's techniques are needed. -/
theorem fir_factorPrices_opposite {wA rA wB rB aL aK bL bK p : ℝ} (haL : 0 < aL) (haK : 0 < aK)
    (hbL : 0 < bL) (hbK : 0 < bK) (hzA : wA * aL + rA * aK = p) (hzB : wB * bL + rB * bK = p)
    (hminA : p ≤ wA * bL + rA * bK) (hminB : p ≤ wB * aL + rB * aK)
    (hne : (wA, rA) ≠ (wB, rB)) : (wA < wB ∧ rB < rA) ∨ (wB < wA ∧ rA < rB) := by
  have hE := fir_revealed_le hzA hminB
  have hF := fir_revealed_le hzB hminA
  rcases lt_trichotomy wA wB with h | h | h
  · left
    refine ⟨h, ?_⟩
    by_contra hr
    replace hr := not_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr h) hbL, mul_nonneg (sub_nonneg.mpr hr) hbK.le]
  · subst h
    have h1 : (rA - rB) * aK ≤ 0 := by linarith
    have h2 : (rB - rA) * bK ≤ 0 := by linarith
    have h3 : rA - rB ≤ 0 := by
      by_contra h4
      replace h4 := not_le.mp h4
      nlinarith [mul_pos h4 haK]
    have h4 : rB - rA ≤ 0 := by
      by_contra h5
      replace h5 := not_le.mp h5
      nlinarith [mul_pos h5 hbK]
    exact absurd (by rw [show rA = rB by linarith]) hne
  · right
    refine ⟨h, ?_⟩
    by_contra hr
    replace hr := not_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr h) haL, mul_nonneg (sub_nonneg.mpr hr) haK.le]

/-- Feenstra, Figure 1.12, p. 24: the cones are ordered by factor intensity. If `w_A < w_B`
(so `r_A > r_B`), every cost-minimising technique `a_i` at `A` is at least as labour-intensive
as every technique `b_j` at `B`: `b_jL / b_jK ≤ a_iL / a_iK`, written without division. -/
theorem fir_cones_ordered {wA rA wB rB : ℝ} {aL aK bL bK p : Fin 2 → ℝ}
    (haK : ∀ i, 0 < aK i) (hbK : ∀ i, 0 < bK i)
    (hzA : ∀ i, wA * aL i + rA * aK i = p i) (hzB : ∀ i, wB * bL i + rB * bK i = p i)
    (hminA : ∀ i, p i ≤ wA * bL i + rA * bK i) (hminB : ∀ i, p i ≤ wB * aL i + rB * aK i)
    (hw : wA < wB) (hr : rB < rA) (i j : Fin 2) : bL j * aK i ≤ aL i * bK j := by
  have hE := fir_revealed_le (hzA i) (hminB i)
  have hF := fir_revealed_le (hzB j) (hminA j)
  -- `E`: `(rA - rB) aK_i ≤ (wB - wA) aL_i`;  `F`: `(wB - wA) bL_j ≤ (rA - rB) bK_j`.
  have hdw : 0 < wB - wA := by linarith
  have hdr : 0 < rA - rB := by linarith
  have h1 : (wB - wA) * bL j * aK i ≤ (rA - rB) * bK j * aK i :=
    mul_le_mul_of_nonneg_right (by linarith) (haK i).le
  have h2 : (rA - rB) * aK i * bK j ≤ (wB - wA) * aL i * bK j :=
    mul_le_mul_of_nonneg_right (by linarith) (hbK j).le
  have h3 : (wB - wA) * (bL j * aK i) ≤ (wB - wA) * (aL i * bK j) := by nlinarith
  exact le_of_mul_le_mul_left h3 hdw

/-- Feenstra, "Factor Intensity Reversals", pp. 24–25 (Figure 1.12): a labour-abundant economy
in cone `A` has the low wage and the high rental. The endowment `(L, K) = y_1 a_1 + y_2 a_2`
(`y ≥ 0`) lies in cone `A`, and it is more labour-abundant than some technique `b_j` of
cone `B` (`L / K > b_jL / b_jK`). Then `w_A < w_B` and `r_A > r_B`: factor prices depend on
endowments across cones. -/
theorem fir_laborAbundant_lowWage {wA rA wB rB : ℝ} {aL aK bL bK p y : Fin 2 → ℝ}
    (haL : ∀ i, 0 < aL i) (haK : ∀ i, 0 < aK i) (hbL : ∀ i, 0 < bL i) (hbK : ∀ i, 0 < bK i)
    (hzA : ∀ i, wA * aL i + rA * aK i = p i) (hzB : ∀ i, wB * bL i + rB * bK i = p i)
    (hminA : ∀ i, p i ≤ wA * bL i + rA * bK i) (hminB : ∀ i, p i ≤ wB * aL i + rB * aK i)
    (hne : (wA, rA) ≠ (wB, rB)) (hy : ∀ i, 0 ≤ y i) {L K : ℝ}
    (hL : L = y 0 * aL 0 + y 1 * aL 1) (hK : K = y 0 * aK 0 + y 1 * aK 1)
    (habund : ∃ j, K * bL j < L * bK j) : wA < wB ∧ rB < rA := by
  rcases fir_factorPrices_opposite (haL 0) (haK 0) (hbL 0) (hbK 0) (hzA 0) (hzB 0) (hminA 0)
    (hminB 0) hne with h | h
  · exact h
  · exfalso
    obtain ⟨j, hj⟩ := habund
    have hE0 := fir_revealed_le (hzA 0) (hminB 0)
    have hE1 := fir_revealed_le (hzA 1) (hminB 1)
    have hF := fir_revealed_le (hzB j) (hminA j)
    have hdw : 0 < wA - wB := by linarith
    have hdr : 0 < rB - rA := by linarith
    -- summing `E_i` over the endowment: `(wA - wB) L ≤ (rB - rA) K`
    have hsum : (wA - wB) * L ≤ (rB - rA) * K := by
      rw [hL, hK]
      nlinarith [mul_nonneg (hy 0) (neg_nonneg.mpr hE0), mul_nonneg (hy 1) (neg_nonneg.mpr hE1)]
    have hK0 : 0 ≤ K := by
      rw [hK]
      nlinarith [mul_nonneg (hy 0) (haK 0).le, mul_nonneg (hy 1) (haK 1).le]
    -- `F_j`: `(rB - rA) bK_j ≤ (wA - wB) bL_j`
    have h1 : (wA - wB) * L * bK j ≤ (rB - rA) * K * bK j :=
      mul_le_mul_of_nonneg_right hsum (hbK j).le
    have h2 : (rB - rA) * bK j * K ≤ (wA - wB) * bL j * K :=
      mul_le_mul_of_nonneg_right (by linarith) hK0
    have h3 : (wA - wB) * (L * bK j) ≤ (wA - wB) * (K * bL j) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 hdw
    linarith

/-- Feenstra, p. 25 (Figure 1.12): the mirror statement. A capital-abundant economy in cone `B`
(its endowment `y_1 b_1 + y_2 b_2` is more capital-abundant than some technique `a_j` of
cone `A`) has the high wage and the low rental: `w_A < w_B` and `r_B < r_A`. -/
theorem fir_capitalAbundant_highWage {wA rA wB rB : ℝ} {aL aK bL bK p y : Fin 2 → ℝ}
    (haL : ∀ i, 0 < aL i) (haK : ∀ i, 0 < aK i) (hbL : ∀ i, 0 < bL i) (hbK : ∀ i, 0 < bK i)
    (hzA : ∀ i, wA * aL i + rA * aK i = p i) (hzB : ∀ i, wB * bL i + rB * bK i = p i)
    (hminA : ∀ i, p i ≤ wA * bL i + rA * bK i) (hminB : ∀ i, p i ≤ wB * aL i + rB * aK i)
    (hne : (wA, rA) ≠ (wB, rB)) (hy : ∀ i, 0 ≤ y i) {L K : ℝ}
    (hL : L = y 0 * bL 0 + y 1 * bL 1) (hK : K = y 0 * bK 0 + y 1 * bK 1)
    (habund : ∃ j, L * aK j < K * aL j) : wA < wB ∧ rB < rA := by
  -- Swap the roles of labour and capital: cone `B` is labour-abundant in `(K, L)` terms.
  have hne' : (rB, wB) ≠ (rA, wA) := by
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2.symm, h.1.symm⟩
  have := fir_laborAbundant_lowWage (wA := rB) (rA := wB) (wB := rA) (rB := wA)
    (aL := bK) (aK := bL) (bL := aK) (bK := aL) (p := p) (y := y) hbK hbL haK haL
    (fun i => by linarith [hzB i]) (fun i => by linarith [hzA i])
    (fun i => by linarith [hminB i]) (fun i => by linarith [hminA i]) hne' hy hK hL habund
  exact ⟨this.2, this.1⟩

/-- Non-vacuity of the FIR hypotheses: the activity-analysis technology of Problem 1.5
(`FeenstraTwoSectorModels.FIROutputs`) with `p = (5/9, 1)`. Good 1 uses `(1, 1)` per unit at
both solutions; good 2 uses `(3, 1)` at `A = (2/9, 1/3)` and `(1, 3)` at `B = (1/3, 2/9)`. The
endowment `(3, 2) = (3/2)(1, 1) + (1/2)(3, 1)` lies in cone `A` and is more labour-abundant
than `(1, 3)`, so the conclusion `w_A = 2/9 < 1/3 = w_B` applies. -/
theorem fir_instance :
    let aL : Fin 2 → ℝ := ![1, 3]
    let aK : Fin 2 → ℝ := ![1, 1]
    let bL : Fin 2 → ℝ := ![1, 1]
    let bK : Fin 2 → ℝ := ![1, 3]
    let p : Fin 2 → ℝ := ![5 / 9, 1]
    let y : Fin 2 → ℝ := ![3 / 2, 1 / 2]
    (∀ i, 0 < aL i) ∧ (∀ i, 0 < aK i) ∧ (∀ i, 0 < bL i) ∧ (∀ i, 0 < bK i) ∧
    (∀ i, (2 / 9 : ℝ) * aL i + 1 / 3 * aK i = p i) ∧
    (∀ i, (1 / 3 : ℝ) * bL i + 2 / 9 * bK i = p i) ∧
    (∀ i, p i ≤ (2 / 9 : ℝ) * bL i + 1 / 3 * bK i) ∧
    (∀ i, p i ≤ (1 / 3 : ℝ) * aL i + 2 / 9 * aK i) ∧
    ((2 / 9 : ℝ), (1 / 3 : ℝ)) ≠ ((1 / 3 : ℝ), (2 / 9 : ℝ)) ∧ (∀ i, 0 ≤ y i) ∧
    (3 : ℝ) = y 0 * aL 0 + y 1 * aL 1 ∧ (2 : ℝ) = y 0 * aK 0 + y 1 * aK 1 ∧
    (∃ j, (2 : ℝ) * bL j < 3 * bK j) := by
  intro aL aK bL bK p y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1, ?_⟩⟩
  all_goals norm_num [Fin.forall_fin_two, aL, aK, bL, bK, p, y]

end Feenstra.TwoSectorModels
