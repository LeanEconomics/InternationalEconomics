/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.LernerCES
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# CES technologies with elasticities on opposite sides of one: two crossings

Feenstra (2004), Chapter 1, Appendix, p. 28: the corrected form of the claim refuted in
`FeenstraTwoSectorModels.LernerCES` ("different elasticities and one intersection guarantee a
second one").

Along the ray `r/w = e^s`, the log unit cost of a CES industry is
`cesLogRay γ σ s = (1/(1−σ)) log(γ + (1−γ) e^{(1−σ)s})`, and `c(w, r) = w exp(cesLogRay γ σ s)`
(`cesCost_eq_exp_logRay`). Its derivative is the capital share `θ_K(s)` (`cesShare`), which
rises with `s` when `σ < 1` and falls when `σ > 1`. The iso-cost curves `c_1 = p_1`, `c_2 = p_2`
meet exactly where the gap `G(s) = cesLogRay_1(s) − cesLogRay_2(s)` equals `log p_1 − log p_2`,
one crossing for each such `s` (`lernerCES_mem_crossings_iff`).

When `σ_1 < 1 < σ_2`:

* `G' = θ_{1K} − θ_{2K}` is strictly increasing, so `G` is strictly convex
  (`lernerCESGap_strictConvexOn`) and the curves meet at most twice;
* `G(s) ≥ s + C_1` and `G(s) ≥ −s + C_2` (`lernerCESGap_ge_right`, `lernerCESGap_ge_left`),
  so `G → ∞` at both ends.

Hence (`lerner_ces_twice`): if the curves cross, in the sense that some point of the iso-cost
curve of industry 1 lies strictly on the far side of the curve of industry 2
(`c_1(w, r) = p_1`, `c_2(w, r) > p_2`), they meet **exactly twice**; if they only touch, they meet
at most once (`lerner_ces_touch_atMostOne`). `lerner_ces_twice_corrected` combines the two: an
intersection is either one of exactly two, or a single point of tangency.
`lerner_ces_twice_instance` shows that the crossing hypothesis holds for
`(γ, σ) = (1/2, 1/2)` and `(1/2, 2)` with `p = (1, 1/2)`.
-/

namespace Feenstra.TwoSectorModels

open Real Set ObstfeldRogoff.RealExchangeRate.CESIndex

/-- The log CES unit cost along the ray `r/w = e^s` (per unit wage):
`(1/(1−σ)) log(γ + (1−γ) e^{(1−σ)s})`. -/
noncomputable def cesLogRay (γ σ s : ℝ) : ℝ :=
  1 / (1 - σ) * log (γ + (1 - γ) * exp ((1 - σ) * s))

/-- The capital share of cost along the ray `r/w = e^s`:
`θ_K = (1−γ) e^{(1−σ)s} / (γ + (1−γ) e^{(1−σ)s})`. -/
noncomputable def cesShare (γ σ s : ℝ) : ℝ :=
  (1 - γ) * exp ((1 - σ) * s) / (γ + (1 - γ) * exp ((1 - σ) * s))

/-- The gap between the log unit costs of two CES industries along the ray `r/w = e^s`. -/
noncomputable def lernerCESGap (γ1 σ1 γ2 σ2 s : ℝ) : ℝ := cesLogRay γ1 σ1 s - cesLogRay γ2 σ2 s

/-- The argument `γ + (1−γ) e^{(1−σ)s}` of the log CES cost is positive. -/
theorem cesLogRay_arg_pos {γ σ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < γ + (1 - γ) * exp ((1 - σ) * s) := by
  have : 0 < 1 - γ := by linarith
  positivity

/-- The CES unit cost along a ray: `c(w, r) = w exp(cesLogRay γ σ (log (r/w)))`. -/
theorem cesCost_eq_exp_logRay {γ σ w r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 1)
    (hw : 0 < w) (hr : 0 < r) :
    cesCostFn γ σ w r = w * exp (cesLogRay γ σ (log (r / w))) := by
  rw [cesCost_eq_mul_cesPrice hγ0.le hγ1.le hσ hw hr.le]
  congr 1
  have hX := cesLogRay_arg_pos (σ := σ) (s := log (r / w)) hγ0 hγ1
  have hpr : cesPrice γ σ (r / w) =
      (γ + (1 - γ) * exp ((1 - σ) * log (r / w))) ^ (1 / (1 - σ)) := by
    unfold cesPrice
    rw [mul_comm (1 - σ), exp_mul, exp_log (div_pos hr hw)]
  rw [hpr, cesLogRay, ← log_rpow hX, exp_log (rpow_pos_of_pos hX _)]

/-- The point `(w, w e^s)` of the ray `r/w = e^s` has unit cost `w exp(cesLogRay γ σ s)`. -/
theorem cesCost_ray_point {γ σ w s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 1) (hw : 0 < w) :
    cesCostFn γ σ w (w * exp s) = w * exp (cesLogRay γ σ s) := by
  rw [cesCost_eq_exp_logRay hγ0 hγ1 hσ hw (mul_pos hw (exp_pos s)),
    mul_div_cancel_left₀ _ hw.ne', log_exp]

/-- The derivative of the log unit cost along the ray is the capital share (Shephard's lemma in
logs): `d cesLogRay / ds = θ_K(s)`. -/
theorem cesLogRay_hasDerivAt {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 1) (s : ℝ) :
    HasDerivAt (cesLogRay γ σ) (cesShare γ σ s) s := by
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hX := cesLogRay_arg_pos (σ := σ) (s := s) hγ0 hγ1
  have h1 : HasDerivAt (fun s => (1 - σ) * s) (1 - σ) s := by
    simpa using (hasDerivAt_id s).const_mul (1 - σ)
  have h2 : HasDerivAt (fun s => γ + (1 - γ) * exp ((1 - σ) * s))
      ((1 - γ) * (exp ((1 - σ) * s) * (1 - σ))) s :=
    ((h1.exp).const_mul (1 - γ)).const_add γ
  have h3 := (h2.log hX.ne').const_mul (1 / (1 - σ))
  change HasDerivAt (fun s => 1 / (1 - σ) * log (γ + (1 - γ) * exp ((1 - σ) * s))) _ s
  convert h3 using 1
  unfold cesShare
  field_simp

/-- The capital share rises along the ray when `σ < 1`. -/
theorem cesShare_strictMono {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ < 1) :
    StrictMono (cesShare γ σ) := by
  intro a b hab
  have he : exp ((1 - σ) * a) < exp ((1 - σ) * b) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (by linarith))
  have hXa := cesLogRay_arg_pos (σ := σ) (s := a) hγ0 hγ1
  have hXb := cesLogRay_arg_pos (σ := σ) (s := b) hγ0 hγ1
  have hc : 0 < 1 - γ := by linarith
  unfold cesShare
  rw [div_lt_div_iff₀ hXa hXb]
  nlinarith [mul_pos (mul_pos hc hγ0) (sub_pos.mpr he)]

/-- The capital share falls along the ray when `σ > 1`. -/
theorem cesShare_strictAnti {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : 1 < σ) :
    StrictAnti (cesShare γ σ) := by
  intro a b hab
  have he : exp ((1 - σ) * b) < exp ((1 - σ) * a) :=
    exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (by linarith))
  have hXa := cesLogRay_arg_pos (σ := σ) (s := a) hγ0 hγ1
  have hXb := cesLogRay_arg_pos (σ := σ) (s := b) hγ0 hγ1
  have hc : 0 < 1 - γ := by linarith
  unfold cesShare
  rw [div_lt_div_iff₀ hXb hXa]
  nlinarith [mul_pos (mul_pos hc hγ0) (sub_pos.mpr he)]

/-- With `σ_1 < 1 < σ_2` the gap `G(s)` between the log unit costs is strictly convex in
`s = log(r/w)`: its derivative `θ_{1K} − θ_{2K}` is strictly increasing. -/
theorem lernerCESGap_strictConvexOn {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) :
    StrictConvexOn ℝ univ (lernerCESGap γ1 σ1 γ2 σ2) := by
  have hd : ∀ s, HasDerivAt (lernerCESGap γ1 σ1 γ2 σ2) (cesShare γ1 σ1 s - cesShare γ2 σ2 s) s :=
    fun s => (cesLogRay_hasDerivAt hγ1 hγ1' hσ1.ne s).sub
      (cesLogRay_hasDerivAt hγ2 hγ2' hσ2.ne' s)
  have hcont : Continuous (lernerCESGap γ1 σ1 γ2 σ2) :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hderiv : deriv (lernerCESGap γ1 σ1 γ2 σ2) =
      fun s => cesShare γ1 σ1 s - cesShare γ2 σ2 s := funext fun s => (hd s).deriv
  refine StrictMono.strictConvexOn_univ_of_deriv hcont ?_
  rw [hderiv]
  intro a b hab
  have h1 := cesShare_strictMono hγ1 hγ1' hσ1 hab
  have h2 := cesShare_strictAnti hγ2 hγ2' hσ2 hab
  simp only
  linarith

/-- The gap is continuous in `s`. -/
theorem lernerCESGap_continuous {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 ≠ 1) (hσ2 : σ2 ≠ 1) :
    Continuous (lernerCESGap γ1 σ1 γ2 σ2) :=
  continuous_iff_continuousAt.mpr fun s =>
    ((cesLogRay_hasDerivAt hγ1 hγ1' hσ1 s).sub (cesLogRay_hasDerivAt hγ2 hγ2' hσ2 s)).continuousAt

/-- Two lower bounds on the log of the CES cost argument. -/
theorem cesLogRay_log_bounds {γ σ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    log γ ≤ log (γ + (1 - γ) * exp ((1 - σ) * s)) ∧
      log (1 - γ) + (1 - σ) * s ≤ log (γ + (1 - γ) * exp ((1 - σ) * s)) := by
  have hc : 0 < 1 - γ := by linarith
  have he := exp_pos ((1 - σ) * s)
  refine ⟨log_le_log hγ0 (by nlinarith), ?_⟩
  rw [← log_exp ((1 - σ) * s), ← log_mul hc.ne' (exp_pos _).ne', log_exp]
  exact log_le_log (by positivity) (by linarith)

/-- With `σ_1 < 1 < σ_2`, `G(s) ≥ s + log(1−γ_1)/(1−σ_1) − log γ_2/(1−σ_2)`: the gap grows
without bound as `r/w → ∞`. -/
theorem lernerCESGap_ge_right {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (s : ℝ) :
    s + log (1 - γ1) / (1 - σ1) - log γ2 / (1 - σ2) ≤ lernerCESGap γ1 σ1 γ2 σ2 s := by
  obtain ⟨-, h1⟩ := cesLogRay_log_bounds (σ := σ1) (s := s) hγ1 hγ1'
  obtain ⟨h2, -⟩ := cesLogRay_log_bounds (σ := σ2) (s := s) hγ2 hγ2'
  have ha1 : 0 < 1 - σ1 := by linarith
  have ha2 : 1 - σ2 < 0 := by linarith
  have hn1 : 1 - σ1 ≠ 0 := ha1.ne'
  have hn2 : 1 - σ2 ≠ 0 := ha2.ne
  unfold lernerCESGap cesLogRay
  have e1 : s + log (1 - γ1) / (1 - σ1) = 1 / (1 - σ1) * (log (1 - γ1) + (1 - σ1) * s) := by
    field_simp
    ring
  have t1 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr ha1).le
  have t2 := mul_le_mul_of_nonpos_left h2 (one_div_neg.mpr ha2).le
  rw [div_eq_mul_one_div (log γ2), mul_comm (log γ2)]
  linarith

/-- With `σ_1 < 1 < σ_2`, `G(s) ≥ −s + log γ_1/(1−σ_1) − log(1−γ_2)/(1−σ_2)`: the gap grows
without bound as `r/w → 0`. -/
theorem lernerCESGap_ge_left {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (s : ℝ) :
    -s + log γ1 / (1 - σ1) - log (1 - γ2) / (1 - σ2) ≤ lernerCESGap γ1 σ1 γ2 σ2 s := by
  obtain ⟨h1, -⟩ := cesLogRay_log_bounds (σ := σ1) (s := s) hγ1 hγ1'
  obtain ⟨-, h2⟩ := cesLogRay_log_bounds (σ := σ2) (s := s) hγ2 hγ2'
  have ha1 : 0 < 1 - σ1 := by linarith
  have ha2 : 1 - σ2 < 0 := by linarith
  have hn1 : 1 - σ1 ≠ 0 := ha1.ne'
  have hn2 : 1 - σ2 ≠ 0 := ha2.ne
  unfold lernerCESGap cesLogRay
  have e2 : s + log (1 - γ2) / (1 - σ2) = 1 / (1 - σ2) * (log (1 - γ2) + (1 - σ2) * s) := by
    field_simp
    ring
  have t1 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr ha1).le
  have t2 := mul_le_mul_of_nonpos_left h2 (one_div_neg.mpr ha2).le
  rw [div_eq_mul_one_div (log γ1), mul_comm (log γ1)]
  linarith

/-- A point `(w, r)` is an intersection of the iso-cost curves iff `s = log(r/w)` solves
`G(s) = log p_1 − log p_2` and `w = p_1 / exp(cesLogRay_1(s))`, `r = w e^s`. -/
theorem lernerCES_mem_crossings_iff {γ1 σ1 γ2 σ2 p1 p2 w r : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 ≠ 1) (hσ2 : σ2 ≠ 1) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    (w, r) ∈ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 ↔
      lernerCESGap γ1 σ1 γ2 σ2 (log (r / w)) = log p1 - log p2 ∧
        w = p1 / exp (cesLogRay γ1 σ1 (log (r / w))) ∧ r = w * exp (log (r / w)) ∧ 0 < w ∧
          0 < r := by
  constructor
  · rintro ⟨hw, hr, h1, h2⟩
    simp only at hw hr h1 h2
    rw [cesCost_eq_exp_logRay hγ1 hγ1' hσ1 hw hr] at h1
    rw [cesCost_eq_exp_logRay hγ2 hγ2' hσ2 hw hr] at h2
    refine ⟨?_, ?_, ?_, hw, hr⟩
    · unfold lernerCESGap
      rw [← h1, ← h2, log_mul hw.ne' (exp_pos _).ne', log_mul hw.ne' (exp_pos _).ne', log_exp,
        log_exp]
      ring
    · rw [← h1, mul_div_cancel_right₀ _ (exp_pos _).ne']
    · rw [exp_log (div_pos hr hw), mul_div_cancel₀ _ hw.ne']
  · rintro ⟨hG, hw1, hr1, hw, hr⟩
    generalize log (r / w) = s at hG hw1 hr1
    refine ⟨hw, hr, ?_, ?_⟩ <;> simp only <;> rw [hr1]
    · rw [cesCost_ray_point hγ1 hγ1' hσ1 hw, hw1, div_mul_cancel₀ _ (exp_pos _).ne']
    · rw [cesCost_ray_point hγ2 hγ2' hσ2 hw]
      unfold lernerCESGap at hG
      have : cesLogRay γ2 σ2 s = cesLogRay γ1 σ1 s - log p1 + log p2 := by linarith
      rw [this, exp_add, exp_sub, exp_log hp1, exp_log hp2, hw1]
      field_simp

/-- Every solution `s` of `G(s) = log p_1 − log p_2` gives an intersection of the iso-cost curves,
`(w, r) = (p_1 e^{−cesLogRay_1(s)}, w e^s)`. -/
theorem lernerCES_crossing_of_gap {γ1 σ1 γ2 σ2 p1 p2 s : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 ≠ 1) (hσ2 : σ2 ≠ 1) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hG : lernerCESGap γ1 σ1 γ2 σ2 s = log p1 - log p2) :
    (p1 / exp (cesLogRay γ1 σ1 s), p1 / exp (cesLogRay γ1 σ1 s) * exp s) ∈
      lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 := by
  have hw : 0 < p1 / exp (cesLogRay γ1 σ1 s) := div_pos hp1 (exp_pos _)
  rw [lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 hp1 hp2,
    mul_div_cancel_left₀ _ hw.ne', log_exp]
  exact ⟨hG, rfl, rfl, hw, mul_pos hw (exp_pos s)⟩

/-- A strictly convex function on `ℝ` takes no value at three points. -/
theorem lernerCES_strictConvex_three {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f) {x y z c : ℝ}
    (hxy : x < y) (hyz : y < z) (hx : f x = c) (hy : f y = c) (hz : f z = c) : False := by
  have hxz : 0 < z - x := by linarith
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) hxz
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) hxz
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have hcomb : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
  have := hf.2 (mem_univ x) (mem_univ z) (by linarith) ha hb hab
  simp only [smul_eq_mul] at this
  rw [hcomb, hx, hy, hz, ← add_mul, hab, one_mul] at this
  exact lt_irrefl _ this

/-- Feenstra, p. 28, corrected: CES industries with `σ_1 < 1 < σ_2`. If the iso-cost curves
`c_1(w, r) = p_1` and `c_2(w, r) = p_2` cross, in the sense that some point of the first lies
strictly on the far side of the second (`c_1(w, r) = p_1` and `c_2(w, r) > p_2`), then they
intersect **exactly twice**: there is a factor intensity reversal with exactly two solutions of
the zero-profit conditions. -/
theorem lerner_ces_twice {γ1 σ1 γ2 σ2 p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hcross : ∃ w r, 0 < w ∧ 0 < r ∧ cesCostFn γ1 σ1 w r = p1 ∧ p2 < cesCostFn γ2 σ2 w r) :
    ∃ q1 q2, q1 ≠ q2 ∧ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 = {q1, q2} := by
  set G := lernerCESGap γ1 σ1 γ2 σ2 with hGdef
  set ℓ := log p1 - log p2 with hℓ
  have hconv := lernerCESGap_strictConvexOn hγ1 hγ1' hγ2 hγ2' hσ1 hσ2
  have hcont := lernerCESGap_continuous hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne'
  -- the crossing point gives `G(s₀) < ℓ`
  obtain ⟨w, r, hw, hr, h1, h2⟩ := hcross
  set s0 := log (r / w)
  have hs0 : G s0 < ℓ := by
    rw [cesCost_eq_exp_logRay hγ1 hγ1' hσ1.ne hw hr] at h1
    rw [cesCost_eq_exp_logRay hγ2 hγ2' hσ2.ne' hw hr] at h2
    have hl2 := log_lt_log hp2 h2
    rw [← h1, log_mul hw.ne' (exp_pos _).ne', log_exp] at hℓ
    rw [log_mul hw.ne' (exp_pos _).ne', log_exp] at hl2
    rw [hℓ, hGdef]
    unfold lernerCESGap
    linarith
  -- a solution to the right of `s₀`
  set C1 := log (1 - γ1) / (1 - σ1) - log γ2 / (1 - σ2)
  set tR := max s0 (ℓ - C1) + 1
  have htR : s0 < tR := by simp only [tR]; linarith [le_max_left s0 (ℓ - C1)]
  have hGR : ℓ < G tR := by
    have := lernerCESGap_ge_right hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 tR
    have : ℓ - C1 < tR := by simp only [tR]; linarith [le_max_right s0 (ℓ - C1)]
    simp only [C1] at *
    linarith
  obtain ⟨sb, ⟨hsb0, -⟩, hsb⟩ :=
    intermediate_value_Ioo htR.le hcont.continuousOn ⟨hs0, hGR⟩
  -- a solution to the left of `s₀`
  set C2 := log γ1 / (1 - σ1) - log (1 - γ2) / (1 - σ2)
  set tL := min s0 (C2 - ℓ) - 1
  have htL : tL < s0 := by simp only [tL]; linarith [min_le_left s0 (C2 - ℓ)]
  have hGL : ℓ < G tL := by
    have := lernerCESGap_ge_left hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 tL
    have : tL < C2 - ℓ := by simp only [tL]; linarith [min_le_right s0 (C2 - ℓ)]
    simp only [C2] at *
    linarith
  obtain ⟨sa, ⟨-, hsa0⟩, hsa⟩ :=
    intermediate_value_Ioo' htL.le hcont.continuousOn ⟨hs0, hGL⟩
  have hab : sa < sb := hsa0.trans hsb0
  refine ⟨(p1 / exp (cesLogRay γ1 σ1 sa), p1 / exp (cesLogRay γ1 σ1 sa) * exp sa),
    (p1 / exp (cesLogRay γ1 σ1 sb), p1 / exp (cesLogRay γ1 σ1 sb) * exp sb), ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · intro h
    have hwpos : 0 < p1 / exp (cesLogRay γ1 σ1 sa) := div_pos hp1 (exp_pos _)
    simp only [Prod.mk.injEq] at h
    obtain ⟨hw', hr'⟩ := h
    rw [hw'] at hr'
    have hpos : 0 < p1 / exp (cesLogRay γ1 σ1 sb) := div_pos hp1 (exp_pos _)
    have := mul_left_cancel₀ hpos.ne' hr'
    exact hab.ne (exp_injective this)
  · rintro ⟨w', r'⟩ hq
    have hq' := (lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2).mp hq
    obtain ⟨hG', hw', hr', -, -⟩ := hq'
    set s := log (r' / w')
    have key : s = sa ∨ s = sb := by
      by_contra hne
      push Not at hne
      obtain ⟨hna, hnb⟩ := hne
      rcases lt_or_gt_of_ne hna with h | h
      · exact lernerCES_strictConvex_three hconv h hab hG' hsa hsb
      · rcases lt_or_gt_of_ne hnb with h' | h'
        · exact lernerCES_strictConvex_three hconv h h' hsa hG' hsb
        · exact lernerCES_strictConvex_three hconv hab h' hsa hsb hG'
    rcases key with h | h
    · left
      rw [Prod.mk.injEq, hr', hw', h]
      exact ⟨rfl, rfl⟩
    · right
      rw [Set.mem_singleton_iff, Prod.mk.injEq, hr', hw', h]
      exact ⟨rfl, rfl⟩
  · intro q hq
    rcases hq with rfl | hq
    · exact lernerCES_crossing_of_gap hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2 hsa
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact lernerCES_crossing_of_gap hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2 hsb

/-- Feenstra, p. 28, the complementary case: with `σ_1 < 1 < σ_2`, if the iso-cost curve of
industry 1 never lies strictly beyond that of industry 2 (`c_1 = p_1 ⇒ c_2 ≤ p_2`), the curves
only touch: they have at most one point in common. -/
theorem lerner_ces_touch_atMostOne {γ1 σ1 γ2 σ2 p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (htouch : ∀ w r, 0 < w → 0 < r → cesCostFn γ1 σ1 w r = p1 → cesCostFn γ2 σ2 w r ≤ p2) :
    (lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2).Subsingleton := by
  have hconv := lernerCESGap_strictConvexOn hγ1 hγ1' hγ2 hγ2' hσ1 hσ2
  -- `G ≥ ℓ` everywhere
  have hge : ∀ s, log p1 - log p2 ≤ lernerCESGap γ1 σ1 γ2 σ2 s := by
    intro s
    set w := p1 / exp (cesLogRay γ1 σ1 s)
    have hw : 0 < w := div_pos hp1 (exp_pos _)
    have h1' : w * exp (cesLogRay γ1 σ1 s) = p1 := div_mul_cancel₀ _ (exp_pos _).ne'
    have h1 : cesCostFn γ1 σ1 w (w * exp s) = p1 := by
      rw [cesCost_ray_point hγ1 hγ1' hσ1.ne hw, h1']
    have h2 := htouch w (w * exp s) hw (mul_pos hw (exp_pos s)) h1
    rw [cesCost_ray_point hγ2 hγ2' hσ2.ne' hw] at h2
    have hl := log_le_log (mul_pos hw (exp_pos _)) h2
    rw [log_mul hw.ne' (exp_pos _).ne', log_exp] at hl
    have hl1 : log w + cesLogRay γ1 σ1 s = log p1 := by
      rw [← h1', log_mul hw.ne' (exp_pos _).ne', log_exp]
    unfold lernerCESGap
    linarith
  rintro ⟨w, r⟩ hq ⟨w', r'⟩ hq'
  obtain ⟨hG, hw, hr, -, -⟩ :=
    (lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2).mp hq
  obtain ⟨hG', hw', hr', -, -⟩ :=
    (lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2).mp hq'
  set s := log (r / w)
  set s' := log (r' / w')
  have hss : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hconv.2 (mem_univ s) (mem_univ s') (ne_of_lt h) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have := hge (1 / 2 * s + 1 / 2 * s')
      linarith
    · have := hconv.2 (mem_univ s') (mem_univ s) (ne_of_lt h) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have := hge (1 / 2 * s' + 1 / 2 * s)
      linarith
  rw [Prod.mk.injEq, hr, hr', hw, hw', hss]
  exact ⟨rfl, rfl⟩

/-- Feenstra, p. 28, the corrected claim: CES industries with `σ_1 < 1 < σ_2` whose iso-cost
curves intersect at least once either intersect exactly twice, or intersect exactly once at a
point where they touch (the curve `c_1 = p_1` never lies strictly beyond `c_2 = p_2`). -/
theorem lerner_ces_twice_corrected {γ1 σ1 γ2 σ2 p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hne : (lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2).Nonempty) :
    (∃ q1 q2, q1 ≠ q2 ∧ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 = {q1, q2}) ∨
      ((∃ q, lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 = {q}) ∧
        ∀ w r, 0 < w → 0 < r → cesCostFn γ1 σ1 w r = p1 → cesCostFn γ2 σ2 w r ≤ p2) := by
  by_cases hcross : ∃ w r, 0 < w ∧ 0 < r ∧ cesCostFn γ1 σ1 w r = p1 ∧ p2 < cesCostFn γ2 σ2 w r
  · exact Or.inl (lerner_ces_twice hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 hp1 hp2 hcross)
  · right
    have htouch : ∀ w r, 0 < w → 0 < r → cesCostFn γ1 σ1 w r = p1 →
        cesCostFn γ2 σ2 w r ≤ p2 := by
      intro w r hw hr h1
      by_contra h2
      exact hcross ⟨w, r, hw, hr, h1, not_le.mp h2⟩
    refine ⟨?_, htouch⟩
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, (lerner_ces_touch_atMostOne hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 hp1 hp2
      htouch).eq_singleton_of_mem hq⟩

/-- Non-vacuity of `lerner_ces_twice`: `(γ_1, σ_1) = (1/2, 1/2)`, `(γ_2, σ_2) = (1/2, 2)` and
`p = (1, 1/2)`. At `(w, r) = (1, 1)`, `c_1 = 1 = p_1` and `c_2 = 1 > p_2`, so the iso-cost curves
meet exactly twice. -/
theorem lerner_ces_twice_instance :
    ∃ q1 q2, q1 ≠ q2 ∧ lernerCESIsocostCrossings (1 / 2) (1 / 2) (1 / 2) 2 1 (1 / 2) = {q1, q2} :=
  lerner_ces_twice (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨1, 1, by norm_num, by norm_num, by unfold cesCostFn; norm_num,
      by unfold cesCostFn; norm_num⟩

end Feenstra.TwoSectorModels
