/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib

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
