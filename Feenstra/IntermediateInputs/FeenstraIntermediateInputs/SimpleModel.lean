/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.JonesAlgebra
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Trade in intermediate inputs: a simple model (Feenstra, Ch. 4, pp. 106–111)

Two traded intermediate inputs, each produced from unskilled labour `L`, skilled labour `H` and
capital `K` (wages `w`, `q`, rental `r`), are bundled into a final good.

* (4.4) the industry revenue function `revenueFn T P = sup {P · y : y ∈ T}` over the attainable
  net outputs `y = (yₙ, −x₁, x₂)`: linearly homogeneous (`equation_4_4_homogeneous`) and convex
  (`equation_4_4_convexOn`) in prices; increasing (`equation_4_4_mono_endowments`) and concave
  (`equation_4_4_concave_endowments`) in the endowments when the attainable sets grow and are
  jointly convex; a finite menu of plans is an instance (`equation_4_4_instance`).
* Euler's identity for a linearly homogeneous differentiable unit-cost function
  (`intermediateInputs_euler`), and (4.6), the Jones-algebra form of totally differentiating the
  zero-profit condition `pᵢ = cᵢ(w, q, r)`: `p̂ = Σⱼ θⱼ x̂ⱼ` with cost shares summing to one
  (`equation_4_6`), for any number of factors; a linear unit cost is an instance
  (`equation_4_6_instance`).
* (4.7) with equal capital shares, `p̂₁ − p̂₂ = (θ₁L − θ₂L)(ŵ − q̂)` (`equation_4_7`), so a fall in
  the relative price of the unskilled-intensive input lowers `w/q` (`equation_4_7_relWage`); the
  equal-capital-share hypothesis is needed (`equation_4_7_needs_equal_capital_shares`).
* p. 110, the final good: `p̂ₙ = θₙ₁p̂₁ + θₙ₂p̂₂` lies strictly between `p̂₁` and `p̂₂`, so the
  final-good price rises relative to the imported input (`simpleModel_finalPrice_between`).
-/

namespace Feenstra.IntermediateInputs

open Filter Topology Pointwise

/-- Feenstra, (4.4), p. 107: the industry revenue function. `T` is the set of attainable net
output vectors (final good `yₙ`, minus imports `x₁` of input 1, exports `x₂` of input 2) given the
endowments, and `P = (pₙ, p₁, p₂)`; the value is `pₙyₙ − p₁x₁ + p₂x₂` maximised over `T`. -/
noncomputable def revenueFn {m : ℕ} (T : Set (Fin m → ℝ)) (P : Fin m → ℝ) : ℝ :=
  sSup ((fun y => ∑ i, P i * y i) '' T)

/-- Feenstra, p. 108 (and p. 118): the revenue function (4.4) is linearly homogeneous in prices,
`G(sP) = s G(P)` for `s ≥ 0`. -/
theorem equation_4_4_homogeneous {m : ℕ} (T : Set (Fin m → ℝ)) (P : Fin m → ℝ) {s : ℝ}
    (hs : 0 ≤ s) : revenueFn T (s • P) = s * revenueFn T P := by
  unfold revenueFn
  have e : ((fun y => ∑ i, (s • P) i * y i) '' T) = s • ((fun y => ∑ i, P i * y i) '' T) := by
    rw [← Set.image_smul, Set.image_image]
    congr 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Real.sSup_smul_of_nonneg hs, smul_eq_mul]

/-- Feenstra, p. 108: the revenue function (4.4) is convex in prices (a supremum of linear
functions), on any convex set of prices where the values are bounded above. -/
theorem equation_4_4_convexOn {m : ℕ} {T : Set (Fin m → ℝ)} {S : Set (Fin m → ℝ)}
    (hS : Convex ℝ S) (hT : T.Nonempty)
    (hb : ∀ P ∈ S, BddAbove ((fun y => ∑ i, P i * y i) '' T)) : ConvexOn ℝ S (revenueFn T) := by
  refine ⟨hS, fun P hP Q hQ a b ha hb' hab => ?_⟩
  unfold revenueFn
  refine csSup_le (hT.image _) ?_
  rintro v ⟨y, hy, rfl⟩
  have h1 : ∑ i, P i * y i ≤ sSup ((fun y => ∑ i, P i * y i) '' T) :=
    le_csSup (hb P hP) ⟨y, hy, rfl⟩
  have h2 : ∑ i, Q i * y i ≤ sSup ((fun y => ∑ i, Q i * y i) '' T) :=
    le_csSup (hb Q hQ) ⟨y, hy, rfl⟩
  have e : ∑ i, (a • P + b • Q) i * y i = a * ∑ i, P i * y i + b * ∑ i, Q i * y i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [smul_eq_mul]
  rw [e]
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb'
  linarith

/-- Feenstra, p. 118: the revenue function is nondecreasing in the endowments when more
endowments make more net outputs attainable (`T V ⊆ T V'`, e.g. free disposal). -/
theorem equation_4_4_mono_endowments {m k : ℕ} {T : (Fin k → ℝ) → Set (Fin m → ℝ)}
    {P : Fin m → ℝ} {V V' : Fin k → ℝ} (hsub : T V ⊆ T V') (hne : (T V).Nonempty)
    (hb : BddAbove ((fun y => ∑ i, P i * y i) '' T V')) :
    revenueFn (T V) P ≤ revenueFn (T V') P :=
  csSup_le_csSup hb (hne.image _) (Set.image_mono hsub)

/-- Feenstra, p. 118: the revenue function is concave in the endowments `(L, H, K)` when the
technology is convex (a convex combination of attainable plans is attainable with the convex
combination of endowments), as it is with concave production functions in (4.2). -/
theorem equation_4_4_concave_endowments {m k : ℕ} {T : (Fin k → ℝ) → Set (Fin m → ℝ)}
    {P : Fin m → ℝ} {V V' : Fin k → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hne : (T V).Nonempty)
    (hne' : (T V').Nonempty) (hb : BddAbove ((fun y => ∑ i, P i * y i) '' T V))
    (hb' : BddAbove ((fun y => ∑ i, P i * y i) '' T V'))
    (hbt : BddAbove ((fun y => ∑ i, P i * y i) '' T (t • V + (1 - t) • V')))
    (hconv : ∀ y ∈ T V, ∀ y' ∈ T V', t • y + (1 - t) • y' ∈ T (t • V + (1 - t) • V')) :
    t * revenueFn (T V) P + (1 - t) * revenueFn (T V') P ≤
      revenueFn (T (t • V + (1 - t) • V')) P := by
  unfold revenueFn
  set A := (fun y => ∑ i, P i * y i) '' T V
  set B := (fun y => ∑ i, P i * y i) '' T V'
  have ht1' : 0 ≤ 1 - t := by linarith
  rw [← smul_eq_mul, ← smul_eq_mul (a := 1 - t), ← Real.sSup_smul_of_nonneg ht0,
    ← Real.sSup_smul_of_nonneg ht1', ← csSup_add ((hne.image _).smul_set)
      (hb.smul_of_nonneg ht0) ((hne'.image _).smul_set) (hb'.smul_of_nonneg ht1')]
  refine csSup_le (((hne.image _).smul_set).add ((hne'.image _).smul_set)) ?_
  rintro v ⟨u, ⟨a, ⟨y, hy, rfl⟩, rfl⟩, u', ⟨a', ⟨y', hy', rfl⟩, rfl⟩, rfl⟩
  refine le_csSup hbt ⟨t • y + (1 - t) • y', hconv y hy y' hy', ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Non-vacuity for (4.4): for a finite nonempty menu of attainable plans the values are bounded
above at every price vector, so `equation_4_4_convexOn` applies on all of price space; e.g. the
single plan `y₀` gives `G(P) = P · y₀`. -/
theorem equation_4_4_instance {m : ℕ} (T : Set (Fin m → ℝ)) (hT : T.Finite) (y₀ : Fin m → ℝ) :
    (∀ P : Fin m → ℝ, BddAbove ((fun y => ∑ i, P i * y i) '' T)) ∧
      ∀ P : Fin m → ℝ, revenueFn {y₀} P = ∑ i, P i * y₀ i := by
  refine ⟨fun P => (hT.image _).bddAbove, fun P => ?_⟩
  unfold revenueFn
  rw [Set.image_singleton, csSup_singleton]

/-- Euler's identity for a unit-cost function: if `c` is linearly homogeneous along the ray
through `x` and differentiable at `x`, then `c(x) = Σⱼ xⱼ ∂c/∂xⱼ(x)`; by Shephard's lemma the
partial derivatives are the unit factor requirements. -/
theorem intermediateInputs_euler {n : ℕ} {c : (Fin n → ℝ) → ℝ} {c' : (Fin n → ℝ) →L[ℝ] ℝ}
    {x : Fin n → ℝ} (hhom : ∀ s : ℝ, 0 < s → c (s • x) = s * c x) (hc : HasFDerivAt c c' x) :
    c x = ∑ j, x j * c' (Pi.single j 1) := by
  have hc1 : HasFDerivAt c c' ((fun s : ℝ => s • x) 1) := by simpa using hc
  have hl : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun s : ℝ => c (s • x)) (c' x) 1 := hc1.comp_hasDerivAt (x := 1) hl
  have h2 : HasDerivAt (fun s : ℝ => s * c x) (c x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (c x)
  have heq : (fun s : ℝ => c (s • x)) =ᶠ[𝓝 1] fun s => s * c x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact hhom s hs
  have e := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [← e]
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

/-- Feenstra, (4.6), p. 109: totally differentiating the zero-profit condition `p = c(x)` along a
path of factor prices `x(t)` (here `x = (w, q, r)`, or any number of factors) gives Jones'
`p̂ = Σⱼ θⱼ x̂ⱼ`, where `θⱼ = xⱼ aⱼ / c` is the cost share of factor `j` (`aⱼ = ∂c/∂xⱼ`, Shephard)
and `Σⱼ θⱼ = 1` by Euler's identity. -/
theorem equation_4_6 {n : ℕ} {c : (Fin n → ℝ) → ℝ} {c' : (Fin n → ℝ) →L[ℝ] ℝ}
    {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ}
    (hhom : ∀ s : ℝ, 0 < s → c (s • x t) = s * c (x t)) (hc : HasFDerivAt c c' (x t))
    (hx : HasDerivAt x x' t) (hpos : 0 < c (x t)) (hxpos : ∀ j, 0 < x t j) :
    HasDerivAt (fun s => c (x s)) (c' x') t ∧
      c' x' / c (x t) = ∑ j, (x t j * c' (Pi.single j 1) / c (x t)) * (x' j / x t j) ∧
      ∑ j, x t j * c' (Pi.single j 1) / c (x t) = 1 := by
  refine ⟨hc.comp_hasDerivAt t hx, ?_, ?_⟩
  · conv_lhs => rw [pi_eq_sum_univ' x', map_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    have := (hxpos j).ne'
    field_simp
  · rw [← Finset.sum_div, ← intermediateInputs_euler hhom hc, div_self hpos.ne']

/-- Non-vacuity of `equation_4_6`: a linear (Leontief) unit cost `c(x) = Σⱼ aⱼxⱼ` is linearly
homogeneous and differentiable, with `∂c/∂xⱼ = aⱼ`. -/
theorem equation_4_6_instance {n : ℕ} (a x : Fin n → ℝ) :
    (∀ s : ℝ, 0 < s → ∑ j, a j * (s • x) j = s * ∑ j, a j * x j) ∧
      ∃ c' : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun x : Fin n → ℝ => ∑ j, a j * x j) c' x ∧
        ∀ j, c' (Pi.single j 1) = a j := by
  refine ⟨fun s _ => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => ∑ j, a j * x j
        map_add' := fun u v => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s u => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨LinearMap.toContinuousLinearMap ℓ, ?_, fun j => ?_⟩
    · exact (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt
    · simp [ℓ, Pi.single_apply]

/-- Feenstra, (4.7), p. 109: with equal capital cost shares `θ₁K = θ₂K` (and each activity's
shares summing to one), subtracting the two equations (4.6) gives
`p̂₁ − p̂₂ = (θ₁L − θ₂L) ŵ + (θ₁H − θ₂H) q̂ = (θ₁L − θ₂L)(ŵ − q̂)`. -/
theorem equation_4_7 {θ1L θ1H θ1K θ2L θ2H θ2K p1 p2 wh qh rh : ℝ}
    (h1 : θ1L + θ1H + θ1K = 1) (h2 : θ2L + θ2H + θ2K = 1) (hK : θ1K = θ2K)
    (e1 : p1 = θ1L * wh + θ1H * qh + θ1K * rh) (e2 : p2 = θ2L * wh + θ2H * qh + θ2K * rh) :
    p1 - p2 = (θ1L - θ2L) * wh + (θ1H - θ2H) * qh ∧ p1 - p2 = (θ1L - θ2L) * (wh - qh) := by
  have hH : θ1H - θ2H = -(θ1L - θ2L) := by linarith
  refine ⟨by rw [e1, e2, hK]; ring, ?_⟩
  rw [e1, e2, hK]
  linear_combination qh * hH

/-- Feenstra, p. 109: with equal capital shares and activity 1 unskilled-labour intensive
(`θ₁L > θ₂L`), a fall in the relative price of the imported input, `p̂₁ − p̂₂ < 0`, lowers the
relative wage of unskilled labour: `ŵ − q̂ = (p̂₁ − p̂₂)/(θ₁L − θ₂L) < 0`. -/
theorem equation_4_7_relWage {θ1L θ1H θ1K θ2L θ2H θ2K p1 p2 wh qh rh : ℝ}
    (h1 : θ1L + θ1H + θ1K = 1) (h2 : θ2L + θ2H + θ2K = 1) (hK : θ1K = θ2K)
    (e1 : p1 = θ1L * wh + θ1H * qh + θ1K * rh) (e2 : p2 = θ2L * wh + θ2H * qh + θ2K * rh)
    (hL : θ2L < θ1L) (hp : p1 - p2 < 0) :
    wh - qh = (p1 - p2) / (θ1L - θ2L) ∧ wh - qh < 0 := by
  have e := (equation_4_7 h1 h2 hK e1 e2).2
  have hpos : 0 < θ1L - θ2L := by linarith
  refine ⟨by rw [e, mul_div_cancel_left₀ _ hpos.ne'], ?_⟩
  by_contra hc
  push Not at hc
  have : 0 ≤ (θ1L - θ2L) * (wh - qh) := mul_nonneg hpos.le hc
  linarith

/-- Feenstra, p. 109: the equal-capital-share hypothesis of (4.7) is needed. With
`θ₁ = (1/2, 1/4, 1/4)`, `θ₂ = (1/4, 1/4, 1/2)` (activity 1 unskilled intensive) and
`(ŵ, q̂, r̂) = (1, 0, 4)`, the relative price of input 1 falls (`p̂₁ − p̂₂ = −7/4 < 0`) while the
relative unskilled wage rises (`ŵ − q̂ = 1 > 0`). -/
theorem equation_4_7_needs_equal_capital_shares :
    ¬ ∀ θ1L θ1H θ1K θ2L θ2H θ2K wh qh rh : ℝ, 0 < θ1L → 0 < θ1H → 0 < θ1K → 0 < θ2L →
      0 < θ2H → 0 < θ2K → θ1L + θ1H + θ1K = 1 → θ2L + θ2H + θ2K = 1 → θ2L < θ1L →
      (θ1L * wh + θ1H * qh + θ1K * rh) - (θ2L * wh + θ2H * qh + θ2K * rh) < 0 → wh - qh < 0 := by
  intro h
  have := h (1 / 2) (1 / 4) (1 / 4) (1 / 4) (1 / 4) (1 / 2) 1 0 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at this

/-- Feenstra, p. 110: the final good's price `pₙ = cₙ(p₁, p₂)` changes by
`p̂ₙ = θₙ₁p̂₁ + θₙ₂p̂₂` (a weighted average, `θₙ₁ + θₙ₂ = 1`, both shares positive); so when the
relative price of the imported input falls, `p̂₁ < p̂₂`, we get `p̂₁ < p̂ₙ < p̂₂`, and the price of
the final good rises relative to the imported input, `p̂ₙ − p̂₁ > 0` (Ch. 1's
`jonesWeightedAverage_between`). -/
theorem simpleModel_finalPrice_between {θn1 θn2 p1 p2 pn : ℝ} (h : θn1 + θn2 = 1)
    (h1 : 0 < θn1) (h2 : 0 < θn2) (e : pn = θn1 * p1 + θn2 * p2) (hp : p1 < p2) :
    p1 < pn ∧ pn < p2 ∧ 0 < pn - p1 := by
  have hb := Feenstra.TwoSectorModels.jonesWeightedAverage_between (θL := θn2) (θK := θn1)
    (by linarith) h2 h1 hp
  have e' : pn = θn2 * p2 + θn1 * p1 := by rw [e]; ring
  rw [e']
  exact ⟨hb.1, hb.2, by linarith [hb.1]⟩

end Feenstra.IntermediateInputs
