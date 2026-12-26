import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FeenstraTwoSectorModels.JonesAlgebra
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import RealExchangeRate.DFSStatic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import FeenstraTwoSectorModels.FactorPrices
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Deardorff–Staiger: factor content of trade and factor prices (Feenstra, Ch. 4, p. 99)

Feenstra cites (4.1), `(w² − w¹)·(F² − F¹) ≥ 0`, from Deardorff and Staiger (1988). Here `wᵗ` are
a country's factor prices in two years and `Fᵗ` the factor content of its exports, with
endowments `V` fixed. We formalise the revealed-preference argument behind it. In the
"equivalent autarky" reading, the factor content of consumption `Cᵗ = V − Fᵗ` is the factor
bundle the economy demands at prices `wᵗ`: it maximises `Φ(C) − wᵗ·C` for a fixed objective `Φ`
(for example the Cobb–Douglas `Φ(C) = Σ βₖ ln Cₖ`, which gives Deardorff and Staiger's
Cobb–Douglas case). Adding the two revealed-preference inequalities gives (4.1).

* `equation_4_1`: (4.1) from the two maximisation conditions;
* `equation_4_1_cobbDouglas`: with `Φ = Σ βₖ ln Cₖ` and `wₖ = βₖ/Cₖ`, `C` is the maximiser on the
  positive orthant, so (4.1) holds for any two such equilibria (`equation_4_1_instance`);
* `equation_4_1_not_factorwise`: (4.1) is an inner-product inequality. It does not give the
  factor-by-factor reading on p. 99 ("more imports of factor `k`, a lower wage for `k`"). There is
  an example satisfying all hypotheses (a concave quadratic `Φ`) in which imports of factor 1 rise
  and its price rises too.
-/

namespace Feenstra.IntermediateInputs

/-- Feenstra, (4.1), p. 99 (Deardorff and Staiger 1988): if in each year `t = 1, 2` the factor
content of consumption `V − Fᵗ` maximises `Φ(C) − wᵗ·C` over the admissible bundles `S`
(endowments `V` fixed), then `(w² − w¹)·(F² − F¹) ≥ 0`. -/
theorem equation_4_1 {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    {V F1 F2 w1 w2 : Fin n → ℝ} (h1 : V - F1 ∈ S) (h2 : V - F2 ∈ S)
    (hmax1 : ∀ C ∈ S, Φ C - ∑ k, w1 k * C k ≤ Φ (V - F1) - ∑ k, w1 k * (V - F1) k)
    (hmax2 : ∀ C ∈ S, Φ C - ∑ k, w2 k * C k ≤ Φ (V - F2) - ∑ k, w2 k * (V - F2) k) :
    0 ≤ ∑ k, (w2 k - w1 k) * (F2 k - F1 k) := by
  have a := hmax1 (V - F2) h2
  have b := hmax2 (V - F1) h1
  have e : ∑ k, (w2 k - w1 k) * (F2 k - F1 k) =
      (∑ k, w1 k * (V - F2) k + ∑ k, w2 k * (V - F1) k) -
        (∑ k, w1 k * (V - F1) k + ∑ k, w2 k * (V - F2) k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
  rw [e]
  linarith

/-- Feenstra, p. 99, Deardorff and Staiger's Cobb–Douglas case: with `Φ(C) = Σₖ βₖ ln Cₖ`
(`βₖ ≥ 0`) and factor prices `wₖ = βₖ/Cₖ`, the bundle `C ≫ 0` maximises `Φ(C') − w·C'` over the
positive orthant (by `ln x ≤ x − 1`). -/
theorem equation_4_1_cobbDouglas {n : ℕ} {β C : Fin n → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hC : ∀ k, 0 < C k) :
    ∀ C' ∈ {D : Fin n → ℝ | ∀ k, 0 < D k},
      (∑ k, β k * Real.log (C' k)) - ∑ k, β k / C k * C' k ≤
        (∑ k, β k * Real.log (C k)) - ∑ k, β k / C k * C k := by
  intro C' hC'
  rw [sub_le_sub_iff, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hC k
  have hk' : 0 < C' k := hC' k
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk' hk)
  rw [Real.log_div hk'.ne' hk.ne'] at hlog
  have := mul_le_mul_of_nonneg_left hlog (hβ k)
  have e : β k * (C' k / C k - 1) = β k / C k * C' k - β k / C k * C k := by
    field_simp
  nlinarith

/-- Non-vacuity of `equation_4_1`: any two Cobb–Douglas equilibria (`wᵗₖ = βₖ/(V − Fᵗ)ₖ` with
`V − Fᵗ ≫ 0`) satisfy (4.1). -/
theorem equation_4_1_instance {n : ℕ} {β V F1 F2 : Fin n → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (h1 : ∀ k, 0 < (V - F1) k) (h2 : ∀ k, 0 < (V - F2) k) :
    0 ≤ ∑ k, (β k / (V - F2) k - β k / (V - F1) k) * (F2 k - F1 k) :=
  equation_4_1 (Φ := fun C => ∑ k, β k * Real.log (C k)) (S := {D | ∀ k, 0 < D k}) h1 h2
    (equation_4_1_cobbDouglas hβ h1) (equation_4_1_cobbDouglas hβ h2)

/-- Feenstra, p. 99: (4.1) does not imply the factor-by-factor reading. With the concave
quadratic `Φ(C) = 20(C₁ + C₂) − (C₁² + C₁C₂ + C₂²)`, `w = ∇Φ(V − F)`, `V = (10, 10)`,
`F¹ = (9, 6)`, `F² = (8, 9)`, `w¹ = (14, 11)` and `w² = (15, 16)`, all hypotheses of
`equation_4_1` hold (on all of `ℝ²`). The import content of factor 1 rises (`F²₁ < F¹₁`), and its
price rises too (`w¹₁ < w²₁`). -/
theorem equation_4_1_not_factorwise :
    ∃ (Φ : (Fin 2 → ℝ) → ℝ) (V F1 F2 w1 w2 : Fin 2 → ℝ),
      (∀ C, Φ C - ∑ k, w1 k * C k ≤ Φ (V - F1) - ∑ k, w1 k * (V - F1) k) ∧
      (∀ C, Φ C - ∑ k, w2 k * C k ≤ Φ (V - F2) - ∑ k, w2 k * (V - F2) k) ∧
      F2 0 < F1 0 ∧ w1 0 < w2 0 := by
  refine ⟨fun C => 20 * (C 0 + C 1) - (C 0 ^ 2 + C 0 * C 1 + C 1 ^ 2), ![10, 10], ![9, 6],
    ![8, 9], ![14, 11], ![15, 16], fun C => ?_, fun C => ?_, by norm_num, by norm_num⟩
  · simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (C 0 - 1 + (C 1 - 4)), sq_nonneg (C 0 - 1), sq_nonneg (C 1 - 4)]
  · simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (C 0 - 2 + (C 1 - 1)), sq_nonneg (C 0 - 2), sq_nonneg (C 1 - 1)]

end Feenstra.IntermediateInputs

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A continuum of inputs: costs, single crossing and specialisation (Feenstra, Ch. 4, pp. 111–114)

The Feenstra–Hanson model: activities `z ∈ [0,1]` with unskilled and skilled labour requirements
`a_L(z)`, `a_H(z)`, ordered by `k(z) = a_H(z)/a_L(z)`; wages `w` (unskilled), `q` (skilled),
rental `r`; foreign variables starred (`ws`, `qs`, `rs` in Lean).

* (4.8)→(4.9): the minimum cost of one unit of `A min(L/a_L, H/a_H)^θ K^{1−θ}` is
  `B (w a_L + q a_H)^θ r^{1−θ}` with `B = A⁻¹ θ^{−θ}(1−θ)^{−(1−θ)}` (`equation_4_9`).
* Shephard's lemma for (4.9): the unit factor demands (`fhUnitCost_hasDerivAt_w`, `_q`, `_r`)
  and the cost shares `w c_w + q c_q = θ c`, `r c_r = (1−θ) c` (`fhUnitCost_labourShare`,
  `fhUnitCost_capitalShare`).
* Single crossing, p. 113: under (4.11) `q/w < q*/w*`, `c/c*` is strictly decreasing in `z` when
  `k` is strictly increasing (`fh_relCost_strictAntiOn`), so the cost curves cross at most once
  (`fh_singleCrossing`). The book orders activities so that `k` is only *nondecreasing*; with that
  hypothesis the claim is false (`fh_singleCrossing_printed_false`: `k` constant and the curves
  coincide).
* Specialisation, p. 114: at a crossing `z*`, Foreign is cheaper on `[0, z*)` and Home on
  `(z*, 1]` (`fh_specialisation`), and Foreign is weakly cheaper exactly on `[0, z*]` (via
  Obstfeld–Rogoff's `DFSStatic.home_produces_iff`, `fh_foreign_weakly_cheaper_iff`).
* (4.13) `rK = (1−θ)(wL + qH)/θ` from Shephard's lemma and factor-market clearing over Home's
  range of activities (`equation_4_13`), and its first-round consequence: at fixed wages a
  capital outflow raises the rental (`equation_4_13_rental_rises`).
-/

namespace Feenstra.IntermediateInputs

open Set

/-- Feenstra, (4.8), p. 111: output of input `z` from unskilled labour `L`, skilled labour `H`
and capital `K`, `A min(L/a_L, H/a_H)^θ K^{1−θ}` (Leontief in the two kinds of labour inside a
Cobb–Douglas in labour and capital). -/
noncomputable def fhOutput (A θ aL aH L H K : ℝ) : ℝ :=
  A * min (L / aL) (H / aH) ^ θ * K ^ (1 - θ)

/-- Feenstra, p. 112: the constant of the unit-cost function (4.9),
`B = A⁻¹ θ^{−θ} (1−θ)^{−(1−θ)}`. -/
noncomputable def fhB (A θ : ℝ) : ℝ := A⁻¹ * θ ^ (-θ) * (1 - θ) ^ (-(1 - θ))

/-- Feenstra, (4.9), p. 112: the unit cost `c(w, q, r, z) = B [w a_L(z) + q a_H(z)]^θ r^{1−θ}`,
written for given requirements `a_L = a_L(z)`, `a_H = a_H(z)`. -/
noncomputable def fhUnitCost (B θ w q r aL aH : ℝ) : ℝ :=
  B * (w * aL + q * aH) ^ θ * r ^ (1 - θ)

/-- The constant `B` of (4.9) times the factor-price terms, rewritten with the Cobb–Douglas
weights: `B s^θ r^{1−θ} = A⁻¹ (s/θ)^θ (r/(1−θ))^{1−θ}`. -/
theorem fhB_mul {A θ s r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : 0 < s) (hr : 0 < r) :
    fhB A θ * s ^ θ * r ^ (1 - θ) = A⁻¹ * ((s / θ) ^ θ * (r / (1 - θ)) ^ (1 - θ)) := by
  have h1 : 0 < 1 - θ := by linarith
  unfold fhB
  rw [Real.div_rpow hs.le hθ0.le, Real.div_rpow hr.le h1.le, Real.rpow_neg hθ0.le,
    Real.rpow_neg h1.le]
  have : 0 < θ ^ θ := Real.rpow_pos_of_pos hθ0 θ
  have : 0 < (1 - θ) ^ (1 - θ) := Real.rpow_pos_of_pos h1 _
  field_simp

/-- Feenstra, (4.8)→(4.9), p. 112: cost duality for the Feenstra–Hanson technology. With
`A > 0`, `0 < θ < 1` and positive prices and requirements, the least cost `wL + qH + rK` of
producing one unit of (4.8) is `B (w a_L + q a_H)^θ r^{1−θ}` with `B = A⁻¹θ^{−θ}(1−θ)^{−(1−θ)}`. -/
theorem equation_4_9 {A θ w q r aL aH : ℝ} (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) :
    IsLeast {C | ∃ L H K : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ 0 ≤ K ∧ 1 ≤ fhOutput A θ aL aH L H K ∧
      C = w * L + q * H + r * K} (fhUnitCost (fhB A θ) θ w q r aL aH) := by
  have h1 : 0 < 1 - θ := by linarith
  set s := w * aL + q * aH with hs_def
  have hs : 0 < s := by positivity
  set X := (s / θ) ^ θ * (r / (1 - θ)) ^ (1 - θ) with hX
  have hP1 : 0 < (s / θ) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have hP2 : 0 < (r / (1 - θ)) ^ (1 - θ) := Real.rpow_pos_of_pos (by positivity) _
  have hXpos : 0 < X := mul_pos hP1 hP2
  have hc : fhUnitCost (fhB A θ) θ w q r aL aH = A⁻¹ * X := by
    unfold fhUnitCost
    exact fhB_mul hθ0 hθ1 hs hr
  rw [hc]
  constructor
  · -- attainment
    set C0 := A⁻¹ * X with hC0
    have hC0pos : 0 < C0 := by positivity
    set m0 := θ * C0 / s with hm0
    have hm0pos : 0 < m0 := by positivity
    set K0 := (1 - θ) * C0 / r with hK0
    have hK0pos : 0 < K0 := by positivity
    refine ⟨aL * m0, aH * m0, K0, by positivity, by positivity, hK0pos.le, ?_, ?_⟩
    · unfold fhOutput
      rw [mul_div_cancel_left₀ _ haL.ne', mul_div_cancel_left₀ _ haH.ne', min_self]
      have em : m0 = (s / θ)⁻¹ * C0 := by rw [hm0, inv_div]; ring
      have eK : K0 = (r / (1 - θ))⁻¹ * C0 := by rw [hK0, inv_div]; ring
      rw [em, eK, Real.mul_rpow (by positivity) hC0pos.le,
        Real.mul_rpow (by positivity) hC0pos.le, Real.inv_rpow (by positivity),
        Real.inv_rpow (by positivity)]
      have eC : C0 ^ θ * C0 ^ (1 - θ) = C0 := by
        rw [← Real.rpow_add hC0pos]; simp
      have : A * (((s / θ) ^ θ)⁻¹ * C0 ^ θ) * (((r / (1 - θ)) ^ (1 - θ))⁻¹ * C0 ^ (1 - θ))
          = 1 := by
        calc _ = A * (((s / θ) ^ θ)⁻¹ * ((r / (1 - θ)) ^ (1 - θ))⁻¹) *
              (C0 ^ θ * C0 ^ (1 - θ)) := by ring
          _ = 1 := by rw [eC, hC0, hX]; field_simp
      rw [this]
    · rw [hm0, hK0]
      field_simp
      ring
  · -- lower bound
    rintro C ⟨L, H, K, hL, hH, hK, hout, rfl⟩
    unfold fhOutput at hout
    set m := min (L / aL) (H / aH) with hm
    have hm0 : 0 ≤ m := le_min (div_nonneg hL haL.le) (div_nonneg hH haH.le)
    have hLm : aL * m ≤ L := by
      have := min_le_left (L / aL) (H / aH)
      rw [le_div_iff₀ haL] at this
      linarith
    have hHm : aH * m ≤ H := by
      have := min_le_right (L / aL) (H / aH)
      rw [le_div_iff₀ haH] at this
      linarith
    have hcost : s * m + r * K ≤ w * L + q * H + r * K := by
      rw [hs_def]
      nlinarith [mul_le_mul_of_nonneg_left hLm hw.le, mul_le_mul_of_nonneg_left hHm hq.le]
    have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ) (w₂ := 1 - θ)
      (p₁ := s / θ * m) (p₂ := r / (1 - θ) * K) hθ0.le h1.le (by positivity) (by positivity)
      (by ring)
    rw [Real.mul_rpow (by positivity) hm0, Real.mul_rpow (by positivity) hK] at amgm
    have hrhs : θ * (s / θ * m) + (1 - θ) * (r / (1 - θ) * K) = s * m + r * K := by
      field_simp
    rw [hrhs] at amgm
    have hmK : A⁻¹ ≤ m ^ θ * K ^ (1 - θ) := by
      rw [inv_le_iff_one_le_mul₀' hA]
      linarith [show A * m ^ θ * K ^ (1 - θ) = A * (m ^ θ * K ^ (1 - θ)) by ring]
    have : A⁻¹ * X ≤ X * (m ^ θ * K ^ (1 - θ)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hmK hXpos.le
    calc A⁻¹ * X ≤ X * (m ^ θ * K ^ (1 - θ)) := this
      _ = (s / θ) ^ θ * m ^ θ * ((r / (1 - θ)) ^ (1 - θ) * K ^ (1 - θ)) := by rw [hX]; ring
      _ ≤ s * m + r * K := amgm
      _ ≤ _ := hcost

/-- Shephard's lemma for (4.9): the unit demand for unskilled labour, `∂c/∂w`. -/
noncomputable def fhCostW (B θ w q r aL aH : ℝ) : ℝ :=
  θ * B * (w * aL + q * aH) ^ (θ - 1) * aL * r ^ (1 - θ)

/-- Shephard's lemma for (4.9): the unit demand for skilled labour, `∂c/∂q`. -/
noncomputable def fhCostQ (B θ w q r aL aH : ℝ) : ℝ :=
  θ * B * (w * aL + q * aH) ^ (θ - 1) * aH * r ^ (1 - θ)

/-- Shephard's lemma for (4.9): the unit demand for capital, `∂c/∂r`. -/
noncomputable def fhCostR (B θ w q r aL aH : ℝ) : ℝ :=
  (1 - θ) * B * (w * aL + q * aH) ^ θ * r ^ (-θ)

/-- Feenstra, p. 114 (used in (4.12)): the partial derivative of the unit cost (4.9) in the
unskilled wage is `fhCostW`. -/
theorem fhUnitCost_hasDerivAt_w {B θ w q r aL aH : ℝ} (hs : 0 < w * aL + q * aH) :
    HasDerivAt (fun w' => fhUnitCost B θ w' q r aL aH) (fhCostW B θ w q r aL aH) w := by
  unfold fhUnitCost fhCostW
  have h : HasDerivAt (fun w' : ℝ => w' * aL + q * aH) aL w := by
    simpa using ((hasDerivAt_id w).mul_const aL).add_const (q * aH)
  have := ((h.rpow_const (p := θ) (Or.inl hs.ne')).const_mul B).mul_const (r ^ (1 - θ))
  convert this using 1
  ring

/-- Feenstra, p. 114 (used in (4.12)): the partial derivative of the unit cost (4.9) in the
skilled wage is `fhCostQ`. -/
theorem fhUnitCost_hasDerivAt_q {B θ w q r aL aH : ℝ} (hs : 0 < w * aL + q * aH) :
    HasDerivAt (fun q' => fhUnitCost B θ w q' r aL aH) (fhCostQ B θ w q r aL aH) q := by
  unfold fhUnitCost fhCostQ
  have h : HasDerivAt (fun q' : ℝ => w * aL + q' * aH) aH q := by
    simpa using ((hasDerivAt_id q).mul_const aH).const_add (w * aL)
  have := ((h.rpow_const (p := θ) (Or.inl hs.ne')).const_mul B).mul_const (r ^ (1 - θ))
  convert this using 1
  ring

/-- Feenstra, p. 114 (used in (4.13)): the partial derivative of the unit cost (4.9) in the
rental is `fhCostR`. -/
theorem fhUnitCost_hasDerivAt_r {B θ w q r aL aH : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r' => fhUnitCost B θ w q r' aL aH) (fhCostR B θ w q r aL aH) r := by
  unfold fhUnitCost fhCostR
  have := ((hasDerivAt_id' r).rpow_const (p := 1 - θ) (Or.inl hr.ne')).const_mul
    (B * (w * aL + q * aH) ^ θ)
  convert this using 1
  rw [show (1 - θ) - 1 = -θ by ring]
  ring

/-- Feenstra, p. 114: in (4.9) labour's cost share is `θ`: `w c_w + q c_q = θ c`. -/
theorem fhUnitCost_labourShare {B θ w q r aL aH : ℝ} (hs : 0 < w * aL + q * aH) :
    w * fhCostW B θ w q r aL aH + q * fhCostQ B θ w q r aL aH =
      θ * fhUnitCost B θ w q r aL aH := by
  unfold fhCostW fhCostQ fhUnitCost
  rw [Real.rpow_sub_one hs.ne']
  field_simp

/-- Feenstra, p. 114: in (4.9) capital's cost share is `1 − θ`: `r c_r = (1 − θ) c`. -/
theorem fhUnitCost_capitalShare {B θ w q r aL aH : ℝ} (hr : 0 < r) :
    r * fhCostR B θ w q r aL aH = (1 - θ) * fhUnitCost B θ w q r aL aH := by
  unfold fhCostR fhUnitCost
  rw [show (1 - θ) = 1 + -θ by ring, Real.rpow_add hr, Real.rpow_one]
  ring

/-- Feenstra, p. 113: the ratio of Home's to Foreign's unit cost (4.9) of activity `z`,
`c(w, q, r, z)/c*(w*, q*, r*, z)`; Foreign's cost has its own constant `B*` (from `A*`). -/
noncomputable def fhRelCost (B Bs θ w q r ws qs rs : ℝ) (aL aH : ℝ → ℝ) (z : ℝ) : ℝ :=
  fhUnitCost B θ w q r (aL z) (aH z) / fhUnitCost Bs θ ws qs rs (aL z) (aH z)

/-- Feenstra, p. 113: the relative cost depends on the activity only through
`k = a_H/a_L`: `c/c* = (B r^{1−θ})/(B* r*^{1−θ}) · ((w + qk)/(w* + q*k))^θ`. -/
theorem fh_relCost_eq {B Bs θ w q r ws qs rs aL aH : ℝ} (hBs : 0 < Bs) (hw : 0 < w)
    (hq : 0 < q) (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs) (haL : 0 < aL) (haH : 0 < aH) :
    fhUnitCost B θ w q r aL aH / fhUnitCost Bs θ ws qs rs aL aH =
      B * r ^ (1 - θ) / (Bs * rs ^ (1 - θ)) *
        ((w + q * (aH / aL)) / (ws + qs * (aH / aL))) ^ θ := by
  have e : (w + q * (aH / aL)) / (ws + qs * (aH / aL)) =
      (w * aL + q * aH) / (ws * aL + qs * aH) := by
    field_simp
  rw [e, Real.div_rpow (by positivity) (by positivity)]
  unfold fhUnitCost
  have : 0 < (ws * aL + qs * aH) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
  field_simp

/-- Feenstra, p. 113: under (4.11) `q/w < q*/w*`, the ratio of Home's to Foreign's labour cost
per unit of the Leontief labour bundle, `(w + qk)/(w* + q*k)`, is strictly decreasing in the
skill intensity `k ≥ 0`. -/
theorem fh_labourCostRatio_lt {w q ws qs k1 k2 : ℝ} (hw : 0 < w) (hws : 0 < ws)
    (hqs : 0 < qs) (h411 : q / w < qs / ws) (hk1 : 0 ≤ k1) (hk : k1 < k2) :
    (w + q * k2) / (ws + qs * k2) < (w + q * k1) / (ws + qs * k1) := by
  rw [div_lt_div_iff₀ hw hws] at h411
  have hk2 : 0 ≤ k2 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 h411)]

/-- Feenstra, p. 113 (Feenstra and Hanson 1996), with the hypothesis made strict: under (4.11)
`q/w < q*/w*` and with `k = a_H/a_L` *strictly* increasing on `[0,1]`, the relative cost
`c/c*` is strictly decreasing in `z`. -/
theorem fh_relCost_strictAntiOn {B Bs θ w q r ws qs rs : ℝ} {aL aH : ℝ → ℝ} (hB : 0 < B)
    (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws)
    (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) :
    StrictAntiOn (fhRelCost B Bs θ w q r ws qs rs aL aH) (Icc 0 1) := by
  intro z1 hz1 z2 hz2 h12
  unfold fhRelCost
  rw [fh_relCost_eq hBs hw hq hws hqs hrs (haL z1 hz1) (haH z1 hz1),
    fh_relCost_eq hBs hw hq hws hqs hrs (haL z2 hz2) (haH z2 hz2)]
  have hk12 := hk hz1 hz2 h12
  have hk1 : 0 ≤ aH z1 / aL z1 := (div_pos (haH z1 hz1) (haL z1 hz1)).le
  have hlt := fh_labourCostRatio_lt hw hws hqs h411 hk1 hk12
  have hpos : 0 ≤ (w + q * (aH z2 / aL z2)) / (ws + qs * (aH z2 / aL z2)) := by
    have := (div_pos (haH z2 hz2) (haL z2 hz2)).le
    positivity
  have hc : 0 < B * r ^ (1 - θ) / (Bs * rs ^ (1 - θ)) := by
    have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
    have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    positivity
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hpos hlt hθ) hc

/-- Feenstra, p. 113 (Figure 4.5): under (4.11) and `k` strictly increasing, the cost loci `CC`
and `C*C*` intersect at most once on `[0,1]`. -/
theorem fh_singleCrossing {B Bs θ w q r ws qs rs : ℝ} {aL aH : ℝ → ℝ} (hB : 0 < B)
    (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws)
    (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) :
    Set.Subsingleton {z ∈ Icc (0 : ℝ) 1 |
      fhUnitCost B θ w q r (aL z) (aH z) = fhUnitCost Bs θ ws qs rs (aL z) (aH z)} := by
  rintro z1 ⟨hz1, e1⟩ z2 ⟨hz2, e2⟩
  have hA := fh_relCost_strictAntiOn hB hBs hθ hw hq hr hws hqs hrs h411 haL haH hk
  refine hA.injOn hz1 hz2 ?_
  have p1 : 0 < fhUnitCost Bs θ ws qs rs (aL z1) (aH z1) := by
    unfold fhUnitCost
    have := haL z1 hz1
    have := haH z1 hz1
    have : 0 < (ws * aL z1 + qs * aH z1) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
    have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    positivity
  have p2 : 0 < fhUnitCost Bs θ ws qs rs (aL z2) (aH z2) := by
    unfold fhUnitCost
    have := haL z2 hz2
    have := haH z2 hz2
    have : 0 < (ws * aL z2 + qs * aH z2) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
    have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    positivity
  unfold fhRelCost
  rw [e1, e2, div_self p1.ne', div_self p2.ne']

/-- Feenstra, p. 111/113, the single-crossing claim with the book's hypothesis is false: the
book orders activities so that `a_H/a_L` is only *nondecreasing*, and then the loci can coincide
on an interval. With `θ = 1/2`, `(w, q, r) = (1, 1, 1)`, `(w*, q*, r*) = (1, 2, 2)` (so (4.11)
holds), `a_L = a_H = 1` (so `k` is constant, hence nondecreasing) and `B` chosen to match
`B* = 1`, every activity is a crossing. -/
theorem fh_singleCrossing_printed_false :
    ¬ ∀ (B Bs θ w q r ws qs rs : ℝ) (aL aH : ℝ → ℝ), 0 < B → 0 < Bs → 0 < θ → θ < 1 →
      0 < w → 0 < q → 0 < r → 0 < ws → 0 < qs → 0 < rs → q / w < qs / ws → r < rs →
      (∀ z, 0 < aL z) → (∀ z, 0 < aH z) → MonotoneOn (fun z => aH z / aL z) (Icc 0 1) →
      Set.Subsingleton {z ∈ Icc (0 : ℝ) 1 |
        fhUnitCost B θ w q r (aL z) (aH z) = fhUnitCost Bs θ ws qs rs (aL z) (aH z)} := by
  intro h
  set u := fhUnitCost 1 (1 / 2) 1 1 1 1 1 with hu
  set v := fhUnitCost 1 (1 / 2) 1 2 2 1 1 with hv
  have hupos : 0 < u := by
    rw [hu]; unfold fhUnitCost
    have : 0 < ((1 : ℝ) * 1 + 1 * 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hvpos : 0 < v := by
    rw [hv]; unfold fhUnitCost
    have : 0 < ((1 : ℝ) * 1 + 2 * 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have : 0 < (2 : ℝ) ^ (1 - (1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hcross : fhUnitCost (v / u) (1 / 2) 1 1 1 1 1 = fhUnitCost 1 (1 / 2) 1 2 2 1 1 := by
    have e : fhUnitCost (v / u) (1 / 2) 1 1 1 1 1 = v / u * u := by
      rw [hu]; unfold fhUnitCost; ring
    rw [e, div_mul_cancel₀ v hupos.ne']
  have hsub := h (v / u) 1 (1 / 2) 1 1 1 1 2 2 (fun _ => 1) (fun _ => 1) (by positivity)
    one_pos (by norm_num) (by norm_num) one_pos one_pos one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => one_pos) (fun _ => one_pos)
    (by simpa using monotoneOn_const)
  have := @hsub 0 ⟨⟨le_rfl, zero_le_one⟩, hcross⟩ 1 ⟨⟨zero_le_one, le_rfl⟩, hcross⟩
  norm_num at this

/-- Positivity of the unit cost (4.9) at positive prices and requirements. -/
theorem fhUnitCost_pos {B θ w q r aL aH : ℝ} (hB : 0 < B) (hw : 0 < w) (hq : 0 < q)
    (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) : 0 < fhUnitCost B θ w q r aL aH := by
  unfold fhUnitCost
  have : 0 < (w * aL + q * aH) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  positivity

/-- Feenstra, p. 114 (Figure 4.5): given the unique crossing `z*` (`c(z*) = c*(z*)`), Foreign
has the lower unit cost on `[0, z*)` and Home on `(z*, 1]`, so Foreign specialises in
`[0, z*)` and Home in `(z*, 1]`. -/
theorem fh_specialisation {B Bs θ w q r ws qs rs zs : ℝ} {aL aH : ℝ → ℝ} (hB : 0 < B)
    (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws)
    (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (z < zs → fhUnitCost Bs θ ws qs rs (aL z) (aH z) < fhUnitCost B θ w q r (aL z) (aH z)) ∧
      (zs < z → fhUnitCost B θ w q r (aL z) (aH z) < fhUnitCost Bs θ ws qs rs (aL z) (aH z)) := by
  have hA := fh_relCost_strictAntiOn hB hBs hθ hw hq hr hws hqs hrs h411 haL haH hk
  have hps := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL z hz) (haH z hz)
  have hpz := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hpz.ne']
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have := hA hz hzs hlt
    rw [h1] at this
    unfold fhRelCost at this
    exact (one_lt_div hps).1 this
  · have := hA hzs hz hlt
    rw [h1] at this
    unfold fhRelCost at this
    exact (div_lt_one hps).1 this

/-- Feenstra, p. 114, in the form of Obstfeld–Rogoff's DFS lemma `home_produces_iff`: Foreign's
unit cost is weakly below Home's exactly on `[0, z*]`. -/
theorem fh_foreign_weakly_cheaper_iff {B Bs θ w q r ws qs rs zs : ℝ} {aL aH : ℝ → ℝ}
    (hB : 0 < B) (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r)
    (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    fhUnitCost Bs θ ws qs rs (aL z) (aH z) ≤ fhUnitCost B θ w q r (aL z) (aH z) ↔ z ≤ zs := by
  have hA := fh_relCost_strictAntiOn hB hBs hθ hw hq hr hws hqs hrs h411 haL haH hk
  have hps := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL z hz) (haH z hz)
  have hpz := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hpz.ne']
  have := ObstfeldRogoff.RealExchangeRate.DFSStatic.home_produces_iff hA hz hzs
  rw [h1] at this
  unfold fhRelCost at this
  rw [← this, one_le_div hps]

/-- Continuity of the unit cost (4.9) and its Shephard derivatives along the activities, for
continuous positive requirements. -/
theorem fhUnitCost_continuousOn {B θ w q r : ℝ} {aL aH : ℝ → ℝ} {s : Set ℝ} (hw : 0 < w)
    (hq : 0 < q) (haLc : ContinuousOn aL s) (haHc : ContinuousOn aH s)
    (haL : ∀ z ∈ s, 0 < aL z) (haH : ∀ z ∈ s, 0 < aH z) :
    ContinuousOn (fun z => fhUnitCost B θ w q r (aL z) (aH z)) s ∧
      ContinuousOn (fun z => fhCostW B θ w q r (aL z) (aH z)) s ∧
      ContinuousOn (fun z => fhCostQ B θ w q r (aL z) (aH z)) s ∧
      ContinuousOn (fun z => fhCostR B θ w q r (aL z) (aH z)) s := by
  have hlin : ContinuousOn (fun z => w * aL z + q * aH z) s :=
    (continuousOn_const.mul haLc).add (continuousOn_const.mul haHc)
  have hne : ∀ z ∈ s, w * aL z + q * aH z ≠ 0 := fun z hz => by
    have := haL z hz; have := haH z hz; positivity
  have hp1 := hlin.rpow_const (p := θ) fun z hz => Or.inl (hne z hz)
  have hp2 := hlin.rpow_const (p := θ - 1) fun z hz => Or.inl (hne z hz)
  unfold fhUnitCost fhCostW fhCostQ fhCostR
  refine ⟨(continuousOn_const.mul hp1).mul continuousOn_const,
    (((continuousOn_const.mul continuousOn_const).mul hp2).mul haLc).mul continuousOn_const,
    (((continuousOn_const.mul continuousOn_const).mul hp2).mul haHc).mul continuousOn_const,
    ((continuousOn_const.mul continuousOn_const).mul hp1).mul continuousOn_const⟩

/-- Feenstra, (4.13), p. 114: with Home producing the activities `[z*, 1]` in quantities `x(z)`,
factor-market clearing (`L = ∫ c_w x`, `H = ∫ c_q x`, `K = ∫ c_r x`, Shephard's lemma) and GDP
`Y = ∫ c x`, labour earns the share `θ` and capital `1 − θ`: `wL + qH = θY`, `rK = (1−θ)Y`,
hence `(wL + qH)(1 − θ)/θ = rK`. -/
theorem equation_4_13 {B θ w q r zs L H K Y : ℝ} {aL aH x : ℝ → ℝ} (hθ : 0 < θ) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (hzs : zs ≤ 1) (haLc : ContinuousOn aL (Icc zs 1))
    (haHc : ContinuousOn aH (Icc zs 1)) (hxc : ContinuousOn x (Icc zs 1))
    (haL : ∀ z ∈ Icc zs 1, 0 < aL z) (haH : ∀ z ∈ Icc zs 1, 0 < aH z)
    (hL : L = ∫ z in zs..1, fhCostW B θ w q r (aL z) (aH z) * x z)
    (hH : H = ∫ z in zs..1, fhCostQ B θ w q r (aL z) (aH z) * x z)
    (hK : K = ∫ z in zs..1, fhCostR B θ w q r (aL z) (aH z) * x z)
    (hY : Y = ∫ z in zs..1, fhUnitCost B θ w q r (aL z) (aH z) * x z) :
    w * L + q * H = θ * Y ∧ r * K = (1 - θ) * Y ∧ (w * L + q * H) / θ * (1 - θ) = r * K := by
  obtain ⟨hc, hcw, hcq, hcr⟩ := fhUnitCost_continuousOn (B := B) (θ := θ) (r := r) hw hq haLc
    haHc haL haH
  have iW : IntervalIntegrable (fun z => w * (fhCostW B θ w q r (aL z) (aH z) * x z))
      MeasureTheory.volume zs 1 := ((hcw.mul hxc).intervalIntegrable_of_Icc hzs).const_mul w
  have iQ : IntervalIntegrable (fun z => q * (fhCostQ B θ w q r (aL z) (aH z) * x z))
      MeasureTheory.volume zs 1 := ((hcq.mul hxc).intervalIntegrable_of_Icc hzs).const_mul q
  have hlab : w * L + q * H = θ * Y := by
    rw [hL, hH, hY, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add iW iQ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hzs] at hz
    have hs : 0 < w * aL z + q * aH z := by
      have := haL z hz; have := haH z hz; positivity
    have := fhUnitCost_labourShare (B := B) (θ := θ) (r := r) hs
    linear_combination (x z) * this
  have hcap : r * K = (1 - θ) * Y := by
    rw [hK, hY, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [← mul_assoc, fhUnitCost_capitalShare hr, mul_assoc]
  refine ⟨hlab, hcap, ?_⟩
  rw [hlab, hcap]
  field_simp

/-- Feenstra, p. 115: by (4.13), at fixed wages and labour endowments the rental is
`r = (1 − θ)(wL + qH)/(θK)`, so a capital outflow `K' < K` raises it (`r < r'`); applied
abroad with `K* < K*'`, the inflow lowers `r*`. -/
theorem equation_4_13_rental_rises {θ w q L H r r' K K' : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hwage : 0 < w * L + q * H) (hK' : 0 < K') (hKK : K' < K)
    (e : (w * L + q * H) / θ * (1 - θ) = r * K) (e' : (w * L + q * H) / θ * (1 - θ) = r' * K') :
    r < r' := by
  have hpos : 0 < (w * L + q * H) / θ * (1 - θ) := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hr' : 0 < r' := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

end Feenstra.IntermediateInputs

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A continuum of inputs: relative labour demand and a capital flow (Feenstra, Ch. 4, pp. 114–117)

With the Cobb–Douglas final good (4.10), spending on input `z` is `α(z)E`, so `x(z) = α(z)E/c(z)`.
Write `k = a_H/a_L` and `ρ = q/w`. Then Home's relative demand (4.12) over its range `[z*, 1]` is

  `D(z*) = ∫_{z*}^1 α k/(1 + ρk) / ∫_{z*}^1 α/(1 + ρk)` (`fhRelDemand α k ρ z* 1`),

and Foreign's is the same over `[0, z*]` (`fhRelDemand α k ρ* 0 z*`); `E`, `θ`, `B` and `r` cancel,
so input prices (footnote 12) do not move the relative demand.

* (4.12) from Shephard's lemma (`equation_4_12`).
* `D` is strictly decreasing in the relative wage `q/w` (`equation_4_12_strictAnti_relWage`), by
  reweighting: the new weights are the old ones times an increasing function of `k`.
* `D` rises when Home's range contracts from below (`equation_4_12_strictMono_cutoff`), and `D*`
  rises when Foreign's range expands at the top (`equation_4_12_foreign_strictMono_cutoff`).
* p. 115, a capital flow at fixed wages: `r` up, `r*` down raises the cutoff
  (`fhCapitalFlow_cutoff_rises`), and both relative demands shift out (`fhCapitalFlow_firstRound`).
  p. 117: any rise in the activity-independent factor of `c/c*` does the same (`fh_cutoff_rises`),
  e.g. faster technical progress abroad (`fhForeignProgress_cutoff_rises`).
* p. 116, the final equilibrium: the book asserts that `q/w` rises in both countries. What follows
  from market clearing with fixed labour endowments: `q/w` rises at Home iff the cutoff rises, and
  likewise abroad (`fhCapitalFlow_relWages_move_together`). So relative wages always move together
  in the two countries. Whether the cutoff rises in the final equilibrium is not derived in the
  book (cited to Feenstra and Hanson 1996) and is not proved here.
* `fhRelDemand_hyps_instance`: `α = 1`, `k(z) = 1 + z` satisfy the regularity hypotheses.
-/

namespace Feenstra.IntermediateInputs

open Set

/-- Feenstra, (4.12), p. 114, in the reduced form: the relative demand for skilled labour over
the activities `[a, b]`, `∫ α k/(1 + ρk) / ∫ α/(1 + ρk)`, with `ρ = q/w` and `k = a_H/a_L`. -/
noncomputable def fhRelDemand (α k : ℝ → ℝ) (ρ a b : ℝ) : ℝ :=
  (∫ z in a..b, α z * k z / (1 + ρ * k z)) / ∫ z in a..b, α z / (1 + ρ * k z)

/-- Continuity of the two integrands of (4.12). -/
theorem fhWeight_continuousOn {α k : ℝ → ℝ} {ρ : ℝ} {s : Set ℝ} (hα : ContinuousOn α s)
    (hk : ContinuousOn k s) (hk0 : ∀ z ∈ s, 0 ≤ k z) (hρ : 0 ≤ ρ) :
    ContinuousOn (fun z => α z * k z / (1 + ρ * k z)) s ∧
      ContinuousOn (fun z => α z / (1 + ρ * k z)) s := by
  have hd : ContinuousOn (fun z => 1 + ρ * k z) s :=
    continuousOn_const.add (continuousOn_const.mul hk)
  have hne : ∀ z ∈ s, 1 + ρ * k z ≠ 0 := fun z hz => by
    have := hk0 z hz; positivity
  exact ⟨(hα.mul hk).div hd hne, hα.div hd hne⟩

/-- The pointwise form of (4.12): with `x = αE/c`, the skilled-labour demand of activity `z` is
`c_q x = (θE/w) · α k/(1 + ρk)`. -/
theorem fh_costQ_mul_demand {B θ w q r aL aH α E : ℝ} (hB : 0 < B) (hw : 0 < w) (hq : 0 < q)
    (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) :
    fhCostQ B θ w q r aL aH * (α * E / fhUnitCost B θ w q r aL aH) =
      θ * E / w * (α * (aH / aL) / (1 + q / w * (aH / aL))) := by
  have hs : 0 < w * aL + q * aH := by positivity
  unfold fhCostQ fhUnitCost
  rw [Real.rpow_sub_one hs.ne']
  have : 0 < (w * aL + q * aH) ^ θ := Real.rpow_pos_of_pos hs θ
  have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  field_simp

/-- The pointwise form of (4.12): with `x = αE/c`, the unskilled-labour demand of activity `z`
is `c_w x = (θE/w) · α/(1 + ρk)`. -/
theorem fh_costW_mul_demand {B θ w q r aL aH α E : ℝ} (hB : 0 < B) (hw : 0 < w) (hq : 0 < q)
    (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) :
    fhCostW B θ w q r aL aH * (α * E / fhUnitCost B θ w q r aL aH) =
      θ * E / w * (α / (1 + q / w * (aH / aL))) := by
  have hs : 0 < w * aL + q * aH := by positivity
  unfold fhCostW fhUnitCost
  rw [Real.rpow_sub_one hs.ne']
  have : 0 < (w * aL + q * aH) ^ θ := Real.rpow_pos_of_pos hs θ
  have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  field_simp

/-- Feenstra, (4.12), p. 114: with Cobb–Douglas spending `x(z) = α(z)E/c(z)` (4.10), Home's
relative demand `∫_{z*}^1 (∂c/∂q) x / ∫_{z*}^1 (∂c/∂w) x` equals `fhRelDemand α k (q/w) z* 1`
with `k = a_H/a_L`; it depends on factor prices only through `q/w`. -/
theorem equation_4_12 {B θ w q r E zs : ℝ} {α aL aH : ℝ → ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (hE : 0 < E) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hzs : zs ≤ 1)
    (haL : ∀ z ∈ Icc zs 1, 0 < aL z) (haH : ∀ z ∈ Icc zs 1, 0 < aH z) :
    (∫ z in zs..1, fhCostQ B θ w q r (aL z) (aH z) *
        (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) /
      (∫ z in zs..1, fhCostW B θ w q r (aL z) (aH z) *
        (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) =
      fhRelDemand α (fun z => aH z / aL z) (q / w) zs 1 := by
  have e1 : (∫ z in zs..1, fhCostQ B θ w q r (aL z) (aH z) *
      (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) =
      ∫ z in zs..1, θ * E / w * (α z * (aH z / aL z) / (1 + q / w * (aH z / aL z))) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hzs] at hz
    exact fh_costQ_mul_demand hB hw hq hr (haL z hz) (haH z hz)
  have e2 : (∫ z in zs..1, fhCostW B θ w q r (aL z) (aH z) *
      (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) =
      ∫ z in zs..1, θ * E / w * (α z / (1 + q / w * (aH z / aL z))) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hzs] at hz
    exact fh_costW_mul_demand hB hw hq hr (haL z hz) (haH z hz)
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Positivity of the denominator of (4.12) on a nondegenerate interval. -/
theorem fhRelDemand_denom_pos {α k : ℝ → ℝ} {ρ a b : ℝ} (hab : a < b)
    (hα : ContinuousOn α (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hαpos : ∀ z ∈ Icc a b, 0 < α z) (hk0 : ∀ z ∈ Icc a b, 0 ≤ k z) (hρ : 0 ≤ ρ) :
    0 < ∫ z in a..b, α z / (1 + ρ * k z) := by
  refine intervalIntegral.integral_pos hab (fhWeight_continuousOn hα hk hk0 hρ).2
    (fun z hz => ?_) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
  · have := hαpos z (Ioc_subset_Icc_self hz); have := hk0 z (Ioc_subset_Icc_self hz)
    positivity
  · have := hαpos a ⟨le_rfl, hab.le⟩; have := hk0 a ⟨le_rfl, hab.le⟩
    positivity

/-- Feenstra, p. 114 (Figure 4.6): the relative demand (4.12) is strictly decreasing in the
relative wage `ρ = q/w`, for any positive continuous weights `α` and any continuous `k ≥ 0` that
is not constant on the range of activities. -/
theorem equation_4_12_strictAnti_relWage {α k : ℝ → ℝ} {ρ1 ρ2 a b : ℝ} (hab : a < b)
    (hα : ContinuousOn α (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hαpos : ∀ z ∈ Icc a b, 0 < α z) (hk0 : ∀ z ∈ Icc a b, 0 ≤ k z) (hρ1 : 0 ≤ ρ1)
    (hρ : ρ1 < ρ2) (hnc : ∃ z1 ∈ Icc a b, ∃ z2 ∈ Icc a b, k z1 ≠ k z2) :
    fhRelDemand α k ρ2 a b < fhRelDemand α k ρ1 a b := by
  have hρ2 : 0 ≤ ρ2 := by linarith
  obtain ⟨cf1, cg1⟩ := fhWeight_continuousOn hα hk hk0 hρ1
  obtain ⟨cf2, cg2⟩ := fhWeight_continuousOn hα hk hk0 hρ2
  have hM1 := fhRelDemand_denom_pos hab hα hk hαpos hk0 hρ1
  have hM2 := fhRelDemand_denom_pos hab hα hk hαpos hk0 hρ2
  set N1 := ∫ z in a..b, α z * k z / (1 + ρ1 * k z)
  set M1 := ∫ z in a..b, α z / (1 + ρ1 * k z)
  set N2 := ∫ z in a..b, α z * k z / (1 + ρ2 * k z)
  set M2 := ∫ z in a..b, α z / (1 + ρ2 * k z)
  set m := N2 / M2 with hm
  have hN2 : 0 ≤ N2 := intervalIntegral.integral_nonneg hab.le fun z hz => by
    have := hαpos z hz; have := hk0 z hz; positivity
  have hm0 : 0 ≤ m := div_nonneg hN2 hM2.le
  set h := (1 + ρ2 * m) / (1 + ρ1 * m)
  set G := fun z => α z * (ρ2 - ρ1) * (k z - m) ^ 2 /
    ((1 + ρ1 * k z) * (1 + ρ2 * k z) * (1 + ρ1 * m))
  have hG : ∀ z ∈ Icc a b, G z = (α z * k z / (1 + ρ1 * k z) - m * (α z / (1 + ρ1 * k z))) -
      h * (α z * k z / (1 + ρ2 * k z) - m * (α z / (1 + ρ2 * k z))) := by
    intro z hz
    have := hk0 z hz
    have : 0 < 1 + ρ1 * k z := by positivity
    have : 0 < 1 + ρ2 * k z := by positivity
    have : 0 < 1 + ρ1 * m := by positivity
    simp only [G, h]
    field_simp
    ring
  have iab := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) =>
    hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have hint : ∫ z in a..b, G z = (N1 - m * M1) - h * (N2 - m * M2) := by
    rw [intervalIntegral.integral_congr (g := fun z => (α z * k z / (1 + ρ1 * k z) -
      m * (α z / (1 + ρ1 * k z))) - h * (α z * k z / (1 + ρ2 * k z) -
      m * (α z / (1 + ρ2 * k z)))) (fun z hz => by rw [Set.uIcc_of_le hab.le] at hz; exact hG z hz)]
    rw [intervalIntegral.integral_sub ((iab cf1).sub ((iab cg1).const_mul m))
        (((iab cf2).sub ((iab cg2).const_mul m)).const_mul h),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iab cf1)
        ((iab cg1).const_mul m), intervalIntegral.integral_sub (iab cf2) ((iab cg2).const_mul m),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hGpos : 0 < ∫ z in a..b, G z := by
    have hGc : ContinuousOn G (Icc a b) := by
      have hd1 : ContinuousOn (fun z => 1 + ρ1 * k z) (Icc a b) :=
        continuousOn_const.add (continuousOn_const.mul hk)
      have hd2 : ContinuousOn (fun z => 1 + ρ2 * k z) (Icc a b) :=
        continuousOn_const.add (continuousOn_const.mul hk)
      refine ((hα.mul continuousOn_const).mul ((hk.sub continuousOn_const).pow 2)).div
        ((hd1.mul hd2).mul continuousOn_const) fun z hz => ?_
      have := hk0 z hz
      have : 0 < 1 + ρ1 * m := by positivity
      positivity
    have hGnn : ∀ z ∈ Icc a b, 0 ≤ G z := fun z hz => by
      have := hαpos z hz; have := hk0 z hz
      have : 0 ≤ ρ2 - ρ1 := by linarith
      have : 0 < 1 + ρ1 * m := by positivity
      simp only [G]
      positivity
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := hnc
    have hex : ∃ c ∈ Icc a b, k c ≠ m := by
      by_cases h1 : k z1 = m
      · exact ⟨z2, hz2, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨z1, hz1, h1⟩
    obtain ⟨c, hc, hkc⟩ := hex
    refine intervalIntegral.integral_pos hab hGc (fun z hz => hGnn z (Ioc_subset_Icc_self hz))
      ⟨c, hc, ?_⟩
    have := hαpos c hc; have := hk0 c hc
    have : 0 < ρ2 - ρ1 := by linarith
    have : 0 < 1 + ρ1 * m := by positivity
    have : 0 < (k c - m) ^ 2 := by positivity
    simp only [G]
    positivity
  have hz : N2 - m * M2 = 0 := by rw [hm, div_mul_cancel₀ N2 hM2.ne']; ring
  rw [hz, mul_zero, sub_zero] at hint
  have key : m < N1 / M1 := by
    rw [lt_div_iff₀ hM1]
    linarith
  exact key

/-- Feenstra, p. 116 (Figure 4.8): Home's relative demand (4.12) rises when its range of
activities contracts from `[z₁, b]` to `[z₂, b]` (`z₁ < z₂`), if `k` is strictly increasing: the
activities given up are less skill intensive than all those kept. -/
theorem equation_4_12_strictMono_cutoff {α k : ℝ → ℝ} {ρ z1 z2 b : ℝ} (h12 : z1 < z2)
    (h2b : z2 < b) (hα : ContinuousOn α (Icc z1 b)) (hk : ContinuousOn k (Icc z1 b))
    (hαpos : ∀ z ∈ Icc z1 b, 0 < α z) (hk0 : ∀ z ∈ Icc z1 b, 0 ≤ k z) (hρ : 0 ≤ ρ)
    (hkm : StrictMonoOn k (Icc z1 b)) :
    fhRelDemand α k ρ z1 b < fhRelDemand α k ρ z2 b := by
  have sA : Icc z1 z2 ⊆ Icc z1 b := Icc_subset_Icc le_rfl h2b.le
  have sB : Icc z2 b ⊆ Icc z1 b := Icc_subset_Icc h12.le le_rfl
  obtain ⟨cf, cg⟩ := fhWeight_continuousOn hα hk hk0 hρ
  have iA := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc z1 b)) =>
    (hf.mono sA).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h12.le
  have iB := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc z1 b)) =>
    (hf.mono sB).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h2b.le
  have hMB := fhRelDemand_denom_pos h2b (hα.mono sB) (hk.mono sB) (fun z hz => hαpos z (sB hz))
    (fun z hz => hk0 z (sB hz)) hρ
  have hMA := fhRelDemand_denom_pos h12 (hα.mono sA) (hk.mono sA) (fun z hz => hαpos z (sA hz))
    (fun z hz => hk0 z (sA hz)) hρ
  set NA := ∫ z in z1..z2, α z * k z / (1 + ρ * k z)
  set MA := ∫ z in z1..z2, α z / (1 + ρ * k z)
  set NB := ∫ z in z2..b, α z * k z / (1 + ρ * k z)
  set MB := ∫ z in z2..b, α z / (1 + ρ * k z)
  set m := NB / MB with hm
  have hz2b : z2 ∈ Icc z1 b := ⟨h12.le, h2b.le⟩
  -- the mean over the kept range is at least `k z₂`
  have hmk : k z2 ≤ m := by
    have h0 : 0 ≤ ∫ z in z2..b, (α z * k z / (1 + ρ * k z) - k z2 * (α z / (1 + ρ * k z))) := by
      refine intervalIntegral.integral_nonneg h2b.le fun z hz => ?_
      have hzI := sB hz
      have := hαpos z hzI; have := hk0 z hzI
      have hkz : k z2 ≤ k z := hkm.monotoneOn hz2b hzI hz.1
      have : 0 < 1 + ρ * k z := by positivity
      rw [show α z * k z / (1 + ρ * k z) - k z2 * (α z / (1 + ρ * k z)) =
        α z / (1 + ρ * k z) * (k z - k z2) by ring]
      exact mul_nonneg (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub (iB cf) ((iB cg).const_mul _),
      intervalIntegral.integral_const_mul] at h0
    rw [hm, le_div_iff₀ hMB]
    linarith
  -- the activities given up have below-mean skill intensity
  have hA : NA < m * MA := by
    have h0 : 0 < ∫ z in z1..z2, (m * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z)) := by
      have hcont : ContinuousOn (fun z => m * (α z / (1 + ρ * k z)) -
          α z * k z / (1 + ρ * k z)) (Icc z1 z2) :=
        ((continuousOn_const.mul cg).sub cf).mono sA
      refine intervalIntegral.integral_pos h12 hcont (fun z hz => ?_) ⟨z1, ⟨le_rfl, h12.le⟩, ?_⟩
      · have hzI := sA (Ioc_subset_Icc_self hz)
        have := hαpos z hzI; have := hk0 z hzI
        have hkz : k z ≤ k z2 := hkm.monotoneOn hzI hz2b hz.2
        have : 0 < 1 + ρ * k z := by positivity
        rw [show m * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z) =
          α z / (1 + ρ * k z) * (m - k z) by ring]
        exact mul_nonneg (by positivity) (by linarith)
      · have hz1I : z1 ∈ Icc z1 b := ⟨le_rfl, (h12.trans h2b).le⟩
        have := hαpos z1 hz1I; have := hk0 z1 hz1I
        have hkz : k z1 < k z2 := hkm hz1I hz2b h12
        have : 0 < 1 + ρ * k z1 := by positivity
        rw [show m * (α z1 / (1 + ρ * k z1)) - α z1 * k z1 / (1 + ρ * k z1) =
          α z1 / (1 + ρ * k z1) * (m - k z1) by ring]
        exact mul_pos (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub ((iA cg).const_mul _) (iA cf),
      intervalIntegral.integral_const_mul] at h0
    linarith
  have eN : (∫ z in z1..b, α z * k z / (1 + ρ * k z)) = NA + NB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cf) (iB cf)).symm
  have eM : (∫ z in z1..b, α z / (1 + ρ * k z)) = MA + MB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cg) (iB cg)).symm
  unfold fhRelDemand
  rw [eN, eM, div_lt_iff₀ (by linarith)]
  have : NB = m * MB := by rw [hm, div_mul_cancel₀ NB hMB.ne']
  change NA + NB < m * (MA + MB)
  rw [this]
  linarith

/-- Feenstra, p. 116 (Figure 4.8): Foreign's relative demand rises when its range of
activities expands from `[a, z₁]` to `[a, z₂]` (`z₁ < z₂`), if `k` is strictly increasing: the
added activities are more skill intensive than all those already done there. -/
theorem equation_4_12_foreign_strictMono_cutoff {α k : ℝ → ℝ} {ρ a z1 z2 : ℝ} (ha1 : a < z1)
    (h12 : z1 < z2) (hα : ContinuousOn α (Icc a z2)) (hk : ContinuousOn k (Icc a z2))
    (hαpos : ∀ z ∈ Icc a z2, 0 < α z) (hk0 : ∀ z ∈ Icc a z2, 0 ≤ k z) (hρ : 0 ≤ ρ)
    (hkm : StrictMonoOn k (Icc a z2)) :
    fhRelDemand α k ρ a z1 < fhRelDemand α k ρ a z2 := by
  have sA : Icc a z1 ⊆ Icc a z2 := Icc_subset_Icc le_rfl h12.le
  have sB : Icc z1 z2 ⊆ Icc a z2 := Icc_subset_Icc ha1.le le_rfl
  obtain ⟨cf, cg⟩ := fhWeight_continuousOn hα hk hk0 hρ
  have iA := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a z2)) =>
    (hf.mono sA).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ha1.le
  have iB := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a z2)) =>
    (hf.mono sB).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h12.le
  have hMA := fhRelDemand_denom_pos ha1 (hα.mono sA) (hk.mono sA) (fun z hz => hαpos z (sA hz))
    (fun z hz => hk0 z (sA hz)) hρ
  have hMB := fhRelDemand_denom_pos h12 (hα.mono sB) (hk.mono sB) (fun z hz => hαpos z (sB hz))
    (fun z hz => hk0 z (sB hz)) hρ
  set NA := ∫ z in a..z1, α z * k z / (1 + ρ * k z)
  set MA := ∫ z in a..z1, α z / (1 + ρ * k z)
  set NB := ∫ z in z1..z2, α z * k z / (1 + ρ * k z)
  set MB := ∫ z in z1..z2, α z / (1 + ρ * k z)
  set m := NA / MA with hm
  have hz1I : z1 ∈ Icc a z2 := ⟨ha1.le, h12.le⟩
  -- the mean over the old range is at most `k z₁`
  have hmk : m ≤ k z1 := by
    have h0 : 0 ≤ ∫ z in a..z1, (k z1 * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z)) := by
      refine intervalIntegral.integral_nonneg ha1.le fun z hz => ?_
      have hzI := sA hz
      have := hαpos z hzI; have := hk0 z hzI
      have hkz : k z ≤ k z1 := hkm.monotoneOn hzI hz1I hz.2
      have : 0 < 1 + ρ * k z := by positivity
      rw [show k z1 * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z) =
        α z / (1 + ρ * k z) * (k z1 - k z) by ring]
      exact mul_nonneg (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub ((iA cg).const_mul _) (iA cf),
      intervalIntegral.integral_const_mul] at h0
    rw [hm, div_le_iff₀ hMA]
    linarith
  -- the added activities have above-mean skill intensity
  have hB : m * MB < NB := by
    have h0 : 0 < ∫ z in z1..z2, (α z * k z / (1 + ρ * k z) - m * (α z / (1 + ρ * k z))) := by
      have hcont : ContinuousOn (fun z => α z * k z / (1 + ρ * k z) -
          m * (α z / (1 + ρ * k z))) (Icc z1 z2) :=
        (cf.sub (continuousOn_const.mul cg)).mono sB
      refine intervalIntegral.integral_pos h12 hcont (fun z hz => ?_) ⟨z2, ⟨h12.le, le_rfl⟩, ?_⟩
      · have hzI := sB (Ioc_subset_Icc_self hz)
        have := hαpos z hzI; have := hk0 z hzI
        have hkz : k z1 < k z := hkm hz1I hzI hz.1
        have : 0 < 1 + ρ * k z := by positivity
        rw [show α z * k z / (1 + ρ * k z) - m * (α z / (1 + ρ * k z)) =
          α z / (1 + ρ * k z) * (k z - m) by ring]
        exact mul_nonneg (by positivity) (by linarith)
      · have hz2I : z2 ∈ Icc a z2 := ⟨(ha1.trans h12).le, le_rfl⟩
        have := hαpos z2 hz2I; have := hk0 z2 hz2I
        have hkz : k z1 < k z2 := hkm hz1I hz2I h12
        have : 0 < 1 + ρ * k z2 := by positivity
        rw [show α z2 * k z2 / (1 + ρ * k z2) - m * (α z2 / (1 + ρ * k z2)) =
          α z2 / (1 + ρ * k z2) * (k z2 - m) by ring]
        exact mul_pos (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub (iB cf) ((iB cg).const_mul _),
      intervalIntegral.integral_const_mul] at h0
    linarith
  have eN : (∫ z in a..z2, α z * k z / (1 + ρ * k z)) = NA + NB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cf) (iB cf)).symm
  have eM : (∫ z in a..z2, α z / (1 + ρ * k z)) = MA + MB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cg) (iB cg)).symm
  unfold fhRelDemand
  rw [eN, eM, lt_div_iff₀ (by linarith)]
  have : NA = m * MA := by rw [hm, div_mul_cancel₀ NA hMA.ne']
  change NA / MA * (MA + MB) < NA + NB
  rw [← hm, this]
  linarith

/-- Feenstra, pp. 115 and 117: any change that raises the activity-independent factor
`B r^{1−θ}/(B* r*^{1−θ})` of `c/c*` at unchanged wages raises the cutoff, `z* < z'`. This covers a
capital flow, faster capital growth abroad, or faster technical progress abroad (a fall in
`B*`, i.e. a rise in `A*`), which the book says have the same comparative statics. -/
theorem fh_cutoff_rises {B Bs B' Bs' θ w q r ws qs rs r' rs' zs zs' : ℝ}
    {aL aH : ℝ → ℝ} (hB : 0 < B) (hBs : 0 < Bs) (hBs' : 0 < Bs') (hθ0 : 0 < θ)
    (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs)
    (hrs' : 0 < rs') (h411 : q / w < qs / ws)
    (hup : B * r ^ (1 - θ) / (Bs * rs ^ (1 - θ)) < B' * r' ^ (1 - θ) / (Bs' * rs' ^ (1 - θ)))
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hzs' : zs' ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B' θ w q r' (aL zs') (aH zs') =
      fhUnitCost Bs' θ ws qs rs' (aL zs') (aH zs')) :
    zs < zs' := by
  have hA := fh_relCost_strictAntiOn hB hBs hθ0 hw hq hr hws hqs hrs h411 haL haH hk
  have hp := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have hp' := fhUnitCost_pos (θ := θ) hBs' hws hqs hrs' (haL zs' hzs') (haH zs' hzs')
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hp.ne']
  have h1' : fhRelCost B' Bs' θ w q r' ws qs rs' aL aH zs' = 1 := by
    unfold fhRelCost; rw [hcross', div_self hp'.ne']
  have hlt : fhRelCost B Bs θ w q r ws qs rs aL aH zs' <
      fhRelCost B' Bs' θ w q r' ws qs rs' aL aH zs' := by
    unfold fhRelCost
    rw [fh_relCost_eq hBs hw hq hws hqs hrs (haL zs' hzs') (haH zs' hzs'),
      fh_relCost_eq hBs' hw hq hws hqs hrs' (haL zs' hzs') (haH zs' hzs')]
    have hg : 0 < ((w + q * (aH zs' / aL zs')) / (ws + qs * (aH zs' / aL zs'))) ^ θ := by
      have := div_pos (haH zs' hzs') (haL zs' hzs')
      exact Real.rpow_pos_of_pos (by positivity) θ
    exact mul_lt_mul_of_pos_right hup hg
  rw [h1', ← h1] at hlt
  exact (hA.lt_iff_gt hzs' hzs).1 hlt

/-- Feenstra, p. 117: faster technical progress abroad (Hicks-neutral, `A*` rises so `B*` falls
to `B*' < B*`) at unchanged factor prices raises the cutoff, as a capital flow does. -/
theorem fhForeignProgress_cutoff_rises {B Bs Bs' θ w q r ws qs rs zs zs' : ℝ}
    {aL aH : ℝ → ℝ} (hB : 0 < B) (hBs' : 0 < Bs') (hBB : Bs' < Bs) (hθ0 : 0 < θ)
    (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs)
    (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hzs' : zs' ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B θ w q r (aL zs') (aH zs') =
      fhUnitCost Bs' θ ws qs rs (aL zs') (aH zs')) :
    zs < zs' := by
  have p1 : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  have p2 : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
  have hBs : 0 < Bs := hBs'.trans hBB
  refine fh_cutoff_rises hB hBs hBs' hθ0 hw hq hr hws hqs hrs hrs h411 ?_
    haL haH hk hzs hzs' hcross hcross'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : B * r ^ (1 - θ) * rs ^ (1 - θ) * Bs' < B * r ^ (1 - θ) * rs ^ (1 - θ) * Bs :=
    mul_lt_mul_of_pos_left hBB (by positivity)
  linarith

/-- Feenstra, p. 115 (Figure 4.7): at unchanged wages, a capital flow from Home to Foreign that
raises `r` to `r'` and lowers `r*` to `r*'` raises `c/c*` for every activity, so the crossing moves
up: the new cutoff `z'` exceeds `z*` (with (4.11) and `k` strictly increasing). -/
theorem fhCapitalFlow_cutoff_rises {B Bs θ w q r r' ws qs rs rs' zs zs' : ℝ}
    {aL aH : ℝ → ℝ} (hB : 0 < B) (hBs : 0 < Bs) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs' : 0 < rs')
    (h411 : q / w < qs / ws) (hrr : r < r') (hrsrs : rs' < rs)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hzs' : zs' ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B θ w q r' (aL zs') (aH zs') =
      fhUnitCost Bs θ ws qs rs' (aL zs') (aH zs')) :
    zs < zs' := by
  have hrs : 0 < rs := hrs'.trans hrsrs
  have h1θ : 0 < 1 - θ := by linarith
  have hA := fh_relCost_strictAntiOn hB hBs hθ0 hw hq hr hws hqs hrs h411 haL haH hk
  have hp := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have hp' := fhUnitCost_pos (θ := θ) hBs hws hqs hrs' (haL zs' hzs') (haH zs' hzs')
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hp.ne']
  have h1' : fhRelCost B Bs θ w q r' ws qs rs' aL aH zs' = 1 := by
    unfold fhRelCost; rw [hcross', div_self hp'.ne']
  have hlt : fhRelCost B Bs θ w q r ws qs rs aL aH zs' <
      fhRelCost B Bs θ w q r' ws qs rs' aL aH zs' := by
    unfold fhRelCost
    rw [fh_relCost_eq hBs hw hq hws hqs hrs (haL zs' hzs') (haH zs' hzs'),
      fh_relCost_eq hBs hw hq hws hqs hrs' (haL zs' hzs') (haH zs' hzs')]
    have hg : 0 < ((w + q * (aH zs' / aL zs')) / (ws + qs * (aH zs' / aL zs'))) ^ θ := by
      have := div_pos (haH zs' hzs') (haL zs' hzs')
      exact Real.rpow_pos_of_pos (by positivity) θ
    refine mul_lt_mul_of_pos_right ?_ hg
    have e1 : r ^ (1 - θ) < r' ^ (1 - θ) := Real.rpow_lt_rpow hr.le hrr h1θ
    have e2 : rs' ^ (1 - θ) < rs ^ (1 - θ) := Real.rpow_lt_rpow hrs'.le hrsrs h1θ
    have p1 : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
    have p2 : 0 < rs' ^ (1 - θ) := Real.rpow_pos_of_pos hrs' _
    have p3 : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul e1 e2.le p2 (Real.rpow_pos_of_pos (hr.trans hrr) _).le
    nlinarith [mul_pos hB hBs]
  rw [h1'] at hlt
  rw [← h1] at hlt
  exact (hA.lt_iff_gt hzs' hzs).1 hlt

/-- Feenstra, pp. 115–116 (Figures 4.7–4.8), the first round of the capital flow at unchanged
wages: the cutoff rises from `z*` to `z'`, and at unchanged relative wages both Home's relative
demand (range `(z', 1]` instead of `(z*, 1]`) and Foreign's (range `[0, z')` instead of
`[0, z*)`) for skilled labour shift out. -/
theorem fhCapitalFlow_firstRound {B Bs θ w q r r' ws qs rs rs' zs zs' : ℝ}
    {aL aH α : ℝ → ℝ} (hB : 0 < B) (hBs : 0 < Bs) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs' : 0 < rs')
    (h411 : q / w < qs / ws) (hrr : r < r') (hrsrs : rs' < rs)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1))
    (hkc : ContinuousOn (fun z => aH z / aL z) (Icc 0 1)) (hα : ContinuousOn α (Icc 0 1))
    (hαpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < α z) (hzsI : zs ∈ Icc (0 : ℝ) 1)
    (hzsI' : zs' ∈ Icc (0 : ℝ) 1) (hzs : 0 < zs) (hzs' : zs' < 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B θ w q r' (aL zs') (aH zs') =
      fhUnitCost Bs θ ws qs rs' (aL zs') (aH zs')) :
    zs < zs' ∧
      fhRelDemand α (fun z => aH z / aL z) (q / w) zs 1 <
        fhRelDemand α (fun z => aH z / aL z) (q / w) zs' 1 ∧
      fhRelDemand α (fun z => aH z / aL z) (qs / ws) 0 zs <
        fhRelDemand α (fun z => aH z / aL z) (qs / ws) 0 zs' := by
  have hlt : zs < zs' := fhCapitalFlow_cutoff_rises hB hBs hθ0 hθ1 hw hq hr hws hqs hrs' h411
    hrr hrsrs haL haH hk hzsI hzsI' hcross hcross'
  have hk0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ aH z / aL z := fun z hz =>
    (div_pos (haH z hz) (haL z hz)).le
  have hρ : 0 ≤ q / w := by positivity
  have hρs : 0 ≤ qs / ws := by positivity
  refine ⟨hlt, ?_, ?_⟩
  · have sb : Icc zs 1 ⊆ Icc 0 1 := Icc_subset_Icc hzs.le le_rfl
    exact equation_4_12_strictMono_cutoff hlt hzs' (hα.mono sb) (hkc.mono sb)
      (fun z hz => hαpos z (sb hz)) (fun z hz => hk0 z (sb hz)) hρ (hk.mono sb)
  · have sb : Icc 0 zs' ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hzs'.le
    exact equation_4_12_foreign_strictMono_cutoff hzs hlt (hα.mono sb) (hkc.mono sb)
      (fun z hz => hαpos z (sb hz)) (fun z hz => hk0 z (sb hz)) hρs (hk.mono sb)

/-- Feenstra, p. 116, the final equilibrium after the capital flow, stated with what market
clearing gives. With fixed labour endowments, Home's relative demand equals `H/L` before
(cutoff `z₀`, relative wage `ρ₀ = q/w`) and after (`z₁`, `ρ₁`), and Foreign's equals `H*/L*`
(relative wages `σ₀`, `σ₁`). Then the relative wage of skilled labour rises at Home iff the
cutoff rises, and the same holds abroad. So relative wages move in the same direction in both
countries, and both rise exactly when more activities are outsourced. The book asserts (citing
Feenstra and Hanson 1996) that the cutoff does rise in the final equilibrium; that step is not
derived here. -/
theorem fhCapitalFlow_relWages_move_together {α k : ℝ → ℝ} {z0 z1 ρ0 ρ1 σ0 σ1 HL HLs : ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hk : ContinuousOn k (Icc 0 1))
    (hαpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < α z) (hk0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ k z)
    (hkm : StrictMonoOn k (Icc 0 1)) (hz0 : z0 ∈ Ioo (0 : ℝ) 1) (hz1 : z1 ∈ Ioo (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ0) (hρ1 : 0 ≤ ρ1) (hσ0 : 0 ≤ σ0) (hσ1 : 0 ≤ σ1)
    (eH0 : fhRelDemand α k ρ0 z0 1 = HL) (eH1 : fhRelDemand α k ρ1 z1 1 = HL)
    (eF0 : fhRelDemand α k σ0 0 z0 = HLs) (eF1 : fhRelDemand α k σ1 0 z1 = HLs) :
    (z0 < z1 ↔ ρ0 < ρ1) ∧ (z0 < z1 ↔ σ0 < σ1) := by
  have homeAnti : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ρa ρb : ℝ, 0 ≤ ρa → ρa < ρb →
      fhRelDemand α k ρb z 1 < fhRelDemand α k ρa z 1 := by
    intro z hz ρa ρb ha hab
    have sb : Icc z 1 ⊆ Icc 0 1 := Icc_subset_Icc hz.1.le le_rfl
    refine equation_4_12_strictAnti_relWage hz.2 (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) ha hab
      ⟨z, ⟨le_rfl, hz.2.le⟩, 1, ⟨hz.2.le, le_rfl⟩, ?_⟩
    exact (hkm (sb ⟨le_rfl, hz.2.le⟩) (sb ⟨hz.2.le, le_rfl⟩) hz.2).ne
  have homeMono : ∀ za ∈ Ioo (0 : ℝ) 1, ∀ zb ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 ≤ ρ → za < zb →
      fhRelDemand α k ρ za 1 < fhRelDemand α k ρ zb 1 := by
    intro za ha zb hb ρ hρ hab
    have sb : Icc za 1 ⊆ Icc 0 1 := Icc_subset_Icc ha.1.le le_rfl
    exact equation_4_12_strictMono_cutoff hab hb.2 (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) hρ (hkm.mono sb)
  have forAnti : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ρa ρb : ℝ, 0 ≤ ρa → ρa < ρb →
      fhRelDemand α k ρb 0 z < fhRelDemand α k ρa 0 z := by
    intro z hz ρa ρb ha hab
    have sb : Icc 0 z ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hz.2.le
    refine equation_4_12_strictAnti_relWage hz.1 (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) ha hab
      ⟨0, ⟨le_rfl, hz.1.le⟩, z, ⟨hz.1.le, le_rfl⟩, ?_⟩
    exact (hkm (sb ⟨le_rfl, hz.1.le⟩) (sb ⟨hz.1.le, le_rfl⟩) hz.1).ne
  have forMono : ∀ za ∈ Ioo (0 : ℝ) 1, ∀ zb ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 ≤ ρ → za < zb →
      fhRelDemand α k ρ 0 za < fhRelDemand α k ρ 0 zb := by
    intro za ha zb hb ρ hρ hab
    have sb : Icc 0 zb ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hb.2.le
    exact equation_4_12_foreign_strictMono_cutoff ha.1 hab (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) hρ (hkm.mono sb)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    push Not at hc
    have a1 := homeMono z0 hz0 z1 hz1 ρ0 hρ0 h
    have a2 : fhRelDemand α k ρ0 z1 1 ≤ fhRelDemand α k ρ1 z1 1 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (homeAnti z1 hz1 ρ1 ρ0 hρ1 hlt).le
      · rw [heq]
    linarith
  · by_contra hc
    push Not at hc
    have a1 := homeAnti z1 hz1 ρ0 ρ1 hρ0 h
    have a2 : fhRelDemand α k ρ0 z1 1 ≤ fhRelDemand α k ρ0 z0 1 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (homeMono z1 hz1 z0 hz0 ρ0 hρ0 hlt).le
      · rw [heq]
    linarith
  · by_contra hc
    push Not at hc
    have a1 := forMono z0 hz0 z1 hz1 σ0 hσ0 h
    have a2 : fhRelDemand α k σ0 0 z1 ≤ fhRelDemand α k σ1 0 z1 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (forAnti z1 hz1 σ1 σ0 hσ1 hlt).le
      · rw [heq]
    linarith
  · by_contra hc
    push Not at hc
    have a1 := forAnti z1 hz1 σ0 σ1 hσ0 h
    have a2 : fhRelDemand α k σ0 0 z1 ≤ fhRelDemand α k σ0 0 z0 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (forMono z1 hz1 z0 hz0 σ0 hσ0 hlt).le
      · rw [heq]
    linarith

/-- Non-vacuity of the regularity hypotheses of this module: `α = 1` (equal Cobb–Douglas
weights, `∫ α = 1`) and `k(z) = 1 + z` are continuous and positive on `[0,1]`, `k` strictly
increasing. -/
theorem fhRelDemand_hyps_instance :
    ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) ∧ ContinuousOn (fun z : ℝ => 1 + z) (Icc 0 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, (0 : ℝ) < 1) ∧ (∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + z) ∧
      StrictMonoOn (fun z : ℝ => 1 + z) (Icc 0 1) ∧ (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
  refine ⟨continuousOn_const, (continuous_const.add continuous_id).continuousOn,
    fun _ _ => one_pos, fun z hz => by linarith [hz.1], fun a _ b _ hab => by simpa using hab,
    by simp⟩

end Feenstra.IntermediateInputs

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the relative demand for skilled labour (Feenstra, Ch. 4, pp. 118–120)

* (4.14): the revenue function is `Gₙ(P) = pₙ Gₙ(1, p/pₙ)`, so real value added
  `Yₙ = Gₙ(·, 1, p/pₙ)` is homogeneous of degree zero in prices (`equation_4_14`).
* (4.15): the short-run cost function `min wL + qH` subject to an output requirement
  (`srCost`): linearly homogeneous in `(w, q)` (`equation_4_15_homogeneous`) and nondecreasing in
  output (`equation_4_15_mono`).
* (4.16): the translog cost function (`translogLnC`), its expansion along any direction of log
  prices (`translogLnC_line`) and along the equal-shift direction (`translogLnC_shift`).
* (4.17): `∂ln C/∂ln wᵢ = sᵢ = αᵢ + Σⱼ γᵢⱼ ln wⱼ + Σₖ φᵢₖ ln xₖ` (`equation_4_17`), which is the
  cost share `(∂C/∂wᵢ)(wᵢ/C)` (`equation_4_17_costShare`).
* Footnote 14: with `γ` symmetric, the translog is homogeneous of degree one in wages iff
  `Σαᵢ = 1` and `Σᵢ γᵢⱼ = Σᵢ φᵢₖ = 0` (`footnote_14`). Footnote 15: the shares then sum to one
  (`footnote_15`).
* (4.18): the first difference of (4.17) (`equation_4_18`). Once the wage terms are absorbed
  into a constant `φ₀`, the change in a share is `φ₀ + Σₖ φᵢₖ Δln xₖ` (`equation_4_18_dropWages`).
-/

namespace Feenstra.IntermediateInputs

open Filter Topology Pointwise

/-- Feenstra, (4.14), p. 118: since the revenue function is linearly homogeneous in prices
`P = (pₙ, p)`, `Gₙ(P) = pₙ Gₙ(1, p/pₙ)`. Real value added `Yₙ = Gₙ(1, p/pₙ)` is homogeneous of
degree zero in `P`. -/
theorem equation_4_14 {m : ℕ} (T : Set (Fin (m + 1) → ℝ)) (P : Fin (m + 1) → ℝ) (hP : 0 < P 0) :
    revenueFn T P = P 0 * revenueFn T ((P 0)⁻¹ • P) ∧ ((P 0)⁻¹ • P) 0 = 1 ∧
      ∀ s : ℝ, 0 < s → revenueFn T (((s • P) 0)⁻¹ • (s • P)) = revenueFn T ((P 0)⁻¹ • P) := by
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · rw [equation_4_4_homogeneous T P (inv_nonneg.2 hP.le), ← mul_assoc,
      mul_inv_cancel₀ hP.ne', one_mul]
  · simp [hP.ne']
  · congr 1
    rw [smul_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    field_simp

/-- Feenstra, (4.15), p. 118: the short-run cost function, the least `wL + qH` with which the
output requirement `Y ≤ F(L, H)` can be met; `F(L, H) = Gₙ(L, H, Kₙ, 1, p/pₙ)` with capital
fixed. -/
noncomputable def srCost (F : ℝ → ℝ → ℝ) (w q Y : ℝ) : ℝ :=
  sInf {c | ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y ≤ F L H ∧ c = w * L + q * H}

/-- Feenstra, (4.15), p. 118 (and footnote 14): the short-run cost function is linearly
homogeneous in the wages `(w, q)`. -/
theorem equation_4_15_homogeneous (F : ℝ → ℝ → ℝ) (w q Y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    srCost F (s * w) (s * q) Y = s * srCost F w q Y := by
  unfold srCost
  have e : {c | ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y ≤ F L H ∧ c = s * w * L + s * q * H} =
      s • {c | ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y ≤ F L H ∧ c = w * L + q * H} := by
    ext c
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨L, H, hL, hH, hY, rfl⟩
      exact ⟨w * L + q * H, ⟨L, H, hL, hH, hY, rfl⟩, by ring⟩
    · rintro ⟨c', ⟨L, H, hL, hH, hY, rfl⟩, rfl⟩
      exact ⟨L, H, hL, hH, hY, by ring⟩
  rw [e, Real.sInf_smul_of_nonneg hs, smul_eq_mul]

/-- Feenstra, (4.15), p. 118: at nonnegative wages the short-run cost is nondecreasing in the
required output (when the larger output is attainable). -/
theorem equation_4_15_mono (F : ℝ → ℝ → ℝ) {w q Y Y' : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hYY : Y ≤ Y') (hne : ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y' ≤ F L H) :
    srCost F w q Y ≤ srCost F w q Y' := by
  unfold srCost
  obtain ⟨L, H, hL, hH, hY⟩ := hne
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨w * L + q * H, L, H, hL, hH, hY, rfl⟩ ?_
  · rintro c ⟨L, H, hL, hH, _, rfl⟩
    positivity
  · rintro c ⟨L, H, hL, hH, hY', rfl⟩
    exact ⟨L, H, hL, hH, hYY.trans hY', rfl⟩

/-- Feenstra, (4.16), p. 119: the translog cost function in logs, with `u = ln w` (the `M`
optimally chosen inputs) and `v = ln x` (the `K` fixed inputs, outputs and shift variables):
`ln C = α₀ + Σαᵢuᵢ + Σβₖvₖ + ½ΣΣγᵢⱼuᵢuⱼ + ½ΣΣδₖₗvₖvₗ + ΣΣφᵢₖuᵢvₖ`. -/
noncomputable def translogLnC {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (u : Fin M → ℝ) (v : Fin K → ℝ) : ℝ :=
  α0 + ∑ i, α i * u i + ∑ k, β k * v k + 1 / 2 * ∑ i, ∑ j, γ i j * u i * u j +
    1 / 2 * ∑ k, ∑ l, δ k l * v k * v l + ∑ i, ∑ k, φ i k * u i * v k

/-- Feenstra, (4.17), p. 119: the translog share of input `i`,
`sᵢ = αᵢ + Σⱼ γᵢⱼ ln wⱼ + Σₖ φᵢₖ ln xₖ`. -/
noncomputable def translogShare {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ)
    (φ : Fin M → Fin K → ℝ) (u : Fin M → ℝ) (v : Fin K → ℝ) (i : Fin M) : ℝ :=
  α i + ∑ j, γ i j * u j + ∑ k, φ i k * v k

/-- The translog (4.16) along a line `u + s d` in log wages (with `γ` symmetric) is the
quadratic `ln C(u) + s Σᵢ dᵢ sᵢ(u) + (s²/2) ΣΣ γᵢⱼ dᵢ dⱼ`. -/
theorem translogLnC_line {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u d : Fin M → ℝ) (v : Fin K → ℝ) (s : ℝ) :
    translogLnC α0 α β γ δ φ (fun i => u i + s * d i) v = translogLnC α0 α β γ δ φ u v +
      s * ∑ i, d i * translogShare α γ φ u v i + s ^ 2 / 2 * ∑ i, ∑ j, γ i j * d i * d j := by
  unfold translogLnC translogShare
  have e1 : ∑ i, α i * (u i + s * d i) = ∑ i, α i * u i + s * ∑ i, d i * α i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs1 : ∑ i, ∑ j, γ i j * u i * d j = ∑ i, ∑ j, γ i j * d i * u j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hγ]; ring
  have e2 : ∑ i, ∑ j, γ i j * (u i + s * d i) * (u j + s * d j) =
      ∑ i, ∑ j, γ i j * u i * u j + 2 * s * ∑ i, ∑ j, γ i j * d i * u j +
        s ^ 2 * ∑ i, ∑ j, γ i j * d i * d j := by
    have : ∑ i, ∑ j, γ i j * (u i + s * d i) * (u j + s * d j) =
        ∑ i, ∑ j, γ i j * u i * u j + s * ∑ i, ∑ j, γ i j * d i * u j +
          s * ∑ i, ∑ j, γ i j * u i * d j + s ^ 2 * ∑ i, ∑ j, γ i j * d i * d j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hs1]
    ring
  have e3 : ∑ i, ∑ k, φ i k * (u i + s * d i) * v k =
      ∑ i, ∑ k, φ i k * u i * v k + s * ∑ i, ∑ k, φ i k * d i * v k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e4 : ∑ i, d i * (α i + ∑ j, γ i j * u j + ∑ k, φ i k * v k) =
      ∑ i, d i * α i + ∑ i, ∑ j, γ i j * d i * u j + ∑ i, ∑ k, φ i k * d i * v k := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, e3, e4]
  ring

/-- The translog (4.16) under an equal proportional change `t` in all wages (`γ` symmetric):
`ln C(u + t) = ln C(u) + t (Σαᵢ + Σⱼ uⱼ Σᵢγᵢⱼ + Σₖ vₖ Σᵢφᵢₖ) + (t²/2) ΣΣγᵢⱼ`. -/
theorem translogLnC_shift {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u : Fin M → ℝ) (v : Fin K → ℝ) (t : ℝ) :
    translogLnC α0 α β γ δ φ (fun i => u i + t) v = translogLnC α0 α β γ δ φ u v +
      t * (∑ i, α i + ∑ j, u j * ∑ i, γ i j + ∑ k, v k * ∑ i, φ i k) +
      t ^ 2 / 2 * ∑ i, ∑ j, γ i j := by
  have h := translogLnC_line α0 α β γ δ φ hγ u (fun _ => 1) v t
  simp only [mul_one, one_mul] at h
  rw [h]
  unfold translogShare
  have e : ∑ i, (α i + ∑ j, γ i j * u j + ∑ k, φ i k * v k) =
      ∑ i, α i + ∑ j, u j * ∑ i, γ i j + ∑ k, v k * ∑ i, φ i k := by
    have h1 : ∑ j, ∑ i, γ i j * u j = ∑ j, u j * ∑ i, γ i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ k, ∑ i, φ i k * v k = ∑ k, v k * ∑ i, φ i k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (f := fun i j => γ i j * u j), Finset.sum_comm (f := fun i k => φ i k * v k),
      h1, h2]
  rw [e]

/-- Feenstra, (4.17), p. 119: differentiating the translog (4.16) in `ln wᵢ` (with `γ` symmetric)
gives the share equation `∂ln C/∂ln wᵢ = sᵢ = αᵢ + Σⱼ γᵢⱼ ln wⱼ + Σₖ φᵢₖ ln xₖ`. -/
theorem equation_4_17 {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u : Fin M → ℝ) (v : Fin K → ℝ) (i : Fin M) :
    HasDerivAt (fun t => translogLnC α0 α β γ δ φ (Function.update u i t) v)
      (translogShare α γ φ u v i) (u i) := by
  set d : Fin M → ℝ := Pi.single i 1
  have hupd : ∀ t, Function.update u i t = fun j => u j + (t - u i) * d j := by
    intro t
    funext j
    by_cases hj : j = i
    · subst hj; simp [d]
    · simp [d, hj]
  have e : (fun t => translogLnC α0 α β γ δ φ (Function.update u i t) v) = fun t =>
      translogLnC α0 α β γ δ φ u v + (t - u i) * ∑ j, d j * translogShare α γ φ u v j +
        (t - u i) ^ 2 / 2 * ∑ j, ∑ l, γ j l * d j * d l := by
    funext t
    rw [hupd t, translogLnC_line α0 α β γ δ φ hγ u d v (t - u i)]
  have hsum : ∑ j, d j * translogShare α γ φ u v j = translogShare α γ φ u v i := by
    simp [d, Pi.single_apply]
  rw [e, hsum]
  have h1 : HasDerivAt (fun t : ℝ => t - u i) 1 (u i) := (hasDerivAt_id' (u i)).sub_const _
  have h2 := ((h1.mul_const (translogShare α γ φ u v i)).const_add
    (translogLnC α0 α β γ δ φ u v)).add
    (((h1.pow 2).div_const 2).mul_const (∑ j, ∑ l, γ j l * d j * d l))
  convert h2 using 1
  simp

/-- Feenstra, p. 119: the translog share is the cost share. With `C(w) = exp(ln C(ln w, ln x))`,
`∂C/∂wᵢ = C sᵢ/wᵢ`, i.e. `(∂C/∂wᵢ)(wᵢ/C) = sᵢ`. -/
theorem equation_4_17_costShare {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (w : Fin M → ℝ) (v : Fin K → ℝ) (i : Fin M) (hw : 0 < w i) :
    HasDerivAt (fun x => Real.exp (translogLnC α0 α β γ δ φ
        (Function.update (fun j => Real.log (w j)) i (Real.log x)) v))
      (Real.exp (translogLnC α0 α β γ δ φ (fun j => Real.log (w j)) v) *
        translogShare α γ φ (fun j => Real.log (w j)) v i / w i) (w i) := by
  have h := equation_4_17 α0 α β γ δ φ hγ (fun j => Real.log (w j)) v i
  have hc := h.comp (w i) (Real.hasDerivAt_log hw.ne')
  have he := hc.exp
  simp only [Function.comp_def, Function.update_eq_self] at he
  convert he using 1
  field_simp

/-- Feenstra, footnote 14, p. 119: with `γ` symmetric, the translog cost function (4.16) is
homogeneous of degree one in wages (`ln C(ln w + t, ln x) = ln C(ln w, ln x) + t` for all `t`,
`w`, `x`) iff `Σαᵢ = 1`, `Σᵢγᵢⱼ = 0` for every `j` and `Σᵢφᵢₖ = 0` for every `k`. -/
theorem footnote_14 {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) :
    (∀ (u : Fin M → ℝ) (v : Fin K → ℝ) (t : ℝ),
        translogLnC α0 α β γ δ φ (fun i => u i + t) v = translogLnC α0 α β γ δ φ u v + t) ↔
      (∑ i, α i = 1 ∧ (∀ j, ∑ i, γ i j = 0) ∧ ∀ k, ∑ i, φ i k = 0) := by
  constructor
  · intro h
    have hsh := fun u v t => (h u v t).symm.trans (translogLnC_shift α0 α β γ δ φ hγ u v t)
    have h0 := fun t => hsh 0 0 t
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have a1 := h0 1
    have a2 := h0 (-1)
    have hS : ∑ i, ∑ j, γ i j = 0 := by nlinarith
    have hα : ∑ i, α i = 1 := by nlinarith
    refine ⟨hα, fun j => ?_, fun k => ?_⟩
    · have := hsh (Pi.single j 1) 0 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hS, hα,
        mul_zero, one_mul] at this
      simpa [Pi.single_apply] using this
    · have := hsh 0 (Pi.single k 1) 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hS, hα,
        mul_zero, one_mul] at this
      simpa [Pi.single_apply] using this
  · rintro ⟨hα, hγ0, hφ0⟩ u v t
    have hS : ∑ i, ∑ j, γ i j = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => hγ0 j
    rw [translogLnC_shift α0 α β γ δ φ hγ u v t, hα, hS]
    simp [hγ0, hφ0]

/-- Feenstra, footnote 15, p. 120: under the restrictions of footnote 14 the translog shares
(4.17) sum to one, so one share equation follows from the others. -/
theorem footnote_15 {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ) (φ : Fin M → Fin K → ℝ)
    (hα : ∑ i, α i = 1) (hγ0 : ∀ j, ∑ i, γ i j = 0) (hφ0 : ∀ k, ∑ i, φ i k = 0)
    (u : Fin M → ℝ) (v : Fin K → ℝ) : ∑ i, translogShare α γ φ u v i = 1 := by
  unfold translogShare
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hα,
    Finset.sum_comm (f := fun i j => γ i j * u j), Finset.sum_comm (f := fun i k => φ i k * v k)]
  simp [← Finset.sum_mul, hγ0, hφ0]

/-- Feenstra, (4.18), p. 120: between two years the translog share (4.17) changes by
`Δsᵢ = Σⱼ γᵢⱼ Δln wⱼ + Σₖ φᵢₖ Δln xₖ`. -/
theorem equation_4_18 {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ) (φ : Fin M → Fin K → ℝ)
    (u0 u1 : Fin M → ℝ) (v0 v1 : Fin K → ℝ) (i : Fin M) :
    translogShare α γ φ u1 v1 i - translogShare α γ φ u0 v0 i =
      ∑ j, γ i j * (u1 j - u0 j) + ∑ k, φ i k * (v1 k - v0 k) := by
  unfold translogShare
  have e1 : ∑ j, γ i j * (u1 j - u0 j) = ∑ j, γ i j * u1 j - ∑ j, γ i j * u0 j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ k, φ i k * (v1 k - v0 k) = ∑ k, φ i k * v1 k - ∑ k, φ i k * v0 k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  ring

/-- Feenstra, (4.18), p. 120: when the wage terms are dropped from the pooled regression
(absorbed into the constant `φ₀`), the change in the skilled-labour share is
`Δs = φ₀ + Σₖ φₖ Δln xₖ`, the fixed factors (capital, output) and structural variables. -/
theorem equation_4_18_dropWages {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ)
    (φ : Fin M → Fin K → ℝ) (u0 u1 : Fin M → ℝ) (v0 v1 : Fin K → ℝ) (i : Fin M) {φ0 : ℝ}
    (h0 : ∑ j, γ i j * (u1 j - u0 j) = φ0) :
    translogShare α γ φ u1 v1 i - translogShare α γ φ u0 v0 i =
      φ0 + ∑ k, φ i k * (v1 k - v0 k) := by
  rw [equation_4_18, h0]

end Feenstra.IntermediateInputs

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the zero-profit conditions (Feenstra, Ch. 4, pp. 124–130)

* (4.19)–(4.20): the long-run cost function (`lrCost`) under constant returns is output times
  unit cost, `C(w, Y) = Y c(w)` (`equation_4_20`).
* (4.21): with constant returns, profit maximisation at positive output forces `p = c`
  (`equation_4_21`).
* (4.22)–(4.23): dual total factor productivity (`dualTFP`) and the rearrangement
  `Δln p = −TFP + Σθ Δln w` (`equation_4_22`, `equation_4_23`). Footnote 20: with a translog
  unit cost, Hicks-neutral shift `a₀ᵗ` and cost shares averaged over the two years (Törnqvist),
  dual TFP measures the shift exactly, `TFP = −Δa₀` (`footnote_20_tornqvist`). This rests on the
  quadratic identity (`intermediateInputsQuadraticIdentity`).
* (4.25)–(4.26): replacing industry factor-price changes by their averages leaves the
  wage-differential term `εₙ` (`wageDifferentialTerm`, `equation_4_25`).
* (4.27)–(4.28): effective TFP, `ETFP = TFP − ε = Σθ·avg − Δln p` (`equation_4_27`), satisfies
  `Δln p = −ETFP + Σθ·avg` exactly (`equation_4_28`).
* Least squares: a solution of the normal equations minimises the sum of squared residuals
  (`zeroProfit_normalEq_isLeastSquares`). When the data fit exactly and the regressors have full
  column rank, least squares returns the true coefficients (`zeroProfit_exactFit`). So (4.28)
  estimated by OLS returns the average factor-price changes, with the ETFP coefficient
  constrained to −1 (`equation_4_28_ols`) or estimated freely (`equation_4_28_ols_free`).
* p. 128: OLS on (4.24) returns the average factor-price changes iff the error (4.26) is
  orthogonal to the cost shares (`equation_4_24_ols_iff`). With shares summing to one,
  orthogonality makes the errors sum to zero, so the book's "uncorrelated" is the same condition
  (`zeroProfit_orthogonal_sum_zero`).
* (4.29)–(4.30): OLS is additive in the dependent variable (`zeroProfit_normalEq_sum`). A
  constant regressed on shares that sum to one returns that constant for every factor
  (`zeroProfit_normalEq_const`). So the second-step coefficients of the two-step decomposition
  add up to the coefficients of (4.28), the average factor-price changes
  (`equation_4_30_additivity`).
-/

namespace Feenstra.IntermediateInputs

open Matrix Pointwise

/-- Feenstra, (4.19), p. 124: the long-run cost function, the least `w · v` over input vectors
`v ≥ 0` that can produce at least `Y` with the production function `F`. -/
noncomputable def lrCost {J : ℕ} (F : (Fin J → ℝ) → ℝ) (w : Fin J → ℝ) (Y : ℝ) : ℝ :=
  sInf {c | ∃ v : Fin J → ℝ, (∀ j, 0 ≤ v j) ∧ Y ≤ F v ∧ c = ∑ j, w j * v j}

/-- Feenstra, (4.20), p. 125: if the production function is linearly homogeneous, the cost
function is output times the unit-cost function: `C(w, Y) = Y c(w)` with `c(w) = C(w, 1)`. -/
theorem equation_4_20 {J : ℕ} {F : (Fin J → ℝ) → ℝ} (hF : ∀ s : ℝ, 0 < s → ∀ v, F (s • v) = s * F v)
    (w : Fin J → ℝ) {Y : ℝ} (hY : 0 < Y) : lrCost F w Y = Y * lrCost F w 1 := by
  unfold lrCost
  have e : {c | ∃ v : Fin J → ℝ, (∀ j, 0 ≤ v j) ∧ Y ≤ F v ∧ c = ∑ j, w j * v j} =
      Y • {c | ∃ v : Fin J → ℝ, (∀ j, 0 ≤ v j) ∧ 1 ≤ F v ∧ c = ∑ j, w j * v j} := by
    ext c
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨v, hv, hFv, rfl⟩
      refine ⟨∑ j, w j * (Y⁻¹ • v) j, ⟨Y⁻¹ • v, fun j => ?_, ?_, rfl⟩, ?_⟩
      · simpa using mul_nonneg (inv_nonneg.2 hY.le) (hv j)
      · rw [hF _ (inv_pos.2 hY), le_inv_mul_iff₀ hY]; simpa using hFv
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp
    · rintro ⟨c', ⟨v, hv, hFv, rfl⟩, rfl⟩
      refine ⟨Y • v, fun j => by simpa using mul_nonneg hY.le (hv j), ?_, ?_⟩
      · rw [hF _ hY]; nlinarith
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Real.sInf_smul_of_nonneg hY.le, smul_eq_mul]

/-- Feenstra, (4.21), p. 125: with constant returns, profit is `Y(p − c)`. If a positive output
`Y > 0` maximises it over `Y' ≥ 0`, price equals unit cost, `p = c`. -/
theorem equation_4_21 {p c Y : ℝ} (hY : 0 < Y)
    (hmax : ∀ Y' : ℝ, 0 ≤ Y' → p * Y' - Y' * c ≤ p * Y - Y * c) : p = c := by
  have h0 := hmax 0 le_rfl
  have h2 := hmax (2 * Y) (by positivity)
  have a : 0 ≤ Y * (p - c) := by nlinarith
  have b : Y * (p - c) ≤ 0 := by nlinarith
  have : Y * (p - c) = 0 := le_antisymm b a
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hY.ne'
  · linarith

/-- Feenstra, (4.22), p. 125: dual total factor productivity of an industry,
`TFP = Σⱼ θⱼ Δln wⱼ − Δln p`, the share-weighted change in factor prices less the change in the
product price. -/
def dualTFP {J : ℕ} (θ dlnw : Fin J → ℝ) (dlnp : ℝ) : ℝ := ∑ j, θ j * dlnw j - dlnp

/-- Feenstra, (4.22), p. 125: productivity growth is positive exactly when factor prices rise
by more (share-weighted) than the product price. -/
theorem equation_4_22 {J : ℕ} (θ dlnw : Fin J → ℝ) (dlnp : ℝ) :
    0 < dualTFP θ dlnw dlnp ↔ dlnp < ∑ j, θ j * dlnw j := by
  unfold dualTFP; constructor <;> intro h <;> linarith

/-- Feenstra, (4.23), p. 125: `Δln p = −TFP + Σⱼ θⱼ Δln wⱼ`. -/
theorem equation_4_23 {J : ℕ} (θ dlnw : Fin J → ℝ) (dlnp : ℝ) :
    dlnp = -dualTFP θ dlnw dlnp + ∑ j, θ j * dlnw j := by
  unfold dualTFP; ring

/-- The quadratic identity behind the Törnqvist index: for `f(x) = a₀ + Σaᵢxᵢ + ½ΣΣΓᵢⱼxᵢxⱼ`
with `Γ` symmetric and gradient `gᵢ(x) = aᵢ + Σⱼ Γᵢⱼ xⱼ`,
`f(x¹) − f(x⁰) = Σᵢ ½(gᵢ(x⁰) + gᵢ(x¹))(x¹ᵢ − x⁰ᵢ)`. -/
theorem intermediateInputsQuadraticIdentity {m : ℕ} (a : Fin m → ℝ) (Γ : Fin m → Fin m → ℝ)
    (hΓ : ∀ i j, Γ i j = Γ j i) (x0 x1 : Fin m → ℝ) :
    (∑ i, a i * x1 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x1 i * x1 j) -
        (∑ i, a i * x0 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x0 i * x0 j) =
      ∑ i, 1 / 2 * ((a i + ∑ j, Γ i j * x0 j) + (a i + ∑ j, Γ i j * x1 j)) * (x1 i - x0 i) := by
  have hcross : ∑ i, ∑ j, Γ i j * x0 j * x1 i = ∑ i, ∑ j, Γ i j * x1 j * x0 i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hΓ]; ring
  have hR : ∑ i, 1 / 2 * ((a i + ∑ j, Γ i j * x0 j) + (a i + ∑ j, Γ i j * x1 j)) *
      (x1 i - x0 i) = ∑ i, a i * (x1 i - x0 i) +
        1 / 2 * ∑ i, ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) =
        (∑ j, Γ i j * x0 j + ∑ j, Γ i j * x1 j) * (x1 i - x0 i) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hL : (∑ i, a i * x1 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x1 i * x1 j) -
        (∑ i, a i * x0 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x0 i * x0 j) =
      ∑ i, a i * (x1 i - x0 i) + 1 / 2 * ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) := by
    have e1 : ∑ i, a i * (x1 i - x0 i) = ∑ i, a i * x1 i - ∑ i, a i * x0 i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) =
        ∑ i, ∑ j, Γ i j * x1 i * x1 j - ∑ i, ∑ j, Γ i j * x0 i * x0 j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  have hD : ∑ i, ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) =
      ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) := by
    have : ∑ i, ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) -
        ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) =
        ∑ i, ∑ j, Γ i j * x0 j * x1 i - ∑ i, ∑ j, Γ i j * x1 j * x0 i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hcross, sub_self] at this
    linarith
  rw [hL, hR, hD]

/-- Feenstra, footnote 20, p. 125: dual TFP with Törnqvist (two-year average) cost shares
measures a Hicks-neutral technology shift exactly. Suppose the log unit cost in year `t` is the
translog `a₀ᵗ + Σaᵢuᵢ + ½ΣΣΓᵢⱼuᵢuⱼ` in log factor prices `u` (`Γ` symmetric), zero profit holds
in both years (`ln pᵗ` equals it at `uᵗ`), and the shares are `θᵢ = ½(sᵢ(u⁰) + sᵢ(u¹))` with
`sᵢ(u) = aᵢ + ΣⱼΓᵢⱼuⱼ` (Shephard). Then `TFP = −(a₀¹ − a₀⁰)`; with no technical change it is
zero. -/
theorem footnote_20_tornqvist {J : ℕ} (a00 a01 : ℝ) (a : Fin J → ℝ) (Γ : Fin J → Fin J → ℝ)
    (hΓ : ∀ i j, Γ i j = Γ j i) (u0 u1 : Fin J → ℝ) {lp0 lp1 : ℝ}
    (h0 : lp0 = a00 + (∑ i, a i * u0 i + 1 / 2 * ∑ i, ∑ j, Γ i j * u0 i * u0 j))
    (h1 : lp1 = a01 + (∑ i, a i * u1 i + 1 / 2 * ∑ i, ∑ j, Γ i j * u1 i * u1 j)) :
    dualTFP (fun i => 1 / 2 * ((a i + ∑ j, Γ i j * u0 j) + (a i + ∑ j, Γ i j * u1 j)))
      (fun i => u1 i - u0 i) (lp1 - lp0) = -(a01 - a00) := by
  unfold dualTFP
  have q := intermediateInputsQuadraticIdentity a Γ hΓ u0 u1
  rw [h0, h1]
  simp only [mul_assoc] at q ⊢
  linarith

/-- Feenstra, (4.26), p. 128: the wage-differential term
`εₙ = Σⱼ θₙⱼ (Δln wₙⱼ − avgⱼ)`, the share-weighted gap between the industry's factor-price
changes and their manufacturing averages. -/
def wageDifferentialTerm {J : ℕ} (θ dlnw avg : Fin J → ℝ) : ℝ := ∑ j, θ j * (dlnw j - avg j)

/-- Feenstra, (4.25), p. 128: (4.23) rewritten with the average factor-price changes,
`Δln p = −TFP + Σⱼ θⱼ avgⱼ + ε`, with `ε` from (4.26). -/
theorem equation_4_25 {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) :
    dlnp = -dualTFP θ dlnw dlnp + ∑ j, θ j * avg j + wageDifferentialTerm θ dlnw avg := by
  unfold dualTFP wageDifferentialTerm
  have : ∑ j, θ j * (dlnw j - avg j) = ∑ j, θ j * dlnw j - ∑ j, θ j * avg j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

/-- Feenstra, (4.27), p. 128: effective TFP, `ETFP = TFP − ε`. -/
def effectiveTFP {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) : ℝ :=
  dualTFP θ dlnw dlnp - wageDifferentialTerm θ dlnw avg

/-- Feenstra, (4.27), p. 128: `ETFP = Σⱼ θⱼ avgⱼ − Δln p`. -/
theorem equation_4_27 {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) :
    effectiveTFP θ dlnw avg dlnp = ∑ j, θ j * avg j - dlnp := by
  unfold effectiveTFP
  have := equation_4_25 θ dlnw avg dlnp
  linarith

/-- Feenstra, (4.28), p. 129: `Δln p = −ETFP + Σⱼ θⱼ avgⱼ` holds exactly: no error term. -/
theorem equation_4_28 {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) :
    dlnp = -effectiveTFP θ dlnw avg dlnp + ∑ j, θ j * avg j := by
  rw [equation_4_27]; ring

/-- The sum of squared residuals of the regression of `y` on the columns of `X` with
coefficients `b`. -/
def zeroProfitSSR {N J : ℕ} (X : Matrix (Fin N) (Fin J) ℝ) (y : Fin N → ℝ) (b : Fin J → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

/-- `b` is an ordinary least squares estimate: it minimises the sum of squared residuals. -/
def IsLeastSquares {N J : ℕ} (X : Matrix (Fin N) (Fin J) ℝ) (y : Fin N → ℝ) (b : Fin J → ℝ) :
    Prop :=
  ∀ b', zeroProfitSSR X y b ≤ zeroProfitSSR X y b'

/-- `b` solves the OLS normal equations `XᵀX b = Xᵀy`. -/
def IsNormalEq {N J : ℕ} (X : Matrix (Fin N) (Fin J) ℝ) (y : Fin N → ℝ) (b : Fin J → ℝ) : Prop :=
  Xᵀ *ᵥ (X *ᵥ b) = Xᵀ *ᵥ y

/-- A sum of squares is nonnegative. -/
theorem zeroProfit_dotProduct_self_nonneg {N : ℕ} (r : Fin N → ℝ) : 0 ≤ r ⬝ᵥ r :=
  Finset.sum_nonneg fun n _ => mul_self_nonneg (r n)

/-- A solution of the normal equations is a least-squares estimate:
`SSR(b') = SSR(b) + ‖X(b' − b)‖² ≥ SSR(b)`. -/
theorem zeroProfit_normalEq_isLeastSquares {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ}
    {y : Fin N → ℝ} {b : Fin J → ℝ} (h : IsNormalEq X y b) : IsLeastSquares X y b := by
  intro b'
  unfold zeroProfitSSR
  set r := y - X *ᵥ b
  set d := b' - b
  have hr : Xᵀ *ᵥ r = 0 := by
    simp only [r, mulVec_sub]; rw [h, sub_self]
  have e : y - X *ᵥ b' = r - X *ᵥ d := by
    simp only [r, d, mulVec_sub]; abel
  have horth : r ⬝ᵥ X *ᵥ d = 0 := by
    rw [dotProduct_mulVec, ← transpose_transpose X, vecMul_transpose, hr, zero_dotProduct]
  rw [e]
  clear_value r d
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, horth, dotProduct_comm (X *ᵥ d) r,
    horth]
  have := zeroProfit_dotProduct_self_nonneg (X *ᵥ d)
  linarith

/-- Exact fit: if `y = X b̄` exactly and `X` has full column rank (`b ↦ Xb` injective), the
least-squares estimates are exactly `b̄`, and the fit is perfect (`SSR = 0`). -/
theorem zeroProfit_exactFit {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ} {y : Fin N → ℝ}
    {bbar : Fin J → ℝ} (hy : y = X *ᵥ bbar) (hX : Function.Injective X.mulVec) (b : Fin J → ℝ) :
    (IsLeastSquares X y b ↔ b = bbar) ∧ zeroProfitSSR X y bbar = 0 := by
  have h0 : zeroProfitSSR X y bbar = 0 := by
    unfold zeroProfitSSR; rw [hy, sub_self, zero_dotProduct]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, h0⟩
  · have hle := h bbar
    rw [h0] at hle
    have hz : zeroProfitSSR X y b = 0 :=
      le_antisymm hle (zeroProfit_dotProduct_self_nonneg _)
    unfold zeroProfitSSR at hz
    rw [dotProduct_self_eq_zero, sub_eq_zero, hy] at hz
    exact hX hz.symm
  · intro b'
    rw [h, h0]
    exact zeroProfit_dotProduct_self_nonneg _

/-- Feenstra, (4.28), p. 129, estimated by OLS with the coefficient on ETFP constrained to −1:
regressing `Δln pₙ + ETFPₙ` on the cost shares `θₙ` (full column rank) returns exactly the
average factor-price changes, with a perfect fit. "When we properly estimate (4.28), we end up
with an identity." -/
theorem equation_4_28_ols {N J : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ) (dlnw : Fin N → Fin J → ℝ)
    (avg : Fin J → ℝ) (dlnp : Fin N → ℝ) (hΘ : Function.Injective Θ.mulVec) (b : Fin J → ℝ) :
    (IsLeastSquares Θ (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) b ↔
        b = avg) ∧
      zeroProfitSSR Θ (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) avg = 0 := by
  have hy : (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) = Θ *ᵥ avg := by
    funext n
    rw [equation_4_27]
    simp [mulVec, dotProduct]
  exact zeroProfit_exactFit hy hΘ b

/-- Feenstra, (4.28), p. 129 and Table 4.5 columns (4)–(5), with ETFP as a free regressor:
regressing `Δln pₙ` on `(ETFPₙ, θₙ)` (full column rank) returns exactly the coefficient −1 on
ETFP and the average factor-price changes on the cost shares. -/
theorem equation_4_28_ols_free {N J : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ)
    (dlnw : Fin N → Fin J → ℝ) (avg : Fin J → ℝ) (dlnp : Fin N → ℝ)
    (hX : Function.Injective (Matrix.of fun n (j : Fin (J + 1)) =>
      (Fin.cases (effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) (fun j' => Θ n j') j : ℝ)).mulVec)
    (b : Fin (J + 1) → ℝ) :
    IsLeastSquares (Matrix.of fun n (j : Fin (J + 1)) =>
        (Fin.cases (effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) (fun j' => Θ n j') j : ℝ)) dlnp b ↔
      b = Fin.cons (-1) avg := by
  refine (zeroProfit_exactFit ?_ hX b).1
  funext n
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
    Fin.cons_zero, Fin.cases_succ, Fin.cons_succ]
  have := equation_4_28 (Θ n) (dlnw n) avg (dlnp n)
  linarith

/-- With the dependent variable `y = X b̄ + ε`, a solution `b` of the normal equations equals
`b̄` iff the error is orthogonal to the regressors, `Xᵀε = 0` (`XᵀX` invertible). -/
theorem zeroProfit_normalEq_iff {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ} {y ε : Fin N → ℝ}
    {b bbar : Fin J → ℝ} (hy : y = X *ᵥ bbar + ε) (h : IsNormalEq X y b)
    (hX : Function.Injective (Xᵀ * X).mulVec) : b = bbar ↔ Xᵀ *ᵥ ε = 0 := by
  unfold IsNormalEq at h
  rw [hy, mulVec_add] at h
  constructor
  · rintro rfl
    have := h
    rw [left_eq_add] at this
    exact this
  · intro hε
    rw [hε, add_zero, mulVec_mulVec, mulVec_mulVec] at h
    exact hX h

/-- Feenstra, p. 128: OLS on (4.24) (TFP coefficient constrained to −1: regress `Δln pₙ + TFPₙ` on
the cost shares) returns the average actual factor-price changes iff the wage-differential
errors (4.26) are orthogonal to the cost shares. -/
theorem equation_4_24_ols_iff {N J : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ)
    (dlnw : Fin N → Fin J → ℝ) (avg : Fin J → ℝ) (dlnp : Fin N → ℝ) {b : Fin J → ℝ}
    (h : IsNormalEq Θ (fun n => dlnp n + dualTFP (Θ n) (dlnw n) (dlnp n)) b)
    (hΘ : Function.Injective (Θᵀ * Θ).mulVec) :
    b = avg ↔ Θᵀ *ᵥ (fun n => wageDifferentialTerm (Θ n) (dlnw n) avg) = 0 := by
  refine zeroProfit_normalEq_iff ?_ h hΘ
  funext n
  have := equation_4_25 (Θ n) (dlnw n) avg (dlnp n)
  simp only [Pi.add_apply, mulVec, dotProduct]
  linarith

/-- Feenstra, p. 128: when each industry's cost shares sum to one, errors orthogonal to the
shares (`Θᵀε = 0`) sum to zero, so orthogonality is the same as zero sample covariance with
every share ("uncorrelated"). -/
theorem zeroProfit_orthogonal_sum_zero {N J : ℕ} {Θ : Matrix (Fin N) (Fin J) ℝ}
    (hrow : ∀ n, ∑ j, Θ n j = 1) {ε : Fin N → ℝ} (h : Θᵀ *ᵥ ε = 0) : ∑ n, ε n = 0 := by
  have h1 : ∑ j, (Θᵀ *ᵥ ε) j = 0 := by rw [h]; simp
  simp only [mulVec, dotProduct, transpose_apply] at h1
  rw [Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul, hrow n, one_mul]

/-- Feenstra, (4.29)–(4.30), p. 129: OLS is additive in the dependent variable: solutions of
the normal equations for `yᵢ` add up to a solution for `Σ yᵢ`. -/
theorem zeroProfit_normalEq_sum {N J : ℕ} {ι : Type*} {X : Matrix (Fin N) (Fin J) ℝ}
    (s : Finset ι) {y : ι → Fin N → ℝ} {b : ι → Fin J → ℝ}
    (h : ∀ i ∈ s, IsNormalEq X (y i) (b i)) : IsNormalEq X (∑ i ∈ s, y i) (∑ i ∈ s, b i) := by
  unfold IsNormalEq at *
  rw [mulVec_sum, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl h

/-- Feenstra, p. 129: when each industry's cost shares sum to one, regressing a constant `c` on
the shares returns `c` for every factor (an exact fit). -/
theorem zeroProfit_normalEq_const {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ}
    (hrow : ∀ n, ∑ j, X n j = 1) (c : ℝ) : IsNormalEq X (fun _ => c) (fun _ => c) := by
  unfold IsNormalEq
  congr 1
  funext n
  simp [mulVec, dotProduct, ← Finset.sum_mul, hrow n]

/-- Feenstra, (4.29)–(4.30), pp. 129–130, the two-step decomposition adds up. The first step
splits `yₙ = Δln pₙ + ETFPₙ` into a constant `α₀`, the fitted pieces `α̂ₛΔzₛₙ` (`ys s`) and a
residual `u`. The second step regresses each piece on the cost shares (coefficients `bs s` and
`bu`; the constant returns `α₀`). With full column rank, the pieces' coefficients add up to the
coefficients of (4.28), which are the average factor-price changes. -/
theorem equation_4_30_additivity {N J S : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ)
    (dlnw : Fin N → Fin J → ℝ) (avg : Fin J → ℝ) (dlnp : Fin N → ℝ)
    (hrow : ∀ n, ∑ j, Θ n j = 1) (hΘ : Function.Injective (Θᵀ * Θ).mulVec) (α0 : ℝ)
    (ys : Fin S → Fin N → ℝ) (u : Fin N → ℝ)
    (hdec : (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) =
      (fun _ => α0) + ∑ s, ys s + u)
    (bs : Fin S → Fin J → ℝ) (bu : Fin J → ℝ) (hbs : ∀ s, IsNormalEq Θ (ys s) (bs s))
    (hbu : IsNormalEq Θ u bu) : (fun _ => α0) + ∑ s, bs s + bu = avg := by
  have hy : (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) = Θ *ᵥ avg := by
    funext n
    rw [equation_4_27]
    simp [mulVec, dotProduct]
  have h1 : IsNormalEq Θ ((fun _ => α0) + ∑ s, ys s + u) ((fun _ => α0) + ∑ s, bs s + bu) := by
    have hc := zeroProfit_normalEq_const hrow α0
    have hsum := zeroProfit_normalEq_sum Finset.univ fun s _ => hbs s
    unfold IsNormalEq at *
    simp only [mulVec_add]
    rw [hc, hsum, hbu]
  rw [← hdec, hy] at h1
  unfold IsNormalEq at h1
  rw [mulVec_mulVec, mulVec_mulVec] at h1
  exact hΘ h1

/-- Non-vacuity of the rank and adding-up hypotheses used above: with `N = J` industries whose
cost-share matrix is the identity (each industry uses one factor), the shares sum to one in each
industry and both `Θ` and `ΘᵀΘ` are injective. -/
theorem zeroProfit_hyps_instance (J : ℕ) :
    (∀ n, ∑ j, (1 : Matrix (Fin J) (Fin J) ℝ) n j = 1) ∧
      Function.Injective (1 : Matrix (Fin J) (Fin J) ℝ).mulVec ∧
      Function.Injective ((1 : Matrix (Fin J) (Fin J) ℝ)ᵀ * 1).mulVec := by
  refine ⟨fun n => by simp [Matrix.one_apply], fun x y h => ?_, fun x y h => ?_⟩
  · simpa using h
  · simpa using h

end Feenstra.IntermediateInputs

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 4.1 and 4.2 (Feenstra, Ch. 4, pp. 134–135)

* Problem 4.1, labour demand in a 2 × 2 economy:
  (a) in autarky with a representative consumer, the economy acts like one sector producing
  utility. With a concave aggregate the real wage `U'(L)` is nonincreasing in `L`
  (`problem_4_1_a`), and strictly decreasing with diminishing marginal product
  (`problem_4_1_a_strict`, via Ch. 1's `oneSector_wage_strictAntiOn`). The verbal tracing and
  the graph are not formalised.
  (b) with free trade at fixed world prices and both goods produced, the real wage does not
  depend on the labour endowment (`problem_4_1_b`, factor price insensitivity from Ch. 1).
  (c) outside the cone, with only the labour-intensive good produced, the real wage in terms of
  either good falls as labour grows (`problem_4_1_c`).
* Problem 4.2, two industries and three factors, product prices fixed, `r̂ > 0`:
  (a) if industry 1 has the higher cost shares of both unskilled labour and capital, then
  `|θ| > 0` and `ŵ − q̂ = r̂(θ₂K − θ₁K)/|θ| < 0`, so the relative unskilled wage definitely falls,
  and `ŵ < 0` (`problem_4_2_a`). The skilled wage can move either way
  (`problem_4_2_a_skilled_wage_ambiguous`).
  (b) a nontraded good using only `L` and `H` has `p̂_N = θ_NL ŵ + θ_NH q̂`, between `ŵ` and
  `q̂`. A more skill-intensive nontraded good has the larger price change
  (`problem_4_2_b`). The *sign* of `p̂_N` is not determined: the Sachs–Shatz example on p. 132
  (skill-intensive nontradables rise, unskilled-intensive fall) occurs, and so does a fall in
  both (`problem_4_2_b_examples`).
-/

namespace Feenstra.IntermediateInputs

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Set

/-- Feenstra, Problem 4.1(a), p. 134: in autarky, with a representative consumer, welfare is
an aggregate `U(L)` of the labour endowment (capital fixed) and the real wage in utility units
is `U'(L)`. If `U` is concave and differentiable, the real wage is nonincreasing in `L`. -/
theorem problem_4_1_a {U : ℝ → ℝ} (hU : ConcaveOn ℝ (Ioi 0) U)
    (hd : ∀ L ∈ Ioi (0 : ℝ), DifferentiableAt ℝ U L) : AntitoneOn (deriv U) (Ioi 0) :=
  hU.antitoneOn_deriv hd

/-- Feenstra, Problem 4.1(a), p. 134, strict form: with diminishing marginal product of the
aggregate, `ω'(L) < 0` where `ω = U'` is the real wage, the real wage is strictly decreasing in
the labour endowment (Ch. 1's `oneSector_wage_strictAntiOn` with unit price); the instance
`U(L) = √(LK)` is Ch. 1's `oneSector_wage_instance`. -/
theorem problem_4_1_a_strict {ω ω' : ℝ → ℝ} (hd : ∀ L, 0 < L → HasDerivAt ω (ω' L) L)
    (hneg : ∀ L, 0 < L → ω' L < 0) : StrictAntiOn ω (Ioi 0) := by
  simpa using Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn one_pos hd hneg

/-- Feenstra, Problem 4.1(b), p. 135: with free trade at fixed world prices `p` and both goods
produced (inside the cone of diversification, no factor-intensity reversal), two equilibria with
different endowments `(L, K)`, `(L', K')` have the same wage, so the real wage `w/pᵢ` in terms of
either good does not change with the labour endowment (factor price insensitivity, Ch. 1). -/
theorem problem_4_1_b {M : TwoByTwo} (hM : M.IsModel)
    (hNo : Feenstra.TwoSectorModels.twoSectorNoFIR M) {p y y' : Fin 2 → ℝ}
    {w r w' r' L K L' K' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r')
    (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i)
    (h : IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]))
    (h' : IsFactorEqm M.f p ![L', K'] ![w', r'] (fun j => y' j • M.a j ![w', r'])) :
    ∀ i, w / p i = w' / p i := by
  have e := (Feenstra.TwoSectorModels.factorPriceInsensitivity_endowments hM hNo hw hr hw' hr'
    hy hy' h h').1
  intro i
  rw [e]

/-- Feenstra, Problem 4.1(c), p. 135: once labour is so abundant that only the labour-intensive
good 1 is produced, `w = p₁ f_L(L, K)`. With diminishing marginal product the real wage falls as
labour grows, whether measured in good 1 (`w/p₁ = f_L`) or in good 2
(`w/p₂ = (p₁/p₂) f_L`). -/
theorem problem_4_1_c {fL fLL : ℝ → ℝ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hd : ∀ L, 0 < L → HasDerivAt fL (fLL L) L) (hneg : ∀ L, 0 < L → fLL L < 0) :
    StrictAntiOn (fun L => p1 * fL L / p1) (Ioi 0) ∧
      StrictAntiOn (fun L => p1 * fL L / p2) (Ioi 0) := by
  have h1 := Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn one_pos hd hneg
  have h2 := Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn (div_pos hp1 hp2) hd hneg
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have := h1 ha hb hab
    simp only [one_mul] at this
    simp only [mul_div_cancel_left₀ _ hp1.ne']
    exact this
  · have := h2 ha hb hab
    simp only at this ⊢
    rw [mul_div_right_comm, mul_div_right_comm p1]
    exact this

/-- Feenstra, Problem 4.2(a), p. 135: two industries, three factors, product prices fixed
(`p̂₁ = p̂₂ = 0` in (4.6)) and a rise in the rental `r̂ > 0`. If industry 1 has the higher cost
shares of both unskilled labour and capital (`θ₁L > θ₂L`, `θ₁K > θ₂K`; the positivity of `θ₁K`
and `θ₂L` is not needed), then
`|θ| = θ₁Lθ₂H − θ₁Hθ₂L > 0`, `ŵ − q̂ = r̂(θ₂K − θ₁K)/|θ| < 0` (the relative wage of unskilled labour
definitely falls), and the unskilled wage itself falls, `ŵ < 0`. -/
theorem problem_4_2_a {θ1L θ1H θ1K θ2L θ2H θ2K wh qh rh : ℝ} (h1L : 0 < θ1L) (h1H : 0 < θ1H)
    (h2H : 0 < θ2H) (h2K : 0 < θ2K)
    (h1 : θ1L + θ1H + θ1K = 1) (h2 : θ2L + θ2H + θ2K = 1) (hL : θ2L < θ1L) (hK : θ2K < θ1K)
    (e1 : 0 = θ1L * wh + θ1H * qh + θ1K * rh) (e2 : 0 = θ2L * wh + θ2H * qh + θ2K * rh)
    (hr : 0 < rh) :
    0 < θ1L * θ2H - θ1H * θ2L ∧
      wh - qh = rh * (θ2K - θ1K) / (θ1L * θ2H - θ1H * θ2L) ∧ wh - qh < 0 ∧ wh < 0 := by
  have hH : θ1H < θ2H := by linarith
  have hdet : 0 < θ1L * θ2H - θ1H * θ2L := by nlinarith
  have ew : wh * (θ1L * θ2H - θ1H * θ2L) = rh * (θ1H * θ2K - θ2H * θ1K) := by
    linear_combination θ1H * e2 - θ2H * e1
  have ewq : (wh - qh) * (θ1L * θ2H - θ1H * θ2L) = rh * (θ2K - θ1K) := by
    linear_combination (θ1H + θ1L) * e2 - (θ2H + θ2L) * e1 + rh * θ2K * h1 - rh * θ1K * h2
  refine ⟨hdet, by rw [eq_div_iff hdet.ne', ewq], ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : 0 ≤ (wh - qh) * (θ1L * θ2H - θ1H * θ2L) := mul_nonneg hc hdet.le
    nlinarith
  · by_contra hc
    push Not at hc
    have : 0 ≤ wh * (θ1L * θ2H - θ1H * θ2L) := mul_nonneg hc hdet.le
    nlinarith [mul_lt_mul_of_pos_right hH h2K, mul_lt_mul_of_pos_left hK h2H]

/-- Feenstra, Problem 4.2(a), p. 135: the skilled wage `q̂` is not determined in sign. With
`θ₁ = (1/2, 1/10, 2/5)`, `θ₂ = (1/5, 7/10, 1/10)` and `r̂ = 1`, the solution is
`(ŵ, q̂) = (−9/11, 1/11)`. With `θ₁ = (3/5, 1/10, 3/10)`, `θ₂ = (1/10, 7/10, 1/5)` it is
`(ŵ, q̂) = (−19/41, −9/41)`. Both satisfy the hypotheses of `problem_4_2_a`. -/
theorem problem_4_2_a_skilled_wage_ambiguous :
    ((0 : ℝ) = 1 / 2 * (-9 / 11) + 1 / 10 * (1 / 11) + 2 / 5 * 1 ∧
      (0 : ℝ) = 1 / 5 * (-9 / 11) + 7 / 10 * (1 / 11) + 1 / 10 * 1 ∧ (0 : ℝ) < 1 / 11) ∧
    ((0 : ℝ) = 3 / 5 * (-19 / 41) + 1 / 10 * (-9 / 41) + 3 / 10 * 1 ∧
      (0 : ℝ) = 1 / 10 * (-19 / 41) + 7 / 10 * (-9 / 41) + 1 / 5 * 1 ∧ (-9 / 41 : ℝ) < 0) := by
  norm_num

/-- Feenstra, Problem 4.2(b), p. 135: a nontraded good using only unskilled and skilled labour
has `p̂_N = θ_NL ŵ + θ_NH q̂` (`θ_NL + θ_NH = 1`). When `ŵ < q̂` (as in (a)) its price change lies
strictly between `ŵ` and `q̂`. Of two nontraded goods, the more skill-intensive one
(`θ_NH > θ_N'H`) has the larger price change. -/
theorem problem_4_2_b {θNL θNH θNL' θNH' wh qh : ℝ} (hN : θNL + θNH = 1) (hN' : θNL' + θNH' = 1)
    (hL : 0 < θNL) (hH : 0 < θNH) (hwq : wh < qh) (hmore : θNH' < θNH) :
    wh < θNL * wh + θNH * qh ∧ θNL * wh + θNH * qh < qh ∧
      θNL' * wh + θNH' * qh < θNL * wh + θNH * qh := by
  have hb := Feenstra.TwoSectorModels.jonesWeightedAverage_between (θL := θNH) (θK := θNL)
    (by linarith) hH hL hwq
  refine ⟨by linarith [hb.1], by linarith [hb.2], ?_⟩
  have e : θNL * wh + θNH * qh - (θNL' * wh + θNH' * qh) = (θNH - θNH') * (qh - wh) := by
    have a : θNL = 1 - θNH := by linarith
    have b : θNL' = 1 - θNH' := by linarith
    rw [a, b]; ring
  nlinarith [mul_pos (sub_pos.2 hmore) (sub_pos.2 hwq)]

/-- Feenstra, Problem 4.2(b) and p. 132 (Sachs and Shatz): in the first example of
`problem_4_2_a_skilled_wage_ambiguous` (`ŵ = −9/11`, `q̂ = 1/11`), a skill-intensive nontraded
good (`θ_N = (1/20, 19/20)`) rises in price and an unskilled-intensive one (`(9/10, 1/10)`)
falls, as on p. 132. In the second (`ŵ = −19/41`, `q̂ = −9/41`) even the skill-intensive
nontraded good falls in price. -/
theorem problem_4_2_b_examples :
    (0 : ℝ) < 1 / 20 * (-9 / 11) + 19 / 20 * (1 / 11) ∧
      9 / 10 * (-9 / 11) + 1 / 10 * (1 / 11) < (0 : ℝ) ∧
      1 / 20 * (-19 / 41) + 19 / 20 * (-9 / 41) < (0 : ℝ) := by
  norm_num

end Feenstra.IntermediateInputs

set_option linter.style.longLine false
#print axioms Feenstra.IntermediateInputs.equation_4_1
#print axioms Feenstra.IntermediateInputs.equation_4_1_cobbDouglas
#print axioms Feenstra.IntermediateInputs.equation_4_1_instance
#print axioms Feenstra.IntermediateInputs.equation_4_1_not_factorwise
#print axioms Feenstra.IntermediateInputs.revenueFn
#print axioms Feenstra.IntermediateInputs.equation_4_4_homogeneous
#print axioms Feenstra.IntermediateInputs.equation_4_4_convexOn
#print axioms Feenstra.IntermediateInputs.equation_4_4_mono_endowments
#print axioms Feenstra.IntermediateInputs.equation_4_4_concave_endowments
#print axioms Feenstra.IntermediateInputs.equation_4_4_instance
#print axioms Feenstra.IntermediateInputs.intermediateInputs_euler
#print axioms Feenstra.IntermediateInputs.equation_4_6
#print axioms Feenstra.IntermediateInputs.equation_4_6_instance
#print axioms Feenstra.IntermediateInputs.equation_4_7
#print axioms Feenstra.IntermediateInputs.equation_4_7_relWage
#print axioms Feenstra.IntermediateInputs.equation_4_7_needs_equal_capital_shares
#print axioms Feenstra.IntermediateInputs.simpleModel_finalPrice_between
#print axioms Feenstra.IntermediateInputs.fhOutput
#print axioms Feenstra.IntermediateInputs.fhB
#print axioms Feenstra.IntermediateInputs.fhUnitCost
#print axioms Feenstra.IntermediateInputs.fhB_mul
#print axioms Feenstra.IntermediateInputs.equation_4_9
#print axioms Feenstra.IntermediateInputs.fhCostW
#print axioms Feenstra.IntermediateInputs.fhCostQ
#print axioms Feenstra.IntermediateInputs.fhCostR
#print axioms Feenstra.IntermediateInputs.fhUnitCost_hasDerivAt_w
#print axioms Feenstra.IntermediateInputs.fhUnitCost_hasDerivAt_q
#print axioms Feenstra.IntermediateInputs.fhUnitCost_hasDerivAt_r
#print axioms Feenstra.IntermediateInputs.fhUnitCost_labourShare
#print axioms Feenstra.IntermediateInputs.fhUnitCost_capitalShare
#print axioms Feenstra.IntermediateInputs.fhRelCost
#print axioms Feenstra.IntermediateInputs.fh_relCost_eq
#print axioms Feenstra.IntermediateInputs.fh_labourCostRatio_lt
#print axioms Feenstra.IntermediateInputs.fh_relCost_strictAntiOn
#print axioms Feenstra.IntermediateInputs.fh_singleCrossing
#print axioms Feenstra.IntermediateInputs.fh_singleCrossing_printed_false
#print axioms Feenstra.IntermediateInputs.fhUnitCost_pos
#print axioms Feenstra.IntermediateInputs.fh_specialisation
#print axioms Feenstra.IntermediateInputs.fh_foreign_weakly_cheaper_iff
#print axioms Feenstra.IntermediateInputs.fhUnitCost_continuousOn
#print axioms Feenstra.IntermediateInputs.equation_4_13
#print axioms Feenstra.IntermediateInputs.equation_4_13_rental_rises
#print axioms Feenstra.IntermediateInputs.fhRelDemand
#print axioms Feenstra.IntermediateInputs.fhWeight_continuousOn
#print axioms Feenstra.IntermediateInputs.fh_costQ_mul_demand
#print axioms Feenstra.IntermediateInputs.fh_costW_mul_demand
#print axioms Feenstra.IntermediateInputs.equation_4_12
#print axioms Feenstra.IntermediateInputs.fhRelDemand_denom_pos
#print axioms Feenstra.IntermediateInputs.equation_4_12_strictAnti_relWage
#print axioms Feenstra.IntermediateInputs.equation_4_12_strictMono_cutoff
#print axioms Feenstra.IntermediateInputs.equation_4_12_foreign_strictMono_cutoff
#print axioms Feenstra.IntermediateInputs.fh_cutoff_rises
#print axioms Feenstra.IntermediateInputs.fhForeignProgress_cutoff_rises
#print axioms Feenstra.IntermediateInputs.fhCapitalFlow_cutoff_rises
#print axioms Feenstra.IntermediateInputs.fhCapitalFlow_firstRound
#print axioms Feenstra.IntermediateInputs.fhCapitalFlow_relWages_move_together
#print axioms Feenstra.IntermediateInputs.fhRelDemand_hyps_instance
#print axioms Feenstra.IntermediateInputs.equation_4_14
#print axioms Feenstra.IntermediateInputs.srCost
#print axioms Feenstra.IntermediateInputs.equation_4_15_homogeneous
#print axioms Feenstra.IntermediateInputs.equation_4_15_mono
#print axioms Feenstra.IntermediateInputs.translogLnC
#print axioms Feenstra.IntermediateInputs.translogShare
#print axioms Feenstra.IntermediateInputs.translogLnC_line
#print axioms Feenstra.IntermediateInputs.translogLnC_shift
#print axioms Feenstra.IntermediateInputs.equation_4_17
#print axioms Feenstra.IntermediateInputs.equation_4_17_costShare
#print axioms Feenstra.IntermediateInputs.footnote_14
#print axioms Feenstra.IntermediateInputs.footnote_15
#print axioms Feenstra.IntermediateInputs.equation_4_18
#print axioms Feenstra.IntermediateInputs.equation_4_18_dropWages
#print axioms Feenstra.IntermediateInputs.lrCost
#print axioms Feenstra.IntermediateInputs.equation_4_20
#print axioms Feenstra.IntermediateInputs.equation_4_21
#print axioms Feenstra.IntermediateInputs.dualTFP
#print axioms Feenstra.IntermediateInputs.equation_4_22
#print axioms Feenstra.IntermediateInputs.equation_4_23
#print axioms Feenstra.IntermediateInputs.intermediateInputsQuadraticIdentity
#print axioms Feenstra.IntermediateInputs.footnote_20_tornqvist
#print axioms Feenstra.IntermediateInputs.wageDifferentialTerm
#print axioms Feenstra.IntermediateInputs.equation_4_25
#print axioms Feenstra.IntermediateInputs.effectiveTFP
#print axioms Feenstra.IntermediateInputs.equation_4_27
#print axioms Feenstra.IntermediateInputs.equation_4_28
#print axioms Feenstra.IntermediateInputs.zeroProfitSSR
#print axioms Feenstra.IntermediateInputs.IsLeastSquares
#print axioms Feenstra.IntermediateInputs.IsNormalEq
#print axioms Feenstra.IntermediateInputs.zeroProfit_dotProduct_self_nonneg
#print axioms Feenstra.IntermediateInputs.zeroProfit_normalEq_isLeastSquares
#print axioms Feenstra.IntermediateInputs.zeroProfit_exactFit
#print axioms Feenstra.IntermediateInputs.equation_4_28_ols
#print axioms Feenstra.IntermediateInputs.equation_4_28_ols_free
#print axioms Feenstra.IntermediateInputs.zeroProfit_normalEq_iff
#print axioms Feenstra.IntermediateInputs.equation_4_24_ols_iff
#print axioms Feenstra.IntermediateInputs.zeroProfit_orthogonal_sum_zero
#print axioms Feenstra.IntermediateInputs.zeroProfit_normalEq_sum
#print axioms Feenstra.IntermediateInputs.zeroProfit_normalEq_const
#print axioms Feenstra.IntermediateInputs.equation_4_30_additivity
#print axioms Feenstra.IntermediateInputs.zeroProfit_hyps_instance
#print axioms Feenstra.IntermediateInputs.problem_4_1_a
#print axioms Feenstra.IntermediateInputs.problem_4_1_a_strict
#print axioms Feenstra.IntermediateInputs.problem_4_1_b
#print axioms Feenstra.IntermediateInputs.problem_4_1_c
#print axioms Feenstra.IntermediateInputs.problem_4_2_a
#print axioms Feenstra.IntermediateInputs.problem_4_2_a_skilled_wage_ambiguous
#print axioms Feenstra.IntermediateInputs.problem_4_2_b
#print axioms Feenstra.IntermediateInputs.problem_4_2_b_examples
