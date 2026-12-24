/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Discrete choice with continuous quantities (Feenstra, Appendix B, pp. 437–438)

Products `j : ι`; the price-and-characteristics term `φ(p_j, z_j)` is a function `φ j` of the
price `p_j` (the characteristics `z_j` are held fixed and absorbed into the index `j`).

* (B.21) `continuousChoiceUtility`: the deterministic part `ln y − ln φ(p_j)` of utility.
* (B.23) `equation_B_23`: Roy's identity applied to (B.21) gives `c_j = y · φ'(p_j)/φ(p_j)`,
  with exact derivatives (`HasDerivAt`).
* (B.24) `continuousChoiceExpectedDemand`: `X_j = c_j P_j`.
* (B.25) `continuousChoiceAggregate`: `G = ln y + ln H(φ⁻¹)`; (B.25′)
  `continuousChoiceAggregateExp`, `equation_B_25_prime`: `exp G = y H(φ⁻¹)`, and
  `continuousChoice_log_H_exp_utility`: `ln H(e^{V}) = G` by linear homogeneity of `H`.
* **Theorem 2 (a)** `continuousChoiceTheorem2_a`: if the choice probability is McFadden's
  `P_j = ∂ ln H(e^u)/∂u_j` at `u_k = ln y − ln φ_k` (the conclusion (B.6) of Theorem 1, taken
  as a hypothesis), then `c_j P_j = −(∂G/∂p_j)/(∂G/∂y)`.
* **Theorem 2 (b)** `continuousChoiceTheorem2_b`: if the expected maximum of `u_k + ε_k` equals
  `ln H(e^u)` plus a constant (the expected-maximum identity of the extreme-value model, an
  explicit hypothesis), then the expected maximum of the utilities (B.21) is `G` plus the same
  constant. `continuousChoiceTheorem2_b_instance` exhibits an instance (`H` linear).
* `continuousChoice_roy_ratio_exp`: Roy's ratio is the same for `G` and `G̃ = exp G`.
* `continuousChoice_logSumExp_hasDerivAt`: the logit gradient of `ln Σ e^{u_k}` (used for the
  instance `H = Σ` of Theorem 2 in Example 3).
-/

namespace Feenstra.DiscreteChoice

open Real

variable {ι : Type*}

/-- Feenstra, (B.21), p. 437: the deterministic part `ln y − ln φ(p_j, z_j)` of the utility of
product `j` (the random term `ε_j` is added separately). -/
noncomputable def continuousChoiceUtility (φ : ι → ℝ → ℝ) (p : ι → ℝ) (y : ℝ) (j : ι) : ℝ :=
  Real.log y - Real.log (φ j (p j))

/-- Feenstra, (B.24), p. 437: expected demand `X_j = c_j P_j`. -/
def continuousChoiceExpectedDemand (c P : ℝ) : ℝ := c * P

/-- Feenstra, (B.25), p. 438: the aggregate indirect utility `G = ln y + ln H(φ_1⁻¹, …, φ_N⁻¹)`. -/
noncomputable def continuousChoiceAggregate (H : (ι → ℝ) → ℝ) (φ : ι → ℝ → ℝ) (p : ι → ℝ)
    (y : ℝ) : ℝ :=
  Real.log y + Real.log (H fun k => (φ k (p k))⁻¹)

/-- Feenstra, (B.25′), p. 438: the transformed aggregate utility `G̃ = y H(φ_1⁻¹, …, φ_N⁻¹)`. -/
noncomputable def continuousChoiceAggregateExp (H : (ι → ℝ) → ℝ) (φ : ι → ℝ → ℝ) (p : ι → ℝ)
    (y : ℝ) : ℝ :=
  y * H fun k => (φ k (p k))⁻¹

/-- Feenstra, Theorem 1 (i), p. 430: `H` is homogeneous of degree one (on the positive orthant). -/
def continuousChoiceHomogeneous (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : ι → ℝ, (∀ k, 0 < x k) → H (t • x) = t * H x

/-- The linear generator `H(x) = Σ x_k` of (B.7) is homogeneous of degree one. -/
theorem continuousChoiceHomogeneous_sum [Fintype ι] :
    continuousChoiceHomogeneous (fun x : ι → ℝ => ∑ k, x k) := by
  intro t _ x _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Feenstra, (B.23), p. 437: Roy's identity applied to (B.21) gives the quantity demanded
`c_j = −(∂V_j/∂p_j)/(∂V_j/∂y) = y · ∂ ln φ/∂p_j`, for any random term `ε`. -/
theorem equation_B_23 {φ : ℝ → ℝ} {p y ε φ' Vp Vy : ℝ} (hy : 0 < y) (hφ : 0 < φ p)
    (hφ' : HasDerivAt φ φ' p)
    (hVp : HasDerivAt (fun t => Real.log y - Real.log (φ t) + ε) Vp p)
    (hVy : HasDerivAt (fun t => Real.log t - Real.log (φ p) + ε) Vy y) :
    -(Vp / Vy) = y * (φ' / φ p) := by
  have h1 : HasDerivAt (fun t => Real.log y - Real.log (φ t) + ε) (-(φ' / φ p)) p := by
    have := ((hφ'.log hφ.ne').const_sub (Real.log y)).add_const ε
    simpa [zero_sub] using this
  have h2 : HasDerivAt (fun t => Real.log t - Real.log (φ p) + ε) y⁻¹ y := by
    have := ((Real.hasDerivAt_log hy.ne').sub_const (Real.log (φ p))).add_const ε
    simpa using this
  rw [hVp.unique h1, hVy.unique h2]
  field_simp

/-- Existence of the derivatives used in (B.23): `∂V_j/∂p_j = −φ'/φ`. -/
theorem continuousChoiceUtility_hasDerivAt_price {φ : ℝ → ℝ} {p y ε φ' : ℝ} (hφ : 0 < φ p)
    (hφ' : HasDerivAt φ φ' p) :
    HasDerivAt (fun t => Real.log y - Real.log (φ t) + ε) (-(φ' / φ p)) p := by
  have := ((hφ'.log hφ.ne').const_sub (Real.log y)).add_const ε
  simpa [zero_sub] using this

/-- Existence of the derivatives used in (B.23): `∂V_j/∂y = 1/y`. -/
theorem continuousChoiceUtility_hasDerivAt_income {φ : ℝ → ℝ} {p y ε : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => Real.log t - Real.log (φ p) + ε) y⁻¹ y := by
  have := ((Real.hasDerivAt_log hy.ne').sub_const (Real.log (φ p))).add_const ε
  simpa using this

/-- Linear homogeneity of `H` at the utilities (B.21): `H(e^{V_1}, …, e^{V_N}) = y H(φ⁻¹)`. -/
theorem continuousChoice_H_exp_utility {H : (ι → ℝ) → ℝ} (hH : continuousChoiceHomogeneous H)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k)) :
    H (fun k => Real.exp (continuousChoiceUtility φ p y k)) =
      continuousChoiceAggregateExp H φ p y := by
  have hfun : (fun k => Real.exp (continuousChoiceUtility φ p y k)) =
      y • fun k => (φ k (p k))⁻¹ := by
    funext k
    simp only [continuousChoiceUtility, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_sub, Real.exp_log hy, Real.exp_log (hφ k), div_eq_mul_inv]
  rw [hfun, hH y hy _ (fun k => inv_pos.mpr (hφ k))]
  rfl

/-- Feenstra, p. 438: by linear homogeneity, `G = ln H(e^{V_1}, …, e^{V_N})`, McFadden's (B.5)
evaluated at the utilities (B.21). -/
theorem continuousChoice_log_H_exp_utility {H : (ι → ℝ) → ℝ}
    (hH : continuousChoiceHomogeneous H) {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y)
    (hφ : ∀ k, 0 < φ k (p k)) (hHpos : 0 < H fun k => (φ k (p k))⁻¹) :
    Real.log (H fun k => Real.exp (continuousChoiceUtility φ p y k)) =
      continuousChoiceAggregate H φ p y := by
  rw [continuousChoice_H_exp_utility hH hy hφ, continuousChoiceAggregateExp,
    Real.log_mul hy.ne' hHpos.ne']
  rfl

/-- Feenstra, (B.25′), p. 438: `G̃ = exp(G) = y H(φ_1⁻¹, …, φ_N⁻¹)`. -/
theorem equation_B_25_prime {H : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ}
    (hy : 0 < y) (hHpos : 0 < H fun k => (φ k (p k))⁻¹) :
    Real.exp (continuousChoiceAggregate H φ p y) = continuousChoiceAggregateExp H φ p y := by
  rw [continuousChoiceAggregate, Real.exp_add, Real.exp_log hy, Real.exp_log hHpos]
  rfl

/-- Changing the price of product `j` changes only the `j`-th argument of `H` in (B.25). -/
theorem continuousChoice_update_inv [DecidableEq ι] (φ : ι → ℝ → ℝ) (p : ι → ℝ) (j : ι) (t : ℝ) :
    (fun k => (φ k (Function.update p j t k))⁻¹) =
      Function.update (fun k => (φ k (p k))⁻¹) j (φ j t)⁻¹ := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- The derivative of (B.25) in the price `p_j`: `∂G/∂p_j = H_j(φ⁻¹) (−φ_j'/φ_j²) / H(φ⁻¹)`,
where `H_j` is the partial derivative of `H` in its `j`-th argument. -/
theorem continuousChoiceAggregate_hasDerivAt_price [DecidableEq ι] {H : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ}
    {p : ι → ℝ} {y Hj φ' : ℝ} (j : ι) (hφ : 0 < φ j (p j))
    (hHpos : 0 < H fun k => (φ k (p k))⁻¹)
    (hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) Hj
      (φ j (p j))⁻¹)
    (hφ' : HasDerivAt (φ j) φ' (p j)) :
    HasDerivAt (fun t => continuousChoiceAggregate H φ (Function.update p j t) y)
      (Hj * (-φ' / φ j (p j) ^ 2) / H fun k => (φ k (p k))⁻¹) (p j) := by
  set q : ι → ℝ := fun k => (φ k (p k))⁻¹ with hq
  have hinv : HasDerivAt (fun t => (φ j t)⁻¹) (-φ' / φ j (p j) ^ 2) (p j) :=
    hφ'.fun_inv hφ.ne'
  have hcomp := hHj.comp (p j) hinv
  simp only [Function.comp_def] at hcomp
  have hval : H (Function.update q j (φ j (p j))⁻¹) = H q := by
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp [hq]
    · simp [Function.update_of_ne hk]
  have hlog := (hcomp.log (by rw [hval]; exact hHpos.ne')).const_add (Real.log y)
  rw [hval] at hlog
  have hfun : (fun t => continuousChoiceAggregate H φ (Function.update p j t) y) =
      fun t => Real.log y + Real.log (H (Function.update q j (φ j t)⁻¹)) := by
    funext t
    simp only [continuousChoiceAggregate]
    rw [continuousChoice_update_inv]
  rw [hfun]
  exact hlog

/-- The derivative of (B.25) in income: `∂G/∂y = 1/y`. -/
theorem continuousChoiceAggregate_hasDerivAt_income {H : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ}
    {p : ι → ℝ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => continuousChoiceAggregate H φ p t) y⁻¹ y := by
  have := (Real.hasDerivAt_log hy.ne').add_const (Real.log (H fun k => (φ k (p k))⁻¹))
  simpa [continuousChoiceAggregate] using this

/-- McFadden's choice probability (B.6), `P_j = ∂ ln H(e^u)/∂u_j`, evaluated at the utilities
(B.21), equals `H_j(φ⁻¹) φ_j⁻¹ / H(φ⁻¹)` (by linear homogeneity of `H`). -/
theorem continuousChoice_choiceProb_eq [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : continuousChoiceHomogeneous H)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y Hj P : ℝ} (j : ι) (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k))
    (hHpos : 0 < H fun k => (φ k (p k))⁻¹)
    (hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) Hj
      (φ j (p j))⁻¹)
    (hP : HasDerivAt
      (fun t => Real.log (H fun k =>
        Real.exp (Function.update (continuousChoiceUtility φ p y) j t k)))
      P (continuousChoiceUtility φ p y j)) :
    P = Hj * (φ j (p j))⁻¹ / H fun k => (φ k (p k))⁻¹ := by
  set q : ι → ℝ := fun k => (φ k (p k))⁻¹ with hq
  set u := continuousChoiceUtility φ p y with hu
  have hqpos : ∀ k, 0 < q k := fun k => inv_pos.mpr (hφ k)
  have hexpu : ∀ k, Real.exp (u k) = y * q k := by
    intro k
    simp only [hu, hq, continuousChoiceUtility]
    rw [Real.exp_sub, Real.exp_log hy, Real.exp_log (hφ k), div_eq_mul_inv]
  have hfun : (fun t => Real.log (H fun k => Real.exp (Function.update u j t k))) =
      fun t => Real.log (y * H (Function.update q j (Real.exp t / y))) := by
    funext t
    have hpos : ∀ k, 0 < Function.update q j (Real.exp t / y) k := by
      intro k
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]; positivity
      · rw [Function.update_of_ne hk]; exact hqpos k
    rw [← hH y hy _ hpos]
    congr 2
    funext k
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]; field_simp
    · simp only [Function.update_of_ne hk, Pi.smul_apply, smul_eq_mul]; exact hexpu k
  have hg : HasDerivAt (fun t => Real.exp t / y) (Real.exp (u j) / y) (u j) :=
    (Real.hasDerivAt_exp (u j)).div_const y
  have hgj : Real.exp (u j) / y = q j := by rw [hexpu j]; field_simp
  rw [hgj] at hg
  have hHj' : HasDerivAt (fun s => H (Function.update q j s)) Hj (Real.exp (u j) / y) := by
    rw [hgj]; exact hHj
  have hcomp := hHj'.comp (u j) hg
  have hval : H (Function.update q j (Real.exp (u j) / y)) = H q := by
    rw [hgj, Function.update_eq_self]
  have hmul := hcomp.const_mul y
  have hlog := hmul.log (by
    simp only [Function.comp_apply]; rw [hval]; exact (mul_pos hy hHpos).ne')
  simp only [Function.comp_apply] at hlog
  rw [hval] at hlog
  rw [hfun] at hP
  rw [hP.unique hlog, hq]
  field_simp

/-- Feenstra, **Theorem 2 (a)**, p. 438. Let `H` be homogeneous of degree one and
differentiable in its `j`-th argument at `φ⁻¹`. Suppose the probability of choosing `j` is
McFadden's `P_j = ∂ ln H(e^{u})/∂u_j` at the utilities `u_k = ln y − ln φ_k` of (B.21) (the
conclusion (B.6) of Theorem 1, taken as a hypothesis), and the quantity `c_j` is given by Roy's
identity (B.23). Then the expected demand (B.24) `c_j P_j` equals `−(∂G/∂p_j)/(∂G/∂y)` with
`G` from (B.25). -/
theorem continuousChoiceTheorem2_a [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : continuousChoiceHomogeneous H)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y Hj φ' P ε Vp Vy Gp Gy : ℝ} (j : ι) (hy : 0 < y)
    (hφ : ∀ k, 0 < φ k (p k)) (hHpos : 0 < H fun k => (φ k (p k))⁻¹)
    (hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) Hj
      (φ j (p j))⁻¹)
    (hφ' : HasDerivAt (φ j) φ' (p j))
    (hP : HasDerivAt
      (fun t => Real.log (H fun k =>
        Real.exp (Function.update (continuousChoiceUtility φ p y) j t k)))
      P (continuousChoiceUtility φ p y j))
    (hVp : HasDerivAt (fun t => Real.log y - Real.log (φ j t) + ε) Vp (p j))
    (hVy : HasDerivAt (fun t => Real.log t - Real.log (φ j (p j)) + ε) Vy y)
    (hGp : HasDerivAt (fun t => continuousChoiceAggregate H φ (Function.update p j t) y) Gp
      (p j))
    (hGy : HasDerivAt (fun t => continuousChoiceAggregate H φ p t) Gy y) :
    continuousChoiceExpectedDemand (-(Vp / Vy)) P = -(Gp / Gy) := by
  have hc := equation_B_23 hy (hφ j) hφ' hVp hVy
  have hPe := continuousChoice_choiceProb_eq hH j hy hφ hHpos hHj hP
  have hGp' := hGp.unique
    (continuousChoiceAggregate_hasDerivAt_price (y := y) j (hφ j) hHpos hHj hφ')
  have hGy' := hGy.unique (continuousChoiceAggregate_hasDerivAt_income (H := H) (φ := φ)
    (p := p) hy)
  have hφj := (hφ j).ne'
  have hHne := hHpos.ne'
  rw [continuousChoiceExpectedDemand, hc, hPe, hGp', hGy']
  field_simp

/-- Feenstra, **Theorem 2 (b)**, p. 438. Suppose the extreme-value model with generator `H`
satisfies the expected-maximum identity `E max_k (u_k + ε_k) = ln H(e^{u}) + C` for every
utility vector `u` (for `H` linear this is the Gumbel expected maximum, with `C` Euler's
constant). Then the expected maximum of the utilities (B.21) equals `G` of (B.25) plus the same
constant `C`. -/
theorem continuousChoiceTheorem2_b {H : (ι → ℝ) → ℝ} (hH : continuousChoiceHomogeneous H)
    {Emax : (ι → ℝ) → ℝ} {C : ℝ}
    (hEmax : ∀ u : ι → ℝ, Emax u = Real.log (H fun k => Real.exp (u k)) + C)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k))
    (hHpos : 0 < H fun k => (φ k (p k))⁻¹) :
    Emax (continuousChoiceUtility φ p y) = continuousChoiceAggregate H φ p y + C := by
  rw [hEmax, continuousChoice_log_H_exp_utility hH hy hφ hHpos]

/-- An instance of the hypotheses of Theorem 2 (b): `H` linear (B.7), the expected maximum
`ln Σ e^{u_k} + γ` with Euler's constant `γ`, and (B.21) with `φ_k = p_k` and income `y = 1`
(any positive prices). -/
theorem continuousChoiceTheorem2_b_instance [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ k, 0 < p k) :
    (fun u : ι → ℝ => Real.log (∑ k, Real.exp (u k)) + Real.eulerMascheroniConstant)
        (continuousChoiceUtility (fun _ t => t) p 1) =
      continuousChoiceAggregate (fun x : ι → ℝ => ∑ k, x k) (fun _ t => t) p 1 +
        Real.eulerMascheroniConstant := by
  refine continuousChoiceTheorem2_b continuousChoiceHomogeneous_sum (fun _ => rfl) one_pos hp ?_
  exact Finset.sum_pos (fun k _ => inv_pos.mpr (hp k)) Finset.univ_nonempty

/-- Feenstra, p. 438 (and survey misprint on (B.27), (B.29)): Roy's ratio is the same for `G`
and for the monotone transform `G̃ = exp(G)`, so demands may be computed from either. -/
theorem continuousChoice_roy_ratio_exp {a b : ℝ → ℝ} {x y Ga Gb Ta Tb : ℝ} (hab : a x = b y)
    (ha : HasDerivAt a Ga x) (hb : HasDerivAt b Gb y)
    (hTa : HasDerivAt (fun t => Real.exp (a t)) Ta x)
    (hTb : HasDerivAt (fun t => Real.exp (b t)) Tb y) :
    -(Ta / Tb) = -(Ga / Gb) := by
  rw [hTa.unique ha.exp, hTb.unique hb.exp, hab]
  have := Real.exp_pos (b y)
  by_cases hG : Gb = 0
  · simp [hG]
  · field_simp

/-- A sum over products in which only the `j`-th price varies has the derivative of the `j`-th
term. -/
theorem continuousChoice_hasDerivAt_sum_update [Fintype ι] [DecidableEq ι] (g : ι → ℝ → ℝ)
    (p : ι → ℝ) (j : ι) {d : ℝ}
    (hg : HasDerivAt (g j) d (p j)) :
    HasDerivAt (fun t => ∑ k, g k (Function.update p j t k)) d (p j) := by
  have h : ∀ k ∈ (Finset.univ : Finset ι), HasDerivAt (fun t => g k (Function.update p j t k))
      (if k = j then d else 0) (p j) := by
    intro k _
    by_cases hk : k = j
    · subst hk; simpa using hg
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := HasDerivAt.fun_sum h
  simpa using this

/-- The logit gradient: `∂ ln Σ_k e^{u_k}/∂u_j = e^{u_j}/Σ_k e^{u_k}` (McFadden's (B.6) for the
linear generator (B.7)). -/
theorem continuousChoice_logSumExp_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => Real.log (∑ k, Real.exp (Function.update u j t k)))
      (Real.exp (u j) / ∑ k, Real.exp (u k)) (u j) := by
  have hs := continuousChoice_hasDerivAt_sum_update (fun _ t => Real.exp t) u j
    (Real.hasDerivAt_exp (u j))
  have hpos : 0 < ∑ k, Real.exp (Function.update u j (u j) k) := by
    rw [Function.update_eq_self]
    exact Finset.sum_pos (fun k _ => Real.exp_pos (u k)) Finset.univ_nonempty
  have := hs.log hpos.ne'
  simpa [Function.update_eq_self] using this

end Feenstra.DiscreteChoice
