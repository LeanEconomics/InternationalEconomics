/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.GDPFunction
import FeenstraTwoSectorModels.FactorPrices
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Problems 1.1–1.4 (Feenstra, Ch. 1, pp. 29–30)

* **Problem 1.1**: `problem_1_1` (the set of outputs producible with full employment `v₁ + v₂ = V`
  is convex when `f₁, f₂` are concave, by the hint's allocation `λv₁ᵃ + (1 - λ)v₁ᵇ`).
* **Problem 1.2**: `problem_1_2_a` (for `f` homogeneous of degree one the marginal product `f_L` is
  homogeneous of degree zero), `problem_1_2_b` (`f_L(L/K, 1) = f_L(L, K)`), with the instance
  `problem_1_2_instance` (`f = √(LK)`).
* **Problem 1.3**: `problem_1_3_a` (Lagrangian first-order conditions: `f₁L = μ f₂L`,
  `f₁K = μ f₂K`), `problem_1_3_b` (the PPF slope `dy₁/dy₂ = -μ = -f₁L/f₂L = -f₁K/f₂K`), with the
  instances `problem_1_3_a_instance`, `problem_1_3_b_instance`.
* **Problem 1.4**, with `twoSectorGDPAlloc` the GDP function as a maximum over full-employment
  allocations: `problem_1_4_a` (`∂G/∂pᵢ = yᵢ`), `problem_1_4_b_labour` and
  `problem_1_4_b_capital` (`∂G/∂L = pᵢ f_iL = w`, `∂G/∂K = pᵢ f_iK = r`), with the instances
  `problem_1_4_a_instance`, `problem_1_4_b_instance`; `problem_1_4_c` (for a `C²` GDP function
  `∂²G/∂pᵢ∂L = ∂²G/∂L∂pᵢ`) and `problem_1_4_c_reciprocity` (`∂yᵢ/∂L = ∂w/∂pᵢ`: the Rybczynski
  and Stolper–Samuelson derivatives coincide), with the instance `problem_1_4_c_instance`.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

/-- Feenstra, Problem 1.1, p. 29: outputs producible with full employment of the endowment `V`,
`v₁ + v₂ = V` with `vᵢ ≥ 0` and `yᵢ ≤ fᵢ(vᵢ)`. -/
def twoSectorPPSFullEmployment (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (V : Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) :=
  {y | ∃ v : Fin 2 → Fin 2 → ℝ, (∀ i, v i ∈ nonnegOrthant 2) ∧ v 0 + v 1 = V ∧
    ∀ i, y i ≤ f i (v i)}

/-- Feenstra, Problem 1.1, p. 29: with concave production functions the set of outputs that can be
produced with full employment is convex: allocate `λv₁ᵃ + (1 - λ)v₁ᵇ` to industry 1 and
`λv₂ᵃ + (1 - λ)v₂ᵇ` to industry 2. -/
theorem problem_1_1 {f : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hfc : ∀ i, ConcaveOn ℝ (nonnegOrthant 2) (f i)) (V : Fin 2 → ℝ) :
    Convex ℝ (twoSectorPPSFullEmployment f V) := by
  rintro ya ⟨va, hva, hsa, hya⟩ yb ⟨vb, hvb, hsb, hyb⟩ a b ha hb hab
  refine ⟨fun i => a • va i + b • vb i, fun i => (hfc i).1 (hva i) (hvb i) ha hb hab, ?_,
    fun i => ?_⟩
  · simp only
    rw [show a • va 0 + b • vb 0 + (a • va 1 + b • vb 1) = a • (va 0 + va 1) + b • (vb 0 + vb 1)
      by simp only [smul_add]; abel, hsa, hsb, ← add_smul, hab, one_smul]
  · have := (hfc i).2 (hva i) (hvb i) ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    nlinarith [hya i, hyb i]

/-- Feenstra, Problem 1.2(a), p. 29: if `f` is homogeneous of degree one on the positive quadrant,
`f(λL, λK) = λf(L, K)`, then differentiating in `L` shows that the marginal product `f_L` is
homogeneous of degree zero: `f_L(λL, λK) = f_L(L, K)`. -/
theorem problem_1_2_a {f fL : ℝ → ℝ → ℝ}
    (hom : ∀ t L K : ℝ, 0 < t → 0 < L → 0 < K → f (t * L) (t * K) = t * f L K)
    (hfL : ∀ L K : ℝ, 0 < L → 0 < K → HasDerivAt (fun L' => f L' K) (fL L K) L)
    {t L K : ℝ} (ht : 0 < t) (hL : 0 < L) (hK : 0 < K) : fL (t * L) (t * K) = fL L K := by
  have h1 : HasDerivAt (fun L' => f (t * L') (t * K)) (fL (t * L) (t * K) * t) L := by
    have := (hfL (t * L) (t * K) (mul_pos ht hL) (mul_pos ht hK)).comp L
      ((hasDerivAt_id L).const_mul t)
    rw [mul_one] at this
    exact this
  have h2 : HasDerivAt (fun L' => f (t * L') (t * K)) (t * fL L K) L := by
    refine ((hfL L K hL hK).const_mul t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hL] with L' hL'
    exact hom t L' K ht hL' hK
  have := h1.unique h2
  rw [mul_comm] at this
  exact mul_left_cancel₀ ht.ne' this

/-- Feenstra, Problem 1.2(b), p. 29: `f_L(L/K, 1) = f_L(L, K)` (take `λ = 1/K` in
`problem_1_2_a`). -/
theorem problem_1_2_b {f fL : ℝ → ℝ → ℝ}
    (hom : ∀ t L K : ℝ, 0 < t → 0 < L → 0 < K → f (t * L) (t * K) = t * f L K)
    (hfL : ∀ L K : ℝ, 0 < L → 0 < K → HasDerivAt (fun L' => f L' K) (fL L K) L)
    {L K : ℝ} (hL : 0 < L) (hK : 0 < K) : fL (L / K) 1 = fL L K := by
  have := problem_1_2_a hom hfL (inv_pos.2 hK) hL hK
  rwa [inv_mul_eq_div, inv_mul_cancel₀ hK.ne'] at this

/-- Non-vacuity of Problem 1.2: `f(L, K) = √(LK)` is homogeneous of degree one with marginal
product `f_L = √K/(2√L)`. -/
theorem problem_1_2_instance :
    (∀ t L K : ℝ, 0 < t → 0 < L → 0 < K →
        Real.sqrt ((t * L) * (t * K)) = t * Real.sqrt (L * K)) ∧
      ∀ L K : ℝ, 0 < L → 0 < K →
        HasDerivAt (fun L' => Real.sqrt (L' * K)) (Real.sqrt K / (2 * Real.sqrt L)) L := by
  refine ⟨fun t L K ht _ _ => ?_, fun L K hL hK => (oneSector_wage_instance hK).1 L hL⟩
  rw [show (t * L) * (t * K) = t ^ 2 * (L * K) by ring, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le]

/-- Feenstra, Problem 1.3(a), p. 29, the Lagrangian first-order conditions: if the allocation
`x₀ = (L₁, K₁)` maximises `y₁ = f₁(L₁, K₁)` (locally) subject to `f₂(L - L₁, K - K₁) = y₂`, both
production functions are strictly differentiable and `f₂L > 0`, then there is a multiplier `μ`
with `f₁L = μ f₂L` and `f₁K = μ f₂K` (marginal products evaluated at the two industries' inputs). -/
theorem problem_1_3_a {f₁ f₂ : ℝ × ℝ → ℝ} {f₁' f₂' : ℝ × ℝ →L[ℝ] ℝ} {V x₀ : ℝ × ℝ}
    (hmax : IsLocalMaxOn f₁ {x | f₂ (V - x) = f₂ (V - x₀)} x₀)
    (hf₁ : HasStrictFDerivAt f₁ f₁' x₀) (hf₂ : HasStrictFDerivAt f₂ f₂' (V - x₀))
    (hf₂L : 0 < f₂' (1, 0)) :
    ∃ μ : ℝ, f₁' (1, 0) = μ * f₂' (1, 0) ∧ f₁' (0, 1) = μ * f₂' (0, 1) := by
  have hφ : HasStrictFDerivAt (𝕜 := ℝ) (fun x : ℝ × ℝ => f₂ (V - x))
      (f₂'.comp (-(ContinuousLinearMap.id ℝ (ℝ × ℝ)))) x₀ := by
    have h := (hasStrictFDerivAt_const (𝕜 := ℝ) V x₀).sub (hasStrictFDerivAt_id x₀)
    have := hf₂.comp x₀ h
    simpa using this
  obtain ⟨a, b, hab, hsum⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inr hmax) hφ hf₁
  have hv : ∀ v : ℝ × ℝ, b * f₁' v = a * f₂' v := by
    intro v
    have := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F v) hsum
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, zero_apply] at this
    linarith
  have hb : b ≠ 0 := by
    intro hb0
    have h1 := hv (1, 0)
    rw [hb0, zero_mul] at h1
    have ha : a = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact h
      · exact absurd h hf₂L.ne'
    exact hab (by rw [ha, hb0]; rfl)
  refine ⟨a / b, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, hv]
  · rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, hv]

/-- Non-vacuity of `problem_1_3_a`: with `f₁ = f₂ = L + K` every allocation on the constraint
maximises `y₁`. -/
theorem problem_1_3_a_instance (V x₀ : ℝ × ℝ) :
    IsLocalMaxOn (fun x : ℝ × ℝ => x.1 + x.2)
        {x | (fun x : ℝ × ℝ => x.1 + x.2) (V - x) = (fun x : ℝ × ℝ => x.1 + x.2) (V - x₀)} x₀ ∧
      HasStrictFDerivAt (fun x : ℝ × ℝ => x.1 + x.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ ∧
      (0 : ℝ) < (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
  refine ⟨?_, hasStrictFDerivAt_fst.add hasStrictFDerivAt_snd, by simp⟩
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_
  simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at hx
  linarith

/-- Feenstra, Problem 1.3(b), p. 29, the slope of the PPF: let the efficient allocation
`X(y₂) = (L₁, K₁)` of industry 1 be differentiable in `y₂`, keep `f₂(L - L₁, K - K₁) = y₂`, and
satisfy the first-order conditions `f₁L = μ f₂L`, `f₁K = μ f₂K` at `y₂`. Then `y₁ = f₁(X(y₂))`
has `dy₁/dy₂ = -μ = -f₁L/f₂L = -f₁K/f₂K`: the slope is minus the ratio of marginal products. -/
theorem problem_1_3_b {f₁ f₂ : ℝ × ℝ → ℝ} {f₁' f₂' : ℝ × ℝ →L[ℝ] ℝ} {V X' : ℝ × ℝ}
    {X : ℝ → ℝ × ℝ} {y₂ μ : ℝ} (hX : HasDerivAt X X' y₂)
    (hcon : ∀ᶠ s in 𝓝 y₂, f₂ (V - X s) = s)
    (hf₁ : HasFDerivAt f₁ f₁' (X y₂)) (hf₂ : HasFDerivAt f₂ f₂' (V - X y₂))
    (hL : f₁' (1, 0) = μ * f₂' (1, 0)) (hK : f₁' (0, 1) = μ * f₂' (0, 1))
    (hf₂L : f₂' (1, 0) ≠ 0) (hf₂K : f₂' (0, 1) ≠ 0) :
    HasDerivAt (fun s => f₁ (X s)) (-μ) y₂ ∧ -μ = -(f₁' (1, 0) / f₂' (1, 0)) ∧
      -μ = -(f₁' (0, 1) / f₂' (0, 1)) := by
  have hdec : ∀ (F : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ), F v = v.1 * F (1, 0) + v.2 * F (0, 1) := by
    intro F v
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc1 : HasDerivAt (fun s => f₂ (V - X s)) (f₂' (-X')) y₂ := by
    exact hf₂.comp_hasDerivAt y₂ ((hasDerivAt_const y₂ V).sub hX) |>.congr_deriv (by
      rw [zero_sub])
  have hc2 : HasDerivAt (fun s => f₂ (V - X s)) 1 y₂ :=
    (hasDerivAt_id y₂).congr_of_eventuallyEq hcon
  have hone : f₂' X' = -1 := by
    have := hc1.unique hc2
    rw [map_neg] at this
    linarith
  have hH : HasDerivAt (fun s => f₁ (X s)) (f₁' X') y₂ := hf₁.comp_hasDerivAt y₂ hX
  have hval : f₁' X' = -μ := by
    rw [hdec f₁', hL, hK]
    rw [hdec f₂'] at hone
    linear_combination μ * hone
  refine ⟨hval ▸ hH, ?_, ?_⟩
  · rw [hL, mul_div_assoc, div_self hf₂L, mul_one]
  · rw [hK, mul_div_assoc, div_self hf₂K, mul_one]

/-- Non-vacuity of `problem_1_3_b`: `f₁ = f₂ = L + K`, `V = (L, K)`, `X(s) = (L + K - s, 0)`,
`μ = 1`, so `y₁ = L + K - y₂` with slope `-1`. -/
theorem problem_1_3_b_instance (V : ℝ × ℝ) (y₂ : ℝ) :
    HasDerivAt (fun s : ℝ => ((V.1 + V.2 - s, 0) : ℝ × ℝ)) ((-1, 0) : ℝ × ℝ) y₂ ∧
      (∀ s : ℝ, (fun x : ℝ × ℝ => x.1 + x.2) (V - ((V.1 + V.2 - s, 0) : ℝ × ℝ)) = s) ∧
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) =
        1 * (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
  refine ⟨?_, fun s => by simp; ring, by simp⟩
  have h1 : HasDerivAt (fun s : ℝ => V.1 + V.2 - s) (-1) y₂ := by
    simpa using (hasDerivAt_id y₂).const_sub (V.1 + V.2)
  exact h1.prodMk (hasDerivAt_const y₂ (0 : ℝ))

/-- Feenstra, Problem 1.4, p. 29: the GDP function `G(p, L, K)`, the maximum of
`p₁f₁(L₁, K₁) + p₂f₂(L₂, K₂)` over allocations with `L₁ + L₂ = L`, `K₁ + K₂ = K` (all
nonnegative). -/
noncomputable def twoSectorGDPAlloc (f : Fin 2 → ℝ → ℝ → ℝ) (p : Fin 2 → ℝ) (L K : ℝ) : ℝ :=
  sSup {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
    g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁)}

/-- Membership of an allocation's GDP in the set defining `twoSectorGDPAlloc`, as a lower bound. -/
theorem twoSectorGDPAlloc_ge {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ : ℝ}
    (hbdd : BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
      g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁)})
    (h0 : 0 ≤ L₁) (h1 : L₁ ≤ L) (h2 : 0 ≤ K₁) (h3 : K₁ ≤ K) :
    p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁) ≤ twoSectorGDPAlloc f p L K :=
  le_csSup hbdd ⟨L₁, K₁, h0, h1, h2, h3, rfl⟩

/-- Feenstra, Problem 1.4(a), p. 29: `∂G/∂pᵢ = yᵢ`. If the feasible allocation `(L₁, K₁)` attains
`G` at `(p, L, K)`, then any partial derivative of `G` in `pᵢ` equals the output
`yᵢ = (f₁(L₁, K₁), f₂(L - L₁, K - K₁))ᵢ`. -/
theorem problem_1_4_a {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ d : ℝ} (i : Fin 2)
    (hbdd : ∀ q : Fin 2 → ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
      g = q 0 * f 0 L₁ K₁ + q 1 * f 1 (L - L₁) (K - K₁)})
    (h0 : 0 ≤ L₁) (h1 : L₁ ≤ L) (h2 : 0 ≤ K₁) (h3 : K₁ ≤ K)
    (hopt : twoSectorGDPAlloc f p L K = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁))
    (hd : HasDerivAt (fun t => twoSectorGDPAlloc f (Function.update p i t) L K) d (p i)) :
    d = ![f 0 L₁ K₁, f 1 (L - L₁) (K - K₁)] i := by
  set y : Fin 2 → ℝ := ![f 0 L₁ K₁, f 1 (L - L₁) (K - K₁)] with hy
  have hval : ∀ q : Fin 2 → ℝ, q 0 * f 0 L₁ K₁ + q 1 * f 1 (L - L₁) (K - K₁) = q ⬝ᵥ y := by
    intro q; rw [TwoByTwo.dot_two]; simp [hy]
  have hlin : HasDerivAt (fun t => Function.update p i t ⬝ᵥ y) (y i) (p i) := by
    have : (fun t => Function.update p i t ⬝ᵥ y) = fun t => p ⬝ᵥ y + (t - p i) * y i := by
      funext t; exact twoSector_update_dot p y i t
    rw [this]
    have := (((hasDerivAt_id (p i)).sub_const (p i)).mul_const (y i)).const_add (p ⬝ᵥ y)
    simpa using this
  have hmin : IsLocalMin (fun t => twoSectorGDPAlloc f (Function.update p i t) L K -
      Function.update p i t ⬝ᵥ y) (p i) := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.update_eq_self, hopt, hval, sub_self, sub_nonneg]
    rw [← hval]
    exact twoSectorGDPAlloc_ge (hbdd _) h0 h1 h2 h3
  have := hmin.hasDerivAt_eq_zero (hd.sub hlin)
  linarith

/-- Feenstra, Problem 1.4(b), p. 29, labour: at an optimal allocation with both industries using
labour (`0 < L₁ < L`), the shadow value of labour `∂G/∂L` equals the value of the marginal product
of labour in each industry, `p₂f₂L = p₁f₁L`; under competition this is the wage `w`. -/
theorem problem_1_4_b_labour {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ dL f₁L f₂L : ℝ}
    (hbdd : ∀ L' : ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
      g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L' - L₁) (K - K₁)})
    (h0 : 0 < L₁) (h1 : L₁ < L) (h2 : 0 ≤ K₁) (h3 : K₁ ≤ K)
    (hopt : twoSectorGDPAlloc f p L K = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁))
    (hd : HasDerivAt (fun L' => twoSectorGDPAlloc f p L' K) dL L)
    (hf₁ : HasDerivAt (fun t => f 0 t K₁) f₁L L₁)
    (hf₂ : HasDerivAt (fun t => f 1 t (K - K₁)) f₂L (L - L₁)) :
    dL = p 1 * f₂L ∧ dL = p 0 * f₁L := by
  constructor
  · -- move the extra labour into industry 2
    have hg : HasDerivAt (fun L' => p 0 * f 0 L₁ K₁ + p 1 * f 1 (L' - L₁) (K - K₁))
        (p 1 * f₂L) L := by
      have := (hf₂.comp L ((hasDerivAt_id L).sub_const L₁)).const_mul (p 1)
      simpa using this.const_add (p 0 * f 0 L₁ K₁)
    have hmin : IsLocalMin (fun L' => twoSectorGDPAlloc f p L' K -
        (p 0 * f 0 L₁ K₁ + p 1 * f 1 (L' - L₁) (K - K₁))) L := by
      filter_upwards [Ioi_mem_nhds h1] with L' hL'
      simp only [hopt, sub_self, sub_nonneg]
      exact twoSectorGDPAlloc_ge (hbdd L') h0.le hL'.le h2 h3
    have := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith
  · -- move the extra labour into industry 1
    have hg : HasDerivAt (fun L' => p 0 * f 0 (L₁ + (L' - L)) K₁ +
        p 1 * f 1 (L - L₁) (K - K₁)) (p 0 * f₁L) L := by
      have hin : HasDerivAt (fun L' : ℝ => L₁ + (L' - L)) 1 L := by
        simpa using ((hasDerivAt_id L).sub_const L).const_add L₁
      have hf₁' : HasDerivAt (fun t => f 0 t K₁) f₁L (L₁ + (L - L)) := by
        rwa [sub_self, add_zero]
      have h := hf₁'.comp L hin
      exact ((h.const_mul (p 0)).add_const (p 1 * f 1 (L - L₁) (K - K₁))).congr_deriv
        (by rw [mul_one])
    have hmin : IsLocalMin (fun L' => twoSectorGDPAlloc f p L' K -
        (p 0 * f 0 (L₁ + (L' - L)) K₁ + p 1 * f 1 (L - L₁) (K - K₁))) L := by
      filter_upwards [Ioi_mem_nhds (show L - L₁ < L by linarith)] with L' hL'
      simp only [Set.mem_Ioi] at hL'
      have hfeas := twoSectorGDPAlloc_ge (hbdd L') (L₁ := L₁ + (L' - L)) (K₁ := K₁)
        (by linarith) (by linarith) h2 h3
      have e : L' - (L₁ + (L' - L)) = L - L₁ := by ring
      rw [e] at hfeas
      simp only [sub_self, add_zero, hopt, sub_nonneg]
      exact hfeas
    have h0' := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith

/-- Feenstra, Problem 1.4(b), p. 29, capital: with `0 < K₁ < K` at the optimum, `∂G/∂K` equals
`p₂f₂K = p₁f₁K`, the rental `r`. -/
theorem problem_1_4_b_capital {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ dK f₁K f₂K : ℝ}
    (hbdd : ∀ K' : ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K' ∧
      g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K' - K₁)})
    (h0 : 0 ≤ L₁) (h1 : L₁ ≤ L) (h2 : 0 < K₁) (h3 : K₁ < K)
    (hopt : twoSectorGDPAlloc f p L K = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁))
    (hd : HasDerivAt (fun K' => twoSectorGDPAlloc f p L K') dK K)
    (hf₁ : HasDerivAt (fun t => f 0 L₁ t) f₁K K₁)
    (hf₂ : HasDerivAt (fun t => f 1 (L - L₁) t) f₂K (K - K₁)) :
    dK = p 1 * f₂K ∧ dK = p 0 * f₁K := by
  constructor
  · have hg : HasDerivAt (fun K' => p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K' - K₁))
        (p 1 * f₂K) K := by
      have := (hf₂.comp K ((hasDerivAt_id K).sub_const K₁)).const_mul (p 1)
      simpa using this.const_add (p 0 * f 0 L₁ K₁)
    have hmin : IsLocalMin (fun K' => twoSectorGDPAlloc f p L K' -
        (p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K' - K₁))) K := by
      filter_upwards [Ioi_mem_nhds h3] with K' hK'
      simp only [hopt, sub_self, sub_nonneg]
      exact twoSectorGDPAlloc_ge (hbdd K') h0 h1 h2.le hK'.le
    have := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith
  · have hg : HasDerivAt (fun K' => p 0 * f 0 L₁ (K₁ + (K' - K)) +
        p 1 * f 1 (L - L₁) (K - K₁)) (p 0 * f₁K) K := by
      have hin : HasDerivAt (fun K' : ℝ => K₁ + (K' - K)) 1 K := by
        simpa using ((hasDerivAt_id K).sub_const K).const_add K₁
      have hf₁' : HasDerivAt (fun t => f 0 L₁ t) f₁K (K₁ + (K - K)) := by
        rwa [sub_self, add_zero]
      have h := hf₁'.comp K hin
      exact ((h.const_mul (p 0)).add_const (p 1 * f 1 (L - L₁) (K - K₁))).congr_deriv
        (by rw [mul_one])
    have hmin : IsLocalMin (fun K' => twoSectorGDPAlloc f p L K' -
        (p 0 * f 0 L₁ (K₁ + (K' - K)) + p 1 * f 1 (L - L₁) (K - K₁))) K := by
      filter_upwards [Ioi_mem_nhds (show K - K₁ < K by linarith)] with K' hK'
      simp only [Set.mem_Ioi] at hK'
      have hfeas := twoSectorGDPAlloc_ge (hbdd K') (L₁ := L₁) (K₁ := K₁ + (K' - K))
        h0 h1 (by linarith) (by linarith)
      have e : K' - (K₁ + (K' - K)) = K - K₁ := by ring
      rw [e] at hfeas
      simp only [sub_self, add_zero, hopt, sub_nonneg]
      exact hfeas
    have h0' := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith

/-- Non-vacuity of `problem_1_4_a`: with `f₁(L, K) = L`, `f₂(L, K) = K`, `L = K = 1` and
`p = (1, 1)`, the allocation `(L₁, K₁) = (1, 0)` is optimal, `G(p, 1, 1) = p₁ + p₂` for `p ≥ 0`,
and `∂G/∂p₁ = 1 = y₁`. -/
theorem problem_1_4_a_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L _ => L, fun _ K => K]
    (∀ q : Fin 2 → ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ 1 ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = q 0 * f 0 L₁ K₁ + q 1 * f 1 (1 - L₁) (1 - K₁)}) ∧
      twoSectorGDPAlloc f ![1, 1] 1 1 = (![1, 1] : Fin 2 → ℝ) 0 * f 0 1 0 +
        (![1, 1] : Fin 2 → ℝ) 1 * f 1 (1 - 1) (1 - 0) ∧
      HasDerivAt (fun t => twoSectorGDPAlloc f (Function.update ![1, 1] 0 t) 1 1) 1
        ((![1, 1] : Fin 2 → ℝ) 0) := by
  intro f
  have hset : ∀ q : Fin 2 → ℝ, {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ 1 ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = q 0 * f 0 L₁ K₁ + q 1 * f 1 (1 - L₁) (1 - K₁)} =
      {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ 1 ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
        g = q 0 * L₁ + q 1 * (1 - K₁)} := fun q => by simp [f]
  have hG : ∀ q : Fin 2 → ℝ, 0 ≤ q 0 → 0 ≤ q 1 → twoSectorGDPAlloc f q 1 1 = q 0 + q 1 := by
    intro q hq0 hq1
    rw [twoSectorGDPAlloc, hset]
    apply IsGreatest.csSup_eq
    refine ⟨⟨1, 0, by norm_num, le_rfl, le_rfl, by norm_num, by ring⟩, ?_⟩
    rintro _ ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
    nlinarith
  refine ⟨fun q => ?_, ?_, ?_⟩
  · rw [hset]
    refine ⟨|q 0| + |q 1|, ?_⟩
    rintro _ ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
    have e1 : q 0 * L₁ ≤ |q 0| := by
      calc q 0 * L₁ ≤ |q 0 * L₁| := le_abs_self _
        _ = |q 0| * L₁ := by rw [abs_mul, abs_of_nonneg a0]
        _ ≤ |q 0| * 1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
        _ = |q 0| := mul_one _
    have e2 : q 1 * (1 - K₁) ≤ |q 1| := by
      calc q 1 * (1 - K₁) ≤ |q 1 * (1 - K₁)| := le_abs_self _
        _ = |q 1| * (1 - K₁) := by rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - K₁ by linarith)]
        _ ≤ |q 1| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |q 1| := mul_one _
    linarith
  · rw [hG _ (by norm_num) (by norm_num)]
    simp [f]
  · have h : HasDerivAt (fun t : ℝ => t + 1) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)
    simp only [Matrix.cons_val_zero]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [hG _ (by simpa using ht.le) (by simp)]
    simp

/-- Non-vacuity of `problem_1_4_b_labour`: with `f₁ = f₂ = L + K`, `p = (1, 1)` and `K = 1`,
`G(p, L, 1) = L + 1` for `L ≥ 0`, every allocation is optimal (here `(L₁, K₁) = (1/2, 1/2)` at
`L = 1`), and `∂G/∂L = 1 = p₂f₂L = p₁f₁L`. -/
theorem problem_1_4_b_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L K => L + K, fun L K => L + K]
    (∀ L' : ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = (![1, 1] : Fin 2 → ℝ) 0 * f 0 L₁ K₁ + (![1, 1] : Fin 2 → ℝ) 1 * f 1 (L' - L₁) (1 - K₁)}) ∧
      twoSectorGDPAlloc f ![1, 1] 1 1 = (![1, 1] : Fin 2 → ℝ) 0 * f 0 (1 / 2) (1 / 2) +
        (![1, 1] : Fin 2 → ℝ) 1 * f 1 (1 - 1 / 2) (1 - 1 / 2) ∧
      HasDerivAt (fun L' => twoSectorGDPAlloc f ![1, 1] L' 1) 1 1 := by
  intro f
  have hset : ∀ L' : ℝ, {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = (![1, 1] : Fin 2 → ℝ) 0 * f 0 L₁ K₁ + (![1, 1] : Fin 2 → ℝ) 1 * f 1 (L' - L₁) (1 - K₁)} =
      {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧ g = L' + 1} := fun L' => by
    ext g
    simp only [Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
      exact ⟨L₁, K₁, a0, a1, b0, b1, by simp; ring⟩
    · rintro ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
      exact ⟨L₁, K₁, a0, a1, b0, b1, by simp; ring⟩
  have hG : ∀ L' : ℝ, 0 ≤ L' → twoSectorGDPAlloc f ![1, 1] L' 1 = L' + 1 := by
    intro L' hL'
    rw [twoSectorGDPAlloc, hset]
    apply IsGreatest.csSup_eq
    refine ⟨⟨0, 0, le_rfl, hL', le_rfl, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨L₁, K₁, -, -, -, -, rfl⟩
    exact le_rfl
  refine ⟨fun L' => ?_, ?_, ?_⟩
  · rw [hset]
    refine ⟨L' + 1, ?_⟩
    rintro _ ⟨L₁, K₁, -, -, -, -, rfl⟩
    exact le_rfl
  · rw [hG 1 (by norm_num)]
    simp [f]
    norm_num
  · have h : HasDerivAt (fun L' : ℝ => L' + 1) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with L' hL'
    exact hG L' hL'.le

/-- Feenstra, Problem 1.4(c), p. 30: for a GDP function `G(p, V)` (prices `p`, endowments `V`)
that is `C²` at `x`, the cross partials agree: `∂²G/∂pᵢ∂V_ℓ = ∂²G/∂V_ℓ∂pᵢ` (in Fréchet form,
differentiating the `pᵢ`-partial in the `V_ℓ` direction equals differentiating the `V_ℓ`-partial
in the `pᵢ` direction). -/
theorem problem_1_4_c {G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) (i l : Fin 2) :
    fderiv ℝ (fun z => fderiv ℝ G z (Pi.single i 1, 0)) x (0, Pi.single l 1) =
      fderiv ℝ (fun z => fderiv ℝ G z (0, Pi.single l 1)) x (Pi.single i 1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ v h, fderiv ℝ (fun z => fderiv ℝ G z v) x h = fderiv ℝ (fderiv ℝ G) x h v := by
    intro v h
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    rw [this.fderiv]
    simp
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  rw [key, key]
  exact hsymm _ _

/-- Feenstra, Problem 1.4(c), p. 30, interpretation: if `yᵢ(p, V) = ∂G/∂pᵢ` (Problem 1.4(a)) and
`w_ℓ(p, V) = ∂G/∂V_ℓ` (Problem 1.4(b)) near `x`, then `∂yᵢ/∂V_ℓ = ∂w_ℓ/∂pᵢ`: the Rybczynski
derivative (output response to an endowment) equals the Stolper–Samuelson derivative (factor
price response to a product price). -/
theorem problem_1_4_c_reciprocity {G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    {y w : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) (i l : Fin 2)
    (hy : ∀ᶠ z in 𝓝 x, fderiv ℝ G z (Pi.single i 1, 0) = y z)
    (hw : ∀ᶠ z in 𝓝 x, fderiv ℝ G z (0, Pi.single l 1) = w z) :
    fderiv ℝ y x (0, Pi.single l 1) = fderiv ℝ w x (Pi.single i 1, 0) := by
  have h := problem_1_4_c hG i l
  rw [Filter.EventuallyEq.fderiv_eq hy, Filter.EventuallyEq.fderiv_eq hw] at h
  exact h

/-- Non-vacuity of Problem 1.4(c): `G(p, V) = p₁V₁` (a one-factor, linear economy) is `C²`. -/
theorem problem_1_4_c_instance (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ContDiffAt ℝ 2 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.1 0 * z.2 0) x := by
  have h1 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.1 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd
  exact (h1.mul h2).contDiffAt

end Feenstra.TwoSectorModels
