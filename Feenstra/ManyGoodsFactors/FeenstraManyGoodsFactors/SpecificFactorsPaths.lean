/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraManyGoodsFactors.SpecificFactors
import FeenstraTwoSectorModels.SolutionPaths
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The specific-factors model solved from its equilibrium conditions

The comparative statics (3.13)–(3.14′) and the effects of `K₁` and `L` (Feenstra, Chapter 3,
pp. 73–75) are stated in `SpecificFactors` for given numbers `dL₁, dw` that satisfy the totally
differentiated equilibrium conditions. Here the equilibrium itself is the hypothesis, and the
differentials are derivatives that are proved to exist.

* **Model.** Each sector has a constant-returns technology with positive marginal products and
  diminishing marginal product of labour (`SpecificFactorsTech`, `specificFactorsIsModel`); an
  equilibrium has `w = p₁ f₁L(L₁, K₁) = p₂ f₂L(L - L₁, K₂)` (3.12) and zero profits
  (`specificFactorsEquilibrium`). The rental is then the marginal value product of the specific
  capital (`specificFactors_rental_eq`).
* **Solution.** The equilibrium is unique (`specificFactors_unique`), exists for all data near those
  of a given equilibrium (`specificFactors_path_exists`), and every path of equilibria is
  differentiable wherever the prices and endowments are and `f₁LL, f₂LL < 0`
  (`specificFactors_path_hasDerivAt`, with the totally differentiated conditions as conclusion).
  Continuity of the path is not assumed.
* **Comparative statics**: `equation_3_13_solved`, `specificFactors_labour_noNaturalEnemy_solved`,
  `equation_3_14_solved`, `equation_3_14_prime_solved` (with `_exists`),
  `specificFactors_increase_K1_solved`, `specificFactors_footnote_8_solved`,
  `specificFactors_increase_L_solved`.
* The condition `fᵢLL < 0` at the equilibrium is needed: strictly diminishing marginal products
  alone do not make the solution differentiable (`specificFactors_solved_needs_secondOrder`).
* Instance: `f(L, K) = √L √K` in both sectors (`specificFactors_solved_instance`).
-/

namespace Feenstra.ManyGoodsFactors

open Set Filter Topology Feenstra.TwoSectorModels

/-- The two production functions of the specific-factors model with their marginal products, as
functions of `(Lᵢ, Kᵢ)`. -/
structure SpecificFactorsTech where
  f₁ : ℝ × ℝ → ℝ
  f₁L : ℝ × ℝ → ℝ
  f₁K : ℝ × ℝ → ℝ
  f₂ : ℝ × ℝ → ℝ
  f₂L : ℝ × ℝ → ℝ
  f₂K : ℝ × ℝ → ℝ

/-- A constant-returns technology on positive inputs: `f` has gradient `(fL, fK)`, both positive, is
homogeneous of degree one, and `fL` is continuous and strictly decreasing in labour. -/
def specificFactorsIsTech (f fL fK : ℝ × ℝ → ℝ) : Prop :=
  (∀ l k, 0 < l → 0 < k → HasFDerivAt f (fL (l, k) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    fK (l, k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (l, k)) ∧
  (∀ l k, 0 < l → 0 < k → 0 < fL (l, k) ∧ 0 < fK (l, k)) ∧
  (∀ t l k, 0 < t → 0 < l → 0 < k → f (t * l, t * k) = t * f (l, k)) ∧
  (∀ k, 0 < k → StrictAntiOn (fun l => fL (l, k)) (Ioi 0)) ∧
  ∀ l k, 0 < l → 0 < k → ContinuousAt fL (l, k)

/-- Both sectors have a constant-returns technology with diminishing marginal product of labour. -/
def specificFactorsIsModel (T : SpecificFactorsTech) : Prop :=
  specificFactorsIsTech T.f₁ T.f₁L T.f₁K ∧ specificFactorsIsTech T.f₂ T.f₂L T.f₂K

/-- Feenstra, pp. 71–73: an equilibrium of the specific-factors model at prices `p₁, p₂`, capital
stocks `K₁, K₂` and labour `L`. Labour is employed in both sectors, the wage is its marginal value
product in each (3.12), and each specific factor receives the rest of the sector's revenue. -/
def specificFactorsEquilibrium (T : SpecificFactorsTech) (p₁ p₂ K₁ K₂ L L₁ w r₁ r₂ : ℝ) : Prop :=
  0 < L₁ ∧ L₁ < L ∧ w = p₁ * T.f₁L (L₁, K₁) ∧ w = p₂ * T.f₂L (L - L₁, K₂) ∧
    p₁ * T.f₁ (L₁, K₁) = w * L₁ + r₁ * K₁ ∧ p₂ * T.f₂ (L - L₁, K₂) = w * (L - L₁) + r₂ * K₂

/-! ### Consequences of constant returns -/

/-- Chain rule for a function of two inputs along a path of inputs. -/
theorem specificFactors_chain {g : ℝ × ℝ → ℝ} {x y : ℝ → ℝ} {a b x' y' t : ℝ}
    (hg : HasFDerivAt g (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x t, y t)) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => g (x s, y s)) (a * x' + b * y') t := by
  have hxy : HasDerivAt (fun s => (x s, y s)) (x', y') t := hx.prodMk hy
  exact (HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s => (x s, y s)) t hg hxy).congr_deriv
    (by simp)

/-- Euler's theorem: `f = L f_L + K f_K`. -/
theorem specificFactors_euler {f fL fK : ℝ × ℝ → ℝ} (h : specificFactorsIsTech f fL fK) {l k : ℝ}
    (hl : 0 < l) (hk : 0 < k) : f (l, k) = l * fL (l, k) + k * fK (l, k) := by
  have hm : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t * c) c 1 := fun c => by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const c
  have h1 : HasDerivAt (fun t : ℝ => f (t * l, t * k)) (fL (l, k) * l + fK (l, k) * k) 1 :=
    specificFactors_chain (by simpa using h.1 l k hl hk) (hm l) (hm k)
  have h2 : HasDerivAt (fun t : ℝ => f (t * l, t * k)) (f (l, k)) 1 := by
    refine (hm (f (l, k))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact h.2.2.1 t l k ht hl hk
  linarith [h2.unique h1]

/-- The marginal product of labour is homogeneous of degree zero. -/
theorem specificFactors_marginal_homogeneous {f fL fK : ℝ × ℝ → ℝ}
    (h : specificFactorsIsTech f fL fK) {t l k : ℝ} (ht : 0 < t) (hl : 0 < l) (hk : 0 < k) :
    fL (t * l, t * k) = fL (l, k) := by
  have hm : HasDerivAt (fun x : ℝ => t * x) t l := by
    simpa using (hasDerivAt_id l).const_mul t
  have h1 : HasDerivAt (fun x : ℝ => f (t * x, t * k))
      (fL (t * l, t * k) * t + fK (t * l, t * k) * 0) l :=
    specificFactors_chain (x := fun x => t * x) (y := fun _ => t * k)
      (h.1 (t * l) (t * k) (mul_pos ht hl) (mul_pos ht hk)) hm (hasDerivAt_const l (t * k))
  have h2 : HasDerivAt (fun x : ℝ => t * f (x, k)) (t * (fL (l, k) * 1 + fK (l, k) * 0)) l :=
    (specificFactors_chain (x := fun x => x) (y := fun _ => k) (h.1 l k hl hk) (hasDerivAt_id l)
      (hasDerivAt_const l k)).const_mul t
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hl] with x hx
    exact h.2.2.1 t x k ht hx hk))
  exact mul_right_cancel₀ ht.ne' (by linarith)

/-- Feenstra, footnote 7, p. 75: under constant returns `L f_LL + K f_LK = 0`, so `f_LL < 0` gives
`f_LK > 0`. -/
theorem specificFactors_cross_eq {f fL fK : ℝ × ℝ → ℝ} (h : specificFactorsIsTech f fL fK)
    {l k a b : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hD : HasFDerivAt fL (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (l, k)) : l * a + k * b = 0 := by
  have hm : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t * c) c 1 := fun c => by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const c
  have h1 : HasDerivAt (fun t : ℝ => fL (t * l, t * k)) (a * l + b * k) 1 :=
    specificFactors_chain (by simpa using hD) (hm l) (hm k)
  have h2 : HasDerivAt (fun t : ℝ => fL (t * l, t * k)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (fL (l, k))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact specificFactors_marginal_homogeneous h ht hl hk
  linarith [h1.unique h2]

/-- Feenstra, p. 73: in equilibrium each rental is the marginal value product of the specific
capital, `rᵢ = pᵢ fᵢK`, and `w, r₁, r₂` are positive. -/
theorem specificFactors_rental_eq {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ K₁ K₂ L L₁ w r₁ r₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h : specificFactorsEquilibrium T p₁ p₂ K₁ K₂ L L₁ w r₁ r₂) :
    r₁ = p₁ * T.f₁K (L₁, K₁) ∧ r₂ = p₂ * T.f₂K (L - L₁, K₂) ∧ 0 < w ∧ 0 < r₁ ∧ 0 < r₂ := by
  obtain ⟨hl, hl', hw1, hw2, hz1, hz2⟩ := h
  have hl2 : 0 < L - L₁ := by linarith
  have e1 := specificFactors_euler hT.1 hl hK₁
  have e2 := specificFactors_euler hT.2 hl2 hK₂
  have h1 : r₁ = p₁ * T.f₁K (L₁, K₁) := by
    refine mul_right_cancel₀ hK₁.ne' ?_
    rw [e1, hw1] at hz1
    linear_combination -hz1
  have h2 : r₂ = p₂ * T.f₂K (L - L₁, K₂) := by
    refine mul_right_cancel₀ hK₂.ne' ?_
    rw [e2, hw2] at hz2
    linear_combination -hz2
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hw1]; exact mul_pos hp₁ (hT.1.2.1 _ _ hl hK₁).1
  · rw [h1]; exact mul_pos hp₁ (hT.1.2.1 _ _ hl hK₁).2
  · rw [h2]; exact mul_pos hp₂ (hT.2.2.1 _ _ hl2 hK₂).2

/-! ### Uniqueness and existence -/

/-- The gap `p₁ f₁L(ℓ, K₁) - p₂ f₂L(L - ℓ, K₂)` between the marginal value products of labour is
strictly decreasing in sector 1's employment `ℓ ∈ (0, L)`. -/
theorem specificFactors_gap_strictAntiOn {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ K₁ K₂ L : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    StrictAntiOn (fun l => p₁ * T.f₁L (l, K₁) - p₂ * T.f₂L (L - l, K₂)) (Ioo 0 L) := by
  intro x hx y hy hxy
  have h1 := hT.1.2.2.2.1 K₁ hK₁ (show x ∈ Ioi 0 from hx.1) (show y ∈ Ioi 0 from hy.1) hxy
  have h2 := hT.2.2.2.2.1 K₂ hK₂ (show L - y ∈ Ioi 0 from sub_pos.2 hy.2)
    (show L - x ∈ Ioi 0 from sub_pos.2 hx.2) (by linarith)
  have h3 := mul_lt_mul_of_pos_left h1 hp₁
  have h4 := mul_lt_mul_of_pos_left h2 hp₂
  dsimp only
  linarith

/-- Feenstra, pp. 72–73: the equilibrium is unique at given prices and endowments. -/
theorem specificFactors_unique {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ K₁ K₂ L L₁ w r₁ r₂ L₁' w' r₁' r₂' : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (h : specificFactorsEquilibrium T p₁ p₂ K₁ K₂ L L₁ w r₁ r₂)
    (h' : specificFactorsEquilibrium T p₁ p₂ K₁ K₂ L L₁' w' r₁' r₂') :
    L₁ = L₁' ∧ w = w' ∧ r₁ = r₁' ∧ r₂ = r₂' := by
  have hL : L₁ = L₁' := by
    refine (specificFactors_gap_strictAntiOn hT hp₁ hp₂ hK₁ hK₂).injOn ⟨h.1, h.2.1⟩
      ⟨h'.1, h'.2.1⟩ ?_
    rw [← h.2.2.1, ← h.2.2.2.1, ← h'.2.2.1, ← h'.2.2.2.1, sub_self, sub_self]
  subst hL
  obtain ⟨e1, e2, -⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h
  obtain ⟨e1', e2', -⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h'
  exact ⟨rfl, h.2.2.1.trans h'.2.2.1.symm, e1.trans e1'.symm, e2.trans e2'.symm⟩

/-- Local existence with control: if `ℓ₀` clears the labour market at `t` and the prices and
endowments are continuous at `t`, then for every `ε > 0` and all `s` near `t` some `ℓ` within `ε` of
`ℓ₀` clears it at `s` (intermediate value theorem). -/
theorem specificFactors_local_exists {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ K₁ K₂ L : ℝ → ℝ} {t l₀ ε : ℝ} (hp₁ : 0 < p₁ t) (hp₂ : 0 < p₂ t) (hK₁ : 0 < K₁ t)
    (hK₂ : 0 < K₂ t) (cp₁ : ContinuousAt p₁ t) (cp₂ : ContinuousAt p₂ t) (cK₁ : ContinuousAt K₁ t)
    (cK₂ : ContinuousAt K₂ t) (cL : ContinuousAt L t) (h0 : 0 < l₀) (h1 : l₀ < L t)
    (hz : p₁ t * T.f₁L (l₀, K₁ t) = p₂ t * T.f₂L (L t - l₀, K₂ t)) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∃ l, |l - l₀| < ε ∧ 0 < l ∧ l < L s ∧
      p₁ s * T.f₁L (l, K₁ s) = p₂ s * T.f₂L (L s - l, K₂ s) := by
  obtain ⟨e, he0, he⟩ := exists_between (lt_min hε (lt_min h0 (sub_pos.2 h1)))
  have heε : e < ε := he.trans_le (min_le_left _ _)
  have he1 : e < l₀ := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he2 : e < L t - l₀ := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set F : ℝ → ℝ → ℝ := fun s l => p₁ s * T.f₁L (l, K₁ s) - p₂ s * T.f₂L (L s - l, K₂ s) with hF
  have hanti := specificFactors_gap_strictAntiOn (L := L t) hT hp₁ hp₂ hK₁ hK₂
  have hF0 : F t l₀ = 0 := sub_eq_zero.2 hz
  have hlo : 0 < F t (l₀ - e) := by
    rw [← hF0]; exact hanti ⟨by linarith, by linarith⟩ ⟨h0, h1⟩ (by linarith)
  have hhi : F t (l₀ + e) < 0 := by
    rw [← hF0]; exact hanti ⟨h0, h1⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcs : ∀ l, 0 < l → l < L t → ContinuousAt (fun s => F s l) t := by
    intro l hl hl'
    have c1 : ContinuousAt (fun s => T.f₁L (l, K₁ s)) t :=
      ContinuousAt.comp (f := fun s => (l, K₁ s)) (g := T.f₁L) (hT.1.2.2.2.2 l (K₁ t) hl hK₁)
        (ContinuousAt.prodMk continuousAt_const cK₁)
    have c2 : ContinuousAt (fun s => T.f₂L (L s - l, K₂ s)) t :=
      ContinuousAt.comp (f := fun s => (L s - l, K₂ s)) (g := T.f₂L)
        (hT.2.2.2.2.2 (L t - l) (K₂ t) (sub_pos.2 hl') hK₂)
        (ContinuousAt.prodMk (cL.sub continuousAt_const) cK₂)
    exact (cp₁.mul c1).sub (cp₂.mul c2)
  filter_upwards [(hcs (l₀ - e) (by linarith) (by linarith)).eventually (lt_mem_nhds hlo),
    (hcs (l₀ + e) (by linarith) (by linarith)).eventually (gt_mem_nhds hhi),
    cK₁.eventually (lt_mem_nhds hK₁), cK₂.eventually (lt_mem_nhds hK₂),
    cL.eventually (lt_mem_nhds (show l₀ + e < L t by linarith))] with s h2 h3 h4 h5 h6
  have hcont : ContinuousOn (F s) (Icc (l₀ - e) (l₀ + e)) := by
    intro l hl
    have hl0 : 0 < l := by linarith [hl.1]
    have hl1 : 0 < L s - l := by linarith [hl.2]
    have c1 : ContinuousAt (fun l => T.f₁L (l, K₁ s)) l :=
      ContinuousAt.comp (f := fun l => (l, K₁ s)) (g := T.f₁L) (hT.1.2.2.2.2 l (K₁ s) hl0 h4)
        (by fun_prop)
    have c2 : ContinuousAt (fun l => T.f₂L (L s - l, K₂ s)) l :=
      ContinuousAt.comp (f := fun l => (L s - l, K₂ s)) (g := T.f₂L)
        (hT.2.2.2.2.2 (L s - l) (K₂ s) hl1 h5) (by fun_prop)
    exact ((continuousAt_const.mul c1).sub (continuousAt_const.mul c2)).continuousWithinAt
  obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc' (by linarith) hcont ⟨h3.le, h2.le⟩
  exact ⟨l, (abs_le.2 ⟨by linarith [hl.1], by linarith [hl.2]⟩).trans_lt heε, by linarith [hl.1],
    by linarith [hl.2], sub_eq_zero.1 hl'⟩

/-- Feenstra, pp. 72–73, existence: from an equilibrium at `t`, with prices and endowments positive
and continuous at `t`, a path of equilibria passes through it for all `s` near `t`. -/
theorem specificFactors_path_exists {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ K₁ K₂ L : ℝ → ℝ} {t l₀ w₀ r₁₀ r₂₀ : ℝ} (hp₁ : 0 < p₁ t) (hp₂ : 0 < p₂ t)
    (hK₁ : 0 < K₁ t) (hK₂ : 0 < K₂ t) (cp₁ : ContinuousAt p₁ t) (cp₂ : ContinuousAt p₂ t)
    (cK₁ : ContinuousAt K₁ t) (cK₂ : ContinuousAt K₂ t) (cL : ContinuousAt L t)
    (h0 : specificFactorsEquilibrium T (p₁ t) (p₂ t) (K₁ t) (K₂ t) (L t) l₀ w₀ r₁₀ r₂₀) :
    ∃ L₁ w r₁ r₂ : ℝ → ℝ, L₁ t = l₀ ∧ w t = w₀ ∧ r₁ t = r₁₀ ∧ r₂ t = r₂₀ ∧
      ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) (p₂ s) (K₁ s) (K₂ s) (L s) (L₁ s) (w s)
        (r₁ s) (r₂ s) := by
  have hloc := specificFactors_local_exists hT hp₁ hp₂ hK₁ hK₂ cp₁ cp₂ cK₁ cK₂ cL h0.1 h0.2.1
    (h0.2.2.1.symm.trans h0.2.2.2.1) one_pos
  have hex : ∀ s, ∃ q : ℝ × ℝ × ℝ × ℝ,
      (∃ q' : ℝ × ℝ × ℝ × ℝ, specificFactorsEquilibrium T (p₁ s) (p₂ s) (K₁ s) (K₂ s) (L s) q'.1
        q'.2.1 q'.2.2.1 q'.2.2.2) →
      specificFactorsEquilibrium T (p₁ s) (p₂ s) (K₁ s) (K₂ s) (L s) q.1 q.2.1 q.2.2.1
        q.2.2.2 := by
    intro s
    by_cases h : ∃ q' : ℝ × ℝ × ℝ × ℝ, specificFactorsEquilibrium T (p₁ s) (p₂ s) (K₁ s) (K₂ s)
        (L s) q'.1 q'.2.1 q'.2.2.1 q'.2.2.2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hex
  obtain ⟨e1, e2, e3, e4⟩ := specificFactors_unique hT hp₁ hp₂ hK₁ hK₂
    (hq t ⟨(l₀, w₀, r₁₀, r₂₀), h0⟩) h0
  refine ⟨fun s => (q s).1, fun s => (q s).2.1, fun s => (q s).2.2.1, fun s => (q s).2.2.2,
    e1, e2, e3, e4, ?_⟩
  filter_upwards [hloc, cK₁.eventually (lt_mem_nhds hK₁), cK₂.eventually (lt_mem_nhds hK₂)]
    with s hs h1 h2
  obtain ⟨l, -, hl0, hl1, hlz⟩ := hs
  refine hq s ⟨(l, p₁ s * T.f₁L (l, K₁ s),
    (p₁ s * T.f₁ (l, K₁ s) - p₁ s * T.f₁L (l, K₁ s) * l) / K₁ s,
    (p₂ s * T.f₂ (L s - l, K₂ s) - p₁ s * T.f₁L (l, K₁ s) * (L s - l)) / K₂ s),
    hl0, hl1, rfl, hlz, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-! ### Differentiability of the equilibrium -/

/-- Feenstra, (3.12) totally differentiated, pp. 73–75, **solved**. Let `(L₁, w, r₁, r₂)(s)` be
equilibria for `s` near `t`, at positive prices and endowments differentiable at `t`, and let the
marginal products of labour be differentiable at the equilibrium inputs with own derivatives
`f₁LL = a₁ < 0` and `f₂LL = a₂ < 0`. Then `L₁, w, r₁, r₂` are differentiable at `t`, and their
derivatives satisfy the totally differentiated conditions (first two equations, with
`dL₂ = dL - dL₁`) and `Kᵢ rᵢ′ = pᵢ′ fᵢ - w′ Lᵢ`. Neither continuity nor differentiability of the
path is assumed. -/
theorem specificFactors_path_hasDerivAt {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ K₁ K₂ L L₁ w r₁ r₂ : ℝ → ℝ} {t p₁' p₂' K₁' K₂' L' a₁ b₁ a₂ b₂ : ℝ} (hp₁ : 0 < p₁ t)
    (hp₂ : 0 < p₂ t) (hK₁ : 0 < K₁ t) (hK₂ : 0 < K₂ t) (dp₁ : HasDerivAt p₁ p₁' t)
    (dp₂ : HasDerivAt p₂ p₂' t) (dK₁ : HasDerivAt K₁ K₁' t) (dK₂ : HasDerivAt K₂ K₂' t)
    (dL : HasDerivAt L L' t)
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) (p₂ s) (K₁ s) (K₂ s) (L s) (L₁ s)
      (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁ t))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L t - L₁ t, K₂ t)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ L₁' w' r₁' r₂' : ℝ, HasDerivAt L₁ L₁' t ∧ HasDerivAt w w' t ∧ HasDerivAt r₁ r₁' t ∧
      HasDerivAt r₂ r₂' t ∧
      w' = p₁' * T.f₁L (L₁ t, K₁ t) + p₁ t * (a₁ * L₁' + b₁ * K₁') ∧
      w' = p₂' * T.f₂L (L t - L₁ t, K₂ t) + p₂ t * (a₂ * (L' - L₁') + b₂ * K₂') ∧
      K₁ t * r₁' = p₁' * T.f₁ (L₁ t, K₁ t) - w' * L₁ t ∧
      K₂ t * r₂' = p₂' * T.f₂ (L t - L₁ t, K₂ t) - w' * (L t - L₁ t) ∧
      HasDerivAt (fun s => T.f₁ (L₁ s, K₁ s))
        (T.f₁L (L₁ t, K₁ t) * L₁' + T.f₁K (L₁ t, K₁ t) * K₁') t ∧
      HasDerivAt (fun s => T.f₂ (L s - L₁ s, K₂ s))
        (T.f₂L (L t - L₁ t, K₂ t) * (L' - L₁') + T.f₂K (L t - L₁ t, K₂ t) * K₂') t := by
  have h0 := heq.self_of_nhds
  have hl2 : 0 < L t - L₁ t := sub_pos.2 h0.2.1
  -- continuity, from local existence and uniqueness
  have hcont : ContinuousAt L₁ t := by
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    filter_upwards [heq, specificFactors_local_exists hT hp₁ hp₂ hK₁ hK₂ dp₁.continuousAt
      dp₂.continuousAt dK₁.continuousAt dK₂.continuousAt dL.continuousAt h0.1 h0.2.1
      (h0.2.2.1.symm.trans h0.2.2.2.1) hε, dp₁.continuousAt.eventually (lt_mem_nhds hp₁),
      dp₂.continuousAt.eventually (lt_mem_nhds hp₂), dK₁.continuousAt.eventually (lt_mem_nhds hK₁),
      dK₂.continuousAt.eventually (lt_mem_nhds hK₂)] with s hs hex g1 g2 g3 g4
    obtain ⟨l, hl, hl0, hl1, hlz⟩ := hex
    have : L₁ s = l := by
      refine (specificFactors_gap_strictAntiOn (L := L s) hT g1 g2 g3 g4).injOn ⟨hs.1, hs.2.1⟩
        ⟨hl0, hl1⟩ ?_
      rw [← hs.2.2.1, ← hs.2.2.2.1, hlz, sub_self, sub_self]
    rw [this, Real.dist_eq]
    exact hl
  -- the labour market equation is differentiable, with negative derivative in `L₁`
  have dF₁ : DifferentiableAt ℝ (fun v : ℝ × ℝ => T.f₁L (v.2, K₁ v.1)) (t, L₁ t) := by
    have hin : DifferentiableAt ℝ (fun v : ℝ × ℝ => (v.2, K₁ v.1)) (t, L₁ t) :=
      differentiableAt_snd.prodMk
        (DifferentiableAt.comp (g := K₁) (t, L₁ t) dK₁.differentiableAt differentiableAt_fst)
    exact DifferentiableAt.comp (g := T.f₁L) (t, L₁ t) h₁.differentiableAt hin
  have dF₂ : DifferentiableAt ℝ (fun v : ℝ × ℝ => T.f₂L (L v.1 - v.2, K₂ v.1)) (t, L₁ t) := by
    have hin : DifferentiableAt ℝ (fun v : ℝ × ℝ => (L v.1 - v.2, K₂ v.1)) (t, L₁ t) :=
      ((DifferentiableAt.comp (g := L) (t, L₁ t) dL.differentiableAt
        differentiableAt_fst).sub differentiableAt_snd).prodMk
        (DifferentiableAt.comp (g := K₂) (t, L₁ t) dK₂.differentiableAt differentiableAt_fst)
    exact DifferentiableAt.comp (g := T.f₂L) (t, L₁ t) h₂.differentiableAt hin
  have dF : DifferentiableAt ℝ (fun v : ℝ × ℝ => p₁ v.1 * T.f₁L (v.2, K₁ v.1) -
      p₂ v.1 * T.f₂L (L v.1 - v.2, K₂ v.1)) (t, L₁ t) :=
    ((DifferentiableAt.comp (g := p₁) (t, L₁ t) dp₁.differentiableAt differentiableAt_fst).mul
      dF₁).sub ((DifferentiableAt.comp (g := p₂) (t, L₁ t) dp₂.differentiableAt
        differentiableAt_fst).mul dF₂)
  have hs1 : HasDerivAt (fun s => p₁ s * T.f₁L (L₁ t, K₁ s) - p₂ s * T.f₂L (L s - L₁ t, K₂ s))
      ((p₁' * T.f₁L (L₁ t, K₁ t) + p₁ t * (b₁ * K₁')) -
        (p₂' * T.f₂L (L t - L₁ t, K₂ t) + p₂ t * (a₂ * L' + b₂ * K₂'))) t := by
    have g1 : HasDerivAt (fun s => T.f₁L (L₁ t, K₁ s)) (b₁ * K₁') t :=
      (specificFactors_chain (x := fun _ => L₁ t) h₁ (hasDerivAt_const t (L₁ t))
        dK₁).congr_deriv (by ring)
    have g2 : HasDerivAt (fun s => T.f₂L (L s - L₁ t, K₂ s)) (a₂ * L' + b₂ * K₂') t :=
      specificFactors_chain (x := fun s => L s - L₁ t) h₂ (dL.sub_const (L₁ t)) dK₂
    exact (dp₁.mul g1).sub (dp₂.mul g2)
  have hs2 : HasDerivAt (fun l => p₁ t * T.f₁L (l, K₁ t) - p₂ t * T.f₂L (L t - l, K₂ t))
      (p₁ t * a₁ + p₂ t * a₂) (L₁ t) := by
    have g1 : HasDerivAt (fun l => T.f₁L (l, K₁ t)) a₁ (L₁ t) :=
      (specificFactors_chain (x := fun l => l) (y := fun _ => K₁ t) h₁ (hasDerivAt_id (L₁ t))
        (hasDerivAt_const (L₁ t) (K₁ t))).congr_deriv (by ring)
    have g2 : HasDerivAt (fun l => T.f₂L (L t - l, K₂ t)) (-a₂) (L₁ t) :=
      (specificFactors_chain (x := fun l => L t - l) (y := fun _ => K₂ t) h₂
        ((hasDerivAt_id (L₁ t)).const_sub (L t)) (hasDerivAt_const (L₁ t) (K₂ t))).congr_deriv
        (by ring)
    exact ((g1.const_mul (p₁ t)).sub (g2.const_mul (p₂ t))).congr_deriv (by ring)
  have hD : p₁ t * a₁ + p₂ t * a₂ < 0 :=
    add_neg (mul_neg_of_pos_of_neg hp₁ ha₁) (mul_neg_of_pos_of_neg hp₂ ha₂)
  have dL₁ := scalarPath_hasDerivAt dF hs1 hs2 hD.ne hcont
    (heq.mono fun s hs => sub_eq_zero.2 (hs.2.2.1.symm.trans hs.2.2.2.1))
  set L₁' := -(((p₁' * T.f₁L (L₁ t, K₁ t) + p₁ t * (b₁ * K₁')) -
    (p₂' * T.f₂L (L t - L₁ t, K₂ t) + p₂ t * (a₂ * L' + b₂ * K₂'))) / (p₁ t * a₁ + p₂ t * a₂))
    with hL₁'
  have hL₁eq : L₁' * (p₁ t * a₁ + p₂ t * a₂) =
      -((p₁' * T.f₁L (L₁ t, K₁ t) + p₁ t * (b₁ * K₁')) -
        (p₂' * T.f₂L (L t - L₁ t, K₂ t) + p₂ t * (a₂ * L' + b₂ * K₂'))) := by
    rw [hL₁', neg_mul, div_mul_cancel₀ _ hD.ne]
  have dw : HasDerivAt w (p₁' * T.f₁L (L₁ t, K₁ t) + p₁ t * (a₁ * L₁' + b₁ * K₁')) t := by
    have g1 : HasDerivAt (fun s => T.f₁L (L₁ s, K₁ s)) (a₁ * L₁' + b₁ * K₁') t :=
      specificFactors_chain h₁ dL₁ dK₁
    exact (dp₁.mul g1).congr_of_eventuallyEq (heq.mono fun s hs => hs.2.2.1)
  set w' := p₁' * T.f₁L (L₁ t, K₁ t) + p₁ t * (a₁ * L₁' + b₁ * K₁') with hw'
  have dy₁ : HasDerivAt (fun s => T.f₁ (L₁ s, K₁ s))
      (T.f₁L (L₁ t, K₁ t) * L₁' + T.f₁K (L₁ t, K₁ t) * K₁') t :=
    specificFactors_chain (hT.1.1 _ _ h0.1 hK₁) dL₁ dK₁
  have dy₂ : HasDerivAt (fun s => T.f₂ (L s - L₁ s, K₂ s))
      (T.f₂L (L t - L₁ t, K₂ t) * (L' - L₁') + T.f₂K (L t - L₁ t, K₂ t) * K₂') t :=
    specificFactors_chain (x := fun s => L s - L₁ s) (hT.2.1 _ _ hl2 hK₂) (dL.sub dL₁) dK₂
  have dr₁ : HasDerivAt r₁ _ t :=
    (((dp₁.mul dy₁).sub (dw.mul dL₁)).div dK₁ hK₁.ne').congr_of_eventuallyEq (by
      filter_upwards [heq, dK₁.continuousAt.eventually (lt_mem_nhds hK₁)] with s hs hk
      simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply]
      rw [eq_div_iff hk.ne', hs.2.2.2.2.1]
      ring)
  have dr₂ : HasDerivAt r₂ _ t :=
    (((dp₂.mul dy₂).sub (dw.mul (dL.sub dL₁))).div dK₂ hK₂.ne').congr_of_eventuallyEq (by
      filter_upwards [heq, dK₂.continuousAt.eventually (lt_mem_nhds hK₂)] with s hs hk
      simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply]
      rw [eq_div_iff hk.ne', hs.2.2.2.2.2]
      ring)
  obtain ⟨e1, e2, -⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h0
  refine ⟨L₁', w', _, _, dL₁, dw, dr₁, dr₂, rfl, ?_, ?_, ?_, dy₁, dy₂⟩
  · rw [hw']
    linear_combination hL₁eq
  · have hz := h0.2.2.2.2.1
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination (-K₁') * hz - K₁ t * K₁' * e1 - K₁ t * L₁' * h0.2.2.1
  · have hz := h0.2.2.2.2.2
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination (-K₂') * hz - K₂ t * K₂' * e2 - K₂ t * (L' - L₁') * h0.2.2.2.1

/-! ### Comparative statics -/

/-- The cost shares `θᵢL = w Lᵢ/(pᵢ yᵢ)` and `θᵢK = rᵢ Kᵢ/(pᵢ yᵢ)` of a sector with zero profits are
positive and sum to one, and `K r′ = p′ y - w′ L` is the Jones algebra `p̂ = θL ŵ + θK r̂`. -/
theorem specificFactors_jones {p y w l r K p' w' r' : ℝ} (hw : 0 < w) (hl : 0 < l)
    (hr : 0 < r) (hK : 0 < K) (hp : 0 < p) (hz : p * y = w * l + r * K)
    (hd : K * r' = p' * y - w' * l) :
    0 < w * l / (p * y) ∧ 0 < r * K / (p * y) ∧ w * l / (p * y) + r * K / (p * y) = 1 ∧
      p' / p = w * l / (p * y) * (w' / w) + r * K / (p * y) * (r' / r) := by
  have hpy : 0 < p * y := by rw [hz]; positivity
  have hy : 0 < y := pos_of_mul_pos_right hpy hp.le
  refine ⟨by positivity, by positivity, by rw [← add_div, ← hz, div_self hpy.ne'], ?_⟩
  field_simp
  linarith

/-- Feenstra, (3.13), p. 73, **solved**: let `(L₁, w, r₁, r₂)(s)` be equilibria near `t`, with `p₂`,
the capital stocks and `L` fixed, `p₁` differentiable at `t` with `p₁′ > 0`, and `f₁LL, f₂LL < 0` at
the equilibrium. Then `L₁` and `w` are differentiable at `t`, `L₁′ > 0` and `0 < ŵ < p̂₁`. -/
theorem equation_3_13_solved {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ L₁ w r₁ r₂ : ℝ → ℝ} {p₂ K₁ K₂ L t p₁' a₁ b₁ a₂ b₂ : ℝ} (hp₁ : 0 < p₁ t) (hp₂ : 0 < p₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (dp₁ : HasDerivAt p₁ p₁' t) (hp₁' : 0 < p₁')
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) p₂ K₁ K₂ L (L₁ s) (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ L₁' w' : ℝ, HasDerivAt L₁ L₁' t ∧ HasDerivAt w w' t ∧ 0 < L₁' ∧ 0 < w' / w t ∧
      w' / w t < p₁' / p₁ t := by
  obtain ⟨L₁', w', -, -, dL₁, dw, -, -, e1, e2, -⟩ := specificFactors_path_hasDerivAt hT hp₁ hp₂
    hK₁ hK₂ dp₁ (hasDerivAt_const t p₂) (hasDerivAt_const t K₁) (hasDerivAt_const t K₂)
    (hasDerivAt_const t L) heq h₁ h₂ ha₁ ha₂
  have h0 := heq.self_of_nhds
  obtain ⟨-, -, hw, -⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h0
  have hf := (hT.1.2.1 _ _ h0.1 hK₁).1
  obtain ⟨g1, g2, g3⟩ := equation_3_13 (dL₁ := L₁') (dw := w') hp₁ hp₂ hf ha₁ ha₂ hp₁'
    (by rw [e1]; ring) (by rw [e2]; ring)
  exact ⟨L₁', w', dL₁, dw, g1, div_pos g2 hw,
    specificFactors_footnote_6 hp₁ hf h0.2.2.1 (by linarith)⟩

/-- Feenstra, p. 74, **solved**: labour has no natural enemy in the specific-factors model. Under
the hypotheses of `equation_3_13_solved`, as `p₁` rises the real wage rises in terms of good 2 and
falls in terms of good 1: both real wages are differentiable, with derivatives of these signs.
(Stated for good 1; good 2 is symmetric.) -/
theorem specificFactors_labour_noNaturalEnemy_solved {T : SpecificFactorsTech}
    (hT : specificFactorsIsModel T) {p₁ L₁ w r₁ r₂ : ℝ → ℝ} {p₂ K₁ K₂ L t p₁' a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : 0 < p₁ t) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (dp₁ : HasDerivAt p₁ p₁' t)
    (hp₁' : 0 < p₁')
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) p₂ K₁ K₂ L (L₁ s) (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ d₂ d₁ : ℝ, HasDerivAt (fun s => w s / p₂) d₂ t ∧ 0 < d₂ ∧
      HasDerivAt (fun s => w s / p₁ s) d₁ t ∧ d₁ < 0 := by
  obtain ⟨L₁', w', -, dw, -, g1, g2⟩ := equation_3_13_solved hT hp₁ hp₂ hK₁ hK₂ dp₁ hp₁' heq h₁ h₂
    ha₁ ha₂
  have hw := (specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ heq.self_of_nhds).2.2.1
  refine ⟨_, _, dw.div_const p₂, div_pos ((div_pos_iff_of_pos_right hw).1 g1) hp₂,
    dw.div dp₁ hp₁.ne', div_neg_of_neg_of_pos ?_ (by positivity)⟩
  rw [div_lt_div_iff₀ hw hp₁] at g2
  linarith

/-- Feenstra, (3.14′), p. 74, **solved**: let `(L₁, w, r₁, r₂)(s)` be equilibria near `t`, with
capital stocks and labour fixed and both prices differentiable at `t`, `p̂₂ < p̂₁`, and
`f₁LL, f₂LL < 0` at the equilibrium. Then `w, r₁, r₂` are differentiable at `t` and
`r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁`: the specific factors' returns magnify the price changes and labour is
caught in the middle. -/
theorem equation_3_14_prime_solved {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ L₁ w r₁ r₂ : ℝ → ℝ} {K₁ K₂ L t p₁' p₂' a₁ b₁ a₂ b₂ : ℝ} (hp₁ : 0 < p₁ t)
    (hp₂ : 0 < p₂ t) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (dp₁ : HasDerivAt p₁ p₁' t)
    (dp₂ : HasDerivAt p₂ p₂' t) (hp : p₂' / p₂ t < p₁' / p₁ t)
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) (p₂ s) K₁ K₂ L (L₁ s) (w s) (r₁ s)
      (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ w' r₁' r₂' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r₁ r₁' t ∧ HasDerivAt r₂ r₂' t ∧
      r₂' / r₂ t < p₂' / p₂ t ∧ p₂' / p₂ t < w' / w t ∧ w' / w t < p₁' / p₁ t ∧
      p₁' / p₁ t < r₁' / r₁ t := by
  obtain ⟨L₁', w', r₁', r₂', -, dw, dr₁, dr₂, e1, e2, e3, e4, -⟩ :=
    specificFactors_path_hasDerivAt hT hp₁ hp₂ hK₁ hK₂ dp₁ dp₂ (hasDerivAt_const t K₁)
      (hasDerivAt_const t K₂) (hasDerivAt_const t L) heq h₁ h₂ ha₁ ha₂
  have h0 := heq.self_of_nhds
  obtain ⟨-, -, hw, hr₁, hr₂⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h0
  obtain ⟨g1, g2⟩ := specificFactors_wage_between hp₁ hp₂ (hT.1.2.1 _ _ h0.1 hK₁).1 ha₁ ha₂
    h0.2.2.1 h0.2.2.2.1 (dL₁ := L₁') (dw := w') (by rw [e1]; ring) (by rw [e2]; ring) hp
  obtain ⟨j1, j2, j3, j4⟩ := specificFactors_jones hw h0.1 hr₁ hK₁ hp₁ h0.2.2.2.2.1 e3
  obtain ⟨k1, k2, k3, k4⟩ := specificFactors_jones hw (sub_pos.2 h0.2.1) hr₂ hK₂ hp₂
    h0.2.2.2.2.2 e4
  exact ⟨w', r₁', r₂', dw, dr₁, dr₂, equation_3_14_prime j3 k3 j1 j2 k1 k2 j4 k4 g1 g2⟩

/-- Feenstra, (3.14), p. 74, **solved**: when only `p₁` rises (`p₁′ > 0`, `p₂`, capital stocks and
labour fixed), along every path of equilibria `r̂₂ < 0 < ŵ < p̂₁ < r̂₁`. -/
theorem equation_3_14_solved {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ L₁ w r₁ r₂ : ℝ → ℝ} {p₂ K₁ K₂ L t p₁' a₁ b₁ a₂ b₂ : ℝ} (hp₁ : 0 < p₁ t) (hp₂ : 0 < p₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (dp₁ : HasDerivAt p₁ p₁' t) (hp₁' : 0 < p₁')
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) p₂ K₁ K₂ L (L₁ s) (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ w' r₁' r₂' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r₁ r₁' t ∧ HasDerivAt r₂ r₂' t ∧
      r₂' / r₂ t < 0 ∧ 0 < w' / w t ∧ w' / w t < p₁' / p₁ t ∧ p₁' / p₁ t < r₁' / r₁ t := by
  have h := equation_3_14_prime_solved (p₂ := fun _ => p₂) hT hp₁ hp₂ hK₁ hK₂ dp₁
    (hasDerivAt_const t p₂) (by rw [zero_div]; exact div_pos hp₁' hp₁) heq h₁ h₂ ha₁ ha₂
  simpa only [zero_div] using h

/-- Feenstra, (3.14′), p. 74, existence form: from an equilibrium at the prices `(p₁(t), p₂(t))`
with `f₁LL, f₂LL < 0`, prices differentiable at `t` and `p̂₂ < p̂₁`, a path of equilibria passes
through it for `s` near `t`, differentiable at `t`, with `r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁`. -/
theorem equation_3_14_prime_solved_exists {T : SpecificFactorsTech} (hT : specificFactorsIsModel T)
    {p₁ p₂ : ℝ → ℝ} {K₁ K₂ L t p₁' p₂' a₁ b₁ a₂ b₂ l₀ w₀ r₁₀ r₂₀ : ℝ} (hp₁ : 0 < p₁ t)
    (hp₂ : 0 < p₂ t) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (dp₁ : HasDerivAt p₁ p₁' t)
    (dp₂ : HasDerivAt p₂ p₂' t) (hp : p₂' / p₂ t < p₁' / p₁ t)
    (h0 : specificFactorsEquilibrium T (p₁ t) (p₂ t) K₁ K₂ L l₀ w₀ r₁₀ r₂₀)
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (l₀, K₁))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - l₀, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ (L₁ w r₁ r₂ : ℝ → ℝ) (w' r₁' r₂' : ℝ), L₁ t = l₀ ∧ w t = w₀ ∧ r₁ t = r₁₀ ∧ r₂ t = r₂₀ ∧
      (∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T (p₁ s) (p₂ s) K₁ K₂ L (L₁ s) (w s) (r₁ s)
        (r₂ s)) ∧
      HasDerivAt w w' t ∧ HasDerivAt r₁ r₁' t ∧ HasDerivAt r₂ r₂' t ∧
      r₂' / r₂₀ < p₂' / p₂ t ∧ p₂' / p₂ t < w' / w₀ ∧ w' / w₀ < p₁' / p₁ t ∧
      p₁' / p₁ t < r₁' / r₁₀ := by
  obtain ⟨L₁, w, r₁, r₂, i1, i2, i3, i4, heq⟩ := specificFactors_path_exists (K₁ := fun _ => K₁)
    (K₂ := fun _ => K₂) (L := fun _ => L) hT hp₁ hp₂ hK₁ hK₂ dp₁.continuousAt dp₂.continuousAt
    continuousAt_const continuousAt_const continuousAt_const h0
  obtain ⟨w', r₁', r₂', d1, d2, d3, g⟩ := equation_3_14_prime_solved hT hp₁ hp₂ hK₁ hK₂ dp₁ dp₂ hp
    heq (by rwa [i1]) (by rwa [i1]) ha₁ ha₂
  rw [i2, i3, i4] at g
  exact ⟨L₁, w, r₁, r₂, w', r₁', r₂', i1, i2, i3, i4, heq, d1, d2, d3, g⟩

/-- Feenstra, p. 75, **solved**: an increase in the capital stock of sector 1 (`K₁′ > 0`; prices,
`K₂` and `L` fixed). Along every path of equilibria with `f₁LL, f₂LL < 0` at `t`, all variables are
differentiable: labour moves into sector 1, the wage rises, both rentals fall, `y₁` rises and `y₂`
falls. The condition `f₁LK > 0` is not assumed; it follows from constant returns (footnote 7). -/
theorem specificFactors_increase_K1_solved {T : SpecificFactorsTech}
    (hT : specificFactorsIsModel T) {K₁ L₁ w r₁ r₂ : ℝ → ℝ} {p₁ p₂ K₂ L t K₁' a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁ t) (hK₂ : 0 < K₂) (dK₁ : HasDerivAt K₁ K₁' t)
    (hK₁' : 0 < K₁')
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T p₁ p₂ (K₁ s) K₂ L (L₁ s) (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁ t))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ L₁' w' r₁' r₂' y₁' y₂' : ℝ, HasDerivAt L₁ L₁' t ∧ HasDerivAt w w' t ∧ HasDerivAt r₁ r₁' t ∧
      HasDerivAt r₂ r₂' t ∧ HasDerivAt (fun s => T.f₁ (L₁ s, K₁ s)) y₁' t ∧
      HasDerivAt (fun s => T.f₂ (L - L₁ s, K₂)) y₂' t ∧
      0 < L₁' ∧ 0 < w' ∧ r₁' < 0 ∧ r₂' < 0 ∧ 0 < y₁' ∧ y₂' < 0 := by
  obtain ⟨L₁', w', r₁', r₂', dL₁, dw, dr₁, dr₂, e1, e2, e3, e4, dy₁, dy₂⟩ :=
    specificFactors_path_hasDerivAt hT hp₁ hp₂ hK₁ hK₂ (hasDerivAt_const t p₁)
      (hasDerivAt_const t p₂) dK₁ (hasDerivAt_const t K₂) (hasDerivAt_const t L) heq h₁ h₂ ha₁ ha₂
  have h0 := heq.self_of_nhds
  have hl2 := sub_pos.2 h0.2.1
  obtain ⟨-, -, hw, hr₁, hr₂⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h0
  obtain ⟨hf₁L, hf₁K⟩ := hT.1.2.1 _ _ h0.1 hK₁
  have hf₂L := (hT.2.2.1 _ _ hl2 hK₂).1
  have hb₁ : 0 < b₁ := by
    have := specificFactors_cross_eq hT.1 h0.1 hK₁ h₁
    have h3 := mul_neg_of_pos_of_neg h0.1 ha₁
    exact pos_of_mul_pos_right (show 0 < K₁ t * b₁ by linarith) hK₁.le
  obtain ⟨j1, j2, -, j4⟩ := specificFactors_jones hw h0.1 hr₁ hK₁ hp₁ h0.2.2.2.2.1 e3
  obtain ⟨k1, k2, -, k4⟩ := specificFactors_jones hw hl2 hr₂ hK₂ hp₂ h0.2.2.2.2.2 e4
  rw [zero_div] at j4 k4
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := specificFactors_increase_K1 hp₁ hp₂ hf₁L hf₁K hf₂L ha₁ ha₂ hb₁
    hK₁' hw j1 j2 k1 k2 (dL₁ := L₁') (dw := w') (by rw [e1]; ring) (by rw [e2]; ring) j4 k4
  refine ⟨L₁', w', r₁', r₂', _, _, dL₁, dw, dr₁, dr₂, dy₁, dy₂, g1, g2, ?_, ?_, g5, ?_⟩
  · rwa [div_lt_iff₀ hr₁, zero_mul] at g3
  · rwa [div_lt_iff₀ hr₂, zero_mul] at g4
  · refine lt_of_eq_of_lt ?_ g6
    ring

/-- Feenstra, footnote 8, p. 75 (exercise), **solved**: under the hypotheses of
`specificFactors_increase_K1_solved`, the rental falls proportionally more in the sector with the
larger ratio of labour to capital cost: if `w L₂/(r₂ K₂) < w L₁/(r₁ K₁)`, then `r̂₁ < r̂₂ < 0`. -/
theorem specificFactors_footnote_8_solved {T : SpecificFactorsTech}
    (hT : specificFactorsIsModel T) {K₁ L₁ w r₁ r₂ : ℝ → ℝ} {p₁ p₂ K₂ L t K₁' a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁ t) (hK₂ : 0 < K₂) (dK₁ : HasDerivAt K₁ K₁' t)
    (hK₁' : 0 < K₁')
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T p₁ p₂ (K₁ s) K₂ L (L₁ s) (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁ t))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0)
    (hratio : w t * (L - L₁ t) / (r₂ t * K₂) < w t * L₁ t / (r₁ t * K₁ t)) :
    ∃ r₁' r₂' : ℝ, HasDerivAt r₁ r₁' t ∧ HasDerivAt r₂ r₂' t ∧ r₁' / r₁ t < r₂' / r₂ t ∧
      r₂' / r₂ t < 0 := by
  obtain ⟨-, w'', -, r₂'', -, -, -, dw', -, dr₂', -, -, -, hw', -, hr₂', -⟩ :=
    specificFactors_increase_K1_solved hT hp₁ hp₂ hK₁ hK₂ dK₁ hK₁' heq h₁ h₂ ha₁ ha₂
  obtain ⟨-, w', r₁', r₂', -, dw, dr₁, dr₂, -, -, e3, e4, -⟩ :=
    specificFactors_path_hasDerivAt hT hp₁ hp₂ hK₁ hK₂ (hasDerivAt_const t p₁)
      (hasDerivAt_const t p₂) dK₁ (hasDerivAt_const t K₂) (hasDerivAt_const t L) heq h₁ h₂ ha₁ ha₂
  rw [dw'.unique dw] at hw'
  rw [dr₂'.unique dr₂] at hr₂'
  have h0 := heq.self_of_nhds
  obtain ⟨-, -, hw, hr₁, hr₂⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h0
  obtain ⟨j1, j2, -, j4⟩ := specificFactors_jones hw h0.1 hr₁ hK₁ hp₁ h0.2.2.2.2.1 e3
  obtain ⟨k1, k2, -, k4⟩ := specificFactors_jones hw (sub_pos.2 h0.2.1) hr₂ hK₂ hp₂
    h0.2.2.2.2.2 e4
  rw [zero_div] at j4 k4
  have hpy₁ : p₁ * T.f₁ (L₁ t, K₁ t) ≠ 0 := by
    rw [h0.2.2.2.2.1]; exact (add_pos (mul_pos hw h0.1) (mul_pos hr₁ hK₁)).ne'
  have hpy₂ : p₂ * T.f₂ (L - L₁ t, K₂) ≠ 0 := by
    rw [h0.2.2.2.2.2]; exact (add_pos (mul_pos hw (sub_pos.2 h0.2.1)) (mul_pos hr₂ hK₂)).ne'
  refine ⟨r₁', r₂', dr₁, dr₂, specificFactors_footnote_8 j2 k2 (div_pos hw' hw) j4 k4 ?_,
    div_neg_of_neg_of_pos hr₂' hr₂⟩
  rwa [div_div_div_cancel_right₀ hpy₁, div_div_div_cancel_right₀ hpy₂]

/-- Feenstra, p. 75, **solved**: an increase in the labour endowment (`L′ > 0`; prices and capital
stocks fixed). Along every path of equilibria with `f₁LL, f₂LL < 0` at `t`, all variables are
differentiable: both sectors absorb labour (`0 < L₁′ < L′`), the wage falls, both rentals rise and
both outputs rise. -/
theorem specificFactors_increase_L_solved {T : SpecificFactorsTech}
    (hT : specificFactorsIsModel T) {L L₁ w r₁ r₂ : ℝ → ℝ} {p₁ p₂ K₁ K₂ t L' a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (dL : HasDerivAt L L' t)
    (hL' : 0 < L')
    (heq : ∀ᶠ s in 𝓝 t, specificFactorsEquilibrium T p₁ p₂ K₁ K₂ (L s) (L₁ s) (w s) (r₁ s) (r₂ s))
    (h₁ : HasFDerivAt T.f₁L (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L₁ t, K₁))
    (h₂ : HasFDerivAt T.f₂L (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (L t - L₁ t, K₂)) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    ∃ L₁' w' r₁' r₂' y₁' y₂' : ℝ, HasDerivAt L₁ L₁' t ∧ HasDerivAt w w' t ∧ HasDerivAt r₁ r₁' t ∧
      HasDerivAt r₂ r₂' t ∧ HasDerivAt (fun s => T.f₁ (L₁ s, K₁)) y₁' t ∧
      HasDerivAt (fun s => T.f₂ (L s - L₁ s, K₂)) y₂' t ∧
      0 < L₁' ∧ L₁' < L' ∧ w' < 0 ∧ 0 < r₁' ∧ 0 < r₂' ∧ 0 < y₁' ∧ 0 < y₂' := by
  obtain ⟨L₁', w', r₁', r₂', dL₁, dw, dr₁, dr₂, e1, e2, e3, e4, dy₁, dy₂⟩ :=
    specificFactors_path_hasDerivAt hT hp₁ hp₂ hK₁ hK₂ (hasDerivAt_const t p₁)
      (hasDerivAt_const t p₂) (hasDerivAt_const t K₁) (hasDerivAt_const t K₂) dL heq h₁ h₂ ha₁ ha₂
  have h0 := heq.self_of_nhds
  have hl2 := sub_pos.2 h0.2.1
  obtain ⟨-, -, hw, hr₁, hr₂⟩ := specificFactors_rental_eq hT hp₁ hp₂ hK₁ hK₂ h0
  have hf₁L := (hT.1.2.1 _ _ h0.1 hK₁).1
  have hf₂L := (hT.2.2.1 _ _ hl2 hK₂).1
  obtain ⟨j1, j2, -, j4⟩ := specificFactors_jones hw h0.1 hr₁ hK₁ hp₁ h0.2.2.2.2.1 e3
  obtain ⟨k1, k2, -, k4⟩ := specificFactors_jones hw hl2 hr₂ hK₂ hp₂ h0.2.2.2.2.2 e4
  rw [zero_div] at j4 k4
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := specificFactors_increase_L hp₁ hp₂ hf₁L hf₂L ha₁ ha₂
    hL' hw j1 j2 k1 k2 (dL₁ := L₁') (dw := w') (by rw [e1]; ring) (by rw [e2]; ring) j4 k4
  refine ⟨L₁', w', r₁', r₂', _, _, dL₁, dw, dr₁, dr₂, dy₁, dy₂, g1, g2, g3, ?_, ?_, ?_, ?_⟩
  · exact (div_pos_iff_of_pos_right hr₁).1 g4
  · exact (div_pos_iff_of_pos_right hr₂).1 g5
  · rwa [mul_zero, add_zero]
  · rwa [mul_zero, add_zero]

/-! ### The second-order condition, and an instance -/

/-- The condition `fᵢLL < 0` at the equilibrium cannot be replaced by strictly diminishing marginal
products. With the marginal product `m(ℓ) = 2 - (ℓ - 1)³`, differentiable and strictly decreasing,
in both sectors, `L = 2`, `p₂ = 1` and `p₁(s) = 1 + s`, the solution `L₁(s)` of
`p₁ m(L₁) = m(2 - L₁)`, `L₁(0) = 1`, is not differentiable at `s = 0`. -/
theorem specificFactors_solved_needs_secondOrder :
    ∃ m L₁ : ℝ → ℝ, StrictAnti m ∧ Differentiable ℝ m ∧ L₁ 0 = 1 ∧ 0 < m (L₁ 0) ∧
      (∀ᶠ s in 𝓝 0, (1 + s) * m (L₁ s) = 1 * m (2 - L₁ s)) ∧ ¬ DifferentiableAt ℝ L₁ 0 := by
  have hodd : Odd 3 := by decide
  have hmono : StrictMono fun x : ℝ => x ^ 3 := hodd.strictMono_pow
  have hsurj : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by
    intro y
    have hc : Continuous fun x : ℝ => x ^ 3 := by fun_prop
    refine hc.surjective (tendsto_pow_atTop (by norm_num)) ?_ y
    refine (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp
      tendsto_neg_atBot_atTop)).congr fun x => ?_
    simp only [Function.comp_apply]
    ring
  choose c hc using hsurj
  refine ⟨fun l => 2 - (l - 1) ^ 3, fun s => 1 + c (2 * s / (2 + s)), ?_, by fun_prop, ?_, ?_, ?_,
    ?_⟩
  · intro x y hxy
    have := hmono (show x - 1 < y - 1 by linarith)
    simp only at this ⊢
    linarith
  · have : c (2 * 0 / (2 + 0)) = 0 := by
      refine hmono.injective ?_
      simp only [hc]
      norm_num
    simp only [this]
    norm_num
  · simp only [add_sub_cancel_left, hc]
    norm_num
  · filter_upwards [lt_mem_nhds (show (-2 : ℝ) < 0 by norm_num)] with s hs
    have h2 : 2 + s ≠ 0 := by linarith
    have e1 : (1 + c (2 * s / (2 + s)) - 1) ^ 3 = 2 * s / (2 + s) := by
      rw [add_sub_cancel_left, hc]
    have e2 : (2 - (1 + c (2 * s / (2 + s))) - 1) ^ 3 = -(2 * s / (2 + s)) := by
      have h3 := hc (2 * s / (2 + s))
      linear_combination -h3
    simp only [e1, e2]
    field_simp
    ring
  · intro hd
    have h1 := HasDerivAt.fun_pow (hd.hasDerivAt.sub_const 1) 3
    have h0 : c (2 * 0 / (2 + 0)) = 0 := by
      refine hmono.injective ?_
      simp only [hc]
      norm_num
    have h2 : HasDerivAt (fun s : ℝ => 2 * s / (2 + s)) 1 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).div ((hasDerivAt_id (0 : ℝ)).const_add 2)
        (by norm_num)
      exact this.congr_deriv (by norm_num)
    have h3 := h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [add_sub_cancel_left, hc]))
    rw [h0] at h3
    norm_num at h3

/-- The technology `f(L, K) = √L √K`, with `f_L = √K/(2√L)` and `f_K = √L/(2√K)`. -/
noncomputable def specificFactorsSqrtTech : SpecificFactorsTech where
  f₁ := fun v => √v.1 * √v.2
  f₁L := fun v => √v.2 / (2 * √v.1)
  f₁K := fun v => √v.1 / (2 * √v.2)
  f₂ := fun v => √v.1 * √v.2
  f₂L := fun v => √v.2 / (2 * √v.1)
  f₂K := fun v => √v.1 / (2 * √v.2)

/-- `f(L, K) = √L √K` is a constant-returns technology with diminishing marginal products. -/
theorem specificFactorsSqrtTech_isModel : specificFactorsIsModel specificFactorsSqrtTech := by
  have h : specificFactorsIsTech (fun v : ℝ × ℝ => √v.1 * √v.2) (fun v => √v.2 / (2 * √v.1))
      (fun v => √v.1 / (2 * √v.2)) := by
    refine ⟨fun l k hl hk => ?_, fun l k hl hk => ⟨by positivity, by positivity⟩,
      fun t l k ht hl hk => ?_, fun k hk x hx y _ hxy => ?_, fun l k hl hk => ?_⟩
    · have h1 : HasFDerivAt (fun v : ℝ × ℝ => √v.1)
          ((1 / (2 * √l)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (l, k) :=
        (Real.hasDerivAt_sqrt hl.ne').comp_hasFDerivAt (l, k) hasFDerivAt_fst
      have h2 : HasFDerivAt (fun v : ℝ × ℝ => √v.2)
          ((1 / (2 * √k)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (l, k) :=
        (Real.hasDerivAt_sqrt hk.ne').comp_hasFDerivAt (l, k) hasFDerivAt_snd
      refine (h1.mul h2).congr_fderiv ?_
      ext <;> simp <;> ring
    · simp only
      rw [Real.sqrt_mul ht.le, Real.sqrt_mul ht.le]
      linear_combination √l * √k * Real.mul_self_sqrt ht.le
    · have hx' : 0 < √x := Real.sqrt_pos.2 hx
      have := Real.sqrt_lt_sqrt (Set.mem_Ioi.1 hx).le hxy
      exact div_lt_div_of_pos_left (Real.sqrt_pos.2 hk) (by positivity) (by linarith)
    · have : 2 * √l ≠ 0 := by positivity
      exact ContinuousAt.div (by fun_prop) (by fun_prop) this
  exact ⟨h, h⟩

/-- At `L = K = 1` the marginal product `√K/(2√L)` has gradient `(-1/4, 1/4)`. -/
theorem specificFactorsSqrtTech_secondOrder :
    HasFDerivAt (fun v : ℝ × ℝ => √v.2 / (2 * √v.1))
      ((-(1 / 4) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun x : ℝ => (2 * √x)⁻¹) (-(1 / 4)) 1 := by
    have := ((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).inv (by simp)
    exact this.congr_deriv (by norm_num)
  have h1' : HasFDerivAt (fun v : ℝ × ℝ => (2 * √v.1)⁻¹)
      ((-(1 / 4) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (1 : ℝ)) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) ((1 : ℝ), (1 : ℝ)) h1 hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => √v.2)
      ((1 / (2 * √(1 : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (1 : ℝ)) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd) ((1 : ℝ), (1 : ℝ))
      (Real.hasDerivAt_sqrt one_ne_zero) hasFDerivAt_snd
  refine ((h2.mul h1').congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  · ext
    · simp
    · simp
      norm_num
  · simp [div_eq_mul_inv]

/-- Non-vacuity of the solved specific-factors theorems: with `f(L, K) = √L √K` in both sectors,
`K₁ = K₂ = 1`, `L = 2`, `p₁(s) = 1 + s` and `p₂ = 1`, the equilibrium at `s = 0` is `L₁ = 1`,
`w = r₁ = r₂ = 1/2`. A path of equilibria passes through it, differentiable at `0`, with
`r̂₂ < 0 < ŵ < 1 < r̂₁`, where `p̂₁ = 1`. -/
theorem specificFactors_solved_instance :
    ∃ (L₁ w r₁ r₂ : ℝ → ℝ) (w' r₁' r₂' : ℝ), L₁ 0 = 1 ∧ w 0 = 1 / 2 ∧ r₁ 0 = 1 / 2 ∧
      r₂ 0 = 1 / 2 ∧
      (∀ᶠ s in 𝓝 0, specificFactorsEquilibrium specificFactorsSqrtTech (1 + s) 1 1 1 2 (L₁ s)
        (w s) (r₁ s) (r₂ s)) ∧
      HasDerivAt w w' 0 ∧ HasDerivAt r₁ r₁' 0 ∧ HasDerivAt r₂ r₂' 0 ∧
      r₂' / (1 / 2) < 0 ∧ 0 < w' / (1 / 2) ∧ w' / (1 / 2) < 1 ∧ 1 < r₁' / (1 / 2) := by
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have h0 : specificFactorsEquilibrium specificFactorsSqrtTech (1 + 0) 1 1 1 2 1 (1 / 2) (1 / 2)
      (1 / 2) := by
    refine ⟨one_pos, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
      simp only [specificFactorsSqrtTech, h21, Real.sqrt_one] <;> norm_num
  have h := equation_3_14_prime_solved_exists (p₁ := fun s => 1 + s) (p₂ := fun _ => (1 : ℝ))
    (t := 0) specificFactorsSqrtTech_isModel (by norm_num) one_pos one_pos one_pos
    ((hasDerivAt_id (0 : ℝ)).const_add 1) (hasDerivAt_const 0 1) (by norm_num) h0
    specificFactorsSqrtTech_secondOrder (by rw [h21]; exact specificFactorsSqrtTech_secondOrder)
    (by norm_num) (by norm_num)
  simpa only [zero_div, add_zero, div_one] using h

end Feenstra.ManyGoodsFactors
