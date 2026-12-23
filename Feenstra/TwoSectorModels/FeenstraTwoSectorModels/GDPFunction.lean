/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.Basic

/-!
# The production possibility frontier and the GDP function (Feenstra, Ch. 1, pp. 4–8)

* p. 5 and footnote 4: the production possibilities set is convex when the production functions
  are concave (`twoSectorPPS_convex`, from MWG's `exercise_15_D_2`); the frontier
  `y₂ = h(y₁, L, K)` of any convex set with bounded sections is concave on its (convex) domain
  (`twoSectorPPF_concaveOn`, `twoSectorPPF_domain_convex`).
* (1.2), p. 6: the competitive allocation maximises GDP ("invisible hand",
  `twoSector_invisibleHand`, from MWG's `factorEqm_supergradient`), so `G` is the value of
  competitive output (`twoSector_gdp_eq_competitive`); substituting the constraint, a
  GDP-maximising point lies on the frontier and its `y₁` maximises `p₁y₁ + p₂h(y₁)`
  (`twoSector_gdp_substitution`).
* (1.3), p. 6: the first-order condition `p = p₁/p₂ = -∂h/∂y₁` (`equation_1_3`).
* Instances: `twoSector_gdp_instance` (Leontief, `G = 6`), `twoSector_ppf_instance` (the triangle
  `twoSectorExampleTriangle`, for `twoSectorPPF_concaveOn` and `equation_1_3`).
* (1.4), p. 7: `∂G/∂pᵢ = yᵢ` (`equation_1_4`, by the envelope argument: `G(p') - p'·y ≥ 0` with
  equality at `p`), with the instance `equation_1_4_instance`; and the book's own computation,
  where the bracket in (1.4) vanishes because `p₁dy₁ + p₂dy₂ = 0` along the frontier
  (`equation_1_4_envelope_one`, `equation_1_4_envelope_two`).
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

/-- Feenstra, p. 5, footnote 4 (and Problem 1.1): with production functions concave on `ℝ²₊`, the
production possibilities set allowed by (1.1) is convex (MWG, Exercise 15.D.2). -/
theorem twoSectorPPS_convex {f : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hfc : ∀ i, ConcaveOn ℝ (nonnegOrthant 2) (f i)) (L K : ℝ) :
    Convex ℝ (twoSectorPPS f L K) :=
  exercise_15_D_2 hfc ![L, K]

/-- The combination `a(x, u) + b(x', v)` of two output vectors. -/
theorem twoSector_vec_combo (a b x u x' v : ℝ) :
    a • ![x, u] + b • ![x', v] = ![a * x + b * x', a * u + b * v] := by
  funext l; fin_cases l <;> simp

/-- Feenstra, p. 5: the domain `{y₁ : ∃ y₂, (y₁, y₂) ∈ S}` of the frontier of a convex set is
convex. -/
theorem twoSectorPPF_domain_convex {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S} := by
  rintro x ⟨u, hu⟩ x' ⟨v, hv⟩ a b ha hb hab
  refine ⟨a * u + b * v, ?_⟩
  have := hS hu hv ha hb hab
  rw [twoSector_vec_combo] at this
  simpa using this

/-- Feenstra, p. 5: the frontier `y₂ = h(y₁)` of a convex production possibilities set (with
sections bounded above) is concave in `y₁`, `∂²h/∂y₁² ≤ 0` in the smooth case. -/
theorem twoSectorPPF_concaveOn {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S)
    (hbdd : ∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ S}) :
    ConcaveOn ℝ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S} (twoSectorPPF S) := by
  refine ⟨twoSectorPPF_domain_convex hS, ?_⟩
  rintro x ⟨u₀, hu₀⟩ x' ⟨v₀, hv₀⟩ a b ha hb hab
  simp only [smul_eq_mul]
  have key : ∀ u ∈ {y₂ | ![x, y₂] ∈ S}, ∀ v ∈ {y₂ | ![x', y₂] ∈ S},
      a * u + b * v ≤ twoSectorPPF S (a * x + b * x') := by
    intro u hu v hv
    apply le_csSup (hbdd _)
    have := hS hu hv ha hb hab
    rw [twoSector_vec_combo] at this
    exact this
  rcases eq_or_lt_of_le ha with h0 | ha'
  · subst h0
    simp only [zero_add] at hab
    subst hab
    simp
  rcases eq_or_lt_of_le hb with h0 | hb'
  · subst h0
    simp only [add_zero] at hab
    subst hab
    simp
  set H := twoSectorPPF S (a * x + b * x')
  have hv : ∀ v ∈ {y₂ | ![x', y₂] ∈ S}, a * twoSectorPPF S x + b * v ≤ H := by
    intro v hv
    have : twoSectorPPF S x ≤ (H - b * v) / a := by
      refine csSup_le ⟨u₀, hu₀⟩ fun u hu => ?_
      rw [le_div_iff₀ ha']
      linarith [key u hu v hv]
    rw [le_div_iff₀ ha'] at this
    linarith
  have : twoSectorPPF S x' ≤ (H - a * twoSectorPPF S x) / b := by
    refine csSup_le ⟨v₀, hv₀⟩ fun v hv' => ?_
    rw [le_div_iff₀ hb']
    linarith [hv v hv']
  rw [le_div_iff₀ hb'] at this
  linarith

/-- Feenstra, p. 6 ("invisible hand"): with output prices `p ≥ 0`, a competitive equilibrium
allocation `z` of the factor markets (MWG's `IsFactorEqm`) produces outputs `fᵢ(zᵢ)` that maximise
GDP `p·y` over the production possibilities set. -/
theorem twoSector_invisibleHand {f : Fin 2 → (Fin 2 → ℝ) → ℝ} {p w : Fin 2 → ℝ} {L K : ℝ}
    {z : Fin 2 → Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i) (hf0 : ∀ i, ∀ v ∈ nonnegOrthant 2, 0 ≤ f i v)
    (h : IsFactorEqm f p ![L, K] w z) :
    IsGreatest ((fun y => p ⬝ᵥ y) '' twoSectorPPS f L K) (p ⬝ᵥ fun i => f i (z i)) := by
  have hz : ∀ i, z i ∈ nonnegOrthant 2 := fun i => (h.2.1 i).1
  refine ⟨⟨fun i => f i (z i), ⟨fun i => hf0 i _ (hz i), z, hz, fun l => ?_, fun i => le_rfl⟩,
    rfl⟩, ?_⟩
  · have := congrFun h.2.2 l
    rw [Finset.sum_apply] at this
    rw [this]
  · rintro _ ⟨y, ⟨hy0, z', hz', hzs, hyz⟩, rfl⟩
    have hsg := factorEqm_supergradient h hz'
    have hw : ∀ l, 0 < w l := h.1
    have hres : w ⬝ᵥ ∑ j, z' j ≤ w ⬝ᵥ ![L, K] := by
      rw [TwoByTwo.dot_two, TwoByTwo.dot_two]
      have h0 := hzs 0
      have h1 := hzs 1
      simp only [Finset.sum_apply] at h0 h1 ⊢
      have := mul_le_mul_of_nonneg_left h0 (hw 0).le
      have := mul_le_mul_of_nonneg_left h1 (hw 1).le
      linarith
    have hval : p ⬝ᵥ y ≤ ∑ j, p j * f j (z' j) := by
      rw [dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hyz j) (hp j)
    simp only [dotProduct] at hval ⊢
    linarith

/-- Feenstra, (1.2), p. 6: the GDP function equals the value of competitive output. -/
theorem twoSector_gdp_eq_competitive {f : Fin 2 → (Fin 2 → ℝ) → ℝ} {p w : Fin 2 → ℝ} {L K : ℝ}
    {z : Fin 2 → Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i) (hf0 : ∀ i, ∀ v ∈ nonnegOrthant 2, 0 ≤ f i v)
    (h : IsFactorEqm f p ![L, K] w z) :
    twoSectorGDP (twoSectorPPS f L K) p = p ⬝ᵥ fun i => f i (z i) :=
  (twoSector_invisibleHand hp hf0 h).csSup_eq

/-- Feenstra, p. 6: substituting the constraint `y₂ = h(y₁)` into (1.2). If `y` maximises `p·y`
over `S` and `p₂ > 0` (sections of `S` bounded above), then `y` lies on the frontier,
`y₂ = h(y₁)`, and `y₁` maximises `p₁y₁' + p₂h(y₁')` over the domain of `h`. -/
theorem twoSector_gdp_substitution {S : Set (Fin 2 → ℝ)} {p y : Fin 2 → ℝ}
    (hbdd : ∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ S}) (hp₂ : 0 < p 1) (hy : y ∈ S)
    (hmax : ∀ y' ∈ S, p ⬝ᵥ y' ≤ p ⬝ᵥ y) :
    y 1 = twoSectorPPF S (y 0) ∧ ∀ y₁ ∈ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S},
      p 0 * y₁ + p 1 * twoSectorPPF S y₁ ≤ p 0 * y 0 + p 1 * y 1 := by
  have hyv : ![y 0, y 1] = y := by funext l; fin_cases l <;> simp
  have hsec : ∀ y₁, ∀ y₂, ![y₁, y₂] ∈ S → p 0 * y₁ + p 1 * y₂ ≤ p 0 * y 0 + p 1 * y 1 := by
    intro y₁ y₂ h
    have := hmax _ h
    rw [TwoByTwo.dot_two, TwoByTwo.dot_two] at this
    simpa using this
  have hopt : ∀ y₁ ∈ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S},
      p 0 * y₁ + p 1 * twoSectorPPF S y₁ ≤ p 0 * y 0 + p 1 * y 1 := by
    rintro y₁ ⟨y₂, hy₂⟩
    have : twoSectorPPF S y₁ ≤ (p 0 * y 0 + p 1 * y 1 - p 0 * y₁) / p 1 := by
      refine csSup_le ⟨y₂, hy₂⟩ fun v hv => ?_
      rw [le_div_iff₀ hp₂]
      linarith [hsec y₁ v hv]
    rw [le_div_iff₀ hp₂] at this
    linarith
  refine ⟨le_antisymm (le_csSup (hbdd _) (by rw [Set.mem_ofPred_eq, hyv]; exact hy)) ?_, hopt⟩
  have := hopt (y 0) ⟨y 1, by rw [hyv]; exact hy⟩
  have h2 : p 1 * twoSectorPPF S (y 0) ≤ p 1 * y 1 := by linarith
  exact le_of_mul_le_mul_left h2 hp₂

/-- Feenstra, (1.3), p. 6: at a GDP-maximising point `y` with `p₂ > 0`, if `y₁` is interior to the
domain of the frontier `h` and `h` is differentiable there, then `p₁ + p₂ ∂h/∂y₁ = 0`, i.e. the
relative price equals the slope of the PPF, `p = p₁/p₂ = -∂h/∂y₁`. -/
theorem equation_1_3 {S : Set (Fin 2 → ℝ)} {p y : Fin 2 → ℝ} {h' : ℝ}
    (hbdd : ∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ S}) (hp₂ : 0 < p 1) (hy : y ∈ S)
    (hmax : ∀ y' ∈ S, p ⬝ᵥ y' ≤ p ⬝ᵥ y)
    (hint : {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S} ∈ 𝓝 (y 0))
    (hh : HasDerivAt (twoSectorPPF S) h' (y 0)) :
    p 0 + p 1 * h' = 0 ∧ p 0 / p 1 = -h' := by
  obtain ⟨hfr, hopt⟩ := twoSector_gdp_substitution hbdd hp₂ hy hmax
  have hloc : IsLocalMax (fun y₁ => p 0 * y₁ + p 1 * twoSectorPPF S y₁) (y 0) := by
    filter_upwards [hint] with y₁ hy₁
    rw [← hfr]
    exact hopt y₁ hy₁
  have hd : HasDerivAt (fun y₁ => p 0 * y₁ + p 1 * twoSectorPPF S y₁) (p 0 * 1 + p 1 * h') (y 0) :=
    ((hasDerivAt_id (y 0)).const_mul (p 0)).add (hh.const_mul (p 1))
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [mul_one] at h0
  refine ⟨h0, ?_⟩
  rw [div_eq_iff hp₂.ne']
  linarith

/-- `(update p i t)·y = p·y + (t - pᵢ) yᵢ`. -/
theorem twoSector_update_dot (p y : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    Function.update p i t ⬝ᵥ y = p ⬝ᵥ y + (t - p i) * y i := by
  rw [TwoByTwo.dot_two, TwoByTwo.dot_two]
  fin_cases i
  · simp; ring
  · simp; ring

/-- Feenstra, (1.4), p. 7: `∂G/∂pᵢ = yᵢ`. If `y ∈ S` attains the GDP function at `p` (and `S` is
bounded in every price direction), then wherever `G` has a partial derivative in `pᵢ` it equals
the output `yᵢ` (envelope theorem: `G(p') - p'·y ≥ 0` with equality at `p' = p`). -/
theorem equation_1_4 {S : Set (Fin 2 → ℝ)} {p y : Fin 2 → ℝ} (i : Fin 2) {d : ℝ}
    (hbdd : ∀ q : Fin 2 → ℝ, BddAbove ((fun y => q ⬝ᵥ y) '' S)) (hy : y ∈ S)
    (hmax : twoSectorGDP S p = p ⬝ᵥ y)
    (hd : HasDerivAt (fun t => twoSectorGDP S (Function.update p i t)) d (p i)) : d = y i := by
  have hlin : HasDerivAt (fun t => Function.update p i t ⬝ᵥ y) (y i) (p i) := by
    have : (fun t => Function.update p i t ⬝ᵥ y) = fun t => p ⬝ᵥ y + (t - p i) * y i := by
      funext t; exact twoSector_update_dot p y i t
    rw [this]
    have := (((hasDerivAt_id (p i)).sub_const (p i)).mul_const (y i)).const_add (p ⬝ᵥ y)
    simpa using this
  have hmin : IsLocalMin (fun t => twoSectorGDP S (Function.update p i t) -
      Function.update p i t ⬝ᵥ y) (p i) := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.update_eq_self, hmax, sub_self, sub_nonneg]
    exact le_csSup (hbdd _) ⟨y, hy, rfl⟩
  have := hmin.hasDerivAt_eq_zero (hd.sub hlin)
  linarith

/-- Non-vacuity of `equation_1_4`: for a one-point production set `S = {y}` the GDP function is
`G(p) = p·y`, which attains at `y` and has `∂G/∂p₁ = y₁`. -/
theorem equation_1_4_instance (p y : Fin 2 → ℝ) :
    (∀ q : Fin 2 → ℝ, BddAbove ((fun y' => q ⬝ᵥ y') '' {y})) ∧
      twoSectorGDP {y} p = p ⬝ᵥ y ∧
      HasDerivAt (fun t => twoSectorGDP {y} (Function.update p 0 t)) (y 0) (p 0) := by
  have hG : ∀ q, twoSectorGDP {y} q = q ⬝ᵥ y := fun q => by
    simp [twoSectorGDP]
  refine ⟨fun q => by simp, hG p, ?_⟩
  simp only [hG]
  have : (fun t => Function.update p 0 t ⬝ᵥ y) = fun t => p ⬝ᵥ y + (t - p 0) * y 0 := by
    funext t; exact twoSector_update_dot p y 0 t
  rw [this]
  have := (((hasDerivAt_id (p 0)).sub_const (p 0)).mul_const (y 0)).const_add (p ⬝ᵥ y)
  simpa using this

/-- Feenstra, (1.4), p. 7, the book's computation for `i = 1`: if outputs `y₁(p₁)`, `y₂(p₁) =
h(y₁(p₁))` move along the frontier and satisfy the first-order condition (1.3),
`p₁ + p₂h'(y₁) = 0`, then `p₁dy₁ + p₂dy₂ = 0` and `∂(p₁y₁ + p₂y₂)/∂p₁ = y₁`. -/
theorem equation_1_4_envelope_one {Y₁ Y₂ h : ℝ → ℝ} {Y₁' h' t p₂ : ℝ}
    (hY₁ : HasDerivAt Y₁ Y₁' t) (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) (hh : HasDerivAt h h' (Y₁ t))
    (hfoc : t + p₂ * h' = 0) :
    t * Y₁' + p₂ * (h' * Y₁') = 0 ∧ HasDerivAt (fun s => s * Y₁ s + p₂ * Y₂ s) (Y₁ t) t := by
  have hbr : t * Y₁' + p₂ * (h' * Y₁') = 0 := by linear_combination Y₁' * hfoc
  refine ⟨hbr, ?_⟩
  have e : (fun s => s * Y₁ s + p₂ * Y₂ s) = fun s => s * Y₁ s + p₂ * h (Y₁ s) := by
    funext s; rw [hY₂]
  rw [e]
  have := ((hasDerivAt_id t).mul hY₁).add ((hh.comp t hY₁).const_mul p₂)
  refine this.congr_deriv ?_
  simp only [id]
  linarith

/-- Feenstra, (1.4), p. 7, the book's computation for `i = 2`: with the first-order condition
`p₁ + p₂h'(y₁) = 0` at `p₂ = t`, `∂(p₁y₁ + p₂y₂)/∂p₂ = y₂`. -/
theorem equation_1_4_envelope_two {Y₁ Y₂ h : ℝ → ℝ} {Y₁' h' t p₁ : ℝ}
    (hY₁ : HasDerivAt Y₁ Y₁' t) (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) (hh : HasDerivAt h h' (Y₁ t))
    (hfoc : p₁ + t * h' = 0) :
    p₁ * Y₁' + t * (h' * Y₁') = 0 ∧ HasDerivAt (fun s => p₁ * Y₁ s + s * Y₂ s) (Y₂ t) t := by
  have hbr : p₁ * Y₁' + t * (h' * Y₁') = 0 := by linear_combination Y₁' * hfoc
  refine ⟨hbr, ?_⟩
  have e : (fun s => p₁ * Y₁ s + s * Y₂ s) = fun s => p₁ * Y₁ s + s * h (Y₁ s) := by
    funext s; rw [hY₂]
  rw [e]
  have := (hY₁.const_mul p₁).add ((hasDerivAt_id t).mul (hh.comp t hY₁))
  refine this.congr_deriv ?_
  simp only [id, Function.comp_apply, hY₂]
  linarith

/-- Non-vacuity of `twoSector_invisibleHand`: in MWG's Leontief model with endowments `(3, 3)` and
prices `(3, 3)`, the competitive outputs `(1, 1)` give `G = 6`. -/
theorem twoSector_gdp_instance : twoSectorGDP (twoSectorPPS leontiefModel.f 3 3) ![3, 3] = 6 := by
  have h := leontief_instances.2.2.1
  rw [twoSector_gdp_eq_competitive (fun i => by fin_cases i <;> norm_num)
    leontiefModel_isModel.f_nonneg h]
  rw [TwoByTwo.dot_two]
  norm_num [leontiefModel]

/-- The triangle `{y ≥ 0 : y₁ + y₂ ≤ 1}` (the Ricardian set with `a₁ = a₂ = L = 1`), used for
instances. -/
def twoSectorExampleTriangle : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1}

/-- The frontier of `twoSectorExampleTriangle` is `h(y₁) = 1 - y₁` on `[0, 1]`. -/
theorem twoSectorExampleTriangle_ppf {y₁ : ℝ} (h0 : 0 ≤ y₁) (h1 : y₁ ≤ 1) :
    twoSectorPPF twoSectorExampleTriangle y₁ = 1 - y₁ := by
  have e : {y₂ | ![y₁, y₂] ∈ twoSectorExampleTriangle} = Set.Icc 0 (1 - y₁) := by
    ext y₂
    simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_Icc]
    constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h3⟩; exact ⟨h0, h2, by linarith⟩
  rw [twoSectorPPF, e, csSup_Icc (by linarith)]

/-- Non-vacuity of `twoSectorPPF_concaveOn` and `equation_1_3`: the triangle is convex with
bounded sections; at `p = (1, 1)` the point `(1/2, 1/2)` maximises GDP, `1/2` is interior to the
frontier's domain, and `h'(1/2) = -1 = -p₁/p₂`. -/
theorem twoSector_ppf_instance :
    Convex ℝ twoSectorExampleTriangle ∧
      (∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ twoSectorExampleTriangle}) ∧
      ![1 / 2, 1 / 2] ∈ twoSectorExampleTriangle ∧
      (∀ y' ∈ twoSectorExampleTriangle, ![1, 1] ⬝ᵥ y' ≤ ![1, 1] ⬝ᵥ ![1 / 2, 1 / 2]) ∧
      {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ twoSectorExampleTriangle} ∈ 𝓝 (1 / 2 : ℝ) ∧
      HasDerivAt (twoSectorPPF twoSectorExampleTriangle) (-1) (1 / 2) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ⊆ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ twoSectorExampleTriangle} := by
    intro y₁ hy
    refine ⟨0, ?_⟩
    simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨hy.1.le, le_rfl, by linarith [hy.2]⟩
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, fun y₁ => ⟨1, fun y₂ hy => ?_⟩, ?_, fun y' hy' => ?_,
    Filter.mem_of_superset hnhds hIoo, ?_⟩
  · rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
    simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith
  · simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy
    linarith [hy.1, hy.2.2]
  · simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · obtain ⟨-, -, h⟩ := hy'
    rw [TwoByTwo.dot_two, TwoByTwo.dot_two]
    norm_num
    linarith
  · have h : HasDerivAt (fun y₁ : ℝ => 1 - y₁) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y₁ hy
    exact twoSectorExampleTriangle_ppf hy.1.le hy.2.le

end Feenstra.TwoSectorModels
