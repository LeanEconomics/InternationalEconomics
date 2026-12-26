/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.QualityChoice

/-!
# CES demands and multiproduct markups (Feenstra, Ch. 8, pp. 266–267; Problem 8.3)

CES utility `∑ᵢ aᵢcᵢ^θ`, `θ = (σ − 1)/σ` (Problem 8.3), has demands
`cᵢ = (aᵢ/pᵢ)^σ I / ∑ₖ (aₖ/pₖ)^σ pₖ` (`cesDemand`; `cesDemand_eq_book` rewrites it as
`aᵢ^σ pᵢ^(−σ) I / ∑ₖ aₖ^σ pₖ^(1−σ)`). With `aᵢ = 1`, prices `q` and demands `d` this is the
quality-adjusted system of (8.2)–(8.3).

* `cesDemand_budget`; `problem_8_3_a`: the demands exhaust the budget and maximise utility.
* `ces_deriv`: `∂cᵢ/∂pⱼ = −σ·[i = j]·cᵢ/pᵢ − (1 − σ)cᵢcⱼ/I`; `problem_8_3_b`: symmetry
  `∂cᵢ/∂pⱼ = ∂cⱼ/∂pᵢ`.
* `equation_8_9` (= `problem_8_3_c`, corrected): for a firm selling the goods `F ∋ i`,
  `−∑_{j∈F} ∂ln cᵢ/∂ln pⱼ = σ + (1 − σ)∑_{j∈F} pⱼcⱼ/I`;
  `problem_8_3_c_printed_false`: the printed right side `∑ⱼ pⱼcᵢ/I` is wrong.
* `ces_markup_exists`, `ces_markup_mono`: the markup `μ = ε/(ε − 1)` solving (8.8)–(8.9) exists
  when the firm's share is below one, and rises with the share (p. 267).
* `ces_markup_foc`: with `qⱼ = μκⱼ` for all of the firm's goods the derivative of the firm's
  profit `∑_{j∈F} (qⱼ − κⱼ)dⱼ(q)` in each own price is zero; `equation_8_10`: so the prices
  `pᵢ = μgᵢ(zᵢ)` satisfy the first-order conditions (8.6).
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι : Type*} [Fintype ι]

/-- Feenstra, Problem 8.3(a): the CES price aggregate `∑ₖ (aₖ/pₖ)^σ pₖ` (`= ∑ₖ aₖ^σ pₖ^(1−σ)`). -/
noncomputable def cesPriceSum (σ : ℝ) (a p : ι → ℝ) : ℝ := ∑ k, (a k / p k) ^ σ * p k

/-- Feenstra, Problem 8.3(a): CES demands `cᵢ = (aᵢ/pᵢ)^σ I / ∑ₖ (aₖ/pₖ)^σ pₖ`. -/
noncomputable def cesDemand (σ : ℝ) (a : ι → ℝ) (I : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  (a i / p i) ^ σ * I / cesPriceSum σ a p

theorem cesPriceSum_pos [Nonempty ι] {σ : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) : 0 < cesPriceSum σ a p :=
  Finset.sum_pos (fun k _ => mul_pos (Real.rpow_pos_of_pos (div_pos (ha k) (hp k)) _) (hp k))
    univ_nonempty

/-- Feenstra, Problem 8.3(a): the demands in the book's form `aᵢ^σ pᵢ^(−σ) I/∑ₖ aₖ^σ pₖ^(1−σ)`. -/
theorem cesDemand_eq_book {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i)
    (i : ι) :
    cesDemand σ a I p i = a i ^ σ * p i ^ (-σ) * I / ∑ k, a k ^ σ * p k ^ (1 - σ) := by
  have hw : ∀ k, (a k / p k) ^ σ = a k ^ σ * p k ^ (-σ) := fun k => by
    rw [Real.div_rpow (ha k).le (hp k).le, Real.rpow_neg (hp k).le, div_eq_mul_inv]
  have hs : ∀ k, (a k / p k) ^ σ * p k = a k ^ σ * p k ^ (1 - σ) := fun k => by
    rw [hw, mul_assoc, sub_eq_add_neg, Real.rpow_add (hp k), Real.rpow_one, mul_comm (p k)]
  unfold cesDemand cesPriceSum
  rw [hw i]
  simp only [hs]

/-- Feenstra, Problem 8.3(a): the CES demands exhaust the budget, `∑ pᵢcᵢ = I`. -/
theorem cesDemand_budget [Nonempty ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) : ∑ i, p i * cesDemand σ a I p i = I := by
  have hP := (cesPriceSum_pos (σ := σ) ha hp).ne'
  unfold cesDemand
  have : ∑ i, p i * ((a i / p i) ^ σ * I / cesPriceSum σ a p) =
      (∑ i, (a i / p i) ^ σ * p i) * I / cesPriceSum σ a p := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  unfold cesPriceSum at hP ⊢
  rw [mul_div_right_comm, div_self hP, one_mul]

/-- The tangent-line bound for `x ↦ x^θ`, `0 < θ < 1`: `c^θ ≤ c₀^θ + θc₀^(θ−1)(c − c₀)`. -/
theorem ces_rpow_tangent {θ c c0 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 ≤ c) (hc0 : 0 < c0) :
    c ^ θ ≤ c0 ^ θ + θ * c0 ^ (θ - 1) * (c - c0) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.2 hθ1.le) hc hc0.le
    (by ring : θ + (1 - θ) = 1)
  have hpos : 0 < c0 ^ (1 - θ) := Real.rpow_pos_of_pos hc0 _
  have hinv : c0 ^ (1 - θ) * c0 ^ (θ - 1) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hθ : c0 ^ θ = c0 * c0 ^ (θ - 1) := by
    conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hc0, Real.rpow_one]
  have hm : 0 < c0 ^ (θ - 1) := Real.rpow_pos_of_pos hc0 _
  have h2 := mul_le_mul_of_nonneg_right h hm.le
  rw [mul_assoc, hinv, mul_one] at h2
  rw [hθ]
  nlinarith

/-- Feenstra, Problem 8.3(a): with `σ > 1`, `aᵢ, pᵢ, I > 0`, the CES demands are nonnegative,
exhaust the budget, and maximise `∑ aᵢcᵢ^θ` (`θ = (σ − 1)/σ`) over the budget set. -/
theorem problem_8_3_a [Nonempty ι] {σ I : ℝ} {a p : ι → ℝ} (hσ : 1 < σ) (hI : 0 < I)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) :
    (0 ≤ cesDemand σ a I p ∧ ∑ i, p i * cesDemand σ a I p i = I) ∧
      ∀ c : ι → ℝ, 0 ≤ c → ∑ i, p i * c i ≤ I →
        ∑ i, a i * c i ^ ((σ - 1) / σ) ≤ ∑ i, a i * cesDemand σ a I p i ^ ((σ - 1) / σ) := by
  have hP := cesPriceSum_pos (σ := σ) ha hp
  set J := I / cesPriceSum σ a p with hJ
  have hJpos : 0 < J := div_pos hI hP
  have hc0 : ∀ i, cesDemand σ a I p i = (a i / p i) ^ σ * J := fun i => by
    unfold cesDemand; rw [hJ]; ring
  have hc0pos : ∀ i, 0 < cesDemand σ a I p i := fun i => by
    rw [hc0]; exact mul_pos (Real.rpow_pos_of_pos (div_pos (ha i) (hp i)) _) hJpos
  refine ⟨⟨fun i => (hc0pos i).le, cesDemand_budget ha hp⟩, fun c hc hb => ?_⟩
  have hσ0 : σ ≠ 0 := by linarith
  set θ := (σ - 1) / σ with hθdef
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one (by linarith)]; linarith
  have hθm : θ - 1 = -(1 / σ) := by rw [hθdef]; field_simp; ring
  set K := J ^ (-(1 / σ)) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hJpos _
  have hmarg : ∀ i, a i * cesDemand σ a I p i ^ (θ - 1) = p i * K := fun i => by
    have hap : 0 < a i / p i := div_pos (ha i) (hp i)
    rw [hc0, hθm, Real.mul_rpow (Real.rpow_pos_of_pos hap _).le hJpos.le, ← Real.rpow_mul hap.le,
      show σ * -(1 / σ) = -1 by field_simp, Real.rpow_neg_one, ← hK, inv_div]
    field_simp [(ha i).ne']
  have hterm : ∀ i, a i * c i ^ θ ≤ a i * cesDemand σ a I p i ^ θ +
      θ * K * (p i * c i - p i * cesDemand σ a I p i) := fun i => by
    have h := ces_rpow_tangent hθ0 hθ1 (hc i) (hc0pos i)
    have h2 := mul_le_mul_of_nonneg_left h (ha i).le
    have e : a i * (cesDemand σ a I p i ^ θ + θ * cesDemand σ a I p i ^ (θ - 1) *
        (c i - cesDemand σ a I p i)) = a i * cesDemand σ a I p i ^ θ +
        θ * (a i * cesDemand σ a I p i ^ (θ - 1)) * (c i - cesDemand σ a I p i) := by ring
    rw [e, hmarg] at h2
    linarith
  calc ∑ i, a i * c i ^ θ
      ≤ ∑ i, (a i * cesDemand σ a I p i ^ θ +
          θ * K * (p i * c i - p i * cesDemand σ a I p i)) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i, a i * cesDemand σ a I p i ^ θ +
          θ * K * (∑ i, p i * c i - ∑ i, p i * cesDemand σ a I p i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ i, a i * cesDemand σ a I p i ^ θ := by
        rw [cesDemand_budget ha hp]
        nlinarith [mul_pos hθ0 hK0]

/-- The derivative of a CES weight: `d/dt (a/t)^σ = −σ(a/t)^σ/t` for `a, t > 0`. -/
theorem ces_weight_hasDerivAt {σ a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun t => (a / t) ^ σ) (-σ * (a / t) ^ σ / t) t := by
  have h1 : HasDerivAt (fun t => a / t) (-(a / t ^ 2)) t := by
    have := (hasDerivAt_inv ht.ne').const_mul a
    convert this using 1
    · funext x; ring
    · ring
  have h2 := h1.rpow_const (p := σ) (Or.inl (div_pos ha ht).ne')
  convert h2 using 1
  rw [Real.rpow_sub_one (div_pos ha ht).ne']
  field_simp

theorem ces_priceSum_hasDerivAt [DecidableEq ι] {σ : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (j : ι) :
    HasDerivAt (fun t => cesPriceSum σ a (Function.update p j t))
      ((1 - σ) * (a j / p j) ^ σ) (p j) := by
  have e : (fun t => cesPriceSum σ a (Function.update p j t)) = fun t =>
      (a j / t) ^ σ * t + ∑ k ∈ univ \ {j}, (a k / p k) ^ σ * p k := by
    funext t
    unfold cesPriceSum
    have : ∀ k, (a k / Function.update p j t k) ^ σ * Function.update p j t k =
        Function.update (fun k => (a k / p k) ^ σ * p k) j ((a j / t) ^ σ * t) k := fun k =>
      Function.apply_update (fun k x => (a k / x) ^ σ * x) p j t k
    simp only [this]
    rw [Finset.sum_update_of_mem (mem_univ j)]
  rw [e]
  have h := ((ces_weight_hasDerivAt (σ := σ) (ha j) (hp j)).mul (hasDerivAt_id' (p j))).add_const
    (∑ k ∈ univ \ {j}, (a k / p k) ^ σ * p k)
  refine h.congr_deriv ?_
  field_simp [(hp j).ne']
  ring

/-- Feenstra, Problem 8.3(b)–(c): the CES demand derivatives
`∂cᵢ/∂pⱼ = −σ·[i = j]·cᵢ/pᵢ − (1 − σ)cᵢcⱼ/I` (for `aₖ, pₖ > 0`, `I ≠ 0`). -/
theorem ces_deriv [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) (i j : ι) :
    HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i)
      ((if i = j then -σ * cesDemand σ a I p i / p i else 0) -
        (1 - σ) * cesDemand σ a I p i * cesDemand σ a I p j / I) (p j) := by
  have : Nonempty ι := ⟨i⟩
  have hP := (cesPriceSum_pos (σ := σ) ha hp).ne'
  have hPd := ces_priceSum_hasDerivAt (σ := σ) ha hp j
  unfold cesDemand
  by_cases hij : i = j
  · subst hij
    have hN : HasDerivAt (fun t => (a i / Function.update p i t i) ^ σ * I)
        (-σ * (a i / p i) ^ σ / p i * I) (p i) := by
      simp only [Function.update_self]
      exact (ces_weight_hasDerivAt (ha i) (hp i)).mul_const I
    have h := hN.div hPd (by simpa using hP)
    simp only [Function.update_eq_self] at h
    convert h using 1
    rw [ite_eq_left rfl]
    field_simp
  · have hN : HasDerivAt (fun t => (a i / Function.update p j t i) ^ σ * I) 0 (p j) := by
      simp only [Function.update_of_ne hij]
      exact hasDerivAt_const _ _
    have h := hN.div hPd (by simpa using hP)
    simp only [Function.update_eq_self] at h
    convert h using 1
    rw [ite_eq_right hij]
    field_simp
    ring

/-- Feenstra, Problem 8.3(b): the CES Marshallian demands have symmetric cross-price derivatives,
`∂cᵢ/∂pⱼ = ∂cⱼ/∂pᵢ` (used for (8.7), p. 266). -/
theorem problem_8_3_b [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) {i j : ι} (hij : i ≠ j) {dij dji : ℝ}
    (h1 : HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i) dij (p j))
    (h2 : HasDerivAt (fun t => cesDemand σ a I (Function.update p i t) j) dji (p i)) :
    dij = dji := by
  rw [h1.unique (ces_deriv ha hp hI i j), h2.unique (ces_deriv ha hp hI j i), ite_eq_right hij,
    ite_eq_right (Ne.symm hij)]
  ring

/-- Feenstra, (8.9), p. 267 (and Problem 8.3(c), corrected): for a firm selling the goods
`F ∋ i`, the sum of own- and cross-price elasticities of `cᵢ` over the firm's goods is
`−∑_{j∈F} ∂ln cᵢ/∂ln pⱼ = σ + (1 − σ)∑_{j∈F} pⱼcⱼ/I`, the same for every `i ∈ F`. -/
theorem equation_8_9 [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) {F : Finset ι} {i : ι} (hi : i ∈ F) {dd : ι → ℝ}
    (hdd : ∀ j ∈ F, HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i) (dd j) (p j)) :
    -∑ j ∈ F, dd j * p j / cesDemand σ a I p i =
      σ + (1 - σ) * ∑ j ∈ F, p j * cesDemand σ a I p j / I := by
  have : Nonempty ι := ⟨i⟩
  have hci : cesDemand σ a I p i ≠ 0 := by
    unfold cesDemand
    exact div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (div_pos (ha i) (hp i)) _).ne' hI)
      (cesPriceSum_pos ha hp).ne'
  have e : ∀ j ∈ F, dd j * p j / cesDemand σ a I p i =
      (if i = j then -σ else 0) - (1 - σ) * (p j * cesDemand σ a I p j / I) := fun j hj => by
    rw [(hdd j hj).unique (ces_deriv ha hp hI i j)]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp [(hp i).ne']
    · rw [ite_eq_right hij, ite_eq_right hij]; field_simp; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq F i, ite_eq_left hi,
    ← Finset.mul_sum]
  ring

/-- Feenstra, Problem 8.3(c) as stated in the problem: the same identity, `F` the firm's goods. -/
theorem problem_8_3_c [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) {F : Finset ι} {i : ι} (hi : i ∈ F) {dd : ι → ℝ}
    (hdd : ∀ j ∈ F, HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i) (dd j) (p j)) :
    -∑ j ∈ F, dd j * p j / cesDemand σ a I p i =
      σ + (1 - σ) * ∑ j ∈ F, p j * cesDemand σ a I p j / I :=
  equation_8_9 ha hp hI hi hdd

/-- Feenstra, Problem 8.3(c), p. 298, as printed: the right side `σ + (1 − σ)∑ⱼ pⱼcᵢ/I` is false.
Instance: two goods (both sold by the firm), `σ = 2`, `a = 1`, `p = (1, 2)`, `I = 1`; then
`c₁ = 2/3`, the elasticity sum is `1` and the printed right side is `0`. -/
theorem problem_8_3_c_printed_false :
    ¬ ∀ (σ I : ℝ) (a p dd : Fin 2 → ℝ), 0 < I → (∀ i, 0 < a i) → (∀ i, 0 < p i) →
      (∀ j, HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) 0) (dd j) (p j)) →
        -∑ j, dd j * p j / cesDemand σ a I p 0 =
          σ + (1 - σ) * ∑ j, p j * cesDemand σ a I p 0 / I := by
  intro h
  set p : Fin 2 → ℝ := ![1, 2] with hpdef
  have hp : ∀ i, 0 < p i := fun i => by fin_cases i <;> simp [hpdef]
  have ha : ∀ i : Fin 2, 0 < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hdd := fun j => ces_deriv (σ := 2) (I := 1) ha hp one_ne_zero 0 j
  have h1 := h 2 1 (fun _ => 1) p _ one_pos ha hp hdd
  have h2 := equation_8_9 (F := univ) ha hp one_ne_zero (mem_univ 0) (fun j _ => hdd j)
  rw [h2] at h1
  have hc : cesDemand 2 (fun _ => (1 : ℝ)) 1 p 0 = 2 / 3 := by
    unfold cesDemand cesPriceSum
    simp [hpdef, Fin.sum_univ_two]
    norm_num
  have hc1 : cesDemand 2 (fun _ => (1 : ℝ)) 1 p 1 = 1 / 6 := by
    unfold cesDemand cesPriceSum
    simp [hpdef, Fin.sum_univ_two]
    norm_num
  simp only [Fin.sum_univ_two, hc, hc1] at h1
  simp [hpdef] at h1
  norm_num at h1

/-- Feenstra, (8.8)–(8.9), p. 267: with `σ > 1` and firm share `S < 1`, the elasticity sum is
`ε = σ + (1 − σ)S > 1`, and `μ = ε/(ε − 1) > 1` solves `((μ − 1)/μ)·ε = 1`. -/
theorem ces_markup_exists {σ S : ℝ} (hσ : 1 < σ) (hS : S < 1) :
    1 < σ + (1 - σ) * S ∧
      ((σ + (1 - σ) * S) / (σ + (1 - σ) * S - 1) - 1) /
          ((σ + (1 - σ) * S) / (σ + (1 - σ) * S - 1)) * (σ + (1 - σ) * S) = 1 ∧
      1 < (σ + (1 - σ) * S) / (σ + (1 - σ) * S - 1) := by
  have hε : 1 < σ + (1 - σ) * S := by nlinarith
  have h1 : 0 < σ + (1 - σ) * S - 1 := by linarith
  refine ⟨hε, ?_, ?_⟩
  · field_simp; ring
  · rw [lt_div_iff₀ h1]; linarith

/-- Feenstra, p. 267: as the firm's market share `S` grows the elasticity sum falls and the
markup `μ = ε/(ε − 1)` rises. -/
theorem ces_markup_mono {σ S₁ S₂ : ℝ} (hσ : 1 < σ) (h12 : S₁ < S₂) (h2 : S₂ < 1) :
    σ + (1 - σ) * S₂ < σ + (1 - σ) * S₁ ∧
      (σ + (1 - σ) * S₁) / (σ + (1 - σ) * S₁ - 1) <
        (σ + (1 - σ) * S₂) / (σ + (1 - σ) * S₂ - 1) := by
  have hε1 : 0 < σ + (1 - σ) * S₁ - 1 := by nlinarith
  have hε2 : 0 < σ + (1 - σ) * S₂ - 1 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [div_lt_div_iff₀ hε1 hε2]
  nlinarith

/-- Feenstra, (8.6)–(8.10), pp. 266–267 (CES case): if the firm selling the goods `F` sets
`qⱼ = μκⱼ` for all `j ∈ F`, with `μ` solving `((μ − 1)/μ)(σ + (1 − σ)S) = 1`, `S` the firm's
share `∑_{j∈F} qⱼdⱼ/I`, then the derivative of its profit `∑_{j∈F} (qⱼ − κⱼ)dⱼ(q)` in each own
price `qᵢ` is zero: the first-order conditions (8.6) hold. Demands `d` are CES (weights `a`). -/
theorem ces_markup_foc [DecidableEq ι] {σ I μ : ℝ} {a q κ : ι → ℝ} {F : Finset ι} {i : ι}
    (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (hI : I ≠ 0) (hμ0 : μ ≠ 0)
    (hμ : (μ - 1) / μ * (σ + (1 - σ) * ∑ j ∈ F, q j * cesDemand σ a I q j / I) = 1)
    (hprice : ∀ j ∈ F, q j = μ * κ j) :
    HasDerivAt
      (fun t => ∑ j ∈ F,
        (Function.update q i t j - κ j) * cesDemand σ a I (Function.update q i t) j)
      0 (q i) := by
  set d := cesDemand σ a I q with hd
  have hterm : ∀ j ∈ F, HasDerivAt
      (fun t => (Function.update q i t j - κ j) * cesDemand σ a I (Function.update q i t) j)
      ((if j = i then d i + (q i - κ i) * (-σ * d i / q i) else 0) -
        (1 - σ) * d i / I * ((q j - κ j) * d j)) (q i) := fun j _ => by
    have hD := ces_deriv (σ := σ) ha hq hI j i
    by_cases hji : j = i
    · subst hji
      have hu : HasDerivAt (fun t => Function.update q j t j - κ j) 1 (q j) := by
        simp only [Function.update_self]; exact (hasDerivAt_id _).sub_const _
      convert hu.mul hD using 1
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Function.update_self, Function.update_eq_self, hd]
      ring
    · have hu : HasDerivAt (fun t => Function.update q i t j - κ j) 0 (q i) := by
        simp only [Function.update_of_ne hji]; exact hasDerivAt_const _ _
      convert hu.mul hD using 1
      rw [ite_eq_right hji, ite_eq_right hji]
      simp only [Function.update_of_ne hji, Function.update_eq_self, hd]
      ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' F i, ite_eq_left hi, ← Finset.mul_sum]
  have hκ : ∀ j ∈ F, κ j = q j / μ := fun j hj => by rw [hprice j hj]; field_simp
  have hs : ∑ j ∈ F, (q j - κ j) * d j = (μ - 1) / μ * ∑ j ∈ F, q j * d j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hκ j hj]; field_simp
  have hqi : q i ≠ 0 := (hq i).ne'
  rw [hs, hκ i hi]
  have hμ' : (μ - 1) / μ * (σ + (1 - σ) * ((∑ j ∈ F, q j * d j) / I)) = 1 := by
    rw [Finset.sum_div]; exact hμ
  have e : d i + (q i - q i / μ) * (-σ * d i / q i) -
      (1 - σ) * d i / I * ((μ - 1) / μ * ∑ j ∈ F, q j * d j) =
      d i * (1 - (μ - 1) / μ * (σ + (1 - σ) * ((∑ j ∈ F, q j * d j) / I))) := by
    field_simp
    ring
  rw [e, hμ']
  ring

/-- Feenstra, (8.10), p. 267: in the CES case the prices `pᵢ = μgᵢ(zᵢ)` (common markup `μ` from
(8.8)–(8.9)) satisfy the multiproduct first-order conditions (8.6): with `qⱼ = pⱼ/f(zⱼ)` and
`κⱼ = gⱼ(zⱼ)/f(zⱼ)` the derivative of the firm's profit in each own price is zero. -/
theorem equation_8_10 [DecidableEq ι] {σ I μ : ℝ} {a p g fz : ι → ℝ} {F : Finset ι} {i : ι}
    (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hfz : ∀ i, 0 < fz i) (hp : ∀ i, 0 < p i) (hI : I ≠ 0)
    (hμ0 : μ ≠ 0)
    (hμ : (μ - 1) / μ *
      (σ + (1 - σ) * ∑ j ∈ F, (p j / fz j) * cesDemand σ a I (fun k => p k / fz k) j / I) = 1)
    (hprice : ∀ j ∈ F, p j = μ * g j) :
    HasDerivAt
      (fun t => ∑ j ∈ F, (Function.update (fun k => p k / fz k) i t j - g j / fz j) *
        cesDemand σ a I (Function.update (fun k => p k / fz k) i t) j)
      0 (p i / fz i) :=
  ces_markup_foc (q := fun k => p k / fz k) hi ha (fun k => div_pos (hp k) (hfz k)) hI hμ0 hμ
    fun j hj => by rw [hprice j hj]; ring

end Feenstra.QuotasSubsidies
