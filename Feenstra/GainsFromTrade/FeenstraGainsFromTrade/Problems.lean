/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGainsFromTrade.TariffReform

/-!
# Samuelson's social utility (6.20) and Problems 6.1–6.3 (Feenstra, pp. 206–208)

* `samuelsonSocialUtility`: `φ(c) = sup {W(u¹(c¹), …, uᴴ(cᴴ)) : cʰ ≥ 0, ∑ cʰ ≤ c}` (6.20).
  `equation_6_20_monotone`: `φ` is nondecreasing. `equation_6_20_quasiconcave`: `φ` is
  quasi-concave when `W` is nondecreasing and quasi-concave and the `uʰ` are concave.
  `samuelsonSocialUtility_not_quasiconcave`: quasi-concave (even strictly increasing) `uʰ` do not
  suffice: an example with two goods, two consumers, `W = u¹ + u²` and
  `uʰ(c) = (linear)²` where `φ` is not quasi-concave.
* `problem_6_1`: with the Leontief welfare function `W(u) = minₕ uʰ/aʰ`, starting from an optimum
  with equal ratios, any rise in `W` raises every household's utility;
  `problem_6_1_utilitarian_fails`: with `W = ∑ uʰ` a rise in `W` can lower someone's utility;
  `problem_6_1_instance`: an optimum with equal ratios.
* `problem_6_2_a`, `problem_6_2_b`: Dixit–Norman taxes in a partial tariff reform.
* `problem_6_3`: under trade balance at world prices the reform condition equals
  `p¹·(m¹ − m⁰)`.
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {ι η : Type*} [Fintype ι] [Fintype η]

/-- Feenstra, (6.20), p. 207: the feasible allocations of the total `c`: `cʰ ≥ 0`, `∑ cʰ ≤ c`. -/
def samuelsonFeasible (c : ι → ℝ) : Set (η → ι → ℝ) := {x | (∀ h, 0 ≤ x h) ∧ ∑ h, x h ≤ c}

/-- Feenstra, (6.20), p. 207: Samuelson's social utility function
`φ(c) = max {W(u¹(c¹), …, uᴴ(cᴴ)) : cʰ ≥ 0, ∑ cʰ ≤ c}` (as a supremum). -/
noncomputable def samuelsonSocialUtility (W : (η → ℝ) → ℝ) (u : η → (ι → ℝ) → ℝ) (c : ι → ℝ) :
    ℝ :=
  sSup ((fun x => W fun h => u h (x h)) '' samuelsonFeasible c)

omit [Fintype ι] in
theorem samuelsonFeasible_zero {c : ι → ℝ} (hc : 0 ≤ c) :
    (0 : η → ι → ℝ) ∈ samuelsonFeasible c :=
  ⟨fun _ => le_rfl, by simpa using hc⟩

omit [Fintype ι] in
/-- Feenstra, (6.20), p. 207: `φ` is nondecreasing in the total `c` (more goods enlarge the
feasible set). -/
theorem equation_6_20_monotone {W : (η → ℝ) → ℝ} {u : η → (ι → ℝ) → ℝ} {c c' : ι → ℝ}
    (hc : 0 ≤ c) (hcc : c ≤ c')
    (hbdd : BddAbove ((fun x => W fun h => u h (x h)) '' samuelsonFeasible (η := η) c')) :
    samuelsonSocialUtility W u c ≤ samuelsonSocialUtility W u c' := by
  apply csSup_le_csSup hbdd (Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc⟩)
  rintro _ ⟨x, ⟨hx0, hxs⟩, rfl⟩
  exact ⟨x, ⟨hx0, hxs.trans hcc⟩, rfl⟩

omit [Fintype ι] in
/-- Feenstra, (6.20), p. 207: if `W` is nondecreasing and quasi-concave and every `uʰ` is
concave on `ℝᴺ₊`, then `φ` is quasi-concave: `φ(θc + (1 − θ)c') ≥ min(φ(c), φ(c'))`. -/
theorem equation_6_20_quasiconcave {W : (η → ℝ) → ℝ} {u : η → (ι → ℝ) → ℝ} {c c' : ι → ℝ}
    {θ : ℝ} (hW : Monotone W) (hWq : QuasiconcaveOn ℝ Set.univ W)
    (hu : ∀ h, ConcaveOn ℝ (Set.Ici 0) (u h)) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1)
    (hbdd : BddAbove ((fun x => W fun h => u h (x h)) ''
      samuelsonFeasible (η := η) (θ • c + (1 - θ) • c'))) :
    min (samuelsonSocialUtility W u c) (samuelsonSocialUtility W u c') ≤
      samuelsonSocialUtility W u (θ • c + (1 - θ) • c') := by
  have hθ' : 0 ≤ 1 - θ := by linarith
  have key : ∀ x ∈ samuelsonFeasible (η := η) c, ∀ x' ∈ samuelsonFeasible (η := η) c',
      min (W fun h => u h (x h)) (W fun h => u h (x' h)) ≤
        samuelsonSocialUtility W u (θ • c + (1 - θ) • c') := by
    rintro x ⟨hx0, hxs⟩ x' ⟨hx0', hxs'⟩
    have hfeas : θ • x + (1 - θ) • x' ∈ samuelsonFeasible (η := η) (θ • c + (1 - θ) • c') := by
      refine ⟨fun h => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply]
        exact add_nonneg (smul_nonneg hθ0 (hx0 h)) (smul_nonneg hθ' (hx0' h))
      · simp only [Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
        exact add_le_add (smul_le_smul_of_nonneg_left hxs hθ0)
          (smul_le_smul_of_nonneg_left hxs' hθ')
    refine le_trans ?_ (le_csSup hbdd ⟨_, hfeas, rfl⟩)
    have hmin := (quasiconcaveOn_iff_min_le.mp hWq).2 (Set.mem_univ (fun h => u h (x h)))
      (Set.mem_univ (fun h => u h (x' h))) hθ0 hθ' (by ring)
    refine hmin.trans (hW fun h => ?_)
    have := (hu h).2 (show x h ∈ Set.Ici 0 from hx0 h) (show x' h ∈ Set.Ici 0 from hx0' h) hθ0
      hθ' (by ring)
    simpa [smul_eq_mul] using this
  by_contra hlt
  push Not at hlt
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc⟩) (lt_of_lt_of_le hlt (min_le_left _ _))
  obtain ⟨_, ⟨x', hx', rfl⟩, hxlt'⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc'⟩) (lt_of_lt_of_le hlt (min_le_right _ _))
  exact absurd (key x hx x' hx') (not_le.mpr (lt_min hxlt hxlt'))

/-! ### `φ` need not be quasi-concave with merely quasi-concave `uʰ` -/

/-- Counterexample data: `u¹(c) = (2c₁ + c₂)²`, `u²(c) = (c₁ + 2c₂)²` (strictly increasing and
quasi-concave on `ℝ²₊`, not concave). -/
def samuelsonCexU (h : Fin 2) (c : Fin 2 → ℝ) : ℝ :=
  if h = 0 then (2 * c 0 + c 1) ^ 2 else (c 0 + 2 * c 1) ^ 2

/-- Counterexample data: the utilitarian `W(u) = u¹ + u²` (nondecreasing, linear). -/
def samuelsonCexW (U : Fin 2 → ℝ) : ℝ := U 0 + U 1

theorem samuelsonCex_sq_quasiconcave (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    QuasiconcaveOn ℝ (Set.Ici (0 : Fin 2 → ℝ)) (fun c => (α * c 0 + β * c 1) ^ 2) := by
  refine quasiconcaveOn_iff_min_le.mpr ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ α * x 0 + β * x 1 :=
    add_nonneg (mul_nonneg hα (hx 0)) (mul_nonneg hβ (hx 1))
  have hy0 : 0 ≤ α * y 0 + β * y 1 :=
    add_nonneg (mul_nonneg hα (hy 0)) (mul_nonneg hβ (hy 1))
  have hlin : α * (a • x + b • y) 0 + β * (a • x + b • y) 1 =
      a * (α * x 0 + β * x 1) + b * (α * y 0 + β * y 1) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  rcases le_total (α * x 0 + β * x 1) (α * y 0 + β * y 1) with hle | hle
  · rw [min_eq_left (pow_le_pow_left₀ hx0 hle 2)]
    have : α * x 0 + β * x 1 ≤ a * (α * x 0 + β * x 1) + b * (α * y 0 + β * y 1) := by
      nlinarith
    exact pow_le_pow_left₀ hx0 this 2
  · rw [min_eq_right (pow_le_pow_left₀ hy0 hle 2)]
    have : α * y 0 + β * y 1 ≤ a * (α * x 0 + β * x 1) + b * (α * y 0 + β * y 1) := by
      nlinarith
    exact pow_le_pow_left₀ hy0 this 2

theorem samuelsonCex_value (x : Fin 2 → Fin 2 → ℝ) :
    samuelsonCexW (fun h => samuelsonCexU h (x h)) =
      (2 * x 0 0 + x 0 1) ^ 2 + (x 1 0 + 2 * x 1 1) ^ 2 := by
  simp [samuelsonCexW, samuelsonCexU]

/-- Feenstra, (6.20) and Figure 6.3, pp. 206–207: with quasi-concave (indeed strictly increasing)
utilities that are not concave, Samuelson's `φ` need not be quasi-concave, so its iso-curves need
not be convex. Here `φ(1, 0) ≥ 4` and `φ(0, 1) ≥ 4` but `φ(1/2, 1/2) ≤ 9/4`. -/
theorem samuelsonSocialUtility_not_quasiconcave :
    Monotone samuelsonCexW ∧ QuasiconcaveOn ℝ Set.univ samuelsonCexW ∧
      (∀ h, QuasiconcaveOn ℝ (Set.Ici 0) (samuelsonCexU h)) ∧
      ¬ (min (samuelsonSocialUtility samuelsonCexW samuelsonCexU ![1, 0])
          (samuelsonSocialUtility samuelsonCexW samuelsonCexU ![0, 1]) ≤
        samuelsonSocialUtility samuelsonCexW samuelsonCexU
          ((1 / 2 : ℝ) • ![1, 0] + (1 - 1 / 2 : ℝ) • ![0, 1])) := by
  refine ⟨fun U V h => add_le_add (h 0) (h 1), ?_, fun h => ?_, ?_⟩
  · refine quasiconcaveOn_iff_min_le.mpr ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [samuelsonCexW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    subst ha'
    rcases le_total (x 0 + x 1) (y 0 + y 1) with hle | hle
    · rw [min_eq_left hle]
      nlinarith [mul_nonneg hb (sub_nonneg.2 hle)]
    · rw [min_eq_right hle]
      nlinarith [mul_nonneg ha (sub_nonneg.2 hle)]
  · obtain rfl | rfl : h = 0 ∨ h = 1 := by fin_cases h <;> simp
    · have e : samuelsonCexU 0 = fun c => (2 * c 0 + 1 * c 1) ^ 2 := by
        funext c
        simp [samuelsonCexU]
      rw [e]
      exact samuelsonCex_sq_quasiconcave 2 1 (by norm_num) (by norm_num)
    · have e : samuelsonCexU 1 = fun c => (1 * c 0 + 2 * c 1) ^ 2 := by
        funext c
        simp [samuelsonCexU]
      rw [e]
      exact samuelsonCex_sq_quasiconcave 1 2 (by norm_num) (by norm_num)
  · -- upper bounds on the three feasible sets
    have hb10 : ∀ x ∈ samuelsonFeasible (η := Fin 2) (![1, 0] : Fin 2 → ℝ),
        samuelsonCexW (fun h => samuelsonCexU h (x h)) ≤ 4 := by
      rintro x ⟨hx0, hxs⟩
      rw [samuelsonCex_value]
      have h0 := hxs 0
      have h1 := hxs 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      have a0 : 0 ≤ x 0 0 := hx0 0 0
      have b0 : 0 ≤ x 0 1 := hx0 0 1
      have a1 : 0 ≤ x 1 0 := hx0 1 0
      have b1 : 0 ≤ x 1 1 := hx0 1 1
      nlinarith
    have hb01 : ∀ x ∈ samuelsonFeasible (η := Fin 2) (![0, 1] : Fin 2 → ℝ),
        samuelsonCexW (fun h => samuelsonCexU h (x h)) ≤ 4 := by
      rintro x ⟨hx0, hxs⟩
      rw [samuelsonCex_value]
      have h0 := hxs 0
      have h1 := hxs 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      have a0 : 0 ≤ x 0 0 := hx0 0 0
      have b0 : 0 ≤ x 0 1 := hx0 0 1
      have a1 : 0 ≤ x 1 0 := hx0 1 0
      have b1 : 0 ≤ x 1 1 := hx0 1 1
      nlinarith
    have hhalf : ∀ x ∈ samuelsonFeasible (η := Fin 2)
        ((1 / 2 : ℝ) • ![1, 0] + (1 - 1 / 2 : ℝ) • ![0, 1] : Fin 2 → ℝ),
        samuelsonCexW (fun h => samuelsonCexU h (x h)) ≤ 9 / 4 := by
      rintro x ⟨hx0, hxs⟩
      rw [samuelsonCex_value]
      have h0 := hxs 0
      have h1 := hxs 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
      have a0 : 0 ≤ x 0 0 := hx0 0 0
      have b0 : 0 ≤ x 0 1 := hx0 0 1
      have a1 : 0 ≤ x 1 0 := hx0 1 0
      have b1 : 0 ≤ x 1 1 := hx0 1 1
      norm_num at h0 h1
      have ht : x 1 0 + 2 * x 1 1 ≤ 3 / 2 - x 0 0 - 2 * x 0 1 := by linarith
      have ht0 : 0 ≤ x 1 0 + 2 * x 1 1 := by linarith
      have hsq : (x 1 0 + 2 * x 1 1) ^ 2 ≤ (3 / 2 - x 0 0 - 2 * x 0 1) ^ 2 :=
        pow_le_pow_left₀ ht0 ht 2
      have hA : x 0 0 ≤ 1 / 2 := by linarith
      have hB : x 0 1 ≤ 1 / 2 := by linarith
      nlinarith [mul_nonneg a0 (sub_nonneg.2 hA), mul_nonneg b0 (sub_nonneg.2 hB),
        mul_nonneg a0 (sub_nonneg.2 hB), mul_nonneg b0 (sub_nonneg.2 hA)]
    have hz : ∀ c : Fin 2 → ℝ, 0 ≤ c →
        ((fun x => samuelsonCexW fun h => samuelsonCexU h (x h)) ''
          samuelsonFeasible (η := Fin 2) c).Nonempty :=
      fun c hc => Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc⟩
    have hφ10 : 4 ≤ samuelsonSocialUtility samuelsonCexW samuelsonCexU ![1, 0] := by
      refine le_csSup ⟨4, ?_⟩ ⟨fun h => if h = 0 then ![1, 0] else 0, ⟨fun h => ?_, ?_⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hb10 x hx
      · fin_cases h <;> simp [Pi.le_def, Fin.forall_fin_two]
      · simp
      · simp [samuelsonCex_value]
        norm_num
    have hφ01 : 4 ≤ samuelsonSocialUtility samuelsonCexW samuelsonCexU ![0, 1] := by
      refine le_csSup ⟨4, ?_⟩ ⟨fun h => if h = 0 then 0 else ![0, 1], ⟨fun h => ?_, ?_⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hb01 x hx
      · fin_cases h <;> simp [Pi.le_def, Fin.forall_fin_two]
      · simp
      · simp [samuelsonCex_value]
        norm_num
    have hφh : samuelsonSocialUtility samuelsonCexW samuelsonCexU
        ((1 / 2 : ℝ) • ![1, 0] + (1 - 1 / 2 : ℝ) • ![0, 1]) ≤ 9 / 4 := by
      refine csSup_le (hz _ ?_) ?_
      · intro j
        fin_cases j <;> norm_num
      · rintro _ ⟨x, hx, rfl⟩
        exact hhalf x hx
    intro hle
    have := le_min hφ10 hφ01
    linarith [hle.trans hφh, this.trans hle]

/-! ### Problem 6.1 -/

/-- Feenstra, Problem 6.1, p. 207: the Leontief social welfare function `W(u) = minₕ uʰ/aʰ`
(Chipman 1987). -/
noncomputable def problem61W [Nonempty η] (a U : η → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun h => U h / a h

/-- Feenstra, Problem 6.1, p. 207: with the Leontief `W` and weights `aʰ > 0`, if the initial
optimum `x` has equal ratios `uʰ(xʰ)/aʰ = φ₁` (which the optimum can be taken to have when
utilities are continuous and strictly increasing), then any allocation `x'` with a higher
welfare `φ₂ = W(u(x')) > φ₁` gives every household strictly higher utility. -/
theorem problem_6_1 [Nonempty η] {a U U' : η → ℝ} {φ₁ : ℝ} (ha : ∀ h, 0 < a h)
    (heq : ∀ h, U h / a h = φ₁) (hrise : φ₁ < problem61W a U') : ∀ h, U h < U' h := by
  intro h
  have hle : problem61W a U' ≤ U' h / a h := Finset.inf'_le _ (Finset.mem_univ h)
  have h1 : U h = a h * φ₁ := by rw [← heq h, mul_div_cancel₀ _ (ha h).ne']
  have h2 : a h * problem61W a U' ≤ U' h := by
    have := mul_le_mul_of_nonneg_left hle (ha h).le
    rwa [mul_div_cancel₀ _ (ha h).ne'] at this
  rw [h1]
  nlinarith [ha h]

/-- Feenstra, Problem 6.1, p. 207: with the utilitarian `W = ∑ uʰ`, a rise in welfare need not
raise everyone's utility: from `(1, 1)` to `(3, 1/2)`. -/
theorem problem_6_1_utilitarian_fails :
    ∑ h : Fin 2, (![1, 1] : Fin 2 → ℝ) h < ∑ h : Fin 2, (![3, 1 / 2] : Fin 2 → ℝ) h ∧
      (![3, 1 / 2] : Fin 2 → ℝ) 1 < (![1, 1] : Fin 2 → ℝ) 1 := by
  norm_num [Fin.sum_univ_two]

/-- Non-vacuity of `problem_6_1`: one good split between two consumers with `uʰ(c) = c` and
weights `a = (1, 1)`; the allocation `(1, 1)` of the total `2` has equal ratios and attains the
maximum of `W` over the feasible allocations. -/
theorem problem_6_1_instance :
    (∀ h : Fin 2, (fun _ => (1 : ℝ)) h / (fun _ => (1 : ℝ)) h = 1) ∧
      problem61W (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) = 1 ∧
      ∀ x : Fin 2 → ℝ, (∀ h, 0 ≤ x h) → x 0 + x 1 ≤ 2 → problem61W (fun _ => 1) x ≤ 1 := by
  refine ⟨fun _ => by norm_num, ?_, fun x _ hx => ?_⟩
  · simp [problem61W]
  · have h0 : problem61W (fun _ => 1) x ≤ x 0 / 1 := Finset.inf'_le _ (Finset.mem_univ 0)
    have h1 : problem61W (fun _ => 1) x ≤ x 1 / 1 := Finset.inf'_le _ (Finset.mem_univ 1)
    rw [div_one] at h0 h1
    linarith

/-! ### Problems 6.2 and 6.3 -/

variable {κ : Type*} [Fintype κ]

/-- Feenstra, Problem 6.2(a), p. 207: with taxes `p⁰ − p¹` on goods and subsidies `w⁰ − w¹` on
factors, consumers face `(p⁰, w⁰)`; with the poll subsidy `R = t⁰·m⁰/H − t¹·m¹/H` plus the rebated
tariff revenue `t¹·m¹/H`, their budget set is the initial one (6.6), so the initial bundles are
affordable. -/
theorem problem_6_2_a (p0 p1 t0 t1 m0 m1 : ι → ℝ) (w0 w1 : κ → ℝ) (H : ℝ) (c : ι → ℝ)
    (v : κ → ℝ) :
    (p1 + (p0 - p1)) ⬝ᵥ c ≤ (w1 + (w0 - w1)) ⬝ᵥ v + (t0 ⬝ᵥ m0 / H - t1 ⬝ᵥ m1 / H) +
        t1 ⬝ᵥ m1 / H ↔
      p0 ⬝ᵥ c ≤ w0 ⬝ᵥ v + t0 ⬝ᵥ m0 / H := by
  simp only [add_sub_cancel]
  constructor <;> intro h <;> linarith

/-- Feenstra, Problem 6.2(b), p. 207: consumers keep their initial choices (`∑ cʰ⁰ = c⁰`,
`∑ vʰ⁰ = v⁰`); the government collects tariffs `t¹·m¹`, taxes `(p⁰ − p¹)·c⁰`, pays subsidies
`(w⁰ − w¹)·v⁰`, the poll subsidies `H·R` and the rebate `t¹·m¹`. Its budget equals the (6.10)
surplus and is nonnegative when `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰) ≥ 0`. -/
theorem problem_6_2_b [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ} {ch : η → ι → ℝ}
    {vh : η → κ → ℝ} (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T)
    (hz0 : gainsProfit p0 w0 y0 v0 = 0) (hmax1 : gainsProfitMax T p1 w1 y1 v1)
    (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1) (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0)
    (hm0 : m0 = c0 - y0) (hcond : 0 ≤ (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0)) :
    0 ≤ t1 ⬝ᵥ m1 + (p0 - p1) ⬝ᵥ c0 - (w0 - w1) ⬝ᵥ v0 -
      Fintype.card η * (t0 ⬝ᵥ m0 / Fintype.card η - t1 ⬝ᵥ m1 / Fintype.card η) - t1 ⬝ᵥ m1 := by
  have h := hcond.trans (equation_6_10 (ch := ch) (vh := vh) (m1 := m1) hT h0 hz0 hmax1 hp0 hp1
    hc hv hm0)
  rw [tariffReform_sum_transfer, hc, hv] at h
  have hH : (Fintype.card η : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card η : ℝ) * (t0 ⬝ᵥ m0 / Fintype.card η - t1 ⬝ᵥ m1 / Fintype.card η) =
      t0 ⬝ᵥ m0 - t1 ⬝ᵥ m1 := by
    field_simp
  rw [e]
  simp only [sub_dotProduct] at h ⊢
  linarith

/-- Feenstra, Problem 6.3, p. 208 (Ju and Krishna 2000a): with trade balanced at world prices,
`p*⁰·m⁰ = 0` and `p*¹·m¹ = 0`, the reform condition `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)` equals
`p¹·(m¹ − m⁰)`: gains are assured when the change in imports is worth a nonnegative amount at the
new domestic prices. -/
theorem problem_6_3 {ps0 ps1 t1 p1 m0 m1 : ι → ℝ} (hp1 : p1 = ps1 + t1) (hb0 : ps0 ⬝ᵥ m0 = 0)
    (hb1 : ps1 ⬝ᵥ m1 = 0) :
    (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) = p1 ⬝ᵥ (m1 - m0) ∧
      (0 ≤ (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) ↔ 0 ≤ p1 ⬝ᵥ (m1 - m0)) := by
  have e : (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) = p1 ⬝ᵥ (m1 - m0) := by
    subst hp1
    simp only [sub_dotProduct, add_dotProduct, dotProduct_sub] at hb0 hb1 ⊢
    linarith
  exact ⟨e, by rw [e]⟩

end Feenstra.GainsFromTrade
