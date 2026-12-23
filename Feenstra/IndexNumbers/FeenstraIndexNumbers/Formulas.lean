/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Index-number formulas: Laspeyres, Paasche, Fisher, Törnqvist

Feenstra, Appendix A, (A.1)–(A.4′), pp. 410–411. Prices and quantities are vectors indexed by a
finite type `ι` (the book's `i = 1, …, N`); superscripts `0, 1` are the two situations.

* `laspeyres` (A.1), `paasche` (A.2), `fisher` (A.3), `expenditureShare`, `tornqvist` (A.4).
* `equation_A_3`: `P_F² = P_L P_P`; `equation_A_4_prime`: the log form of the Törnqvist index.
* `laspeyres_self`, `paasche_self`, `fisher_self`, `tornqvist_self`: `P(p, p, q⁰, q¹) = 1`.
* `laspeyres_smul`, `paasche_smul`, `fisher_smul`, `tornqvist_smul`: linear homogeneity in `p¹`.
* `laspeyres_swap`: `P_L(p¹, p⁰, q¹, q⁰) = 1 / P_P(p⁰, p¹, q⁰, q¹)`;
  `fisher_time_reversal`, `tornqvist_time_reversal`: the time-reversal test.
* `fisher_between`: the Fisher index lies between the Paasche and Laspeyres indexes.
-/

namespace Feenstra.IndexNumbers

variable {ι : Type*} [Fintype ι]

/-- Feenstra, Laspeyres price index (A.1), p. 410: `∑ qᵢ⁰ pᵢ¹ / ∑ qᵢ⁰ pᵢ⁰`. -/
noncomputable def laspeyres (p₀ p₁ q₀ _q₁ : ι → ℝ) : ℝ :=
  (∑ i, q₀ i * p₁ i) / ∑ i, q₀ i * p₀ i

/-- Feenstra, Paasche price index (A.2), p. 410: `∑ qᵢ¹ pᵢ¹ / ∑ qᵢ¹ pᵢ⁰`. -/
noncomputable def paasche (p₀ p₁ _q₀ q₁ : ι → ℝ) : ℝ :=
  (∑ i, q₁ i * p₁ i) / ∑ i, q₁ i * p₀ i

/-- Feenstra, Fisher ideal price index (A.3), p. 411: `(P_L P_P)^{1/2}`. -/
noncomputable def fisher (p₀ p₁ q₀ q₁ : ι → ℝ) : ℝ :=
  Real.sqrt (laspeyres p₀ p₁ q₀ q₁ * paasche p₀ p₁ q₀ q₁)

/-- Expenditure share `sᵢ = pᵢ qᵢ / ∑ⱼ pⱼ qⱼ` (Feenstra, p. 411). -/
noncomputable def expenditureShare (p q : ι → ℝ) (i : ι) : ℝ :=
  p i * q i / ∑ j, p j * q j

/-- Feenstra, Törnqvist price index (A.4), p. 411: `∏ (pᵢ¹/pᵢ⁰)^{(sᵢ⁰ + sᵢ¹)/2}`. -/
noncomputable def tornqvist (p₀ p₁ q₀ q₁ : ι → ℝ) : ℝ :=
  ∏ i, (p₁ i / p₀ i) ^ ((expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) / 2)

/-- Spending is positive at strictly positive prices and semipositive quantities. -/
lemma indexNumbers_spend_pos {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∃ i, 0 < q i) : 0 < ∑ i, q i * p i := by
  obtain ⟨k, hk⟩ := hq'
  have hle : q k * p k ≤ ∑ i, q i * p i :=
    Finset.single_le_sum (f := fun i => q i * p i)
      (fun i _ => mul_nonneg (hq i) (hp i).le) (Finset.mem_univ k)
  exact lt_of_lt_of_le (mul_pos hk (hp k)) hle

/-- Expenditure shares sum to one when spending is nonzero. -/
lemma expenditureShare_sum {p q : ι → ℝ} (h : ∑ j, p j * q j ≠ 0) :
    ∑ i, expenditureShare p q i = 1 := by
  unfold expenditureShare
  rw [← Finset.sum_div, div_self h]

/-- Feenstra (A.3), p. 411: the square of the Fisher index is `P_L P_P`. -/
theorem equation_A_3 (p₀ p₁ q₀ q₁ : ι → ℝ)
    (h : 0 ≤ laspeyres p₀ p₁ q₀ q₁ * paasche p₀ p₁ q₀ q₁) :
    fisher p₀ p₁ q₀ q₁ ^ 2 = laspeyres p₀ p₁ q₀ q₁ * paasche p₀ p₁ q₀ q₁ := by
  unfold fisher
  exact Real.sq_sqrt h

/-- Feenstra (A.4′), p. 411: `ln P_T = ∑ ½ (sᵢ⁰ + sᵢ¹) ln(pᵢ¹/pᵢ⁰)` for positive prices. -/
theorem equation_A_4_prime (p₀ p₁ q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) :
    Real.log (tornqvist p₀ p₁ q₀ q₁) =
      ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
        Real.log (p₁ i / p₀ i) := by
  unfold tornqvist
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (div_pos (hp₁ i) (hp₀ i)) _).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_rpow (div_pos (hp₁ i) (hp₀ i))]
  ring

/-- The Törnqvist index is positive at positive prices. -/
lemma tornqvist_pos (p₀ p₁ q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) :
    0 < tornqvist p₀ p₁ q₀ q₁ :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (div_pos (hp₁ i) (hp₀ i)) _

/-- The Törnqvist index is the exponential of its log form (A.4′). -/
lemma tornqvist_eq_exp (p₀ p₁ q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) :
    tornqvist p₀ p₁ q₀ q₁ =
      Real.exp (∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
        Real.log (p₁ i / p₀ i)) := by
  rw [← equation_A_4_prime p₀ p₁ q₀ q₁ hp₀ hp₁, Real.exp_log (tornqvist_pos _ _ _ _ hp₀ hp₁)]

/-- Feenstra, p. 410: the Laspeyres index equals one when prices do not change. -/
theorem laspeyres_self (p q₀ q₁ : ι → ℝ) (h : ∑ i, q₀ i * p i ≠ 0) :
    laspeyres p p q₀ q₁ = 1 :=
  div_self h

/-- Feenstra, p. 410: the Paasche index equals one when prices do not change. -/
theorem paasche_self (p q₀ q₁ : ι → ℝ) (h : ∑ i, q₁ i * p i ≠ 0) :
    paasche p p q₀ q₁ = 1 :=
  div_self h

/-- Feenstra, p. 411: the Fisher index equals one when prices do not change. -/
theorem fisher_self (p q₀ q₁ : ι → ℝ) (h₀ : ∑ i, q₀ i * p i ≠ 0)
    (h₁ : ∑ i, q₁ i * p i ≠ 0) : fisher p p q₀ q₁ = 1 := by
  unfold fisher
  rw [laspeyres_self p q₀ q₁ h₀, paasche_self p q₀ q₁ h₁, mul_one, Real.sqrt_one]

/-- Feenstra, p. 411: the Törnqvist index equals one when prices do not change. -/
theorem tornqvist_self (p q₀ q₁ : ι → ℝ) (hp : ∀ i, 0 < p i) :
    tornqvist p p q₀ q₁ = 1 := by
  unfold tornqvist
  refine Finset.prod_eq_one fun i _ => ?_
  rw [div_self (hp i).ne', Real.one_rpow]

/-- The Laspeyres index is linearly homogeneous in the comparison prices `p¹`. -/
theorem laspeyres_smul (p₀ p₁ q₀ q₁ : ι → ℝ) (c : ℝ) :
    laspeyres p₀ (fun i => c * p₁ i) q₀ q₁ = c * laspeyres p₀ p₁ q₀ q₁ := by
  unfold laspeyres
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Paasche index is linearly homogeneous in the comparison prices `p¹`. -/
theorem paasche_smul (p₀ p₁ q₀ q₁ : ι → ℝ) (c : ℝ) :
    paasche p₀ (fun i => c * p₁ i) q₀ q₁ = c * paasche p₀ p₁ q₀ q₁ := by
  unfold paasche
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Fisher index is linearly homogeneous in the comparison prices `p¹` (for `c ≥ 0`). -/
theorem fisher_smul (p₀ p₁ q₀ q₁ : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    fisher p₀ (fun i => c * p₁ i) q₀ q₁ = c * fisher p₀ p₁ q₀ q₁ := by
  unfold fisher
  rw [laspeyres_smul, paasche_smul,
    show c * laspeyres p₀ p₁ q₀ q₁ * (c * paasche p₀ p₁ q₀ q₁) =
      (c * c) * (laspeyres p₀ p₁ q₀ q₁ * paasche p₀ p₁ q₀ q₁) by ring,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc]

/-- Expenditure shares are unchanged when all prices are scaled by `c ≠ 0`. -/
lemma expenditureShare_smul (p q : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (i : ι) :
    expenditureShare (fun j => c * p j) q i = expenditureShare p q i := by
  unfold expenditureShare
  have hs : ∑ j, c * p j * q j = c * ∑ j, p j * q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs, mul_assoc, mul_div_mul_left _ _ hc]

/-- The Törnqvist index is linearly homogeneous in the comparison prices `p¹` (for `c > 0`),
given nonzero spending in both situations (so that the shares sum to one). -/
theorem tornqvist_smul (p₀ p₁ q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (h₀ : ∑ j, p₀ j * q₀ j ≠ 0) (h₁ : ∑ j, p₁ j * q₁ j ≠ 0) {c : ℝ} (hc : 0 < c) :
    tornqvist p₀ (fun i => c * p₁ i) q₀ q₁ = c * tornqvist p₀ p₁ q₀ q₁ := by
  have hcp : ∀ i, 0 < c * p₁ i := fun i => mul_pos hc (hp₁ i)
  rw [tornqvist_eq_exp _ _ _ _ hp₀ hcp, tornqvist_eq_exp _ _ _ _ hp₀ hp₁]
  have hsum : ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i +
      expenditureShare (fun j => c * p₁ j) q₁ i) * Real.log (c * p₁ i / p₀ i) =
      Real.log c + ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
        Real.log (p₁ i / p₀ i) := by
    have hw : ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) = 1 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, expenditureShare_sum h₀,
        expenditureShare_sum h₁]
      norm_num
    have hlog : ∀ i, Real.log (c * p₁ i / p₀ i) = Real.log c + Real.log (p₁ i / p₀ i) := by
      intro i
      rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos (hp₁ i) (hp₀ i)).ne']
    simp only [expenditureShare_smul p₁ q₁ hc.ne', hlog]
    rw [show ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
        (Real.log c + Real.log (p₁ i / p₀ i)) =
        ∑ i, ((1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) * Real.log c +
          (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
            Real.log (p₁ i / p₀ i)) from
        Finset.sum_congr rfl fun i _ => by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  rw [hsum, Real.exp_add, Real.exp_log hc]

/-- Feenstra, p. 411: reversing the two situations turns the Laspeyres index into the
reciprocal of the Paasche index. -/
theorem laspeyres_swap (p₀ p₁ q₀ q₁ : ι → ℝ) :
    laspeyres p₁ p₀ q₁ q₀ = 1 / paasche p₀ p₁ q₀ q₁ := by
  unfold laspeyres paasche
  rw [one_div_div]

/-- Feenstra, p. 411: the Fisher index passes the time-reversal test,
`P_F(p⁰, p¹, q⁰, q¹) P_F(p¹, p⁰, q¹, q⁰) = 1`, when spending is positive at all four
price–quantity combinations. -/
theorem fisher_time_reversal (p₀ p₁ q₀ q₁ : ι → ℝ) (h₀₀ : 0 < ∑ i, q₀ i * p₀ i)
    (h₀₁ : 0 < ∑ i, q₀ i * p₁ i) (h₁₀ : 0 < ∑ i, q₁ i * p₀ i)
    (h₁₁ : 0 < ∑ i, q₁ i * p₁ i) :
    fisher p₀ p₁ q₀ q₁ * fisher p₁ p₀ q₁ q₀ = 1 := by
  unfold fisher laspeyres paasche
  rw [← Real.sqrt_mul (mul_nonneg (div_pos h₀₁ h₀₀).le (div_pos h₁₁ h₁₀).le)]
  rw [show (∑ i, q₀ i * p₁ i) / (∑ i, q₀ i * p₀ i) * ((∑ i, q₁ i * p₁ i) / ∑ i, q₁ i * p₀ i) *
      ((∑ i, q₁ i * p₀ i) / (∑ i, q₁ i * p₁ i) * ((∑ i, q₀ i * p₀ i) / ∑ i, q₀ i * p₁ i)) = 1 by
    field_simp]
  exact Real.sqrt_one

/-- The Törnqvist index passes the time-reversal test at positive prices. -/
theorem tornqvist_time_reversal (p₀ p₁ q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) :
    tornqvist p₀ p₁ q₀ q₁ * tornqvist p₁ p₀ q₁ q₀ = 1 := by
  rw [tornqvist_eq_exp _ _ _ _ hp₀ hp₁, tornqvist_eq_exp _ _ _ _ hp₁ hp₀, ← Real.exp_add,
    ← Finset.sum_add_distrib]
  rw [show (∑ i, ((1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
      Real.log (p₁ i / p₀ i) + (1 / 2) * (expenditureShare p₁ q₁ i + expenditureShare p₀ q₀ i) *
      Real.log (p₀ i / p₁ i))) = 0 by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Real.log_div (hp₀ i).ne' (hp₁ i).ne', Real.log_div (hp₁ i).ne' (hp₀ i).ne']
    ring]
  exact Real.exp_zero

/-- Feenstra, p. 411: the Fisher index, a geometric mean, lies between the Paasche and
Laspeyres indexes (whichever order they are in), when both are nonnegative. -/
theorem fisher_between (p₀ p₁ q₀ q₁ : ι → ℝ) (hL : 0 ≤ laspeyres p₀ p₁ q₀ q₁)
    (hP : 0 ≤ paasche p₀ p₁ q₀ q₁) :
    (paasche p₀ p₁ q₀ q₁ ≤ fisher p₀ p₁ q₀ q₁ ∧ fisher p₀ p₁ q₀ q₁ ≤ laspeyres p₀ p₁ q₀ q₁) ∨
      (laspeyres p₀ p₁ q₀ q₁ ≤ fisher p₀ p₁ q₀ q₁ ∧
        fisher p₀ p₁ q₀ q₁ ≤ paasche p₀ p₁ q₀ q₁) := by
  unfold fisher
  set L := laspeyres p₀ p₁ q₀ q₁
  set P := paasche p₀ p₁ q₀ q₁
  rcases le_total P L with h | h
  · left
    constructor
    · calc P = Real.sqrt (P * P) := (Real.sqrt_mul_self hP).symm
        _ ≤ Real.sqrt (L * P) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hP)
    · calc Real.sqrt (L * P) ≤ Real.sqrt (L * L) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hL)
        _ = L := Real.sqrt_mul_self hL
  · right
    constructor
    · calc L = Real.sqrt (L * L) := (Real.sqrt_mul_self hL).symm
        _ ≤ Real.sqrt (L * P) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hL)
    · calc Real.sqrt (L * P) ≤ Real.sqrt (P * P) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hP)
        _ = P := Real.sqrt_mul_self hP

end Feenstra.IndexNumbers
