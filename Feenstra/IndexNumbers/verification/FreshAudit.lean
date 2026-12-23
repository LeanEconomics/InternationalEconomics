import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import FeenstraTwoSectorModels.GDPFunction
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The translog quadratic identity (Diewert)

Feenstra, Appendix A, used in the proof of Theorem 3 (Caves–Christensen–Diewert 1982), p. 416,
and again for Theorems 4 and 5 (pp. 423–426).

For a quadratic function `f(z) = a₀ + aᵀz + ½ zᵀAz` on `ι → ℝ` (any finite index type `ι`) with a
symmetric matrix `A`, the change in `f` between two points equals the average of the two gradients
dotted with the change in the argument:

`f(z¹) − f(z⁰) = ½ (∇f(z¹) + ∇f(z⁰))ᵀ (z¹ − z⁰)`.

This module has minimal imports so that it can be imported on its own.

* `translogQuadratic`, `translogQuadraticGrad`: the quadratic and its gradient `a + Az`.
* `translog_quadratic_identity`: the identity above.
* `translogQuadratic_grad_swap`: with a common `A`, the sum of the gradients of two quadratics
  with different linear terms is the same whichever point each is evaluated at.
* `translogQuadratic_line`, `translogQuadratic_hasDerivAt_line`: `translogQuadraticGrad` is the
  gradient of `translogQuadratic` (directional derivatives along every line).
-/

namespace Feenstra.IndexNumbers

variable {ι : Type*} [Fintype ι]

/-- The quadratic function `a₀ + ∑ aᵢ zᵢ + ½ ∑ᵢ ∑ⱼ Aᵢⱼ zᵢ zⱼ` (the form of the translog in the
log-prices, Feenstra (A.14), p. 416). -/
noncomputable def translogQuadratic (a₀ : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ) (z : ι → ℝ) : ℝ :=
  a₀ + ∑ i, a i * z i + (1 / 2) * ∑ i, ∑ j, A i j * z i * z j

/-- The gradient `aᵢ + ∑ⱼ Aᵢⱼ zⱼ` of `translogQuadratic` when `A` is symmetric. -/
def translogQuadraticGrad (a : ι → ℝ) (A : ι → ι → ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  a i + ∑ j, A i j * z j

/-- Index swap in the cross term of a symmetric quadratic form. -/
lemma translogQuadratic_cross_swap (A : ι → ι → ℝ) (hA : ∀ i j, A i j = A j i)
    (x y : ι → ℝ) :
    ∑ i, ∑ j, A i j * x j * y i = ∑ i, ∑ j, A i j * y j * x i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA j i]
  ring

/-- **The translog quadratic identity** (Diewert): for a quadratic `f` with symmetric `A`,
`f(z¹) − f(z⁰) = ½ (∇f(z¹) + ∇f(z⁰))ᵀ (z¹ − z⁰)`, for any finite index type. -/
theorem translog_quadratic_identity (a₀ : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ)
    (hA : ∀ i j, A i j = A j i) (z₀ z₁ : ι → ℝ) :
    translogQuadratic a₀ a A z₁ - translogQuadratic a₀ a A z₀ =
      (1 / 2) * ∑ i, (translogQuadraticGrad a A z₁ i + translogQuadraticGrad a A z₀ i) *
        (z₁ i - z₀ i) := by
  have hswap := translogQuadratic_cross_swap A hA z₀ z₁
  have hexp : ∑ i, (translogQuadraticGrad a A z₁ i + translogQuadraticGrad a A z₀ i) *
      (z₁ i - z₀ i) =
      2 * ∑ i, a i * z₁ i - 2 * ∑ i, a i * z₀ i +
        (∑ i, ∑ j, A i j * z₁ i * z₁ j - ∑ i, ∑ j, A i j * z₀ i * z₀ j) +
        (∑ i, ∑ j, A i j * z₀ j * z₁ i - ∑ i, ∑ j, A i j * z₁ j * z₀ i) := by
    simp only [translogQuadraticGrad, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, Finset.sum_mul]
    have hj : ∑ j, A i j * z₁ j * (z₁ i - z₀ i) + ∑ j, A i j * z₀ j * (z₁ i - z₀ i) =
        ∑ j, (A i j * z₁ i * z₁ j - A i j * z₀ i * z₀ j) +
          ∑ j, (A i j * z₀ j * z₁ i - A i j * z₁ j * z₀ i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hexp, hswap]
  unfold translogQuadratic
  ring

/-- With a common quadratic matrix `A`, the gradients of two quadratics with linear terms `a`
and `b` satisfy `∇f_a(z¹) + ∇f_b(z⁰) = ∇f_a(z⁰) + ∇f_b(z¹)` (the step in Caves–Christensen–Diewert
that uses the common `γ`). -/
lemma translogQuadratic_grad_swap (a b : ι → ℝ) (A : ι → ι → ℝ) (z₀ z₁ : ι → ℝ) (i : ι) :
    translogQuadraticGrad a A z₁ i + translogQuadraticGrad b A z₀ i =
      translogQuadraticGrad a A z₀ i + translogQuadraticGrad b A z₁ i := by
  unfold translogQuadraticGrad
  ring

/-- The quadratic along the line `z + t e`: `f(z + te) = f(z) + t ∇f(z)ᵀe + t² (½ eᵀAe)`. -/
lemma translogQuadratic_line (a₀ : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ)
    (hA : ∀ i j, A i j = A j i) (z e : ι → ℝ) (t : ℝ) :
    translogQuadratic a₀ a A (fun k => z k + t * e k) =
      translogQuadratic a₀ a A z + t * ∑ i, translogQuadraticGrad a A z i * e i +
        t ^ 2 * ((1 / 2) * ∑ i, ∑ j, A i j * e i * e j) := by
  have hswap := translogQuadratic_cross_swap A hA z e
  have hq : ∑ i, ∑ j, A i j * (z i + t * e i) * (z j + t * e j) =
      ∑ i, ∑ j, A i j * z i * z j + t * ∑ i, ∑ j, A i j * z j * e i +
        t * ∑ i, ∑ j, A i j * e j * z i + t ^ 2 * ∑ i, ∑ j, A i j * e i * e j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hl : ∑ i, a i * (z i + t * e i) = ∑ i, a i * z i + t * ∑ i, a i * e i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hg : ∑ i, translogQuadraticGrad a A z i * e i =
      ∑ i, a i * e i + ∑ i, ∑ j, A i j * z j * e i := by
    simp only [translogQuadraticGrad, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  unfold translogQuadratic
  rw [hq, hl, hg, hswap]
  ring

/-- `translogQuadraticGrad` is the gradient of `translogQuadratic` (symmetric `A`): the
derivative of `t ↦ f(z + te)` at `t = 0` is `∇f(z)ᵀe`, for every direction `e`. -/
theorem translogQuadratic_hasDerivAt_line (a₀ : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ)
    (hA : ∀ i j, A i j = A j i) (z e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => translogQuadratic a₀ a A (fun k => z k + t * e k))
      (∑ i, translogQuadraticGrad a A z i * e i) 0 := by
  have hfun : (fun t : ℝ => translogQuadratic a₀ a A (fun k => z k + t * e k)) =
      fun t => translogQuadratic a₀ a A z +
        (t * ∑ i, translogQuadraticGrad a A z i * e i +
          t ^ 2 * ((1 / 2) * ∑ i, ∑ j, A i j * e i * e j)) := by
    funext t
    rw [translogQuadratic_line a₀ a A hA z e t]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => t * ∑ i, translogQuadraticGrad a A z i * e i)
      (∑ i, translogQuadraticGrad a A z i * e i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i, translogQuadraticGrad a A z i * e i)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ((1 / 2) * ∑ i, ∑ j, A i j * e i * e j)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((1 / 2) * ∑ i, ∑ j, A i j * e i * e j)
  have h3 := HasDerivAt.const_add (translogQuadratic a₀ a A z) (HasDerivAt.add h1 h2)
  rw [add_zero] at h3
  exact h3

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Theoretical input price indexes and the Laspeyres/Paasche bounds

Feenstra, Appendix A, "Input Price Indexes" and "Constant Technology", (A.5)–(A.9),
pp. 411–414. A technology is any set `S` of input–output pairs `(q, y)` with nonnegative inputs;
the cost function (A.5) is the infimum of input spending over the inputs that produce `y`.

* `inputCost` (A.5), `inputPriceIndex` (A.6).
* `inputCost_le`: a feasible input vector costs at least the minimum cost;
  `inputCost_eq_of_isMin`: a cost-minimising choice gives (A.7).
* `inputPriceIndex_le_laspeyres`: `P⁰(p⁰, p¹, y⁰) ≤ P_L` (Fisher–Shell, Archibald), p. 413.
* `paasche_le_inputPriceIndex`: `P¹(p⁰, p¹, y¹) ≥ P_P`, p. 413.
* `equation_A_8`: with a constant technology both bounds apply to one cost function.
* `equation_A_9`: with a single output and constant returns, `P_P ≤ c(p¹)/c(p⁰) ≤ P_L`;
  `paasche_le_laspeyres_of_constantTechnology`: then `P_P ≤ P_L`.
* `indexNumbersLeontiefTech`, `indexNumbersLeontief_cost`, `equation_A_9_instance`: a fixed-
  proportions technology satisfying all the hypotheses (non-vacuity).
-/

namespace Feenstra.IndexNumbers

variable {ι Y : Type*} [Fintype ι]

/-- Feenstra, cost function (A.5), p. 411: `C(p, y) = min_q {p·q : (q, y) ∈ S}` (as an
infimum). -/
noncomputable def inputCost (S : Set ((ι → ℝ) × Y)) (p : ι → ℝ) (y : Y) : ℝ :=
  sInf ((fun q => ∑ i, q i * p i) '' {q | (q, y) ∈ S})

/-- Feenstra, theoretical input price index (A.6), p. 412: `P(p⁰, p¹, y) = C(p¹, y)/C(p⁰, y)`. -/
noncomputable def inputPriceIndex (S : Set ((ι → ℝ) × Y)) (p₀ p₁ : ι → ℝ) (y : Y) : ℝ :=
  inputCost S p₁ y / inputCost S p₀ y

/-- A feasible input vector costs at least the minimum cost (technology with nonnegative
inputs, nonnegative prices). -/
lemma inputCost_le {S : Set ((ι → ℝ) × Y)} (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) {q : ι → ℝ} {y : Y} (hq : (q, y) ∈ S) :
    inputCost S p y ≤ ∑ i, q i * p i := by
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hS _ hq' i) (hp i)

/-- Feenstra (A.7), p. 412: if `q` produces `y` and minimises spending among the inputs that
produce `y`, the cost function equals the spending `p·q`. -/
theorem inputCost_eq_of_isMin {S : Set ((ι → ℝ) × Y)} {p q : ι → ℝ} {y : Y} (hq : (q, y) ∈ S)
    (hmin : ∀ q', (q', y) ∈ S → ∑ i, q i * p i ≤ ∑ i, q' i * p i) :
    inputCost S p y = ∑ i, q i * p i := by
  refine IsLeast.csInf_eq ⟨⟨q, hq, rfl⟩, ?_⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hmin q' hq'

/-- Feenstra, p. 413 (Fisher–Shell 1972, Archibald 1977): the Laspeyres index is an upper bound
for the period-0 theoretical index, `P⁰(p⁰, p¹, y⁰) ≤ P_L(p⁰, p¹, q⁰, q¹)`, when `q⁰` is
cost-minimising (A.7) and costs are positive. -/
theorem inputPriceIndex_le_laspeyres {S₀ : Set ((ι → ℝ) × Y)} (hS₀ : ∀ x ∈ S₀, ∀ i, 0 ≤ x.1 i)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ : Y} (hp₁ : ∀ i, 0 ≤ p₁ i) (hq₀ : (q₀, y₀) ∈ S₀)
    (hA7 : inputCost S₀ p₀ y₀ = ∑ i, q₀ i * p₀ i) (hpos : 0 < ∑ i, q₀ i * p₀ i) :
    inputPriceIndex S₀ p₀ p₁ y₀ ≤ laspeyres p₀ p₁ q₀ q₁ := by
  unfold inputPriceIndex laspeyres
  rw [hA7]
  exact div_le_div_of_nonneg_right (inputCost_le hS₀ hp₁ hq₀) hpos.le

/-- Feenstra, p. 413: the Paasche index is a lower bound for the period-1 theoretical index,
`P_P(p⁰, p¹, q⁰, q¹) ≤ P¹(p⁰, p¹, y¹)`, when `q¹` is cost-minimising (A.7) and
`C¹(p⁰, y¹) > 0`. -/
theorem paasche_le_inputPriceIndex {S₁ : Set ((ι → ℝ) × Y)} (hS₁ : ∀ x ∈ S₁, ∀ i, 0 ≤ x.1 i)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₁ : Y} (hp₀ : ∀ i, 0 ≤ p₀ i) (hq₁ : (q₁, y₁) ∈ S₁)
    (hA7 : inputCost S₁ p₁ y₁ = ∑ i, q₁ i * p₁ i) (hpos : 0 < inputCost S₁ p₀ y₁)
    (hnn : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ inputPriceIndex S₁ p₀ p₁ y₁ := by
  unfold inputPriceIndex paasche
  rw [hA7]
  exact div_le_div_of_nonneg_left hnn hpos (inputCost_le hS₁ hp₀ hq₁)

/-- Feenstra (A.8), p. 413: with a constant technology `S`, cost-minimising data give
`P_P ≤ C(p¹, y¹)/C(p⁰, y¹)` and `C(p¹, y⁰)/C(p⁰, y⁰) ≤ P_L`. -/
theorem equation_A_8 {S : Set ((ι → ℝ) × Y)} (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : Y} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i)
    (hq₀ : (q₀, y₀) ∈ S) (hq₁ : (q₁, y₁) ∈ S)
    (hA7₀ : inputCost S p₀ y₀ = ∑ i, q₀ i * p₀ i) (hA7₁ : inputCost S p₁ y₁ = ∑ i, q₁ i * p₁ i)
    (hpos₀ : 0 < ∑ i, q₀ i * p₀ i) (hpos₁ : 0 < inputCost S p₀ y₁)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ inputCost S p₁ y₁ / inputCost S p₀ y₁ ∧
      inputCost S p₁ y₀ / inputCost S p₀ y₀ ≤ laspeyres p₀ p₁ q₀ q₁ :=
  ⟨paasche_le_inputPriceIndex hS hp₀ hq₁ hA7₁ hpos₁ hnn₁,
    inputPriceIndex_le_laspeyres hS hp₁ hq₀ hA7₀ hpos₀⟩

/-- Feenstra (A.9), p. 414: with a constant technology producing a single output under
constant returns, `C(p, y) = y c(p)` for `y > 0`, the ratio of unit costs lies between the
Paasche and Laspeyres indexes: `P_P ≤ c(p¹)/c(p⁰) ≤ P_L`. -/
theorem equation_A_9 {S : Set ((ι → ℝ) × ℝ)} (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i)
    {c : (ι → ℝ) → ℝ} (hCRS : ∀ p y, 0 < y → inputCost S p y = y * c p)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hc₀ : 0 < c p₀)
    (hq₀ : (q₀, y₀) ∈ S) (hq₁ : (q₁, y₁) ∈ S)
    (hA7₀ : inputCost S p₀ y₀ = ∑ i, q₀ i * p₀ i)
    (hA7₁ : inputCost S p₁ y₁ = ∑ i, q₁ i * p₁ i) (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ c p₁ / c p₀ ∧ c p₁ / c p₀ ≤ laspeyres p₀ p₁ q₀ q₁ := by
  have hpos₀ : 0 < ∑ i, q₀ i * p₀ i := by
    rw [← hA7₀, hCRS p₀ y₀ hy₀]
    exact mul_pos hy₀ hc₀
  have hpos₁ : 0 < inputCost S p₀ y₁ := by
    rw [hCRS p₀ y₁ hy₁]
    exact mul_pos hy₁ hc₀
  obtain ⟨h1, h2⟩ :=
    equation_A_8 hS hp₀ hp₁ hq₀ hq₁ hA7₀ hA7₁ hpos₀ hpos₁ hnn₁
  rw [hCRS p₁ y₁ hy₁, hCRS p₀ y₁ hy₁, mul_div_mul_left _ _ hy₁.ne'] at h1
  rw [hCRS p₁ y₀ hy₀, hCRS p₀ y₀ hy₀, mul_div_mul_left _ _ hy₀.ne'] at h2
  exact ⟨h1, h2⟩

/-- Feenstra, p. 414: with a constant technology and cost-minimising data, the Paasche index is
no larger than the Laspeyres index. -/
theorem paasche_le_laspeyres_of_constantTechnology {S : Set ((ι → ℝ) × ℝ)}
    (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i)
    {c : (ι → ℝ) → ℝ} (hCRS : ∀ p y, 0 < y → inputCost S p y = y * c p)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hc₀ : 0 < c p₀)
    (hq₀ : (q₀, y₀) ∈ S) (hq₁ : (q₁, y₁) ∈ S)
    (hA7₀ : inputCost S p₀ y₀ = ∑ i, q₀ i * p₀ i)
    (hA7₁ : inputCost S p₁ y₁ = ∑ i, q₁ i * p₁ i) (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ laspeyres p₀ p₁ q₀ q₁ := by
  obtain ⟨h1, h2⟩ :=
    equation_A_9 hS hCRS hy₀ hy₁ hp₀ hp₁ hc₀ hq₀ hq₁ hA7₀ hA7₁ hnn₁
  exact h1.trans h2

/-- A fixed-proportions (Leontief) technology with input requirements `a` per unit of the single
output: `q = y a`, `y ≥ 0`. -/
def indexNumbersLeontiefTech (a : ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {x | 0 ≤ x.2 ∧ x.1 = fun i => x.2 * a i}

/-- The cost function of the fixed-proportions technology is `y ∑ aᵢ pᵢ` (for `y ≥ 0`). -/
lemma indexNumbersLeontief_cost (a p : ι → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    inputCost (indexNumbersLeontiefTech a) p y = y * ∑ i, a i * p i := by
  have hset : {q | (q, y) ∈ indexNumbersLeontiefTech a} = {fun i => y * a i} := by
    ext q
    simp [indexNumbersLeontiefTech, hy]
  unfold inputCost
  rw [hset, Set.image_singleton, csInf_singleton, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Non-vacuity of `equation_A_9`: a fixed-proportions technology with nonnegative requirements
`a` satisfies every hypothesis, with `c(p) = ∑ aᵢ pᵢ` and observed inputs `qᵗ = yᵗ a`. -/
theorem equation_A_9_instance (a p₀ p₁ : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {y₀ y₁ : ℝ}
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hp₁ : ∀ i, 0 ≤ p₁ i) :
    (∀ x ∈ indexNumbersLeontiefTech a, ∀ i, 0 ≤ x.1 i) ∧
      (∀ p y, 0 < y → inputCost (indexNumbersLeontiefTech a) p y = y * ∑ i, a i * p i) ∧
      ((fun i => y₀ * a i), y₀) ∈ indexNumbersLeontiefTech a ∧
      ((fun i => y₁ * a i), y₁) ∈ indexNumbersLeontiefTech a ∧
      inputCost (indexNumbersLeontiefTech a) p₀ y₀ = ∑ i, (fun i => y₀ * a i) i * p₀ i ∧
      inputCost (indexNumbersLeontiefTech a) p₁ y₁ = ∑ i, (fun i => y₁ * a i) i * p₁ i ∧
      0 ≤ ∑ i, (fun i => y₁ * a i) i * p₁ i := by
  have hcost : ∀ (p : ι → ℝ) (y : ℝ), 0 ≤ y →
      inputCost (indexNumbersLeontiefTech a) p y = ∑ i, (fun i => y * a i) i * p i := by
    intro p y hy
    rw [indexNumbersLeontief_cost a p hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, fun p y hy => indexNumbersLeontief_cost a p hy.le, ⟨hy₀.le, rfl⟩,
    ⟨hy₁.le, rfl⟩, hcost p₀ y₀ hy₀.le, hcost p₁ y₁ hy₁.le, ?_⟩
  · rintro x ⟨hx2, hx1⟩ i
    rw [hx1]
    exact mul_nonneg hx2 (ha i)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hy₁.le (ha i)) (hp₁ i)

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Changing technology: the mixture cost function and Diewert's Theorem 2

Feenstra, Appendix A, "Changing Technology", (A.11)–(A.13), p. 415. The reference technology is
the Minkowski combination `(1 − α)S⁰ + αS¹` of the two periods' technology sets, producing the
mixture `(1 − α)y⁰ + αy¹` of the two output vectors.

* `mixtureTech`, `mixtureCost` (A.11), `mixturePriceIndex` (A.12).
* `mixtureTech_zero`, `mixtureTech_one`: the endpoints are `S⁰` and `S¹`.
* `theorem_2_abstract`: the intermediate-value step: a continuous family of indexes with
  `P(0) ≤ P_L` and `P(1) ≥ P_P` takes a value between `P_P` and `P_L`.
* `theorem_2`: **Theorem 2 (Diewert 1983)**, (A.13), with the hypothesis the book omits:
  `α ↦ C(p, α)` continuous on `[0, 1]` (and `C(p⁰, α) ≠ 0`).
* `theorem_2_abstract_without_continuity_false`: without continuity the intermediate-value step
  fails.
* `mixtureCost_singleton`, `theorem_2_instance`: technologies `Sᵗ = {(aᵗ, yᵗ)}` (technical change
  in input requirements) satisfy every hypothesis of `theorem_2`.
-/

namespace Feenstra.IndexNumbers

open Set
open scoped Pointwise

variable {ι κ : Type*} [Fintype ι]

/-- The α-mixture technology `(1 − α)S⁰ + αS¹` (Minkowski combination), Feenstra p. 415. -/
def mixtureTech (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (α : ℝ) : Set ((ι → ℝ) × (κ → ℝ)) :=
  (1 - α) • S₀ + α • S₁

/-- Feenstra (A.11), p. 415: `C(p, α) = min_q {p·q : (q, (1 − α)y⁰ + αy¹) ∈ (1 − α)S⁰ + αS¹}`. -/
noncomputable def mixtureCost (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (y₀ y₁ : κ → ℝ) (p : ι → ℝ)
    (α : ℝ) : ℝ :=
  inputCost (mixtureTech S₀ S₁ α) p ((1 - α) • y₀ + α • y₁)

/-- Feenstra (A.12), p. 415: `P(p⁰, p¹, α) = C(p¹, α)/C(p⁰, α)`. -/
noncomputable def mixturePriceIndex (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (y₀ y₁ : κ → ℝ)
    (p₀ p₁ : ι → ℝ) (α : ℝ) : ℝ :=
  mixtureCost S₀ S₁ y₀ y₁ p₁ α / mixtureCost S₀ S₁ y₀ y₁ p₀ α

omit [Fintype ι] in
/-- At `α = 0` the mixture technology is `S⁰` (when `S¹` is nonempty). -/
lemma mixtureTech_zero (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₁ : S₁.Nonempty) :
    mixtureTech S₀ S₁ 0 = S₀ := by
  unfold mixtureTech
  rw [sub_zero, one_smul, zero_smul_set h₁, add_zero]

omit [Fintype ι] in
/-- At `α = 1` the mixture technology is `S¹` (when `S⁰` is nonempty). -/
lemma mixtureTech_one (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₀ : S₀.Nonempty) :
    mixtureTech S₀ S₁ 1 = S₁ := by
  unfold mixtureTech
  rw [sub_self, one_smul, zero_smul_set h₀, zero_add]

/-- At `α = 0` the mixture cost is the period-0 cost `C⁰(p, y⁰)`. -/
lemma mixtureCost_zero (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₁ : S₁.Nonempty) (y₀ y₁ : κ → ℝ)
    (p : ι → ℝ) : mixtureCost S₀ S₁ y₀ y₁ p 0 = inputCost S₀ p y₀ := by
  unfold mixtureCost
  rw [mixtureTech_zero S₀ S₁ h₁, sub_zero, one_smul, zero_smul, add_zero]

/-- At `α = 1` the mixture cost is the period-1 cost `C¹(p, y¹)`. -/
lemma mixtureCost_one (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₀ : S₀.Nonempty) (y₀ y₁ : κ → ℝ)
    (p : ι → ℝ) : mixtureCost S₀ S₁ y₀ y₁ p 1 = inputCost S₁ p y₁ := by
  unfold mixtureCost
  rw [mixtureTech_one S₀ S₁ h₀, sub_self, one_smul, zero_smul, zero_add]

/-- The intermediate-value step of Theorem 2 (Diewert 1983), Feenstra p. 415: if
`α ↦ P(α)` is continuous on `[0, 1]` with `P(0) ≤ P_L` and `P(1) ≥ P_P`, some `α ∈ [0, 1]`
has `P(α)` between `P_L` and `P_P` (in whichever order they are). -/
theorem theorem_2_abstract {P : ℝ → ℝ} {PL PP : ℝ} (hcont : ContinuousOn P (Icc 0 1))
    (h₀ : P 0 ≤ PL) (h₁ : PP ≤ P 1) :
    ∃ α ∈ Icc (0 : ℝ) 1, (PL ≤ P α ∧ P α ≤ PP) ∨ (PP ≤ P α ∧ P α ≤ PL) := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) hcont
  rcases le_total PL PP with h | h
  · obtain ⟨α, hα, hPα⟩ := hivt ⟨h₀, h.trans h₁⟩
    exact ⟨α, hα, Or.inl ⟨hPα.ge, hPα.le.trans h⟩⟩
  · by_cases h0 : PP ≤ P 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inr ⟨h0, h₀⟩⟩
    · obtain ⟨α, hα, hPα⟩ := hivt ⟨(not_le.mp h0).le, h₁⟩
      exact ⟨α, hα, Or.inr ⟨hPα.ge, hPα.le.trans h⟩⟩

/-- **Theorem 2 (Diewert 1983)**, Feenstra (A.13), p. 415: with cost-minimising data (A.7) in
both periods, there is `α ∈ [0, 1]` with `P(p⁰, p¹, α)` between `P_L` and `P_P`. The book omits
the hypothesis (Diewert's) that `α ↦ C(p, α)` is continuous on `[0, 1]`; it is assumed here,
together with `C(p⁰, α) ≠ 0`. -/
theorem theorem_2 {S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))} (hS₀ : ∀ x ∈ S₀, ∀ i, 0 ≤ x.1 i)
    (hS₁ : ∀ x ∈ S₁, ∀ i, 0 ≤ x.1 i) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hq₀ : (q₀, y₀) ∈ S₀) (hq₁ : (q₁, y₁) ∈ S₁)
    (hA7₀ : inputCost S₀ p₀ y₀ = ∑ i, q₀ i * p₀ i)
    (hA7₁ : inputCost S₁ p₁ y₁ = ∑ i, q₁ i * p₁ i)
    (hpos₀ : 0 < ∑ i, q₀ i * p₀ i) (hpos₁ : 0 < inputCost S₁ p₀ y₁)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i)
    (hcont₀ : ContinuousOn (mixtureCost S₀ S₁ y₀ y₁ p₀) (Icc 0 1))
    (hcont₁ : ContinuousOn (mixtureCost S₀ S₁ y₀ y₁ p₁) (Icc 0 1))
    (hne : ∀ α ∈ Icc (0 : ℝ) 1, mixtureCost S₀ S₁ y₀ y₁ p₀ α ≠ 0) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ q₀ q₁ ≤ mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ≤ paasche p₀ p₁ q₀ q₁) ∨
        (paasche p₀ p₁ q₀ q₁ ≤ mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ≤ laspeyres p₀ p₁ q₀ q₁) := by
  have hn₀ : S₀.Nonempty := ⟨_, hq₀⟩
  have hn₁ : S₁.Nonempty := ⟨_, hq₁⟩
  refine theorem_2_abstract (hcont₁.div hcont₀ hne) ?_ ?_
  · unfold mixturePriceIndex
    rw [mixtureCost_zero S₀ S₁ hn₁, mixtureCost_zero S₀ S₁ hn₁]
    exact inputPriceIndex_le_laspeyres hS₀ hp₁ hq₀ hA7₀ hpos₀
  · unfold mixturePriceIndex
    rw [mixtureCost_one S₀ S₁ hn₀, mixtureCost_one S₀ S₁ hn₀]
    exact paasche_le_inputPriceIndex hS₁ hp₀ hq₁ hA7₁ hpos₁ hnn₁

/-- Continuity cannot be dropped from the intermediate-value step of Theorem 2: a family that
jumps from `0` to `3` at `α = 1` satisfies `P(0) ≤ P_L = 2` and `P(1) ≥ P_P = 1` but never lies
between `1` and `2`. -/
theorem theorem_2_abstract_without_continuity_false :
    ¬ ∀ (P : ℝ → ℝ) (PL PP : ℝ), P 0 ≤ PL → PP ≤ P 1 →
      ∃ α ∈ Icc (0 : ℝ) 1, (PL ≤ P α ∧ P α ≤ PP) ∨ (PP ≤ P α ∧ P α ≤ PL) := by
  intro h
  obtain ⟨α, -, hα⟩ := h (fun α => if α < 1 then 0 else 3) 2 1 (by norm_num) (by norm_num)
  by_cases hα1 : α < 1
  · simp only [hα1, ite_true] at hα
    norm_num at hα
  · simp only [hα1, ite_false] at hα
    norm_num at hα

/-- The mixture cost of single-point technologies `Sᵗ = {(aᵗ, yᵗ)}`: the mixture requires the
inputs `(1 − α)a⁰ + αa¹`, so `C(p, α) = ∑ ((1 − α)aᵢ⁰ + αaᵢ¹) pᵢ`. -/
lemma mixtureCost_singleton (a₀ a₁ p : ι → ℝ) (y₀ y₁ : κ → ℝ) (α : ℝ) :
    mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p α =
      ∑ i, ((1 - α) * a₀ i + α * a₁ i) * p i := by
  unfold mixtureCost mixtureTech inputCost
  rw [Set.smul_set_singleton, Set.smul_set_singleton, Set.singleton_add_singleton]
  have hset : {q | (q, (1 - α) • y₀ + α • y₁) ∈
      ({(1 - α) • (a₀, y₀) + α • (a₁, y₁)} : Set ((ι → ℝ) × (κ → ℝ)))} =
      {(1 - α) • a₀ + α • a₁} := by
    ext q
    simp [Prod.ext_iff]
  rw [hset, Set.image_singleton, csInf_singleton]
  simp

/-- Non-vacuity of `theorem_2`: with single-point technologies `Sᵗ = {(aᵗ, yᵗ)}`, nonnegative
requirements, and positive costs, every hypothesis of Theorem 2 holds, hence its conclusion. -/
theorem theorem_2_instance (a₀ a₁ p₀ p₁ : ι → ℝ) (y₀ y₁ : κ → ℝ) (ha₀ : ∀ i, 0 ≤ a₀ i)
    (ha₁ : ∀ i, 0 ≤ a₁ i) (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i)
    (hc₀ : 0 < ∑ i, a₀ i * p₀ i) (hc₁ : 0 < ∑ i, a₁ i * p₀ i) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ a₀ a₁ ≤ mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ≤ paasche p₀ p₁ a₀ a₁) ∨
        (paasche p₀ p₁ a₀ a₁ ≤ mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ≤ laspeyres p₀ p₁ a₀ a₁) := by
  have hcost : ∀ (S : Set ((ι → ℝ) × (κ → ℝ))) (a p : ι → ℝ) (y : κ → ℝ), S = {(a, y)} →
      inputCost S p y = ∑ i, a i * p i := by
    rintro S a p y rfl
    exact inputCost_eq_of_isMin rfl fun q' hq' => by
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hq'
      rw [hq'.1]
  have hS : ∀ (a : ι → ℝ) (y : κ → ℝ), (∀ i, 0 ≤ a i) →
      ∀ x ∈ ({(a, y)} : Set ((ι → ℝ) × (κ → ℝ))), ∀ i, 0 ≤ x.1 i := by
    rintro a y ha x hx i
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ha i
  have hcont : ∀ p : ι → ℝ,
      ContinuousOn (mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p) (Icc 0 1) := by
    intro p
    have : mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p =
        fun α => ∑ i, ((1 - α) * a₀ i + α * a₁ i) * p i :=
      funext fun α => mixtureCost_singleton a₀ a₁ p y₀ y₁ α
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  have hne : ∀ α ∈ Icc (0 : ℝ) 1, mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ α ≠ 0 := by
    rintro α ⟨h0, h1⟩
    rw [mixtureCost_singleton]
    have hsplit : ∑ i, ((1 - α) * a₀ i + α * a₁ i) * p₀ i =
        (1 - α) * ∑ i, a₀ i * p₀ i + α * ∑ i, a₁ i * p₀ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    rcases eq_or_lt_of_le h1 with h1 | h1
    · rw [h1]; norm_num; exact hc₁.ne'
    · have : 0 < (1 - α) * ∑ i, a₀ i * p₀ i := mul_pos (by linarith) hc₀
      have : 0 ≤ α * ∑ i, a₁ i * p₀ i := mul_nonneg h0 hc₁.le
      linarith
  exact theorem_2 (hS a₀ y₀ ha₀) (hS a₁ y₁ ha₁) hp₀ hp₁ rfl rfl (hcost _ _ _ _ rfl)
    (hcost _ _ _ _ rfl) hc₀ (by rw [hcost _ _ _ _ rfl]; exact hc₁)
    (Finset.sum_nonneg fun i _ => mul_nonneg (ha₁ i) (hp₁ i)) (hcont p₀) (hcont p₁) hne

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The quadratic unit cost and Diewert's Theorem 1

Feenstra, Appendix A, "Constant Technology", pp. 414–415: the quadratic production function
`(qᵀAq)^{1/2}`, its footnote 2, the dual unit cost `c(p) = (pᵀBp)^{1/2}`, and
**Theorem 1 (Diewert 1976)**, (A.10): the Fisher index is exact for this unit cost.

* `diewertQuadForm`, `diewertQuadraticCost` (`c(p) = (pᵀBp)^{1/2}`), `diewertShephardQuantity`
  (`q = y ∇c(p) = y Bp / c(p)`, Shephard's lemma).
* `diewertQuadraticCost_hasDerivAt_line`: `Bp / c(p)` is the gradient of `c` (so the Shephard
  quantities are the cost-minimising demands); `diewertShephard_spend`: `p·q = y c(p)`.
* `theorem_1`: Feenstra (A.10), `c(p¹)/c(p⁰) = P_F`, for every symmetric `B`.
* `diewertQuadratic_bounds_of_reverseCS`: under the reverse Cauchy–Schwarz inequality
  `(p⁰ᵀBp⁰)(p¹ᵀBp¹) ≤ (p⁰ᵀBp¹)²` (the condition for `c` to be concave between the two price
  vectors), the bounds (A.9) `P_P ≤ c(p¹)/c(p⁰) ≤ P_L` hold;
  `diewertQuadratic_reverseCS_instance`: such a `B` with positive prices and quantities.
* `diewertQuadratic_bounds_reversed_of_posSemidef`: for positive semidefinite `B` (a convex `c`)
  the bounds are reversed, `P_L ≤ c(p¹)/c(p⁰) ≤ P_P`;
  `equation_A_9_quadratic_printed_false`: so (A.9) fails for `B = I`, while (A.10) still holds.
* `footnote_2_inconsistent`, `footnote_2_printed_false`: the three conditions of footnote 2,
  p. 414, cannot hold together for a linearly homogeneous `f`;
  `footnote_2_corrected`: the choice `A = f f_qq + f_q f_qᵀ` matches `f`, `f_q` and `f_qq`.
-/

namespace Feenstra.IndexNumbers

variable {ι : Type*} [Fintype ι]

/-- The bilinear form `xᵀBy = ∑ᵢ ∑ⱼ Bᵢⱼ xᵢ yⱼ`. -/
def diewertQuadForm (B : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * x i * y j

/-- Feenstra, p. 414: the quadratic unit-cost function `c(p) = (pᵀBp)^{1/2}`. -/
noncomputable def diewertQuadraticCost (B : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  Real.sqrt (diewertQuadForm B p p)

/-- Shephard's lemma for the quadratic unit cost: the cost-minimising inputs for output `y` are
`q = y ∇c(p)`, with `∇c(p) = Bp / c(p)`. -/
noncomputable def diewertShephardQuantity (B : ι → ι → ℝ) (y : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  y * (∑ j, B i j * p j) / diewertQuadraticCost B p

/-- The bilinear form is symmetric when `B` is. -/
lemma diewertQuadForm_comm {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) (x y : ι → ℝ) :
    diewertQuadForm B x y = diewertQuadForm B y x := by
  unfold diewertQuadForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB j i]
  ring

/-- The quadratic form is twice the quadratic `translogQuadratic 0 0 B`. -/
lemma diewertQuadForm_eq_translogQuadratic (B : ι → ι → ℝ) (p : ι → ℝ) :
    diewertQuadForm B p p = 2 * translogQuadratic 0 (fun _ => 0) B p := by
  unfold diewertQuadForm translogQuadratic
  simp

/-- Spending on the Shephard quantities at prices `p'`: `p'·q = y (p'ᵀBp)/c(p)`. -/
lemma diewertShephard_sum (B : ι → ι → ℝ) (y : ℝ) (p p' : ι → ℝ) :
    ∑ i, diewertShephardQuantity B y p i * p' i =
      y * diewertQuadForm B p' p / diewertQuadraticCost B p := by
  unfold diewertShephardQuantity diewertQuadForm
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Feenstra (A.7) for the quadratic cost: at its own prices the Shephard quantities cost
`p·q = y c(p)`. -/
theorem diewertShephard_spend (B : ι → ι → ℝ) (y : ℝ) (p : ι → ℝ)
    (hp : 0 < diewertQuadForm B p p) :
    ∑ i, diewertShephardQuantity B y p i * p i = y * diewertQuadraticCost B p := by
  rw [diewertShephard_sum]
  unfold diewertQuadraticCost
  have hs : 0 < Real.sqrt (diewertQuadForm B p p) := Real.sqrt_pos.mpr hp
  rw [div_eq_iff hs.ne', mul_assoc, Real.mul_self_sqrt hp.le]

/-- Feenstra, p. 414: `∇c(p) = Bp / c(p)` is the gradient of `c(p) = (pᵀBp)^{1/2}` (symmetric
`B`, `pᵀBp > 0`): the derivative of `t ↦ c(p + te)` at `0` is `(Bp)ᵀe / c(p)`. -/
theorem diewertQuadraticCost_hasDerivAt_line {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (p e : ι → ℝ) (hp : 0 < diewertQuadForm B p p) :
    HasDerivAt (fun t : ℝ => diewertQuadraticCost B (fun k => p k + t * e k))
      ((∑ i, (∑ j, B i j * p j) * e i) / diewertQuadraticCost B p) 0 := by
  have hq := translogQuadratic_hasDerivAt_line 0 (fun _ => 0) B hB p e
  have h2 := hq.const_mul 2
  have hfun : (fun t : ℝ => diewertQuadForm B (fun k => p k + t * e k)
      (fun k => p k + t * e k)) =
      fun t => 2 * translogQuadratic 0 (fun _ => 0) B (fun k => p k + t * e k) := by
    funext t
    exact diewertQuadForm_eq_translogQuadratic B _
  have h0 : diewertQuadForm B (fun k => p k + (0 : ℝ) * e k)
      (fun k => p k + (0 : ℝ) * e k) ≠ 0 := by
    simpa using hp.ne'
  rw [← hfun] at h2
  have hs := h2.sqrt h0
  unfold diewertQuadraticCost
  convert hs using 1
  · simp only [zero_mul, add_zero]
    unfold translogQuadraticGrad
    simp only [zero_add]
    field_simp

/-- The Laspeyres index on Shephard quantities: `P_L = (p¹ᵀBp⁰)/(p⁰ᵀBp⁰)`. -/
lemma diewertShephard_laspeyres (B : ι → ι → ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (p₀ p₁ q₁ : ι → ℝ)
    (hc₀ : 0 < diewertQuadForm B p₀ p₀) :
    laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀) q₁ =
      diewertQuadForm B p₁ p₀ / diewertQuadForm B p₀ p₀ := by
  unfold laspeyres
  rw [diewertShephard_sum, diewertShephard_sum]
  have hs : 0 < diewertQuadraticCost B p₀ := Real.sqrt_pos.mpr hc₀
  field_simp

/-- The Paasche index on Shephard quantities: `P_P = (p¹ᵀBp¹)/(p⁰ᵀBp¹)`. -/
lemma diewertShephard_paasche (B : ι → ι → ℝ) {y₁ : ℝ} (hy₁ : y₁ ≠ 0) (p₀ p₁ q₀ : ι → ℝ)
    (hc₁ : 0 < diewertQuadForm B p₁ p₁) :
    paasche p₀ p₁ q₀ (diewertShephardQuantity B y₁ p₁) =
      diewertQuadForm B p₁ p₁ / diewertQuadForm B p₀ p₁ := by
  unfold paasche
  rw [diewertShephard_sum, diewertShephard_sum]
  have hs : 0 < diewertQuadraticCost B p₁ := Real.sqrt_pos.mpr hc₁
  field_simp

/-- **Theorem 1 (Diewert 1976)**, Feenstra (A.10), p. 414: if the unit cost is the quadratic
`c(p) = (pᵀBp)^{1/2}` with `B` symmetric and the observed inputs are cost-minimising,
`qᵗ = yᵗ ∇c(pᵗ)` (Shephard's lemma), then `c(p¹)/c(p⁰) = P_F(p⁰, p¹, q⁰, q¹)`. The hypothesis
`p⁰·q¹ > 0` holds when prices and quantities are strictly positive, as in the book. -/
theorem theorem_1 {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) {p₀ p₁ : ι → ℝ} {y₀ y₁ : ℝ}
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hc₀ : 0 < diewertQuadForm B p₀ p₀)
    (hc₁ : 0 < diewertQuadForm B p₁ p₁)
    (hspend : 0 < ∑ i, diewertShephardQuantity B y₁ p₁ i * p₀ i) :
    diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ =
      fisher p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) := by
  have hs₁ : 0 < diewertQuadraticCost B p₁ := Real.sqrt_pos.mpr hc₁
  have hX : 0 < diewertQuadForm B p₀ p₁ := by
    rw [diewertShephard_sum] at hspend
    have h := mul_pos hspend hs₁
    rw [div_mul_cancel₀ _ hs₁.ne'] at h
    exact pos_of_mul_pos_right h hy₁.le
  unfold fisher
  rw [diewertShephard_laspeyres B hy₀.ne' p₀ p₁ _ hc₀,
    diewertShephard_paasche B hy₁.ne' p₀ p₁ _ hc₁, diewertQuadForm_comm hB p₁ p₀]
  rw [show diewertQuadForm B p₀ p₁ / diewertQuadForm B p₀ p₀ *
      (diewertQuadForm B p₁ p₁ / diewertQuadForm B p₀ p₁) =
      diewertQuadForm B p₁ p₁ / diewertQuadForm B p₀ p₀ by field_simp]
  unfold diewertQuadraticCost
  rw [Real.sqrt_div' _ hc₀.le]

/-- Expansion of the quadratic form along a line: `(x + ty)ᵀB(x + ty)`. -/
lemma diewertQuadForm_line {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) (x y : ι → ℝ) (t : ℝ) :
    diewertQuadForm B (fun k => x k + t * y k) (fun k => x k + t * y k) =
      diewertQuadForm B y y * (t * t) + 2 * diewertQuadForm B x y * t +
        diewertQuadForm B x x := by
  have hc := diewertQuadForm_comm hB y x
  have h : diewertQuadForm B (fun k => x k + t * y k) (fun k => x k + t * y k) =
      diewertQuadForm B x x + t * diewertQuadForm B x y + t * diewertQuadForm B y x +
        t ^ 2 * diewertQuadForm B y y := by
    unfold diewertQuadForm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, hc]
  ring

/-- Cauchy–Schwarz for a positive semidefinite symmetric form:
`(xᵀBy)² ≤ (xᵀBx)(yᵀBy)`. -/
lemma diewertQuadForm_cauchySchwarz {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (hpsd : ∀ x, 0 ≤ diewertQuadForm B x x) (x y : ι → ℝ) :
    diewertQuadForm B x y ^ 2 ≤ diewertQuadForm B x x * diewertQuadForm B y y := by
  have h := discrim_le_zero (fun t => by
    rw [← diewertQuadForm_line hB x y t]
    exact hpsd _)
  unfold discrim at h
  nlinarith

/-- Feenstra (A.9) for the quadratic unit cost, corrected: if the reverse Cauchy–Schwarz
inequality `(p⁰ᵀBp⁰)(p¹ᵀBp¹) ≤ (p⁰ᵀBp¹)²` holds (which is what concavity of `c` between `p⁰`
and `p¹` requires, the case of a valid cost function), the Shephard quantities give
`P_P ≤ c(p¹)/c(p⁰) ≤ P_L`. -/
theorem diewertQuadratic_bounds_of_reverseCS {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    {p₀ p₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hc₀ : 0 < diewertQuadForm B p₀ p₀) (hc₁ : 0 < diewertQuadForm B p₁ p₁)
    (hX : 0 < diewertQuadForm B p₀ p₁)
    (hRCS : diewertQuadForm B p₀ p₀ * diewertQuadForm B p₁ p₁ ≤ diewertQuadForm B p₀ p₁ ^ 2) :
    paasche p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) ≤
        diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ∧
      diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ≤
        laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) := by
  rw [diewertShephard_laspeyres B hy₀.ne' p₀ p₁ _ hc₀,
    diewertShephard_paasche B hy₁.ne' p₀ p₁ _ hc₁, diewertQuadForm_comm hB p₁ p₀]
  unfold diewertQuadraticCost
  set X := diewertQuadForm B p₀ p₁
  have e₀ := Real.sq_sqrt hc₀.le
  have e₁ := Real.sq_sqrt hc₁.le
  set c₀ := Real.sqrt (diewertQuadForm B p₀ p₀)
  set c₁ := Real.sqrt (diewertQuadForm B p₁ p₁)
  have hs₀ : 0 < c₀ := Real.sqrt_pos.mpr hc₀
  have hs₁ : 0 < c₁ := Real.sqrt_pos.mpr hc₁
  have hcc : c₀ * c₁ ≤ X := by
    have h : (c₀ * c₁) ^ 2 ≤ X ^ 2 := by rw [mul_pow, e₀, e₁]; exact hRCS
    exact (pow_le_pow_iff_left₀ (mul_pos hs₀ hs₁).le hX.le two_ne_zero).mp h
  rw [← e₀, ← e₁]
  constructor
  · rw [div_le_div_iff₀ hX hs₀]
    nlinarith
  · rw [div_le_div_iff₀ hs₀ (pow_pos hs₀ 2)]
    nlinarith

/-- Feenstra (A.9) fails for a convex quadratic: if `B` is positive semidefinite (so that
`c(p) = (pᵀBp)^{1/2}` is a seminorm, convex rather than concave), the Shephard quantities give
the reversed bounds `P_L ≤ c(p¹)/c(p⁰) ≤ P_P`. -/
theorem diewertQuadratic_bounds_reversed_of_posSemidef {B : ι → ι → ℝ}
    (hB : ∀ i j, B i j = B j i) (hpsd : ∀ x, 0 ≤ diewertQuadForm B x x)
    {p₀ p₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hc₀ : 0 < diewertQuadForm B p₀ p₀) (hc₁ : 0 < diewertQuadForm B p₁ p₁)
    (hX : 0 < diewertQuadForm B p₀ p₁) :
    laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) ≤
        diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ∧
      diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ≤
        paasche p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) := by
  have hCS := diewertQuadForm_cauchySchwarz hB hpsd p₀ p₁
  rw [diewertShephard_laspeyres B hy₀.ne' p₀ p₁ _ hc₀,
    diewertShephard_paasche B hy₁.ne' p₀ p₁ _ hc₁, diewertQuadForm_comm hB p₁ p₀]
  unfold diewertQuadraticCost
  set X := diewertQuadForm B p₀ p₁
  have e₀ := Real.sq_sqrt hc₀.le
  have e₁ := Real.sq_sqrt hc₁.le
  set c₀ := Real.sqrt (diewertQuadForm B p₀ p₀)
  set c₁ := Real.sqrt (diewertQuadForm B p₁ p₁)
  have hs₀ : 0 < c₀ := Real.sqrt_pos.mpr hc₀
  have hs₁ : 0 < c₁ := Real.sqrt_pos.mpr hc₁
  have hcc : X ≤ c₀ * c₁ := by
    have h : X ^ 2 ≤ (c₀ * c₁) ^ 2 := by rw [mul_pow, e₀, e₁]; exact hCS
    exact (pow_le_pow_iff_left₀ hX.le (mul_pos hs₀ hs₁).le two_ne_zero).mp h
  rw [← e₀, ← e₁]
  constructor
  · rw [div_le_div_iff₀ (pow_pos hs₀ 2) hs₀]
    nlinarith
  · rw [div_le_div_iff₀ hs₀ hX]
    nlinarith

/-- The identity matrix on two goods. -/
def diewertIdentityTwo : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

/-- Feenstra, p. 414, missing hypothesis: the book offers `c(p) = (pᵀBp)^{1/2}` as a unit cost for
any symmetric (invertible) `B`, so that (A.9) would apply. This is false: for `B = I` (positive
definite), `p⁰ = (1, 2)`, `p¹ = (2, 1)`, `y⁰ = y¹ = 1`, the Shephard quantities are positive
but `P_P = 5/4 > c(p¹)/c(p⁰) = 1`. (Theorem 1, `theorem_1`, still gives `P_F = 1`.) -/
theorem equation_A_9_quadratic_printed_false :
    ¬ ∀ (B : Fin 2 → Fin 2 → ℝ), (∀ i j, B i j = B j i) → ∀ (p₀ p₁ : Fin 2 → ℝ) (y₀ y₁ : ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) → 0 < y₀ → 0 < y₁ →
      0 < diewertQuadForm B p₀ p₀ → 0 < diewertQuadForm B p₁ p₁ →
      (∀ i, 0 < diewertShephardQuantity B y₀ p₀ i) →
      (∀ i, 0 < diewertShephardQuantity B y₁ p₁ i) →
      paasche p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) ≤
          diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ∧
        diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ≤
          laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀)
            (diewertShephardQuantity B y₁ p₁) := by
  intro h
  have hB : ∀ i j, diewertIdentityTwo i j = diewertIdentityTwo j i := by
    intro i j
    unfold diewertIdentityTwo
    rcases eq_or_ne i j with hij | hij
    · simp [hij]
    · simp [hij, hij.symm]
  have q00 : diewertQuadForm diewertIdentityTwo ![1, 2] ![1, 2] = 5 := by
    simp [diewertQuadForm, diewertIdentityTwo, Fin.sum_univ_two]; norm_num
  have q11 : diewertQuadForm diewertIdentityTwo ![2, 1] ![2, 1] = 5 := by
    simp [diewertQuadForm, diewertIdentityTwo, Fin.sum_univ_two]; norm_num
  have q01 : diewertQuadForm diewertIdentityTwo ![1, 2] ![2, 1] = 4 := by
    simp [diewertQuadForm, diewertIdentityTwo, Fin.sum_univ_two]; norm_num
  have hpos : ∀ (p : Fin 2 → ℝ), (∀ i, 0 < p i) → 0 < diewertQuadForm diewertIdentityTwo p p →
      ∀ i, 0 < diewertShephardQuantity diewertIdentityTwo 1 p i := by
    intro p hp hc i
    unfold diewertShephardQuantity diewertQuadraticCost
    have hs : 0 < Real.sqrt (diewertQuadForm diewertIdentityTwo p p) := Real.sqrt_pos.mpr hc
    have hrow : ∑ j, diewertIdentityTwo i j * p j = p i := by
      unfold diewertIdentityTwo
      simp
    rw [hrow, one_mul]
    exact div_pos (hp i) hs
  have hp₀ : ∀ i, (0 : ℝ) < ![1, 2] i := by
    intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) < ![2, 1] i := by
    intro i; fin_cases i <;> norm_num
  have hc₀ : 0 < diewertQuadForm diewertIdentityTwo ![1, 2] ![1, 2] := by rw [q00]; norm_num
  have hc₁ : 0 < diewertQuadForm diewertIdentityTwo ![2, 1] ![2, 1] := by rw [q11]; norm_num
  have h1 := (h diewertIdentityTwo hB ![1, 2] ![2, 1] 1 1 hp₀ hp₁ one_pos one_pos hc₀ hc₁
    (hpos _ hp₀ hc₀) (hpos _ hp₁ hc₁)).1
  rw [diewertShephard_paasche _ one_ne_zero _ _ _ hc₁, q11, q01] at h1
  unfold diewertQuadraticCost at h1
  rw [q00, q11, div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'] at h1
  norm_num at h1

/-- The symmetric matrix `[[1, 2], [2, 1]]` (one positive and one negative eigenvalue). -/
def diewertLorentzTwo : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 2

/-- Non-vacuity of `diewertQuadratic_bounds_of_reverseCS`: with `B = [[1, 2], [2, 1]]`,
`p⁰ = (1, 1)`, `p¹ = (1, 2)` all hypotheses hold (`6 · 13 ≤ 9²`) and the Shephard quantities are
positive; hence `P_P ≤ c(p¹)/c(p⁰) ≤ P_L` there. -/
theorem diewertQuadratic_reverseCS_instance :
    (∀ i j, diewertLorentzTwo i j = diewertLorentzTwo j i) ∧
      0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] ∧
      0 < diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] ∧
      0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] ∧
      diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] *
          diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] ≤
        diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] ^ 2 ∧
      (∀ i, 0 < diewertShephardQuantity diewertLorentzTwo 1 ![1, 1] i) ∧
      (∀ i, 0 < diewertShephardQuantity diewertLorentzTwo 1 ![1, 2] i) ∧
      paasche ![1, 1] ![1, 2] (diewertShephardQuantity diewertLorentzTwo 1 ![1, 1])
          (diewertShephardQuantity diewertLorentzTwo 1 ![1, 2]) ≤
        diewertQuadraticCost diewertLorentzTwo ![1, 2] /
          diewertQuadraticCost diewertLorentzTwo ![1, 1] ∧
      diewertQuadraticCost diewertLorentzTwo ![1, 2] /
          diewertQuadraticCost diewertLorentzTwo ![1, 1] ≤
        laspeyres ![1, 1] ![1, 2] (diewertShephardQuantity diewertLorentzTwo 1 ![1, 1])
          (diewertShephardQuantity diewertLorentzTwo 1 ![1, 2]) := by
  have hB : ∀ i j, diewertLorentzTwo i j = diewertLorentzTwo j i := by
    intro i j
    unfold diewertLorentzTwo
    rcases eq_or_ne i j with hij | hij
    · simp [hij]
    · simp [hij, hij.symm]
  have q00 : diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] = 6 := by
    simp [diewertQuadForm, diewertLorentzTwo, Fin.sum_univ_two]; norm_num
  have q11 : diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] = 13 := by
    simp [diewertQuadForm, diewertLorentzTwo, Fin.sum_univ_two]; norm_num
  have q01 : diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] = 9 := by
    simp [diewertQuadForm, diewertLorentzTwo, Fin.sum_univ_two]; norm_num
  have hc₀ : 0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] := by rw [q00]; norm_num
  have hc₁ : 0 < diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] := by rw [q11]; norm_num
  have hX : 0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] := by rw [q01]; norm_num
  have hR : diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] *
      diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] ≤
      diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] ^ 2 := by
    rw [q00, q11, q01]; norm_num
  have hpos : ∀ (p : Fin 2 → ℝ), (∀ i, 0 < ∑ j, diewertLorentzTwo i j * p j) →
      0 < diewertQuadForm diewertLorentzTwo p p →
      ∀ i, 0 < diewertShephardQuantity diewertLorentzTwo 1 p i := by
    intro p hp hc i
    unfold diewertShephardQuantity diewertQuadraticCost
    rw [one_mul]
    exact div_pos (hp i) (Real.sqrt_pos.mpr hc)
  have hrow₀ : ∀ i, 0 < ∑ j, diewertLorentzTwo i j * (![1, 1] : Fin 2 → ℝ) j := by
    intro i; fin_cases i <;> norm_num [diewertLorentzTwo, Fin.sum_univ_two]
  have hrow₁ : ∀ i, 0 < ∑ j, diewertLorentzTwo i j * (![1, 2] : Fin 2 → ℝ) j := by
    intro i; fin_cases i <;> norm_num [diewertLorentzTwo, Fin.sum_univ_two]
  obtain ⟨b1, b2⟩ := diewertQuadratic_bounds_of_reverseCS hB one_pos one_pos hc₀ hc₁ hX hR
  exact ⟨hB, hc₀, hc₁, hX, hR, hpos _ hrow₀ hc₀, hpos _ hrow₁ hc₁, b1, b2⟩

/-- Feenstra, footnote 2, p. 414, is inconsistent. Let `f` be linearly homogeneous with value
`v = f(q*) > 0`, gradient `g = f_q(q*)` and Hessian `H = f_qq(q*)`; Euler's theorem gives
`gᵀq* = v` and (the gradient being homogeneous of degree zero) `H q* = 0`. Then no `A` satisfies
the footnote's three conditions `(q*ᵀAq*)^{1/2} = f(q*)`, `Aq* = f_q(q*)`, `A = f_qq(q*)`. -/
theorem footnote_2_inconsistent {v : ℝ} (hv : 0 < v) {g qs : ι → ℝ} {H : ι → ι → ℝ}
    (hEuler : ∑ i, g i * qs i = v) (hEuler' : ∀ i, ∑ j, H i j * qs j = 0) :
    ¬ ∃ A : ι → ι → ℝ, Real.sqrt (diewertQuadForm A qs qs) = v ∧
      (∀ i, ∑ j, A i j * qs j = g i) ∧ A = H := by
  rintro ⟨A, -, hgrad, rfl⟩
  have hg : ∀ i, g i = 0 := fun i => (hgrad i).symm.trans (hEuler' i)
  simp only [hg, zero_mul, Finset.sum_const_zero] at hEuler
  linarith

/-- Feenstra, footnote 2, p. 414, as printed is false: for `f(q) = (q₁q₂)^{1/2}` at
`q* = (1, 1)` (value `1`, gradient `(1/2, 1/2)`, Hessian `[[-1/4, 1/4], [1/4, -1/4]]`) the
Euler relations hold but no `A` meets the three conditions. -/
theorem footnote_2_printed_false :
    ¬ ∀ (v : ℝ) (g qs : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ), 0 < v →
      ∑ i, g i * qs i = v → (∀ i, ∑ j, H i j * qs j = 0) →
      ∃ A : Fin 2 → Fin 2 → ℝ, Real.sqrt (diewertQuadForm A qs qs) = v ∧
        (∀ i, ∑ j, A i j * qs j = g i) ∧ A = H := by
  intro h
  have hE : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  have hE' : ∀ i, ∑ j, (![![-1 / 4, 1 / 4], ![1 / 4, -1 / 4]] : Fin 2 → Fin 2 → ℝ) i j *
      (![1, 1] : Fin 2 → ℝ) j = 0 := by
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  exact footnote_2_inconsistent one_pos hE hE' (h _ _ _ _ one_pos hE hE')

/-- Diewert's corrected choice for footnote 2: `A = f(q*) f_qq(q*) + f_q(q*) f_q(q*)ᵀ`. -/
def diewertFootnoteMatrix (v : ℝ) (g : ι → ℝ) (H : ι → ι → ℝ) (i j : ι) : ℝ :=
  v * H i j + g i * g j

/-- Feenstra, footnote 2, p. 414, corrected: with `A = v H + g gᵀ` (`v = f(q*)`, `g = f_q(q*)`,
`H = f_qq(q*)` symmetric, Euler relations `gᵀq* = v`, `Hq* = 0`), the quadratic
`F(q) = (qᵀAq)^{1/2}` matches `f` to the second order at `q*`: `F(q*) = v`; its gradient
`Aq*/F(q*)` is `g` (and the directional derivative of `F` at `q*` along `e` is `gᵀe`); and its
Hessian `A/F − (Aq*)(Aq*)ᵀ/F³` is `H`. -/
theorem footnote_2_corrected {v : ℝ} (hv : 0 < v) {g qs : ι → ℝ} {H : ι → ι → ℝ}
    (hH : ∀ i j, H i j = H j i)
    (hEuler : ∑ i, g i * qs i = v) (hEuler' : ∀ i, ∑ j, H i j * qs j = 0) :
    diewertQuadraticCost (diewertFootnoteMatrix v g H) qs = v ∧
      (∀ i, (∑ j, diewertFootnoteMatrix v g H i j * qs j) /
        diewertQuadraticCost (diewertFootnoteMatrix v g H) qs = g i) ∧
      (∀ e : ι → ℝ, HasDerivAt
        (fun t : ℝ => diewertQuadraticCost (diewertFootnoteMatrix v g H)
          (fun k => qs k + t * e k)) (∑ i, g i * e i) 0) ∧
      (∀ i j, diewertFootnoteMatrix v g H i j /
          diewertQuadraticCost (diewertFootnoteMatrix v g H) qs -
        (∑ k, diewertFootnoteMatrix v g H i k * qs k) *
          (∑ k, diewertFootnoteMatrix v g H j k * qs k) /
          diewertQuadraticCost (diewertFootnoteMatrix v g H) qs ^ 3 = H i j) := by
  set A := diewertFootnoteMatrix v g H
  have hA : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, diewertFootnoteMatrix, hH i j]
    ring
  have hAq : ∀ i, ∑ j, A i j * qs j = v * g i := by
    intro i
    have h : ∑ j, A i j * qs j = v * ∑ j, H i j * qs j + g i * ∑ j, g j * qs j := by
      simp only [A, diewertFootnoteMatrix, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, hEuler' i, hEuler]
    ring
  have hQ : diewertQuadForm A qs qs = v ^ 2 := by
    have h : diewertQuadForm A qs qs = ∑ i, qs i * ∑ j, A i j * qs j := by
      unfold diewertQuadForm
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    simp only [hAq]
    rw [show ∑ i, qs i * (v * g i) = v * ∑ i, g i * qs i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hEuler]
    ring
  have hc : diewertQuadraticCost A qs = v := by
    unfold diewertQuadraticCost
    rw [hQ, Real.sqrt_sq hv.le]
  refine ⟨hc, fun i => ?_, fun e => ?_, fun i j => ?_⟩
  · rw [hAq, hc]
    field_simp
  · have hd := diewertQuadraticCost_hasDerivAt_line hA qs e (by rw [hQ]; positivity)
    convert hd using 1
    rw [hc]
    simp only [hAq]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · rw [hAq, hAq, hc]
    simp only [A, diewertFootnoteMatrix]
    field_simp
    ring

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The translog cost function and Theorem 3 (Caves–Christensen–Diewert 1982)

Feenstra, Appendix A, "Changing Technology", (A.14)–(A.16), p. 416.

* `TranslogParams`, `translogLogCost` (A.14), `translogCost`, `TranslogRestrictions` (A.15).
* `equation_A_15`: the restrictions make the translog cost linearly homogeneous in prices.
* `translogShare`: `sᵢ = ∂ln C/∂ln pᵢ`; `translogLogCost_eq_quadratic`, `translogShare_eq_grad`:
  in the log prices the translog is a quadratic and the shares are its gradient;
  `translogShare_hasDerivAt`: the shares are the log-price derivatives of `ln C` (Shephard).
* `translogShare_sum`, `translogShephard_shares`: under (A.15) the shares sum to one and the
  Shephard demands `qᵢ = C sᵢ / pᵢ` reproduce them (non-vacuity of the share hypotheses).
* `theorem_3_log`, `theorem_3`: **Theorem 3 (CCD 1982)**, (A.16),
  `[P⁰(p⁰, p¹, y⁰) P¹(p⁰, p¹, y¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)` with common `γ`.
* `theorem_3_sentence_printed_false`: the sentence before Theorem 3 pairs `P⁰` with `y¹`; that
  version is false.
-/

namespace Feenstra.IndexNumbers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Parameters of the translog cost function (A.14) for one period: `α₀`, `αᵢ`, `βₖ`, `γᵢⱼ`,
`δₖₗ`, `φᵢₖ`. -/
structure TranslogParams (ι κ : Type*) where
  α₀ : ℝ
  α : ι → ℝ
  β : κ → ℝ
  γ : ι → ι → ℝ
  δ : κ → κ → ℝ
  φ : ι → κ → ℝ

/-- Feenstra (A.14), p. 416: the translog log cost
`ln C(p, y) = α₀ + ∑ αᵢ ln pᵢ + ∑ βₖ ln yₖ + ½ ∑∑ γᵢⱼ ln pᵢ ln pⱼ + ½ ∑∑ δₖₗ ln yₖ ln yₗ
+ ∑∑ φᵢₖ ln pᵢ ln yₖ`. -/
noncomputable def translogLogCost (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) : ℝ :=
  θ.α₀ + ∑ i, θ.α i * Real.log (p i) + ∑ k, θ.β k * Real.log (y k) +
    (1 / 2) * ∑ i, ∑ j, θ.γ i j * Real.log (p i) * Real.log (p j) +
    (1 / 2) * ∑ k, ∑ l, θ.δ k l * Real.log (y k) * Real.log (y l) +
    ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (y k)

/-- The translog cost function `C(p, y) = exp(ln C(p, y))`. -/
noncomputable def translogCost (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Real.exp (translogLogCost θ p y)

/-- Feenstra (A.15), p. 416: `γᵢⱼ = γⱼᵢ`, `∑ αᵢ = 1`, `∑ᵢ γᵢⱼ = 0`, `∑ᵢ φᵢₖ = 0`. -/
def TranslogRestrictions (θ : TranslogParams ι κ) : Prop :=
  (∀ i j, θ.γ i j = θ.γ j i) ∧ ∑ i, θ.α i = 1 ∧ (∀ j, ∑ i, θ.γ i j = 0) ∧
    (∀ k, ∑ i, θ.φ i k = 0)

/-- The translog share `sᵢ(p, y) = αᵢ + ∑ⱼ γᵢⱼ ln pⱼ + ∑ₖ φᵢₖ ln yₖ = ∂ln C/∂ln pᵢ`. -/
noncomputable def translogShare (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  θ.α i + ∑ j, θ.γ i j * Real.log (p j) + ∑ k, θ.φ i k * Real.log (y k)

/-- The constant term of the translog as a quadratic in the log prices. -/
noncomputable def translogConst (θ : TranslogParams ι κ) (y : κ → ℝ) : ℝ :=
  θ.α₀ + ∑ k, θ.β k * Real.log (y k) +
    (1 / 2) * ∑ k, ∑ l, θ.δ k l * Real.log (y k) * Real.log (y l)

/-- The linear coefficients of the translog as a quadratic in the log prices. -/
noncomputable def translogLinear (θ : TranslogParams ι κ) (y : κ → ℝ) (i : ι) : ℝ :=
  θ.α i + ∑ k, θ.φ i k * Real.log (y k)

/-- In the log prices `z = ln p` the translog is the quadratic
`translogQuadratic (translogConst θ y) (translogLinear θ y) γ z`. -/
lemma translogLogCost_eq_quadratic (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) :
    translogLogCost θ p y = translogQuadratic (translogConst θ y) (translogLinear θ y) θ.γ
      (fun i => Real.log (p i)) := by
  unfold translogLogCost translogQuadratic translogConst translogLinear
  have h : ∑ i, (θ.α i + ∑ k, θ.φ i k * Real.log (y k)) * Real.log (p i) =
      ∑ i, θ.α i * Real.log (p i) + ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (y k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- The translog share is the gradient of the quadratic in the log prices. -/
lemma translogShare_eq_grad (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) (i : ι) :
    translogShare θ p y i =
      translogQuadraticGrad (translogLinear θ y) θ.γ (fun j => Real.log (p j)) i := by
  unfold translogShare translogQuadraticGrad translogLinear
  ring

/-- Feenstra, p. 416: the share `sᵢ` is the derivative of `ln C` with respect to `ln pᵢ`
(Shephard's lemma in logs): along any direction `e` in the log prices, the derivative of
`t ↦ ln C(exp(ln p + te), y)` at `0` is `∑ sᵢ eᵢ` (symmetric `γ`, positive `p`). -/
theorem translogShare_hasDerivAt (θ : TranslogParams ι κ) (hγ : ∀ i j, θ.γ i j = θ.γ j i)
    (p e : ι → ℝ) (y : κ → ℝ) :
    HasDerivAt (fun t : ℝ => translogLogCost θ (fun k => Real.exp (Real.log (p k) + t * e k)) y)
      (∑ i, translogShare θ p y i * e i) 0 := by
  have h := translogQuadratic_hasDerivAt_line (translogConst θ y) (translogLinear θ y) θ.γ hγ
    (fun i => Real.log (p i)) e
  have hfun : (fun t : ℝ => translogLogCost θ (fun k => Real.exp (Real.log (p k) + t * e k)) y) =
      fun t => translogQuadratic (translogConst θ y) (translogLinear θ y) θ.γ
        (fun k => Real.log (p k) + t * e k) := by
    funext t
    rw [translogLogCost_eq_quadratic]
    simp only [Real.log_exp]
  rw [hfun]
  simp only [translogShare_eq_grad]
  exact h

/-- Feenstra (A.15), p. 416: under the restrictions the translog cost is linearly homogeneous in
the input prices: `C(cp, y) = c C(p, y)` for `c > 0` and positive prices. -/
theorem equation_A_15 (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (y : κ → ℝ) {c : ℝ} (hc : 0 < c) :
    translogCost θ (fun i => c * p i) y = c * translogCost θ p y := by
  obtain ⟨hγ, hα, hγ0, hφ⟩ := hθ
  have hlog : ∀ i, Real.log (c * p i) = Real.log c + Real.log (p i) := fun i =>
    Real.log_mul hc.ne' (hp i).ne'
  have hγ0' : ∀ i, ∑ j, θ.γ i j = 0 := fun i => by
    rw [← hγ0 i]
    exact Finset.sum_congr rfl fun j _ => hγ i j
  have key : translogLogCost θ (fun i => c * p i) y = translogLogCost θ p y + Real.log c := by
    unfold translogLogCost
    simp only [hlog]
    have h1 : ∑ i, θ.α i * (Real.log c + Real.log (p i)) =
        Real.log c + ∑ i, θ.α i * Real.log (p i) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hα, one_mul]
    have h2 : ∑ i, ∑ j, θ.γ i j * (Real.log c + Real.log (p i)) *
        (Real.log c + Real.log (p j)) = ∑ i, ∑ j, θ.γ i j * Real.log (p i) * Real.log (p j) := by
      have e : ∀ i j, θ.γ i j * (Real.log c + Real.log (p i)) * (Real.log c + Real.log (p j)) =
          θ.γ i j * Real.log (p i) * Real.log (p j) +
            (Real.log c * (θ.γ i j * (Real.log c + Real.log (p i))) +
              Real.log (p j) * (θ.γ i j * Real.log c)) := fun i j => by ring
      simp only [e, Finset.sum_add_distrib]
      have z1 : ∑ i, ∑ j, Real.log c * (θ.γ i j * (Real.log c + Real.log (p i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, hγ0' i, zero_mul, mul_zero]
      have z2 : ∑ i, ∑ j, Real.log (p j) * (θ.γ i j * Real.log c) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, hγ0 j, zero_mul, mul_zero]
      rw [z1, z2]
      ring
    have h3 : ∑ i, ∑ k, θ.φ i k * (Real.log c + Real.log (p i)) * Real.log (y k) =
        ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (y k) := by
      have e : ∀ i k, θ.φ i k * (Real.log c + Real.log (p i)) * Real.log (y k) =
          θ.φ i k * Real.log (p i) * Real.log (y k) +
            Real.log c * Real.log (y k) * θ.φ i k := fun i k => by ring
      simp only [e, Finset.sum_add_distrib]
      have z : ∑ i, ∑ k, Real.log c * Real.log (y k) * θ.φ i k = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.mul_sum, hφ k, mul_zero]
      rw [z, add_zero]
    rw [h1, h2, h3]
    ring
  unfold translogCost
  rw [key, Real.exp_add, Real.exp_log hc]
  ring

omit [Fintype κ] in
/-- Non-vacuity of (A.15): Cobb–Douglas parameters (`γ = 0`, `φ = 0`, `∑ αᵢ = 1`) satisfy the
restrictions. -/
theorem translogRestrictions_cobbDouglas (θ : TranslogParams ι κ) (hα : ∑ i, θ.α i = 1)
    (hγ : θ.γ = 0) (hφ : θ.φ = 0) : TranslogRestrictions θ := by
  refine ⟨fun i j => by simp [hγ], hα, fun j => by simp [hγ], fun k => by simp [hφ]⟩

/-- Under (A.15) the translog shares sum to one. -/
lemma translogShare_sum (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ) (p : ι → ℝ)
    (y : κ → ℝ) : ∑ i, translogShare θ p y i = 1 := by
  obtain ⟨-, hα, hγ0, hφ⟩ := hθ
  unfold translogShare
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hα, Finset.sum_comm,
    Finset.sum_comm (f := fun i k => θ.φ i k * Real.log (y k))]
  simp only [← Finset.sum_mul, hγ0, hφ, zero_mul, Finset.sum_const_zero, add_zero]

/-- Non-vacuity of the share hypotheses of Theorem 3: under (A.15), the Shephard demands
`qᵢ = C(p, y) sᵢ(p, y)/pᵢ` have observed expenditure shares equal to the translog shares. -/
theorem translogShephard_shares (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (y : κ → ℝ) (i : ι) :
    expenditureShare p (fun j => translogCost θ p y * translogShare θ p y j / p j) i =
      translogShare θ p y i := by
  unfold expenditureShare
  have hC : 0 < translogCost θ p y := Real.exp_pos _
  have e : ∀ j, p j * (translogCost θ p y * translogShare θ p y j / p j) =
      translogCost θ p y * translogShare θ p y j := fun j => by
    field_simp [(hp j).ne']
  simp only [e]
  rw [← Finset.mul_sum, translogShare_sum θ hθ p y, mul_one]
  field_simp

/-- The theoretical index of a translog cost is the exponential of the change in log cost. -/
lemma translogCost_ratio (θ : TranslogParams ι κ) (p₀ p₁ : ι → ℝ) (y : κ → ℝ) :
    translogCost θ p₁ y / translogCost θ p₀ y =
      Real.exp (translogLogCost θ p₁ y - translogLogCost θ p₀ y) := by
  unfold translogCost
  rw [Real.exp_sub]

/-- **Theorem 3 (Caves–Christensen–Diewert 1982)** in logs, Feenstra (A.16), p. 416: with a
common symmetric `γ` in the two periods and observed shares equal to the translog shares
(Shephard's lemma at the observed data), `½ [ln P⁰(p⁰, p¹, y⁰) + ln P¹(p⁰, p¹, y¹)]` equals the
log Törnqvist index. -/
theorem theorem_3_log {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) :
    (1 / 2) * ((translogLogCost θ₀ p₁ y₀ - translogLogCost θ₀ p₀ y₀) +
      (translogLogCost θ₁ p₁ y₁ - translogLogCost θ₁ p₀ y₁)) =
        Real.log (tornqvist p₀ p₁ q₀ q₁) := by
  rw [equation_A_4_prime p₀ p₁ q₀ q₁ hp₀ hp₁]
  simp only [translogLogCost_eq_quadratic, hcommon]
  rw [translog_quadratic_identity _ _ _ hγ, translog_quadratic_identity _ _ _ hγ]
  simp only [hs₀, hs₁, translogShare_eq_grad, hcommon]
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap := translogQuadratic_grad_swap (translogLinear θ₀ y₀) (translogLinear θ₁ y₁) θ₀.γ
    (fun j => Real.log (p₀ j)) (fun j => Real.log (p₁ j)) i
  rw [Real.log_div (hp₁ i).ne' (hp₀ i).ne']
  linear_combination (1 / 2 : ℝ) * (1 / 2) * (Real.log (p₁ i) - Real.log (p₀ i)) * hswap

/-- **Theorem 3 (Caves–Christensen–Diewert 1982)**, Feenstra (A.16), p. 416: with a common
symmetric `γ` and observed shares equal to the translog shares,
`[P⁰(p⁰, p¹, y⁰) P¹(p⁰, p¹, y¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)`. Neither constant returns nor
constant technology is needed. -/
theorem theorem_3 {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) :
    Real.sqrt (translogCost θ₀ p₁ y₀ / translogCost θ₀ p₀ y₀ *
      (translogCost θ₁ p₁ y₁ / translogCost θ₁ p₀ y₁)) = tornqvist p₀ p₁ q₀ q₁ := by
  have hlog := theorem_3_log hγ hcommon hp₀ hp₁ hs₀ hs₁
  rw [translogCost_ratio, translogCost_ratio, ← Real.exp_add]
  set a := translogLogCost θ₀ p₁ y₀ - translogLogCost θ₀ p₀ y₀ +
    (translogLogCost θ₁ p₁ y₁ - translogLogCost θ₁ p₀ y₁)
  rw [show a = (1 / 2) * a + (1 / 2) * a by ring, Real.exp_add, hlog,
    Real.exp_log (tornqvist_pos _ _ _ _ hp₀ hp₁)]
  exact Real.sqrt_mul_self (tornqvist_pos _ _ _ _ hp₀ hp₁).le

/-- Translog parameters for the counterexample: two inputs, one output, `α = (1/2, 1/2)`,
`γ = 0`, `φ = (1/4, −1/4)`, other parameters zero. -/
noncomputable def translogMisprintParams : TranslogParams (Fin 2) (Fin 1) where
  α₀ := 0
  α := ![1 / 2, 1 / 2]
  β := 0
  γ := 0
  δ := 0
  φ := fun i _ => ![1 / 4, -1 / 4] i

/-- Feenstra, p. 416, the sentence before Theorem 3, misprint: it pairs `P⁰` with the
period-1 outputs, `[P⁰(p⁰, p¹, y¹) P¹(p⁰, p¹, y¹)]^{1/2} = P_T`. That is false: with
`translogMisprintParams` in both periods, `p⁰ = (1, 1)`, `p¹ = (e, 1)`, `y⁰ = 1`, `y¹ = e`,
`q⁰ = (1/2, 1/2)`, `q¹ = (3/(4e), 1/4)` (shares equal to the translog shares), the left side is
`e^{3/4}` while `P_T = e^{5/8}`. Theorem 3 itself (`theorem_3`) uses `P⁰(p⁰, p¹, y⁰)`. -/
theorem theorem_3_sentence_printed_false :
    ¬ ∀ (θ₀ θ₁ : TranslogParams (Fin 2) (Fin 1)), (∀ i j, θ₀.γ i j = θ₀.γ j i) →
      θ₁.γ = θ₀.γ → ∀ (p₀ p₁ q₀ q₁ : Fin 2 → ℝ) (y₀ y₁ : Fin 1 → ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) →
      (∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i) →
      (∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) →
      Real.sqrt (translogCost θ₀ p₁ y₁ / translogCost θ₀ p₀ y₁ *
        (translogCost θ₁ p₁ y₁ / translogCost θ₁ p₀ y₁)) = tornqvist p₀ p₁ q₀ q₁ := by
  intro h
  set θ := translogMisprintParams
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hγ : ∀ i j, θ.γ i j = θ.γ j i := fun _ _ => rfl
  have hp₀ : ∀ i, (0 : ℝ) < ![1, 1] i := by
    intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) < ![Real.exp 1, 1] i := by
    intro i; fin_cases i
    · exact he
    · norm_num
  have hs₀ : ∀ i, expenditureShare ![1, 1] ![1 / 2, 1 / 2] i = translogShare θ ![1, 1] ![1] i := by
    intro i; fin_cases i <;>
      norm_num [θ, translogMisprintParams, expenditureShare, translogShare, Fin.sum_univ_two]
  have hs₁ : ∀ i, expenditureShare ![Real.exp 1, 1] ![3 / (4 * Real.exp 1), 1 / 4] i =
      translogShare θ ![Real.exp 1, 1] ![Real.exp 1] i := by
    intro i; fin_cases i <;>
      · simp [θ, translogMisprintParams, expenditureShare, translogShare, Fin.sum_univ_two]
        field_simp
        norm_num
  have hT := theorem_3 hγ rfl hp₀ hp₁ hs₀ hs₁
  have hbad := h θ θ hγ rfl _ _ _ _ _ _ hp₀ hp₁ hs₀ hs₁
  rw [← hT, translogCost_ratio, translogCost_ratio] at hbad
  have L₀ : translogLogCost θ ![1, 1] ![Real.exp 1] = 0 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
  have L₁ : translogLogCost θ ![Real.exp 1, 1] ![Real.exp 1] = 3 / 4 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
    norm_num
  have L₂ : translogLogCost θ ![1, 1] ![1] = 0 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
  have L₃ : translogLogCost θ ![Real.exp 1, 1] ![1] = 1 / 2 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
  rw [L₀, L₁, L₂, L₃, Real.sqrt_inj (by positivity) (by positivity)] at hbad
  have := mul_right_cancel₀ (Real.exp_pos _).ne' hbad
  rw [Real.exp_eq_exp] at this
  norm_num at this

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Cost decompositions and total factor productivity

Feenstra, Appendix A, (A.17)–(A.21), pp. 417–418. `C₀`, `C₁` are the two periods' cost
functions (any positive functions of prices and outputs).

* `equation_A_17`, `equation_A_18`: the two telescoping decompositions of `C⁰(p⁰, y⁰)/C¹(p¹, y¹)`
  into price, output and technology ratios.
* `tfp` (A.19): total factor productivity, the geometric mean of the two technology ratios.
* `equation_A_20`: `C⁰(p⁰, y⁰)/C¹(p¹, y¹) = P_T⁻¹ · TFP · [output term]^{1/2}` when
  `P_T = [P⁰ P¹]^{1/2}` (Theorem 3); `equation_A_20_translog`: the translog case, with the
  observed Törnqvist index.
* `equation_A_21`: one output, constant returns: `ln TFP = ln P_T − ln[c¹(p¹)/c⁰(p⁰)]`;
  `equation_A_21_competition`: with unit cost equal to output price, the dual Törnqvist TFP.
* `translogCost_crs`, `equation_A_21_translog`: the translog with constant returns in its single
  output (`β = 1`, `δ = 0`, `φ = 0`) and the observed Törnqvist index.
-/

namespace Feenstra.IndexNumbers

variable {ι Y : Type*}

/-- Feenstra (A.17), p. 417: `C⁰(p⁰,y⁰)/C¹(p¹,y¹)` = prices × outputs × technology, evaluated
with period-0 technology first. -/
theorem equation_A_17 (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y)
    (h₁ : C₀ p₁ y₀ ≠ 0) (h₂ : C₀ p₁ y₁ ≠ 0) (h₃ : C₁ p₁ y₁ ≠ 0) :
    C₀ p₀ y₀ / C₁ p₁ y₁ =
      C₀ p₀ y₀ / C₀ p₁ y₀ * (C₀ p₁ y₀ / C₀ p₁ y₁) * (C₀ p₁ y₁ / C₁ p₁ y₁) := by
  field_simp

/-- Feenstra (A.18), p. 417: the same decomposition with period-1 technology first. -/
theorem equation_A_18 (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y)
    (h₁ : C₁ p₁ y₁ ≠ 0) (h₂ : C₁ p₀ y₁ ≠ 0) (h₃ : C₁ p₀ y₀ ≠ 0) :
    C₀ p₀ y₀ / C₁ p₁ y₁ =
      C₁ p₀ y₁ / C₁ p₁ y₁ * (C₁ p₀ y₀ / C₁ p₀ y₁) * (C₀ p₀ y₀ / C₁ p₀ y₀) := by
  field_simp

/-- Feenstra (A.19), p. 417: total factor productivity, the geometric mean of the technology
ratios of (A.17) and (A.18), `[C⁰(p¹,y¹)/C¹(p¹,y¹) · C⁰(p⁰,y⁰)/C¹(p⁰,y⁰)]^{1/2}`. -/
noncomputable def tfp (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y) : ℝ :=
  Real.sqrt (C₀ p₁ y₁ / C₁ p₁ y₁ * (C₀ p₀ y₀ / C₁ p₀ y₀))

/-- Feenstra (A.20), p. 417: if the price index `P_T` is the geometric mean
`[C⁰(p¹,y⁰)/C⁰(p⁰,y⁰) · C¹(p¹,y¹)/C¹(p⁰,y¹)]^{1/2}` (Theorem 3), then
`C⁰(p⁰,y⁰)/C¹(p¹,y¹) = P_T⁻¹ · TFP · [C⁰(p¹,y⁰)/C⁰(p¹,y¹) · C¹(p⁰,y⁰)/C¹(p⁰,y¹)]^{1/2}`
(costs positive). -/
theorem equation_A_20 (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y) {PT : ℝ}
    (hC₀₀ : 0 < C₀ p₀ y₀) (hC₀₁ : 0 < C₀ p₁ y₀) (hC₀₂ : 0 < C₀ p₁ y₁)
    (hC₁₀ : 0 < C₁ p₀ y₀) (hC₁₁ : 0 < C₁ p₀ y₁) (hC₁₂ : 0 < C₁ p₁ y₁)
    (hT : PT = Real.sqrt (C₀ p₁ y₀ / C₀ p₀ y₀ * (C₁ p₁ y₁ / C₁ p₀ y₁))) :
    C₀ p₀ y₀ / C₁ p₁ y₁ =
      PT⁻¹ * tfp C₀ C₁ p₀ p₁ y₀ y₁ *
        Real.sqrt (C₀ p₁ y₀ / C₀ p₁ y₁ * (C₁ p₀ y₀ / C₁ p₀ y₁)) := by
  unfold tfp
  rw [hT, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (by positivity)),
    ← Real.sqrt_mul (by positivity)]
  rw [show (C₀ p₁ y₀ / C₀ p₀ y₀ * (C₁ p₁ y₁ / C₁ p₀ y₁))⁻¹ *
      (C₀ p₁ y₁ / C₁ p₁ y₁ * (C₀ p₀ y₀ / C₁ p₀ y₀)) *
      (C₀ p₁ y₀ / C₀ p₁ y₁ * (C₁ p₀ y₀ / C₁ p₀ y₁)) =
      (C₀ p₀ y₀ / C₁ p₁ y₁) * (C₀ p₀ y₀ / C₁ p₁ y₁) by field_simp]
  exact (Real.sqrt_mul_self (by positivity)).symm

/-- Feenstra (A.21), p. 418: with a single output and constant returns, `Cᵗ(p, y) = y cᵗ(p)`,
and `P_T = [P⁰(p⁰,p¹,y⁰) P¹(p⁰,p¹,y¹)]^{1/2}` (Theorem 3),
`ln TFP = ln P_T − ln[c¹(p¹)/c⁰(p⁰)]`. -/
theorem equation_A_21 (c₀ c₁ : (ι → ℝ) → ℝ) (p₀ p₁ : ι → ℝ) {y₀ y₁ PT : ℝ} (hy₀ : 0 < y₀)
    (hy₁ : 0 < y₁) (hc₀₀ : 0 < c₀ p₀) (hc₀₁ : 0 < c₀ p₁) (hc₁₀ : 0 < c₁ p₀)
    (hc₁₁ : 0 < c₁ p₁)
    (hT : PT = Real.sqrt ((y₀ * c₀ p₁) / (y₀ * c₀ p₀) * ((y₁ * c₁ p₁) / (y₁ * c₁ p₀)))) :
    Real.log (tfp (fun p y => y * c₀ p) (fun p y => y * c₁ p) p₀ p₁ y₀ y₁) =
      Real.log PT - Real.log (c₁ p₁ / c₀ p₀) := by
  have hPT : 0 < PT := by
    rw [hT]
    exact Real.sqrt_pos.mpr (by positivity)
  have key : tfp (fun p y => y * c₀ p) (fun p y => y * c₁ p) p₀ p₁ y₀ y₁ =
      PT / (c₁ p₁ / c₀ p₀) := by
    simp only [tfp]
    rw [hT, show c₁ p₁ / c₀ p₀ = Real.sqrt ((c₁ p₁ / c₀ p₀) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_div' _ (by positivity)]
    congr 1
    field_simp
  rw [key, Real.log_div hPT.ne' (by positivity)]

/-- Feenstra, p. 418: with perfect competition unit cost equals the output price,
`cᵗ(pᵗ) = πᵗ`, and (A.21) becomes the dual Törnqvist productivity measure
`ln TFP = ln P_T − ln(π¹/π⁰)`. -/
theorem equation_A_21_competition (c₀ c₁ : (ι → ℝ) → ℝ) (p₀ p₁ : ι → ℝ) {y₀ y₁ PT π₀ π₁ : ℝ}
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hc₀₀ : 0 < c₀ p₀) (hc₀₁ : 0 < c₀ p₁) (hc₁₀ : 0 < c₁ p₀)
    (hc₁₁ : 0 < c₁ p₁)
    (hT : PT = Real.sqrt ((y₀ * c₀ p₁) / (y₀ * c₀ p₀) * ((y₁ * c₁ p₁) / (y₁ * c₁ p₀))))
    (hπ₀ : c₀ p₀ = π₀) (hπ₁ : c₁ p₁ = π₁) :
    Real.log (tfp (fun p y => y * c₀ p) (fun p y => y * c₁ p) p₀ p₁ y₀ y₁) =
      Real.log PT - Real.log (π₁ / π₀) := by
  rw [equation_A_21 c₀ c₁ p₀ p₁ hy₀ hy₁ hc₀₀ hc₀₁ hc₁₀ hc₁₁ hT, hπ₀, hπ₁]

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- Feenstra (A.20), p. 417, for translog costs with a common symmetric `γ` (Theorem 3): the
total change in costs is the inverse of the observed Törnqvist index, times TFP, times the
output term. -/
theorem equation_A_20_translog {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) :
    translogCost θ₀ p₀ y₀ / translogCost θ₁ p₁ y₁ =
      (tornqvist p₀ p₁ q₀ q₁)⁻¹ * tfp (translogCost θ₀) (translogCost θ₁) p₀ p₁ y₀ y₁ *
        Real.sqrt (translogCost θ₀ p₁ y₀ / translogCost θ₀ p₁ y₁ *
          (translogCost θ₁ p₀ y₀ / translogCost θ₁ p₀ y₁)) :=
  equation_A_20 _ _ p₀ p₁ y₀ y₁ (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (theorem_3 hγ hcommon hp₀ hp₁ hs₀ hs₁).symm

/-- The translog with one output and `β = 1`, `δ = 0`, `φ = 0` has constant returns:
`C(p, y) = y C(p, 1)` for `y > 0`. -/
lemma translogCost_crs (θ : TranslogParams ι (Fin 1)) (hβ : θ.β 0 = 1) (hδ : θ.δ = 0)
    (hφ : θ.φ = 0) (p : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    translogCost θ p (fun _ => y) = y * translogCost θ p (fun _ => 1) := by
  unfold translogCost translogLogCost
  simp only [hβ, hδ, hφ, Fin.sum_univ_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero, Real.log_one, one_mul]
  conv_rhs => rw [← Real.exp_log hy]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Feenstra (A.21), p. 418, for the translog: with one output, constant returns
(`β = 1`, `δ = 0`, `φ = 0`), a common symmetric `γ` and observed shares equal to the translog
shares, `ln TFP = ln P_T(p⁰, p¹, q⁰, q¹) − ln[c¹(p¹)/c⁰(p⁰)]` with the observed Törnqvist index
and `cᵗ(p) = Cᵗ(p, 1)`. -/
theorem equation_A_21_translog {θ₀ θ₁ : TranslogParams ι (Fin 1)}
    (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i) (hcommon : θ₁.γ = θ₀.γ)
    (hβ₀ : θ₀.β 0 = 1) (hδ₀ : θ₀.δ = 0) (hφ₀ : θ₀.φ = 0)
    (hβ₁ : θ₁.β 0 = 1) (hδ₁ : θ₁.δ = 0) (hφ₁ : θ₁.φ = 0)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ (fun _ => y₀) i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ (fun _ => y₁) i) :
    Real.log (tfp (fun p y => translogCost θ₀ p (fun _ => y))
        (fun p y => translogCost θ₁ p (fun _ => y)) p₀ p₁ y₀ y₁) =
      Real.log (tornqvist p₀ p₁ q₀ q₁) -
        Real.log (translogCost θ₁ p₁ (fun _ => 1) / translogCost θ₀ p₀ (fun _ => 1)) := by
  have h3 := theorem_3 hγ hcommon hp₀ hp₁ hs₀ hs₁
  have hC₀ : ∀ p y, 0 < y → translogCost θ₀ p (fun _ => y) =
      y * translogCost θ₀ p (fun _ => 1) := fun p y hy => translogCost_crs θ₀ hβ₀ hδ₀ hφ₀ p hy
  have hC₁ : ∀ p y, 0 < y → translogCost θ₁ p (fun _ => y) =
      y * translogCost θ₁ p (fun _ => 1) := fun p y hy => translogCost_crs θ₁ hβ₁ hδ₁ hφ₁ p hy
  have htfp : tfp (fun p y => translogCost θ₀ p (fun _ => y))
      (fun p y => translogCost θ₁ p (fun _ => y)) p₀ p₁ y₀ y₁ =
      tfp (fun p y => y * translogCost θ₀ p (fun _ => 1))
        (fun p y => y * translogCost θ₁ p (fun _ => 1)) p₀ p₁ y₀ y₁ := by
    simp only [tfp]
    rw [hC₀ p₁ y₁ hy₁, hC₁ p₁ y₁ hy₁, hC₀ p₀ y₀ hy₀, hC₁ p₀ y₀ hy₀]
  rw [htfp]
  refine equation_A_21 _ _ p₀ p₁ hy₀ hy₁ (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) ?_
  rw [← h3, hC₀ p₁ y₀ hy₀, hC₀ p₀ y₀ hy₀, hC₁ p₁ y₁ hy₁, hC₁ p₀ y₁ hy₁]

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The GDP price index and its Laspeyres/Paasche bounds

Feenstra, Appendix A, "GDP Price Index", (A.22)–(A.26) and footnote 6, pp. 418–420. A technology
is any set `S` of pairs `(q, v)` of net outputs `q` (positive for outputs, negative for inputs
such as imported intermediates) and endowments `v`; the GDP function (A.22) is the supremum of
`p·q` over the net outputs feasible with `v`.

* `gdpFunction` (A.22), `gdpPriceIndex` (A.23); `gdpFunction_twoSector`: with no endowment
  argument this is the Chapter 1 GDP function `twoSectorGDP` (1.2).
* `gdpFunction_ge`, `equation_A_24`: a feasible net output earns at most GDP; a
  revenue-maximising choice earns exactly GDP.
* `laspeyres_le_gdpPriceIndex`: `P⁰(p⁰, p¹, v⁰) ≥ P_L`; `gdpPriceIndex_le_paasche`:
  `P¹(p⁰, p¹, v¹) ≤ P_P` (Fisher–Shell, Archibald), p. 419: the reverse of the input-index bounds.
* `gdpPriceIndex_constantTechnology`, `laspeyres_le_paasche_of_constantGDP`: with a constant
  technology and endowment, `P_L ≤ G(p¹, v)/G(p⁰, v) ≤ P_P`, so `P_L ≤ P_P` (p. 420).
* `gdpIndexTriangle_figure_A_1`: a two-good instance (the triangle of Chapter 1) with
  `P_L = 1/2 < G(p¹)/G(p⁰) = 1 < P_P = 2` (Figure A.1: no Gerschenkron effect).
* `gdpMixtureFunction` (A.25), `gdpMixturePriceIndex` (A.26), `theorem_2_gdp`: Theorem 2 for the
  GDP index, with the continuity hypothesis the book omits; `theorem_2_gdp_instance`.
* `quantityLaspeyres`, `quantityPaasche`, `footnote_6`: `Q_L P_P = Q_P P_L = p¹q¹/p⁰q⁰`;
  `footnote_6_quantity_lt`: then `P_P < P_L` implies `Q_P < Q_L`.
-/

namespace Feenstra.IndexNumbers

open Set

variable {ι V : Type*} [Fintype ι]

/-- Feenstra, GDP function (A.22), p. 418: `G(p, v) = max_q {p·q : (q, v) ∈ S}` (as a
supremum). -/
noncomputable def gdpFunction (S : Set ((ι → ℝ) × V)) (p : ι → ℝ) (v : V) : ℝ :=
  sSup ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈ S})

/-- Feenstra, theoretical GDP price index (A.23), p. 419: `P(p⁰, p¹, v) = G(p¹, v)/G(p⁰, v)`. -/
noncomputable def gdpPriceIndex (S : Set ((ι → ℝ) × V)) (p₀ p₁ : ι → ℝ) (v : V) : ℝ :=
  gdpFunction S p₁ v / gdpFunction S p₀ v

/-- The GDP function (A.22) with a fixed endowment is the Chapter 1 GDP function (1.2),
`twoSectorGDP`, of the set of feasible outputs. -/
theorem gdpFunction_twoSector (S : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) (v : V) :
    gdpFunction {x : (Fin 2 → ℝ) × V | x.1 ∈ S ∧ x.2 = v} p v =
      Feenstra.TwoSectorModels.twoSectorGDP S p := by
  unfold gdpFunction Feenstra.TwoSectorModels.twoSectorGDP
  have hset : {q : Fin 2 → ℝ | (q, v) ∈ {x : (Fin 2 → ℝ) × V | x.1 ∈ S ∧ x.2 = v}} = S := by
    ext q
    simp
  rw [hset]
  congr 1
  refine Set.image_congr fun q _ => ?_
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A feasible net output vector earns at most GDP (when the revenues are bounded above). -/
lemma gdpFunction_ge {S : Set ((ι → ℝ) × V)} {p q : ι → ℝ} {v : V}
    (hbdd : BddAbove ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈ S})) (hq : (q, v) ∈ S) :
    ∑ i, q i * p i ≤ gdpFunction S p v :=
  le_csSup hbdd ⟨q, hq, rfl⟩

/-- Feenstra (A.24), p. 419: if `q` is feasible with `v` and maximises revenue `p·q` among the
feasible net outputs, GDP equals the observed value `p·q`. -/
theorem equation_A_24 {S : Set ((ι → ℝ) × V)} {p q : ι → ℝ} {v : V} (hq : (q, v) ∈ S)
    (hmax : ∀ q', (q', v) ∈ S → ∑ i, q' i * p i ≤ ∑ i, q i * p i) :
    gdpFunction S p v = ∑ i, q i * p i := by
  refine IsGreatest.csSup_eq ⟨⟨q, hq, rfl⟩, ?_⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hmax q' hq'

/-- Feenstra, p. 419 (Fisher–Shell 1972, Archibald 1977): the Laspeyres index is a lower bound for
the period-0 theoretical GDP index, `P_L(p⁰, p¹, q⁰, q¹) ≤ P⁰(p⁰, p¹, v⁰)`, when `q⁰` is revenue
maximising (A.24) with positive GDP and revenues at `p¹` are bounded. -/
theorem laspeyres_le_gdpPriceIndex {S₀ : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ : V}
    (hbdd : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v₀) ∈ S₀})) (hq₀ : (q₀, v₀) ∈ S₀)
    (hA24 : gdpFunction S₀ p₀ v₀ = ∑ i, q₀ i * p₀ i) (hpos : 0 < ∑ i, q₀ i * p₀ i) :
    laspeyres p₀ p₁ q₀ q₁ ≤ gdpPriceIndex S₀ p₀ p₁ v₀ := by
  unfold gdpPriceIndex laspeyres
  rw [hA24]
  exact div_le_div_of_nonneg_right (gdpFunction_ge hbdd hq₀) hpos.le

/-- Feenstra, p. 419: the Paasche index is an upper bound for the period-1 theoretical GDP
index, `P¹(p⁰, p¹, v¹) ≤ P_P(p⁰, p¹, q⁰, q¹)`, when `q¹` is revenue maximising (A.24), GDP is
nonnegative and `p⁰·q¹ > 0`. The inequalities are the reverse of the input-index ones because
revenue is maximised. -/
theorem gdpPriceIndex_le_paasche {S₁ : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ} {v₁ : V}
    (hbdd : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v₁) ∈ S₁})) (hq₁ : (q₁, v₁) ∈ S₁)
    (hA24 : gdpFunction S₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) (hnn : 0 ≤ ∑ i, q₁ i * p₁ i)
    (hpos : 0 < ∑ i, q₁ i * p₀ i) :
    gdpPriceIndex S₁ p₀ p₁ v₁ ≤ paasche p₀ p₁ q₀ q₁ := by
  unfold gdpPriceIndex paasche
  rw [hA24]
  exact div_le_div_of_nonneg_left hnn hpos (gdpFunction_ge hbdd hq₁)

/-- Feenstra, p. 420: with a constant technology `S` and endowment `v`, revenue-maximising data
give `P_L ≤ G(p¹, v)/G(p⁰, v)` and `G(p¹, v)/G(p⁰, v) ≤ P_P`. -/
theorem gdpPriceIndex_constantTechnology {S : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ} {v : V}
    (hbdd₀ : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v) ∈ S}))
    (hbdd₁ : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v) ∈ S}))
    (hq₀ : (q₀, v) ∈ S) (hq₁ : (q₁, v) ∈ S)
    (hA24₀ : gdpFunction S p₀ v = ∑ i, q₀ i * p₀ i)
    (hA24₁ : gdpFunction S p₁ v = ∑ i, q₁ i * p₁ i) (hpos₀ : 0 < ∑ i, q₀ i * p₀ i)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) (hpos₁ : 0 < ∑ i, q₁ i * p₀ i) :
    laspeyres p₀ p₁ q₀ q₁ ≤ gdpPriceIndex S p₀ p₁ v ∧
      gdpPriceIndex S p₀ p₁ v ≤ paasche p₀ p₁ q₀ q₁ :=
  ⟨laspeyres_le_gdpPriceIndex hbdd₁ hq₀ hA24₀ hpos₀,
    gdpPriceIndex_le_paasche hbdd₀ hq₁ hA24₁ hnn₁ hpos₁⟩

/-- Feenstra, p. 420: with a constant technology and endowment, revenue maximisation makes the
Paasche GDP price index at least the Laspeyres one (producers shift towards the goods whose
prices rise most). -/
theorem laspeyres_le_paasche_of_constantGDP {S : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ}
    {v : V} (hbdd₀ : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v) ∈ S}))
    (hbdd₁ : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v) ∈ S}))
    (hq₀ : (q₀, v) ∈ S) (hq₁ : (q₁, v) ∈ S)
    (hA24₀ : gdpFunction S p₀ v = ∑ i, q₀ i * p₀ i)
    (hA24₁ : gdpFunction S p₁ v = ∑ i, q₁ i * p₁ i) (hpos₀ : 0 < ∑ i, q₀ i * p₀ i)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) (hpos₁ : 0 < ∑ i, q₁ i * p₀ i) :
    laspeyres p₀ p₁ q₀ q₁ ≤ paasche p₀ p₁ q₀ q₁ := by
  obtain ⟨h1, h2⟩ := gdpPriceIndex_constantTechnology hbdd₀ hbdd₁ hq₀ hq₁ hA24₀ hA24₁ hpos₀
    hnn₁ hpos₁
  exact h1.trans h2

/-- The technology of the Chapter 1 triangle `{q ≥ 0 : q₁ + q₂ ≤ 1}` with a trivial endowment. -/
def gdpIndexTriangleTech : Set ((Fin 2 → ℝ) × Unit) :=
  {x | x.1 ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle}

/-- On the triangle, revenue at prices `p ≥ 0` is at most `max p₁ p₂`. -/
lemma gdpIndexTriangle_revenue_le {p q : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : q ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle) :
    ∑ i, q i * p i ≤ max (p 0) (p 1) := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [Fin.sum_univ_two]
  have a := le_max_left (p 0) (p 1)
  have b := le_max_right (p 0) (p 1)
  nlinarith [hp 0, hp 1]

/-- Feenstra, Figure A.1, p. 421, as a two-good instance of `gdpPriceIndex_constantTechnology`
(technology the Chapter 1 triangle): prices `p⁰ = (1, 2)`, `p¹ = (2, 1)`, revenue-maximising
outputs `q⁰ = (0, 1)`, `q¹ = (1, 0)` give `P_L = 1/2`, `G(p¹)/G(p⁰) = 1` and `P_P = 2`, so the
Paasche index exceeds the Laspeyres index (no Gerschenkron effect with constant technology). -/
theorem gdpIndexTriangle_figure_A_1 :
    laspeyres ![1, 2] ![2, 1] ![0, 1] ![1, 0] = 1 / 2 ∧
      gdpPriceIndex gdpIndexTriangleTech ![1, 2] ![2, 1] () = 1 ∧
      paasche ![1, 2] ![2, 1] ![0, 1] ![1, 0] = 2 := by
  have hmax : ∀ (p q : Fin 2 → ℝ), (∀ i, 0 ≤ p i) →
      q ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle →
      ∑ i, q i * p i = max (p 0) (p 1) → gdpFunction gdpIndexTriangleTech p () =
        max (p 0) (p 1) := by
    intro p q hp hq hval
    rw [← hval]
    exact equation_A_24 (S := gdpIndexTriangleTech) hq fun q' hq' => by
      rw [hval]; exact gdpIndexTriangle_revenue_le hp hq'
  have hp₀ : ∀ i, (0 : ℝ) ≤ ![1, 2] i := by intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) ≤ ![2, 1] i := by intro i; fin_cases i <;> norm_num
  have hT : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      ![a, b] ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle := by
    intro a b ha hb hab
    exact ⟨ha, hb, hab⟩
  have G₀ := hmax ![1, 2] ![0, 1] hp₀ (hT 0 1 le_rfl zero_le_one (by norm_num))
    (by norm_num [Fin.sum_univ_two])
  have G₁ := hmax ![2, 1] ![1, 0] hp₁ (hT 1 0 zero_le_one le_rfl (by norm_num))
    (by norm_num [Fin.sum_univ_two])
  refine ⟨by norm_num [laspeyres, Fin.sum_univ_two], ?_,
    by norm_num [paasche, Fin.sum_univ_two]⟩
  unfold gdpPriceIndex
  rw [G₀, G₁]
  norm_num

/-- Feenstra (A.25), p. 420: the GDP function of the α-mixture technology `(1 − α)S⁰ + αS¹`
with the mixed endowment `(1 − α)v⁰ + αv¹`. -/
noncomputable def gdpMixtureFunction {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ)))
    (v₀ v₁ : κ → ℝ) (p : ι → ℝ) (α : ℝ) : ℝ :=
  gdpFunction (mixtureTech S₀ S₁ α) p ((1 - α) • v₀ + α • v₁)

/-- Feenstra (A.26), p. 420: `P(p⁰, p¹, α) = G(p¹, α)/G(p⁰, α)`. -/
noncomputable def gdpMixturePriceIndex {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ)))
    (v₀ v₁ : κ → ℝ) (p₀ p₁ : ι → ℝ) (α : ℝ) : ℝ :=
  gdpMixtureFunction S₀ S₁ v₀ v₁ p₁ α / gdpMixtureFunction S₀ S₁ v₀ v₁ p₀ α

/-- At `α = 0` the mixture GDP function is `G⁰(p, v⁰)` (when `S¹` is nonempty). -/
lemma gdpMixtureFunction_zero {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₁ : S₁.Nonempty)
    (v₀ v₁ : κ → ℝ) (p : ι → ℝ) : gdpMixtureFunction S₀ S₁ v₀ v₁ p 0 = gdpFunction S₀ p v₀ := by
  unfold gdpMixtureFunction
  rw [mixtureTech_zero S₀ S₁ h₁, sub_zero, one_smul, zero_smul, add_zero]

/-- At `α = 1` the mixture GDP function is `G¹(p, v¹)` (when `S⁰` is nonempty). -/
lemma gdpMixtureFunction_one {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₀ : S₀.Nonempty)
    (v₀ v₁ : κ → ℝ) (p : ι → ℝ) : gdpMixtureFunction S₀ S₁ v₀ v₁ p 1 = gdpFunction S₁ p v₁ := by
  unfold gdpMixtureFunction
  rw [mixtureTech_one S₀ S₁ h₀, sub_self, one_smul, zero_smul, zero_add]

/-- **Theorem 2 for the GDP index** (Diewert 1983), Feenstra p. 420: with revenue-maximising
data (A.24) in both periods there is `α ∈ [0, 1]` with `P(p⁰, p¹, α)` of (A.26) between `P_L` and
`P_P`. As for the input index, the book omits the hypothesis that `α ↦ G(p, α)` is continuous on
`[0, 1]`; it is assumed here, with `G(p⁰, α) ≠ 0`. The proof is the intermediate-value step
`theorem_2_abstract` applied to `−P`, since the endpoint bounds are reversed. -/
theorem theorem_2_gdp {κ : Type*} {S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))} {p₀ p₁ q₀ q₁ : ι → ℝ}
    {v₀ v₁ : κ → ℝ}
    (hbdd₀ : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v₀) ∈ S₀}))
    (hbdd₁ : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v₁) ∈ S₁}))
    (hq₀ : (q₀, v₀) ∈ S₀) (hq₁ : (q₁, v₁) ∈ S₁)
    (hA24₀ : gdpFunction S₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hA24₁ : gdpFunction S₁ p₁ v₁ = ∑ i, q₁ i * p₁ i)
    (hpos₀ : 0 < ∑ i, q₀ i * p₀ i) (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i)
    (hpos₁ : 0 < ∑ i, q₁ i * p₀ i)
    (hcont₀ : ContinuousOn (gdpMixtureFunction S₀ S₁ v₀ v₁ p₀) (Icc 0 1))
    (hcont₁ : ContinuousOn (gdpMixtureFunction S₀ S₁ v₀ v₁ p₁) (Icc 0 1))
    (hne : ∀ α ∈ Icc (0 : ℝ) 1, gdpMixtureFunction S₀ S₁ v₀ v₁ p₀ α ≠ 0) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ q₀ q₁ ≤ gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ≤ paasche p₀ p₁ q₀ q₁) ∨
        (paasche p₀ p₁ q₀ q₁ ≤ gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ≤ laspeyres p₀ p₁ q₀ q₁) := by
  have hn₀ : S₀.Nonempty := ⟨_, hq₀⟩
  have hn₁ : S₁.Nonempty := ⟨_, hq₁⟩
  have h0 : laspeyres p₀ p₁ q₀ q₁ ≤ gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ 0 := by
    unfold gdpMixturePriceIndex
    rw [gdpMixtureFunction_zero S₀ S₁ hn₁, gdpMixtureFunction_zero S₀ S₁ hn₁]
    exact laspeyres_le_gdpPriceIndex hbdd₀ hq₀ hA24₀ hpos₀
  have h1 : gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ 1 ≤ paasche p₀ p₁ q₀ q₁ := by
    unfold gdpMixturePriceIndex
    rw [gdpMixtureFunction_one S₀ S₁ hn₀, gdpMixtureFunction_one S₀ S₁ hn₀]
    exact gdpPriceIndex_le_paasche hbdd₁ hq₁ hA24₁ hnn₁ hpos₁
  obtain ⟨α, hα, h⟩ := theorem_2_abstract (P := fun α => -gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α)
    (PL := -laspeyres p₀ p₁ q₀ q₁) (PP := -paasche p₀ p₁ q₀ q₁)
    (hcont₁.div hcont₀ hne).neg (neg_le_neg h0) (neg_le_neg h1)
  refine ⟨α, hα, ?_⟩
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨neg_le_neg_iff.mp b, neg_le_neg_iff.mp a⟩
  · exact Or.inl ⟨neg_le_neg_iff.mp b, neg_le_neg_iff.mp a⟩

/-- The mixture GDP function of single-point technologies `Sᵗ = {(bᵗ, vᵗ)}`: the mixture
produces `(1 − α)b⁰ + αb¹`, so `G(p, α) = ∑ ((1 − α)bᵢ⁰ + αbᵢ¹) pᵢ`. -/
lemma gdpMixtureFunction_singleton {κ : Type*} (b₀ b₁ p : ι → ℝ) (v₀ v₁ : κ → ℝ) (α : ℝ) :
    gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p α =
      ∑ i, ((1 - α) * b₀ i + α * b₁ i) * p i := by
  unfold gdpMixtureFunction mixtureTech gdpFunction
  rw [Set.smul_set_singleton, Set.smul_set_singleton, Set.singleton_add_singleton]
  have hset : {q | (q, (1 - α) • v₀ + α • v₁) ∈
      ({(1 - α) • (b₀, v₀) + α • (b₁, v₁)} : Set ((ι → ℝ) × (κ → ℝ)))} =
      {(1 - α) • b₀ + α • b₁} := by
    ext q
    simp [Prod.ext_iff]
  rw [hset, Set.image_singleton, csSup_singleton]
  simp

/-- Non-vacuity of `theorem_2_gdp`: single-point technologies `Sᵗ = {(bᵗ, vᵗ)}` (net outputs of
any sign) with `p⁰·b⁰ > 0`, `p⁰·b¹ > 0` and `p¹·b¹ ≥ 0` satisfy every hypothesis. -/
theorem theorem_2_gdp_instance {κ : Type*} (b₀ b₁ p₀ p₁ : ι → ℝ) (v₀ v₁ : κ → ℝ)
    (hc₀ : 0 < ∑ i, b₀ i * p₀ i) (hc₁ : 0 < ∑ i, b₁ i * p₀ i) (hn₁ : 0 ≤ ∑ i, b₁ i * p₁ i) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ b₀ b₁ ≤ gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ≤ paasche p₀ p₁ b₀ b₁) ∨
        (paasche p₀ p₁ b₀ b₁ ≤ gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ≤ laspeyres p₀ p₁ b₀ b₁) := by
  have hG : ∀ (b p : ι → ℝ) (v : κ → ℝ),
      gdpFunction ({(b, v)} : Set ((ι → ℝ) × (κ → ℝ))) p v = ∑ i, b i * p i := fun b p v =>
    equation_A_24 rfl fun q' hq' => by
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hq'
      rw [hq'.1]
  have hbdd : ∀ (b p : ι → ℝ) (v : κ → ℝ),
      BddAbove ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈
        ({(b, v)} : Set ((ι → ℝ) × (κ → ℝ)))}) := by
    intro b p v
    refine ⟨∑ i, b i * p i, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    rw [hq.1]
  have hcont : ∀ p : ι → ℝ,
      ContinuousOn (gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p) (Icc 0 1) := by
    intro p
    have : gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p =
        fun α => ∑ i, ((1 - α) * b₀ i + α * b₁ i) * p i :=
      funext fun α => gdpMixtureFunction_singleton b₀ b₁ p v₀ v₁ α
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  have hne : ∀ α ∈ Icc (0 : ℝ) 1, gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ α ≠ 0 := by
    rintro α ⟨h0, h1⟩
    rw [gdpMixtureFunction_singleton]
    have hsplit : ∑ i, ((1 - α) * b₀ i + α * b₁ i) * p₀ i =
        (1 - α) * ∑ i, b₀ i * p₀ i + α * ∑ i, b₁ i * p₀ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have : 0 ≤ (1 - α) * ∑ i, b₀ i * p₀ i := mul_nonneg (by linarith) hc₀.le
    rcases eq_or_lt_of_le h0 with h0 | h0
    · subst h0; norm_num; exact hc₀.ne'
    · have : 0 < α * ∑ i, b₁ i * p₀ i := mul_pos h0 hc₁
      linarith
  exact theorem_2_gdp (hbdd b₀ p₁ v₀) (hbdd b₁ p₀ v₁) rfl rfl (hG _ _ _) (hG _ _ _) hc₀ hn₁ hc₁
    (hcont p₀) (hcont p₁) hne

/-- Feenstra, footnote 6, p. 420: the Laspeyres quantity index `Q_L = P_L(q⁰, q¹, p⁰, p¹)`
(prices and quantities swap roles), `p⁰·q¹ / p⁰·q⁰`. -/
noncomputable def quantityLaspeyres (p₀ p₁ q₀ q₁ : ι → ℝ) : ℝ := laspeyres q₀ q₁ p₀ p₁

/-- Feenstra, footnote 6, p. 420: the Paasche quantity index `Q_P = P_P(q⁰, q¹, p⁰, p¹)`,
`p¹·q¹ / p¹·q⁰`. -/
noncomputable def quantityPaasche (p₀ p₁ q₀ q₁ : ι → ℝ) : ℝ := paasche q₀ q₁ p₀ p₁

/-- Feenstra, footnote 6, p. 420: `Q_L P_P = Q_P P_L = p¹·q¹ / p⁰·q⁰`, the ratio of total
spending (when `p⁰·q¹ ≠ 0` and `p¹·q⁰ ≠ 0`). -/
theorem footnote_6 (p₀ p₁ q₀ q₁ : ι → ℝ) (h₀₁ : ∑ i, q₁ i * p₀ i ≠ 0)
    (h₁₀ : ∑ i, q₀ i * p₁ i ≠ 0) :
    quantityLaspeyres p₀ p₁ q₀ q₁ * paasche p₀ p₁ q₀ q₁ =
        (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i ∧
      quantityPaasche p₀ p₁ q₀ q₁ * laspeyres p₀ p₁ q₀ q₁ =
        (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i := by
  unfold quantityLaspeyres quantityPaasche laspeyres paasche
  have e : ∀ a b : ι → ℝ, ∑ i, a i * b i = ∑ i, b i * a i := fun a b =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e p₀ q₁, e p₀ q₀, e p₁ q₁, e p₁ q₀]
  constructor
  · rw [div_mul_div_comm, mul_comm (∑ i, q₁ i * p₀ i), mul_div_mul_right _ _ h₀₁]
  · rw [div_mul_div_comm, mul_comm (∑ i, q₀ i * p₁ i) (∑ i, q₀ i * p₀ i),
      mul_div_mul_right _ _ h₁₀]

/-- Feenstra, footnote 6, p. 420: with positive spending ratio, `P_P < P_L` implies
`Q_P < Q_L` (the Gerschenkron effect for prices carries over to quantities). -/
theorem footnote_6_quantity_lt (p₀ p₁ q₀ q₁ : ι → ℝ) (h₀₁ : ∑ i, q₁ i * p₀ i ≠ 0)
    (h₁₀ : ∑ i, q₀ i * p₁ i ≠ 0) (hP : 0 < paasche p₀ p₁ q₀ q₁)
    (hX : 0 < (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i)
    (hlt : paasche p₀ p₁ q₀ q₁ < laspeyres p₀ p₁ q₀ q₁) :
    quantityPaasche p₀ p₁ q₀ q₁ < quantityLaspeyres p₀ p₁ q₀ q₁ := by
  obtain ⟨h1, h2⟩ := footnote_6 p₀ p₁ q₀ q₁ h₀₁ h₁₀
  have hL : 0 < laspeyres p₀ p₁ q₀ q₁ := hP.trans hlt
  have hQL : quantityLaspeyres p₀ p₁ q₀ q₁ = _ / paasche p₀ p₁ q₀ q₁ :=
    eq_div_of_mul_eq hP.ne' h1
  have hQP : quantityPaasche p₀ p₁ q₀ q₁ = _ / laspeyres p₀ p₁ q₀ q₁ :=
    eq_div_of_mul_eq hL.ne' h2
  rw [hQL, hQP]
  exact div_lt_div_of_pos_left hX hP hlt

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The translog GDP function and Theorem 4 (Caves–Christensen–Diewert 1982)

Feenstra, Appendix A, (A.27)–(A.30), pp. 423–424. The translog GDP function (A.27) has the same
form as the translog cost function (A.14), with the endowments `v` in place of the outputs `y`,
so it reuses `TranslogParams` and `translogCost`.

* `translogGDP` (A.27); `equation_A_28`: under (A.28) (`TranslogRestrictions`) it is linearly
  homogeneous in prices; `TranslogGDPEndowmentRestrictions` (A.29), `translogGDPSwap`,
  `translogLogCost_swap`, `equation_A_29`: under (A.29) it is linearly homogeneous in endowments.
* `translogGDP_hotelling`: if `q` is revenue maximising, `p'·q ≤ G(p', v)` for all positive `p'`
  with equality at `p` (A.24), the observed net-output shares `pᵢqᵢ/p·q` are the translog shares
  `∂ln G/∂ln pᵢ` (Hotelling's lemma); `translogGDP_revenue_le_of_gdpFunction`: the first
  hypothesis holds when the translog is the GDP function (A.22) of a technology containing `q`.
* `theorem_4_log`, `theorem_4`: **Theorem 4 (CCD 1982)**, (A.30),
  `[P⁰(p⁰, p¹, v⁰) P¹(p⁰, p¹, v¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)`, for net outputs of any sign.
* `translogGDPImportParams`, `translogGDPImport_eq`, `theorem_4_instance`: the GDP function
  `G(p, v) = v p₁²/p₂` (good 1 produced, good 2 an imported input with `q₂ < 0`) satisfies every
  hypothesis (non-vacuity), including (A.28) and (A.29).
-/

namespace Feenstra.IndexNumbers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feenstra, translog GDP function (A.27), p. 423: `ln G(p, v) = α₀ + ∑ αᵢ ln pᵢ + ∑ βₖ ln vₖ +
½ ∑∑ γᵢⱼ ln pᵢ ln pⱼ + ½ ∑∑ δₖₗ ln vₖ ln vₗ + ∑∑ φᵢₖ ln pᵢ ln vₖ`; the form of (A.14) with the
endowments in place of the outputs. -/
noncomputable def translogGDP (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) : ℝ :=
  translogCost θ p v

/-- Feenstra (A.28), p. 423: under `γᵢⱼ = γⱼᵢ`, `∑ αᵢ = 1`, `∑ᵢ γᵢⱼ = ∑ᵢ φᵢₖ = 0`
(`TranslogRestrictions`), the translog GDP function is linearly homogeneous in prices. -/
theorem equation_A_28 (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (v : κ → ℝ) {c : ℝ} (hc : 0 < c) :
    translogGDP θ (fun i => c * p i) v = c * translogGDP θ p v :=
  equation_A_15 θ hθ hp v hc

/-- Feenstra (A.29), p. 423: `δₖₗ = δₗₖ`, `∑ βₖ = 1`, `∑ₖ δₖₗ = 0` and `∑ₖ φᵢₖ = 0`. -/
def TranslogGDPEndowmentRestrictions (θ : TranslogParams ι κ) : Prop :=
  (∀ k l, θ.δ k l = θ.δ l k) ∧ ∑ k, θ.β k = 1 ∧ (∀ l, ∑ k, θ.δ k l = 0) ∧
    (∀ i, ∑ k, θ.φ i k = 0)

/-- The translog parameters with the roles of prices and endowments exchanged. -/
def translogGDPSwap (θ : TranslogParams ι κ) : TranslogParams κ ι where
  α₀ := θ.α₀
  α := θ.β
  β := θ.α
  γ := θ.δ
  δ := θ.γ
  φ := fun k i => θ.φ i k

/-- The translog is symmetric in its two arguments once the parameters are swapped. -/
lemma translogLogCost_swap (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) :
    translogLogCost θ p v = translogLogCost (translogGDPSwap θ) v p := by
  unfold translogLogCost translogGDPSwap
  simp only
  rw [Finset.sum_comm (f := fun k i => θ.φ i k * Real.log (v k) * Real.log (p i))]
  have h : ∑ i, ∑ k, θ.φ i k * Real.log (v k) * Real.log (p i) =
      ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (v k) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- Feenstra (A.29), p. 423: under (A.29) the translog GDP function is linearly homogeneous in
the endowments (positive endowments), `G(p, cv) = c G(p, v)`. -/
theorem equation_A_29 (θ : TranslogParams ι κ) (hθ : TranslogGDPEndowmentRestrictions θ)
    (p : ι → ℝ) {v : κ → ℝ} (hv : ∀ k, 0 < v k) {c : ℝ} (hc : 0 < c) :
    translogGDP θ p (fun k => c * v k) = c * translogGDP θ p v := by
  obtain ⟨hδ, hβ, hδ0, hφ⟩ := hθ
  have hθ' : TranslogRestrictions (translogGDPSwap θ) := ⟨hδ, hβ, hδ0, hφ⟩
  have h := equation_A_15 (translogGDPSwap θ) hθ' hv p hc
  unfold translogGDP translogCost
  unfold translogCost at h
  rw [translogLogCost_swap, translogLogCost_swap θ p v, h]

/-- Revenue maximisation with the translog as GDP function: if the translog equals the GDP
function (A.22) of a technology `S` at all positive prices, and `q` is feasible with `v` with
bounded revenues, then `p'·q ≤ G(p', v)` at all positive `p'`. -/
theorem translogGDP_revenue_le_of_gdpFunction {θ : TranslogParams ι κ}
    {S : Set ((ι → ℝ) × (κ → ℝ))} {q : ι → ℝ} {v : κ → ℝ}
    (hG : ∀ p : ι → ℝ, (∀ i, 0 < p i) → gdpFunction S p v = translogGDP θ p v)
    (hbdd : ∀ p : ι → ℝ, BddAbove ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈ S}))
    (hq : (q, v) ∈ S) (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∑ i, q i * p i ≤ translogGDP θ p v := by
  rw [← hG p hp]
  exact gdpFunction_ge (hbdd p) hq

/-- Hotelling's lemma for the translog GDP function, Feenstra p. 424: if `q` earns at most
`G(p', v)` at every positive `p'` and exactly `G(p, v)` at `p` (revenue maximisation, (A.24)),
the observed net-output shares `pᵢqᵢ / p·q` equal the translog shares `∂ln G/∂ln pᵢ`. The
`qᵢ` may have any sign. -/
theorem translogGDP_hotelling (θ : TranslogParams ι κ) (hγ : ∀ i j, θ.γ i j = θ.γ j i)
    {p q : ι → ℝ} {v : κ → ℝ} (hp : ∀ i, 0 < p i)
    (hmax : ∀ p' : ι → ℝ, (∀ i, 0 < p' i) → ∑ i, q i * p' i ≤ translogGDP θ p' v)
    (hA24 : translogGDP θ p v = ∑ i, q i * p i) (i : ι) :
    expenditureShare p q i = translogShare θ p v i := by
  classical
  set e : ι → ℝ := fun k => if k = i then 1 else 0 with he
  have hp0 : (fun k => Real.exp (Real.log (p k) + 0 * e k)) = p := funext fun k => by
    rw [zero_mul, add_zero, Real.exp_log (hp k)]
  have hG : HasDerivAt
      (fun t : ℝ => translogGDP θ (fun k => Real.exp (Real.log (p k) + t * e k)) v)
      (translogGDP θ p v * translogShare θ p v i) 0 := by
    have h := (translogShare_hasDerivAt θ hγ p e v).exp
    unfold translogGDP translogCost
    convert h using 1
    rw [hp0]
    congr 1
    simp [he]
  have hH : HasDerivAt (fun t : ℝ => ∑ k, q k * Real.exp (Real.log (p k) + t * e k))
      (q i * p i) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℝ))
      (A := fun k t => q k * Real.exp (Real.log (p k) + t * e k))
      (A' := fun k => q k * (Real.exp (Real.log (p k) + 0 * e k) * e k))
      fun k _ => (((hasDerivAt_mul_const (e k)).const_add (Real.log (p k))).exp).const_mul (q k)
    convert h using 1
    simp [he, Real.exp_log (hp i)]
  have hmin : IsLocalMin (fun t : ℝ => translogGDP θ (fun k => Real.exp (Real.log (p k) +
      t * e k)) v - ∑ k, q k * Real.exp (Real.log (p k) + t * e k)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : translogGDP θ (fun k => Real.exp (Real.log (p k) + 0 * e k)) v -
        ∑ k, q k * Real.exp (Real.log (p k) + 0 * e k) = 0 := by
      rw [hp0, hA24]
      simp only [zero_mul, add_zero, Real.exp_log (hp _), sub_self]
    have ht := hmax (fun k => Real.exp (Real.log (p k) + t * e k)) fun k => Real.exp_pos _
    simp only at h0 ⊢
    rw [h0]
    linarith
  have hd := hmin.hasDerivAt_eq_zero (hG.sub hH)
  have hGpos : 0 < translogGDP θ p v := Real.exp_pos _
  unfold expenditureShare
  have hsum : ∑ j, p j * q j = translogGDP θ p v := by
    rw [hA24]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hsum, div_eq_iff hGpos.ne']
  linarith

/-- **Theorem 4 (Caves–Christensen–Diewert 1982)** in logs, Feenstra (A.30), p. 424: with a
common symmetric `γ` and revenue-maximising net outputs in both periods,
`½ [ln P⁰(p⁰, p¹, v⁰) + ln P¹(p⁰, p¹, v¹)] = ln P_T(p⁰, p¹, q⁰, q¹)`. -/
theorem theorem_4_log {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hmax₀ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) :
    (1 / 2) * ((translogLogCost θ₀ p₁ v₀ - translogLogCost θ₀ p₀ v₀) +
      (translogLogCost θ₁ p₁ v₁ - translogLogCost θ₁ p₀ v₁)) =
        Real.log (tornqvist p₀ p₁ q₀ q₁) := by
  have hγ₁ : ∀ i j, θ₁.γ i j = θ₁.γ j i := by rw [hcommon]; exact hγ
  exact theorem_3_log hγ hcommon hp₀ hp₁ (translogGDP_hotelling θ₀ hγ hp₀ hmax₀ hA24₀)
    (translogGDP_hotelling θ₁ hγ₁ hp₁ hmax₁ hA24₁)

/-- **Theorem 4 (Caves–Christensen–Diewert 1982)**, Feenstra (A.30), p. 424: with a common
symmetric `γ` and revenue-maximising net outputs `qᵗ` at `pᵗ` (any signs: outputs positive,
inputs negative), `[P⁰(p⁰, p¹, v⁰) P¹(p⁰, p¹, v¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)`. Homogeneity in
`v` (A.29) is not needed. -/
theorem theorem_4 {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hmax₀ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) :
    Real.sqrt (translogGDP θ₀ p₁ v₀ / translogGDP θ₀ p₀ v₀ *
      (translogGDP θ₁ p₁ v₁ / translogGDP θ₁ p₀ v₁)) = tornqvist p₀ p₁ q₀ q₁ := by
  have hγ₁ : ∀ i j, θ₁.γ i j = θ₁.γ j i := by rw [hcommon]; exact hγ
  exact theorem_3 hγ hcommon hp₀ hp₁ (translogGDP_hotelling θ₀ hγ hp₀ hmax₀ hA24₀)
    (translogGDP_hotelling θ₁ hγ₁ hp₁ hmax₁ hA24₁)

/-- Translog GDP parameters for `G(p, v) = e^{a} v p₁²/p₂`: `α = (2, −1)`, `β = 1`, all
second-order terms zero, `α₀ = a`. -/
noncomputable def translogGDPImportParams (a : ℝ) : TranslogParams (Fin 2) (Fin 1) where
  α₀ := a
  α := ![2, -1]
  β := fun _ => 1
  γ := 0
  δ := 0
  φ := 0

/-- The translog with `translogGDPImportParams a` is `G(p, v) = e^{a} v p₁²/p₂`. -/
lemma translogGDPImport_eq (a : ℝ) {p : Fin 2 → ℝ} {v : Fin 1 → ℝ} (hp : ∀ i, 0 < p i)
    (hv : 0 < v 0) :
    translogGDP (translogGDPImportParams a) p v = Real.exp a * (v 0 * p 0 ^ 2 / p 1) := by
  have hlog : translogLogCost (translogGDPImportParams a) p v =
      a + Real.log (v 0 * p 0 ^ 2 / p 1) := by
    rw [Real.log_div (by have := hp 0; positivity) (hp 1).ne',
      Real.log_mul hv.ne' (by have := hp 0; positivity), Real.log_pow]
    simp [translogLogCost, translogGDPImportParams, Fin.sum_univ_two]
    ring
  unfold translogGDP translogCost
  rw [hlog, Real.exp_add, Real.exp_log (by have := hp 0; have := hp 1; positivity)]

/-- The revenue-maximising net outputs of `G(p, v) = e^{a} v p₁²/p₂`:
`q = e^{a} v (2p₁/p₂, −p₁²/p₂²)`; good 2 is an input. -/
noncomputable def translogGDPImportQuantity (a : ℝ) (p : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    Fin 2 → ℝ :=
  ![Real.exp a * v 0 * (2 * p 0 / p 1), -(Real.exp a * v 0 * (p 0 ^ 2 / p 1 ^ 2))]

/-- The net outputs `translogGDPImportQuantity` are revenue maximising: they earn at most
`G(p', v)` at every positive `p'`, with equality at `p`. -/
lemma translogGDPImport_max (a : ℝ) {p : Fin 2 → ℝ} {v : Fin 1 → ℝ} (hp : ∀ i, 0 < p i)
    (hv : 0 < v 0) :
    (∀ p' : Fin 2 → ℝ, (∀ i, 0 < p' i) →
      ∑ i, translogGDPImportQuantity a p v i * p' i ≤ translogGDP (translogGDPImportParams a) p' v)
      ∧ translogGDP (translogGDPImportParams a) p v =
        ∑ i, translogGDPImportQuantity a p v i * p i := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hE := Real.exp_pos a
  refine ⟨fun p' hp' => ?_, ?_⟩
  · have h0 := hp' 0
    have h1 := hp' 1
    rw [translogGDPImport_eq a hp' hv]
    simp only [translogGDPImportQuantity, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have key : Real.exp a * v 0 * (2 * p 0 / p 1) * p' 0 +
        -(Real.exp a * v 0 * (p 0 ^ 2 / p 1 ^ 2)) * p' 1 ≤
        Real.exp a * (v 0 * p' 0 ^ 2 / p' 1) := by
      rw [← sub_nonneg]
      have e : Real.exp a * (v 0 * p' 0 ^ 2 / p' 1) -
          (Real.exp a * v 0 * (2 * p 0 / p 1) * p' 0 +
            -(Real.exp a * v 0 * (p 0 ^ 2 / p 1 ^ 2)) * p' 1) =
          Real.exp a * v 0 * (p' 0 * p 1 - p 0 * p' 1) ^ 2 / (p' 1 * p 1 ^ 2) := by
        field_simp
        ring
      rw [e]
      positivity
    exact key
  · rw [translogGDPImport_eq a hp hv]
    simp only [translogGDPImportQuantity, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    ring

/-- Non-vacuity of `theorem_4`: with `G⁰ = translogGDPImportParams a₀` and
`G¹ = translogGDPImportParams a₁` (technical change `a₁ − a₀`, common `γ = 0`), the parameters
satisfy (A.28) and (A.29), the net outputs `translogGDPImportQuantity` (with an imported input,
`q₂ < 0`) are revenue maximising, and the conclusion (A.30) holds. -/
theorem theorem_4_instance (a₀ a₁ : ℝ) {p₀ p₁ : Fin 2 → ℝ} {v₀ v₁ : Fin 1 → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : 0 < v₀ 0) (hv₁ : 0 < v₁ 0) :
    TranslogRestrictions (translogGDPImportParams a₀) ∧
      TranslogGDPEndowmentRestrictions (translogGDPImportParams a₀) ∧
      translogGDPImportQuantity a₀ p₀ v₀ 1 < 0 ∧
      Real.sqrt (translogGDP (translogGDPImportParams a₀) p₁ v₀ /
        translogGDP (translogGDPImportParams a₀) p₀ v₀ *
        (translogGDP (translogGDPImportParams a₁) p₁ v₁ /
          translogGDP (translogGDPImportParams a₁) p₀ v₁)) =
        tornqvist p₀ p₁ (translogGDPImportQuantity a₀ p₀ v₀)
          (translogGDPImportQuantity a₁ p₁ v₁) := by
  obtain ⟨hm₀, hA₀⟩ := translogGDPImport_max a₀ hp₀ hv₀
  obtain ⟨hm₁, hA₁⟩ := translogGDPImport_max a₁ hp₁ hv₁
  refine ⟨⟨fun i j => rfl, ?_, fun j => by simp [translogGDPImportParams],
      fun k => by simp [translogGDPImportParams]⟩,
    ⟨fun k l => rfl, by simp [translogGDPImportParams], fun l => by
      simp [translogGDPImportParams], fun i => by simp [translogGDPImportParams]⟩, ?_,
    theorem_4 (θ₀ := translogGDPImportParams a₀) (θ₁ := translogGDPImportParams a₁)
      (fun i j => rfl) rfl hp₀ hp₁ hm₀ hA₀ hm₁ hA₁⟩
  · simp [translogGDPImportParams, Fin.sum_univ_two]
    norm_num
  · have := hp₀ 0
    have := hp₀ 1
    have := Real.exp_pos a₀
    simp only [translogGDPImportQuantity, Matrix.cons_val_one, Matrix.cons_val_zero,
      neg_lt_zero]
    positivity

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The terms of trade index

Feenstra, Appendix A, "Terms of Trade and Productivity", (A.31)–(A.32), pp. 424–425.

* `termsOfTrade` (A.31): the GDP price index divided by the cost-of-living index.
* `termsOfTrade_shares`: under balanced trade `p·y = p·q`, the difference between the production
  share and the consumption share of good `i` is its net-export share `pᵢxᵢ/p·y`.
* `equation_A_32`: under balanced trade in both periods,
  `ln P_T(p⁰, p¹, y⁰, y¹) − ln P_T(p⁰, p¹, q⁰, q¹) = ∑ ½ (pᵢ⁰xᵢ⁰/p⁰·y⁰ + pᵢ¹xᵢ¹/p¹·y¹) ln(pᵢ¹/pᵢ⁰)`
  with net exports `x = y − q`; `equation_A_32_termsOfTrade`: the same for the log of the
  Törnqvist terms of trade index.
* `termsOfTrade_instance`: a two-good example with an export price rise, where the index is `> 1`.
-/

namespace Feenstra.IndexNumbers

variable {ι : Type*} [Fintype ι]

/-- Feenstra (A.31), p. 425: the terms of trade index is the GDP price index divided by the
cost-of-living index (both over the final goods of the economy). -/
noncomputable def termsOfTrade (gdpIndex costOfLivingIndex : ℝ) : ℝ :=
  gdpIndex / costOfLivingIndex

/-- With balanced trade `p·(y − q) = 0`, the production share of good `i` minus its consumption
share is its net-export share `pᵢ(yᵢ − qᵢ)/p·y`. No positivity is needed. -/
lemma termsOfTrade_shares {p y q : ι → ℝ} (hbal : ∑ i, p i * (y i - q i) = 0) (i : ι) :
    expenditureShare p y i - expenditureShare p q i = p i * (y i - q i) / ∑ j, p j * y j := by
  have hpq : ∑ j, p j * q j = ∑ j, p j * y j := by
    have : ∑ j, p j * (y j - q j) = ∑ j, p j * y j - ∑ j, p j * q j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  unfold expenditureShare
  rw [hpq, ← sub_div, mul_sub]

/-- Feenstra (A.32), p. 425: with balanced trade in both periods, `pᵗ·xᵗ = 0` where `xᵗ = yᵗ − qᵗ`
are net exports, the log Törnqvist GDP price index (production weights `y`) minus the log
Törnqvist cost-of-living index (consumption weights `q`) is the price index weighted by the
average net-export shares of GDP: `∑ ½ (pᵢ⁰xᵢ⁰/p⁰·y⁰ + pᵢ¹xᵢ¹/p¹·y¹) ln(pᵢ¹/pᵢ⁰)`. -/
theorem equation_A_32 {p₀ p₁ y₀ y₁ q₀ q₁ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hbal₀ : ∑ i, p₀ i * (y₀ i - q₀ i) = 0) (hbal₁ : ∑ i, p₁ i * (y₁ i - q₁ i) = 0) :
    Real.log (tornqvist p₀ p₁ y₀ y₁) - Real.log (tornqvist p₀ p₁ q₀ q₁) =
      ∑ i, (1 / 2) * (p₀ i * (y₀ i - q₀ i) / ∑ j, p₀ j * y₀ j +
        p₁ i * (y₁ i - q₁ i) / ∑ j, p₁ j * y₁ j) * Real.log (p₁ i / p₀ i) := by
  rw [equation_A_4_prime _ _ _ _ hp₀ hp₁, equation_A_4_prime _ _ _ _ hp₀ hp₁,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← termsOfTrade_shares hbal₀ i, ← termsOfTrade_shares hbal₁ i]
  ring

/-- Feenstra (A.31)–(A.32), p. 425: the log of the Törnqvist terms of trade index (Törnqvist GDP
price index over Törnqvist cost-of-living index) is the net-export-weighted price index of
(A.32), under balanced trade. -/
theorem equation_A_32_termsOfTrade {p₀ p₁ y₀ y₁ q₀ q₁ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) (hbal₀ : ∑ i, p₀ i * (y₀ i - q₀ i) = 0)
    (hbal₁ : ∑ i, p₁ i * (y₁ i - q₁ i) = 0) :
    Real.log (termsOfTrade (tornqvist p₀ p₁ y₀ y₁) (tornqvist p₀ p₁ q₀ q₁)) =
      ∑ i, (1 / 2) * (p₀ i * (y₀ i - q₀ i) / ∑ j, p₀ j * y₀ j +
        p₁ i * (y₁ i - q₁ i) / ∑ j, p₁ j * y₁ j) * Real.log (p₁ i / p₀ i) := by
  unfold termsOfTrade
  rw [Real.log_div (tornqvist_pos _ _ _ _ hp₀ hp₁).ne' (tornqvist_pos _ _ _ _ hp₀ hp₁).ne']
  exact equation_A_32 hp₀ hp₁ hbal₀ hbal₁

/-- Non-vacuity of `equation_A_32`: two goods, production `y = (2, 0)`, consumption
`q = (1, 1)` at prices `p⁰ = (1, 1)` (balanced trade: good 1 exported, good 2 imported), and
`p¹ = (e, 1)`, consumption `q¹ = (1, e)`: trade is balanced in both periods and the log terms of
trade index is `1/2 > 0` (the export price rose). -/
theorem termsOfTrade_instance :
    Real.log (termsOfTrade (tornqvist ![1, 1] ![Real.exp 1, 1] ![2, 0] ![2, 0])
      (tornqvist ![1, 1] ![Real.exp 1, 1] ![1, 1] ![1, Real.exp 1])) = 1 / 2 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hp₀ : ∀ i, (0 : ℝ) < ![1, 1] i := by intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) < ![Real.exp 1, 1] i := by
    intro i; fin_cases i
    · exact he
    · norm_num
  rw [equation_A_32_termsOfTrade hp₀ hp₁ (by norm_num [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two]; ring)]
  simp [Fin.sum_univ_two]
  field_simp
  norm_num

end Feenstra.IndexNumbers

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Productivity and Theorem 5 (Diewert–Morrison 1986); the GDP decomposition

Feenstra, Appendix A, "Terms of Trade and Productivity", (A.33)–(A.39), pp. 426–428.

* `productivityIndex` (A.33): `R(p, v) = G¹(p, v)/G⁰(p, v)`; `R_L = R(p⁰, v⁰)`, `R_P = R(p¹, v¹)`.
* `factorQuantityTornqvist`, `equation_A_35`: the Törnqvist quantity index of endowments
  (A.35), with the sum over the `M` factors (printed with upper limit `N`).
* `diewertMorrisonFactorShare`: `∂ln G/∂ln vₖ`; `diewertMorrisonFactorShare_hasDerivAt`;
  `diewertMorrisonFactorShare_sum`: under (A.29) the factor shares sum to one;
  `diewertMorrison_factorIncome`: with competitive factor prices `wₖvₖ = G ∂ln G/∂ln vₖ`,
  `w·v = p·q` (p. 426).
* `diewertMorrisonJointMatrix`, `diewertMorrisonLogVars`, `translogLogCost_eq_joint`: the
  translog is a quadratic in the joint log variables `(ln p, ln v)`;
  `diewertMorrison_quadratic_identity`: Diewert's identity for two quadratics with a common
  second-order matrix.
* `theorem_5_log`, `theorem_5`: **Theorem 5 (Diewert–Morrison 1986)**, (A.34),
  `(R_L R_P)^{1/2} = (p¹·q¹/p⁰·q⁰) / [P_T(p⁰, p¹, q⁰, q¹) Q_T(w⁰, w¹, v⁰, v¹)]`, with the two
  hypotheses the book leaves out: common second-order terms `γ, δ, φ`, and factor prices
  `wᵗ = ∇_v Gᵗ`; `theorem_5_instance`.
* `theorem_5_printed_false`: without common second-order terms (A.34) fails;
  `theorem_5_without_factorPrices_false`: without `wᵗ = ∇_v Gᵗ` it fails.
* `gdpShareTornqvist`, `tornqvist_sum_split`, `equation_A_36`: the split of the Törnqvist GDP
  price index into domestic, export and import blocks with shares relative to total GDP.
* `equation_A_37`, `equation_A_38`, `equation_A_39`: the decomposition of nominal GDP growth,
  Kohli's real-welfare measure and real GDP growth; `equation_A_37_of_theorem_5`.
-/

namespace Feenstra.IndexNumbers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feenstra (A.33), p. 426: the theoretical productivity index `R(p, v) = G¹(p, v)/G⁰(p, v)`.
The Laspeyres index is `R_L = R(p⁰, v⁰)` and the Paasche index `R_P = R(p¹, v¹)` (the book
prints `R_P = G¹(p¹, v¹)/G¹(p¹, v¹)`, a misprint for `G¹(p¹, v¹)/G⁰(p¹, v¹)`). -/
noncomputable def productivityIndex (G₀ G₁ : (ι → ℝ) → (κ → ℝ) → ℝ) (p : ι → ℝ) (v : κ → ℝ) :
    ℝ :=
  G₁ p v / G₀ p v

/-- Feenstra (A.35), p. 426: the Törnqvist quantity index of factor endowments
`Q_T(w⁰, w¹, v⁰, v¹)`, the Törnqvist formula with the roles of prices and quantities swapped. -/
noncomputable def factorQuantityTornqvist (w₀ w₁ v₀ v₁ : κ → ℝ) : ℝ :=
  tornqvist v₀ v₁ w₀ w₁

/-- Feenstra (A.35), p. 426: `ln Q_T = ∑ₖ ½ (wₖ⁰vₖ⁰/w⁰·v⁰ + wₖ¹vₖ¹/w¹·v¹) ln(vₖ¹/vₖ⁰)`, the sum
running over the `M` factors (the book prints the upper limit as `N`). -/
theorem equation_A_35 (w₀ w₁ : κ → ℝ) {v₀ v₁ : κ → ℝ} (hv₀ : ∀ k, 0 < v₀ k)
    (hv₁ : ∀ k, 0 < v₁ k) :
    Real.log (factorQuantityTornqvist w₀ w₁ v₀ v₁) =
      ∑ k, (1 / 2) * (w₀ k * v₀ k / ∑ l, w₀ l * v₀ l + w₁ k * v₁ k / ∑ l, w₁ l * v₁ l) *
        Real.log (v₁ k / v₀ k) := by
  unfold factorQuantityTornqvist
  rw [equation_A_4_prime _ _ _ _ hv₀ hv₁]
  have e : ∀ a b : κ → ℝ, ∑ l, a l * b l = ∑ l, b l * a l := fun a b =>
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold expenditureShare
  rw [e v₀ w₀, e v₁ w₁, mul_comm (v₀ k), mul_comm (v₁ k)]

/-- The factor share `σₖ(p, v) = βₖ + ∑ₗ δₖₗ ln vₗ + ∑ᵢ φᵢₖ ln pᵢ = ∂ln G/∂ln vₖ` of the translog
GDP function (A.27). -/
noncomputable def diewertMorrisonFactorShare (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ)
    (k : κ) : ℝ :=
  θ.β k + ∑ l, θ.δ k l * Real.log (v l) + ∑ i, θ.φ i k * Real.log (p i)

/-- The factor share is the translog share of the swapped parameters. -/
lemma diewertMorrisonFactorShare_eq_swap (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ)
    (k : κ) : diewertMorrisonFactorShare θ p v k = translogShare (translogGDPSwap θ) v p k :=
  rfl

/-- The factor share is the log-endowment derivative of `ln G`: along any direction `e` in the
log endowments, the derivative of `t ↦ ln G(p, exp(ln v + te))` at `0` is `∑ σₖ eₖ` (symmetric
`δ`). So `wₖvₖ = G σₖ` says `wₖ = ∂G/∂vₖ`. -/
theorem diewertMorrisonFactorShare_hasDerivAt (θ : TranslogParams ι κ)
    (hδ : ∀ k l, θ.δ k l = θ.δ l k) (p : ι → ℝ) (v e : κ → ℝ) :
    HasDerivAt (fun t : ℝ => translogLogCost θ p (fun k => Real.exp (Real.log (v k) + t * e k)))
      (∑ k, diewertMorrisonFactorShare θ p v k * e k) 0 := by
  have hfun : (fun t : ℝ =>
      translogLogCost θ p (fun k => Real.exp (Real.log (v k) + t * e k))) =
      fun t => translogLogCost (translogGDPSwap θ)
        (fun k => Real.exp (Real.log (v k) + t * e k)) p :=
    funext fun t => translogLogCost_swap θ p _
  rw [hfun]
  exact translogShare_hasDerivAt (translogGDPSwap θ) hδ v e p

/-- Under (A.29) the factor shares sum to one. -/
lemma diewertMorrisonFactorShare_sum (θ : TranslogParams ι κ)
    (hθ : TranslogGDPEndowmentRestrictions θ) (p : ι → ℝ) (v : κ → ℝ) :
    ∑ k, diewertMorrisonFactorShare θ p v k = 1 :=
  translogShare_sum (translogGDPSwap θ) ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2⟩ v p

/-- Feenstra, p. 426: with (A.29) and competitive factor prices `wₖvₖ = G(p, v) σₖ(p, v)`
(`w = ∇_v G`), factor income equals GDP: `w·v = p·q`. -/
theorem diewertMorrison_factorIncome {θ : TranslogParams ι κ}
    (hθ : TranslogGDPEndowmentRestrictions θ) {p q : ι → ℝ} {v w : κ → ℝ}
    (hw : ∀ k, w k * v k = translogGDP θ p v * diewertMorrisonFactorShare θ p v k)
    (hA24 : translogGDP θ p v = ∑ i, q i * p i) :
    ∑ k, w k * v k = ∑ i, q i * p i := by
  simp only [hw]
  rw [← Finset.mul_sum, diewertMorrisonFactorShare_sum θ hθ, mul_one, hA24]

/-- With (A.29) and competitive factor prices, the observed factor shares `wₖvₖ/w·v` are the
translog factor shares. -/
lemma diewertMorrison_factorShare_obs {θ : TranslogParams ι κ}
    (hθ : TranslogGDPEndowmentRestrictions θ) {p : ι → ℝ} {v w : κ → ℝ}
    (hw : ∀ k, w k * v k = translogGDP θ p v * diewertMorrisonFactorShare θ p v k) (k : κ) :
    expenditureShare v w k = diewertMorrisonFactorShare θ p v k := by
  have hG : 0 < translogGDP θ p v := Real.exp_pos _
  have hsum : ∑ l, v l * w l = translogGDP θ p v := by
    have : ∑ l, v l * w l = ∑ l, w l * v l := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [this]
    simp only [hw]
    rw [← Finset.mul_sum, diewertMorrisonFactorShare_sum θ hθ, mul_one]
  unfold expenditureShare
  rw [hsum, mul_comm, hw k]
  field_simp

/-- The second-order matrix of the translog in the joint log variables `(ln p, ln v)`:
`γ` on prices, `δ` on endowments, `φ` across. -/
def diewertMorrisonJointMatrix (θ : TranslogParams ι κ) : ι ⊕ κ → ι ⊕ κ → ℝ :=
  Sum.elim (fun i => Sum.elim (θ.γ i) (θ.φ i)) (fun k => Sum.elim (fun i => θ.φ i k) (θ.δ k))

/-- The joint log variables `(ln p, ln v)`. -/
noncomputable def diewertMorrisonLogVars (p : ι → ℝ) (v : κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim (fun i => Real.log (p i)) (fun k => Real.log (v k))

omit [Fintype ι] [Fintype κ] in
/-- The joint matrix is symmetric when `γ` and `δ` are. -/
lemma diewertMorrisonJointMatrix_symm {θ : TranslogParams ι κ} (hγ : ∀ i j, θ.γ i j = θ.γ j i)
    (hδ : ∀ k l, θ.δ k l = θ.δ l k) (a b : ι ⊕ κ) :
    diewertMorrisonJointMatrix θ a b = diewertMorrisonJointMatrix θ b a := by
  rcases a with i | k <;> rcases b with j | l
  · exact hγ i j
  · rfl
  · rfl
  · exact hδ k l

/-- The translog (A.27) is the quadratic in the joint log variables with linear terms `(α, β)`
and the joint second-order matrix. -/
lemma translogLogCost_eq_joint (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) :
    translogLogCost θ p v = translogQuadratic θ.α₀ (Sum.elim θ.α θ.β)
      (diewertMorrisonJointMatrix θ) (diewertMorrisonLogVars p v) := by
  unfold translogLogCost translogQuadratic
  simp only [Fintype.sum_sum_type, diewertMorrisonJointMatrix, diewertMorrisonLogVars,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i => θ.φ i k * Real.log (v k) * Real.log (p i))]
  have h : ∑ i, ∑ k, θ.φ i k * Real.log (v k) * Real.log (p i) =
      ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (v k) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- The price components of the joint gradient are the translog output shares. -/
lemma diewertMorrison_grad_inl (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) (i : ι) :
    translogQuadraticGrad (Sum.elim θ.α θ.β) (diewertMorrisonJointMatrix θ)
      (diewertMorrisonLogVars p v) (Sum.inl i) = translogShare θ p v i := by
  simp only [translogQuadraticGrad, Fintype.sum_sum_type, diewertMorrisonJointMatrix,
    diewertMorrisonLogVars, Sum.elim_inl, Sum.elim_inr, translogShare]
  ring

/-- The endowment components of the joint gradient are the factor shares. -/
lemma diewertMorrison_grad_inr (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) (k : κ) :
    translogQuadraticGrad (Sum.elim θ.α θ.β) (diewertMorrisonJointMatrix θ)
      (diewertMorrisonLogVars p v) (Sum.inr k) = diewertMorrisonFactorShare θ p v k := by
  simp only [translogQuadraticGrad, Fintype.sum_sum_type, diewertMorrisonJointMatrix,
    diewertMorrisonLogVars, Sum.elim_inl, Sum.elim_inr, diewertMorrisonFactorShare]
  ring

/-- Diewert's identity for two quadratics `fᵗ = cᵗ + aᵗᵀz + ½ zᵀAz` with a common symmetric
second-order matrix (Caves–Christensen–Diewert; used for Theorem 5): the average of the
differences `f¹ − f⁰` at `z⁰` and at `z¹` is
`f¹(z¹) − f⁰(z⁰) − ½ (∇f⁰(z⁰) + ∇f¹(z¹))ᵀ(z¹ − z⁰)`. -/
theorem diewertMorrison_quadratic_identity {τ : Type*} [Fintype τ] (c₀ c₁ : ℝ) (a₀ a₁ : τ → ℝ)
    (A₀ A₁ : τ → τ → ℝ) (hA : ∀ i j, A₀ i j = A₀ j i) (hcommon : A₁ = A₀) (z₀ z₁ : τ → ℝ) :
    (1 / 2) * ((translogQuadratic c₁ a₁ A₁ z₀ - translogQuadratic c₀ a₀ A₀ z₀) +
      (translogQuadratic c₁ a₁ A₁ z₁ - translogQuadratic c₀ a₀ A₀ z₁)) =
      translogQuadratic c₁ a₁ A₁ z₁ - translogQuadratic c₀ a₀ A₀ z₀ -
        (1 / 2) * ∑ i, (translogQuadraticGrad a₀ A₀ z₀ i + translogQuadraticGrad a₁ A₁ z₁ i) *
          (z₁ i - z₀ i) := by
  subst hcommon
  have hQ := translog_quadratic_identity c₀ a₀ A₁ hA z₀ z₁
  have hD : ∀ z : τ → ℝ, translogQuadratic c₁ a₁ A₁ z - translogQuadratic c₀ a₀ A₁ z =
      (c₁ - c₀) + (∑ i, a₁ i * z i - ∑ i, a₀ i * z i) := fun z => by
    unfold translogQuadratic
    ring
  have hS : ∑ i, (translogQuadraticGrad a₀ A₁ z₀ i + translogQuadraticGrad a₁ A₁ z₁ i) *
      (z₁ i - z₀ i) =
      ∑ i, (translogQuadraticGrad a₀ A₁ z₁ i + translogQuadraticGrad a₀ A₁ z₀ i) *
        (z₁ i - z₀ i) +
      ((∑ i, a₁ i * z₁ i - ∑ i, a₀ i * z₁ i) - (∑ i, a₁ i * z₀ i - ∑ i, a₀ i * z₀ i)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold translogQuadraticGrad
    ring
  rw [hS]
  linarith [hD z₀, hD z₁]

/-- **Theorem 5 (Diewert–Morrison 1986)** in logs, Feenstra (A.34), p. 426: for translog GDP
functions (A.27) with common symmetric second-order terms `γ, δ, φ` in the two periods, and
observed output and factor shares equal to the translog shares (revenue maximisation and
competitive factor prices), with observed GDP `Gᵗ(pᵗ, vᵗ) = pᵗ·qᵗ` (A.24),
`½ (ln R_L + ln R_P) = ln(p¹·q¹/p⁰·q⁰) − ln P_T(p⁰, p¹, q⁰, q¹) − ln Q_T(w⁰, w¹, v⁰, v¹)`. -/
theorem theorem_5_log {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hδ : ∀ k l, θ₀.δ k l = θ₀.δ l k) (hcγ : θ₁.γ = θ₀.γ) (hcδ : θ₁.δ = θ₀.δ)
    (hcφ : θ₁.φ = θ₀.φ) {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ w₀ w₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : ∀ k, 0 < v₀ k) (hv₁ : ∀ k, 0 < v₁ k)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ v₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ v₁ i)
    (hσ₀ : ∀ k, expenditureShare v₀ w₀ k = diewertMorrisonFactorShare θ₀ p₀ v₀ k)
    (hσ₁ : ∀ k, expenditureShare v₁ w₁ k = diewertMorrisonFactorShare θ₁ p₁ v₁ k)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) :
    (1 / 2) * (Real.log (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀) +
      Real.log (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁)) =
      Real.log ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) - Real.log (tornqvist p₀ p₁ q₀ q₁) -
        Real.log (factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  have hlogR : ∀ (p : ι → ℝ) (v : κ → ℝ),
      Real.log (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p v) =
        translogLogCost θ₁ p v - translogLogCost θ₀ p v := fun p v => by
    unfold productivityIndex translogGDP translogCost
    rw [← Real.exp_sub, Real.log_exp]
  have hlogX : Real.log ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) =
      translogLogCost θ₁ p₁ v₁ - translogLogCost θ₀ p₀ v₀ := by
    rw [← hA24₀, ← hA24₁]
    unfold translogGDP translogCost
    rw [← Real.exp_sub, Real.log_exp]
  have hM : diewertMorrisonJointMatrix θ₁ = diewertMorrisonJointMatrix θ₀ := by
    unfold diewertMorrisonJointMatrix
    rw [hcγ, hcδ, hcφ]
  rw [hlogR, hlogR, hlogX, equation_A_4_prime _ _ _ _ hp₀ hp₁, factorQuantityTornqvist,
    equation_A_4_prime _ _ _ _ hv₀ hv₁]
  simp only [translogLogCost_eq_joint]
  rw [diewertMorrison_quadratic_identity _ _ _ _ _ _ (diewertMorrisonJointMatrix_symm hγ hδ) hM,
    Fintype.sum_sum_type, mul_add]
  have h1 : (1 / 2) * ∑ i, (translogQuadraticGrad (Sum.elim θ₀.α θ₀.β)
      (diewertMorrisonJointMatrix θ₀) (diewertMorrisonLogVars p₀ v₀) (Sum.inl i) +
      translogQuadraticGrad (Sum.elim θ₁.α θ₁.β) (diewertMorrisonJointMatrix θ₁)
        (diewertMorrisonLogVars p₁ v₁) (Sum.inl i)) *
      (diewertMorrisonLogVars p₁ v₁ (Sum.inl i) - diewertMorrisonLogVars p₀ v₀ (Sum.inl i)) =
      ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
        Real.log (p₁ i / p₀ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diewertMorrison_grad_inl, diewertMorrison_grad_inl, hs₀, hs₁,
      Real.log_div (hp₁ i).ne' (hp₀ i).ne']
    simp only [diewertMorrisonLogVars, Sum.elim_inl]
    ring
  have h2 : (1 / 2) * ∑ k, (translogQuadraticGrad (Sum.elim θ₀.α θ₀.β)
      (diewertMorrisonJointMatrix θ₀) (diewertMorrisonLogVars p₀ v₀) (Sum.inr k) +
      translogQuadraticGrad (Sum.elim θ₁.α θ₁.β) (diewertMorrisonJointMatrix θ₁)
        (diewertMorrisonLogVars p₁ v₁) (Sum.inr k)) *
      (diewertMorrisonLogVars p₁ v₁ (Sum.inr k) - diewertMorrisonLogVars p₀ v₀ (Sum.inr k)) =
      ∑ k, (1 / 2) * (expenditureShare v₀ w₀ k + expenditureShare v₁ w₁ k) *
        Real.log (v₁ k / v₀ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diewertMorrison_grad_inr, diewertMorrison_grad_inr, hσ₀, hσ₁,
      Real.log_div (hv₁ k).ne' (hv₀ k).ne']
    simp only [diewertMorrisonLogVars, Sum.elim_inr]
    ring
  rw [h1, h2]
  ring

/-- **Theorem 5 (Diewert–Morrison 1986)**, Feenstra (A.34), p. 426: let the GDP functions be
translog (A.27) satisfying (A.29) in both periods, with **common** symmetric second-order terms
`γ, δ, φ` (the book does not state this; without it the result fails, see
`theorem_5_printed_false`), let `qᵗ` be revenue maximising at `pᵗ` (`p·qᵗ ≤ Gᵗ(p, vᵗ)` for all
positive `p`, with equality at `pᵗ`), and let factor prices be competitive,
`wₖᵗvₖᵗ = Gᵗ ∂ln Gᵗ/∂ln vₖ`, i.e. `wᵗ = ∇_v Gᵗ` (also not stated in the book; see
`theorem_5_without_factorPrices_false`). Then
`(R_L R_P)^{1/2} = (p¹·q¹/p⁰·q⁰) / [P_T(p⁰, p¹, q⁰, q¹) Q_T(w⁰, w¹, v⁰, v¹)]`. The book's
hypothesis that the `qᵗ` are nonzero is not needed. -/
theorem theorem_5 {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hθ₀ : TranslogGDPEndowmentRestrictions θ₀) (hθ₁ : TranslogGDPEndowmentRestrictions θ₁)
    (hcγ : θ₁.γ = θ₀.γ) (hcδ : θ₁.δ = θ₀.δ) (hcφ : θ₁.φ = θ₀.φ)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ w₀ w₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : ∀ k, 0 < v₀ k) (hv₁ : ∀ k, 0 < v₁ k)
    (hmax₀ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i)
    (hw₀ : ∀ k, w₀ k * v₀ k = translogGDP θ₀ p₀ v₀ * diewertMorrisonFactorShare θ₀ p₀ v₀ k)
    (hw₁ : ∀ k, w₁ k * v₁ k = translogGDP θ₁ p₁ v₁ * diewertMorrisonFactorShare θ₁ p₁ v₁ k) :
    Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
      productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) =
      ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) /
        (tornqvist p₀ p₁ q₀ q₁ * factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  have hγ₁ : ∀ i j, θ₁.γ i j = θ₁.γ j i := by rw [hcγ]; exact hγ
  have h := theorem_5_log hγ hθ₀.1 hcγ hcδ hcφ hp₀ hp₁ hv₀ hv₁
    (translogGDP_hotelling θ₀ hγ hp₀ hmax₀ hA24₀) (translogGDP_hotelling θ₁ hγ₁ hp₁ hmax₁ hA24₁)
    (diewertMorrison_factorShare_obs hθ₀ hw₀) (diewertMorrison_factorShare_obs hθ₁ hw₁)
    hA24₀ hA24₁
  have hR : ∀ (p : ι → ℝ) (v : κ → ℝ),
      0 < productivityIndex (translogGDP θ₀) (translogGDP θ₁) p v := fun p v =>
    div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hX : 0 < (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i := by
    rw [← hA24₀, ← hA24₁]
    exact div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hPT := tornqvist_pos p₀ p₁ q₀ q₁ hp₀ hp₁
  have hQT : 0 < factorQuantityTornqvist w₀ w₁ v₀ v₁ := tornqvist_pos v₀ v₁ w₀ w₁ hv₀ hv₁
  have hsq : 0 < Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
      productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) :=
    Real.sqrt_pos.mpr (mul_pos (hR _ _) (hR _ _))
  rw [← Real.exp_log hsq, Real.log_sqrt (mul_pos (hR _ _) (hR _ _)).le,
    Real.log_mul (hR _ _).ne' (hR _ _).ne', div_eq_mul_one_div _ (2 : ℝ), mul_comm, h,
    Real.exp_sub, Real.exp_sub, Real.exp_log hX, Real.exp_log hPT, Real.exp_log hQT, div_div]

/-- Non-vacuity of `theorem_5`: the GDP functions `Gᵗ(p, v) = e^{aᵗ} v p₁²/p₂`
(`translogGDPImportParams`, Hicks-neutral technical change, common second-order terms), the
revenue-maximising net outputs `translogGDPImportQuantity` and the competitive factor price
`wᵗ = Gᵗ(pᵗ, vᵗ)/vᵗ` satisfy every hypothesis, so (A.34) holds. -/
theorem theorem_5_instance (a₀ a₁ : ℝ) {p₀ p₁ : Fin 2 → ℝ} {v₀ v₁ : Fin 1 → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : 0 < v₀ 0) (hv₁ : 0 < v₁ 0) :
    Real.sqrt (productivityIndex (translogGDP (translogGDPImportParams a₀))
        (translogGDP (translogGDPImportParams a₁)) p₀ v₀ *
      productivityIndex (translogGDP (translogGDPImportParams a₀))
        (translogGDP (translogGDPImportParams a₁)) p₁ v₁) =
      ((∑ i, translogGDPImportQuantity a₁ p₁ v₁ i * p₁ i) /
          ∑ i, translogGDPImportQuantity a₀ p₀ v₀ i * p₀ i) /
        (tornqvist p₀ p₁ (translogGDPImportQuantity a₀ p₀ v₀)
          (translogGDPImportQuantity a₁ p₁ v₁) *
          factorQuantityTornqvist
            (fun _ => translogGDP (translogGDPImportParams a₀) p₀ v₀ / v₀ 0)
            (fun _ => translogGDP (translogGDPImportParams a₁) p₁ v₁ / v₁ 0) v₀ v₁) := by
  obtain ⟨hm₀, hA₀⟩ := translogGDPImport_max a₀ hp₀ hv₀
  obtain ⟨hm₁, hA₁⟩ := translogGDPImport_max a₁ hp₁ hv₁
  have hR : ∀ a, TranslogGDPEndowmentRestrictions (translogGDPImportParams a) := fun a =>
    ⟨fun k l => rfl, by simp [translogGDPImportParams], fun l => by
      simp [translogGDPImportParams], fun i => by simp [translogGDPImportParams]⟩
  have hσ : ∀ (a : ℝ) (p : Fin 2 → ℝ) (v : Fin 1 → ℝ) (k : Fin 1),
      diewertMorrisonFactorShare (translogGDPImportParams a) p v k = 1 := by
    intro a p v k
    simp [diewertMorrisonFactorShare, translogGDPImportParams]
  have hw : ∀ (a : ℝ) (p : Fin 2 → ℝ) (v : Fin 1 → ℝ), 0 < v 0 → ∀ k : Fin 1,
      (fun _ => translogGDP (translogGDPImportParams a) p v / v 0) k * v k =
        translogGDP (translogGDPImportParams a) p v *
          diewertMorrisonFactorShare (translogGDPImportParams a) p v k := by
    intro a p v hv k
    rw [hσ, mul_one, Subsingleton.elim k 0]
    field_simp
  exact theorem_5 (θ₀ := translogGDPImportParams a₀) (θ₁ := translogGDPImportParams a₁)
    (fun i j => rfl) (hR a₀) (hR a₁) rfl rfl rfl hp₀ hp₁
    (fun k => by rw [Subsingleton.elim k 0]; exact hv₀)
    (fun k => by rw [Subsingleton.elim k 0]; exact hv₁) hm₀ hA₀ hm₁ hA₁
    (hw a₀ p₀ v₀ hv₀) (hw a₁ p₁ v₁ hv₁)

/-- Translog GDP parameters with one good and two factors for the counterexamples:
`ln G = ln p + ½ ln v₁ + ½ ln v₂ + (d/2)(ln v₁ − ln v₂)²`, i.e. `δ = d [[1, −1], [−1, 1]]`. -/
noncomputable def diewertMorrisonCEParams (d : ℝ) : TranslogParams (Fin 1) (Fin 2) where
  α₀ := 0
  α := fun _ => 1
  β := fun _ => 1 / 2
  γ := 0
  δ := fun k l => if k = l then d else -d
  φ := 0

/-- The log of the counterexample GDP function. -/
lemma diewertMorrisonCE_log (d : ℝ) (p : Fin 1 → ℝ) (v : Fin 2 → ℝ) :
    translogLogCost (diewertMorrisonCEParams d) p v = Real.log (p 0) +
      ((1 / 2) * Real.log (v 0) + (1 / 2) * Real.log (v 1) +
        (d / 2) * (Real.log (v 0) - Real.log (v 1)) ^ 2) := by
  simp [translogLogCost, diewertMorrisonCEParams, Fin.sum_univ_two]
  ring

/-- The counterexample GDP function is `p` times a function of the endowments. -/
lemma diewertMorrisonCE_eq (d : ℝ) {p : Fin 1 → ℝ} (hp : 0 < p 0) (v : Fin 2 → ℝ) :
    translogGDP (diewertMorrisonCEParams d) p v = p 0 * Real.exp ((1 / 2) * Real.log (v 0) +
      (1 / 2) * Real.log (v 1) + (d / 2) * (Real.log (v 0) - Real.log (v 1)) ^ 2) := by
  unfold translogGDP translogCost
  rw [diewertMorrisonCE_log, Real.exp_add, Real.exp_log hp]

/-- The counterexample parameters satisfy (A.28) and (A.29). -/
lemma diewertMorrisonCE_restrictions (d : ℝ) :
    TranslogRestrictions (diewertMorrisonCEParams d) ∧
      TranslogGDPEndowmentRestrictions (diewertMorrisonCEParams d) := by
  refine ⟨⟨fun i j => rfl, by simp [diewertMorrisonCEParams], fun j => by
      simp [diewertMorrisonCEParams], fun k => by simp [diewertMorrisonCEParams]⟩,
    ⟨fun k l => ?_, by simp [diewertMorrisonCEParams], fun l => ?_,
      fun i => by simp [diewertMorrisonCEParams]⟩⟩
  · simp only [diewertMorrisonCEParams, eq_comm]
  · fin_cases l <;> simp [diewertMorrisonCEParams, Fin.sum_univ_two]

/-- With one good, `q = G(p, v)/p` is revenue maximising: `p'q = G(p', v)` for every `p'`. -/
lemma diewertMorrisonCE_max (d : ℝ) (v : Fin 2 → ℝ) :
    (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) →
      ∑ i, (fun _ : Fin 1 => translogGDP (diewertMorrisonCEParams d) (fun _ => 1) v) i * p i ≤
        translogGDP (diewertMorrisonCEParams d) p v) ∧
      translogGDP (diewertMorrisonCEParams d) (fun _ => 1) v =
        ∑ i, (fun _ : Fin 1 => translogGDP (diewertMorrisonCEParams d) (fun _ => 1) v) i *
          (fun _ : Fin 1 => (1 : ℝ)) i := by
  refine ⟨fun p hp => ?_, by simp⟩
  rw [diewertMorrisonCE_eq d (hp 0), diewertMorrisonCE_eq d one_pos]
  simp only [Fin.sum_univ_one]
  exact le_of_eq (by ring)

/-- Values of the counterexample GDP functions at `p = 1`: `G(1, (1, 1)) = 1` and
`G(1, (e, 1)) = e^{1/2 + d/2}`. -/
lemma diewertMorrisonCE_values (d : ℝ) :
    translogGDP (diewertMorrisonCEParams d) (fun _ => 1) (fun _ => 1) = 1 ∧
      translogGDP (diewertMorrisonCEParams d) (fun _ => 1) ![Real.exp 1, 1] =
        Real.exp (1 / 2 + d / 2) := by
  refine ⟨?_, ?_⟩
  · rw [diewertMorrisonCE_eq d one_pos]
    simp
  · rw [diewertMorrisonCE_eq d one_pos]
    simp

/-- Factor shares of the counterexample GDP functions at `p = 1`: `½` at `v = (1, 1)`, and
`½ + d` (factor 1), `½ − d` (factor 2) at `v = (e, 1)`. -/
lemma diewertMorrisonCE_shares (d : ℝ) :
    (∀ k, diewertMorrisonFactorShare (diewertMorrisonCEParams d) (fun _ => 1) (fun _ => 1) k =
      1 / 2) ∧
      diewertMorrisonFactorShare (diewertMorrisonCEParams d) (fun _ => 1) ![Real.exp 1, 1] 0 =
        1 / 2 + d ∧
      diewertMorrisonFactorShare (diewertMorrisonCEParams d) (fun _ => 1) ![Real.exp 1, 1] 1 =
        1 / 2 - d := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k <;> simp [diewertMorrisonFactorShare, diewertMorrisonCEParams]
  · simp [diewertMorrisonFactorShare, diewertMorrisonCEParams, Fin.sum_univ_two]
  · simp [diewertMorrisonFactorShare, diewertMorrisonCEParams]
    ring

/-- The endowments `(e, 1)` are positive. -/
lemma diewertMorrisonCE_v_pos : ∀ k, (0 : ℝ) < ![Real.exp 1, 1] k := by
  intro k
  fin_cases k
  · exact Real.exp_pos 1
  · simp

/-- Feenstra, Theorem 5, p. 426, **as printed is false**: the book assumes only that the GDP
functions are translog (A.27)–(A.29), each period with its own parameters. With one good, two
factors, prices `p⁰ = p¹ = 1`, endowments `v⁰ = (1, 1)`, `v¹ = (e, 1)`, `δ⁰ = 0` and
`δ¹ = −¼ [[1, −1], [−1, 1]]` (all else common), revenue-maximising nonzero `qᵗ` and competitive
factor prices (all positive), `(R_L R_P)^{1/2} = e^{−1/16}` while the right side of (A.34) is
`1`. `theorem_5` adds the hypothesis that `γ, δ, φ` are common to the two periods. -/
theorem theorem_5_printed_false :
    ¬ ∀ (θ₀ θ₁ : TranslogParams (Fin 1) (Fin 2)), (∀ i j, θ₀.γ i j = θ₀.γ j i) →
      TranslogRestrictions θ₀ → TranslogRestrictions θ₁ →
      TranslogGDPEndowmentRestrictions θ₀ → TranslogGDPEndowmentRestrictions θ₁ →
      ∀ (p₀ p₁ q₀ q₁ : Fin 1 → ℝ) (v₀ v₁ w₀ w₁ : Fin 2 → ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) → (∀ k, 0 < v₀ k) → (∀ k, 0 < v₁ k) →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀) →
      translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁) →
      translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i →
      (∀ k, w₀ k * v₀ k = translogGDP θ₀ p₀ v₀ * diewertMorrisonFactorShare θ₀ p₀ v₀ k) →
      (∀ k, w₁ k * v₁ k = translogGDP θ₁ p₁ v₁ * diewertMorrisonFactorShare θ₁ p₁ v₁ k) →
      (∀ i, q₀ i ≠ 0) → (∀ i, q₁ i ≠ 0) →
      Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
        productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) =
        ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) /
          (tornqvist p₀ p₁ q₀ q₁ * factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  intro h
  obtain ⟨hr₀, he₀⟩ := diewertMorrisonCE_restrictions 0
  obtain ⟨hr₁, he₁⟩ := diewertMorrisonCE_restrictions (-1 / 4)
  obtain ⟨hm₀, hA₀⟩ := diewertMorrisonCE_max 0 (fun _ => 1)
  obtain ⟨hm₁, hA₁⟩ := diewertMorrisonCE_max (-1 / 4) ![Real.exp 1, 1]
  obtain ⟨g₀₀, g₀₁⟩ := diewertMorrisonCE_values 0
  obtain ⟨g₁₀, g₁₁⟩ := diewertMorrisonCE_values (-1 / 4)
  obtain ⟨s₀, -, -⟩ := diewertMorrisonCE_shares 0
  obtain ⟨-, s₁₀, -⟩ := diewertMorrisonCE_shares (-1 / 4)
  have hv := diewertMorrisonCE_v_pos
  obtain ⟨W₀, hW₀⟩ : ∃ W : Fin 2 → ℝ, W = fun _ => 1 / 2 := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W : Fin 2 → ℝ,
      W = fun k => Real.exp (3 / 8) * ![1 / 4, 3 / 4] k / ![Real.exp 1, 1] k := ⟨_, rfl⟩
  have hw₀ : ∀ k, W₀ k * (fun _ => (1 : ℝ)) k =
      translogGDP (diewertMorrisonCEParams 0) (fun _ => 1) (fun _ => 1) *
        diewertMorrisonFactorShare (diewertMorrisonCEParams 0) (fun _ => 1) (fun _ => 1) k := by
    intro k
    rw [g₀₀, s₀, hW₀]
    ring
  have hw₁ : ∀ k, W₁ k * ![Real.exp 1, 1] k =
      translogGDP (diewertMorrisonCEParams (-1 / 4)) (fun _ => 1) ![Real.exp 1, 1] *
        diewertMorrisonFactorShare (diewertMorrisonCEParams (-1 / 4)) (fun _ => 1)
          ![Real.exp 1, 1] k := by
    obtain ⟨-, a, b⟩ := diewertMorrisonCE_shares (-1 / 4)
    intro k
    rw [g₁₁, hW₁, div_mul_cancel₀ _ (hv k).ne']
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, a]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, b]
      norm_num
  have hbad := h _ _ (fun _ _ => rfl) hr₀ hr₁ he₀ he₁ (fun _ => 1) (fun _ => 1) _ _
    (fun _ => 1) ![Real.exp 1, 1] W₀ W₁ (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)
    hv hm₀ hA₀ hm₁ hA₁ hw₀ hw₁ (fun _ => (Real.exp_pos _).ne') (fun _ => (Real.exp_pos _).ne')
  have hQT : factorQuantityTornqvist W₀ W₁ (fun _ => 1) ![Real.exp 1, 1] = Real.exp (3 / 8) := by
    have hl := equation_A_35 W₀ W₁ (fun _ => one_pos) hv
    unfold factorQuantityTornqvist at hl ⊢
    rw [← Real.exp_log (tornqvist_pos _ _ _ _ (fun _ => one_pos) hv), hl, Fin.sum_univ_two, hW₀,
      hW₁]
    congr 1
    simp [Fin.sum_univ_two]
    field_simp
    norm_num
  rw [tornqvist_self _ _ _ (fun _ => one_pos), one_mul, hQT] at hbad
  simp only [productivityIndex, g₀₀, g₀₁, g₁₀, g₁₁, Fin.sum_univ_one, mul_one, div_one] at hbad
  rw [one_mul, ← Real.exp_sub, ← Real.exp_sub] at hbad
  norm_num at hbad

/-- Feenstra, Theorem 5, p. 426: the hypothesis that factor prices are competitive,
`wᵗ = ∇_v Gᵗ`, cannot be dropped. With one good, two factors, a constant technology
`δ = 0` (so all second-order terms are common), `p = 1`, `v⁰ = (1, 1)`, `v¹ = (e, 1)` and
revenue-maximising `qᵗ`, the factor prices `w⁰ = w¹ = (1, 1)` make (A.34) fail. -/
theorem theorem_5_without_factorPrices_false :
    ¬ ∀ (θ₀ θ₁ : TranslogParams (Fin 1) (Fin 2)), (∀ i j, θ₀.γ i j = θ₀.γ j i) →
      TranslogGDPEndowmentRestrictions θ₀ → TranslogGDPEndowmentRestrictions θ₁ →
      θ₁.γ = θ₀.γ → θ₁.δ = θ₀.δ → θ₁.φ = θ₀.φ →
      ∀ (p₀ p₁ q₀ q₁ : Fin 1 → ℝ) (v₀ v₁ w₀ w₁ : Fin 2 → ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) → (∀ k, 0 < v₀ k) → (∀ k, 0 < v₁ k) →
      (∀ k, 0 < w₀ k) → (∀ k, 0 < w₁ k) →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀) →
      translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁) →
      translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i →
      Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
        productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) =
        ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) /
          (tornqvist p₀ p₁ q₀ q₁ * factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  intro h
  obtain ⟨-, he₀⟩ := diewertMorrisonCE_restrictions 0
  obtain ⟨hm₀, hA₀⟩ := diewertMorrisonCE_max 0 (fun _ => 1)
  obtain ⟨hm₁, hA₁⟩ := diewertMorrisonCE_max 0 ![Real.exp 1, 1]
  obtain ⟨g₀, g₁⟩ := diewertMorrisonCE_values 0
  have hv := diewertMorrisonCE_v_pos
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hbad := h _ _ (fun _ _ => rfl) he₀ he₀ rfl rfl rfl (fun _ => 1) (fun _ => 1) _ _
    (fun _ => 1) ![Real.exp 1, 1] (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
    (fun _ => one_pos) hv (fun _ => one_pos) (fun _ => one_pos) hm₀ hA₀ hm₁ hA₁
  have hl := equation_A_35 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => one_pos) hv
  have hQ := tornqvist_pos (fun _ => (1 : ℝ)) ![Real.exp 1, 1] (fun _ => (1 : ℝ))
    (fun _ => (1 : ℝ)) (fun _ => one_pos) hv
  simp only [productivityIndex, g₀, g₁, Fin.sum_univ_one, mul_one, div_one,
    div_self (Real.exp_pos _).ne', Real.sqrt_one] at hbad
  unfold factorQuantityTornqvist at hl hbad
  rw [tornqvist_self _ _ _ (fun _ => one_pos), one_mul, eq_div_iff hQ.ne', one_mul] at hbad
  rw [hbad, Real.log_exp] at hl
  simp [Fin.sum_univ_two] at hl
  field_simp at hl
  linarith

/-- The Törnqvist index over one block of goods with shares relative to total GDP `Sᵗ`:
`∏ⱼ (pⱼ¹/pⱼ⁰)^{(pⱼ⁰qⱼ⁰/S⁰ + pⱼ¹qⱼ¹/S¹)/2}` (Feenstra, p. 427: `P_T(p_d, …)`, `P_T(p_xm, …)`). -/
noncomputable def gdpShareTornqvist {β : Type*} [Fintype β] (p₀ p₁ q₀ q₁ : β → ℝ)
    (S₀ S₁ : ℝ) : ℝ :=
  ∏ j, (p₁ j / p₀ j) ^ ((p₀ j * q₀ j / S₀ + p₁ j * q₁ j / S₁) / 2)

/-- The block Törnqvist index is positive at positive prices. -/
lemma gdpShareTornqvist_pos {β : Type*} [Fintype β] {p₀ p₁ : β → ℝ} (q₀ q₁ : β → ℝ)
    (S₀ S₁ : ℝ) (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j) :
    0 < gdpShareTornqvist p₀ p₁ q₀ q₁ S₀ S₁ :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (div_pos (hp₁ j) (hp₀ j)) _

/-- Feenstra, p. 427: for goods split into two blocks `δ ⊕ χ`, the Törnqvist index is the
product of the two block indexes with shares relative to total GDP. -/
theorem tornqvist_sum_split {δ χ : Type*} [Fintype δ] [Fintype χ] (p₀ p₁ q₀ q₁ : δ ⊕ χ → ℝ) :
    tornqvist p₀ p₁ q₀ q₁ =
      gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) := by
  unfold tornqvist gdpShareTornqvist expenditureShare
  rw [Fintype.prod_sum_type]

/-- Feenstra (A.36), p. 427: with goods split into domestic goods `δ`, exports `ξ` and imported
intermediates `μ`, the log Törnqvist GDP price index is the sum of three block sums, each with
shares relative to total GDP `pᵗ·qᵗ`. -/
theorem equation_A_36 {δ ξ μ : Type*} [Fintype δ] [Fintype ξ] [Fintype μ]
    {p₀ p₁ : δ ⊕ (ξ ⊕ μ) → ℝ} (q₀ q₁ : δ ⊕ (ξ ⊕ μ) → ℝ) (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) :
    Real.log (tornqvist p₀ p₁ q₀ q₁) =
      ∑ d, (1 / 2) * (p₀ (Sum.inl d) * q₀ (Sum.inl d) / ∑ i, p₀ i * q₀ i +
          p₁ (Sum.inl d) * q₁ (Sum.inl d) / ∑ i, p₁ i * q₁ i) *
        Real.log (p₁ (Sum.inl d) / p₀ (Sum.inl d)) +
      ∑ x, (1 / 2) * (p₀ (Sum.inr (Sum.inl x)) * q₀ (Sum.inr (Sum.inl x)) / ∑ i, p₀ i * q₀ i +
          p₁ (Sum.inr (Sum.inl x)) * q₁ (Sum.inr (Sum.inl x)) / ∑ i, p₁ i * q₁ i) *
        Real.log (p₁ (Sum.inr (Sum.inl x)) / p₀ (Sum.inr (Sum.inl x))) +
      ∑ m, (1 / 2) * (p₀ (Sum.inr (Sum.inr m)) * q₀ (Sum.inr (Sum.inr m)) / ∑ i, p₀ i * q₀ i +
          p₁ (Sum.inr (Sum.inr m)) * q₁ (Sum.inr (Sum.inr m)) / ∑ i, p₁ i * q₁ i) *
        Real.log (p₁ (Sum.inr (Sum.inr m)) / p₀ (Sum.inr (Sum.inr m))) := by
  rw [equation_A_4_prime _ _ _ _ hp₀ hp₁, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  rfl

/-- Feenstra (A.37), p. 427: if (A.34) holds, `(R_L R_P)^{1/2} = X/(P_T Q_T)` with
`X = p¹·q¹/p⁰·q⁰`, then splitting `P_T` into the domestic block `P_T(p_d, …)` and the traded block
`P_T(p_xm, …)` (shares relative to total GDP) gives
`X = (R_L R_P)^{1/2} P_T(p_d, …) P_T(p_xm, …) Q_T`. -/
theorem equation_A_37 {δ χ : Type*} [Fintype δ] [Fintype χ] {p₀ p₁ : δ ⊕ χ → ℝ}
    (q₀ q₁ : δ ⊕ χ → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) {RR X QT : ℝ}
    (hQT : QT ≠ 0) (hA34 : RR = X / (tornqvist p₀ p₁ q₀ q₁ * QT)) :
    X = RR * gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) * QT := by
  have hd := gdpShareTornqvist_pos (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
    (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) (fun d => hp₀ (Sum.inl d)) (fun d => hp₁ (Sum.inl d))
  have hc := gdpShareTornqvist_pos (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
    (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) (fun c => hp₀ (Sum.inr c)) (fun c => hp₁ (Sum.inr c))
  rw [hA34, tornqvist_sum_split]
  field_simp

/-- Feenstra (A.38), p. 427 (Kohli 2004): deflating nominal GDP growth by the cost-of-living
(domestic-block) index leaves productivity, the terms of trade and endowment growth:
`X / P_T(p_d, …) = (R_L R_P)^{1/2} P_T(p_xm, …) Q_T`, given (A.34). -/
theorem equation_A_38 {δ χ : Type*} [Fintype δ] [Fintype χ] {p₀ p₁ : δ ⊕ χ → ℝ}
    (q₀ q₁ : δ ⊕ χ → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) {RR X QT : ℝ}
    (hQT : QT ≠ 0) (hA34 : RR = X / (tornqvist p₀ p₁ q₀ q₁ * QT)) :
    X / gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) =
      RR * gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) * QT := by
  have hd := gdpShareTornqvist_pos (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
    (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) (fun d => hp₀ (Sum.inl d)) (fun d => hp₁ (Sum.inl d))
  rw [equation_A_37 q₀ q₁ hp₀ hp₁ hQT hA34]
  field_simp

/-- Feenstra (A.39), p. 428: deflating nominal GDP growth by the whole GDP price index gives
real GDP growth, productivity times endowment growth, `X / P_T = (R_L R_P)^{1/2} Q_T`, given
(A.34). -/
theorem equation_A_39 {p₀ p₁ : ι → ℝ} (q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) {RR X QT : ℝ} (hQT : QT ≠ 0)
    (hA34 : RR = X / (tornqvist p₀ p₁ q₀ q₁ * QT)) :
    X / tornqvist p₀ p₁ q₀ q₁ = RR * QT := by
  have hPT := tornqvist_pos p₀ p₁ q₀ q₁ hp₀ hp₁
  rw [hA34]
  field_simp

/-- Feenstra (A.37), p. 427, for translog GDP functions: under the hypotheses of `theorem_5`,
with goods split into domestic and traded blocks, nominal GDP growth is TFP times the
cost-of-living index times the terms of trade index times endowment growth. -/
theorem equation_A_37_of_theorem_5 {δ χ : Type*} [Fintype δ] [Fintype χ]
    {θ₀ θ₁ : TranslogParams (δ ⊕ χ) κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hθ₀ : TranslogGDPEndowmentRestrictions θ₀) (hθ₁ : TranslogGDPEndowmentRestrictions θ₁)
    (hcγ : θ₁.γ = θ₀.γ) (hcδ : θ₁.δ = θ₀.δ) (hcφ : θ₁.φ = θ₀.φ)
    {p₀ p₁ q₀ q₁ : δ ⊕ χ → ℝ} {v₀ v₁ w₀ w₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : ∀ k, 0 < v₀ k) (hv₁ : ∀ k, 0 < v₁ k)
    (hmax₀ : ∀ p : δ ⊕ χ → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : δ ⊕ χ → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i)
    (hw₀ : ∀ k, w₀ k * v₀ k = translogGDP θ₀ p₀ v₀ * diewertMorrisonFactorShare θ₀ p₀ v₀ k)
    (hw₁ : ∀ k, w₁ k * v₁ k = translogGDP θ₁ p₁ v₁ * diewertMorrisonFactorShare θ₁ p₁ v₁ k) :
    (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i =
      Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
          productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) *
        gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        factorQuantityTornqvist w₀ w₁ v₀ v₁ :=
  equation_A_37 q₀ q₁ hp₀ hp₁ (tornqvist_pos v₀ v₁ w₀ w₁ hv₀ hv₁).ne'
    (theorem_5 hγ hθ₀ hθ₁ hcγ hcδ hcφ hp₀ hp₁ hv₀ hv₁ hmax₀ hA24₀ hmax₁ hA24₁ hw₀ hw₁)

end Feenstra.IndexNumbers

set_option linter.style.longLine false
#print axioms Feenstra.IndexNumbers.translogQuadratic
#print axioms Feenstra.IndexNumbers.translogQuadraticGrad
#print axioms Feenstra.IndexNumbers.translogQuadratic_cross_swap
#print axioms Feenstra.IndexNumbers.translog_quadratic_identity
#print axioms Feenstra.IndexNumbers.translogQuadratic_grad_swap
#print axioms Feenstra.IndexNumbers.translogQuadratic_line
#print axioms Feenstra.IndexNumbers.translogQuadratic_hasDerivAt_line
#print axioms Feenstra.IndexNumbers.laspeyres
#print axioms Feenstra.IndexNumbers.paasche
#print axioms Feenstra.IndexNumbers.fisher
#print axioms Feenstra.IndexNumbers.expenditureShare
#print axioms Feenstra.IndexNumbers.tornqvist
#print axioms Feenstra.IndexNumbers.indexNumbers_spend_pos
#print axioms Feenstra.IndexNumbers.expenditureShare_sum
#print axioms Feenstra.IndexNumbers.equation_A_3
#print axioms Feenstra.IndexNumbers.equation_A_4_prime
#print axioms Feenstra.IndexNumbers.tornqvist_pos
#print axioms Feenstra.IndexNumbers.tornqvist_eq_exp
#print axioms Feenstra.IndexNumbers.laspeyres_self
#print axioms Feenstra.IndexNumbers.paasche_self
#print axioms Feenstra.IndexNumbers.fisher_self
#print axioms Feenstra.IndexNumbers.tornqvist_self
#print axioms Feenstra.IndexNumbers.laspeyres_smul
#print axioms Feenstra.IndexNumbers.paasche_smul
#print axioms Feenstra.IndexNumbers.fisher_smul
#print axioms Feenstra.IndexNumbers.expenditureShare_smul
#print axioms Feenstra.IndexNumbers.tornqvist_smul
#print axioms Feenstra.IndexNumbers.laspeyres_swap
#print axioms Feenstra.IndexNumbers.fisher_time_reversal
#print axioms Feenstra.IndexNumbers.tornqvist_time_reversal
#print axioms Feenstra.IndexNumbers.fisher_between
#print axioms Feenstra.IndexNumbers.inputCost
#print axioms Feenstra.IndexNumbers.inputPriceIndex
#print axioms Feenstra.IndexNumbers.inputCost_le
#print axioms Feenstra.IndexNumbers.inputCost_eq_of_isMin
#print axioms Feenstra.IndexNumbers.inputPriceIndex_le_laspeyres
#print axioms Feenstra.IndexNumbers.paasche_le_inputPriceIndex
#print axioms Feenstra.IndexNumbers.equation_A_8
#print axioms Feenstra.IndexNumbers.equation_A_9
#print axioms Feenstra.IndexNumbers.paasche_le_laspeyres_of_constantTechnology
#print axioms Feenstra.IndexNumbers.indexNumbersLeontiefTech
#print axioms Feenstra.IndexNumbers.indexNumbersLeontief_cost
#print axioms Feenstra.IndexNumbers.equation_A_9_instance
#print axioms Feenstra.IndexNumbers.mixtureTech
#print axioms Feenstra.IndexNumbers.mixtureCost
#print axioms Feenstra.IndexNumbers.mixturePriceIndex
#print axioms Feenstra.IndexNumbers.mixtureTech_zero
#print axioms Feenstra.IndexNumbers.mixtureTech_one
#print axioms Feenstra.IndexNumbers.mixtureCost_zero
#print axioms Feenstra.IndexNumbers.mixtureCost_one
#print axioms Feenstra.IndexNumbers.theorem_2_abstract
#print axioms Feenstra.IndexNumbers.theorem_2
#print axioms Feenstra.IndexNumbers.theorem_2_abstract_without_continuity_false
#print axioms Feenstra.IndexNumbers.mixtureCost_singleton
#print axioms Feenstra.IndexNumbers.theorem_2_instance
#print axioms Feenstra.IndexNumbers.diewertQuadForm
#print axioms Feenstra.IndexNumbers.diewertQuadraticCost
#print axioms Feenstra.IndexNumbers.diewertShephardQuantity
#print axioms Feenstra.IndexNumbers.diewertQuadForm_comm
#print axioms Feenstra.IndexNumbers.diewertQuadForm_eq_translogQuadratic
#print axioms Feenstra.IndexNumbers.diewertShephard_sum
#print axioms Feenstra.IndexNumbers.diewertShephard_spend
#print axioms Feenstra.IndexNumbers.diewertQuadraticCost_hasDerivAt_line
#print axioms Feenstra.IndexNumbers.diewertShephard_laspeyres
#print axioms Feenstra.IndexNumbers.diewertShephard_paasche
#print axioms Feenstra.IndexNumbers.theorem_1
#print axioms Feenstra.IndexNumbers.diewertQuadForm_line
#print axioms Feenstra.IndexNumbers.diewertQuadForm_cauchySchwarz
#print axioms Feenstra.IndexNumbers.diewertQuadratic_bounds_of_reverseCS
#print axioms Feenstra.IndexNumbers.diewertQuadratic_bounds_reversed_of_posSemidef
#print axioms Feenstra.IndexNumbers.diewertIdentityTwo
#print axioms Feenstra.IndexNumbers.equation_A_9_quadratic_printed_false
#print axioms Feenstra.IndexNumbers.diewertLorentzTwo
#print axioms Feenstra.IndexNumbers.diewertQuadratic_reverseCS_instance
#print axioms Feenstra.IndexNumbers.footnote_2_inconsistent
#print axioms Feenstra.IndexNumbers.footnote_2_printed_false
#print axioms Feenstra.IndexNumbers.diewertFootnoteMatrix
#print axioms Feenstra.IndexNumbers.footnote_2_corrected
#print axioms Feenstra.IndexNumbers.TranslogParams
#print axioms Feenstra.IndexNumbers.TranslogParams.mk
#print axioms Feenstra.IndexNumbers.TranslogParams.α₀
#print axioms Feenstra.IndexNumbers.TranslogParams.α
#print axioms Feenstra.IndexNumbers.TranslogParams.β
#print axioms Feenstra.IndexNumbers.TranslogParams.γ
#print axioms Feenstra.IndexNumbers.TranslogParams.δ
#print axioms Feenstra.IndexNumbers.TranslogParams.φ
#print axioms Feenstra.IndexNumbers.translogLogCost
#print axioms Feenstra.IndexNumbers.translogCost
#print axioms Feenstra.IndexNumbers.TranslogRestrictions
#print axioms Feenstra.IndexNumbers.translogShare
#print axioms Feenstra.IndexNumbers.translogConst
#print axioms Feenstra.IndexNumbers.translogLinear
#print axioms Feenstra.IndexNumbers.translogLogCost_eq_quadratic
#print axioms Feenstra.IndexNumbers.translogShare_eq_grad
#print axioms Feenstra.IndexNumbers.translogShare_hasDerivAt
#print axioms Feenstra.IndexNumbers.equation_A_15
#print axioms Feenstra.IndexNumbers.translogRestrictions_cobbDouglas
#print axioms Feenstra.IndexNumbers.translogShare_sum
#print axioms Feenstra.IndexNumbers.translogShephard_shares
#print axioms Feenstra.IndexNumbers.translogCost_ratio
#print axioms Feenstra.IndexNumbers.theorem_3_log
#print axioms Feenstra.IndexNumbers.theorem_3
#print axioms Feenstra.IndexNumbers.translogMisprintParams
#print axioms Feenstra.IndexNumbers.theorem_3_sentence_printed_false
#print axioms Feenstra.IndexNumbers.equation_A_17
#print axioms Feenstra.IndexNumbers.equation_A_18
#print axioms Feenstra.IndexNumbers.tfp
#print axioms Feenstra.IndexNumbers.equation_A_20
#print axioms Feenstra.IndexNumbers.equation_A_21
#print axioms Feenstra.IndexNumbers.equation_A_21_competition
#print axioms Feenstra.IndexNumbers.equation_A_20_translog
#print axioms Feenstra.IndexNumbers.translogCost_crs
#print axioms Feenstra.IndexNumbers.equation_A_21_translog
#print axioms Feenstra.IndexNumbers.gdpFunction
#print axioms Feenstra.IndexNumbers.gdpPriceIndex
#print axioms Feenstra.IndexNumbers.gdpFunction_twoSector
#print axioms Feenstra.IndexNumbers.gdpFunction_ge
#print axioms Feenstra.IndexNumbers.equation_A_24
#print axioms Feenstra.IndexNumbers.laspeyres_le_gdpPriceIndex
#print axioms Feenstra.IndexNumbers.gdpPriceIndex_le_paasche
#print axioms Feenstra.IndexNumbers.gdpPriceIndex_constantTechnology
#print axioms Feenstra.IndexNumbers.laspeyres_le_paasche_of_constantGDP
#print axioms Feenstra.IndexNumbers.gdpIndexTriangleTech
#print axioms Feenstra.IndexNumbers.gdpIndexTriangle_revenue_le
#print axioms Feenstra.IndexNumbers.gdpIndexTriangle_figure_A_1
#print axioms Feenstra.IndexNumbers.gdpMixtureFunction
#print axioms Feenstra.IndexNumbers.gdpMixturePriceIndex
#print axioms Feenstra.IndexNumbers.gdpMixtureFunction_zero
#print axioms Feenstra.IndexNumbers.gdpMixtureFunction_one
#print axioms Feenstra.IndexNumbers.theorem_2_gdp
#print axioms Feenstra.IndexNumbers.gdpMixtureFunction_singleton
#print axioms Feenstra.IndexNumbers.theorem_2_gdp_instance
#print axioms Feenstra.IndexNumbers.quantityLaspeyres
#print axioms Feenstra.IndexNumbers.quantityPaasche
#print axioms Feenstra.IndexNumbers.footnote_6
#print axioms Feenstra.IndexNumbers.footnote_6_quantity_lt
#print axioms Feenstra.IndexNumbers.translogGDP
#print axioms Feenstra.IndexNumbers.equation_A_28
#print axioms Feenstra.IndexNumbers.TranslogGDPEndowmentRestrictions
#print axioms Feenstra.IndexNumbers.translogGDPSwap
#print axioms Feenstra.IndexNumbers.translogLogCost_swap
#print axioms Feenstra.IndexNumbers.equation_A_29
#print axioms Feenstra.IndexNumbers.translogGDP_revenue_le_of_gdpFunction
#print axioms Feenstra.IndexNumbers.translogGDP_hotelling
#print axioms Feenstra.IndexNumbers.theorem_4_log
#print axioms Feenstra.IndexNumbers.theorem_4
#print axioms Feenstra.IndexNumbers.translogGDPImportParams
#print axioms Feenstra.IndexNumbers.translogGDPImport_eq
#print axioms Feenstra.IndexNumbers.translogGDPImportQuantity
#print axioms Feenstra.IndexNumbers.translogGDPImport_max
#print axioms Feenstra.IndexNumbers.theorem_4_instance
#print axioms Feenstra.IndexNumbers.termsOfTrade
#print axioms Feenstra.IndexNumbers.termsOfTrade_shares
#print axioms Feenstra.IndexNumbers.equation_A_32
#print axioms Feenstra.IndexNumbers.equation_A_32_termsOfTrade
#print axioms Feenstra.IndexNumbers.termsOfTrade_instance
#print axioms Feenstra.IndexNumbers.productivityIndex
#print axioms Feenstra.IndexNumbers.factorQuantityTornqvist
#print axioms Feenstra.IndexNumbers.equation_A_35
#print axioms Feenstra.IndexNumbers.diewertMorrisonFactorShare
#print axioms Feenstra.IndexNumbers.diewertMorrisonFactorShare_eq_swap
#print axioms Feenstra.IndexNumbers.diewertMorrisonFactorShare_hasDerivAt
#print axioms Feenstra.IndexNumbers.diewertMorrisonFactorShare_sum
#print axioms Feenstra.IndexNumbers.diewertMorrison_factorIncome
#print axioms Feenstra.IndexNumbers.diewertMorrison_factorShare_obs
#print axioms Feenstra.IndexNumbers.diewertMorrisonJointMatrix
#print axioms Feenstra.IndexNumbers.diewertMorrisonLogVars
#print axioms Feenstra.IndexNumbers.diewertMorrisonJointMatrix_symm
#print axioms Feenstra.IndexNumbers.translogLogCost_eq_joint
#print axioms Feenstra.IndexNumbers.diewertMorrison_grad_inl
#print axioms Feenstra.IndexNumbers.diewertMorrison_grad_inr
#print axioms Feenstra.IndexNumbers.diewertMorrison_quadratic_identity
#print axioms Feenstra.IndexNumbers.theorem_5_log
#print axioms Feenstra.IndexNumbers.theorem_5
#print axioms Feenstra.IndexNumbers.theorem_5_instance
#print axioms Feenstra.IndexNumbers.diewertMorrisonCEParams
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_log
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_eq
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_restrictions
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_max
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_values
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_shares
#print axioms Feenstra.IndexNumbers.diewertMorrisonCE_v_pos
#print axioms Feenstra.IndexNumbers.theorem_5_printed_false
#print axioms Feenstra.IndexNumbers.theorem_5_without_factorPrices_false
#print axioms Feenstra.IndexNumbers.gdpShareTornqvist
#print axioms Feenstra.IndexNumbers.gdpShareTornqvist_pos
#print axioms Feenstra.IndexNumbers.tornqvist_sum_split
#print axioms Feenstra.IndexNumbers.equation_A_36
#print axioms Feenstra.IndexNumbers.equation_A_37
#print axioms Feenstra.IndexNumbers.equation_A_38
#print axioms Feenstra.IndexNumbers.equation_A_39
#print axioms Feenstra.IndexNumbers.equation_A_37_of_theorem_5
