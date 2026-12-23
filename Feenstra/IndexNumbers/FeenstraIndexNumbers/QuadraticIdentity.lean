/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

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
