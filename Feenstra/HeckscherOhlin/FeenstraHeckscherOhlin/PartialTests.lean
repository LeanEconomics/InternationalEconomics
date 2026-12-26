/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraHeckscherOhlin.HOV
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Partial and complete tests of the HOV theorem (Feenstra, Chapter 2, pp. 41–48)

* (2.4), p. 42: with as many goods as factors and `A` invertible, `T = A⁻¹(V - sV w)`
  (`equation_2_4`, `equation_2_4_hov`).
* (2.5), p. 43 (Baldwin's regression of `T` on `A'`): when `A` has full row rank, `AA'` is
  positive definite and so is its inverse (`partialTests_gram_posDef`,
  `partialTests_gram_inv_posDef`); `β̂ = (AA')⁻¹ A T` solves the normal equations and minimises
  the sum of squared residuals (`partialTests_ols_normal`, `partialTests_ols_min`); under HOV,
  `β̂ = (AA')⁻¹ (V - sV w)` (`equation_2_5`).
* p. 43: the sign pattern of `β̂` can differ from that of `V - sV w`: an explicit example
  (`partialTests_sign_reversal`).
* (2.6), p. 44: the scalar form `T_j = ∑ₖ β_jk (V_k - s V w_k)` with `β = A⁻¹`
  (`equation_2_6`), and `β_jk` is the Rybczynski effect of factor `k` on output `j`
  (`partialTests_rybczynski_effect`).
* pp. 46–47: the sign and rank tests of Bowen, Leamer and Sveikauskas (1987)
  (`hovSignTest`, `hovRankTest`); both pass in every country, factor and pair of factors when the
  HOV equation holds exactly (`hovSignTest_of_hov`, `hovRankTest_of_hov`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- If `G` is invertible and `G b = v`, then `G⁻¹ v = b`. -/
theorem partialTests_inv_mulVec_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : IsUnit G.det) {b v : n → ℝ} (h : G *ᵥ b = v) : G⁻¹ *ᵥ v = b := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]

/-- Feenstra, (2.4), p. 42: with as many goods as factors and `A` invertible, the HOV equation
`A T = V - s V w` can be solved for net exports, `T = A⁻¹ (V - s V w)`. -/
theorem equation_2_4 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : IsUnit A.det) (T v : n → ℝ) (hHOV : A *ᵥ T = v) : T = A⁻¹ *ᵥ v :=
  (partialTests_inv_mulVec_of_mulVec hA hHOV).symm

/-- Feenstra, (2.4), p. 42, in the HOV economy: with a square invertible requirements matrix,
`T i = A⁻¹ (V i - s i V w)`. -/
theorem equation_2_4_hov {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A.det) (Y D : ι → n → ℝ) (V : ι → n → ℝ) (s : ι → ℝ)
    (Dw : n → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) :
    Y i - D i = A⁻¹ *ᵥ (V i - s i • ∑ j, V j) :=
  equation_2_4 A hA _ _ (hov_equation_2_1 A Y D V s Dw hfull hD hDw i)

/-- Feenstra, (2.5), p. 43: if `A` (factors × goods) has full row rank (its rows are linearly
independent, `x ↦ x A` injective), then `AA'` is positive definite. -/
theorem partialTests_gram_posDef {κ γ : Type*} [Fintype κ] [Fintype γ] (A : Matrix κ γ ℝ)
    (hA : Function.Injective A.vecMul) : (A * Aᵀ).PosDef := by
  have h := PosDef.mul_conjTranspose_self A hA
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Feenstra, (2.5), p. 43: with `A` of full row rank, `(AA')⁻¹` is positive definite. -/
theorem partialTests_gram_inv_posDef {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) : (A * Aᵀ)⁻¹.PosDef :=
  (partialTests_gram_posDef A hA).inv

/-- With `A` of full row rank, `det (AA') ≠ 0`. -/
theorem partialTests_gram_isUnit_det {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) : IsUnit (A * Aᵀ).det :=
  (isUnit_iff_isUnit_det _).1 (partialTests_gram_posDef A hA).isUnit

/-- Feenstra, (2.5), p. 43: the OLS estimator of Baldwin's regression `T = A'β` is
`β̂ = (AA')⁻¹ A T`. -/
noncomputable def partialTestsOLS {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (T : γ → ℝ) : κ → ℝ :=
  (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ T)

/-- Feenstra, (2.5), p. 43: `β̂` solves the normal equations `A (T - A'β̂) = 0`. -/
theorem partialTests_ols_normal {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) (T : γ → ℝ) :
    A *ᵥ (T - Aᵀ *ᵥ partialTestsOLS A T) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, partialTestsOLS, mulVec_mulVec,
    mul_nonsing_inv _ (partialTests_gram_isUnit_det A hA), one_mulVec, sub_self]

/-- Feenstra, (2.5), p. 43: `β̂ = (AA')⁻¹ A T` is the ordinary least squares estimator: it
minimises the sum of squared residuals `‖T - A'β‖²` over all `β`. -/
theorem partialTests_ols_min {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) (T : γ → ℝ) (β : κ → ℝ) :
    (T - Aᵀ *ᵥ partialTestsOLS A T) ⬝ᵥ (T - Aᵀ *ᵥ partialTestsOLS A T) ≤
      (T - Aᵀ *ᵥ β) ⬝ᵥ (T - Aᵀ *ᵥ β) := by
  set e := T - Aᵀ *ᵥ partialTestsOLS A T with he
  set u := Aᵀ *ᵥ (partialTestsOLS A T - β) with hu
  have hsplit : T - Aᵀ *ᵥ β = e + u := by
    rw [he, hu, mulVec_sub]
    abel
  have hcross : e ⬝ᵥ u = 0 := by
    rw [hu, dotProduct_mulVec, vecMul_transpose, he, partialTests_ols_normal A hA T,
      zero_dotProduct]
  have hcross' : u ⬝ᵥ e = 0 := by rw [dotProduct_comm, hcross]
  have hsq : 0 ≤ u ⬝ᵥ u := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg (u x)
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hcross']
  linarith

/-- Feenstra, (2.5), p. 43: under the HOV theorem `A T = V - s V w`, Baldwin's estimator is the
contaminated estimate `β̂ = (AA')⁻¹ (V - s V w)`. -/
theorem equation_2_5 {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (T : γ → ℝ) (v : κ → ℝ) (hHOV : A *ᵥ T = v) :
    partialTestsOLS A T = (A * Aᵀ)⁻¹ *ᵥ v := by
  rw [partialTestsOLS, hHOV]

/-- The requirements matrix of the sign-reversal example: two factors, three goods. -/
def partialTestsExampleA : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 1, 0; 1, 1, 1]

/-- Feenstra, p. 43: **sign reversal** in Baldwin's regression. For the full-row-rank matrix
`A = [[1,1,0],[1,1,1]]` and net exports `T = (0,1,1)`, the factor contents are
`A T = V - s V w = (1, 2)`, both positive (the country is abundant in both factors), yet
`β̂ = (AA')⁻¹ (1, 2) = (-1/2, 1)`: the first coefficient has the opposite sign. -/
theorem partialTests_sign_reversal :
    Function.Injective partialTestsExampleA.vecMul ∧
      partialTestsExampleA *ᵥ ![0, 1, 1] = ![1, 2] ∧
      partialTestsOLS partialTestsExampleA ![0, 1, 1] = ![-1 / 2, 1] ∧
      0 < (![1, 2] : Fin 2 → ℝ) 0 ∧ (![-1 / 2, 1] : Fin 2 → ℝ) 0 < 0 := by
  have hT : partialTestsExampleA *ᵥ ![0, 1, 1] = ![1, 2] := by
    ext i
    fin_cases i <;>
      simp [partialTestsExampleA, mulVec, dotProduct, Fin.sum_univ_succ, one_add_one_eq_two]
  have hG : partialTestsExampleA * partialTestsExampleAᵀ = !![2, 2; 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [partialTestsExampleA, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hdet : IsUnit (partialTestsExampleA * partialTestsExampleAᵀ).det := by
    rw [hG, det_fin_two_of]
    norm_num
  have hinj : Function.Injective partialTestsExampleA.vecMul := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h2 := congrFun hxy 2
    simp [partialTestsExampleA, vecMul, dotProduct, Fin.sum_univ_succ] at h0 h2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      linarith
    · simpa using h2
  refine ⟨hinj, hT, ?_, by norm_num, by norm_num⟩
  rw [partialTestsOLS, hT]
  apply partialTests_inv_mulVec_of_mulVec hdet
  rw [hG]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- Feenstra, (2.6), p. 44: the scalar form of (2.4): writing `β = A⁻¹`, net exports of good `j`
are `T_j = ∑ₖ β_jk (V_k - s V w_k)`. -/
theorem equation_2_6 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : IsUnit A.det) (T v : n → ℝ) (hHOV : A *ᵥ T = v) (j : n) :
    T j = ∑ k, A⁻¹ j k * v k := by
  rw [equation_2_4 A hA T v hHOV]
  rfl

/-- Feenstra, p. 44: the coefficients `β_jk = (A⁻¹)_jk` are Rybczynski effects: with full
employment `A Y = V` and `A` invertible, raising the endowment of factor `k` by `t` changes the
output of good `j` by `t β_jk`. -/
theorem partialTests_rybczynski_effect {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A.det) (V V' Y Y' : n → ℝ) (hY : A *ᵥ Y = V)
    (hY' : A *ᵥ Y' = V') (k : n) (t : ℝ) (hV' : V' = V + t • Pi.single k 1) (j : n) :
    Y' j - Y j = t * A⁻¹ j k := by
  rw [equation_2_4 A hA Y' V' hY', equation_2_4 A hA Y V hY, hV', mulVec_add, mulVec_smul]
  simp [mulVec_single]

/-- Feenstra, p. 46: the **sign test** of Bowen, Leamer and Sveikauskas (1987) for country `i`
and factor `k`: the measured factor content `F_k` has the sign of `V_k - s V w_k`. -/
def hovSignTest {κ : Type*} (F v : κ → ℝ) (k : κ) : Prop :=
  SignType.sign (F k) = SignType.sign (v k)

/-- Feenstra, p. 47: the **rank test** for country `i` and factors `k, l`: `F_k > F_l` exactly
when `V_k - s V w_k > V_l - s V w_l`. -/
def hovRankTest {κ : Type*} (F v : κ → ℝ) (k l : κ) : Prop :=
  F l < F k ↔ v l < v k

/-- Feenstra, pp. 46–47: if the HOV equation (2.1) holds exactly, `A T = V - s V w`, the sign
test is passed for every factor. -/
theorem hovSignTest_of_hov {κ γ : Type*} [Fintype γ] (A : Matrix κ γ ℝ) (T : γ → ℝ)
    (v : κ → ℝ) (hHOV : A *ᵥ T = v) (k : κ) : hovSignTest (A *ᵥ T) v k := by
  rw [hovSignTest, hHOV]

/-- Feenstra, p. 47: if the HOV equation (2.1) holds exactly, the rank test is passed for every
pair of factors. -/
theorem hovRankTest_of_hov {κ γ : Type*} [Fintype γ] (A : Matrix κ γ ℝ) (T : γ → ℝ)
    (v : κ → ℝ) (hHOV : A *ᵥ T = v) (k l : κ) : hovRankTest (A *ᵥ T) v k l := by
  rw [hovRankTest, hHOV]

end Feenstra.HeckscherOhlin
