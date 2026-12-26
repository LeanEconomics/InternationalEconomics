import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Order.Compact
import MWGGeneralEquilibriumExamples.FactorMarkets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Matrix.Mul
import FeenstraTwoSectorModels.SolutionPaths
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# P-matrices and the Gale–Nikaido univalence theorem

Feenstra's factor price insensitivity lemma (p. 68) rests on a global univalence theorem: a
differentiable map of a rectangle whose Jacobian is a P-matrix (all principal minors positive) is
injective (Gale and Nikaido 1965). This module proves it.

* `univalenceMask A S`: the matrix with the rows and columns outside `S` replaced by those of the
  identity; its determinant is the principal minor of `A` on `S` (`univalenceMask_det`).
  `univalenceIsPMatrix A`: every principal minor is positive.
* `univalence_nonneg_eq_zero`: a P-matrix reverses the sign of no nonnegative vector on any
  principal block (`x ≥ 0`, `(A x)ᵢ ≤ 0` on the support block ⇒ `x = 0`), by Cramer's rule and
  induction on the block.
* `univalence_gordan`: Gordan's alternative, from the Hahn–Banach separation theorem.
* `univalence_semipositive`: every principal block of a P-matrix maps some nonnegative vector to a
  strictly positive one.
* `univalence_galeNikaido`: the Gale–Nikaido theorem: `F` differentiable at every point of a
  rectangle with P-matrix Jacobians there is injective on the rectangle.
-/

namespace Feenstra.ManyGoodsFactors

open Matrix Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `A` on the block `S × S`, the identity elsewhere. Its determinant is the principal
minor of `A` on the index set `S` (`univalenceMask_det`). -/
def univalenceMask (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then A i j else if i = j then 1 else 0

/-- A **P-matrix** (Gale–Nikaido 1965): every principal minor is positive. -/
def univalenceIsPMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∀ S : Finset ι, 0 < (univalenceMask A S).det

/-- The determinant of the masked matrix is the principal minor of `A` on `S`. -/
theorem univalenceMask_det (A : Matrix ι ι ℝ) (S : Finset ι) :
    (univalenceMask A S).det =
      (A.submatrix (fun i : {i // i ∈ S} => (i : ι)) (fun i : {i // i ∈ S} => (i : ι))).det := by
  rw [Matrix.twoBlockTriangular_det _ (· ∈ S)]
  · have h1 : toSquareBlockProp (univalenceMask A S) (fun i => ¬ i ∈ S) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp, univalenceMask, Matrix.one_apply, hi]
    have h2 : toSquareBlockProp (univalenceMask A S) (· ∈ S) =
        A.submatrix (fun i : {i // i ∈ S} => (i : ι)) (fun i : {i // i ∈ S} => (i : ι)) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp, univalenceMask, hi, hj]
    rw [h1, h2, det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [univalenceMask, hi, hij]

/-- Outside the block, the masked matrix acts as the identity. -/
theorem univalenceMask_mulVec_of_not_mem (A : Matrix ι ι ℝ) {S : Finset ι} {k : ι} (hk : k ∉ S)
    (v : ι → ℝ) : (univalenceMask A S *ᵥ v) k = v k := by
  simp only [mulVec, dotProduct, univalenceMask, of_apply, hk, false_and]
  simp

/-- Inside the block, the masked matrix acts as `A` on the restriction of `v` to the block. -/
theorem univalenceMask_mulVec_of_mem (A : Matrix ι ι ℝ) {S : Finset ι} {k : ι} (hk : k ∈ S)
    (v : ι → ℝ) :
    (univalenceMask A S *ᵥ v) k = (A *ᵥ fun j => if j ∈ S then v j else 0) k := by
  simp only [mulVec, dotProduct, univalenceMask, of_apply, hk, true_and]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [hj]
  · have : k ≠ j := fun h => hj (h ▸ hk)
    simp [hj, this]

/-- For a vector supported on the block, the masked matrix acts as `A` on the block. -/
theorem univalenceMask_mulVec_of_support (A : Matrix ι ι ℝ) {S : Finset ι} {k : ι} (hk : k ∈ S)
    {v : ι → ℝ} (hv : ∀ j ∉ S, v j = 0) : (univalenceMask A S *ᵥ v) k = (A *ᵥ v) k := by
  rw [univalenceMask_mulVec_of_mem A hk]
  congr 2
  funext j
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, hv j hj]

omit [Fintype ι] in
/-- The mask commutes with transposition. -/
theorem univalenceMask_transpose (A : Matrix ι ι ℝ) (S : Finset ι) :
    univalenceMask Aᵀ S = (univalenceMask A S)ᵀ := by
  ext i j
  simp only [univalenceMask, of_apply, transpose_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, eq_comm]

/-- The transpose of a P-matrix is a P-matrix. -/
theorem univalenceIsPMatrix_transpose {A : Matrix ι ι ℝ} (hA : univalenceIsPMatrix A) :
    univalenceIsPMatrix Aᵀ := by
  intro S
  rw [univalenceMask_transpose, det_transpose]
  exact hA S

/-- A matrix whose column `i` is the unit vector `eᵢ` has the determinant of the matrix with row
`i` replaced by `eᵢ` (expansion along column `i`). -/
theorem univalence_det_of_col_single (N : Matrix ι ι ℝ) (i : ι)
    (hN : ∀ k, N k i = (Pi.single i 1 : ι → ℝ) k) :
    N.det = (N.updateRow i (Pi.single i 1)).det := by
  have hsplit : N i = Pi.single i 1 + (N i - Pi.single i 1) := by abel
  have hrow : N = N.updateRow i (N i) := by simp
  conv_lhs => rw [hrow, hsplit, det_updateRow_add]
  have hzero : (N.updateRow i (N i - Pi.single i 1)).det = 0 := by
    apply det_eq_zero_of_column_eq_zero i
    intro k
    by_cases hk : k = i
    · subst hk
      simp [hN]
    · simp [hN, hk]
  rw [hzero, add_zero]

/-- Cramer's rule on the block: the `i`th coordinate of the Cramer solution of
`(mask A S) w = eᵢ` is the principal minor on `S \ {i}`. -/
theorem univalence_cramer_diag (A : Matrix ι ι ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    cramer (univalenceMask A S) (Pi.single i 1) i = (univalenceMask A (S.erase i)).det := by
  rw [cramer_apply]
  have hcol1 : ∀ k, (univalenceMask A S).updateCol i (Pi.single i 1) k i =
      (Pi.single i 1 : ι → ℝ) k := by
    intro k
    simp
  have hcol2 : ∀ k, univalenceMask A (S.erase i) k i = (Pi.single i 1 : ι → ℝ) k := by
    intro k
    simp [univalenceMask, Pi.single_apply]
  rw [univalence_det_of_col_single _ i hcol1, univalence_det_of_col_single _ i hcol2]
  congr 1
  ext k j
  by_cases hk : k = i
  · subst hk
    simp
  · rw [updateRow_ne hk, updateRow_ne hk]
    by_cases hj : j = i
    · subst hj
      simp [univalenceMask, hk]
    · simp [univalenceMask, hk, hj]

/-- **No sign reversal on a block** (Gale–Nikaido 1965, Theorem 1, block form). If `A` is a
P-matrix, `x ≥ 0` is supported on `S` and `(A x)ᵢ ≤ 0` for `i ∈ S`, then `x = 0`. -/
theorem univalence_nonneg_eq_zero {A : Matrix ι ι ℝ} (hA : univalenceIsPMatrix A) :
    ∀ (S : Finset ι) (x : ι → ℝ), (∀ i, 0 ≤ x i) → (∀ i ∉ S, x i = 0) →
      (∀ i ∈ S, (A *ᵥ x) i ≤ 0) → x = 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro x hx0 hxS hAx
  rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
  · funext i
    exact hxS i (by simp [hS])
  set M := univalenceMask A S with hM
  set d := M.det with hd
  have hdpos : 0 < d := hA S
  set w := cramer M (Pi.single i₀ 1) with hw
  have hMw : M *ᵥ w = d • Pi.single i₀ 1 := mulVec_cramer M _
  have hwS : ∀ k ∉ S, w k = 0 := by
    intro k hk
    have h1 := congrFun hMw k
    rw [univalenceMask_mulVec_of_not_mem A hk] at h1
    rw [h1]
    have : k ≠ i₀ := fun h => hk (h ▸ hi₀)
    simp [this]
  have hAw : ∀ k ∈ S, (A *ᵥ w) k = d * (Pi.single i₀ 1 : ι → ℝ) k := by
    intro k hk
    rw [← univalenceMask_mulVec_of_support A hk hwS, hMw]
    simp
  have hwi₀ : 0 < w i₀ := by
    rw [hw, univalence_cramer_diag A hi₀]
    exact hA _
  set T := S.filter fun k => 0 < w k with hT
  have hTne : T.Nonempty := ⟨i₀, by simp [hT, hi₀, hwi₀]⟩
  obtain ⟨k₀, hk₀T, hk₀min⟩ := T.exists_min_image (fun k => x k / w k) hTne
  have hk₀S : k₀ ∈ S := (Finset.mem_filter.1 hk₀T).1
  have hwk₀ : 0 < w k₀ := (Finset.mem_filter.1 hk₀T).2
  set t := x k₀ / w k₀ with ht
  have ht0 : 0 ≤ t := div_nonneg (hx0 k₀) hwk₀.le
  set z := x - t • w with hz
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases hwi : 0 < w i
    · have hiS : i ∈ S := by
        by_contra hiS
        rw [hwS i hiS] at hwi
        exact lt_irrefl _ hwi
      have := hk₀min i (by simp [hT, hiS, hwi])
      rw [le_div_iff₀ hwi] at this
      exact this
    · have hwi' : w i ≤ 0 := not_lt.1 hwi
      nlinarith [hx0 i]
  have hzS : ∀ i ∉ S.erase k₀, z i = 0 := by
    intro i hi
    rcases eq_or_ne i k₀ with rfl | hne
    · simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht]
      field_simp
      ring
    · have hiS : i ∉ S := fun h => hi (Finset.mem_erase.2 ⟨hne, h⟩)
      simp [hz, hxS i hiS, hwS i hiS]
  have hAz : ∀ i ∈ S.erase k₀, (A *ᵥ z) i ≤ 0 := by
    intro i hi
    have hiS := Finset.mem_of_mem_erase hi
    rw [hz, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hAw i hiS]
    have : 0 ≤ d * (Pi.single i₀ 1 : ι → ℝ) i := by
      rw [Pi.single_apply]
      split_ifs <;> simp [hdpos.le]
    nlinarith [hAx i hiS]
  have hz_zero := ih (S.erase k₀) (Finset.erase_ssubset hk₀S) z hz0 hzS hAz
  have hxt : x = t • w := by
    have := congrArg (· + t • w) hz_zero
    simpa [hz] using this
  have hAxi₀ := hAx i₀ hi₀
  rw [hxt, mulVec_smul, Pi.smul_apply, smul_eq_mul, hAw i₀ hi₀] at hAxi₀
  simp only [Pi.single_eq_same, mul_one] at hAxi₀
  have ht00 : t = 0 := le_antisymm (by nlinarith) ht0
  rw [hxt, ht00, zero_smul]

/-- A continuous linear functional on `ι → ℝ` is the dot product with its values on the unit
vectors. -/
theorem univalence_clm_apply (f : (ι → ℝ) →L[ℝ] ℝ) (z : ι → ℝ) :
    f z = ∑ i, z i * f (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

omit [DecidableEq ι] in
/-- **Gordan's alternative.** If no nonzero `y ≥ 0` has `Bᵀ y ≤ 0`, then some `h ≥ 0` has
`B h ≫ 0`. Proof by separating the open positive orthant from the cone `B(ℝⁿ₊)`. -/
theorem univalence_gordan (B : Matrix ι ι ℝ)
    (hB : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ j, (Bᵀ *ᵥ y) j ≤ 0) → y = 0) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i) ∧ ∀ i, 0 < (B *ᵥ h) i := by
  classical
  by_contra hne
  set s : Set (ι → ℝ) := {z | ∀ i, 0 < z i} with hs
  set C : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i} with hC
  set t : Set (ι → ℝ) := Matrix.mulVecLin B '' C with ht
  have hsopen : IsOpen s := by
    have : s = Set.pi Set.univ fun _ => Set.Ioi 0 := by
      ext z
      simp [hs]
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hsconv : Convex ℝ s := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      simpa using hy i
    · nlinarith [hx i, hy i, mul_pos ha' (hx i), mul_nonneg hb (hy i).le]
  have hCconv : Convex ℝ C := by
    intro x hx y hy a b ha hb _ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx i, hy i, mul_nonneg ha (hx i), mul_nonneg hb (hy i)]
  have htconv : Convex ℝ t := hCconv.linear_image _
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hx, rfl⟩
    exact hne ⟨x, hx, fun i => by simpa using hz i⟩
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hsconv hsopen htconv hdisj
  have hu : u ≤ 0 := by
    have := hft 0 ⟨0, fun _ => le_rfl, by simp⟩
    simpa using this
  have h1 : f (fun _ => 1) < 0 := lt_of_lt_of_le (hfs _ fun _ => one_pos) hu
  have hfe : ∀ i, f (Pi.single i 1) ≤ 0 := by
    intro i
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hmem : Pi.single i 1 + (ε / (-f fun _ => 1)) • (fun _ => (1 : ℝ)) ∈ s := by
      intro k
      have hpos : 0 < ε / (-f fun _ => 1) := div_pos hε (by linarith)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      have : (0 : ℝ) ≤ (Pi.single i 1 : ι → ℝ) k := by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      linarith
    have := lt_of_lt_of_le (hfs _ hmem) hu
    have hne0 : (-f fun _ => 1) ≠ 0 := by linarith
    have hf1 : (f fun _ => 1) ≠ 0 := h1.ne
    have hc : ε / (-f fun _ => 1) * (f fun _ => 1) = -ε := by
      field_simp
    rw [map_add, map_smul, smul_eq_mul, hc] at this
    linarith
  set y : ι → ℝ := fun i => -f (Pi.single i 1) with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => by simp [hy, hfe i]
  have hyne : y ≠ 0 := by
    intro h0
    have := univalence_clm_apply f fun _ => 1
    have hz : ∀ i, f (Pi.single i 1) = 0 := fun i => by
      have := congrFun h0 i
      simp only [hy, Pi.zero_apply, neg_eq_zero] at this
      exact this
    simp [hz] at this
    linarith
  have hcone : ∀ x ∈ C, 0 ≤ f (B *ᵥ x) := by
    intro x hx
    by_contra hneg
    push Not at hneg
    set lam := (1 - u) / (-f (B *ᵥ x)) with hlam
    have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
    have hmem : lam • x ∈ C := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hlam0.le (hx i)
    have := hft _ ⟨lam • x, hmem, rfl⟩
    rw [Matrix.mulVecLin_apply, mulVec_smul, map_smul, smul_eq_mul, hlam] at this
    have hne0 : f (B *ᵥ x) ≠ 0 := hneg.ne
    field_simp at this
    linarith
  apply hyne
  apply hB y hy0
  intro j
  have := hcone (Pi.single j 1) fun i => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  rw [univalence_clm_apply] at this
  simp only [mulVec, dotProduct, transpose_apply, hy]
  have hsum : ∑ i, B i j * -f (Pi.single i 1) = -∑ i, (B *ᵥ Pi.single j 1) i * f (Pi.single i 1)
      := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mulVec_single]
  rw [hsum]
  linarith

/-- **Semipositivity of the blocks of a P-matrix.** For every block `S` there is `h ≥ 0`
supported on `S` with `(A h)ᵢ > 0` for all `i ∈ S`. -/
theorem univalence_semipositive {A : Matrix ι ι ℝ} (hA : univalenceIsPMatrix A) (S : Finset ι) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i ∉ S, h i = 0) ∧ ∀ i ∈ S, 0 < (A *ᵥ h) i := by
  have hAT := univalenceIsPMatrix_transpose hA
  obtain ⟨h₀, h₀0, h₀pos⟩ := univalence_gordan (univalenceMask A S) (by
    intro y hy0 hyT
    rw [← univalenceMask_transpose] at hyT
    have hyS : ∀ k ∉ S, y k = 0 := fun k hk => by
      have := hyT k
      rw [univalenceMask_mulVec_of_not_mem _ hk] at this
      exact le_antisymm this (hy0 k)
    refine univalence_nonneg_eq_zero hAT S y hy0 hyS fun i hi => ?_
    have := hyT i
    rwa [univalenceMask_mulVec_of_support _ hi hyS] at this)
  refine ⟨fun j => if j ∈ S then h₀ j else 0, fun i => ?_, fun i hi => by simp [hi],
    fun i hi => ?_⟩
  · by_cases hi : i ∈ S <;> simp [hi, h₀0 i]
  · have := h₀pos i
    rwa [univalenceMask_mulVec_of_mem _ hi] at this

/-- The Jacobian matrix of a linear map of `ι → ℝ`: entry `(i, j)` is `∂Fᵢ/∂xⱼ`. -/
def univalenceJacobian (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => L (Pi.single j 1) i

/-- The Jacobian matrix represents the linear map. -/
theorem univalenceJacobian_mulVec (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (v : ι → ℝ) :
    univalenceJacobian L *ᵥ v = L v := by
  funext i
  conv_rhs => rw [pi_eq_sum_univ v]
  rw [map_sum, Finset.sum_apply]
  simp only [mulVec, dotProduct, univalenceJacobian, of_apply, map_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [this, mul_comm]

/-- The **Gale–Nikaido lemma on a block** (Gale and Nikaido 1965, Theorem 3, in block form).
Let `R` be order-convex and let `F` have derivative `F' x` with a P-matrix Jacobian at every
`x ∈ R`. If `a ≤ b` in `R`, `b` agrees with `a` outside `S` and `Fᵢ(b) ≤ Fᵢ(a)` for `i ∈ S`, then
`b = a`. -/
theorem univalence_block {R : Set (ι → ℝ)}
    (hR : ∀ x y z, x ∈ R → y ∈ R → x ≤ z → z ≤ y → z ∈ R)
    {F : (ι → ℝ) → ι → ℝ} {F' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hF : ∀ x ∈ R, HasFDerivAt F (F' x) x)
    (hP : ∀ x ∈ R, univalenceIsPMatrix (univalenceJacobian (F' x))) :
    ∀ (S : Finset ι) (a b : ι → ℝ), a ∈ R → b ∈ R → a ≤ b → (∀ i ∉ S, b i = a i) →
      (∀ i ∈ S, F b i ≤ F a i) → b = a := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro a b ha hb hab hbS hFb
  by_contra hne
  rcases S.eq_empty_or_nonempty with hS | hSne
  · exact hne (funext fun i => hbS i (by simp [hS]))
  set K : Set (ι → ℝ) := {x | a ≤ x ∧ x ≤ b ∧ (∀ i ∉ S, x i = a i) ∧ ∀ i ∈ S, F x i ≤ F a i}
    with hK
  have hKR : ∀ x ∈ K, x ∈ R := fun x hx => hR a b x ha hb hx.1 hx.2.1
  set σ : (ι → ℝ) → ℝ := fun x => ∑ i ∈ S, x i with hσ
  -- Fact 1: a point of `K` other than `a` is strictly above `a` on the block.
  have fact1 : ∀ x ∈ K, x ≠ a → ∀ k ∈ S, a k < x k := by
    intro x hx hxa k hk
    by_contra hle
    have hxk : x k = a k := le_antisymm (not_lt.1 hle) (hx.1 k)
    refine hxa (ih (S.erase k) (Finset.erase_ssubset hk) a x ha (hKR x hx) hx.1 ?_ ?_)
    · intro i hi
      by_cases hik : i = k
      · rw [hik, hxk]
      · exact hx.2.2.1 i fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
    · intro i hi
      exact hx.2.2.2 i (Finset.mem_of_mem_erase hi)
  -- `σ x - σ a` dominates the sup-norm of `x - a` on `K`.
  have hnorm : ∀ x ∈ K, ‖x - a‖ ≤ σ x - σ a := by
    intro x hx
    have hsum0 : 0 ≤ σ x - σ a := by
      simp only [hσ, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun i _ => sub_nonneg.2 (hx.1 i)
    refine (pi_norm_le_iff_of_nonneg hsum0).2 fun i => ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.2 (hx.1 i))]
    by_cases hi : i ∈ S
    · simp only [hσ, ← Finset.sum_sub_distrib]
      exact Finset.single_le_sum (f := fun j => x j - a j)
        (fun j _ => sub_nonneg.2 (hx.1 j)) hi
    · rw [hx.2.2.1 i hi, sub_self]
      exact hsum0
  -- Fact 2: `a` is isolated in `K`.
  have fact2 : ∃ ρ > 0, ∀ x ∈ K, x ≠ a → ρ ≤ σ x - σ a := by
    obtain ⟨q, hq0, hqS, hqpos⟩ :=
      univalence_semipositive (univalenceIsPMatrix_transpose (hP a ha)) S
    obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image
      (fun i => ((univalenceJacobian (F' a))ᵀ *ᵥ q) i) hSne
    set c := ((univalenceJacobian (F' a))ᵀ *ᵥ q) i₀ with hc
    have hcpos : 0 < c := hqpos i₀ hi₀S
    set Q := ∑ i, q i with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => hq0 i
    have hε : 0 < c / (2 * (Q + 1)) := by positivity
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 ((hF a ha).isLittleO.def hε)
    refine ⟨ρ, hρ, fun x hx hxa => ?_⟩
    by_contra hlt
    push Not at hlt
    have hdist : dist x a < ρ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hnorm x hx) hlt
    have hrem := hball hdist
    set r := F x - F a - F' a (x - a) with hr
    have hδpos : 0 < σ x - σ a := by
      simp only [hσ, ← Finset.sum_sub_distrib]
      exact Finset.sum_pos (fun i hi => sub_pos.2 (fact1 x hx hxa i hi)) hSne
    -- the linear part
    have hlin : c * (σ x - σ a) ≤ q ⬝ᵥ (F' a (x - a)) := by
      rw [← univalenceJacobian_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp only [hσ, ← Finset.sum_sub_distrib, Finset.mul_sum, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_le_sum fun i hi => ?_
        rw [Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right (hi₀min i hi) (sub_nonneg.2 (hx.1 i))
      · intro i _ hi
        simp [hx.2.2.1 i hi]
    -- the remainder
    have hremq : -(Q * (c / (2 * (Q + 1)) * (σ x - σ a))) ≤ q ⬝ᵥ r := by
      have hb : ∀ i, -(c / (2 * (Q + 1)) * (σ x - σ a)) ≤ r i := by
        intro i
        have h1 := norm_le_pi_norm r i
        have h2 : ‖r‖ ≤ c / (2 * (Q + 1)) * (σ x - σ a) :=
          hrem.trans (mul_le_mul_of_nonneg_left (hnorm x hx) hε.le)
        rw [Real.norm_eq_abs] at h1
        linarith [neg_abs_le (r i)]
      simp only [dotProduct, hQ, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hb i, hq0 i]
    have hQc : Q * (c / (2 * (Q + 1))) ≤ c / 2 := by
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm Q, mul_assoc c]
      have : Q * (Q + 1)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by linarith)]
        linarith
      nlinarith [hcpos]
    have htot : q ⬝ᵥ (F x - F a) = q ⬝ᵥ (F' a (x - a)) + q ⬝ᵥ r := by
      rw [← dotProduct_add, hr]
      congr 1
      abel
    have hneg : q ⬝ᵥ (F x - F a) ≤ 0 := by
      simp only [dotProduct]
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : i ∈ S
      · exact mul_nonpos_of_nonneg_of_nonpos (hq0 i) (sub_nonpos.2 (hx.2.2.2 i hi))
      · simp [hqS i hi]
    nlinarith [mul_le_mul_of_nonneg_right hQc hδpos.le]
  -- Fact 3: from any point of `K` other than `a` one can descend within `K`.
  have fact3 : ∀ x ∈ K, x ≠ a → ∃ x' ∈ K, x' ≠ a ∧ σ x' < σ x := by
    intro x hx hxa
    have hxR := hKR x hx
    obtain ⟨h, h0, hS', hpos⟩ := univalence_semipositive (hP x hxR) S
    have hline : HasDerivAt (fun t : ℝ => x + t • (-h)) (-h) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-h)).const_add x
    have hcomp : HasDerivAt (fun t : ℝ => F (x + t • (-h))) (F' x (-h)) 0 := by
      have hF0 : HasFDerivAt F (F' x) (x + (0 : ℝ) • (-h)) := by
        rw [zero_smul, add_zero]
        exact hF x hxR
      exact hF0.comp_hasDerivAt (0 : ℝ) hline
    have hev1 : ∀ i ∈ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), F (x + t • (-h)) i < F x i := by
      intro i hi
      have hci : HasDerivAt (fun t : ℝ => F (x + t • (-h)) i) (F' x (-h) i) 0 :=
        (hasDerivAt_pi.1 hcomp) i
      have hneg : F' x (-h) i < 0 := by
        rw [map_neg, Pi.neg_apply, neg_lt_zero, ← univalenceJacobian_mulVec]
        exact hpos i hi
      have hsl := hci.tendsto_slope_zero_right
      filter_upwards [hsl.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht htpos
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
      have htpos' : (0 : ℝ) < t := htpos
      have := (inv_mul_lt_iff₀ htpos').1 ht
      linarith
    have hev2 : ∀ i ∈ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), a i < (x + t • (-h)) i := by
      intro i hi
      have hc : Continuous fun t : ℝ => (x + t • (-h)) i := by fun_prop
      have h0' : a i < (x + (0 : ℝ) • (-h)) i := by simpa using fact1 x hx hxa i hi
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds h0'))
    have hall := (S.eventually_all.2 hev1).and ((S.eventually_all.2 hev2).and
      self_mem_nhdsWithin)
    obtain ⟨t, ht1, ht2, htpos⟩ := hall.exists
    have htpos' : (0 : ℝ) < t := htpos
    set x' := x + t • (-h) with hx'
    have hx'i : ∀ i, x' i = x i - t * h i := fun i => by
      simp [hx', sub_eq_add_neg]
    have hx'le : x' ≤ x := fun i => by
      rw [hx'i]
      nlinarith [h0 i]
    have hx'K : x' ∈ K := by
      refine ⟨fun i => ?_, hx'le.trans hx.2.1, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hi : i ∈ S
        · exact (ht2 i hi).le
        · rw [hx'i, hS' i hi, mul_zero, sub_zero]
          exact hx.1 i
      · rw [hx'i, hS' i hi, mul_zero, sub_zero]
        exact hx.2.2.1 i hi
      · exact (ht1 i hi).le.trans (hx.2.2.2 i hi)
    refine ⟨x', hx'K, fun h' => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hSne
      have := ht2 k hk
      rw [h'] at this
      exact lt_irrefl _ this
    · have hhpos : 0 < ∑ i ∈ S, h i := by
        rcases (Finset.sum_nonneg fun i (_ : i ∈ S) => h0 i).eq_or_lt with h00 | hlt
        · exfalso
          have hz : ∀ i ∈ S, h i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 h00.symm
          have hh0 : h = 0 := funext fun i => by
            by_cases hi : i ∈ S
            · exact hz i hi
            · exact hS' i hi
          obtain ⟨k, hk⟩ := hSne
          have := hpos k hk
          rw [hh0, mulVec_zero] at this
          exact lt_irrefl _ this
        · exact hlt
      simp only [hσ, hx'i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      nlinarith
  -- the minimization argument
  obtain ⟨ρ, hρ, hiso⟩ := fact2
  have hcont : ContinuousOn F (Set.Icc a b) := fun x hx =>
    (hF x (hR a b x ha hb hx.1 hx.2)).continuousAt.continuousWithinAt
  set K' : Set (ι → ℝ) := Set.Icc a b ∩ F ⁻¹' {y | ∀ i ∈ S, y i ≤ F a i} ∩
    {x | ∀ i ∉ S, x i = a i} ∩ {x | σ a + ρ ≤ σ x} with hK'
  have hσc : Continuous σ := by
    simp only [hσ]
    fun_prop
  have hK'closed : IsClosed K' := by
    refine ((hcont.preimage_isClosed_of_isClosed isClosed_Icc ?_).inter ?_).inter ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_biInter fun i _ => isClosed_le (continuous_apply i) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
    · exact isClosed_le continuous_const hσc
  have hK'cpt : IsCompact K' :=
    isCompact_Icc.of_isClosed_subset hK'closed fun x hx => hx.1.1.1
  have hK'K : ∀ x ∈ K', x ∈ K := fun x hx =>
    ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.2, hx.1.1.2⟩
  have hbK : b ∈ K := ⟨hab, le_rfl, hbS, hFb⟩
  have hbK' : b ∈ K' := by
    refine ⟨⟨⟨⟨hab, le_rfl⟩, hFb⟩, hbS⟩, ?_⟩
    have := hiso b hbK hne
    simp only [Set.mem_ofPred_eq]
    linarith
  obtain ⟨x, hxK', hxmin⟩ := hK'cpt.exists_isMinOn ⟨b, hbK'⟩ hσc.continuousOn
  have hxa : x ≠ a := by
    rintro rfl
    have := hxK'.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  obtain ⟨x', hx'K, hx'a, hlt⟩ := fact3 x (hK'K x hxK') hxa
  have hx'K' : x' ∈ K' := by
    refine ⟨⟨⟨⟨hx'K.1, hx'K.2.1⟩, hx'K.2.2.2⟩, hx'K.2.2.1⟩, ?_⟩
    have := hiso x' hx'K hx'a
    simp only [Set.mem_ofPred_eq]
    linarith
  have := hxmin hx'K'
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- Coordinatewise multiplication by a sign vector `s` (a reflection in some coordinates). -/
def univalenceReflect (s : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => s i • ContinuousLinearMap.proj i

omit [Fintype ι] [DecidableEq ι] in
/-- The reflection acts coordinatewise. -/
theorem univalenceReflect_apply (s v : ι → ℝ) (i : ι) :
    univalenceReflect s v i = s i * v i := by
  simp [univalenceReflect]

omit [Fintype ι] [DecidableEq ι] in
/-- A sign reflection is an involution. -/
theorem univalenceReflect_reflect {s : ι → ℝ} (hs : ∀ i, s i * s i = 1) (v : ι → ℝ) :
    univalenceReflect s (univalenceReflect s v) = v := by
  funext i
  rw [univalenceReflect_apply, univalenceReflect_apply, ← mul_assoc, hs, one_mul]

/-- Reflecting coordinates preserves the P-matrix property: `D A D` with `D = diag(s)`,
`sᵢ = ±1`, has the same principal minors as `A`. -/
theorem univalenceIsPMatrix_reflect {A : Matrix ι ι ℝ} (hA : univalenceIsPMatrix A)
    {s : ι → ℝ} (hs : ∀ i, s i * s i = 1) :
    univalenceIsPMatrix (Matrix.of fun i j => s i * A i j * s j) := by
  intro S
  have hM : univalenceMask (Matrix.of fun i j => s i * A i j * s j) S =
      diagonal s * univalenceMask A S * diagonal s := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simp only [univalenceMask, of_apply]
    split_ifs with h1 h2
    · ring
    · subst h2
      rw [mul_one, hs]
    · simp
  have hprod : (∏ i, s i) * (∏ i, s i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [hs]
  rw [hM, det_mul, det_mul, det_diagonal]
  have := hA S
  nlinarith

/-- **Gale–Nikaido univalence theorem** (Gale and Nikaido 1965, Theorem 4). Let
`R = ∏ᵢ Iᵢ` be a rectangle (each `Iᵢ` an interval of any kind) and let `F : ℝⁿ → ℝⁿ` be
differentiable at every point of `R` with a Jacobian that is a P-matrix there. Then `F` is
injective on `R`. -/
theorem univalence_galeNikaido {I : ι → Set ℝ} (hI : ∀ i, (I i).OrdConnected)
    {F : (ι → ℝ) → ι → ℝ} {F' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hF : ∀ x ∈ Set.univ.pi I, HasFDerivAt F (F' x) x)
    (hP : ∀ x ∈ Set.univ.pi I, univalenceIsPMatrix (univalenceJacobian (F' x))) :
    Set.InjOn F (Set.univ.pi I) := by
  intro x hx y hy hxy
  set s : ι → ℝ := fun i => if x i ≤ y i then 1 else -1 with hsdef
  have hs : ∀ i, s i * s i = 1 := fun i => by
    simp only [hsdef]
    split_ifs <;> norm_num
  set φ := univalenceReflect s with hφ
  set R' : Set (ι → ℝ) := {u | φ u ∈ Set.univ.pi I} with hR'
  have hR'conv : ∀ u v z, u ∈ R' → v ∈ R' → u ≤ z → z ≤ v → z ∈ R' := by
    intro u v z hu hv huz hzv
    simp only [hR', Set.mem_ofPred_eq, Set.mem_univ_pi] at hu hv ⊢
    intro i
    refine (hI i).uIcc_subset (hu i) (hv i) ?_
    rw [Set.mem_uIcc, hφ, univalenceReflect_apply, univalenceReflect_apply,
      univalenceReflect_apply]
    by_cases hxy' : x i ≤ y i
    · left
      simp only [hsdef, hxy', ↓reduceIte, one_mul]
      exact ⟨huz i, hzv i⟩
    · right
      simp only [hsdef, hxy', ↓reduceIte]
      constructor <;> nlinarith [huz i, hzv i]
  set G : (ι → ℝ) → ι → ℝ := fun u => φ (F (φ u)) with hG
  set G' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun u => φ.comp ((F' (φ u)).comp φ) with hG'
  have hGd : ∀ u ∈ R', HasFDerivAt G (G' u) u := fun u hu =>
    φ.hasFDerivAt.comp u ((hF (φ u) hu).comp u φ.hasFDerivAt)
  have hGP : ∀ u ∈ R', univalenceIsPMatrix (univalenceJacobian (G' u)) := by
    intro u hu
    have hJ : univalenceJacobian (G' u) =
        Matrix.of fun i j => s i * univalenceJacobian (F' (φ u)) i j * s j := by
      ext i j
      have hsingle : φ (Pi.single j 1) = s j • Pi.single j 1 := by
        funext k
        rw [hφ, univalenceReflect_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk]
      simp only [univalenceJacobian, of_apply, hG', ContinuousLinearMap.coe_comp,
        Function.comp_apply]
      rw [hsingle, map_smul]
      change univalenceReflect s _ i = _
      rw [univalenceReflect_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hJ]
    exact univalenceIsPMatrix_reflect (hP _ hu) hs
  have hxR : φ x ∈ R' := by
    simp only [hR', Set.mem_ofPred_eq, hφ, univalenceReflect_reflect hs]
    exact hx
  have hyR : φ y ∈ R' := by
    simp only [hR', Set.mem_ofPred_eq, hφ, univalenceReflect_reflect hs]
    exact hy
  have hle : φ x ≤ φ y := by
    intro i
    rw [hφ, univalenceReflect_apply, univalenceReflect_apply]
    by_cases hxy' : x i ≤ y i
    · simp only [hsdef, hxy', ↓reduceIte, one_mul]
    · simp only [hsdef, hxy', ↓reduceIte]
      linarith [not_le.1 hxy']
  have hGeq : G (φ y) = G (φ x) := by
    simp only [hG, hφ, univalenceReflect_reflect hs]
    rw [hxy]
  have := univalence_block hR'conv hGd hGP Finset.univ (φ x) (φ y) hxR hyR hle
    (fun i hi => absurd (Finset.mem_univ i) hi) (fun i _ => le_of_eq (congrFun hGeq i))
  have := congrArg φ this
  simp only [hφ, univalenceReflect_reflect hs] at this
  exact this.symm

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equilibrium conditions and the GDP function with N goods and M factors

Feenstra, *Advanced International Trade*, Chapter 3, pp. 65–67. Goods `i : Fin N` are produced
from factors `j : Fin M` by production functions `fᵢ`; factor demands per unit of output are
`aᵢⱼ(w)`.

* (3.1) `gdpZeroProfit`, (3.2) `gdpFullEmployment` and its matrix form `equation_3_2`.
* (3.3) the GDP function `gdpFunction` (maximal value of output given the endowments), and
  `equation_3_3`: at a factor-market equilibrium (MWG's `IsFactorEqm`) GDP equals the value of
  equilibrium output.
* (3.4a) `equation_3_4a`: `∂G/∂pᵢ = yᵢ` wherever `G(·, V)` is differentiable.
* (3.4b) `equation_3_4b`: `∂G/∂Vⱼ = wⱼ` wherever `G(p, ·)` is differentiable (from MWG's
  supergradient property `factorEqm_supergradient`).
* (3.4c) `equation_3_4c`: the reciprocity relations `∂wⱼ/∂pᵢ = ∂yᵢ/∂Vⱼ` for a `C²` GDP function.
* Non-vacuity: `gdp_oneGood_instance` (one good produced one-for-one from one factor) satisfies
  the hypotheses of (3.4a) and (3.4b).
-/

namespace Feenstra.ManyGoodsFactors

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology Matrix

variable {N M : ℕ}

/-- Feenstra (3.1), p. 65: the zero-profit conditions `pᵢ = cᵢ(w)` for every good. -/
def gdpZeroProfit (c : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  ∀ i, p i = c i w

/-- Feenstra (3.2), p. 65: full employment, `∑ᵢ aᵢⱼ yᵢ = Vⱼ` for every factor `j`. -/
def gdpFullEmployment (a : Fin N → Fin M → ℝ) (y : Fin N → ℝ) (V : Fin M → ℝ) : Prop :=
  ∀ j, ∑ i, a i j * y i = V j

/-- Feenstra (3.2′), p. 66: with `A = [a₁(w), …, a_N(w)]` the `M × N` matrix whose columns are
the industries, full employment reads `AY = V`. -/
theorem equation_3_2 (a : Fin N → Fin M → ℝ) (y : Fin N → ℝ) (V : Fin M → ℝ) :
    gdpFullEmployment a y V ↔ (Matrix.of fun j i => a i j) *ᵥ y = V := by
  constructor
  · intro h
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact h j
  · intro h j
    have := congrFun h j
    simpa [Matrix.mulVec, dotProduct] using this

/-- The values of output `∑ᵢ pᵢ fᵢ(vᵢ)` over allocations `vᵢ ≥ 0` with `∑ᵢ vᵢ = V`. -/
def gdpRevenueSet (f : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ) (V : Fin M → ℝ) : Set ℝ :=
  {r | ∃ v : Fin N → Fin M → ℝ, (∀ i, v i ∈ nonnegOrthant M) ∧ ∑ i, v i = V ∧
    r = ∑ i, p i * f i (v i)}

/-- Feenstra (3.3), p. 66: the GDP function `G(p, V) = max {∑ᵢ pᵢ fᵢ(vᵢ) : vᵢ ≥ 0, ∑ᵢ vᵢ = V}`
(the constraint written with equality, as in the text). -/
noncomputable def gdpFunction (f : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ) (V : Fin M → ℝ) :
    ℝ :=
  sSup (gdpRevenueSet f p V)

/-- At a factor-market equilibrium the value of equilibrium output is the largest element of
the revenue set (MWG's `factorEqm_revenue_max`). -/
theorem gdp_isGreatest {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ} {V w : Fin M → ℝ}
    {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z) :
    IsGreatest (gdpRevenueSet f p V) (∑ i, p i * f i (z i)) := by
  refine ⟨⟨z, fun i => (h.2.1 i).1, h.2.2, rfl⟩, ?_⟩
  rintro r ⟨v, hv, hsum, rfl⟩
  exact factorEqm_revenue_max h hv hsum

/-- Feenstra (3.3), p. 66: at a factor-market equilibrium `(w, z)` GDP is the value of the
equilibrium outputs, `G(p, V) = ∑ᵢ pᵢ fᵢ(zᵢ)`. -/
theorem equation_3_3 {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ} {V w : Fin M → ℝ}
    {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z) :
    gdpFunction f p V = ∑ i, p i * f i (z i) :=
  (gdp_isGreatest h).csSup_eq

/-- Fermat's rule for a supporting hyperplane: if `φ ≥ φ(x₀) + ℓ(x - x₀)` near `x₀` and `φ` is
differentiable at `x₀`, then `φ'(x₀) = ℓ`. -/
theorem gdp_fderiv_eq_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' ℓ : E →L[ℝ] ℝ} {x₀ : E} (hφ : HasFDerivAt φ φ' x₀)
    (hsupp : ∀ᶠ x in 𝓝 x₀, φ x₀ + ℓ (x - x₀) ≤ φ x) : φ' = ℓ := by
  have hmin : IsLocalMin (fun x => φ x - ℓ x) x₀ := by
    filter_upwards [hsupp] with x hx
    rw [map_sub] at hx
    linarith
  have := hmin.hasFDerivAt_eq_zero (hφ.sub ℓ.hasFDerivAt)
  exact sub_eq_zero.1 this

/-- The linear functional `x ↦ ∑ₖ cₖ xₖ` on `Fin n → ℝ`. -/
noncomputable def gdpLinear {n : ℕ} (c : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k, c k • ContinuousLinearMap.proj k

theorem gdpLinear_apply {n : ℕ} (c x : Fin n → ℝ) : gdpLinear c x = ∑ k, c k * x k := by
  simp [gdpLinear]

theorem gdpLinear_single {n : ℕ} (c : Fin n → ℝ) (k : Fin n) :
    gdpLinear c (Pi.single k 1) = c k := by
  rw [gdpLinear_apply]
  simp [Pi.single_apply]

/-- Feenstra (3.4a), p. 66: **`∂G/∂pᵢ = yᵢ`**. Let `(w, z)` be a factor-market equilibrium at
prices `p`, let equilibria exist at all prices near `p` (so that GDP is finite there), and let
`G(·, V)` be differentiable at `p`. Then the derivative of GDP in `pᵢ` is the equilibrium output
`yᵢ = fᵢ(zᵢ)`. -/
theorem equation_3_4a {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ} {V w : Fin M → ℝ}
    {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z)
    (hnear : ∀ᶠ p' in 𝓝 p, ∃ w' z', IsFactorEqm f p' V w' z')
    {G' : (Fin N → ℝ) →L[ℝ] ℝ} (hG : HasFDerivAt (fun p' => gdpFunction f p' V) G' p)
    (i : Fin N) : G' (Pi.single i 1) = f i (z i) := by
  have hsupp : ∀ᶠ p' in 𝓝 p, gdpFunction f p V + gdpLinear (fun k => f k (z k)) (p' - p) ≤
      gdpFunction f p' V := by
    filter_upwards [hnear] with p' ⟨w', z', h'⟩
    rw [equation_3_3 h, gdpLinear_apply]
    have hmem : ∑ k, p' k * f k (z k) ∈ gdpRevenueSet f p' V :=
      ⟨z, fun k => (h.2.1 k).1, h.2.2, rfl⟩
    have hle := le_csSup (gdp_isGreatest h').bddAbove hmem
    have : ∑ k, p k * f k (z k) + ∑ k, f k (z k) * (p' - p) k = ∑ k, p' k * f k (z k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [this]
    exact hle
  rw [gdp_fderiv_eq_of_support hG hsupp, gdpLinear_single]

/-- Feenstra (3.4b), p. 66: **`∂G/∂Vⱼ = wⱼ`**. Let `(w, z)` be a factor-market equilibrium at
prices `p` and endowments `V ≫ 0`, and let `G(p, ·)` be differentiable at `V`. Then the
derivative of GDP in `Vⱼ` is the equilibrium factor price `wⱼ`. (There must be at least one good,
`NeZero N`, so that every endowment can be allocated.) -/
theorem equation_3_4b [NeZero N] {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ}
    {V w : Fin M → ℝ} {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z) (hV : ∀ k, 0 < V k)
    {G' : (Fin M → ℝ) →L[ℝ] ℝ} (hG : HasFDerivAt (fun V' => gdpFunction f p V') G' V)
    (j : Fin M) : G' (Pi.single j 1) = w j := by
  have hpos : ∀ᶠ V' in 𝓝 V, ∀ k, 0 < V' k :=
    eventually_all.2 fun k => (continuous_apply k).continuousAt.eventually (lt_mem_nhds (hV k))
  have hsupp : ∀ᶠ V' in 𝓝 V, -gdpFunction f p V + gdpLinear (-w) (V' - V) ≤
      -gdpFunction f p V' := by
    filter_upwards [hpos] with V' hV'
    have hne : (gdpRevenueSet f p V').Nonempty := by
      refine ⟨_, fun i => if i = 0 then V' else 0, fun i k => ?_, ?_, rfl⟩
      · by_cases hi : i = 0 <;> simp [hi, (hV' k).le]
      · simp
    have hle : gdpFunction f p V' ≤ gdpFunction f p V + w ⬝ᵥ (V' - V) := by
      refine csSup_le hne ?_
      rintro r ⟨v, hv, hsum, rfl⟩
      have := factorEqm_supergradient h hv
      rw [hsum, equation_3_3 h] at *
      rw [dotProduct_sub]
      linarith
    rw [gdpLinear_apply]
    have : ∑ k, (-w) k * (V' - V) k = -(w ⬝ᵥ (V' - V)) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    rw [this]
    linarith
  have := gdp_fderiv_eq_of_support hG.neg hsupp
  have h2 := congrArg (fun L : (Fin M → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) this
  simp only [gdpLinear_single, Pi.neg_apply] at h2
  have h3 : (-G') (Pi.single j 1) = -G' (Pi.single j 1) := rfl
  linarith

/-- Outputs implied by a GDP function `G(p, V)` on price–endowment space:
`yᵢ(p, V) = ∂G/∂pᵢ`. -/
noncomputable def gdpOutput (G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ) (i : Fin N)
    (x : (Fin N → ℝ) × (Fin M → ℝ)) : ℝ :=
  fderiv ℝ G x (Pi.single i 1, 0)

/-- Factor prices implied by a GDP function: `wⱼ(p, V) = ∂G/∂Vⱼ`. -/
noncomputable def gdpFactorPrice (G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ) (j : Fin M)
    (x : (Fin N → ℝ) × (Fin M → ℝ)) : ℝ :=
  fderiv ℝ G x (0, Pi.single j 1)

/-- The derivative of `x ↦ G'(x) v` is the second derivative applied to `v` second. -/
theorem gdp_fderiv_apply_const {G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ}
    {x : (Fin N → ℝ) × (Fin M → ℝ)} (hG : ContDiffAt ℝ 2 G x)
    (u v : (Fin N → ℝ) × (Fin M → ℝ)) :
    fderiv ℝ (fun x' => fderiv ℝ G x' v) x u = fderiv ℝ (fderiv ℝ G) x u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- Feenstra (3.4c), p. 66: the **reciprocity relations** (Samuelson 1953–54). For a GDP function
that is `C²` at `(p, V)`, `∂wⱼ/∂pᵢ = ∂²G/∂pᵢ∂Vⱼ = ∂yᵢ/∂Vⱼ`: the Stolper–Samuelson derivatives
equal the Rybczynski derivatives (Young's theorem). -/
theorem equation_3_4c {G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ} {x : (Fin N → ℝ) × (Fin M → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) (i : Fin N) (j : Fin M) :
    fderiv ℝ (gdpFactorPrice G j) x (Pi.single i 1, 0) =
      fderiv ℝ (gdpOutput G i) x (0, Pi.single j 1) := by
  have hsymm : IsSymmSndFDerivAt ℝ G x :=
    hG.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  unfold gdpFactorPrice gdpOutput
  rw [gdp_fderiv_apply_const hG, gdp_fderiv_apply_const hG]
  exact hsymm _ _

/-- A one-good, one-factor economy producing `y = v` (the good is the factor). -/
def gdpOneGood : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ v => v 0

/-- In the one-good economy, every price `p ≫ 0` and endowment `V ≥ 0` have the factor-market
equilibrium `w = p`, `z = V`. -/
theorem gdpOneGood_eqm {p : Fin 1 → ℝ} (hp : 0 < p 0) {V : Fin 1 → ℝ} (hV : 0 ≤ V 0) :
    IsFactorEqm gdpOneGood p V (fun _ => p 0) (fun _ => V) := by
  refine ⟨fun l => by fin_cases l; exact hp, fun j => ⟨fun l => by fin_cases l; exact hV,
    fun z' _ => ?_⟩, by simp⟩
  fin_cases j
  simp [gdpOneGood, dotProduct]

/-- In the one-good economy GDP is `G(p, V) = p V` for `V ≥ 0`. -/
theorem gdpOneGood_gdp (p : Fin 1 → ℝ) {V : Fin 1 → ℝ} (hV : 0 ≤ V 0) :
    gdpFunction gdpOneGood p V = p 0 * V 0 := by
  have : gdpRevenueSet gdpOneGood p V = {p 0 * V 0} := by
    ext r
    simp only [gdpRevenueSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, -, hsum, rfl⟩
      simp only [Fin.sum_univ_one] at hsum ⊢
      simp [gdpOneGood, hsum]
    · rintro rfl
      refine ⟨fun _ => V, fun _ l => by fin_cases l; exact hV, by simp, ?_⟩
      simp [gdpOneGood]
  rw [gdpFunction, this, csSup_singleton]

/-- **Non-vacuity of (3.4a) and (3.4b).** In the one-good economy at `p = 1`, `V = 1`: there is
an equilibrium, equilibria exist at all nearby prices, and `G` is differentiable in `p` and in
`V`, so `equation_3_4a` and `equation_3_4b` apply (giving `∂G/∂p = 1 = y` and
`∂G/∂V = 1 = w`). -/
theorem gdp_oneGood_instance :
    IsFactorEqm gdpOneGood (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => fun _ => 1) ∧
    (∀ᶠ p' in 𝓝 (fun _ => (1 : ℝ)), ∃ w' z',
      IsFactorEqm gdpOneGood p' (fun _ => 1) w' z') ∧
    HasFDerivAt (fun p' => gdpFunction gdpOneGood p' (fun _ => 1))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (fun _ => (1 : ℝ)) ∧
    HasFDerivAt (fun V' => gdpFunction gdpOneGood (fun _ => 1) V')
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (fun _ => (1 : ℝ)) := by
  refine ⟨gdpOneGood_eqm one_pos zero_le_one, ?_, ?_, ?_⟩
  · have : ∀ᶠ p' in 𝓝 (fun _ => (1 : ℝ)), 0 < p' (0 : Fin 1) :=
      (continuous_apply 0).continuousAt.eventually (lt_mem_nhds one_pos)
    filter_upwards [this] with p' hp'
    exact ⟨_, _, gdpOneGood_eqm hp' zero_le_one⟩
  · have : (fun p' => gdpFunction gdpOneGood p' (fun _ => 1)) =
        fun p' : Fin 1 → ℝ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 p' := by
      funext p'
      rw [gdpOneGood_gdp p' zero_le_one]
      simp
    rw [this]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  · have hpos : ∀ᶠ V' in 𝓝 (fun _ => (1 : ℝ)), 0 ≤ V' (0 : Fin 1) :=
      (continuous_apply 0).continuousAt.eventually (le_mem_nhds one_pos)
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with V' hV'
    rw [gdpOneGood_gdp _ hV']
    simp

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The same number of goods and factors

Feenstra, *Advanced International Trade*, Chapter 3, pp. 67–69 ("Same Number of Goods and
Factors"). Unit-cost functions `cᵢ(w)`, `i = 1, …, N`, of `N` factor prices, with
`aᵢⱼ(w) = ∂cᵢ/∂wⱼ`.

* Factor intensity reversal: proportional factor-requirement columns make `A` singular
  (`factorIntensityReversal_det_zero`), and proportionality in just two factors already makes a
  `2 × 2` principal minor vanish, violating (3.5)/(3.6) (`factorIntensityReversal_minor_zero`).
* (3.5)/(3.6) for `N = 2`: the P-matrix condition is `a₁₁ > 0`, `a₂₂ > 0`, `det A > 0`
  (`univalenceIsPMatrix_fin_two_iff`).
* **Lemma (Samuelson 1953–54; Nikaido 1972), factor price insensitivity**, p. 68:
  `factorPriceInsensitivity` (via the Gale–Nikaido theorem `univalence_galeNikaido`): if the
  Jacobian of `c` is a P-matrix at every `w ≫ 0`, the zero-profit equations (3.1) have at most one
  solution `w ≫ 0`. The printed lemma also asserts existence for every `p ≫ 0`; that is false
  (`factorPriceInsensitivity_printed_false`, a Leontief technology satisfying (3.5) and (3.6)).
* Euler's theorem for a unit-cost function (`gdp_euler`) and (3.7): GDP is `∑ⱼ wⱼ Vⱼ`
  (`equation_3_7`), with `∂²G/∂V∂V = 0` when `w` depends on `p` only
  (`equation_3_7_secondDeriv`).
* The `N × N` factor price equalization theorem (`factorPriceEqualization_square`) and the FPE
  hyper-parallelogram (`fpeSet_eq_image_box`).
* (3.10): `Y = A⁻¹ V` (`equation_3_10`).
-/

namespace Feenstra.ManyGoodsFactors

open Matrix Finset Filter Topology

/-- Feenstra, p. 67: a **factor intensity reversal** — at some factor prices the factor
requirements of two industries are proportional, `aₖ = λ aᵢ` — makes the matrix `A` singular. -/
theorem factorIntensityReversal_det_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {i k : Fin N}
    (hik : i ≠ k) (lam : ℝ) (hprop : ∀ j, A j k = lam * A j i) : A.det = 0 := by
  have hcol : A.updateCol k (lam • fun j => A j i) = A := by
    ext j l
    by_cases hl : l = k
    · subst hl
      simp [hprop]
    · simp [updateCol_ne hl]
  rw [← hcol, det_updateCol_smul]
  have : (A.updateCol k fun j => A j i).det = 0 := by
    apply det_zero_of_column_eq hik
    intro j
    simp [updateCol_ne hik]
  rw [this, mul_zero]

/-- Feenstra, p. 67: a factor intensity reversal in just two factors. If the requirements of
factors `1, 2` in industries `1, 2` are proportional, the `2 × 2` minor of (3.5)/(3.6) vanishes, so
the strict condition (3.6) fails even if `A` itself is nonsingular. -/
theorem factorIntensityReversal_minor_zero (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) (h₁ : a₂₁ = lam * a₁₁)
    (h₂ : a₂₂ = lam * a₁₂) : (!![a₁₁, a₂₁; a₁₂, a₂₂] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  rw [det_fin_two_of, h₁, h₂]
  ring

/-- Feenstra (3.5)/(3.6), p. 68, for `N = 2`: a `2 × 2` matrix is a P-matrix if and only if its
diagonal entries and its determinant are positive. -/
theorem univalenceIsPMatrix_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    univalenceIsPMatrix A ↔ 0 < A 0 0 ∧ 0 < A 1 1 ∧ 0 < A.det := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h {0}
      rw [det_fin_two] at this
      simpa [univalenceMask] using this
    · have := h {1}
      rw [det_fin_two] at this
      simpa [univalenceMask] using this
    · have := h Finset.univ
      rw [det_fin_two] at this ⊢
      simpa [univalenceMask] using this
  · rintro ⟨h0, h1, hd⟩ S
    rw [det_fin_two] at hd ⊢
    simp only [univalenceMask, of_apply]
    by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
      simp [h0S, h1S, h0, h1, hd]

/-- **Lemma (Samuelson 1953–54; Nikaido 1972): factor price insensitivity**, Feenstra p. 68, in
the Gale–Nikaido form. Let `N = M` and let the unit-cost map `c = (c₁, …, c_N)` be differentiable
at every `w ≫ 0` with Jacobian `A(w) = [∂cᵢ/∂wⱼ]` a P-matrix (all principal minors positive).
Then for any prices `p` the zero-profit conditions (3.1) `p = c(w)` have at most one solution
`w ≫ 0`, so factor prices are a function `w(p)` of goods prices alone. -/
theorem factorPriceInsensitivity {N : ℕ} {c : (Fin N → ℝ) → Fin N → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hc : ∀ w, (∀ j, 0 < w j) → HasFDerivAt c (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p w w' : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (hzp : gdpZeroProfit (fun i w => c w i) p w) (hzp' : gdpZeroProfit (fun i w => c w i) p w') :
    w = w' := by
  have hinj := univalence_galeNikaido (I := fun _ => Set.Ioi (0 : ℝ))
    (fun _ => Set.ordConnected_Ioi) (F := c) (F' := c')
    (fun x hx => hc x fun j => hx j (Set.mem_univ j))
    (fun x hx => hP x fun j => hx j (Set.mem_univ j))
  refine hinj (fun j _ => hw j) (fun j _ => hw' j) ?_
  funext i
  have h1 : p i = c w i := hzp i
  have h2 : p i = c w' i := hzp' i
  rw [← h1, ← h2]

/-- The Leontief technology `c₁(w) = w₁`, `c₂(w) = 2w₁ + w₂`: unit costs are linear with
nonnegative input coefficients (so nondecreasing, concave and homogeneous of degree one). -/
def fpiLeontief (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![w 0, 2 * w 0 + w 1]

/-- The Leontief technology's input-coefficient matrix `[aᵢⱼ] = [[1, 0], [2, 1]]` is a P-matrix and
its leading principal minors are both `1`, so (3.5) holds and (3.6) holds with `b = B = 1`. -/
theorem fpiLeontief_conditions :
    univalenceIsPMatrix (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
      (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      ∀ w, fpiLeontief w = (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by
  refine ⟨(univalenceIsPMatrix_fin_two_iff _).2 ⟨by simp, by simp, by simp [det_fin_two]⟩,
    by simp, by simp [det_fin_two], fun w => ?_⟩
  funext i
  fin_cases i <;> simp [fpiLeontief, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Correction to the Lemma (Samuelson; Nikaido)**, p. 68: the printed lemma says that under
(3.6) the equations (3.1) have a unique solution `w ≫ 0` for *all* `p ≫ 0`. Existence fails: for the
Leontief technology `fpiLeontief` (which satisfies (3.5), (3.6) and the P-matrix condition) the
prices `p = (1, 1)` are not the unit costs of any `w ≫ 0` (they would need `w₂ = -1`). Only
uniqueness (`factorPriceInsensitivity`) holds in general. -/
theorem factorPriceInsensitivity_printed_false :
    ¬ ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) → ∃ w : Fin 2 → ℝ, (∀ j, 0 < w j) ∧
      gdpZeroProfit (fun i w => fpiLeontief w i) p w := by
  intro h
  obtain ⟨w, hw, hzp⟩ := h (fun _ => 1) fun _ => one_pos
  have h0 := hzp 0
  have h1 := hzp 1
  simp [fpiLeontief] at h0 h1
  linarith [hw 1]

/-- The derivative `w ↦ A w` of the Leontief unit costs `fpiLeontief`. -/
noncomputable def fpiLeontiefDeriv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ))

/-- **Non-vacuity of the factor price insensitivity lemma.** For the Leontief technology
`fpiLeontief`, with constant derivative `w ↦ A w`, the hypotheses of `factorPriceInsensitivity`
hold: `c` is differentiable everywhere and its Jacobian is the P-matrix `A = [[1, 0], [2, 1]]`. -/
theorem factorPriceInsensitivity_instance :
    (∀ w : Fin 2 → ℝ, (∀ j, 0 < w j) → HasFDerivAt fpiLeontief fpiLeontiefDeriv w) ∧
    ∀ w : Fin 2 → ℝ, (∀ j, 0 < w j) →
      univalenceIsPMatrix (univalenceJacobian fpiLeontiefDeriv) := by
  obtain ⟨hP, -, -, hc⟩ := fpiLeontief_conditions
  refine ⟨fun w _ => ?_, fun w _ => ?_⟩
  · have : fpiLeontief = fpiLeontiefDeriv := by
      funext v
      rw [hc v]
      simp [fpiLeontiefDeriv]
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt _
  · have hJ : univalenceJacobian fpiLeontiefDeriv = !![1, 0; 2, 1] := by
      ext i j
      simp [univalenceJacobian, fpiLeontiefDeriv]
    rw [hJ]
    exact hP

/-- **Euler's theorem for a unit-cost function** (used for (3.7) and (3.8)): if `c` is homogeneous
of degree one and differentiable at `w` with gradient `a`, then `c(w) = ∑ⱼ aⱼ wⱼ`. -/
theorem gdp_euler {M : ℕ} {c : (Fin M → ℝ) → ℝ} {a w : Fin M → ℝ}
    (hhd : ∀ t : ℝ, 0 < t → c (t • w) = t * c w) (hc : HasFDerivAt c (gdpLinear a) w) :
    c w = ∑ j, a j * w j := by
  have hline : HasDerivAt (fun t : ℝ => t • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have hc1 : HasFDerivAt c (gdpLinear a) ((1 : ℝ) • w) := by simpa using hc
  have h1 : HasDerivAt (fun t : ℝ => c (t • w)) (gdpLinear a w) 1 :=
    hc1.comp_hasDerivAt (1 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => c (t • w)) (c w) 1 := by
    have h3 : HasDerivAt (fun t : ℝ => t * c w) (c w) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (c w)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact hhd t ht
  rw [h2.unique h1, gdpLinear_apply]

/-- Feenstra (3.7), p. 68: GDP is the sum of factor payments. If prices equal unit costs in Euler
form `pᵢ = ∑ⱼ aᵢⱼ wⱼ` (zero profits with constant returns, `gdp_euler`) and full employment
(3.2) holds, then `∑ᵢ pᵢ yᵢ = ∑ⱼ wⱼ Vⱼ`. -/
theorem equation_3_7 {N M : ℕ} {a : Fin N → Fin M → ℝ} {p y : Fin N → ℝ} {w V : Fin M → ℝ}
    (hzp : ∀ i, p i = ∑ j, a i j * w j) (hfe : gdpFullEmployment a y V) :
    ∑ i, p i * y i = ∑ j, w j * V j := by
  simp_rw [hzp, ← hfe _, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Feenstra (3.7), p. 68: when factor prices depend on goods prices only, `G(p, V) =
∑ⱼ wⱼ(p) Vⱼ` is linear in `V`, so `∂²G/∂Vⱼ∂Vᵢ = 0`: no diminishing returns to accumulating a
factor in the economy as a whole. -/
theorem equation_3_7_secondDeriv {M : ℕ} (w V : Fin M → ℝ) :
    fderiv ℝ (fderiv ℝ fun V' => gdpLinear w V') V = 0 := by
  have : fderiv ℝ (fun V' => gdpLinear w V') = fun _ => gdpLinear w := by
    funext V'
    exact (gdpLinear w).fderiv
  rw [this]
  exact fderiv_const_apply _

/-- Feenstra, p. 68: the **`N × N` factor price equalization theorem**. Two countries with the
same technology (unit costs `c` satisfying the hypotheses of `factorPriceInsensitivity`) facing
the same free-trade prices `p` and both producing every good (so `p = c(w) = c(w*)`) have the
same factor prices. -/
theorem factorPriceEqualization_square {N : ℕ} {c : (Fin N → ℝ) → Fin N → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hc : ∀ w, (∀ j, 0 < w j) → HasFDerivAt c (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p w wstar : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hwstar : ∀ j, 0 < wstar j)
    (hhome : ∀ i, p i = c w i) (hforeign : ∀ i, p i = c wstar i) : w = wstar :=
  factorPriceInsensitivity hc hP hw hwstar hhome hforeign

/-- Feenstra, p. 69: the **FPE set is a hyper-parallelogram**. At the equalized factor prices let
`A` (nonsingular) be the matrix of factor requirements and `Yʷ = A⁻¹Vʷ` world output. The home
endowments `V` with which both countries produce every good (`AY = V`, `AY* = Vʷ - V`,
`Y, Y* ≫ 0`) are exactly the image under `A` of the box `0 ≪ Y ≪ Yʷ`. -/
theorem fpeSet_eq_image_box {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (Yw : Fin N → ℝ) :
    {V : Fin N → ℝ | ∃ Y Ystar : Fin N → ℝ, (∀ i, 0 < Y i) ∧ (∀ i, 0 < Ystar i) ∧
        A *ᵥ Y = V ∧ A *ᵥ Ystar = A *ᵥ Yw - V} =
      (A *ᵥ ·) '' {Y | ∀ i, 0 < Y i ∧ Y i < Yw i} := by
  ext V
  constructor
  · rintro ⟨Y, Ystar, hY, hYs, rfl, hfor⟩
    have hinj : Function.Injective (A *ᵥ ·) := mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det A).2 hA)
    have hYs' : Ystar = Yw - Y := hinj (by simpa [mulVec_sub] using hfor)
    refine ⟨Y, fun i => ⟨hY i, ?_⟩, rfl⟩
    have := hYs i
    rw [hYs', Pi.sub_apply] at this
    linarith
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, Yw - Y, fun i => (hY i).1, fun i => by simp [(hY i).2], rfl, by rw [mulVec_sub]⟩

/-- Feenstra (3.10), p. 70: inverting full employment (3.2) with `A` nonsingular gives the linear
relation `Y = A⁻¹V` between outputs and endowments estimated by Harrigan (1995). -/
theorem equation_3_10 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    {Y V : Fin N → ℝ} (h : A *ᵥ Y = V) : Y = A⁻¹ *ᵥ V := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Weak Stolper–Samuelson, weak Rybczynski and the Jones–Scheinkman theorem

Feenstra, *Advanced International Trade*, Chapter 3, pp. 69–70.

* (3.8) the Jones algebra `p̂ᵢ = ∑ⱼ θᵢⱼ ŵⱼ` with cost shares `θᵢⱼ = wⱼ aᵢⱼ / cᵢ`
  (`equation_3_8`), the shares summing to one (`jonesTheta_sum_one`).
* Weak Stolper–Samuelson: a rise in one price, others fixed, raises some factor price at least
  in proportion and lowers (weakly) another (`weakStolperSamuelson`); strictly when the cost
  shares are positive (`weakStolperSamuelson_strict`, Ethier's condition of fn 3).
* (3.9a,b) the Rybczynski derivatives exist and are unique when `A` is nonsingular
  (`equation_3_9`). Weak Rybczynski: some output rises and some output falls
  (`weakRybczynski`), under `aᵢⱼ > 0` and at least two factors; without positivity the claim fails
  (`weakRybczynski_printed_false`).
* **Theorem (Jones and Scheinkman 1977)**: every factor has a "natural enemy"
  (`jonesScheinkman`), via reciprocity (3.4c), with an instance of its hypotheses
  (`jonesScheinkman_instance`, a bilinear GDP function); the real return falls in terms of
  every good (`jonesScheinkman_realReturn`).
* "No natural friend": a `3 × 3` Leontief economy with positive cost shares in which raising any
  single price lowers the real return of factor 3 in terms of that good
  (`jonesScheinkman_noNaturalFriend`), while factor 3 does have an enemy.
-/

namespace Feenstra.ManyGoodsFactors

open Matrix Finset Filter Topology

variable {N M : ℕ}

/-- Feenstra, p. 69: the cost share `θᵢⱼ = wⱼ aᵢⱼ / cᵢ` of factor `j` in industry `i`. -/
noncomputable def jonesTheta (a : Fin N → Fin M → ℝ) (c : Fin N → ℝ) (w : Fin M → ℝ)
    (i : Fin N) (j : Fin M) : ℝ :=
  w j * a i j / c i

/-- With constant returns, unit cost is `cᵢ = ∑ⱼ aᵢⱼ wⱼ` (`gdp_euler`), so the cost shares in each
industry sum to one. -/
theorem jonesTheta_sum_one {a : Fin N → Fin M → ℝ} {c : Fin N → ℝ} {w : Fin M → ℝ} {i : Fin N}
    (hc : c i = ∑ j, a i j * w j) (hpos : c i ≠ 0) : ∑ j, jonesTheta a c w i j = 1 := by
  simp only [jonesTheta, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hpos, hc]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Feenstra (3.8), p. 69, the **Jones algebra**. Let factor prices move along a path `w(t)`
with derivative `w'` and let industry `i`'s unit cost have gradient `aᵢ` (Shephard's lemma) at
`w(t)`. Then the price `pᵢ(t) = cᵢ(w(t))` has proportional rate of change
`p̂ᵢ = ∑ⱼ θᵢⱼ ŵⱼ`, where `ŵⱼ = w'ⱼ / wⱼ`. -/
theorem equation_3_8 {c : Fin N → (Fin M → ℝ) → ℝ} {a : Fin N → Fin M → ℝ}
    {wp : ℝ → Fin M → ℝ} {w' : Fin M → ℝ} {t : ℝ} (i : Fin N)
    (hc : HasFDerivAt (c i) (gdpLinear (a i)) (wp t)) (hw : HasDerivAt wp w' t)
    (hpos : c i (wp t) ≠ 0) (hw0 : ∀ j, wp t j ≠ 0) :
    HasDerivAt (fun s => c i (wp s))
      (c i (wp t) * ∑ j, jonesTheta a (fun k => c k (wp t)) (wp t) i j * (w' j / wp t j)) t := by
  have h := hc.comp_hasDerivAt t hw
  refine h.congr_deriv ?_
  rw [gdpLinear_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [jonesTheta]
  field_simp [hw0 j, hpos]

/-- In a weighted average with nonnegative weights summing to one, some term is at least the
average. -/
theorem jonesScheinkman_exists_ge {θ x : Fin M → ℝ} (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1) :
    ∃ j, ∑ k, θ k * x k ≤ x j := by
  by_contra h
  push Not at h
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Finset.univ, 0 < θ j := by
    by_contra h'
    push Not at h'
    have : ∑ j, θ j ≤ 0 := Finset.sum_nonpos fun j _ => h' j (Finset.mem_univ j)
    linarith
  have hlt : ∑ j, θ j * x j < ∑ j, θ j * ∑ k, θ k * x k := by
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hθ0 j))
      ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h j₀) hj₀⟩
  rw [← Finset.sum_mul, hθ1, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- In a weighted average with nonnegative weights summing to one, some term is at most the
average. -/
theorem jonesScheinkman_exists_le {θ x : Fin M → ℝ} (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∑ j, θ j = 1) :
    ∃ j, x j ≤ ∑ k, θ k * x k := by
  obtain ⟨j, hj⟩ := jonesScheinkman_exists_ge (x := fun k => -x k) hθ0 hθ1
  refine ⟨j, ?_⟩
  simp only [mul_neg, Finset.sum_neg_distrib] at hj
  linarith

/-- Feenstra (3.8), p. 69, the **weak Stolper–Samuelson theorem**. Let `p̂ = θ ŵ` with cost
shares `θ ≥ 0` summing to one in each industry. If the price of good `i` rises (`p̂ᵢ > 0`) and
the price of another good `l` is fixed (`p̂ₗ = 0`), then some factor `j` has `ŵⱼ ≥ p̂ᵢ` and some
factor `k` has `ŵₖ ≤ 0` (the argument needs only that `pₗ` is fixed). -/
theorem weakStolperSamuelson {θ : Fin N → Fin M → ℝ} (hθ0 : ∀ i j, 0 ≤ θ i j)
    (hθ1 : ∀ i, ∑ j, θ i j = 1) {phat : Fin N → ℝ} {what : Fin M → ℝ}
    (h38 : ∀ i, phat i = ∑ j, θ i j * what j) {i l : Fin N}
    (hl : phat l = 0) : (∃ j, phat i ≤ what j) ∧ ∃ k, what k ≤ 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj⟩ := jonesScheinkman_exists_ge (x := what) (hθ0 i) (hθ1 i)
    exact ⟨j, (h38 i).symm ▸ hj⟩
  · obtain ⟨k, hk⟩ := jonesScheinkman_exists_le (x := what) (hθ0 l) (hθ1 l)
    exact ⟨k, by rw [← h38 l, hl] at hk; exact hk⟩

/-- Feenstra, p. 69 and fn 3: the strict weak Stolper–Samuelson theorem. With positive cost shares
in industries `i` and `l` (Ethier's assumption `aᵢⱼ > 0`), a rise in `pᵢ` with `pₗ` fixed gives a
factor whose real return rises (`ŵⱼ > p̂ᵢ`) and one whose return falls (`ŵₖ < 0`). -/
theorem weakStolperSamuelson_strict {θ : Fin N → Fin M → ℝ} (hθ1 : ∀ i, ∑ j, θ i j = 1)
    {phat : Fin N → ℝ} {what : Fin M → ℝ} (h38 : ∀ i, phat i = ∑ j, θ i j * what j)
    {i l : Fin N} (hθi : ∀ j, 0 < θ i j) (hθl : ∀ j, 0 < θ l j) (hi : 0 < phat i)
    (hl : phat l = 0) : (∃ j, phat i < what j) ∧ ∃ k, what k < 0 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have hsum : ∑ j, θ i j * (phat i - what j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ1 i, one_mul]
      rw [← h38 i, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hθi j).le (sub_nonneg.2 (h j))).1 hsum
    have heq : ∀ j, what j = phat i := fun j => by
      have := hall j (Finset.mem_univ j)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (hθi j).ne'
      · linarith
    have := h38 l
    simp only [heq, ← Finset.sum_mul, hθ1 l, one_mul, hl] at this
    linarith
  · by_contra h
    push Not at h
    have hsum : ∑ j, θ l j * what j = 0 := by rw [← h38 l, hl]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hθl j).le (h j)).1 hsum
    have heq : ∀ j, what j = 0 := fun j => by
      have := hall j (Finset.mem_univ j)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (hθl j).ne'
      · exact h0
    have := h38 i
    simp only [heq, mul_zero, Finset.sum_const_zero] at this
    linarith

/-- Feenstra (3.9a,b), p. 69: with `A = [aᵢⱼ]` nonsingular (`N = M`), the Rybczynski derivatives
`xᵢ = dyᵢ/dVₖ` are uniquely determined by `∑ᵢ xᵢ aᵢⱼ = 0` for `j ≠ k` (3.9a) and
`∑ᵢ xᵢ aᵢₖ = 1` (3.9b). -/
theorem equation_3_9 (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det) (k : Fin N) :
    ∃! x : Fin N → ℝ, ∀ j, ∑ i, x i * A i j = if j = k then 1 else 0 := by
  have hiff : ∀ x : Fin N → ℝ, (∀ j, ∑ i, x i * A i j = if j = k then 1 else 0) ↔
      x ᵥ* A = Pi.single k 1 := by
    intro x
    constructor
    · intro h
      funext j
      rw [vecMul, dotProduct, h j, Pi.single_apply]
    · intro h j
      have := congrFun h j
      rw [vecMul, dotProduct, Pi.single_apply] at this
      exact this
  refine ⟨Pi.single k 1 ᵥ* A⁻¹, (hiff _).2 ?_, fun y hy => ?_⟩
  · rw [vecMul_vecMul, nonsing_inv_mul A hA, vecMul_one]
  · rw [← (hiff y).1 hy, vecMul_vecMul, mul_nonsing_inv A hA, vecMul_one]

/-- Feenstra, pp. 69–70, the **weak Rybczynski theorem**. Let `x` be the Rybczynski derivatives
`dyᵢ/dVₖ` for factor `k`, solving (3.9a,b), with all `aᵢⱼ > 0` and at least one other factor
`j ≠ k`. Then some output rises (`xᵢ > 0`) and some output falls (`xᵢ' < 0`). -/
theorem weakRybczynski {a : Fin N → Fin M → ℝ} (ha : ∀ i j, 0 < a i j) {k : Fin M}
    (hk : ∃ j, j ≠ k) {x : Fin N → ℝ}
    (hx : ∀ j, ∑ i, x i * a i j = if j = k then 1 else 0) :
    (∃ i, 0 < x i) ∧ ∃ i, x i < 0 := by
  have hpos : ∃ i, 0 < x i := by
    by_contra h
    push Not at h
    have : ∑ i, x i * a i k = 1 := by simpa using hx k
    have : ∑ i, x i * a i k ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (ha i k).le
    linarith
  refine ⟨hpos, ?_⟩
  obtain ⟨j, hj⟩ := hk
  obtain ⟨i₀, hi₀⟩ := hpos
  by_contra h
  push Not at h
  have h0 : ∑ i, x i * a i j = 0 := by simpa [hj] using hx j
  have : 0 < ∑ i, x i * a i j :=
    Finset.sum_pos' (fun i _ => mul_nonneg (h i) (ha i j).le)
      ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (ha i₀ j)⟩
  linarith

/-- **Missing hypothesis in the weak Rybczynski theorem**, p. 69. The text derives "some output
falls" from (3.9) and nonsingularity alone. With `A = I` (each good uses only its own factor;
`aᵢⱼ ≥ 0`, `det A = 1`), raising factor 1 raises output 1 and changes no other output: the unique
solution of (3.9) is `x = (1, 0)`, and no output falls. -/
theorem weakRybczynski_printed_false :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ A i j) ∧ A.det ≠ 0 ∧
      ∃ x : Fin 2 → ℝ, (∀ j, ∑ i, x i * A i j = if j = 0 then 1 else 0) ∧ ¬ ∃ i, x i < 0 := by
  refine ⟨1, fun i j => by rw [one_apply]; split_ifs <;> norm_num, by simp, ![1, 0], ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [one_apply]
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> norm_num

/-- **Theorem (Jones and Scheinkman 1977)**, Feenstra p. 70: each factor has a *natural enemy*.
Let `N = M ≥ 2`, let the GDP function `G(p, V)` be `C²` at `(p, V)`, and let the Rybczynski
derivatives `dyᵢ/dVₖ = ∂(∂G/∂pᵢ)/∂Vₖ` satisfy (3.9a,b) with factor requirements `aᵢⱼ > 0`. Then
there is a good `j` whose price rise lowers `wₖ`: `∂wₖ/∂pⱼ < 0`. -/
theorem jonesScheinkman {G : (Fin N → ℝ) × (Fin N → ℝ) → ℝ} {x : (Fin N → ℝ) × (Fin N → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) {a : Fin N → Fin N → ℝ} (ha : ∀ i j, 0 < a i j) (hN : 2 ≤ N)
    (k : Fin N)
    (hryb : ∀ j, ∑ i, fderiv ℝ (gdpOutput G i) x (0, Pi.single k 1) * a i j =
      if j = k then 1 else 0) :
    ∃ j, fderiv ℝ (gdpFactorPrice G k) x (Pi.single j 1, 0) < 0 := by
  have hk : ∃ j : Fin N, j ≠ k := by
    by_cases h0 : (k : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
  obtain ⟨-, j, hj⟩ := weakRybczynski ha hk hryb
  exact ⟨j, by rw [equation_3_4c hG]; exact hj⟩

/-- Feenstra, p. 70: if `∂wₖ/∂pⱼ < 0` then raising `pⱼ` (other prices fixed) lowers the real
return of factor `k` in terms of every good: `wₖ/pⱼ` falls and `wₖ/pᵢ` (fixed `pᵢ > 0`) falls. -/
theorem jonesScheinkman_realReturn {wk : ℝ → ℝ} {dw pj pi : ℝ} (hd : HasDerivAt wk dw pj)
    (hdw : dw < 0) (hw : 0 < wk pj) (hpj : 0 < pj) (hpi : 0 < pi) :
    HasDerivAt (fun t => wk t / t) ((dw * pj - wk pj * 1) / pj ^ 2) pj ∧
      (dw * pj - wk pj * 1) / pj ^ 2 < 0 ∧
      HasDerivAt (fun t => wk t / pi) (dw / pi) pj ∧ dw / pi < 0 := by
  refine ⟨hd.div (hasDerivAt_id pj) hpj.ne', ?_, hd.div_const pi, div_neg_of_neg_of_pos hdw hpi⟩
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith

/-- The bilinear GDP function `G(p, V) = ∑ᵢ ∑ₖ Bᵢₖ pᵢ Vₖ` of a Leontief economy with
`B = A⁻¹` (outputs `y = BV`), as a continuous bilinear map. -/
noncomputable def jonesScheinkmanBilinear {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ k, B i k • (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj k)

theorem jonesScheinkmanBilinear_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (p V : Fin n → ℝ) : jonesScheinkmanBilinear B p V = ∑ i, ∑ k, B i k * (p i * V k) := by
  simp [jonesScheinkmanBilinear]

/-- For a bilinear GDP function, the output of good `i` is `yᵢ = ∂G/∂pᵢ = ∑ₖ Bᵢₖ Vₖ`. -/
theorem jonesScheinkman_bilinear_output {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    gdpOutput (fun x => jonesScheinkmanBilinear B x.1 x.2) i =
      fun x => jonesScheinkmanBilinear B (Pi.single i 1) x.2 := by
  funext x
  have h := (jonesScheinkmanBilinear B).isBoundedBilinearMap
  rw [gdpOutput, h.fderiv, h.deriv_apply]
  simp

/-- For a bilinear GDP function the Rybczynski derivative is `∂yᵢ/∂Vₖ = Bᵢₖ`. -/
theorem jonesScheinkman_bilinear_rybczynski {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (gdpOutput (fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
      jonesScheinkmanBilinear B x.1 x.2) i) x (0, Pi.single k 1) = B i k := by
  rw [jonesScheinkman_bilinear_output]
  have hlin : (fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
      jonesScheinkmanBilinear B (Pi.single i 1) x.2) =
      ((jonesScheinkmanBilinear B (Pi.single i 1)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) := by
    funext y
    simp
  rw [hlin, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd']
  rw [jonesScheinkmanBilinear_apply]
  simp [Pi.single_apply]

/-- **Non-vacuity of the Jones–Scheinkman theorem.** For `a = [[2, 1], [1, 2]]` (all entries
positive) and the bilinear GDP function with `B = a⁻¹ = [[2/3, -1/3], [-1/3, 2/3]]`, `G` is `C²`
and its Rybczynski derivatives for factor 1 satisfy (3.9a,b). -/
theorem jonesScheinkman_instance (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ContDiffAt ℝ 2 (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      jonesScheinkmanBilinear !![2 / 3, -1 / 3; -1 / 3, 2 / 3] x.1 x.2) x ∧
    (∀ i j, 0 < (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    ∀ j, ∑ i, fderiv ℝ (gdpOutput (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        jonesScheinkmanBilinear !![2 / 3, -1 / 3; -1 / 3, 2 / 3] x.1 x.2) i) x
        (0, Pi.single 0 1) * (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if j = 0 then 1 else 0 := by
  refine ⟨((jonesScheinkmanBilinear _).isBoundedBilinearMap.contDiff).contDiffAt, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro j
    simp only [jonesScheinkman_bilinear_rybczynski, Fin.sum_univ_two]
    fin_cases j <;> norm_num

/-- The `3 × 3` Leontief input matrix of the "no natural friend" example: cost shares at
`w = (1, 1, 1)`, `p = (10, 10, 10)` are the rows `(.1, .1, .8)`, `(.1, .3, .6)`, `(.3, .6, .1)`. -/
def jonesScheinkmanFriendA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 8; 1, 3, 6; 3, 6, 1]

/-- In the example, zero profits `A w = p` pin down `w₃ = (3p₁ + 3p₂ - 2p₃)/40`. -/
theorem jonesScheinkmanFriend_w3 {w p : Fin 3 → ℝ} (h : jonesScheinkmanFriendA *ᵥ w = p) :
    w 2 = (3 * p 0 + 3 * p 1 - 2 * p 2) / 40 := by
  have h0 : w 0 + w 1 + 8 * w 2 = p 0 := by
    simpa [jonesScheinkmanFriendA, mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
  have h1 : w 0 + 3 * w 1 + 6 * w 2 = p 1 := by
    simpa [jonesScheinkmanFriendA, mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 1
  have h2 : 3 * w 0 + 6 * w 1 + w 2 = p 2 := by
    simpa [jonesScheinkmanFriendA, mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 2
  linear_combination (3 * h0 + 3 * h1 - 2 * h2) / 40

/-- Feenstra, p. 70 and fn 4: **factors need not have natural friends** (`N = M = 3`). In the
Leontief economy `jonesScheinkmanFriendA` at `p̄ = (10, 10, 10)` (where `w = (1, 1, 1)`, all cost
shares positive), raising the price of any single good `j` to `t > 10` lowers the real return of
factor 3 in terms of that good: `w₃/pⱼ` falls below `1/10`. So no price rise raises factor 3's real
return. Factor 3 still has a natural enemy: raising `p₃` lowers `w₃` itself. -/
theorem jonesScheinkman_noNaturalFriend :
    jonesScheinkmanFriendA *ᵥ (fun _ => 1) = (fun _ => 10) ∧
    (∀ (j : Fin 3) (t : ℝ), 10 < t → ∀ w : Fin 3 → ℝ,
      jonesScheinkmanFriendA *ᵥ w = Function.update (fun _ => (10 : ℝ)) j t → w 2 / t < 1 / 10) ∧
    ∀ t : ℝ, 10 < t → ∀ w : Fin 3 → ℝ,
      jonesScheinkmanFriendA *ᵥ w = Function.update (fun _ => (10 : ℝ)) 2 t → w 2 < 1 := by
  refine ⟨?_, fun j t ht w hw => ?_, fun t ht w hw => ?_⟩
  · funext i
    fin_cases i <;> simp [jonesScheinkmanFriendA, mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · rw [jonesScheinkmanFriend_w3 hw]
    have ht0 : 0 < t := by linarith
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    fin_cases j <;> simp <;> nlinarith
  · rw [jonesScheinkmanFriend_w3 hw]
    simp
    linarith

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# More factors than goods: the specific-factors model

Feenstra, *Advanced International Trade*, Chapter 3, pp. 71–75. Two goods `yᵢ = fᵢ(Lᵢ, Kᵢ)`, each
sector's capital `Kᵢ` fixed, labour mobile with `L₁ + L₂ = L`. Marginal value products are
`gᵢ(Lᵢ) = pᵢ fᵢL(Lᵢ, Kᵢ)`.

* (3.11)–(3.12) equilibrium labour allocation: `specificFactors_equation_3_12` (unique
  `L₁ ∈ (0, L)` with `p₁f₁L = p₂f₂L`, by the intermediate value theorem).
* No factor price equalization: the wage strictly rises with `K₁`
  (`specificFactors_wage_strictMono_K1`, global form).
* (3.13): `0 < ŵ < p̂₁` (`equation_3_13`, linearised as in the text; `specificFactors_wage_p1`,
  global form); hence labour has no natural enemy (`specificFactors_labour_noNaturalEnemy`): the
  Jones–Scheinkman theorem fails with more factors than goods.
* (3.14) `r̂₂ < 0 < ŵ < p̂₁ < r̂₁` (`equation_3_14`), the wage lies between the price changes
  (`specificFactors_wage_between`) and (3.14′) `r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁` (`equation_3_14_prime`).
* Footnote 6 (`specificFactors_footnote_6`), footnote 7 `f_LK ≥ 0` (`specificFactors_footnote_7`).
* An increase in `K₁`: `w ↑`, `L₁ ↑`, both rentals `↓`, `y₁ ↑`, `y₂ ↓`
  (`specificFactors_increase_K1`); footnote 8: the rental falls more where `θ_L/θ_K` is larger
  (`specificFactors_footnote_8`).
* An increase in `L`: `w ↓`, `0 < ΔL₁ < ΔL`, both rentals `↑`, both outputs `↑`
  (`specificFactors_increase_L`).
* Problem 3.3 (two goods, three inputs with an imported input): `problem_3_3_a`,
  `problem_3_3_b` (the rental falls); the effect on the wage is ambiguous
  (`problem_3_3_wage_ambiguous`), with a sufficient condition for a rise
  (`problem_3_3_wage_rises`).
-/

namespace Feenstra.ManyGoodsFactors

open Set Filter Topology

/-- Feenstra (3.11)–(3.12), pp. 72–73: the **equilibrium labour allocation** in the
specific-factors model. Let the marginal value products `g₁(L₁) = p₁f₁L(L₁, K₁)` and
`g₂(L₂) = p₂f₂L(L₂, K₂)` be continuous and strictly decreasing on `[0, L]` (diminishing marginal
products) with `g₂(L) < g₁(0)` and `g₁(L) < g₂(0)`. Then there is a unique `L₁ ∈ (0, L)` with
`w = g₁(L₁) = g₂(L - L₁)` (point A in Figure 3.2). -/
theorem specificFactors_equation_3_12 {g₁ g₂ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc₁ : ContinuousOn g₁ (Icc 0 L)) (hc₂ : ContinuousOn g₂ (Icc 0 L))
    (ha₁ : StrictAntiOn g₁ (Icc 0 L)) (ha₂ : StrictAntiOn g₂ (Icc 0 L))
    (h0 : g₂ L < g₁ 0) (h1 : g₁ L < g₂ 0) :
    ∃! L₁, L₁ ∈ Ioo 0 L ∧ g₁ L₁ = g₂ (L - L₁) := by
  set h : ℝ → ℝ := fun ℓ => g₁ ℓ - g₂ (L - ℓ) with hh
  have hmaps : MapsTo (fun ℓ : ℝ => L - ℓ) (Icc 0 L) (Icc 0 L) := fun ℓ hℓ =>
    ⟨by linarith [hℓ.2], by linarith [hℓ.1]⟩
  have hcont : ContinuousOn h (Icc 0 L) :=
    hc₁.sub (hc₂.comp (continuous_const.sub continuous_id).continuousOn hmaps)
  have hanti : StrictAntiOn h (Icc 0 L) := by
    intro x hx y hy hxy
    have h1' := ha₁ hx hy hxy
    have h2' := ha₂ (hmaps hy) (hmaps hx) (by linarith)
    simp only [hh]
    linarith
  have hivt := intermediate_value_Icc' hL.le hcont
  have hz : (0 : ℝ) ∈ Icc (h L) (h 0) := by
    simp only [hh, sub_self, sub_zero, mem_Icc]
    constructor <;> linarith
  obtain ⟨L₁, hL₁, hL₁0⟩ := hivt hz
  have hne0 : L₁ ≠ 0 := by
    rintro rfl
    simp only [hh, sub_zero] at hL₁0
    linarith
  have hneL : L₁ ≠ L := by
    rintro rfl
    simp only [hh, sub_self] at hL₁0
    linarith
  refine ⟨L₁, ⟨⟨lt_of_le_of_ne hL₁.1 (Ne.symm hne0), lt_of_le_of_ne hL₁.2 hneL⟩, ?_⟩, ?_⟩
  · simp only [hh] at hL₁0
    linarith
  · rintro L₁' ⟨hL₁', heq⟩
    have hz' : h L₁' = 0 := by simp only [hh]; linarith
    exact hanti.injOn (Ioo_subset_Icc_self hL₁') hL₁ (hz'.trans hL₁0.symm)

/-- Non-vacuity of (3.12): the linear marginal value products `g₁(ℓ) = g₂(ℓ) = 2 - ℓ` on
`[0, 1]` satisfy the hypotheses of `specificFactors_equation_3_12` (the equilibrium is
`L₁ = 1/2`). -/
theorem specificFactors_equation_3_12_instance :
    ContinuousOn (fun ℓ : ℝ => 2 - ℓ) (Icc 0 1) ∧ StrictAntiOn (fun ℓ : ℝ => 2 - ℓ) (Icc 0 1) ∧
      (2 : ℝ) - 1 < 2 - 0 ∧ (2 : ℝ) - (1 / 2) = 2 - (1 - 1 / 2) := by
  refine ⟨(continuous_const.sub continuous_id).continuousOn, fun x _ y _ hxy => ?_, by norm_num,
    by norm_num⟩
  simp only
  linarith

/-- Feenstra, p. 73: **no factor price equalization** with specific factors — the wage depends
on the capital stocks. Let `m₁(ℓ, K)` (the marginal product of labour in sector 1) be strictly
decreasing in `ℓ` and strictly increasing in `K` (`f₁LK > 0`), and `m₂` strictly decreasing.
If `(L₁, w)` and `(L₁', w')` are equilibria (3.12) at capital `K₁ < K₁'` with the same prices and
labour, then `w < w'`. -/
theorem specificFactors_wage_strictMono_K1 {m₁ : ℝ → ℝ → ℝ} {m₂ : ℝ → ℝ} {p₁ p₂ L K₁ K₁' : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hm₁L : ∀ K, StrictAnti fun ℓ => m₁ ℓ K)
    (hm₁K : ∀ ℓ, StrictMono fun K => m₁ ℓ K) (hm₂ : StrictAnti m₂) (hK : K₁ < K₁')
    {L₁ L₁' w w' : ℝ} (he : w = p₁ * m₁ L₁ K₁ ∧ w = p₂ * m₂ (L - L₁))
    (he' : w' = p₁ * m₁ L₁' K₁' ∧ w' = p₂ * m₂ (L - L₁')) : w < w' := by
  by_contra hle
  push Not at hle
  have h2 : m₂ (L - L₁') ≤ m₂ (L - L₁) := by
    have := he.2 ▸ he'.2 ▸ hle
    exact le_of_mul_le_mul_left this hp₂
  have hL : L₁' ≤ L₁ := by
    by_contra hlt
    push Not at hlt
    have := hm₂ (show L - L₁' < L - L₁ by linarith)
    linarith
  have h3 : m₁ L₁ K₁ < m₁ L₁' K₁' :=
    lt_of_lt_of_le (hm₁K L₁ hK) ((hm₁L K₁').antitone hL)
  have := mul_lt_mul_of_pos_left h3 hp₁
  linarith [he.1, he'.1]

/-- Feenstra (3.13), p. 73, in global form: raising `p₁` to `p₁' > p₁` raises the wage but by
less than in proportion: `w < w'` and `w'/p₁' < w/p₁`. -/
theorem specificFactors_wage_p1 {m₁ m₂ : ℝ → ℝ} {p₁ p₁' p₂ L : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hm₁ : StrictAnti m₁) (hm₂ : StrictAnti m₂) (hp : p₁ < p₁')
    {L₁ L₁' w w' : ℝ} (he : w = p₁ * m₁ L₁ ∧ w = p₂ * m₂ (L - L₁))
    (he' : w' = p₁' * m₁ L₁' ∧ w' = p₂ * m₂ (L - L₁')) (hpos : 0 < m₁ L₁) :
    w < w' ∧ w' / p₁' < w / p₁ := by
  have hp₁' : 0 < p₁' := hp₁.trans hp
  have hw : w < w' := by
    by_contra hle
    push Not at hle
    have h2 : m₂ (L - L₁') ≤ m₂ (L - L₁) := by
      have := he.2 ▸ he'.2 ▸ hle
      exact le_of_mul_le_mul_left this hp₂
    have hL : L₁' ≤ L₁ := by
      by_contra hlt
      push Not at hlt
      have := hm₂ (show L - L₁' < L - L₁ by linarith)
      linarith
    have h3 : m₁ L₁ ≤ m₁ L₁' := hm₁.antitone hL
    have : p₁ * m₁ L₁ < p₁' * m₁ L₁' := by nlinarith
    linarith [he.1, he'.1]
  refine ⟨hw, ?_⟩
  have h2 : m₂ (L - L₁) < m₂ (L - L₁') := by
    have : p₂ * m₂ (L - L₁) < p₂ * m₂ (L - L₁') := he.2 ▸ he'.2 ▸ hw
    exact lt_of_mul_lt_mul_left this hp₂.le
  have hL : L₁ < L₁' := by
    by_contra hle
    push Not at hle
    have := hm₂.antitone (show L - L₁ ≤ L - L₁' by linarith)
    linarith
  rw [he.1, he'.1, mul_div_cancel_left₀ _ hp₁.ne', mul_div_cancel_left₀ _ hp₁'.ne']
  exact hm₁ hL

/-- Feenstra (3.13), p. 73, as derived in the text: totally differentiate (3.12),
`dw = f₁L dp₁ + p₁ f₁LL dL₁` and `dw = -p₂ f₂LL dL₁` (as `dL₂ = -dL₁`). With diminishing marginal
products and `dp₁ > 0`: `dL₁ > 0` and `0 < dw < f₁L dp₁ = (w/p₁) dp₁`, i.e. `0 < ŵ < p̂₁`. -/
theorem equation_3_13 {p₁ p₂ f₁L f₁LL f₂LL dp₁ dL₁ dw : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hf₁L : 0 < f₁L) (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0) (hdp : 0 < dp₁)
    (h1 : dw = f₁L * dp₁ + p₁ * f₁LL * dL₁) (h2 : dw = -(p₂ * f₂LL * dL₁)) :
    0 < dL₁ ∧ 0 < dw ∧ dw < f₁L * dp₁ := by
  have hD : p₁ * f₁LL + p₂ * f₂LL < 0 := by nlinarith
  have hdL : dL₁ * (p₁ * f₁LL + p₂ * f₂LL) = -(f₁L * dp₁) := by linarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos hf₁L hdp]
  refine ⟨hdL₁, by nlinarith [mul_pos (mul_pos hp₂ (neg_pos.2 hf₂LL)) hdL₁],
    by nlinarith [mul_pos (mul_pos hp₁ (neg_pos.2 hf₁LL)) hdL₁]⟩

/-- Feenstra, p. 74: labour has **no natural enemy** in the specific-factors model. Whichever
single price rises, the linearised (3.12) gives a higher nominal wage (`0 < dw`), so the real
wage in terms of the other good rises: the Jones–Scheinkman theorem fails with more factors than
goods. (Stated for good 1; good 2 is symmetric.) -/
theorem specificFactors_labour_noNaturalEnemy {p₁ p₂ f₁L f₁LL f₂LL dp₁ dL₁ dw : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0)
    (hdp : 0 < dp₁) (h1 : dw = f₁L * dp₁ + p₁ * f₁LL * dL₁) (h2 : dw = -(p₂ * f₂LL * dL₁))
    {w : ℝ} (hw : w = p₁ * f₁L) :
    w / p₂ < (w + dw) / p₂ ∧ (w + dw) / (p₁ + dp₁) < w / p₁ := by
  obtain ⟨-, hdw, hlt⟩ := equation_3_13 hp₁ hp₂ hf₁L hf₁LL hf₂LL hdp h1 h2
  refine ⟨div_lt_div_of_pos_right (by linarith) hp₂, ?_⟩
  rw [div_lt_div_iff₀ (by linarith) hp₁, hw]
  nlinarith

/-- Feenstra (3.14), p. 74: the Jones algebra with a specific factor in each sector,
`p̂ᵢ = θᵢL ŵ + θᵢK r̂ᵢ` (`θᵢL + θᵢK = 1`, both positive). If `p̂₂ = 0` and `0 < ŵ < p̂₁`, then
`r̂₂ < 0 < ŵ < p̂₁ < r̂₁`. -/
theorem equation_3_14 {θ₁L θ₁K θ₂L θ₂K p₁ p₂ w r₁ r₂ : ℝ} (h₁ : θ₁L + θ₁K = 1)
    (hθ₁L : 0 < θ₁L) (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K)
    (hp₁ : p₁ = θ₁L * w + θ₁K * r₁) (hp₂ : p₂ = θ₂L * w + θ₂K * r₂) (hp₂0 : p₂ = 0)
    (hw0 : 0 < w) (hwp : w < p₁) : r₂ < 0 ∧ 0 < w ∧ w < p₁ ∧ p₁ < r₁ := by
  refine ⟨by nlinarith, hw0, hwp, ?_⟩
  have : θ₁K * (r₁ - p₁) = θ₁L * (p₁ - w) := by
    have : p₁ = θ₁L * p₁ + θ₁K * p₁ := by rw [← add_mul, h₁, one_mul]
    linarith
  nlinarith [mul_pos hθ₁L (sub_pos.2 hwp)]

/-- Feenstra, p. 74: with both prices changing, the linearised (3.12)
(`dw = f₁L dp₁ + p₁f₁LL dL₁ = f₂L dp₂ - p₂f₂LL dL₁`, `w = p₁f₁L = p₂f₂L`) makes `ŵ` a strict
weighted average of `p̂₁` and `p̂₂`; so `p̂₂ < p̂₁` gives `p̂₂ < ŵ < p̂₁`. -/
theorem specificFactors_wage_between {p₁ p₂ f₁L f₂L f₁LL f₂LL dp₁ dp₂ dL₁ dw w : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₁LL : f₁LL < 0)
    (hf₂LL : f₂LL < 0) (hw₁ : w = p₁ * f₁L) (hw₂ : w = p₂ * f₂L)
    (h1 : dw = f₁L * dp₁ + p₁ * f₁LL * dL₁) (h2 : dw = f₂L * dp₂ - p₂ * f₂LL * dL₁)
    (hlt : dp₂ / p₂ < dp₁ / p₁) : dp₂ / p₂ < dw / w ∧ dw / w < dp₁ / p₁ := by
  have hw : 0 < w := by rw [hw₁]; positivity
  rw [div_lt_div_iff₀ hp₂ hp₁] at hlt
  have hlt' : dp₂ * f₂L < dp₁ * f₁L := by
    have : dp₂ * p₁ * f₁L < dp₁ * p₂ * f₁L := mul_lt_mul_of_pos_right hlt hf₁L
    have hf : p₁ * f₁L = p₂ * f₂L := hw₁.symm.trans hw₂
    have e₁ : dp₂ * p₁ * f₁L = p₂ * (dp₂ * f₂L) := by rw [mul_assoc, hf]; ring
    have e₂ : dp₁ * p₂ * f₁L = p₂ * (dp₁ * f₁L) := by ring
    rw [e₁, e₂] at this
    exact lt_of_mul_lt_mul_left this hp₂.le
  have hD : p₁ * f₁LL + p₂ * f₂LL < 0 := by nlinarith
  have hdL : dL₁ * (p₁ * f₁LL + p₂ * f₂LL) = f₂L * dp₂ - f₁L * dp₁ := by linarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith
  constructor
  · rw [div_lt_div_iff₀ hp₂ hw, hw₂]
    have : dp₂ * f₂L < dw := by nlinarith [mul_pos (mul_pos hp₂ (neg_pos.2 hf₂LL)) hdL₁]
    nlinarith [mul_lt_mul_of_pos_left this hp₂]
  · rw [div_lt_div_iff₀ hw hp₁, hw₁]
    have : dw < f₁L * dp₁ := by nlinarith [mul_pos (mul_pos hp₁ (neg_pos.2 hf₁LL)) hdL₁]
    nlinarith [mul_lt_mul_of_pos_left this hp₁]

/-- Feenstra (3.14′), p. 74: if `p̂₂ < ŵ < p̂₁` (`specificFactors_wage_between`), the Jones algebra
gives `r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁`: labour is caught in the middle while the specific factors'
returns magnify the price changes. -/
theorem equation_3_14_prime {θ₁L θ₁K θ₂L θ₂K p₁ p₂ w r₁ r₂ : ℝ} (h₁ : θ₁L + θ₁K = 1)
    (h₂ : θ₂L + θ₂K = 1) (hθ₁L : 0 < θ₁L) (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K)
    (hp₁ : p₁ = θ₁L * w + θ₁K * r₁) (hp₂ : p₂ = θ₂L * w + θ₂K * r₂) (hw₂ : p₂ < w)
    (hw₁ : w < p₁) : r₂ < p₂ ∧ p₂ < w ∧ w < p₁ ∧ p₁ < r₁ := by
  have e₁ : θ₁K * (r₁ - p₁) = θ₁L * (p₁ - w) := by
    have : p₁ = θ₁L * p₁ + θ₁K * p₁ := by rw [← add_mul, h₁, one_mul]
    linarith
  have e₂ : θ₂K * (p₂ - r₂) = θ₂L * (w - p₂) := by
    have : p₂ = θ₂L * p₂ + θ₂K * p₂ := by rw [← add_mul, h₂, one_mul]
    linarith
  refine ⟨?_, hw₂, hw₁, ?_⟩
  · nlinarith [mul_pos hθ₂L (sub_pos.2 hw₂)]
  · nlinarith [mul_pos hθ₁L (sub_pos.2 hw₁)]

/-- Feenstra, footnote 6, p. 74: if the wage rises by less than the vertical shift of the
marginal value product curve, `Δw < Δp₁ f₁L`, with `w = p₁ f₁L`, then `Δw/w < Δp₁/p₁`. -/
theorem specificFactors_footnote_6 {p₁ f₁L dw dp₁ w : ℝ} (hp₁ : 0 < p₁) (hf : 0 < f₁L)
    (hw : w = p₁ * f₁L) (h : dw < dp₁ * f₁L) : dw / w < dp₁ / p₁ := by
  rw [hw, div_lt_div_iff₀ (by positivity) hp₁]
  nlinarith

/-- Feenstra, footnote 7, p. 75: with two factors and `f` homogeneous of degree one and concave,
`f_LK ≥ 0`. The marginal product `f_L` is homogeneous of degree zero, so Euler's theorem gives
`L f_LL + K f_LK = 0`; with `f_LL ≤ 0` and `L, K > 0`, `f_LK ≥ 0`. -/
theorem specificFactors_footnote_7 {fL : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {L K : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hhd : ∀ t : ℝ, 0 < t → fL (t * L, t * K) = fL (L, K))
    (hD : HasFDerivAt fL D (L, K)) (hfLL : D (1, 0) ≤ 0) : 0 ≤ D (0, 1) := by
  have hline : HasDerivAt (fun t : ℝ => (t * L, t * K)) (L, K) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t * L) L 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const L
    have h2 : HasDerivAt (fun t : ℝ => t * K) K 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const K
    exact h1.prodMk h2
  have hD1 : HasFDerivAt fL D ((1 : ℝ) * L, (1 : ℝ) * K) := by simpa using hD
  have hcomp : HasDerivAt (fun t : ℝ => fL (t * L, t * K)) (D (L, K)) 1 :=
    hD1.comp_hasDerivAt (1 : ℝ) hline
  have hconst : HasDerivAt (fun t : ℝ => fL (t * L, t * K)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (fL (L, K))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact hhd t ht
  have heuler : D (L, K) = 0 := hcomp.unique hconst
  have hlin : D (L, K) = L * D (1, 0) + K * D (0, 1) := by
    have : ((L, K) : ℝ × ℝ) = L • ((1 : ℝ), (0 : ℝ)) + K • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin] at heuler
  nlinarith

/-- Non-vacuity of footnote 7: for `f(L, K) = L + K` the marginal product `f_L = 1` is
homogeneous of degree zero with zero derivative, so the hypotheses of
`specificFactors_footnote_7` hold at `(1, 1)`. -/
theorem specificFactors_footnote_7_instance :
    (∀ t : ℝ, 0 < t → (fun _ : ℝ × ℝ => (1 : ℝ)) (t * 1, t * 1) = (fun _ : ℝ × ℝ => (1 : ℝ)) (1, 1))
      ∧ HasFDerivAt (fun _ : ℝ × ℝ => (1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 1) ∧
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0) ≤ 0 :=
  ⟨fun _ _ => rfl, hasFDerivAt_const _ _, by simp⟩

/-- Feenstra, p. 75: an **increase in the sector-1 capital stock** (`dK₁ > 0`, prices fixed).
Linearise (3.12): `dw = p₁(f₁LL dL₁ + f₁LK dK₁) = -p₂ f₂LL dL₁`; the Jones algebra with fixed
prices gives `0 = θᵢL ŵ + θᵢK r̂ᵢ`; outputs change by `dy₁ = f₁L dL₁ + f₁K dK₁`,
`dy₂ = -f₂L dL₁`. With `f₁LK > 0` (footnote 7) and diminishing marginal products: labour moves
into sector 1, the wage rises, both rentals fall, `y₁` rises and `y₂` falls. -/
theorem specificFactors_increase_K1 {p₁ p₂ f₁L f₁K f₂L f₁LL f₁LK f₂LL dK₁ dL₁ dw w : ℝ}
    {θ₁L θ₁K θ₂L θ₂K r₁ r₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₁K : 0 < f₁K)
    (hf₂L : 0 < f₂L) (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0) (hf₁LK : 0 < f₁LK) (hdK : 0 < dK₁)
    (hw : 0 < w) (hθ₁L : 0 < θ₁L) (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K)
    (h1 : dw = p₁ * (f₁LL * dL₁ + f₁LK * dK₁)) (h2 : dw = -(p₂ * f₂LL * dL₁))
    (hr₁ : 0 = θ₁L * (dw / w) + θ₁K * r₁) (hr₂ : 0 = θ₂L * (dw / w) + θ₂K * r₂) :
    0 < dL₁ ∧ 0 < dw ∧ r₁ < 0 ∧ r₂ < 0 ∧ 0 < f₁L * dL₁ + f₁K * dK₁ ∧ -(f₂L * dL₁) < 0 := by
  have hD : p₁ * f₁LL + p₂ * f₂LL < 0 := by nlinarith
  have hdL : dL₁ * (p₁ * f₁LL + p₂ * f₂LL) = -(p₁ * f₁LK * dK₁) := by linarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos (mul_pos hp₁ hf₁LK) hdK]
  have hdw : 0 < dw := by nlinarith [mul_pos (mul_pos hp₂ (neg_pos.2 hf₂LL)) hdL₁]
  have hwhat : 0 < dw / w := div_pos hdw hw
  have hr₁' : θ₁K * r₁ < 0 := by nlinarith [mul_pos hθ₁L hwhat]
  have hr₂' : θ₂K * r₂ < 0 := by nlinarith [mul_pos hθ₂L hwhat]
  refine ⟨hdL₁, hdw, (pos_iff_neg_of_mul_neg hr₁').1 hθ₁K, (pos_iff_neg_of_mul_neg hr₂').1 hθ₂K,
    add_pos (mul_pos hf₁L hdL₁) (mul_pos hf₁K hdK), neg_neg_of_pos (mul_pos hf₂L hdL₁)⟩

/-- Feenstra, footnote 8, p. 75 (exercise): with fixed prices, `r̂ᵢ = -(θᵢL/θᵢK) ŵ`, so after a
rise in the wage the rental falls most in the sector with the larger ratio `θᵢL/θᵢK`. -/
theorem specificFactors_footnote_8 {θ₁L θ₁K θ₂L θ₂K what r₁ r₂ : ℝ} (hθ₁K : 0 < θ₁K)
    (hθ₂K : 0 < θ₂K) (hwhat : 0 < what) (hr₁ : 0 = θ₁L * what + θ₁K * r₁)
    (hr₂ : 0 = θ₂L * what + θ₂K * r₂) (hratio : θ₂L / θ₂K < θ₁L / θ₁K) : r₁ < r₂ := by
  have e₁ : r₁ = -(θ₁L / θ₁K) * what := by field_simp; linarith
  have e₂ : r₂ = -(θ₂L / θ₂K) * what := by field_simp; linarith
  rw [e₁, e₂]
  nlinarith

/-- Feenstra, p. 75: an **increase in the labour endowment** (`dL > 0`, prices fixed).
Linearise (3.12) with `L₂ = L - L₁`: `dw = p₁ f₁LL dL₁ = p₂ f₂LL (dL - dL₁)`. Then
`0 < dL₁ < dL` (both sectors absorb labour), the wage falls, both rentals rise
(`0 = θᵢL ŵ + θᵢK r̂ᵢ`) and both outputs rise (`dy₁ = f₁L dL₁`, `dy₂ = f₂L (dL - dL₁)`): no
Rybczynski-like effect for the mobile factor. -/
theorem specificFactors_increase_L {p₁ p₂ f₁L f₂L f₁LL f₂LL dL dL₁ dw w : ℝ}
    {θ₁L θ₁K θ₂L θ₂K r₁ r₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₂L : 0 < f₂L)
    (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0) (hdL : 0 < dL) (hw : 0 < w) (hθ₁L : 0 < θ₁L)
    (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K) (h1 : dw = p₁ * f₁LL * dL₁)
    (h2 : dw = p₂ * f₂LL * (dL - dL₁)) (hr₁ : 0 = θ₁L * (dw / w) + θ₁K * r₁)
    (hr₂ : 0 = θ₂L * (dw / w) + θ₂K * r₂) :
    0 < dL₁ ∧ dL₁ < dL ∧ dw < 0 ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < f₁L * dL₁ ∧ 0 < f₂L * (dL - dL₁) := by
  have ha : p₁ * f₁LL < 0 := by nlinarith
  have hb : p₂ * f₂LL < 0 := by nlinarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos (neg_pos.2 hb) hdL]
  have hdL₁' : dL₁ < dL := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos (neg_pos.2 ha) hdL₁]
  have hdw : dw < 0 := by nlinarith [mul_pos (neg_pos.2 ha) hdL₁]
  have hwhat : dw / w < 0 := div_neg_of_neg_of_pos hdw hw
  have hr₁' : 0 < θ₁K * r₁ := by nlinarith [mul_neg_of_pos_of_neg hθ₁L hwhat]
  have hr₂' : 0 < θ₂K * r₂ := by nlinarith [mul_neg_of_pos_of_neg hθ₂L hwhat]
  refine ⟨hdL₁, hdL₁', hdw, (pos_iff_pos_of_mul_pos hr₁').1 hθ₁K,
    (pos_iff_pos_of_mul_pos hr₂').1 hθ₂K, mul_pos hf₁L hdL₁, mul_pos hf₂L (by linarith)⟩

/-- Feenstra, Problem 3.3(a), p. 98: with output prices fixed and the imported-input price
changing, the totally differentiated zero-profit conditions `0 = θᵢL ŵ + θᵢK r̂ + θᵢM p̂M`
(`i = 1, 2`) have the Cramer solution below whenever the labour–capital share determinant is
nonzero. -/
theorem problem_3_3_a {θ₁L θ₁K θ₁M θ₂L θ₂K θ₂M w r pM : ℝ}
    (hdet : θ₁L * θ₂K - θ₁K * θ₂L ≠ 0) (h₁ : 0 = θ₁L * w + θ₁K * r + θ₁M * pM)
    (h₂ : 0 = θ₂L * w + θ₂K * r + θ₂M * pM) :
    w = pM * (θ₁K * θ₂M - θ₁M * θ₂K) / (θ₁L * θ₂K - θ₁K * θ₂L) ∧
      r = pM * (θ₁M * θ₂L - θ₁L * θ₂M) / (θ₁L * θ₂K - θ₁K * θ₂L) := by
  constructor
  · rw [eq_div_iff hdet]
    linear_combination θ₁K * h₂ - θ₂K * h₁
  · rw [eq_div_iff hdet]
    linear_combination θ₂L * h₁ - θ₁L * h₂

/-- Feenstra, Problem 3.3(b), p. 98: if labour's cost share is higher in good 1, capital's in
good 2 and imports' in good 2 (all shares positive), a rise in the imported-input price lowers
the rental: `r̂ < 0`. -/
theorem problem_3_3_b {θ₁L θ₁K θ₁M θ₂L θ₂K θ₂M w r pM : ℝ}
    (hpos₂L : 0 < θ₂L) (hpos₁K : 0 < θ₁K) (hpos₁M : 0 < θ₁M) (hL : θ₂L < θ₁L) (hK : θ₁K < θ₂K)
    (hM : θ₁M < θ₂M) (hpM : 0 < pM) (h₁ : 0 = θ₁L * w + θ₁K * r + θ₁M * pM)
    (h₂ : 0 = θ₂L * w + θ₂K * r + θ₂M * pM) : r < 0 := by
  have hdet : 0 < θ₁L * θ₂K - θ₁K * θ₂L := by nlinarith [mul_lt_mul'' hL hK hpos₂L.le hpos₁K.le]
  have hnum : θ₁M * θ₂L - θ₁L * θ₂M < 0 := by nlinarith [mul_lt_mul'' hM hL hpos₁M.le hpos₂L.le]
  obtain ⟨-, hr⟩ := problem_3_3_a hdet.ne' h₁ h₂
  rw [hr]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpM hnum) hdet

/-- Feenstra, Problem 3.3(b): the effect on the **wage is ambiguous** under the problem's share
rankings (the chapter survey's `r̂ < 0 < ŵ` is not implied). With shares
`(θ₁L, θ₁K, θ₁M) = (.6, .2, .2)`, `(θ₂L, θ₂K, θ₂M) = (.1, .3, .6)` the wage rises; with
`(.5, .1, .4)`, `(.1, .4, .5)` it falls, for `p̂M = 1`. -/
theorem problem_3_3_wage_ambiguous :
    (∃ w r : ℝ, 0 = 6 / 10 * w + 2 / 10 * r + 2 / 10 * 1 ∧
      0 = 1 / 10 * w + 3 / 10 * r + 6 / 10 * 1 ∧ 0 < w) ∧
    (∃ w r : ℝ, 0 = 5 / 10 * w + 1 / 10 * r + 4 / 10 * 1 ∧
      0 = 1 / 10 * w + 4 / 10 * r + 5 / 10 * 1 ∧ w < 0) := by
  refine ⟨⟨3 / 8, -17 / 8, by norm_num, by norm_num, by norm_num⟩,
    ⟨-11 / 19, -21 / 19, by norm_num, by norm_num, by norm_num⟩⟩

/-- Feenstra, Problem 3.3(b): the wage rises exactly when imports are relatively more important
than capital in good 2, `θ₁M/θ₁K < θ₂M/θ₂K`, i.e. `θ₁M θ₂K < θ₁K θ₂M`. -/
theorem problem_3_3_wage_rises {θ₁L θ₁K θ₁M θ₂L θ₂K θ₂M w r pM : ℝ}
    (hdet : 0 < θ₁L * θ₂K - θ₁K * θ₂L) (hpM : 0 < pM) (hratio : θ₁M * θ₂K < θ₁K * θ₂M)
    (h₁ : 0 = θ₁L * w + θ₁K * r + θ₁M * pM) (h₂ : 0 = θ₂L * w + θ₂K * r + θ₂M * pM) :
    0 < w := by
  obtain ⟨hw, -⟩ := problem_3_3_a hdet.ne' h₁ h₂
  rw [hw]
  exact div_pos (mul_pos hpM (by linarith)) hdet

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The translog GDP function (Feenstra, Ch. 3, pp. 76–78)

Work in log coordinates: `x i = ln pᵢ` (log prices of the `N` goods) and `v k = ln V_k` (log
endowments of the `M` factors). The parameters of (3.15) are bundled in `TranslogParams N M`.

Definitions:

* `translogLnG T x v`: the translog `ln G` of (3.15), p. 76; `translogGDP T p V` its level `G`;
* `translogPriceRestrictions T`: (3.16), p. 76; `translogEndowmentRestrictions T`: (3.17), p. 76;
* `translogOutputShare T x v i`: the right side `sᵢ` of (3.18), p. 77;
  `translogFactorShare T x v k`: the right side `s_k` of (3.19), p. 77;
* `translogOutput T x v i = sᵢ G / pᵢ` and `translogFactorPrice T x v k = s_k G / V_k`, p. 77–78;
* `translogSwap T`: the same function with the roles of goods and factors exchanged.

Results:

* `translogLnG_line`: `ln G` restricted to any line is the quadratic
  `ln G + t (Σ dᵢ sᵢ + Σ e_k s_k) + t² Q / 2` (γ, δ symmetric);
* `problem_3_2_a`, `problem_3_2_b` (Problem 3.2): with symmetry, `G` is homogeneous of degree one
  in prices iff (3.16), in endowments iff (3.17) (log form); level forms `equation_3_16`,
  `equation_3_17`;
* `equation_3_18`, `equation_3_19`: the shares are exact log-derivatives of `ln G`;
  `equation_3_18_level`, `equation_3_19_level`: `∂G/∂pᵢ = sᵢ G / pᵢ`, `∂G/∂V_k = s_k G / V_k`;
* `translogOutputShare_sum`, `translogFactorShare_sum`: the shares sum to one (p. 77);
* `equation_3_20` (Rybczynski elasticity `φ_ik / sᵢ + s_k`), `equation_3_21` (Stolper–Samuelson
  elasticity `φ_ik / s_k + sᵢ`), `equation_3_22`, `equation_3_22_ne` (factor-price elasticities),
  and the supply elasticity `translog_supply_elasticity` (`γ_ij / sᵢ + s_j − [i = j]`);
* `translog_fpi_local_iff` (p. 78: (3.22) vanishes iff `δ_kk = s_k(1 − s_k)`, `δ_kl = −s_k s_l`)
  and `translog_fpi_not_global` (p. 78: it cannot vanish at every endowment when `M ≥ 2`);
* `equation_3_24` (Hicks-neutral productivity enters the GDP function only through `Aᵢ pᵢ`) and
  `equation_3_25` (the share equations in `ln(Aⱼ pⱼ)`), p. 81.
-/

namespace Feenstra.ManyGoodsFactors

open Real Finset

/-- Feenstra, translog GDP function (3.15), p. 76: the parameters `α₀`, `αᵢ`, `β_k`, `γ_ij`,
`δ_kl`, `φ_ik` for `N` goods and `M` factors. -/
structure TranslogParams (N M : ℕ) where
  α₀ : ℝ
  α : Fin N → ℝ
  β : Fin M → ℝ
  γ : Matrix (Fin N) (Fin N) ℝ
  δ : Matrix (Fin M) (Fin M) ℝ
  φ : Matrix (Fin N) (Fin M) ℝ

variable {N M : ℕ}

/-- Feenstra, (3.15), p. 76: `ln G` as a function of log prices `x i = ln pᵢ` and log endowments
`v k = ln V_k`. -/
noncomputable def translogLnG (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) : ℝ :=
  T.α₀ + ∑ i, T.α i * x i + ∑ k, T.β k * v k + (1 / 2) * ∑ i, ∑ j, T.γ i j * x i * x j +
    (1 / 2) * ∑ k, ∑ l, T.δ k l * v k * v l + ∑ i, ∑ k, T.φ i k * x i * v k

/-- Feenstra, (3.15), p. 76: the translog GDP function `G(p, V)` in levels (for `p, V ≫ 0`). -/
noncomputable def translogGDP (T : TranslogParams N M) (p : Fin N → ℝ) (V : Fin M → ℝ) : ℝ :=
  exp (translogLnG T (fun i => log (p i)) (fun k => log (V k)))

/-- Feenstra, (3.16), p. 76: `Σᵢ αᵢ = 1` and `Σᵢ γ_ij = Σᵢ φ_ik = 0`. -/
def translogPriceRestrictions (T : TranslogParams N M) : Prop :=
  ∑ i, T.α i = 1 ∧ (∀ j, ∑ i, T.γ i j = 0) ∧ ∀ k, ∑ i, T.φ i k = 0

/-- Feenstra, (3.17), p. 76: `Σ_k β_k = 1` and `Σ_k δ_kl = Σ_k φ_ik = 0`. -/
def translogEndowmentRestrictions (T : TranslogParams N M) : Prop :=
  ∑ k, T.β k = 1 ∧ (∀ l, ∑ k, T.δ k l = 0) ∧ ∀ i, ∑ k, T.φ i k = 0

/-- Feenstra, (3.18), p. 77: the output share `sᵢ = αᵢ + Σⱼ γ_ij ln pⱼ + Σ_k φ_ik ln V_k`. -/
def translogOutputShare (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    ℝ :=
  T.α i + ∑ j, T.γ i j * x j + ∑ k, T.φ i k * v k

/-- Feenstra, (3.19), p. 77: the factor share `s_k = β_k + Σ_l δ_kl ln V_l + Σᵢ φ_ik ln pᵢ`. -/
def translogFactorShare (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) (k : Fin M) :
    ℝ :=
  T.β k + ∑ l, T.δ k l * v l + ∑ i, T.φ i k * x i

/-- Feenstra, p. 77: the output `yᵢ = sᵢ G / pᵢ` implied by the share `sᵢ = pᵢ yᵢ / G`. -/
noncomputable def translogOutput (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (i : Fin N) : ℝ :=
  translogOutputShare T x v i * exp (translogLnG T x v) / exp (x i)

/-- Feenstra, p. 78: the factor price `w_k = s_k G / V_k` implied by `s_k = w_k V_k / G`. -/
noncomputable def translogFactorPrice (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k : Fin M) : ℝ :=
  translogFactorShare T x v k * exp (translogLnG T x v) / exp (v k)

/-- The translog with the roles of goods and factors exchanged (`α ↔ β`, `γ ↔ δ`, `φ ↦ φᵀ`). -/
def translogSwap (T : TranslogParams N M) : TranslogParams M N :=
  ⟨T.α₀, T.β, T.α, T.δ, T.γ, T.φ.transpose⟩

lemma translogLnG_swap (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) :
    translogLnG (translogSwap T) v x = translogLnG T x v := by
  unfold translogLnG translogSwap
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun k i => T.φ i k * v k * x i)]
  have h : ∑ i, ∑ k, T.φ i k * v k * x i = ∑ i, ∑ k, T.φ i k * x i * v k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]; ring

lemma translogFactorShare_eq_swap (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k : Fin M) :
    translogFactorShare T x v k = translogOutputShare (translogSwap T) v x k := rfl

lemma translogFactorPrice_eq_swap (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k : Fin M) :
    translogFactorPrice T x v k = translogOutput (translogSwap T) v x k := by
  unfold translogFactorPrice translogOutput
  rw [translogLnG_swap, translogFactorShare_eq_swap]

lemma translogPriceRestrictions_swap (T : TranslogParams N M) :
    translogPriceRestrictions (translogSwap T) ↔ translogEndowmentRestrictions T := Iff.rfl

lemma translogEndowmentRestrictions_swap (T : TranslogParams N M) :
    translogEndowmentRestrictions (translogSwap T) ↔ translogPriceRestrictions T := Iff.rfl

/-- The quadratic coefficient of `ln G` along the direction `(d, e)`. -/
def translogQuad (T : TranslogParams N M) (d : Fin N → ℝ) (e : Fin M → ℝ) : ℝ :=
  ∑ i, ∑ j, T.γ i j * d i * d j + ∑ k, ∑ l, T.δ k l * e k * e l +
    2 * ∑ i, ∑ k, T.φ i k * d i * e k

/-- Feenstra, (3.15)–(3.19), pp. 76–77: along any line `(x + t d, v + t e)` the translog `ln G` is
the quadratic `ln G(x, v) + t (Σᵢ dᵢ sᵢ + Σ_k e_k s_k) + t² Q / 2`, when `γ` and `δ` are
symmetric. -/
theorem translogLnG_line (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x d : Fin N → ℝ) (v e : Fin M → ℝ) (t : ℝ) :
    translogLnG T (x + t • d) (v + t • e) = translogLnG T x v +
      t * (∑ i, d i * translogOutputShare T x v i + ∑ k, e k * translogFactorShare T x v k) +
      t ^ 2 / 2 * translogQuad T d e := by
  have hγ' : ∀ i j, T.γ j i = T.γ i j := fun i j => by
    rw [← Matrix.transpose_apply T.γ i j, hγ]
  have hδ' : ∀ k l, T.δ l k = T.δ k l := fun k l => by
    rw [← Matrix.transpose_apply T.δ k l, hδ]
  have sγ : ∑ i, ∑ j, T.γ i j * x i * d j = ∑ i, ∑ j, T.γ i j * d i * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hγ' i j]; ring
  have sδ : ∑ k, ∑ l, T.δ k l * v k * e l = ∑ k, ∑ l, T.δ k l * e k * v l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hδ' k l]; ring
  have sφ : ∑ i, ∑ k, T.φ i k * x i * e k = ∑ k, ∑ i, e k * (T.φ i k * x i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hA : ∑ i, T.α i * (x + t • d) i = ∑ i, T.α i * x i + t * ∑ i, T.α i * d i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ k, T.β k * (v + t • e) k = ∑ k, T.β k * v k + t * ∑ k, T.β k * e k := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hG : ∑ i, ∑ j, T.γ i j * (x + t • d) i * (x + t • d) j = ∑ i, ∑ j, T.γ i j * x i * x j +
      t * (∑ i, ∑ j, T.γ i j * x i * d j + ∑ i, ∑ j, T.γ i j * d i * x j) +
      t ^ 2 * ∑ i, ∑ j, T.γ i j * d i * d j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hD : ∑ k, ∑ l, T.δ k l * (v + t • e) k * (v + t • e) l = ∑ k, ∑ l, T.δ k l * v k * v l +
      t * (∑ k, ∑ l, T.δ k l * v k * e l + ∑ k, ∑ l, T.δ k l * e k * v l) +
      t ^ 2 * ∑ k, ∑ l, T.δ k l * e k * e l := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hF : ∑ i, ∑ k, T.φ i k * (x + t • d) i * (v + t • e) k = ∑ i, ∑ k, T.φ i k * x i * v k +
      t * (∑ i, ∑ k, T.φ i k * d i * v k + ∑ i, ∑ k, T.φ i k * x i * e k) +
      t ^ 2 * ∑ i, ∑ k, T.φ i k * d i * e k := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hS : ∑ i, d i * translogOutputShare T x v i = ∑ i, T.α i * d i +
      ∑ i, ∑ j, T.γ i j * d i * x j + ∑ i, ∑ k, T.φ i k * d i * v k := by
    unfold translogOutputShare
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hS' : ∑ k, e k * translogFactorShare T x v k = ∑ k, T.β k * e k +
      ∑ k, ∑ l, T.δ k l * e k * v l + ∑ k, ∑ i, e k * (T.φ i k * x i) := by
    unfold translogFactorShare
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  unfold translogLnG translogQuad
  rw [hA, hB, hG, hD, hF, hS, hS', sγ, sδ, sφ]
  ring

lemma translog_update_eq (x : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    Function.update x i s = x + (s - x i) • Pi.single i (1 : ℝ) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

lemma translog_sum_single_mul (i : Fin N) (f : Fin N → ℝ) :
    ∑ j, (Pi.single i (1 : ℝ) : Fin N → ℝ) j * f j = f i := by
  simp [Pi.single_apply]

/-- The shares move linearly along a line:
`sᵢ(x + c d, v + c e) = sᵢ + c (Σⱼ γ_ij dⱼ + Σ_k φ_ik e_k)`. -/
lemma translogOutputShare_line (T : TranslogParams N M) (x d : Fin N → ℝ) (v e : Fin M → ℝ)
    (c : ℝ) (i : Fin N) :
    translogOutputShare T (x + c • d) (v + c • e) i = translogOutputShare T x v i +
      c * (∑ j, T.γ i j * d j + ∑ k, T.φ i k * e k) := by
  unfold translogOutputShare
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have h1 : ∑ j, T.γ i j * (c * d j) = ∑ j, c * (T.γ i j * d j) :=
    Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ k, T.φ i k * (c * e k) = ∑ k, c * (T.φ i k * e k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]; ring

/-- A quadratic `c + (s − a) D + (s − a)² Q / 2` has derivative `D` at `a`. -/
lemma translog_hasDerivAt_quadratic (c D Q a : ℝ) :
    HasDerivAt (fun s => c + (s - a) * D + (s - a) ^ 2 / 2 * Q) D a := by
  have h1 : HasDerivAt (fun s : ℝ => s - a) 1 a := (hasDerivAt_id a).sub_const a
  have h := ((h1.mul_const D).const_add c).add (((h1.pow 2).div_const 2).mul_const Q)
  convert h using 1
  simp

/-- The translog `ln G` along a line has derivative `Σᵢ dᵢ sᵢ + Σ_k e_k s_k`. -/
theorem translog_hasDerivAt_line (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x d : Fin N → ℝ) (v e : Fin M → ℝ) (a : ℝ) :
    HasDerivAt (fun s => translogLnG T (x + (s - a) • d) (v + (s - a) • e))
      (∑ i, d i * translogOutputShare T x v i + ∑ k, e k * translogFactorShare T x v k) a := by
  have h := translog_hasDerivAt_quadratic (translogLnG T x v)
    (∑ i, d i * translogOutputShare T x v i + ∑ k, e k * translogFactorShare T x v k)
    (translogQuad T d e) a
  convert h using 1
  funext s
  rw [translogLnG_line T hγ hδ]

/-- Feenstra, output share equation (3.18), p. 77: `∂ ln G / ∂ ln pᵢ = sᵢ`, with
`sᵢ = αᵢ + Σⱼ γ_ij ln pⱼ + Σ_k φ_ik ln V_k` (γ, δ symmetric). -/
theorem equation_3_18 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun s => translogLnG T (Function.update x i s) v)
      (translogOutputShare T x v i) (x i) := by
  have h := translog_hasDerivAt_line T hγ hδ x (Pi.single i 1) v 0 (x i)
  simp only [smul_zero, add_zero, Finset.sum_const_zero, Pi.zero_apply, zero_mul,
    translog_sum_single_mul] at h
  convert h using 1
  funext s
  rw [translog_update_eq]

/-- Feenstra, factor share equation (3.19), p. 77: `∂ ln G / ∂ ln V_k = s_k`, with
`s_k = β_k + Σ_l δ_kl ln V_l + Σᵢ φ_ik ln pᵢ` (γ, δ symmetric). -/
theorem equation_3_19 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (k : Fin M) :
    HasDerivAt (fun s => translogLnG T x (Function.update v k s))
      (translogFactorShare T x v k) (v k) := by
  have h := equation_3_18 (translogSwap T) hδ hγ v x k
  simp only [translogLnG_swap] at h
  exact h

lemma translog_log_update (p : Fin N → ℝ) (i : Fin N) (q : ℝ) :
    (fun j => log (Function.update p i q j)) = Function.update (fun j => log (p j)) i (log q) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- Feenstra, (3.18) in levels, p. 77: `yᵢ = ∂G/∂pᵢ = sᵢ G / pᵢ`, i.e. `sᵢ = pᵢ yᵢ / G` is the
share of good `i` in GDP. -/
theorem equation_3_18_level (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (p : Fin N → ℝ) (V : Fin M → ℝ) (i : Fin N) (hp : p i ≠ 0) :
    HasDerivAt (fun q => translogGDP T (Function.update p i q) V)
      (translogGDP T p V *
        translogOutputShare T (fun j => log (p j)) (fun k => log (V k)) i / p i) (p i) := by
  have h := ((equation_3_18 T hγ hδ (fun j => log (p j)) (fun k => log (V k)) i).comp (p i)
    (hasDerivAt_log hp)).exp
  unfold translogGDP
  simp only [translog_log_update]
  convert h using 1
  · funext q
    simp
  · simp only [Function.comp_apply, Function.update_eq_self]
    field_simp

/-- Feenstra, (3.19) in levels, p. 77: `w_k = ∂G/∂V_k = s_k G / V_k`, i.e. `s_k = w_k V_k / G` is
the share of factor `k` in GDP. -/
theorem equation_3_19_level (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (p : Fin N → ℝ) (V : Fin M → ℝ) (k : Fin M) (hV : V k ≠ 0) :
    HasDerivAt (fun q => translogGDP T p (Function.update V k q))
      (translogGDP T p V *
        translogFactorShare T (fun j => log (p j)) (fun l => log (V l)) k / V k) (V k) := by
  have h := equation_3_18_level (translogSwap T) hδ hγ V p k hV
  unfold translogGDP at h ⊢
  simp only [translogLnG_swap] at h
  exact h

/-- The output shares sum to `Σᵢ αᵢ + Σⱼ (Σᵢ γ_ij) ln pⱼ + Σ_k (Σᵢ φ_ik) ln V_k`. -/
lemma translogOutputShare_sum_eq (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) :
    ∑ i, translogOutputShare T x v i =
      ∑ i, T.α i + ∑ j, (∑ i, T.γ i j) * x j + ∑ k, (∑ i, T.φ i k) * v k := by
  unfold translogOutputShare
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => T.γ i j * x j),
    Finset.sum_comm (f := fun i k => T.φ i k * v k)]

/-- Feenstra, p. 77: under (3.16) the output shares (3.18) sum to one. -/
theorem translogOutputShare_sum (T : TranslogParams N M) (h : translogPriceRestrictions T)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : ∑ i, translogOutputShare T x v i = 1 := by
  obtain ⟨hα, hγ, hφ⟩ := h
  rw [translogOutputShare_sum_eq]
  simp [hα, hγ, hφ]

/-- Feenstra, p. 77: under (3.17) the factor shares (3.19) sum to one. -/
theorem translogFactorShare_sum (T : TranslogParams N M) (h : translogEndowmentRestrictions T)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : ∑ k, translogFactorShare T x v k = 1 :=
  translogOutputShare_sum (translogSwap T) h v x

/-- Feenstra, Problem 3.2(a), p. 98 (and fn 9, p. 76): with `γ` (and `δ`) symmetric, the translog
GDP function is homogeneous of degree one in prices, `ln G(x + t·1, v) = ln G(x, v) + t` for all
`x, v, t`, if and only if the restrictions (3.16) hold. -/
theorem problem_3_2_a (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) :
    (∀ x v t, translogLnG T (x + t • fun _ => 1) v = translogLnG T x v + t) ↔
      translogPriceRestrictions T := by
  have hline : ∀ x v t, translogLnG T (x + t • fun _ => 1) v = translogLnG T x v +
      t * ∑ i, translogOutputShare T x v i + t ^ 2 / 2 * ∑ i, ∑ j, T.γ i j := by
    intro x v t
    have h := translogLnG_line T hγ hδ x (fun _ => 1) v 0 t
    simp only [smul_zero, add_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, one_mul,
      translogQuad, mul_zero, mul_one] at h
    rw [h]
  constructor
  · intro hH
    have hS : ∀ x v, ∑ i, translogOutputShare T x v i = 1 := by
      intro x v
      have h1 := hH x v 1
      have h2 := hH x v (-1)
      rw [hline] at h1 h2
      linarith
    have h0 := hS 0 0
    rw [translogOutputShare_sum_eq] at h0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    refine ⟨h0, fun j => ?_, fun k => ?_⟩
    · have hj := hS (Pi.single j 1) 0
      rw [translogOutputShare_sum_eq] at hj
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h0] at hj
      simpa [Pi.single_apply] using hj
    · have hk := hS 0 (Pi.single k 1)
      rw [translogOutputShare_sum_eq] at hk
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h0] at hk
      simpa [Pi.single_apply] using hk
  · intro hR x v t
    have hc : ∑ i, ∑ j, T.γ i j = ∑ j, ∑ i, T.γ i j := Finset.sum_comm
    rw [hline, translogOutputShare_sum T hR, hc]
    simp [hR.2.1]

/-- Feenstra, Problem 3.2(b), p. 98: with `γ`, `δ` symmetric, the translog GDP function is
homogeneous of degree one in endowments iff the restrictions (3.17) hold (log form). -/
theorem problem_3_2_b (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) :
    (∀ x v t, translogLnG T x (v + t • fun _ => 1) = translogLnG T x v + t) ↔
      translogEndowmentRestrictions T := by
  have h := problem_3_2_a (translogSwap T) hδ hγ
  simp only [translogLnG_swap] at h
  exact ⟨fun hH => h.1 fun v x t => hH x v t, fun hR x v t => h.2 hR v x t⟩

/-- Feenstra, (3.16), p. 76: the restrictions (3.16) and symmetry make the translog GDP function
homogeneous of degree one in prices: `G(λ p, V) = λ G(p, V)` for `λ > 0`, `p ≫ 0`. -/
theorem equation_3_16 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (hR : translogPriceRestrictions T) (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) (V : Fin M → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    translogGDP T (lam • p) V = lam * translogGDP T p V := by
  have hH := (problem_3_2_a T hγ hδ).2 hR (fun i => log (p i)) (fun k => log (V k)) (log lam)
  have hx : (fun i => log ((lam • p) i)) = (fun i => log (p i)) + log lam • fun _ => 1 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_one]
    rw [log_mul hlam.ne' (hp i).ne']
    ring
  unfold translogGDP
  rw [hx, hH, exp_add, exp_log hlam]
  ring

/-- Feenstra, (3.17), p. 76: the restrictions (3.17) and symmetry make the translog GDP function
homogeneous of degree one in endowments: `G(p, λ V) = λ G(p, V)` for `λ > 0`, `V ≫ 0`. -/
theorem equation_3_17 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (hR : translogEndowmentRestrictions T) (p : Fin N → ℝ)
    (V : Fin M → ℝ) (hV : ∀ k, 0 < V k) (lam : ℝ) (hlam : 0 < lam) :
    translogGDP T p (lam • V) = lam * translogGDP T p V := by
  have h := equation_3_16 (translogSwap T) hδ hγ hR V hV p lam hlam
  unfold translogGDP at h ⊢
  simp only [translogLnG_swap] at h
  exact h

/-- The derivative of `ln(S e^L / e^U)` is `S'/S + L' − U'`. -/
lemma translog_hasDerivAt_logLevel {S L U : ℝ → ℝ} {S' L' U' a : ℝ} (hS : HasDerivAt S S' a)
    (hL : HasDerivAt L L' a) (hU : HasDerivAt U U' a) (h0 : S a ≠ 0) :
    HasDerivAt (fun t => log (S t * exp (L t) / exp (U t))) (S' / S a + L' - U') a := by
  have h := ((hS.mul hL.exp).div hU.exp (exp_ne_zero _)).log
    (div_ne_zero (mul_ne_zero h0 (exp_ne_zero _)) (exp_ne_zero _))
  convert h using 1
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp

/-- The output share along a line has derivative `Σⱼ γ_ij dⱼ + Σ_k φ_ik e_k`. -/
lemma translogOutputShare_hasDerivAt_line (T : TranslogParams N M) (x d : Fin N → ℝ)
    (v e : Fin M → ℝ) (a : ℝ) (i : Fin N) :
    HasDerivAt (fun s => translogOutputShare T (x + (s - a) • d) (v + (s - a) • e) i)
      (∑ j, T.γ i j * d j + ∑ k, T.φ i k * e k) a := by
  have h := translog_hasDerivAt_quadratic (translogOutputShare T x v i)
    (∑ j, T.γ i j * d j + ∑ k, T.φ i k * e k) 0 a
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext s
  rw [translogOutputShare_line]

lemma translog_sum_mul_single (i : Fin N) (f : Fin N → ℝ) :
    ∑ j, f j * (Pi.single i (1 : ℝ) : Fin N → ℝ) j = f i := by
  simp [Pi.single_apply]

/-- Feenstra, Rybczynski elasticity (3.20), p. 77: `∂ ln yᵢ / ∂ ln V_k = φ_ik / sᵢ + s_k`, where
`yᵢ = sᵢ G / pᵢ` (γ, δ symmetric, `sᵢ ≠ 0`). -/
theorem equation_3_20 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) (k : Fin M)
    (hs : translogOutputShare T x v i ≠ 0) :
    HasDerivAt (fun t => log (translogOutput T x (Function.update v k t) i))
      (T.φ i k / translogOutputShare T x v i + translogFactorShare T x v k) (v k) := by
  have hS : HasDerivAt (fun t => translogOutputShare T x (Function.update v k t) i)
      (T.φ i k) (v k) := by
    have h := translogOutputShare_hasDerivAt_line T x 0 v (Pi.single k 1) (v k) i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, smul_zero, add_zero,
      translog_sum_mul_single] at h
    convert h using 1
    funext t
    rw [translog_update_eq]
  have h := translog_hasDerivAt_logLevel hS (equation_3_19 T hγ hδ x v k)
    (hasDerivAt_const (v k) (x i)) (by simpa using hs)
  simp only [Function.update_eq_self, sub_zero] at h
  exact h

/-- Feenstra, p. 77 (the price analogue of (3.20)): the translog supply elasticity
`∂ ln yᵢ / ∂ ln pⱼ = γ_ij / sᵢ + sⱼ − [i = j]` (γ, δ symmetric, `sᵢ ≠ 0`). -/
theorem translog_supply_elasticity (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i j : Fin N)
    (hs : translogOutputShare T x v i ≠ 0) :
    HasDerivAt (fun t => log (translogOutput T (Function.update x j t) v i))
      (T.γ i j / translogOutputShare T x v i + translogOutputShare T x v j -
        (Pi.single j (1 : ℝ) : Fin N → ℝ) i) (x j) := by
  have hS : HasDerivAt (fun t => translogOutputShare T (Function.update x j t) v i)
      (T.γ i j) (x j) := by
    have h := translogOutputShare_hasDerivAt_line T x (Pi.single j 1) v 0 (x j) i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, smul_zero,
      translog_sum_mul_single] at h
    convert h using 1
    funext t
    rw [translog_update_eq]
  have hU : HasDerivAt (fun t => Function.update x j t i)
      ((Pi.single j (1 : ℝ) : Fin N → ℝ) i) (x j) := by
    have h := translog_hasDerivAt_quadratic (x i) ((Pi.single j (1 : ℝ) : Fin N → ℝ) i) 0 (x j)
    simp only [mul_zero, add_zero] at h
    convert h using 1
    funext t
    rw [translog_update_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := translog_hasDerivAt_logLevel hS (equation_3_18 T hγ hδ x v j) hU (by simpa using hs)
  simp only [Function.update_eq_self] at h
  exact h

/-- Feenstra, Stolper–Samuelson elasticity (3.21), p. 78: `∂ ln w_k / ∂ ln pᵢ = φ_ik / s_k + sᵢ`,
where `w_k = s_k G / V_k` (γ, δ symmetric, `s_k ≠ 0`). -/
theorem equation_3_21 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) (k : Fin M)
    (hs : translogFactorShare T x v k ≠ 0) :
    HasDerivAt (fun t => log (translogFactorPrice T (Function.update x i t) v k))
      (T.φ i k / translogFactorShare T x v k + translogOutputShare T x v i) (x i) := by
  simp only [translogFactorPrice_eq_swap]
  exact equation_3_20 (translogSwap T) hδ hγ v x k i hs

/-- Feenstra, (3.22), p. 78, case `k = ℓ`: `∂ ln w_k / ∂ ln V_k = δ_kk / s_k + s_k − 1`. -/
theorem equation_3_22 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (k : Fin M)
    (hs : translogFactorShare T x v k ≠ 0) :
    HasDerivAt (fun t => log (translogFactorPrice T x (Function.update v k t) k))
      (T.δ k k / translogFactorShare T x v k + translogFactorShare T x v k - 1) (v k) := by
  simp only [translogFactorPrice_eq_swap]
  have h := translog_supply_elasticity (translogSwap T) hδ hγ v x k k hs
  simp only [Pi.single_eq_same] at h
  exact h

/-- Feenstra, (3.22), p. 78, case `k ≠ ℓ`: `∂ ln w_k / ∂ ln V_ℓ = δ_kℓ / s_k + s_ℓ`. -/
theorem equation_3_22_ne (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (k l : Fin M) (hkl : k ≠ l)
    (hs : translogFactorShare T x v k ≠ 0) :
    HasDerivAt (fun t => log (translogFactorPrice T x (Function.update v l t) k))
      (T.δ k l / translogFactorShare T x v k + translogFactorShare T x v l) (v l) := by
  simp only [translogFactorPrice_eq_swap]
  have h := translog_supply_elasticity (translogSwap T) hδ hγ v x k l hs
  simp only [Pi.single_eq_of_ne hkl, sub_zero] at h
  exact h

/-- Feenstra, p. 78: the elasticities (3.22) vanish ("factor price insensitivity" holds locally)
iff `δ_kk = s_k (1 − s_k)` and `δ_kℓ = −s_k s_ℓ` (`k ≠ ℓ`), for `s_k ≠ 0`. -/
theorem translog_fpi_local_iff (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k l : Fin M) (hs : translogFactorShare T x v k ≠ 0) :
    (T.δ k k / translogFactorShare T x v k + translogFactorShare T x v k - 1 = 0 ↔
      T.δ k k = translogFactorShare T x v k * (1 - translogFactorShare T x v k)) ∧
    (T.δ k l / translogFactorShare T x v k + translogFactorShare T x v l = 0 ↔
      T.δ k l = -(translogFactorShare T x v k * translogFactorShare T x v l)) := by
  constructor
  · constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- Feenstra, p. 78: factor price insensitivity "cannot be imposed globally" on the translog GDP
function. With `M ≥ 2` factors and (3.17), the own elasticities (3.22) `δ_kk / s_k + s_k − 1`
cannot vanish at every endowment vector (with all factor shares nonzero) at given prices. -/
theorem translog_fpi_not_global (T : TranslogParams N M) (hM : 2 ≤ M)
    (hR : translogEndowmentRestrictions T) (x : Fin N → ℝ)
    (hzero : ∀ v k, translogFactorShare T x v k ≠ 0 ∧
      T.δ k k / translogFactorShare T x v k + translogFactorShare T x v k - 1 = 0) :
    False := by
  have hone : ∀ k, translogFactorShare T x 0 k = 1 := by
    intro k
    have hq : ∀ t : ℝ, T.δ k k = (translogFactorShare T x 0 k + t * T.δ k k) *
        (1 - (translogFactorShare T x 0 k + t * T.δ k k)) := by
      intro t
      have hline : translogFactorShare T x (0 + t • Pi.single k 1) k =
          translogFactorShare T x 0 k + t * T.δ k k := by
        rw [translogFactorShare_eq_swap, translogFactorShare_eq_swap]
        have h := translogOutputShare_line (translogSwap T) 0 (Pi.single k 1) x 0 t k
        simp only [smul_zero, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          translog_sum_mul_single] at h
        exact h
      obtain ⟨hne, hz⟩ := hzero (0 + t • Pi.single k 1) k
      rw [hline] at hne hz
      have e : T.δ k k / (translogFactorShare T x 0 k + t * T.δ k k) =
          1 - (translogFactorShare T x 0 k + t * T.δ k k) := by linarith
      rw [div_eq_iff hne] at e
      linear_combination e
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq (-1)
    have hd : T.δ k k = 0 := by nlinarith
    rw [hd] at h0
    have hne := (hzero 0 k).1
    have : translogFactorShare T x 0 k * (1 - translogFactorShare T x 0 k) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  have hsum := translogFactorShare_sum T hR x 0
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- Feenstra, (3.24), p. 81: the GDP function of an economy with production functions `fᵢ` and
endowments `V`, `max {Σᵢ pᵢ fᵢ(vᵢ) : vᵢ ≥ 0, Σᵢ vᵢ ≤ V}` (as a supremum). -/
noncomputable def translogTechGDP (f : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ)
    (V : Fin M → ℝ) : ℝ :=
  sSup {g | ∃ v : Fin N → Fin M → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ V ∧
    g = ∑ i, p i * f i (v i)}

/-- Feenstra, (3.24), p. 81: with Hicks-neutral productivity differences `yᵢ = Aᵢ fᵢ(vᵢ)`, the GDP
function depends on prices only through the products `Aᵢ pᵢ`:
`G_A(p, V) = G(A₁p₁, …, A_Np_N, V)`. -/
theorem equation_3_24 (f : Fin N → (Fin M → ℝ) → ℝ) (A p : Fin N → ℝ) (V : Fin M → ℝ) :
    translogTechGDP (fun i z => A i * f i z) p V = translogTechGDP f (fun i => A i * p i) V := by
  unfold translogTechGDP
  congr 1
  ext g
  constructor
  · rintro ⟨v, hv, hV, rfl⟩
    exact ⟨v, hv, hV, Finset.sum_congr rfl fun i _ => by ring⟩
  · rintro ⟨v, hv, hV, rfl⟩
    exact ⟨v, hv, hV, Finset.sum_congr rfl fun i _ => by ring⟩

/-- Feenstra, (3.25), p. 81: when the translog GDP function is evaluated at the
productivity-adjusted prices `Aᵢ pᵢ`, the output share of good `i`, `∂ ln G / ∂ ln pᵢ`, is
`αᵢ + Σⱼ γ_ij ln(Aⱼ pⱼ) + Σ_k φ_ik ln V_k` (γ, δ symmetric, `A, p ≫ 0`). -/
theorem equation_3_25 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (A p : Fin N → ℝ) (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j)
    (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun s => translogLnG T
        (fun j => log (A j) + Function.update (fun j => log (p j)) i s j) v)
      (T.α i + ∑ j, T.γ i j * log (A j * p j) + ∑ k, T.φ i k * v k) (log (p i)) := by
  set y : Fin N → ℝ := fun j => log (A j * p j) with hy
  have hfun : (fun s => translogLnG T
      (fun j => log (A j) + Function.update (fun j => log (p j)) i s j) v) =
      (fun s => translogLnG T (Function.update y i s) v) ∘ (fun s => log (A i) + s) := by
    funext s
    simp only [Function.comp_apply]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, hy, log_mul (hA j).ne' (hp j).ne']
  have hpt : log (A i) + log (p i) = y i := by
    simp [hy, log_mul (hA i).ne' (hp i).ne']
  have h18 := equation_3_18 T hγ hδ y v i
  rw [← hpt] at h18
  have h := h18.comp (log (p i)) ((hasDerivAt_id (log (p i))).const_add (log (A i)))
  rw [hfun]
  convert h using 1
  · rw [mul_one]
    rfl

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Free-parameter counts of the translog system (Feenstra, Ch. 3, fn 11 p. 79, fn 16 p. 82)

The free parameters of a restricted translog coefficient matrix are the dimension (`finrank`) of the
linear subspace cut out by the restrictions. Subspaces:

* `translogSumZero n`: vectors in `ℝⁿ⁺¹` summing to zero (the direction of `Σ αᵢ = 1`);
* `translogSymColSumZero n`: symmetric `n × n` matrices with zero column sums ((3.16) for `γ`,
  or (3.17) for `δ`); dimension `card {i < j}` (`translogSymColSumZero_finrank`);
* `translogSymmetric n`: symmetric `n × n` matrices; dimension `card {i ≤ j}`;
* `translogRowSumZero n m`: `n × (m+1)` matrices with zero row sums ((3.17) for `φ`); `n m`;
* `translogColSumZero n m`: `(n+1) × m` matrices with zero column sums ((3.16) for `φ`); `n m`;
* `translogRowColSumZero n m`: `(n+1) × (m+1)` matrices with zero row and column sums; `n m`.

Book counts:

* `footnote_11_gamma` (10), `footnote_11_delta` (1), `footnote_11_phi` (4), `footnote_11` (the
  total 25 of Kohli 1990a, p. 79) and `kohli_observation_count` (`(5 + 2 − 2) · 40 = 200`);
* `footnote_16_gamma` (28), `footnote_16` (`φ` has 35 free parameters under the row restriction of
  (3.17)), `footnote_16_total` (77, p. 82); `footnote_16_printed_false`: under (3.16), as printed,
  `φ` would have 36 free parameters, not 35.
-/

namespace Feenstra.ManyGoodsFactors

open Module

/-- Vectors in `ℝⁿ⁺¹` with zero sum: the direction of the affine restriction `Σᵢ αᵢ = 1`. -/
def translogSumZero (n : ℕ) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {a | ∑ i, a i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [ha, mul_zero]

/-- Symmetric `n × n` matrices with zero column sums (`γ` under symmetry and (3.16)). -/
def translogSymColSumZero (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {g | (∀ i j, g i j = g j i) ∧ ∀ j, ∑ i, g i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · simp only [Matrix.add_apply, ha.1 i j, hb.1 i j]
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, ha.2 j, hb.2 j, add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · simp only [Matrix.smul_apply, ha.1 i j]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2 j, mul_zero]

/-- Symmetric `n × n` matrices. -/
def translogSymmetric (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {g | ∀ i j, g i j = g j i}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i j
    simp only [Matrix.add_apply, ha i j, hb i j]
  smul_mem' := by
    intro c a ha i j
    simp only [Matrix.smul_apply, ha i j]

/-- `n × (m+1)` matrices with zero row sums (`φ` under the row restriction of (3.17)). -/
def translogRowSumZero (n m : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin (m + 1)) ℝ) where
  carrier := {g | ∀ i, ∑ k, g i k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i
    simp only [Matrix.add_apply, Finset.sum_add_distrib, ha i, hb i, add_zero]
  smul_mem' := by
    intro c a ha i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha i, mul_zero]

/-- `(n+1) × m` matrices with zero column sums (`φ` under the restriction of (3.16)). -/
def translogColSumZero (n m : ℕ) : Submodule ℝ (Matrix (Fin (n + 1)) (Fin m) ℝ) where
  carrier := {g | ∀ k, ∑ i, g i k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb k
    simp only [Matrix.add_apply, Finset.sum_add_distrib, ha k, hb k, add_zero]
  smul_mem' := by
    intro c a ha k
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha k, mul_zero]

/-- `(n+1) × (m+1)` matrices with zero row and column sums (`φ` under (3.16) and (3.17)). -/
def translogRowColSumZero (n m : ℕ) : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) where
  carrier := {g | (∀ i, ∑ k, g i k = 0) ∧ ∀ k, ∑ i, g i k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i => ?_, fun k => ?_⟩
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, ha.1 i, hb.1 i, add_zero]
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, ha.2 k, hb.2 k, add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i => ?_, fun k => ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.1 i, mul_zero]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2 k, mul_zero]

/-- A linear map that is bijective from a subspace `S` onto `F` shows `finrank S = finrank F`. -/
lemma translog_finrank_eq_of_bijective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (S : Submodule ℝ E) (π : E →ₗ[ℝ] F)
    (hinj : ∀ g ∈ S, π g = 0 → g = 0) (hsurj : ∀ f, ∃ g ∈ S, π g = f) :
    finrank ℝ S = finrank ℝ F := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective (π.comp S.subtype) ⟨?_, ?_⟩)
  · rw [injective_iff_map_eq_zero]
    intro g hg
    exact Subtype.ext (hinj g.1 g.2 hg)
  · intro f
    obtain ⟨g, hgS, hg⟩ := hsurj f
    exact ⟨⟨g, hgS⟩, hg⟩

/-- `Σ αᵢ = 0` on `ℝⁿ⁺¹` leaves `n` free parameters. -/
theorem translogSumZero_finrank (n : ℕ) : finrank ℝ (translogSumZero n) = n := by
  let π : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun a j => a j.castSucc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [translog_finrank_eq_of_bijective (translogSumZero n) π, finrank_fin_fun]
  · intro a ha h0
    have hc : ∀ j : Fin n, a j.castSucc = 0 := fun j => congrFun h0 j
    have hs : ∑ i, a i = 0 := ha
    rw [Fin.sum_univ_castSucc] at hs
    simp only [hc, Finset.sum_const_zero, zero_add] at hs
    funext i
    induction i using Fin.lastCases with
    | last => exact hs
    | cast j => exact hc j
  · intro f
    refine ⟨Fin.snoc (α := fun _ => ℝ) f (-∑ j, f j), ?_, ?_⟩
    · change ∑ i, Fin.snoc (α := fun _ => ℝ) f (-∑ j, f j) i = 0
      rw [Fin.sum_univ_castSucc]
      simp
    · funext j
      simp [π]

/-- Zero row sums  on `n × (m+1)` matrices leave `n m` free parameters. -/
theorem translogRowSumZero_finrank (n m : ℕ) : finrank ℝ (translogRowSumZero n m) = n * m := by
  let π : Matrix (Fin n) (Fin (m + 1)) ℝ →ₗ[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun g q => g q.1 q.2.castSucc, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  rw [translog_finrank_eq_of_bijective (translogRowSumZero n m) π, finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro g hg h0
    have hc : ∀ i (k : Fin m), g i k.castSucc = 0 := fun i k => congrFun h0 (i, k)
    refine Matrix.ext fun i k => ?_
    have hs : ∑ k, g i k = 0 := hg i
    rw [Fin.sum_univ_castSucc] at hs
    simp only [hc, Finset.sum_const_zero, zero_add] at hs
    induction k using Fin.lastCases with
    | last => exact hs
    | cast k => exact hc i k
  · intro f
    refine ⟨Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (fun k => f (i, k))
      (-∑ k, f (i, k)), fun i => ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp
    · funext q
      change Matrix.of _ q.1 q.2.castSucc = f q
      simp

/-- Zero column sums on `(n+1) × m` matrices leave `n m` free parameters. -/
theorem translogColSumZero_finrank (n m : ℕ) : finrank ℝ (translogColSumZero n m) = n * m := by
  let π : Matrix (Fin (n + 1)) (Fin m) ℝ →ₗ[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun g q => g q.1.castSucc q.2, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  rw [translog_finrank_eq_of_bijective (translogColSumZero n m) π, finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro g hg h0
    have hc : ∀ (i : Fin n) k, g i.castSucc k = 0 := fun i k => congrFun h0 (i, k)
    refine Matrix.ext fun i k => ?_
    have hs : ∑ i, g i k = 0 := hg k
    rw [Fin.sum_univ_castSucc] at hs
    simp only [hc, Finset.sum_const_zero, zero_add] at hs
    induction i using Fin.lastCases with
    | last => exact hs
    | cast i => exact hc i k
  · intro f
    refine ⟨Matrix.of fun i k => Fin.snoc (α := fun _ => ℝ) (fun i => f (i, k))
      (-∑ i, f (i, k)) i, fun k => ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp
    · funext q
      change Matrix.of _ q.1.castSucc q.2 = f q
      simp

/-- Zero row and column sums on `(n+1) × (m+1)` matrices leave `n m` free parameters. -/
theorem translogRowColSumZero_finrank (n m : ℕ) :
    finrank ℝ (translogRowColSumZero n m) = n * m := by
  let π : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ] (Fin n × Fin m → ℝ) :=
    { toFun := fun g q => g q.1.castSucc q.2.castSucc, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  rw [translog_finrank_eq_of_bijective (translogRowColSumZero n m) π,
    finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro g hg h0
    have hc : ∀ (i : Fin n) (k : Fin m), g i.castSucc k.castSucc = 0 :=
      fun i k => congrFun h0 (i, k)
    have hrow : ∀ i : Fin n, g i.castSucc (Fin.last m) = 0 := by
      intro i
      have hs : ∑ k, g i.castSucc k = 0 := hg.1 i.castSucc
      rw [Fin.sum_univ_castSucc] at hs
      simpa [hc] using hs
    have hcol : ∀ k : Fin m, g (Fin.last n) k.castSucc = 0 := by
      intro k
      have hs : ∑ i, g i k.castSucc = 0 := hg.2 k.castSucc
      rw [Fin.sum_univ_castSucc] at hs
      simpa [hc] using hs
    have hll : g (Fin.last n) (Fin.last m) = 0 := by
      have hs : ∑ k, g (Fin.last n) k = 0 := hg.1 (Fin.last n)
      rw [Fin.sum_univ_castSucc] at hs
      simpa [hcol] using hs
    refine Matrix.ext fun i k => ?_
    induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact hll
      | cast k => exact hcol k
    | cast i =>
      induction k using Fin.lastCases with
      | last => exact hrow i
      | cast k => exact hc i k
  · intro f
    let row : Fin n → Fin (m + 1) → ℝ := fun a =>
      Fin.snoc (α := fun _ => ℝ) (fun b => f (a, b)) (-∑ b, f (a, b))
    let lastRow : Fin (m + 1) → ℝ :=
      Fin.snoc (α := fun _ => ℝ) (fun b => -∑ a, f (a, b)) (∑ a, ∑ b, f (a, b))
    refine ⟨Matrix.of fun i => Fin.snoc (α := fun _ => Fin (m + 1) → ℝ) row lastRow i,
      ⟨fun i => ?_, fun k => ?_⟩, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        simp only [Matrix.of_apply, Fin.snoc_last, lastRow]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        ring
      | cast i =>
        simp only [Matrix.of_apply, Fin.snoc_castSucc, row]
        rw [Fin.sum_univ_castSucc]
        simp
    · induction k using Fin.lastCases with
      | last =>
        rw [Fin.sum_univ_castSucc]
        simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, row, lastRow,
          Finset.sum_neg_distrib]
        ring
      | cast k =>
        rw [Fin.sum_univ_castSucc]
        simp [row, lastRow]
    · funext q
      change Matrix.of _ q.1.castSucc q.2.castSucc = f q
      simp [row]

/-- Symmetric `n × n` matrices are determined by their entries on and above the diagonal:
`card {i ≤ j}` free parameters. -/
theorem translogSymmetric_finrank (n : ℕ) :
    finrank ℝ (translogSymmetric n) = Fintype.card {q : Fin n × Fin n // q.1 ≤ q.2} := by
  let π : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ({q : Fin n × Fin n // q.1 ≤ q.2} → ℝ) :=
    { toFun := fun g q => g q.1.1 q.1.2, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  rw [translog_finrank_eq_of_bijective (translogSymmetric n) π, finrank_fintype_fun_eq_card]
  · intro g hg h0
    have hc : ∀ i j, i ≤ j → g i j = 0 := fun i j h => congrFun h0 ⟨(i, j), h⟩
    refine Matrix.ext fun i j => ?_
    rcases le_total i j with h | h
    · exact hc i j h
    · rw [hg i j]
      exact hc j i h
  · intro f
    refine ⟨Matrix.of fun i j =>
      if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), (not_le.1 h).le⟩, fun i j => ?_, ?_⟩
    · simp only [Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · rw [dite_eq_left h.le, dite_eq_right (not_le.2 h)]
      · rfl
      · rw [dite_eq_right (not_le.2 h), dite_eq_left h.le]
    · funext q
      change Matrix.of _ q.1.1 q.1.2 = f q
      simp [q.2]

/-- Symmetric `n × n` matrices with zero column sums are determined by their entries above the
diagonal: `card {i < j}` free parameters. -/
theorem translogSymColSumZero_finrank (n : ℕ) :
    finrank ℝ (translogSymColSumZero n) = Fintype.card {q : Fin n × Fin n // q.1 < q.2} := by
  let π : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ({q : Fin n × Fin n // q.1 < q.2} → ℝ) :=
    { toFun := fun g q => g q.1.1 q.1.2, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  rw [translog_finrank_eq_of_bijective (translogSymColSumZero n) π, finrank_fintype_fun_eq_card]
  · intro g hg h0
    have hc : ∀ i j, i < j → g i j = 0 := fun i j h => congrFun h0 ⟨(i, j), h⟩
    have hoff : ∀ i j, i ≠ j → g i j = 0 := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hc i j h
      · rw [hg.1 i j]
        exact hc j i h
    refine Matrix.ext fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · have hs : ∑ l, g l i = 0 := hg.2 i
      rw [Finset.sum_eq_single i (fun l _ hl => hoff l i hl) (by simp)] at hs
      exact hs
    · exact hoff i j hij
  · intro f
    let o : Fin n → Fin n → ℝ := fun i j =>
      if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then f ⟨(j, i), h'⟩ else 0
    have ho : ∀ i j, o i j = o j i := by
      intro i j
      simp only [o]
      rcases lt_trichotomy i j with h | rfl | h
      · rw [dite_eq_left h, dite_eq_right (lt_asymm h), dite_eq_left h]
      · rfl
      · rw [dite_eq_right (lt_asymm h), dite_eq_left h, dite_eq_left h]
    have hoo : ∀ i, o i i = 0 := fun i => by simp [o]
    refine ⟨Matrix.of fun i j => o i j + if i = j then -∑ l, o l j else 0, ⟨fun i j => ?_,
      fun j => ?_⟩, ?_⟩
    · simp only [Matrix.of_apply]
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · rw [ite_eq_right hij, ite_eq_right hij.symm, ho i j]
    · simp only [Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      ring
    · funext q
      change Matrix.of _ q.1.1 q.1.2 = f q
      simp [o, q.2, ne_of_lt q.2]

/-- Feenstra, fn 11, p. 79: the `5 × 5` matrix `[γ_ij]` of Kohli (1990a) has 10 free parameters
after symmetry and the homogeneity restrictions (3.16). -/
theorem footnote_11_gamma : finrank ℝ (translogSymColSumZero 5) = 10 := by
  rw [translogSymColSumZero_finrank]
  decide

/-- Feenstra, fn 11, p. 79: the `2 × 2` matrix `[δ_kl]` has one free parameter after symmetry
and (3.17). -/
theorem footnote_11_delta : finrank ℝ (translogSymColSumZero 2) = 1 := by
  rw [translogSymColSumZero_finrank]
  decide

/-- Feenstra, fn 11, p. 79: the `5 × 2` matrix `[φ_ik]` has four free parameters after (3.16)
(column sums) and (3.17) (row sums). -/
theorem footnote_11_phi : finrank ℝ (translogRowColSumZero 4 1) = 4 :=
  translogRowColSumZero_finrank 4 1

/-- Feenstra, fn 11, p. 79: Kohli's (1990a) system has 25 parameters: `4 + 1` constants `αᵢ, β_k`
(free directions under `Σ αᵢ = Σ β_k = 1`), five time trends, and 10, 1 and 4 free entries in
`γ`, `δ`, `φ`. -/
theorem footnote_11 :
    finrank ℝ (translogSumZero 4) + finrank ℝ (translogSumZero 1) + 5 +
      finrank ℝ (translogSymColSumZero 5) + finrank ℝ (translogSymColSumZero 2) +
      finrank ℝ (translogRowColSumZero 4 1) = 25 := by
  rw [translogSumZero_finrank, translogSumZero_finrank, footnote_11_gamma, footnote_11_delta,
    footnote_11_phi]

/-- Feenstra, p. 79: Kohli's five share equations over 40 years, `(N + M − 2) T` with `N = 5`,
`M = 2`, `T = 40`, give 200 observations. -/
theorem kohli_observation_count : (5 + 2 - 2) * 40 = 200 := by norm_num

/-- Feenstra, fn 16, p. 82: the `7 × 7` matrix `[γ_ij]` of Harrigan (1997) has 28 free parameters
after symmetry alone (the homogeneity restriction (3.16) cannot be imposed on 7 of the sectors). -/
theorem footnote_16_gamma : finrank ℝ (translogSymmetric 7) = 28 := by
  rw [translogSymmetric_finrank]
  decide

/-- Feenstra, fn 16, p. 82 (corrected): the `7 × 6` matrix `[φ_ik]` has 35 free parameters after
the row restriction `Σ_k φ_ik = 0` of **(3.17)** (the book says (3.16)). -/
theorem footnote_16 : finrank ℝ (translogRowSumZero 7 5) = 35 :=
  translogRowSumZero_finrank 7 5

/-- Feenstra, fn 16, p. 82, as printed: under the column restriction `Σᵢ φ_ik = 0` of (3.16), the
`7 × 6` matrix `[φ_ik]` would have 36 free parameters, not 35. -/
theorem footnote_16_printed_false : finrank ℝ (translogColSumZero 6 6) ≠ 35 := by
  rw [translogColSumZero_finrank]
  norm_num

/-- Feenstra, p. 82 and fn 16: Harrigan's system has `7 + 7 + 28 + 35 = 77` parameters (seven
constants, seven time trends, `γ` and `φ`). -/
theorem footnote_16_total :
    7 + 7 + finrank ℝ (translogSymmetric 7) + finrank ℝ (translogRowSumZero 7 5) = 77 := by
  rw [footnote_16_gamma, footnote_16]

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# More goods than factors (Feenstra, Ch. 3, pp. 83–87)

`N` goods, `M < N` factors, and the technique matrix `A` (`M × N`, `A k i = a_ik`, the input of
factor `k` per unit of good `i`) at the factor prices `w` of the equilibrium under study.

Definitions: `moreGoodsFeasible A V` (outputs with `y ≥ 0`, `A y ≤ V`), the GDP function
`moreGoodsGDP A V p` (3.3) of this technology, the Dixit–Norman FPE set `moreGoodsFPESet A D`
(p. 86) and determinacy of production `moreGoodsDeterminate A Y`.

Results:

* `moreGoods_zeroProfit_nongeneric`, `moreGoods_zeroProfit_measure_zero` (pp. 83–84): the
  prices at which all `N` goods break even, `p = Aᵀ w`, form a proper subspace of measure zero;
* `moreGoods_outputs_indeterminate` (p. 84): if all goods are produced, the full-employment
  outputs contain a segment through `y` (a ruled segment); `moreGoods_gdp_eq` and
  `moreGoods_ruled_segment`: at break-even prices every full-employment output maximises GDP,
  so the price plane touches the PPF along the segment;
* `footnote_17` (fn 17, p. 84): then the GDP function is not differentiable in prices;
* `equation_3_26` (world full employment), `moreGoods_fpeSet_iff` (FPE set, p. 86),
  `moreGoods_fpeSet_zonotope`, `moreGoods_fpeSet_foreign`, `moreGoods_chain_mem` and
  `moreGoods_chain_foreign_mem` (Figure 3.8's chains), `moreGoods_fpe_gdp` (FPE) and
  `moreGoods_fpeSet_indeterminate` (indeterminacy inside the set);
* `equation_3_27` (`AB = I` when `N = M`); `bernsteinWeinstein_identity`,
  `bernsteinWeinstein_identity_regressors`, `bernsteinWeinstein_identity_intercept`: under exact
  full employment in every region the OLS coefficients satisfy `AB = I_M` whatever `N`;
  `bernsteinWeinstein_test_uninformative` and `bernsteinWeinstein_test_printed_false`: so the
  test of p. 86 cannot detect indeterminate production.
-/

namespace Feenstra.ManyGoodsFactors

open Matrix MeasureTheory Filter Topology

variable {M N : ℕ}

/-- Feenstra, (3.2), p. 65, with the techniques fixed: outputs `y ≥ 0` with `A y ≤ V`. -/
def moreGoodsFeasible (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ) : Set (Fin N → ℝ) :=
  {y | 0 ≤ y ∧ A *ᵥ y ≤ V}

/-- Feenstra, GDP function (3.3), p. 65, of the fixed-coefficient technology `A`:
`G(p, V) = sup {p · y : y ≥ 0, A y ≤ V}`. -/
noncomputable def moreGoodsGDP (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ) (p : Fin N → ℝ) :
    ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' moreGoodsFeasible A V)

/-- Feenstra, pp. 83–84: with more goods than factors, the prices at which all goods break even
(`pᵢ = cᵢ(w) = Σ_k w_k a_ik` for some `w`, i.e. `p = w A`) form a proper subspace. -/
theorem moreGoods_zeroProfit_nongeneric (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) :
    LinearMap.range A.vecMulLinear ≠ ⊤ := by
  intro h
  have h1 := LinearMap.finrank_range_le A.vecMulLinear
  rw [h, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  omega

/-- Feenstra, p. 84: "for most price vectors" not all goods can break even: the break-even
prices have Lebesgue measure zero. -/
theorem moreGoods_zeroProfit_measure_zero (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) :
    volume {p : Fin N → ℝ | ∃ w, p = w ᵥ* A} = 0 := by
  have h := Measure.addHaar_submodule volume _ (moreGoods_zeroProfit_nongeneric A hMN)
  convert h using 2
  ext p
  simp [eq_comm]

/-- With more goods than factors, `A` has a nonzero kernel vector. -/
lemma moreGoods_exists_ker (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧ A *ᵥ z = 0 := by
  have h : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact hMN
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨z, hz0, hz⟩

/-- Feenstra, p. 84: with more goods than factors and all goods produced (`y ≫ 0`), the full
employment conditions do not pin down outputs: there is a direction `z ≠ 0` along which
`y + t z` stays positive and fully employs `V` for all small `t` (a ruled segment of outputs). -/
theorem moreGoods_outputs_indeterminate (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N)
    (V : Fin M → ℝ) (y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (hFE : A *ᵥ y = V) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), A *ᵥ (y + t • z) = V ∧ ∀ i, 0 < (y + t • z) i := by
  obtain ⟨z, hz0, hz⟩ := moreGoods_exists_ker A hMN
  refine ⟨z, hz0, ?_⟩
  have hpos : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (y + t • z) i := by
    intro i
    have hc : ContinuousAt (fun t : ℝ => (y + t • z) i) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact continuousAt_const.eventually_lt hc (by simpa using hy i)
  refine (eventually_all.2 hpos).mono fun t ht => ⟨?_, ht⟩
  rw [mulVec_add, mulVec_smul, hz, smul_zero, add_zero, hFE]

/-- Feenstra, p. 84: at break-even prices `p = w A` (`w ≥ 0`), GDP equals factor income `w · V`
whenever some output `y₀ ≥ 0` fully employs `V`, and every full-employment output attains it. -/
theorem moreGoods_gdp_eq (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ) (w : Fin M → ℝ)
    (hw : 0 ≤ w) (y₀ : Fin N → ℝ) (hy₀ : 0 ≤ y₀) (hFE : A *ᵥ y₀ = V) :
    moreGoodsGDP A V (w ᵥ* A) = w ⬝ᵥ V := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨y₀, ⟨hy₀, hFE.le⟩, ?_⟩, ?_⟩
  · simp only
    rw [← dotProduct_mulVec, hFE]
  · rintro g ⟨y, ⟨_, hyV⟩, rfl⟩
    simp only
    rw [← dotProduct_mulVec]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hyV k) (hw k)

/-- Feenstra, Figure 3.7, p. 85: at break-even prices the plane `p · y = G` touches the PPF along
the whole ruled segment of full-employment outputs: each `y + t z` of
`moreGoods_outputs_indeterminate` is feasible and attains `G(p, V)`. -/
theorem moreGoods_ruled_segment (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) (V : Fin M → ℝ)
    (w : Fin M → ℝ) (hw : 0 ≤ w) (y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (hFE : A *ᵥ y = V) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), y + t • z ∈ moreGoodsFeasible A V ∧
      (w ᵥ* A) ⬝ᵥ (y + t • z) = moreGoodsGDP A V (w ᵥ* A) := by
  obtain ⟨z, hz0, hev⟩ := moreGoods_outputs_indeterminate A hMN V y hy hFE
  refine ⟨z, hz0, hev.mono fun t ⟨hA, hpos⟩ => ⟨⟨fun i => (hpos i).le, hA.le⟩, ?_⟩⟩
  rw [moreGoods_gdp_eq A V w hw y (fun i => (hy i).le) hFE, ← dotProduct_mulVec, hA]

/-- With `A ≫ 0` and at least one factor, the feasible outputs are bounded, so GDP is finite. -/
lemma moreGoods_bddAbove (A : Matrix (Fin M) (Fin N) ℝ) (hA : ∀ k i, 0 < A k i) (k₀ : Fin M)
    (V : Fin M → ℝ) (p : Fin N → ℝ) :
    BddAbove ((fun y => p ⬝ᵥ y) '' moreGoodsFeasible A V) := by
  refine ⟨∑ i, |p i| * (V k₀ / A k₀ i), ?_⟩
  rintro g ⟨y, ⟨hy0, hyV⟩, rfl⟩
  have hb : ∀ i, y i ≤ V k₀ / A k₀ i := by
    intro i
    rw [le_div_iff₀ (hA k₀ i)]
    have h1 : A k₀ i * y i ≤ ∑ j, A k₀ j * y j :=
      Finset.single_le_sum (f := fun j => A k₀ j * y j)
        (fun j _ => mul_nonneg (hA k₀ j).le (hy0 j)) (Finset.mem_univ i)
    have h2 : (A *ᵥ y) k₀ ≤ V k₀ := hyV k₀
    simp only [mulVec, dotProduct] at h2
    linarith
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  calc p i * y i ≤ |p i| * y i := mul_le_mul_of_nonneg_right (le_abs_self _) (hy0 i)
    _ ≤ |p i| * (V k₀ / A k₀ i) := mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

/-- If `y_b` is feasible and attains `G` at `p₀`, any derivative of `G` along `eᵢ` at `p₀` equals
`y_b i` (Hotelling's lemma in the direction `eᵢ`). -/
lemma moreGoods_deriv_eq_of_optimal (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ)
    (p₀ : Fin N → ℝ) (i : Fin N) (D : ℝ)
    (hbdd : ∀ q, BddAbove ((fun y => q ⬝ᵥ y) '' moreGoodsFeasible A V))
    (hD : HasDerivAt (fun s : ℝ => moreGoodsGDP A V (p₀ + s • Pi.single i 1)) D 0)
    (yb : Fin N → ℝ) (hyb : yb ∈ moreGoodsFeasible A V) (hopt : p₀ ⬝ᵥ yb = moreGoodsGDP A V p₀) :
    D = yb i := by
  have hmin : IsLocalMin (fun s : ℝ => moreGoodsGDP A V (p₀ + s • Pi.single i 1) - s * yb i) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hle : (p₀ + s • Pi.single i 1) ⬝ᵥ yb ≤ moreGoodsGDP A V (p₀ + s • Pi.single i 1) :=
      le_csSup (hbdd _) ⟨yb, hyb, rfl⟩
    have he : (p₀ + s • Pi.single i 1) ⬝ᵥ yb = p₀ ⬝ᵥ yb + s * yb i := by
      simp [add_dotProduct, smul_dotProduct]
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have h := hmin.hasDerivAt_eq_zero (hD.sub ((hasDerivAt_id (0 : ℝ)).mul_const (yb i)))
  simp only [one_mul] at h
  linarith

/-- Feenstra, fn 17, p. 84: with more goods than factors, at break-even prices `p = w A` at which
all goods are produced, the GDP function is not differentiable in the product prices
(`A ≫ 0`, at least one factor). -/
theorem footnote_17 (A : Matrix (Fin M) (Fin N) ℝ) (hA : ∀ k i, 0 < A k i) (hMN : M < N)
    (hM : 0 < M) (V : Fin M → ℝ) (w : Fin M → ℝ) (hw : 0 ≤ w) (y : Fin N → ℝ)
    (hy : ∀ i, 0 < y i) (hFE : A *ᵥ y = V) :
    ¬ DifferentiableAt ℝ (moreGoodsGDP A V) (w ᵥ* A) := by
  intro hd
  have hbdd := moreGoods_bddAbove A hA ⟨0, hM⟩ V
  obtain ⟨z, hz0, hev⟩ := moreGoods_ruled_segment A hMN V w hw y hy hFE
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hfeas, hopt⟩ := hball ht
  have hne : y + (ε / 2) • z ≠ y := by
    intro h
    apply hz0
    have h2 : (ε / 2) • z = 0 := by
      have := congrArg (fun u => u - y) h
      simpa using this
    exact (smul_eq_zero.1 h2).resolve_left (by positivity)
  obtain ⟨i, hi⟩ : ∃ i, (y + (ε / 2) • z) i ≠ y i := by
    by_contra hcon
    exact hne (funext fun j => not_not.1 (not_exists.1 hcon j))
  have hline : HasDerivAt (fun s : ℝ => w ᵥ* A + s • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add (w ᵥ* A)
  have hD := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hyopt : (w ᵥ* A) ⬝ᵥ y = moreGoodsGDP A V (w ᵥ* A) := by
    rw [moreGoods_gdp_eq A V w hw y (fun j => (hy j).le) hFE, ← dotProduct_mulVec, hFE]
  have e1 := moreGoods_deriv_eq_of_optimal A V (w ᵥ* A) i _ hbdd hD y
    ⟨fun j => (hy j).le, hFE.le⟩ hyopt
  have e2 := moreGoods_deriv_eq_of_optimal A V (w ᵥ* A) i _ hbdd hD _ hfeas hopt
  exact hi (e2.symm.trans e1)

/-- Feenstra, fn 17, p. 84, an instance: one factor, two goods with unit input requirements,
endowment 2, both goods produced: the GDP function is not differentiable at `p = (1, 1)`. -/
theorem footnote_17_instance :
    ¬ DifferentiableAt ℝ (moreGoodsGDP (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) ![2])
      (![1] ᵥ* (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)) := by
  refine footnote_17 _ (fun k i => by fin_cases k; fin_cases i <;> simp) (by norm_num)
    (by norm_num) ![2] ![1] (fun k => by fin_cases k; simp) ![1, 1]
    (fun i => by fin_cases i <;> simp) ?_
  ext k
  fin_cases k
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Feenstra, p. 86: the Dixit–Norman FPE set for world outputs `D` of the integrated
equilibrium: the home endowments `A y` with `0 ≤ y ≤ D` (foreign then produces `D − y`). -/
def moreGoodsFPESet (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) : Set (Fin M → ℝ) :=
  {V | ∃ y, 0 ≤ y ∧ y ≤ D ∧ A *ᵥ y = V}

/-- Feenstra, (3.26), p. 86: world full employment in the integrated equilibrium,
`Σᵢ (a_iL, a_iK) Dᵢʷ = (Lʷ, Kʷ)`, i.e. `A Dʷ = Σᵢ Dᵢʷ aᵢ` with `aᵢ` the `i`-th column of `A`. -/
theorem equation_3_26 (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) :
    A *ᵥ D = ∑ i, D i • (fun k => A k i) := by
  funext k
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Feenstra, p. 86: `V` is in the FPE set iff both countries can fully employ their endowments
(`V`, `Vʷ − V`) with the integrated-equilibrium techniques while together producing `Dʷ`. -/
theorem moreGoods_fpeSet_iff (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) (V : Fin M → ℝ) :
    V ∈ moreGoodsFPESet A D ↔ ∃ y y' : Fin N → ℝ, 0 ≤ y ∧ 0 ≤ y' ∧ A *ᵥ y = V ∧
      A *ᵥ y' = A *ᵥ D - V ∧ y + y' = D := by
  constructor
  · rintro ⟨y, hy0, hyD, hV⟩
    refine ⟨y, D - y, hy0, sub_nonneg.2 hyD, hV, ?_, add_sub_cancel y D⟩
    rw [mulVec_sub, hV]
  · rintro ⟨y, y', hy0, hy'0, hV, _, hsum⟩
    refine ⟨y, hy0, ?_, hV⟩
    rw [← hsum]
    exact le_add_of_nonneg_right hy'0

/-- Feenstra, p. 86: for `Dʷ ≫ 0`, the FPE set is the zonotope `{Σᵢ λᵢ Dᵢʷ aᵢ : λ ∈ [0, 1]ᴺ}`:
`B` is a combination of the vectors `(a_iL, a_iK) Dᵢʷ` with weights in `[0, 1]`. -/
theorem moreGoods_fpeSet_zonotope (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ)
    (hD : ∀ i, 0 < D i) (V : Fin M → ℝ) :
    V ∈ moreGoodsFPESet A D ↔ ∃ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      V = ∑ i, (lam i * D i) • (fun k => A k i) := by
  constructor
  · rintro ⟨y, hy0, hyD, rfl⟩
    refine ⟨fun i => y i / D i, fun i => ⟨div_nonneg (hy0 i) (hD i).le,
      (div_le_one (hD i)).2 (hyD i)⟩, ?_⟩
    have hy : (fun i => y i / D i * D i) = y := funext fun i => div_mul_cancel₀ _ (hD i).ne'
    rw [show (∑ i, (y i / D i * D i) • fun k => A k i) = A *ᵥ (fun i => y i / D i * D i) from
      (equation_3_26 A _).symm, hy]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨fun i => lam i * D i, fun i => mul_nonneg (hlam i).1 (hD i).le,
      fun i => ?_, equation_3_26 A _⟩
    calc lam i * D i ≤ 1 * D i := mul_le_mul_of_nonneg_right (hlam i).2 (hD i).le
      _ = D i := one_mul _

/-- Feenstra, p. 86: from the foreign origin, `Vʷ − B` is the combination with weights `1 − λᵢ`. -/
theorem moreGoods_fpeSet_foreign (A : Matrix (Fin M) (Fin N) ℝ) (D lam : Fin N → ℝ) :
    A *ᵥ D - ∑ i, (lam i * D i) • (fun k => A k i) =
      ∑ i, ((1 - lam i) * D i) • (fun k => A k i) := by
  rw [equation_3_26, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  ring_nf

/-- Feenstra, Figure 3.8, p. 87: the points of the chain from the home origin, `Σ_{i < j} Dᵢʷ aᵢ`,
lie in the FPE set (for `Dʷ ≥ 0`). -/
theorem moreGoods_chain_mem (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) (hD : 0 ≤ D)
    (j : ℕ) :
    A *ᵥ (fun i => if (i : ℕ) < j then D i else 0) ∈ moreGoodsFPESet A D := by
  refine ⟨_, fun i => ?_, fun i => ?_, rfl⟩
  · split_ifs
    · exact hD i
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hD i

/-- Feenstra, Figure 3.8, p. 87: the points of the chain from the foreign origin,
`Vʷ − Σ_{i < j} Dᵢʷ aᵢ`, lie in the FPE set (for `Dʷ ≥ 0`). -/
theorem moreGoods_chain_foreign_mem (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ)
    (hD : 0 ≤ D) (j : ℕ) :
    A *ᵥ D - A *ᵥ (fun i => if (i : ℕ) < j then D i else 0) ∈ moreGoodsFPESet A D := by
  refine ⟨fun i => if (i : ℕ) < j then 0 else D i, fun i => ?_, fun i => ?_, ?_⟩
  · simp only [Pi.zero_apply]
    split_ifs
    · exact le_rfl
    · exact hD i
  · simp only
    split_ifs
    · exact hD i
    · exact le_rfl
  · rw [← mulVec_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    split_ifs <;> ring

/-- Feenstra, p. 86: factor price equalisation on the FPE set. At break-even prices `p = w A`
(`w ≥ 0`) each country's GDP is its factor income at the common factor prices `w`, and the two
GDPs add up to the value `p · Dʷ` of world output. -/
theorem moreGoods_fpe_gdp (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) (V : Fin M → ℝ)
    (hV : V ∈ moreGoodsFPESet A D) (w : Fin M → ℝ) (hw : 0 ≤ w) :
    moreGoodsGDP A V (w ᵥ* A) = w ⬝ᵥ V ∧
      moreGoodsGDP A (A *ᵥ D - V) (w ᵥ* A) = w ⬝ᵥ (A *ᵥ D - V) ∧
      moreGoodsGDP A V (w ᵥ* A) + moreGoodsGDP A (A *ᵥ D - V) (w ᵥ* A) = (w ᵥ* A) ⬝ᵥ D := by
  obtain ⟨y, y', hy0, hy'0, hyV, hy'V, _⟩ := (moreGoods_fpeSet_iff A D V).1 hV
  have h1 := moreGoods_gdp_eq A V w hw y hy0 hyV
  have h2 := moreGoods_gdp_eq A (A *ᵥ D - V) w hw y' hy'0 hy'V
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, ← dotProduct_add, add_sub_cancel, dotProduct_mulVec]

/-- Feenstra, p. 86: inside the FPE set production is indeterminate. If `0 < y < Dʷ` produces
`B = A y` and there are more goods than factors, a whole segment `y + t z` (`z ≠ 0`) of other
home outputs also produces `B` with foreign output `Dʷ − y − t z` positive. -/
theorem moreGoods_fpeSet_indeterminate (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N)
    (D y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (hyD : ∀ i, y i < D i) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), A *ᵥ (y + t • z) = A *ᵥ y ∧
      ∀ i, 0 < (y + t • z) i ∧ (y + t • z) i < D i := by
  obtain ⟨z, hz0, hz⟩ := moreGoods_exists_ker A hMN
  refine ⟨z, hz0, ?_⟩
  have hc : ∀ i, ContinuousAt (fun t : ℝ => (y + t • z) i) 0 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hpos : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (y + t • z) i ∧ (y + t • z) i < D i := fun i =>
    (continuousAt_const.eventually_lt (hc i) (by simpa using hy i)).and
      ((hc i).eventually_lt continuousAt_const (by simpa using hyD i))
  refine (eventually_all.2 hpos).mono fun t ht => ⟨?_, ht⟩
  rw [mulVec_add, mulVec_smul, hz, smul_zero, add_zero]

/-- Feenstra, (3.27), p. 86: with as many goods as factors and `A` nonsingular, the coefficients
`B = A⁻¹` of the regression (3.10) satisfy `A B = I_M`. -/
theorem equation_3_27 (A : Matrix (Fin M) (Fin M) ℝ) (hA : IsUnit A.det) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A hA

/-- Production is determinate (Feenstra, p. 86): in every region `c` the output vector `Y_c` is
the only nonnegative output vector that fully employs that region's endowments `A Y_c`. -/
def moreGoodsDeterminate (A : Matrix (Fin M) (Fin N) ℝ) {C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ) :
    Prop :=
  ∀ c y, 0 ≤ y → A *ᵥ y = A *ᵥ (fun i => Y i c) → y = fun i => Y i c

/-- Feenstra, pp. 86–87 (the Bernstein–Weinstein identity, general regressors): if full employment
`A Y = V` holds exactly in every region and the regressors `X` contain the endowments (`V = E X`),
the OLS coefficients `B = Y Xᵀ (X Xᵀ)⁻¹` of outputs on `X` satisfy `A B = E`, whatever `N`. -/
theorem bernsteinWeinstein_identity_regressors {C K : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin C) ℝ) (X : Matrix (Fin K) (Fin C) ℝ) (E : Matrix (Fin M) (Fin K) ℝ)
    (hFE : A * Y = E * X) (hX : IsUnit (X * X.transpose).det) :
    A * (Y * X.transpose * (X * X.transpose)⁻¹) = E := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFE, Matrix.mul_assoc E, Matrix.mul_assoc E,
    mul_nonsing_inv _ hX, Matrix.mul_one]

/-- Feenstra, (3.27), pp. 86–87 (the Bernstein–Weinstein identity): if full employment `A Yᶜ = Vᶜ`
holds exactly in every region `c`, the OLS coefficients `B = Y Vᵀ (V Vᵀ)⁻¹` of the regression
(3.10) of outputs on endowments satisfy `A B = I_M` automatically, for any number `N` of goods and
whether or not production is determinate. -/
theorem bernsteinWeinstein_identity {C : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin C) ℝ) (V : Matrix (Fin M) (Fin C) ℝ) (hFE : A * Y = V)
    (hV : IsUnit (V * V.transpose).det) :
    A * (Y * V.transpose * (V * V.transpose)⁻¹) = 1 :=
  bernsteinWeinstein_identity_regressors A Y V 1 (by rw [hFE, Matrix.one_mul]) hV

/-- The regressor matrix of (3.10) with an intercept: a row of ones above the endowments. -/
def bernsteinWeinsteinRegressors {C : ℕ} (V : Matrix (Fin M) (Fin C) ℝ) :
    Matrix (Fin (M + 1)) (Fin C) ℝ :=
  Matrix.of fun r c => Fin.cases 1 (fun k => V k c) r

/-- Feenstra, pp. 86–87 (the Bernstein–Weinstein identity with an intercept): with exact full
employment, the OLS regression of outputs on a constant and the endowments has `A · intercept = 0`
and `A · slopes = I_M`. -/
theorem bernsteinWeinstein_identity_intercept {C : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin C) ℝ) (V : Matrix (Fin M) (Fin C) ℝ) (hFE : A * Y = V)
    (hX : IsUnit
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose).det) :
    let B := Y * (bernsteinWeinsteinRegressors V).transpose *
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose)⁻¹
    (∀ k, (A * B) k 0 = 0) ∧ ∀ k l, (A * B) k l.succ = (1 : Matrix (Fin M) (Fin M) ℝ) k l := by
  intro B
  let E : Matrix (Fin M) (Fin (M + 1)) ℝ := Matrix.of fun k r => if r = k.succ then 1 else 0
  have hVE : V = E * bernsteinWeinsteinRegressors V := by
    ext k c
    simp only [E, bernsteinWeinsteinRegressors, Matrix.mul_apply, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.cases_succ]
  have h := bernsteinWeinstein_identity_regressors A Y _ E (by rw [hFE, ← hVE]) hX
  refine ⟨fun k => ?_, fun k l => ?_⟩
  · change (A * (Y * (bernsteinWeinsteinRegressors V).transpose *
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose)⁻¹)) k 0 = 0
    rw [h]
    simp [E, (Fin.succ_ne_zero k).symm]
  · change (A * (Y * (bernsteinWeinsteinRegressors V).transpose *
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose)⁻¹)) k l.succ =
      _
    rw [h]
    simp [E, Matrix.one_apply, eq_comm]

/-- Feenstra, pp. 86–87 (correction): with more goods than factors and exact full employment in
every region, the test (3.27) always passes, `A B = I_M`, while production is indeterminate as soon
as one region produces every good. -/
theorem bernsteinWeinstein_test_uninformative {C : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (hMN : M < N) (Y : Matrix (Fin N) (Fin C) ℝ) (V : Matrix (Fin M) (Fin C) ℝ)
    (hFE : A * Y = V) (hV : IsUnit (V * V.transpose).det) (c : Fin C) (hc : ∀ i, 0 < Y i c) :
    A * (Y * V.transpose * (V * V.transpose)⁻¹) = 1 ∧ ¬ moreGoodsDeterminate A Y := by
  refine ⟨bernsteinWeinstein_identity A Y V hFE hV, fun hdet => ?_⟩
  obtain ⟨z, hz0, hev⟩ := moreGoods_outputs_indeterminate A hMN (A *ᵥ fun i => Y i c)
    (fun i => Y i c) hc rfl
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hA, hpos⟩ := hball ht
  have heq := hdet c _ (fun i => (hpos i).le) hA
  apply hz0
  have h2 : (ε / 2) • z = 0 := by
    have := congrArg (fun u => u - fun i => Y i c) heq
    simpa using this
  exact (smul_eq_zero.1 h2).resolve_left (by positivity)

/-- Feenstra, p. 86, as printed: a failure of the restrictions (3.27) is read as evidence of
indeterminate production, i.e. the test presumes that `A B = I_M` reveals determinacy. False:
two factors, three goods, two regions with exact full employment pass the test while production
is indeterminate. -/
theorem bernsteinWeinstein_test_printed_false :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ),
      IsUnit ((A * Y) * (A * Y).transpose).det →
      A * (Y * (A * Y).transpose * ((A * Y) * (A * Y).transpose)⁻¹) = 1 →
      moreGoodsDeterminate A Y := by
  intro h
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 1; 1, 2, 3]
  let Y : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, 2; 1, 3]
  have hV : IsUnit ((A * Y) * (A * Y).transpose).det := by
    rw [isUnit_iff_ne_zero]
    simp only [A, Y, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hu := bernsteinWeinstein_test_uninformative A (by norm_num) Y (A * Y) rfl hV 0
    (fun i => by fin_cases i <;> simp [Y])
  exact hu.2 (h A Y hV hu.1)

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Heckscher–Ohlin model with a continuum of goods (Feenstra, Chapter 3, pp. 88–93)

Dornbusch, Fischer and Samuelson (1980). Goods `z ∈ [0, 1]`, unit costs `c(w, r, z)` with
labour and capital requirements `a_L`, `a_K`; no factor-intensity reversals means
`a_K(w, r, z)/a_L(w, r, z)` is nondecreasing in `z` at every factor price.

* (3.29) unit cost as a minimum (`hoContinuumUnitCost`), computed for a Leontief technology
  (`hoContinuumUnitCost_leontief`), which serves as the instance for every hypothesis below.
* (3.30)–(3.31): Cobb–Douglas demand `α(z) I/p(z)` exhausts the budget and maximises
  `∫ α ln y` (`equation_3_30_budget`, `equation_3_30`); autarky outputs (3.31) and relative
  factor demand (3.32), both depending only on `w/r` (`equation_3_31`, `equation_3_32`,
  `footnote_20_output`, `footnote_20`).
* (3.31′): under FPE, outputs are indeterminate: any reallocation `d` with zero factor
  content preserves every equilibrium condition (`equation_3_31_prime_indeterminate`), and such
  a nonzero `d` exists (`equation_3_31_prime_instance`).
* (3.33) `p(z) = min {c(w,r,z), c(w*,r*,z)}` (`hoContinuumPrice`).
* **Single crossing** (p. 91, where the book only says it "expects" it): with Shephard's lemma,
  homogeneity and no FIR, `w/r < w*/r*` makes `z ↦ c(w,r,z)/c(w*,r*,z)` nondecreasing, strictly
  with strict FIR (`hoContinuum_singleCrossing`, `hoContinuum_singleCrossing_strict`); hence the
  cost curves cross at most once (`hoContinuum_crossing_unique`). A crossing exists because a
  country with positive labour must be cheapest somewhere (`hoContinuum_cheapest_somewhere`,
  `hoContinuum_crossing_exists`). With only weakly no FIR, "at most once" and the strict chain
  are false (`hoContinuum_crossing_unique_printed_false`,
  `hoContinuum_chain_strict_printed_false`, using `hoContinuumTechnology_uniform`).
* Specialisation (3.33)–(3.34a,b): Home makes `[0, z*)`, Foreign `(z*, 1]`
  (`hoContinuum_specialisation`, `equation_3_33_home`, `equation_3_34a`, `equation_3_34b`).
* (3.35a,b) relative labour demand on the produced range, with world income cancelling
  (`equation_3_35a`, `equation_3_35b`, `hoContinuum_relDemand_scale`); Figure 3.11: `D(z*)` is
  nonincreasing in `z*` (`figure_3_11_antitone`).
* (3.36) trade balance from income = value of output (`hoContinuum_income_eq_output_value`,
  `equation_3_36`).
* p. 93, the chain of factor intensities: every Home good is more labour intensive than every
  Foreign good (`hoContinuum_chain`, `hoContinuum_chain_strict`).
-/

namespace Feenstra.ManyGoodsFactors

open Set

/-! ### Technology: (3.28)–(3.29) -/

/-- Feenstra, unit-cost function (3.29), p. 88: `c(w, r, z) = min {wL + rK : L, K ≥ 0,
f(L, K, z) ≥ 1}` for the production function (3.28) of good `z` (as an infimum). -/
noncomputable def hoContinuumUnitCost (f : ℝ → ℝ → ℝ → ℝ) (w r z : ℝ) : ℝ :=
  sInf {x | ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ 1 ≤ f L K z ∧ x = w * L + r * K}

/-- A Leontief technology for the continuum, `f(L, K, z) = min {L, K/(1 + z)}`: one unit of
labour and `1 + z` units of capital per unit of good `z`, so goods are ranked by capital
intensity. -/
noncomputable def hoContinuumLeontief (L K z : ℝ) : ℝ := min L (K / (1 + z))

/-- The Leontief unit cost `c(w, r, z) = w + r(1 + z)`. -/
def hoContinuumLeontiefCost (w r z : ℝ) : ℝ := w + r * (1 + z)

/-- Feenstra (3.28), p. 88: the Leontief technology is linearly homogeneous in `(L, K)`. -/
theorem hoContinuumLeontief_hom {L K z t : ℝ} (ht : 0 ≤ t) :
    hoContinuumLeontief (t * L) (t * K) z = t * hoContinuumLeontief L K z := by
  unfold hoContinuumLeontief
  rw [mul_div_assoc, mul_min_of_nonneg _ _ ht]

/-- Feenstra (3.29), p. 88, for the Leontief technology: the minimum unit cost is
`w + r(1 + z)`. -/
theorem hoContinuumUnitCost_leontief {w r z : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    hoContinuumUnitCost hoContinuumLeontief w r z = hoContinuumLeontiefCost w r z := by
  unfold hoContinuumUnitCost hoContinuumLeontiefCost
  have hz1 : 0 < 1 + z := by linarith
  apply IsLeast.csInf_eq
  refine ⟨⟨1, 1 + z, zero_le_one, hz1.le, ?_, by ring⟩, ?_⟩
  · simp [hoContinuumLeontief, div_self hz1.ne']
  · rintro x ⟨L, K, -, -, hf, rfl⟩
    have hL : 1 ≤ L := le_trans hf (min_le_left _ _)
    have hK : 1 ≤ K / (1 + z) := le_trans hf (min_le_right _ _)
    rw [le_div_iff₀ hz1, one_mul] at hK
    nlinarith

/-! ### Autarky: (3.30)–(3.32) -/

/-- Feenstra (3.30), p. 88: Cobb–Douglas utility `ln U = ∫₀¹ α(z) ln y(z) dz`. -/
noncomputable def hoContinuumLogUtility (α y : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, α z * Real.log (y z)

/-- Feenstra p. 89: Cobb–Douglas demand, the constant share `α(z)` of income `I` spent on good
`z` at price `p(z)`: `y(z) = α(z) I/p(z)`. -/
noncomputable def hoContinuumDemand (α p : ℝ → ℝ) (I z : ℝ) : ℝ := α z * I / p z

/-- Feenstra p. 89: Cobb–Douglas demand exhausts the budget, `∫₀¹ p(z) y(z) dz = I`, when
`∫₀¹ α = 1`. -/
theorem equation_3_30_budget {α p : ℝ → ℝ} {I : ℝ} (hp : ∀ z ∈ Icc (0 : ℝ) 1, p z ≠ 0)
    (hα : ∫ z in (0 : ℝ)..1, α z = 1) :
    ∫ z in (0 : ℝ)..1, p z * hoContinuumDemand α p I z = I := by
  have e : EqOn (fun z => p z * hoContinuumDemand α p I z) (fun z => I * α z) (uIcc 0 1) := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    simp only [hoContinuumDemand]
    field_simp [hp z hz]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, hα, mul_one]

/-- Pointwise Gibbs inequality behind (3.30): `α ln y' − α ln y ≤ p y'/I − α` when `y` is the
Cobb–Douglas demand. -/
theorem hoContinuum_gibbs_pointwise {a p I y' : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hI : 0 < I)
    (hy' : 0 < y') :
    a * Real.log y' - a * Real.log (a * I / p) ≤ p * y' / I - a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, sub_zero, zero_div, Real.log_zero]
    positivity
  · have hy : 0 < a * I / p := by positivity
    have key := Real.log_le_sub_one_of_pos (div_pos hy' hy)
    rw [Real.log_div hy'.ne' hy.ne'] at key
    have e : y' / (a * I / p) = p * y' / I / a := by field_simp
    rw [e] at key
    have := mul_le_mul_of_nonneg_left key h.le
    have e2 : a * (p * y' / I / a - 1) = p * y' / I - a := by field_simp
    nlinarith [this, e2]

/-- Feenstra (3.30)–(3.31), pp. 88–89: Cobb–Douglas demand `y(z) = α(z) I/p(z)` maximises
`∫₀¹ α ln y` among all positive consumption schedules `y'` costing at most `I`. -/
theorem equation_3_30 {α p y' : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hα0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ α z) (hp : ∀ z ∈ Icc (0 : ℝ) 1, 0 < p z)
    (hy' : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y' z) (hα : ∫ z in (0 : ℝ)..1, α z = 1)
    (hbudget : ∫ z in (0 : ℝ)..1, p z * y' z ≤ I)
    (hi1 : IntervalIntegrable (fun z => α z * Real.log (y' z)) MeasureTheory.volume 0 1)
    (hi2 : IntervalIntegrable (fun z => α z * Real.log (hoContinuumDemand α p I z))
      MeasureTheory.volume 0 1)
    (hi3 : IntervalIntegrable (fun z => p z * y' z) MeasureTheory.volume 0 1)
    (hi4 : IntervalIntegrable α MeasureTheory.volume 0 1) :
    hoContinuumLogUtility α y' ≤ hoContinuumLogUtility α (hoContinuumDemand α p I) := by
  unfold hoContinuumLogUtility
  have hmono : ∫ z in (0 : ℝ)..1, (α z * Real.log (y' z) -
      α z * Real.log (hoContinuumDemand α p I z)) ≤
      ∫ z in (0 : ℝ)..1, (p z * y' z / I - α z) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hi1.sub hi2) ((hi3.div_const I).sub hi4)
    intro z hz
    exact hoContinuum_gibbs_pointwise (hα0 z hz) (hp z hz) hI (hy' z hz)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_sub (hi3.div_const I) hi4,
    intervalIntegral.integral_div, hα] at hmono
  have : (∫ z in (0 : ℝ)..1, p z * y' z) / I ≤ 1 := by rwa [div_le_one hI]
  linarith

/-- Feenstra (3.31), p. 89: autarky output of good `z`, demand at the price `p(z) = c(w, r, z)`
with income `wL + rK`. -/
noncomputable def hoContinuumAutarkyOutput (c : ℝ → ℝ → ℝ → ℝ) (α : ℝ → ℝ) (L K w r z : ℝ) :
    ℝ :=
  hoContinuumDemand α (c w r) (w * L + r * K) z

/-- Feenstra (3.31), p. 89: in autarky, with `p(z) = c(w, r, z)` and `∫₀¹ α = 1`, the value of
output equals national income, `∫₀¹ c(w, r, z) y(z) dz = wL + rK`. -/
theorem equation_3_31 {c : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ} {L K w r : ℝ}
    (hc : ∀ z ∈ Icc (0 : ℝ) 1, c w r z ≠ 0) (hα : ∫ z in (0 : ℝ)..1, α z = 1) :
    ∫ z in (0 : ℝ)..1, c w r z * hoContinuumAutarkyOutput c α L K w r z = w * L + r * K :=
  equation_3_30_budget hc hα

/-- Feenstra (3.32), p. 89, and (3.35a,b), p. 92: relative labour demand of a range `[a, b]` of
goods produced in quantities `y`, `∫ₐᵇ a_L y / ∫ₐᵇ a_K y`. -/
noncomputable def hoContinuumRelDemand (aL aK y : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ z in a..b, aL z * y z) / ∫ z in a..b, aK z * y z

/-- Feenstra (3.32), p. 89: full employment of both factors gives the relative condition
`L/K = ∫₀¹ a_L y / ∫₀¹ a_K y`. -/
theorem equation_3_32 {aL aK y : ℝ → ℝ} {L K : ℝ}
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    L / K = hoContinuumRelDemand aL aK y 0 1 := by
  rw [hoContinuumRelDemand, hL, hK]

/-- Feenstra fn 20, p. 89: with `c` homogeneous of degree one in `(w, r)`, the autarky output
(3.31) depends only on `w/r`. -/
theorem footnote_20_output {c : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ} {L K w r t z : ℝ} (ht : 0 < t)
    (hc : c (t * w) (t * r) z = t * c w r z) :
    hoContinuumAutarkyOutput c α L K (t * w) (t * r) z =
      hoContinuumAutarkyOutput c α L K w r z := by
  unfold hoContinuumAutarkyOutput hoContinuumDemand
  rw [hc]
  rcases eq_or_ne (c w r z) 0 with h | h
  · simp [h]
  · field_simp

/-- Feenstra fn 20, p. 89: with `c` homogeneous of degree one and `a_L`, `a_K` homogeneous of
degree zero in `(w, r)`, the right side of (3.32) after substituting (3.31) depends only on
`w/r`, so (3.32) is one equation in the autarky factor-price ratio. -/
theorem footnote_20 {c aL aK : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ} {L K w r t : ℝ} (ht : 0 < t)
    (hc : ∀ z, c (t * w) (t * r) z = t * c w r z)
    (haL : ∀ z, aL (t * w) (t * r) z = aL w r z) (haK : ∀ z, aK (t * w) (t * r) z = aK w r z) :
    hoContinuumRelDemand (aL (t * w) (t * r)) (aK (t * w) (t * r))
        (hoContinuumAutarkyOutput c α L K (t * w) (t * r)) 0 1 =
      hoContinuumRelDemand (aL w r) (aK w r) (hoContinuumAutarkyOutput c α L K w r) 0 1 := by
  unfold hoContinuumRelDemand
  simp only [haL, haK, footnote_20_output ht (hc _)]

/-! ### Factor price equalisation: (3.31′) -/

/-- Feenstra (3.31′), p. 89: under factor price equalisation the outputs are indeterminate. If
`(y, y*)` satisfies world goods-market clearing (3.31′) and full employment (3.32) in both
countries, then so does `(y + d, y* − d)` for any reallocation `d` with zero labour and capital
content. -/
theorem equation_3_31_prime_indeterminate {aL aK c α y yS d : ℝ → ℝ} {L K LS KS IW : ℝ}
    (hW : ∀ z ∈ Icc (0 : ℝ) 1, y z + yS z = α z * IW / c z)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K)
    (hLS : ∫ z in (0 : ℝ)..1, aL z * yS z = LS) (hKS : ∫ z in (0 : ℝ)..1, aK z * yS z = KS)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (iLS : IntervalIntegrable (fun z => aL z * yS z) MeasureTheory.volume 0 1)
    (iKS : IntervalIntegrable (fun z => aK z * yS z) MeasureTheory.volume 0 1)
    (idL : IntervalIntegrable (fun z => aL z * d z) MeasureTheory.volume 0 1)
    (idK : IntervalIntegrable (fun z => aK z * d z) MeasureTheory.volume 0 1)
    (hdL : ∫ z in (0 : ℝ)..1, aL z * d z = 0) (hdK : ∫ z in (0 : ℝ)..1, aK z * d z = 0) :
    (∀ z ∈ Icc (0 : ℝ) 1, (y z + d z) + (yS z - d z) = α z * IW / c z) ∧
      ∫ z in (0 : ℝ)..1, aL z * (y z + d z) = L ∧ ∫ z in (0 : ℝ)..1, aK z * (y z + d z) = K ∧
      ∫ z in (0 : ℝ)..1, aL z * (yS z - d z) = LS ∧
      ∫ z in (0 : ℝ)..1, aK z * (yS z - d z) = KS := by
  refine ⟨fun z hz => by rw [← hW z hz]; ring, ?_, ?_, ?_, ?_⟩
  · simp only [mul_add]; rw [intervalIntegral.integral_add iL idL, hL, hdL, add_zero]
  · simp only [mul_add]; rw [intervalIntegral.integral_add iK idK, hK, hdK, add_zero]
  · simp only [mul_sub]; rw [intervalIntegral.integral_sub iLS idL, hLS, hdL, sub_zero]
  · simp only [mul_sub]; rw [intervalIntegral.integral_sub iKS idK, hKS, hdK, sub_zero]

/-- Feenstra (3.31′), p. 89, instance: with the Leontief requirements `a_L = 1`, `a_K = 1 + z`
the reallocation `d(z) = 6z² − 6z + 1` has zero labour and capital content and is nonzero, and
`y ± d` stays nonnegative for `y(z) = 3/(2 + z)` (half the integrated-equilibrium output when
`w = r = 1`, `α = 1` and world income is `6`), so the outputs are not determined. -/
theorem equation_3_31_prime_instance :
    (∫ z in (0 : ℝ)..1, (1 : ℝ) * (6 * z ^ 2 - 6 * z + 1)) = 0 ∧
      (∫ z in (0 : ℝ)..1, (1 + z) * (6 * z ^ 2 - 6 * z + 1)) = 0 ∧
      (6 * (0 : ℝ) ^ 2 - 6 * 0 + 1) ≠ 0 ∧
      ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ 3 / (2 + z) + (6 * z ^ 2 - 6 * z + 1) ∧
        0 ≤ 3 / (2 + z) - (6 * z ^ 2 - 6 * z + 1) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · simp only [one_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · have e : (fun z : ℝ => (1 + z) * (6 * z ^ 2 - 6 * z + 1)) =
        fun z => 6 * z ^ 3 - 5 * z + 1 := by
      funext z
      ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · rintro z ⟨h0, h1⟩
    have hy : 1 ≤ 3 / (2 + z) := by rw [le_div_iff₀ (by linarith)]; linarith
    constructor <;> nlinarith [sq_nonneg (z - 1 / 2)]

/-! ### The technology assumptions and their Leontief instance -/

/-- Feenstra pp. 88–91: the assumptions on the unit costs `c(w, r, z)` of the continuum, with
labour and capital requirements `a_L`, `a_K`, for goods `z ∈ [0, 1]` and factor prices
`w, r > 0`: homogeneity of degree one (fn 20), Shephard's lemma `∂c/∂w = a_L`, Euler's identity
`c = w a_L + r a_K`, cost minimality (the bundle chosen at `(w, r)` is feasible at any other
prices), positive requirements, and no factor-intensity reversals (`a_K/a_L` nondecreasing in
`z`). -/
structure HOContinuumTechnology (c aL aK : ℝ → ℝ → ℝ → ℝ) : Prop where
  hom : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y t : ℝ, 0 < x → 0 < y → 0 < t →
    c (t * x) (t * y) z = t * c x y z
  shephard : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y →
    HasDerivAt (fun s => c s y z) (aL x y z) x
  euler : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → c x y z = x * aL x y z + y * aK x y z
  costMin : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y x' y' : ℝ, 0 < x → 0 < y → 0 < x' → 0 < y' →
    c x' y' z ≤ x' * aL x y z + y' * aK x y z
  aL_pos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < aL x y z
  aK_pos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < aK x y z
  fir : ∀ x y : ℝ, 0 < x → 0 < y → MonotoneOn (fun z => aK x y z / aL x y z) (Icc 0 1)

/-- The Leontief technology `c = w + r(1 + z)`, `a_L = 1`, `a_K = 1 + z` satisfies every
assumption of `HOContinuumTechnology`. -/
theorem hoContinuumTechnology_leontief :
    HOContinuumTechnology hoContinuumLeontiefCost (fun _ _ _ => 1) (fun _ _ z => 1 + z) where
  hom := by intro z _ x y t _ _ _; simp only [hoContinuumLeontiefCost]; ring
  shephard := by
    intro z _ x y _ _
    simpa [hoContinuumLeontiefCost] using (hasDerivAt_id x).add_const (y * (1 + z))
  euler := by intro z _ x y _ _; simp [hoContinuumLeontiefCost]
  costMin := by intro z _ x y x' y' _ _ _ _; simp [hoContinuumLeontiefCost]
  aL_pos := by intro z _ x y _ _; norm_num
  aK_pos := by intro z hz x y _ _; linarith [hz.1]
  fir := by
    intro x y _ _ a _ b _ hab
    simp only [div_one]
    linarith

/-- The Leontief technology has strictly no factor-intensity reversals: `a_K/a_L = 1 + z` is
strictly increasing. -/
theorem hoContinuumTechnology_leontief_strictFIR (x y : ℝ) :
    StrictMonoOn (fun z => (fun _ _ z => (1 : ℝ) + z) x y z / (fun _ _ _ => (1 : ℝ)) x y z)
      (Icc (0 : ℝ) 1) := by
  intro a _ b _ hab
  simp only [div_one]
  linarith

/-! ### Single crossing of the unit-cost curves (p. 91) -/

/-- Feenstra p. 91, the step the book only "expects": for two goods with unit costs `g₁`, `g₂`
(at rental one) and labour requirements `a₁`, `a₂ = g'`, if good 2 is at least as capital
intensive as good 1 (`a_K/a_L` larger, with `a_K = g − t a_L`), then `g₂/g₁` is nonincreasing in
the wage–rental ratio `t`. -/
theorem hoContinuum_costRatio_antitoneOn {g₁ g₂ a₁ a₂ : ℝ → ℝ}
    (hd₁ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₁ (a₁ t) t)
    (hd₂ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₂ (a₂ t) t) (hg₁ : ∀ t ∈ Ioi (0 : ℝ), 0 < g₁ t)
    (hFIR : ∀ t ∈ Ioi (0 : ℝ), a₂ t * (g₁ t - t * a₁ t) ≤ (g₂ t - t * a₂ t) * a₁ t) :
    AntitoneOn (fun t => g₂ t / g₁ t) (Ioi 0) := by
  have hD : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => g₂ s / g₁ s)
      ((a₂ t * g₁ t - g₂ t * a₁ t) / g₁ t ^ 2) t :=
    fun t ht => (hd₂ t ht).div (hd₁ t ht) (hg₁ t ht).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hD t ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith [hFIR t ht]

/-- Strict version of `hoContinuum_costRatio_antitoneOn`: if good 2 is strictly more capital
intensive, `g₂/g₁` is strictly decreasing in `t`. -/
theorem hoContinuum_costRatio_strictAntiOn {g₁ g₂ a₁ a₂ : ℝ → ℝ}
    (hd₁ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₁ (a₁ t) t)
    (hd₂ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₂ (a₂ t) t) (hg₁ : ∀ t ∈ Ioi (0 : ℝ), 0 < g₁ t)
    (hFIR : ∀ t ∈ Ioi (0 : ℝ), a₂ t * (g₁ t - t * a₁ t) < (g₂ t - t * a₂ t) * a₁ t) :
    StrictAntiOn (fun t => g₂ t / g₁ t) (Ioi 0) := by
  have hD : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => g₂ s / g₁ s)
      ((a₂ t * g₁ t - g₂ t * a₁ t) / g₁ t ^ 2) t :=
    fun t ht => (hd₂ t ht).div (hd₁ t ht) (hg₁ t ht).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hD t ht).deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos (hg₁ t ht) 2)
    nlinarith [hFIR t ht]

/-- Homogeneity: `c(w, r, z) = r c(w/r, 1, z)`. -/
theorem hoContinuum_cost_eq_rental_mul {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK) {z w r : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (hr : 0 < r) : c w r z = r * c (w / r) 1 z := by
  have h := T.hom z hz (w / r) 1 r (div_pos hw hr) one_pos hr
  rwa [mul_div_cancel₀ w hr.ne', mul_one] at h

/-- Unit costs are positive (Euler's identity with positive requirements). -/
theorem hoContinuum_cost_pos {c aL aK : ℝ → ℝ → ℝ → ℝ} (T : HOContinuumTechnology c aL aK)
    {z w r : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : 0 < w) (hr : 0 < r) : 0 < c w r z := by
  rw [T.euler z hz w r hw hr]
  have := T.aL_pos z hz w r hw hr
  have := T.aK_pos z hz w r hw hr
  positivity

/-- The cross-multiplied comparison behind the single crossing: from the ratio of costs at
rental one being nonincreasing in the wage–rental ratio, the ratio of Home to Foreign costs is
nondecreasing in `z`. -/
theorem hoContinuum_ratio_le_of_scaled {A B A' B' r rS : ℝ} (hr : 0 < r) (hrS : 0 < rS)
    (hA : 0 < A) (hB : 0 < B) (hB' : 0 < B') (key : B' / B ≤ A' / A) :
    r * A / (rS * B) ≤ r * A' / (rS * B') := by
  rw [div_le_div_iff₀ hB hA] at key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (mul_pos hr hrS).le
  nlinarith [this]

/-- Strict version of `hoContinuum_ratio_le_of_scaled`. -/
theorem hoContinuum_ratio_lt_of_scaled {A B A' B' r rS : ℝ} (hr : 0 < r) (hrS : 0 < rS)
    (hA : 0 < A) (hB : 0 < B) (hB' : 0 < B') (key : B' / B < A' / A) :
    r * A / (rS * B) < r * A' / (rS * B') := by
  rw [div_lt_div_iff₀ hB hA] at key
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_lt_mul_of_pos_left key (mul_pos hr hrS)
  nlinarith [this]

/-- Feenstra p. 91, **single crossing** (proved here; the book only says it "expects" it and
cites Feenstra–Hanson 1996): with no factor-intensity reversals and Home relatively labour
abundant, `w/r < w*/r*`, the relative unit cost `c(w, r, z)/c(w*, r*, z)` is nondecreasing in
`z` on `[0, 1]`. The proof differentiates `c(t, 1, z')/c(t, 1, z)` in the wage–rental ratio `t`
(Shephard's lemma) and integrates from `w/r` to `w*/r*`. -/
theorem hoContinuum_singleCrossing {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK) {w r wS rS : ℝ} (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS)
    (hrS : 0 < rS) (hω : w / r < wS / rS) :
    MonotoneOn (fun z => c w r z / c wS rS z) (Icc 0 1) := by
  intro z hz z' hz' hzz'
  simp only
  have hω0 : 0 < w / r := div_pos hw hr
  have hωS0 : 0 < wS / rS := div_pos hwS hrS
  have hanti : AntitoneOn (fun t => c t 1 z' / c t 1 z) (Ioi 0) := by
    apply hoContinuum_costRatio_antitoneOn (a₁ := fun t => aL t 1 z) (a₂ := fun t => aL t 1 z')
    · exact fun t ht => T.shephard z hz t 1 ht one_pos
    · exact fun t ht => T.shephard z' hz' t 1 ht one_pos
    · exact fun t ht => hoContinuum_cost_pos T hz ht one_pos
    · intro t ht
      have hf := T.fir t 1 ht one_pos hz hz' hzz'
      simp only at hf
      rw [div_le_div_iff₀ (T.aL_pos z hz t 1 ht one_pos) (T.aL_pos z' hz' t 1 ht one_pos)] at hf
      have e1 := T.euler z hz t 1 ht one_pos
      have e2 := T.euler z' hz' t 1 ht one_pos
      rw [e1, e2]
      nlinarith [hf]
  have key := hanti (mem_Ioi.2 hω0) (mem_Ioi.2 hωS0) hω.le
  simp only at key
  rw [hoContinuum_cost_eq_rental_mul T hz hw hr, hoContinuum_cost_eq_rental_mul T hz hwS hrS,
    hoContinuum_cost_eq_rental_mul T hz' hw hr, hoContinuum_cost_eq_rental_mul T hz' hwS hrS]
  exact hoContinuum_ratio_le_of_scaled hr hrS (hoContinuum_cost_pos T hz hω0 one_pos)
    (hoContinuum_cost_pos T hz hωS0 one_pos) (hoContinuum_cost_pos T hz' hωS0 one_pos) key

/-- Feenstra p. 91, single crossing, strict form: if `a_K/a_L` is strictly increasing in `z`
(strictly no factor-intensity reversals) and `w/r < w*/r*`, then `c(w, r, z)/c(w*, r*, z)` is
strictly increasing on `[0, 1]`. -/
theorem hoContinuum_singleCrossing_strict {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK)
    (hFIR : ∀ x y : ℝ, 0 < x → 0 < y → StrictMonoOn (fun z => aK x y z / aL x y z) (Icc 0 1))
    {w r wS rS : ℝ} (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS)
    (hω : w / r < wS / rS) :
    StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1) := by
  intro z hz z' hz' hzz'
  simp only
  have hω0 : 0 < w / r := div_pos hw hr
  have hωS0 : 0 < wS / rS := div_pos hwS hrS
  have hanti : StrictAntiOn (fun t => c t 1 z' / c t 1 z) (Ioi 0) := by
    apply hoContinuum_costRatio_strictAntiOn (a₁ := fun t => aL t 1 z)
      (a₂ := fun t => aL t 1 z')
    · exact fun t ht => T.shephard z hz t 1 ht one_pos
    · exact fun t ht => T.shephard z' hz' t 1 ht one_pos
    · exact fun t ht => hoContinuum_cost_pos T hz ht one_pos
    · intro t ht
      have hf := hFIR t 1 ht one_pos hz hz' hzz'
      simp only at hf
      rw [div_lt_div_iff₀ (T.aL_pos z hz t 1 ht one_pos) (T.aL_pos z' hz' t 1 ht one_pos)] at hf
      have e1 := T.euler z hz t 1 ht one_pos
      have e2 := T.euler z' hz' t 1 ht one_pos
      rw [e1, e2]
      nlinarith [hf]
  have key := hanti (mem_Ioi.2 hω0) (mem_Ioi.2 hωS0) hω
  simp only at key
  rw [hoContinuum_cost_eq_rental_mul T hz hw hr, hoContinuum_cost_eq_rental_mul T hz hwS hrS,
    hoContinuum_cost_eq_rental_mul T hz' hw hr, hoContinuum_cost_eq_rental_mul T hz' hwS hrS]
  exact hoContinuum_ratio_lt_of_scaled hr hrS (hoContinuum_cost_pos T hz hω0 one_pos)
    (hoContinuum_cost_pos T hz hωS0 one_pos) (hoContinuum_cost_pos T hz' hωS0 one_pos) key

/-- Non-vacuity of the single-crossing theorem: for the Leontief technology with
`(w, r) = (1, 1)` and `(w*, r*) = (2, 1)`, the relative cost `(2 + z)/(3 + z)` is strictly
increasing. -/
theorem hoContinuum_singleCrossing_instance :
    StrictMonoOn (fun z => hoContinuumLeontiefCost 1 1 z / hoContinuumLeontiefCost 2 1 z)
      (Icc 0 1) :=
  hoContinuum_singleCrossing_strict hoContinuumTechnology_leontief
    (fun x y _ _ => hoContinuumTechnology_leontief_strictFIR x y) one_pos one_pos two_pos one_pos
    (by norm_num)

/-- Feenstra p. 91: the loci `CC` and `C*C*` cross at most once: under strict single crossing,
two goods with equal Home and Foreign costs coincide. -/
theorem hoContinuum_crossing_unique {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS z₁ z₂ : ℝ}
    (hmono : StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1))
    (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c wS rS z) (h₁ : z₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : z₂ ∈ Icc (0 : ℝ) 1) (e₁ : c w r z₁ = c wS rS z₁) (e₂ : c w r z₂ = c wS rS z₂) :
    z₁ = z₂ := by
  apply hmono.injOn h₁ h₂
  simp only
  rw [e₁, e₂, div_self (hpos z₁ h₁).ne', div_self (hpos z₂ h₂).ne']

/-- Feenstra pp. 91–92: given the crossing good `z*` (`c(w, r, z*) = c(w*, r*, z*)`) and strict
single crossing, Home is strictly cheaper on `[0, z*)` and Foreign strictly cheaper on
`(z*, 1]`. -/
theorem hoContinuum_specialisation {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS zS : ℝ}
    (hmono : StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1))
    (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c wS rS z) (hzS : zS ∈ Icc (0 : ℝ) 1)
    (eS : c w r zS = c wS rS zS) :
    (∀ z ∈ Icc (0 : ℝ) 1, z < zS → c w r z < c wS rS z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, zS < z → c wS rS z < c w r z) := by
  have h1 : c w r zS / c wS rS zS = 1 := by rw [eS, div_self (hpos zS hzS).ne']
  constructor
  · intro z hz hlt
    have := hmono hz hzS hlt
    simp only [h1] at this
    rwa [div_lt_one (hpos z hz)] at this
  · intro z hz hlt
    have := hmono hzS hz hlt
    simp only [h1] at this
    rwa [one_lt_div (hpos z hz)] at this

/-- A technology with no factor-intensity reversals only in the weak sense: every good has
`a_L = a_K = 1`, so `c(w, r, z) = w + r`. It satisfies `HOContinuumTechnology`. -/
theorem hoContinuumTechnology_uniform :
    HOContinuumTechnology (fun w r _ => w + r) (fun _ _ _ => 1) (fun _ _ _ => 1) where
  hom := by intro z _ x y t _ _ _; ring
  shephard := by
    intro z _ x y _ _
    simpa using (hasDerivAt_id x).add_const y
  euler := by intro z _ x y _ _; ring
  costMin := by intro z _ x y x' y' _ _ _ _; simp
  aL_pos := by intro z _ x y _ _; norm_num
  aK_pos := by intro z _ x y _ _; norm_num
  fir := by intro x y _ _ a _ b _ _; simp

/-- Feenstra p. 91, "the loci C*C* and CC can intersect at most once", is false under the
book's assumption that `a_K/a_L` is merely nondecreasing in `z`: for the uniform technology
`c = w + r` (which satisfies `HOContinuumTechnology`), with `w/r = 1/3 < 3 = w*/r*`, Home and
Foreign costs coincide at every good, and every good has the same labour intensity at both
factor prices, so the strict chain on p. 93 fails as well. Strict monotonicity of `a_K/a_L`
(`hoContinuum_singleCrossing_strict`, `hoContinuum_chain_strict`) is needed. -/
theorem hoContinuum_crossing_unique_printed_false :
    ¬ ∀ (c aL aK : ℝ → ℝ → ℝ → ℝ), HOContinuumTechnology c aL aK → ∀ w r wS rS : ℝ,
      0 < w → 0 < r → 0 < wS → 0 < rS → w / r < wS / rS →
      ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1,
        c w r z₁ = c wS rS z₁ → c w r z₂ = c wS rS z₂ → z₁ = z₂ := by
  intro h
  have := h _ _ _ hoContinuumTechnology_uniform 1 3 3 1 one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) 0 (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Feenstra p. 93: with only weakly no factor-intensity reversals, the strict chain ("a higher
labour/capital ratio") is false: for the uniform technology the Home good `0` and the Foreign
good `1` have the same labour–capital ratio. -/
theorem hoContinuum_chain_strict_printed_false :
    ¬ ∀ (c aL aK : ℝ → ℝ → ℝ → ℝ), HOContinuumTechnology c aL aK → ∀ w r wS rS z z' : ℝ,
      0 < w → 0 < r → 0 < wS → 0 < rS → w / r < wS / rS → z ∈ Icc (0 : ℝ) 1 →
      z' ∈ Icc (0 : ℝ) 1 → z < z' → aL wS rS z' / aK wS rS z' < aL w r z / aK w r z := by
  intro h
  have := h _ _ _ hoContinuumTechnology_uniform 1 3 3 1 0 1 one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
  norm_num at this

/-- Feenstra p. 91: a country with positive labour must be the (weakly) cheapest producer of
some good. If it produces good `z` only where its cost is no higher than abroad, and its labour
is fully employed, `∫₀¹ a_L y = L > 0`, then some good costs no more there than abroad. -/
theorem hoContinuum_cheapest_somewhere {cOwn cOther aL y : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hprod : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y z → cOwn z ≤ cOther z)
    (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z) (hfull : ∫ z in (0 : ℝ)..1, aL z * y z = L) :
    ∃ z ∈ Icc (0 : ℝ) 1, cOwn z ≤ cOther z := by
  by_contra h
  push Not at h
  have hzero : EqOn (fun z => aL z * y z) (fun _ => (0 : ℝ)) (uIcc 0 1) := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    rcases (hy z hz).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact absurd (hprod z hz h0) (not_le.2 (h z hz))
  rw [intervalIntegral.integral_congr hzero] at hfull
  simp at hfull
  linarith

/-- Feenstra p. 91: the loci `CC` and `C*C*` intersect at least once. If both countries employ
positive labour and each produces a good only where it is the (weakly) cheapest producer, and
the cost difference is continuous in `z`, there is a good `z*` with
`c(w, r, z*) = c(w*, r*, z*)`. -/
theorem hoContinuum_crossing_exists {c : ℝ → ℝ → ℝ → ℝ} {aL aLS y yS : ℝ → ℝ}
    {w r wS rS L LS : ℝ} (hL : 0 < L) (hLS : 0 < LS)
    (hcont : ContinuousOn (fun z => c w r z - c wS rS z) (Icc 0 1))
    (hprod : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y z → c w r z ≤ c wS rS z)
    (hprodS : ∀ z ∈ Icc (0 : ℝ) 1, 0 < yS z → c wS rS z ≤ c w r z)
    (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z) (hyS : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ yS z)
    (hfull : ∫ z in (0 : ℝ)..1, aL z * y z = L)
    (hfullS : ∫ z in (0 : ℝ)..1, aLS z * yS z = LS) :
    ∃ zS ∈ Icc (0 : ℝ) 1, c w r zS = c wS rS zS := by
  obtain ⟨z₁, hz₁, h₁⟩ := hoContinuum_cheapest_somewhere hL hprod hy hfull
  obtain ⟨z₂, hz₂, h₂⟩ := hoContinuum_cheapest_somewhere hLS hprodS hyS hfullS
  have hsub : uIcc z₁ z₂ ⊆ Icc 0 1 := uIcc_subset_Icc hz₁ hz₂
  have hivt := intermediate_value_uIcc (hcont.mono hsub)
  have h0 : (0 : ℝ) ∈ uIcc (c w r z₁ - c wS rS z₁) (c w r z₂ - c wS rS z₂) := by
    rw [mem_uIcc]
    left
    constructor <;> linarith
  obtain ⟨zS, hzS, hval⟩ := hivt h0
  exact ⟨zS, hsub hzS, by simp only at hval; linarith⟩

/-- Non-vacuity of the crossing: Leontief costs at `(w, r) = (1, 3)` and `(w*, r*) = (4, 1)`
(`w/r = 1/3 < 4 = w*/r*`) cross at `z* = 1/2`; Home is cheaper on `[0, 1/2)` and Foreign on
`(1/2, 1]`. -/
theorem hoContinuum_specialisation_instance :
    hoContinuumLeontiefCost 1 3 (1 / 2) = hoContinuumLeontiefCost 4 1 (1 / 2) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, z < 1 / 2 →
        hoContinuumLeontiefCost 1 3 z < hoContinuumLeontiefCost 4 1 z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, 1 / 2 < z →
        hoContinuumLeontiefCost 4 1 z < hoContinuumLeontiefCost 1 3 z) := by
  have eS : hoContinuumLeontiefCost 1 3 (1 / 2) = hoContinuumLeontiefCost 4 1 (1 / 2) := by
    norm_num [hoContinuumLeontiefCost]
  have hmono := hoContinuum_singleCrossing_strict hoContinuumTechnology_leontief
    (fun x y _ _ => hoContinuumTechnology_leontief_strictFIR x y) one_pos
    (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 4) one_pos (by norm_num)
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < hoContinuumLeontiefCost 4 1 z :=
    fun z hz => hoContinuum_cost_pos hoContinuumTechnology_leontief hz (by norm_num) one_pos
  exact ⟨eS, hoContinuum_specialisation hmono hpos (by norm_num) eS⟩

/-! ### Trade: (3.33)–(3.36) -/

/-- Feenstra (3.33), p. 90: the free-trade price of good `z` is the lower of the two unit costs,
`p(z) = min {c(w, r, z), c(w*, r*, z)}`. -/
noncomputable def hoContinuumPrice (c : ℝ → ℝ → ℝ → ℝ) (w r wS rS z : ℝ) : ℝ :=
  min (c w r z) (c wS rS z)

/-- Feenstra (3.33), p. 90: where Home is cheaper, the price is Home's unit cost. -/
theorem equation_3_33_home {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS z : ℝ} (h : c w r z ≤ c wS rS z) :
    hoContinuumPrice c w r wS rS z = c w r z :=
  min_eq_left h

/-- Feenstra (3.33), p. 90: where Foreign is cheaper, the price is Foreign's unit cost. -/
theorem equation_3_33_foreign {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS z : ℝ}
    (h : c wS rS z ≤ c w r z) : hoContinuumPrice c w r wS rS z = c wS rS z :=
  min_eq_right h

/-- Feenstra (3.34a), p. 92, for one good: if Home's unit cost `c_H` is strictly below
Foreign's `c_F`, Foreign produces the good only if its cost does not exceed the price
`min {c_H, c_F}`, and world spending `α I^w` on the good equals its value, then Foreign makes
none of it and Home makes `y = α I^w/c_H`. -/
theorem equation_3_34a {cH cF yH yF a IW : ℝ} (hcH : 0 < cH) (hlt : cH < cF) (hyF : 0 ≤ yF)
    (hprodF : 0 < yF → cF ≤ min cH cF) (hclear : min cH cF * (yH + yF) = a * IW) :
    yH = a * IW / cH ∧ yF = 0 := by
  have hmin : min cH cF = cH := min_eq_left hlt.le
  have hF : yF = 0 := by
    rcases hyF.eq_or_lt with h | h
    · exact h.symm
    · have := hprodF h
      rw [hmin] at this
      linarith
  rw [hmin, hF, add_zero] at hclear
  exact ⟨by rw [← hclear]; field_simp, hF⟩

/-- Feenstra (3.34b), p. 92, for one good: symmetric to `equation_3_34a` with Foreign cheaper. -/
theorem equation_3_34b {cH cF yH yF a IW : ℝ} (hcF : 0 < cF) (hlt : cF < cH) (hyH : 0 ≤ yH)
    (hprodH : 0 < yH → cH ≤ min cH cF) (hclear : min cH cF * (yH + yF) = a * IW) :
    yF = a * IW / cF ∧ yH = 0 := by
  have hmin : min cH cF = cF := min_eq_right hlt.le
  have hH : yH = 0 := by
    rcases hyH.eq_or_lt with h | h
    · exact h.symm
    · have := hprodH h
      rw [hmin] at this
      linarith
  rw [hmin, hH, zero_add] at hclear
  exact ⟨by rw [← hclear]; field_simp, hH⟩

/-- Feenstra (3.33)–(3.34a,b), pp. 90–92: with strict single crossing at `z*`, if each country
produces a good only when its unit cost does not exceed the price (3.33) and world spending
`α(z) I^w` on each good equals its value, then Home specialises in `[0, z*)` with
`y(z) = α(z) I^w/c(w, r, z)` and Foreign in `(z*, 1]` with `y*(z) = α(z) I^w/c(w*, r*, z)`. -/
theorem equation_3_34 {c : ℝ → ℝ → ℝ → ℝ} {α y yS : ℝ → ℝ} {w r wS rS zS IW : ℝ}
    (hmono : StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1))
    (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c w r z) (hposS : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c wS rS z)
    (hzS : zS ∈ Icc (0 : ℝ) 1) (eS : c w r zS = c wS rS zS)
    (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z) (hyS : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ yS z)
    (hprod : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y z → c w r z ≤ hoContinuumPrice c w r wS rS z)
    (hprodS : ∀ z ∈ Icc (0 : ℝ) 1, 0 < yS z → c wS rS z ≤ hoContinuumPrice c w r wS rS z)
    (hclear : ∀ z ∈ Icc (0 : ℝ) 1, hoContinuumPrice c w r wS rS z * (y z + yS z) = α z * IW) :
    (∀ z ∈ Icc (0 : ℝ) 1, z < zS → y z = α z * IW / c w r z ∧ yS z = 0) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, zS < z → yS z = α z * IW / c wS rS z ∧ y z = 0) := by
  obtain ⟨hH, hF⟩ := hoContinuum_specialisation hmono hposS hzS eS
  exact ⟨fun z hz hlt => equation_3_34a (hpos z hz) (hH z hz hlt) (hyS z hz) (hprodS z hz)
      (hclear z hz),
    fun z hz hlt => equation_3_34b (hposS z hz) (hF z hz hlt) (hy z hz) (hprod z hz)
      (hclear z hz)⟩

/-- Feenstra (3.35a), p. 92: if Home makes nothing in `(z*, 1]` and employs `L` and `K`, its
endowment ratio equals the relative labour demand of `[0, z*]`. -/
theorem equation_3_35a {aL aK y : ℝ → ℝ} {L K zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (hy0 : ∀ z ∈ Ioc zS 1, y z = 0)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    L / K = hoContinuumRelDemand aL aK y 0 zS := by
  have hsub1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hsub2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  have hz : ∀ f : ℝ → ℝ, ∫ z in zS..1, f z * y z = 0 := by
    intro f
    rw [intervalIntegral.integral_of_le hzS.2]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hy0 z hz]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iL.mono_set hsub1) (iL.mono_set hsub2),
    hz, add_zero] at hL
  rw [← intervalIntegral.integral_add_adjacent_intervals (iK.mono_set hsub1) (iK.mono_set hsub2),
    hz, add_zero] at hK
  rw [hoContinuumRelDemand, hL, hK]

/-- Feenstra (3.35b), p. 92: if Foreign makes nothing in `[0, z*)` and employs `L*` and `K*`,
its endowment ratio equals the relative labour demand of `[z*, 1]`. -/
theorem equation_3_35b {aL aK y : ℝ → ℝ} {L K zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (hy0 : ∀ z ∈ Ico 0 zS, y z = 0)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    L / K = hoContinuumRelDemand aL aK y zS 1 := by
  have hsub1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hsub2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  have hz : ∀ f : ℝ → ℝ, ∫ z in (0 : ℝ)..zS, f z * y z = 0 := by
    intro f
    rw [intervalIntegral.integral_of_le hzS.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      simp [hy0 z (Ioo_subset_Ico_self hz)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iL.mono_set hsub1) (iL.mono_set hsub2),
    hz, zero_add] at hL
  rw [← intervalIntegral.integral_add_adjacent_intervals (iK.mono_set hsub1) (iK.mono_set hsub2),
    hz, zero_add] at hK
  rw [hoContinuumRelDemand, hL, hK]

/-- Feenstra p. 92: substituting (3.34a) into (3.35a), world income `I^w ≠ 0` cancels: the
relative labour demand `D(z*)` of Figure 3.11 is `∫ a_L α/c / ∫ a_K α/c`, which depends only on
Home factor prices and `z*`. -/
theorem hoContinuum_relDemand_scale {aL aK α c : ℝ → ℝ} {IW a b : ℝ} (hIW : IW ≠ 0) :
    hoContinuumRelDemand aL aK (fun z => α z * IW / c z) a b =
      hoContinuumRelDemand aL aK (fun z => α z / c z) a b := by
  unfold hoContinuumRelDemand
  have e1 : (fun z => aL z * (α z * IW / c z)) = fun z => IW * (aL z * (α z / c z)) := by
    funext z; ring
  have e2 : (fun z => aK z * (α z * IW / c z)) = fun z => IW * (aK z * (α z / c z)) := by
    funext z; ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ hIW]

/-- Feenstra Figure 3.11, p. 93: at given factor prices, Home's relative labour demand
`D(z*) = ∫₀^{z*} a_L y / ∫₀^{z*} a_K y` is nonincreasing in `z*`: with no factor-intensity
reversals (`a_L/a_K` nonincreasing in `z`), extending the range adds more capital-intensive
goods. -/
theorem figure_3_11_antitone {aL aK y : ℝ → ℝ} {z₁ z₂ : ℝ} (h0 : 0 ≤ z₁) (h12 : z₁ ≤ z₂)
    (h2 : z₂ ≤ 1) (hratio : AntitoneOn (fun z => aL z / aK z) (Icc 0 1))
    (haK : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aK z) (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hB1 : 0 < ∫ z in (0 : ℝ)..z₁, aK z * y z) :
    hoContinuumRelDemand aL aK y 0 z₂ ≤ hoContinuumRelDemand aL aK y 0 z₁ := by
  have hU : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hs1 : uIcc 0 z₁ ⊆ uIcc (0 : ℝ) 1 := by
    rw [hU, uIcc_of_le h0]; exact Icc_subset_Icc le_rfl (h12.trans h2)
  have hs2 : uIcc z₁ z₂ ⊆ uIcc (0 : ℝ) 1 := by
    rw [hU, uIcc_of_le h12]; exact Icc_subset_Icc h0 h2
  have hz₁ : z₁ ∈ Icc (0 : ℝ) 1 := ⟨h0, h12.trans h2⟩
  set ρ := aL z₁ / aK z₁
  have hlow : ∀ z ∈ Icc 0 z₁, ρ * (aK z * y z) ≤ aL z * y z := by
    intro z hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hz₁.2⟩
    have hr : ρ ≤ aL z / aK z := hratio hzI hz₁ hz.2
    rw [le_div_iff₀ (haK z hzI)] at hr
    have := mul_le_mul_of_nonneg_right hr (hy z hzI)
    linarith
  have hhigh : ∀ z ∈ Icc z₁ z₂, aL z * y z ≤ ρ * (aK z * y z) := by
    intro z hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hz.1, hz.2.trans h2⟩
    have hr : aL z / aK z ≤ ρ := hratio hz₁ hzI hz.1
    rw [div_le_iff₀ (haK z hzI)] at hr
    have := mul_le_mul_of_nonneg_right hr (hy z hzI)
    linarith
  have A1 := intervalIntegral.integral_mono_on h0 ((iK.mono_set hs1).const_mul ρ)
    (iL.mono_set hs1) hlow
  have A2 := intervalIntegral.integral_mono_on h12 (iL.mono_set hs2)
    ((iK.mono_set hs2).const_mul ρ) hhigh
  rw [intervalIntegral.integral_const_mul] at A1 A2
  have hB2 : 0 ≤ ∫ z in z₁..z₂, aK z * y z := intervalIntegral.integral_nonneg h12 fun z hz =>
    mul_nonneg (haK z ⟨h0.trans hz.1, hz.2.trans h2⟩).le (hy z ⟨h0.trans hz.1, hz.2.trans h2⟩)
  unfold hoContinuumRelDemand
  rw [← intervalIntegral.integral_add_adjacent_intervals (iL.mono_set hs1) (iL.mono_set hs2),
    ← intervalIntegral.integral_add_adjacent_intervals (iK.mono_set hs1) (iK.mono_set hs2)]
  rw [div_le_div_iff₀ (by linarith) hB1]
  nlinarith [mul_le_mul_of_nonneg_right A2 hB1.le, mul_le_mul_of_nonneg_right A1 hB2]

/-- Feenstra p. 92: by Euler's identity `c = w a_L + r a_K` and full employment, the value of a
country's output at unit cost equals its income: `∫₀¹ c y = wL + rK`. -/
theorem hoContinuum_income_eq_output_value {c aL aK y : ℝ → ℝ} {w r L K : ℝ}
    (heuler : ∀ z ∈ Icc (0 : ℝ) 1, c z = w * aL z + r * aK z)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    ∫ z in (0 : ℝ)..1, c z * y z = w * L + r * K := by
  have e : EqOn (fun z => c z * y z) (fun z => w * (aL z * y z) + r * (aK z * y z))
      (uIcc 0 1) := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    simp only [heuler z hz]
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add (iL.const_mul w)
    (iK.const_mul r), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hL, hK]

/-- Feenstra (3.36), p. 92: with `∫₀¹ α = 1`, trade balance
`∫_{z*}^1 α(z)(wL + rK) = ∫₀^{z*} α(z)(w*L* + r*K*)` (Home imports equal Home exports) is
equivalent to Home income being the world spending on Home's goods,
`wL + rK = (∫₀^{z*} α)(wL + rK + w*L* + r*K*)`. -/
theorem equation_3_36_iff {α : ℝ → ℝ} {I IS zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (iα : IntervalIntegrable α MeasureTheory.volume 0 1) (hα : ∫ z in (0 : ℝ)..1, α z = 1) :
    (∫ z in zS..1, α z * I) = (∫ z in (0 : ℝ)..zS, α z * IS) ↔
      I = (∫ z in (0 : ℝ)..zS, α z) * (I + IS) := by
  have hs1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hs2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (iα.mono_set hs1)
    (iα.mono_set hs2)
  rw [hα] at hsplit
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  set A := ∫ z in (0 : ℝ)..zS, α z
  have hB : ∫ z in zS..1, α z = 1 - A := by linarith
  rw [hB]
  constructor <;> intro h <;> linarith

/-- Feenstra (3.36), p. 92, derived: if Home's output is valued at unit cost (income
`I = ∫₀¹ c y`, `hoContinuum_income_eq_output_value`), Home makes nothing in `(z*, 1]`, and on
`[0, z*)` the value of its output is world spending `α(z)(I + I*)` (3.34a), then trade is
balanced as in (3.36). -/
theorem equation_3_36 {α c y : ℝ → ℝ} {I IS zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (iα : IntervalIntegrable α MeasureTheory.volume 0 1) (hα : ∫ z in (0 : ℝ)..1, α z = 1)
    (icy : IntervalIntegrable (fun z => c z * y z) MeasureTheory.volume 0 1)
    (hinc : ∫ z in (0 : ℝ)..1, c z * y z = I) (hy0 : ∀ z ∈ Ioc zS 1, y z = 0)
    (hout : ∀ z ∈ Ico 0 zS, c z * y z = α z * (I + IS)) :
    (∫ z in zS..1, α z * I) = (∫ z in (0 : ℝ)..zS, α z * IS) := by
  rw [equation_3_36_iff hzS iα hα]
  have hs1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hs2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  rw [← intervalIntegral.integral_add_adjacent_intervals (icy.mono_set hs1) (icy.mono_set hs2)]
    at hinc
  have h2 : ∫ z in zS..1, c z * y z = 0 := by
    rw [intervalIntegral.integral_of_le hzS.2]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hy0 z hz]
  have h1 : ∫ z in (0 : ℝ)..zS, c z * y z = ∫ z in (0 : ℝ)..zS, α z * (I + IS) := by
    rw [intervalIntegral.integral_of_le hzS.1, intervalIntegral.integral_of_le hzS.1,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz =>
      hout z (Ioo_subset_Ico_self hz)
  rw [h2, add_zero, h1, intervalIntegral.integral_mul_const] at hinc
  exact hinc.symm

/-! ### The chain of factor intensities (p. 93) -/

/-- Feenstra p. 93 (substitution step): cost minimisation at both factor prices implies that,
for each good, the country with the lower wage–rental ratio uses the higher labour–capital
ratio: `a_L/a_K` at `(w*, r*)` is at most `a_L/a_K` at `(w, r)` when `w/r < w*/r*`. -/
theorem hoContinuum_labourIntensity_le {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK) {w r wS rS z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS) (hω : w / r < wS / rS) :
    aL wS rS z / aK wS rS z ≤ aL w r z / aK w r z := by
  have m1 := T.costMin z hz wS rS w r hwS hrS hw hr
  have m2 := T.costMin z hz w r wS rS hw hr hwS hrS
  rw [T.euler z hz w r hw hr] at m1
  rw [T.euler z hz wS rS hwS hrS] at m2
  rw [div_lt_div_iff₀ hr hrS] at hω
  have hK := T.aK_pos z hz w r hw hr
  have hKS := T.aK_pos z hz wS rS hwS hrS
  have hLS := T.aL_pos z hz wS rS hwS hrS
  have hx : aL wS rS z ≤ aL w r z := by nlinarith
  have hy : aK w r z ≤ aK wS rS z := by nlinarith
  rw [div_le_div_iff₀ hKS hK]
  nlinarith

/-- Feenstra p. 93, the **chain of factor intensities**: with no factor-intensity reversals and
`w/r < w*/r*`, every good `z < z*` (made at Home) is at least as labour intensive as every good
`z' > z*` (made abroad): `a_L/a_K(w*, r*, z') ≤ a_L/a_K(w, r, z)`. -/
theorem hoContinuum_chain {c aL aK : ℝ → ℝ → ℝ → ℝ} (T : HOContinuumTechnology c aL aK)
    {w r wS rS zS z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1) (hlt : z < zS)
    (hlt' : zS < z') (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS)
    (hω : w / r < wS / rS) :
    aL wS rS z' / aK wS rS z' ≤ aL w r z / aK w r z := by
  refine le_trans ?_ (hoContinuum_labourIntensity_le T hz hw hr hwS hrS hω)
  have hf := T.fir wS rS hwS hrS hz hz' (hlt.trans hlt').le
  simp only at hf
  rw [← inv_div, ← inv_div (aK wS rS z)]
  exact inv_anti₀ (div_pos (T.aK_pos z hz wS rS hwS hrS) (T.aL_pos z hz wS rS hwS hrS)) hf

/-- Feenstra p. 93, the chain of factor intensities, strict form (the book's "higher"): with
strictly no factor-intensity reversals, every Home good is strictly more labour intensive than
every Foreign good. -/
theorem hoContinuum_chain_strict {c aL aK : ℝ → ℝ → ℝ → ℝ} (T : HOContinuumTechnology c aL aK)
    (hFIR : ∀ x y : ℝ, 0 < x → 0 < y → StrictMonoOn (fun z => aK x y z / aL x y z) (Icc 0 1))
    {w r wS rS zS z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1) (hlt : z < zS)
    (hlt' : zS < z') (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS)
    (hω : w / r < wS / rS) :
    aL wS rS z' / aK wS rS z' < aL w r z / aK w r z := by
  refine lt_of_lt_of_le ?_ (hoContinuum_labourIntensity_le T hz hw hr hwS hrS hω)
  have hf := hFIR wS rS hwS hrS hz hz' (hlt.trans hlt')
  simp only at hf
  rw [← inv_div, ← inv_div (aK wS rS z)]
  exact inv_strictAnti₀ (div_pos (T.aK_pos z hz wS rS hwS hrS) (T.aL_pos z hz wS rS hwS hrS)) hf

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the HOV model once again (Feenstra, Chapter 3, pp. 93–96)

Davis and Weinstein (2001). Countries `i : ι`, goods `j : γ`, factors `k : κ`; the technology of
country `i` is the matrix `A i : Matrix κ γ ℝ` with entries `a_{ijk}` (factor `k` per unit of
good `j`).

* (3.37) the regression `ln a_{ijk} = αⁱ + β_{jk} + γ_k (Kⁱ/Lⁱ) + ε_{ijk}`: fitted requirements
  (`dfsHOPredictedReq`), residuals (`dfsHOResidual`), the decomposition `a = â · exp ε`
  (`equation_3_37`) and perfect fit (`equation_3_37_perfectFit`).
* pp. 93–94: in the fitted technology, a country with a higher capital–labour endowment uses a
  higher capital–labour ratio in every good when `γ_K > γ_L` (`dfsHO_capitalIntensity_lt`).
* fn 22: `δⁱ = exp(−αⁱ)` turns the uniform-difference fit into Chapter 2's
  `δⁱ Aⁱ = A` with `δⁱ = 1` for the average country (`footnote_22`, `footnote_22_delta_eq_one`,
  `footnote_22_delta_lt_one`).
* (3.38)–(3.39) bilateral factor contents (`bilateralHOVFactorContent`,
  `bilateralHOVPropExports`); (3.40) holds as an identity under full employment with the
  estimated technologies and exports proportional to the importer's GDP share
  (`bilateralHOV_equation_3_40`, the Trefler (1998) identity, Chapter 2's (2.13)), in particular
  when the regression fits perfectly (`bilateralHOV_perfectFit`); then the sign test passes for
  every country and factor (`bilateralHOV_signTest`). With actual exports (3.38) the identity
  can fail (`bilateralHOV_equation_3_40_needs_proportional`).
-/

namespace Feenstra.ManyGoodsFactors

open Finset Matrix

/-- Feenstra (3.37), p. 94: the fitted ("predicted") factor requirements
`â_{ijk} = exp(αⁱ + β_{jk} + γ_k (Kⁱ/Lⁱ))`, as the matrix `Âⁱ` with `(k, j)` entry `â_{ijk}`;
`KL i` is the endowment ratio `Kⁱ/Lⁱ`. -/
noncomputable def dfsHOPredictedReq {ι γ κ : Type*} (α : ι → ℝ) (β : γ → κ → ℝ) (g : κ → ℝ)
    (KL : ι → ℝ) (i : ι) : Matrix κ γ ℝ :=
  fun k j => Real.exp (α i + β j k + g k * KL i)

/-- Feenstra (3.37), p. 94: the regression residual
`ε_{ijk} = ln a_{ijk} − (αⁱ + β_{jk} + γ_k (Kⁱ/Lⁱ))`. -/
noncomputable def dfsHOResidual {ι γ κ : Type*} (A : ι → Matrix κ γ ℝ) (α : ι → ℝ)
    (β : γ → κ → ℝ) (g : κ → ℝ) (KL : ι → ℝ) (i : ι) (j : γ) (k : κ) : ℝ :=
  Real.log (A i k j) - (α i + β j k + g k * KL i)

/-- Feenstra (3.37), p. 94: every positive technology decomposes as fitted requirement times
the exponential of the residual, `a_{ijk} = â_{ijk} · exp ε_{ijk}`. -/
theorem equation_3_37 {ι γ κ : Type*} {A : ι → Matrix κ γ ℝ} {α : ι → ℝ} {β : γ → κ → ℝ}
    {g : κ → ℝ} {KL : ι → ℝ} {i : ι} {j : γ} {k : κ} (hA : 0 < A i k j) :
    A i k j = dfsHOPredictedReq α β g KL i k j * Real.exp (dfsHOResidual A α β g KL i j k) := by
  unfold dfsHOPredictedReq dfsHOResidual
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hA]

/-- Feenstra p. 95: the regression (3.37) fits perfectly (all residuals zero) exactly when the
fitted technology is the true one. -/
theorem equation_3_37_perfectFit {ι γ κ : Type*} {A : ι → Matrix κ γ ℝ} {α : ι → ℝ}
    {β : γ → κ → ℝ} {g : κ → ℝ} {KL : ι → ℝ} (hA : ∀ i k j, 0 < A i k j) :
    (∀ i j k, dfsHOResidual A α β g KL i j k = 0) ↔ A = dfsHOPredictedReq α β g KL := by
  constructor
  · intro h
    funext i k j
    rw [equation_3_37 (hA i k j), h, Real.exp_zero, mul_one]
  · intro h i j k
    rw [dfsHOResidual, h, dfsHOPredictedReq, Real.log_exp, sub_self]

/-- Feenstra pp. 93–94: in the fitted technology (3.37), if `γ_K > γ_L` then a country with a
higher capital–labour endowment uses a strictly higher capital–labour ratio `â_{ijK}/â_{ijL}`
in every good `j` (the DFS chain of factor intensities that motivates (3.37)). -/
theorem dfsHO_capitalIntensity_lt {ι γ κ : Type*} {α : ι → ℝ} {β : γ → κ → ℝ} {g : κ → ℝ}
    {KL : ι → ℝ} {i h : ι} {kK kL : κ} (hg : g kL < g kK) (hKL : KL h < KL i) (j : γ) :
    dfsHOPredictedReq α β g KL h kK j / dfsHOPredictedReq α β g KL h kL j <
      dfsHOPredictedReq α β g KL i kK j / dfsHOPredictedReq α β g KL i kL j := by
  unfold dfsHOPredictedReq
  rw [← Real.exp_sub, ← Real.exp_sub, Real.exp_lt_exp]
  nlinarith

/-- Feenstra fn 22, p. 94: the uniform-difference parameter of Chapter 2 is `δⁱ = exp(−αⁱ)`. -/
noncomputable def dfsHODelta {ι : Type*} (α : ι → ℝ) (i : ι) : ℝ := Real.exp (-α i)

/-- Feenstra fn 22, p. 94: when (3.37) has only `αⁱ` and `β_{jk}` (`γ = 0`), the fitted
technologies satisfy Chapter 2's uniform-difference form `δⁱ Âⁱ = Ā` with `δⁱ = exp(−αⁱ)` and
the average technology `Ā_{kj} = exp β_{jk}`. -/
theorem footnote_22 {ι γ κ : Type*} (α : ι → ℝ) (β : γ → κ → ℝ) (KL : ι → ℝ) (i : ι) :
    dfsHODelta α i • dfsHOPredictedReq α β (fun _ => 0) KL i = fun k j => Real.exp (β j k) := by
  funext k j
  simp only [dfsHODelta, dfsHOPredictedReq, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero,
    ← Real.exp_add]
  congr 1
  ring

/-- Feenstra fn 22, p. 94: `δⁱ = 1` exactly for the average country, `αⁱ = 0`. -/
theorem footnote_22_delta_eq_one {ι : Type*} (α : ι → ℝ) (i : ι) :
    dfsHODelta α i = 1 ↔ α i = 0 := by
  rw [dfsHODelta, Real.exp_eq_one_iff, neg_eq_zero]

/-- Feenstra fn 22, p. 94: `δⁱ < 1` (less efficient than average) exactly when `αⁱ > 0`
(uniformly higher factor requirements). -/
theorem footnote_22_delta_lt_one {ι : Type*} (α : ι → ℝ) (i : ι) :
    dfsHODelta α i < 1 ↔ 0 < α i := by
  rw [dfsHODelta, Real.exp_lt_one_iff, neg_lt_zero]

/-- Feenstra (3.38), p. 95: the factor content of exports from `i` to `j`, measured with the
exporter's (estimated) technology, `F̂ⁱʲ = Âⁱ Xⁱʲ`. -/
def bilateralHOVFactorContent {ι γ κ : Type*} [Fintype γ] (A : ι → Matrix κ γ ℝ)
    (X : ι → ι → γ → ℝ) (i j : ι) : κ → ℝ :=
  A i *ᵥ X i j

/-- Feenstra (3.39), p. 95: exports estimated in proportion to the purchasing country's GDP
share, `X̂ⁱʲ = sʲ Yⁱ`. -/
def bilateralHOVPropExports {ι γ : Type*} (s : ι → ℝ) (Y : ι → γ → ℝ) (i j : ι) : γ → ℝ :=
  s j • Y i

/-- Feenstra (3.40), p. 95 (the Trefler (1998) identity, Chapter 2's (2.13)): if the estimated
technologies satisfy full employment `Âⁱ Yⁱ = Vⁱ`, the shares sum to one, and factor contents
are measured as in (3.39) from exports proportional to the importer's GDP share, then
`Vⁱ − sⁱ ∑ⱼ Vʲ = ∑_{j≠i} F̂ⁱʲ − ∑_{j≠i} F̂ʲⁱ` holds identically. -/
theorem bilateralHOV_equation_3_40 {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (A : ι → Matrix κ γ ℝ) (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j =
      ∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) i j -
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) j i := by
  simp only [bilateralHOVFactorContent, bilateralHOVPropExports, mulVec_smul, hfull]
  rw [← Finset.sum_smul, ← Finset.smul_sum, Finset.sum_erase_eq_sub (mem_univ i), hs,
    ← Finset.add_sum_erase _ _ (mem_univ i), sub_smul, one_smul, smul_add]
  abel

/-- Feenstra p. 95: if the regression (3.37) fits perfectly and the true technologies satisfy
full employment, then with exports proportional to GDP shares, (3.40) holds identically when
the factor contents use the fitted technologies `Âⁱ`. -/
theorem bilateralHOV_perfectFit {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {A : ι → Matrix κ γ ℝ} {α : ι → ℝ} {β : γ → κ → ℝ} {g : κ → ℝ} {KL : ι → ℝ}
    (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (hA : ∀ i k j, 0 < A i k j)
    (hfit : ∀ i j k, dfsHOResidual A α β g KL i j k = 0) (hfull : ∀ i, A i *ᵥ Y i = V i)
    (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j =
      ∑ j ∈ univ.erase i, bilateralHOVFactorContent (dfsHOPredictedReq α β g KL)
          (bilateralHOVPropExports s Y) i j -
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent (dfsHOPredictedReq α β g KL)
          (bilateralHOVPropExports s Y) j i := by
  have hAeq := (equation_3_37_perfectFit hA).1 hfit
  rw [← hAeq]
  exact bilateralHOV_equation_3_40 A Y V s hfull hs i

/-- Feenstra p. 95, the sign test: for factor `k` of country `i`, the two sides of (3.40)
(relative endowment and measured net factor-content of trade) have the same sign, in the
weak sense `0 ≤ lhs · rhs`. -/
def bilateralHOVSignTest (lhs rhs : ℝ) : Prop := 0 ≤ lhs * rhs

/-- Feenstra p. 95 ("no coincidence"): under the hypotheses of (3.40) the sign test passes for
every country and every factor. -/
theorem bilateralHOV_signTest {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (A : ι → Matrix κ γ ℝ) (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hs : ∑ i, s i = 1) (i : ι) (k : κ) :
    bilateralHOVSignTest ((V i - s i • ∑ j, V j) k)
      ((∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) i j -
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) j i) k) := by
  rw [bilateralHOVSignTest, ← bilateralHOV_equation_3_40 A Y V s hfull hs i]
  exact mul_self_nonneg _

/-- Feenstra (3.38)–(3.40), p. 95: with actual exports (3.38) rather than exports proportional
to GDP (3.39), (3.40) need not hold. Two countries, one good, one factor, unit technology,
`Y = V = (1, 1)`, `s = (1/2, 1/2)`, and Home exporting one unit while Foreign exports nothing:
the left side of (3.40) for Home is `0`, the right side `1`. -/
theorem bilateralHOV_equation_3_40_needs_proportional :
    ¬ ∀ (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (Y : Fin 2 → Fin 1 → ℝ) (V : Fin 2 → Fin 1 → ℝ)
      (s : Fin 2 → ℝ) (X : Fin 2 → Fin 2 → Fin 1 → ℝ), (∀ i, A i *ᵥ Y i = V i) →
      ∑ i, s i = 1 → ∀ i, V i - s i • ∑ j, V j =
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent A X i j -
          ∑ j ∈ univ.erase i, bilateralHOVFactorContent A X j i := by
  intro h
  have := congrFun (h (fun _ _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2)
    (fun i j _ => if i = 0 ∧ j = 1 then 1 else 0) (fun i => by
      funext k; simp [mulVec, dotProduct]) (by norm_num [Fin.sum_univ_two]) 0) 0
  have he : (univ.erase (0 : Fin 2)) = {1} := by decide
  simp [he, bilateralHOVFactorContent] at this
  simp [mulVec, dotProduct] at this

end Feenstra.ManyGoodsFactors

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Factor prices solved from the zero-profit conditions, `N = M`

`JonesScheinkman` states the Jones algebra (3.8) and the fall in a factor's real return for a given
differentiable path of factor prices. Here the zero-profit conditions `pᵢ = cᵢ(w)`, `i = 1, …, N`,
in `N` factor prices are the hypothesis (Feenstra, Chapter 3, pp. 67–70), and the derivative of `w`
is proved to exist when the matrix `A = [aᵢⱼ]` of factor requirements is nonsingular.

* `equation_3_8_solved`: a continuous path of factor prices with zero profits is differentiable
  wherever the goods prices are, with `w′ = A⁻¹ p′`, and `p̂ = θ ŵ` holds.
* `equation_3_8_solved_exists`: near `(p₀, w₀)` factor prices are a differentiable function of goods
  prices, `∂wₖ/∂pⱼ = (A⁻¹)ₖⱼ`.
* `equation_3_8_solved_continuousAt`: under the condition of factor price insensitivity (the
  Jacobian of unit costs is a P-matrix) continuity need not be assumed either.
* `weakStolperSamuelson_solved`, `jonesScheinkman_solved` and `jonesScheinkman_realReturn_solved`:
  the weak Stolper–Samuelson theorem and the Jones–Scheinkman "natural enemy" from the zero-profit
  conditions alone, without a GDP function or reciprocity (`jonesScheinkman_inverse_signs`).
* Nonsingularity is needed (`equation_3_8_solved_needs_regular`). With more factors than goods
  the zero-profit conditions do not determine `w`, and `equation_3_8` remains a statement about a
  given path.
* Instance: the Leontief economy `A = [[2, 1], [1, 2]]` (`jonesScheinkman_solved_instance`).
-/

namespace Feenstra.ManyGoodsFactors

open Matrix Finset Filter Topology Feenstra.TwoSectorModels

variable {N : ℕ}

/-- The matrix `A = [aᵢⱼ]` with nonzero determinant as an invertible linear map `w ↦ A w`. -/
noncomputable def jonesRequirementsEquiv (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det) :
    (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin'OfInv (nonsing_inv_mul A hA) (mul_nonsing_inv A hA)).toContinuousLinearEquiv

theorem jonesRequirementsEquiv_apply (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (v : Fin N → ℝ) : jonesRequirementsEquiv A hA v = A *ᵥ v :=
  Matrix.toLin'_apply A v

theorem jonesRequirementsEquiv_symm_apply (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (v : Fin N → ℝ) : (jonesRequirementsEquiv A hA).symm v = A⁻¹ *ᵥ v :=
  Matrix.toLin'_apply A⁻¹ v

/-- Unit costs with gradients `aᵢ` (Shephard's lemma), stacked: the derivative of `w ↦ c(w)` is
`w ↦ A w`. -/
theorem jonesRequirements_hasFDerivAt {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {w₀ : Fin N → ℝ} (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) w₀)
    (hA : IsUnit (Matrix.of a).det) :
    HasFDerivAt (fun w i => c i w)
      (jonesRequirementsEquiv (Matrix.of a) hA : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) w₀ := by
  refine (hasFDerivAt_pi.2 hc).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.coe_pi', ContinuousLinearEquiv.coe_coe,
    jonesRequirementsEquiv_apply]
  rw [gdpLinear_apply]
  rfl

/-- Feenstra (3.8), p. 69, the Jones algebra, **solved** (`N = M`). Let unit costs have gradients
`aᵢ` at `w(t)` with `A = [aᵢⱼ]` nonsingular, let goods prices be differentiable at `t`, and let
`w(s)` be factor prices, continuous at `t`, with zero profits `pᵢ(s) = cᵢ(w(s))` for `s` near `t`.
Then `w` is differentiable at `t`, `w′ = A⁻¹ p′`, and `p̂ᵢ = ∑ⱼ θᵢⱼ ŵⱼ` for every good with
`pᵢ(t) ≠ 0`, if no factor price is zero. -/
theorem equation_3_8_solved {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p w : ℝ → Fin N → ℝ} {p' : Fin N → ℝ} {t : ℝ}
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) (w t)) (hA : IsUnit (Matrix.of a).det)
    (hp : HasDerivAt p p' t) (hw : ContinuousAt w t)
    (hzp : ∀ᶠ s in 𝓝 t, gdpZeroProfit c (p s) (w s)) :
    HasDerivAt w ((Matrix.of a)⁻¹ *ᵥ p') t ∧
      ((∀ j, w t j ≠ 0) → ∀ i, p t i ≠ 0 →
        p' i / p t i = ∑ j, jonesTheta a (fun k => c k (w t)) (w t) i j *
          (((Matrix.of a)⁻¹ *ᵥ p') j / w t j)) := by
  have hC := jonesRequirements_hasFDerivAt hc hA
  have hF : HasFDerivAt (fun v : ℝ × (Fin N → ℝ) => (fun i => c i v.2) - p v.1)
      ((jonesRequirementsEquiv (Matrix.of a) hA : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) ∘L
        ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ p') ∘L ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ))
      (t, w t) :=
    (HasFDerivAt.comp (g := fun w i => c i w) (f := Prod.snd) (t, w t) hC hasFDerivAt_snd).sub
      (HasFDerivAt.comp (g := p) (f := Prod.fst) (t, w t) hp.hasFDerivAt hasFDerivAt_fst)
  have h := implicitPath_hasFDerivAt (B := jonesRequirementsEquiv (Matrix.of a) hA) hF
    (fun q => by simp) hw (hzp.mono fun s hs => by
      funext i
      simp [hs i])
  have hd : HasDerivAt w ((Matrix.of a)⁻¹ *ᵥ p') t := by
    refine h.hasDerivAt.congr_deriv ?_
    simp [jonesRequirementsEquiv_symm_apply]
  refine ⟨hd, fun hw0 i hi => ?_⟩
  have hz := hzp.self_of_nhds i
  have h1 := equation_3_8 i (hc i) hd (by rwa [← hz]) hw0
  have h2 : HasDerivAt (fun s => c i (w s)) (p' i) t :=
    (hasDerivAt_pi.1 hp i).congr_of_eventuallyEq (hzp.mono fun s hs => (hs i).symm)
  rw [h2.unique h1, hz, mul_div_cancel_left₀ _ (by rwa [← hz])]

/-- Feenstra, pp. 67–69, existence form of `equation_3_8_solved`: let unit costs be `C¹` at `w₀`
with gradients `aᵢ`, `A` nonsingular, and `p₀ = c(w₀)`. Then for all goods prices near `p₀` there
are factor prices `ω(p)` with zero profits, `ω(p₀) = w₀`, and `ω` is `C¹` at `p₀` with derivative
`A⁻¹`, so that `∂wₖ/∂pⱼ = (A⁻¹)ₖⱼ`. They are the only zero-profit factor prices near `w₀`. -/
theorem equation_3_8_solved_exists {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p₀ w₀ : Fin N → ℝ} (hC1 : ∀ i, ContDiffAt ℝ 1 (c i) w₀)
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) w₀) (hA : IsUnit (Matrix.of a).det)
    (hzp : gdpZeroProfit c p₀ w₀) :
    ∃ ω : (Fin N → ℝ) → Fin N → ℝ, ω p₀ = w₀ ∧ ContDiffAt ℝ 1 ω p₀ ∧
      (∀ᶠ p in 𝓝 p₀, gdpZeroProfit c p (ω p)) ∧
      (∀ᶠ v in 𝓝 (p₀, w₀), gdpZeroProfit c v.1 v.2 ↔ v.2 = ω v.1) ∧
      ∀ j k, HasDerivAt (fun s => ω (Function.update p₀ j s) k) ((Matrix.of a)⁻¹ k j) (p₀ j) := by
  have hC := jonesRequirements_hasFDerivAt hc hA
  have hF : HasFDerivAt (fun v : (Fin N → ℝ) × (Fin N → ℝ) => (fun i => c i v.2) - v.1)
      ((jonesRequirementsEquiv (Matrix.of a) hA : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) ∘L
        ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ) -
        ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)) (p₀, w₀) :=
    (HasFDerivAt.comp (g := fun w i => c i w) (f := Prod.snd) (p₀, w₀) hC hasFDerivAt_snd).sub
      hasFDerivAt_fst
  have hCF : ContDiffAt ℝ 1 (fun v : (Fin N → ℝ) × (Fin N → ℝ) => (fun i => c i v.2) - v.1)
      (p₀, w₀) :=
    (ContDiffAt.comp (g := fun w i => c i w) (f := Prod.snd) (p₀, w₀) (contDiffAt_pi.2 hC1)
      contDiffAt_snd).sub contDiffAt_fst
  have hiff : ∀ v : (Fin N → ℝ) × (Fin N → ℝ),
      (fun i => c i v.2) - v.1 = 0 ↔ gdpZeroProfit c v.1 v.2 := fun v => by
    rw [sub_eq_zero, funext_iff]
    exact forall_congr' fun i => eq_comm
  obtain ⟨ω, h0, h1, h2, h3, h4⟩ := implicitPath_exists
    (B := jonesRequirementsEquiv (Matrix.of a) hA) one_ne_zero hCF hF ((hiff _).2 hzp)
    (fun q => by simp)
  refine ⟨ω, h0, h1, h3.mono fun p hp => (hiff (p, ω p)).1 hp,
    h4.mono fun v hv => (hiff v).symm.trans hv, fun j k => ?_⟩
  have h5 := hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt (l := ω)
    (f := fun s => Function.update p₀ j s) (p₀ j) (by rw [Function.update_eq_self]; exact h2)
    (hasDerivAt_update p₀ j (p₀ j))) k
  refine h5.congr_deriv ?_
  simp [jonesRequirementsEquiv_symm_apply]

/-- A P-matrix Jacobian gives both hypotheses on `A`: its rows are the gradients of the unit costs,
and it is nonsingular. -/
theorem jonesRequirements_of_pMatrix {c : Fin N → (Fin N → ℝ) → ℝ}
    {L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)} {w₀ : Fin N → ℝ}
    (hd : HasFDerivAt (fun w i => c i w) L w₀) (hP : univalenceIsPMatrix (univalenceJacobian L)) :
    (∀ i, HasFDerivAt (c i) (gdpLinear (univalenceJacobian L i)) w₀) ∧
      IsUnit (Matrix.of fun i j => univalenceJacobian L i j).det := by
  refine ⟨fun i => (hasFDerivAt_pi'.1 hd i).congr_fderiv ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [gdpLinear_apply]
    exact (congrFun (univalenceJacobian_mulVec L v) i).symm
  · have h := hP Finset.univ
    have h1 : univalenceMask (univalenceJacobian L) Finset.univ = univalenceJacobian L := by
      ext i j
      simp [univalenceMask]
    rw [h1] at h
    exact h.ne'.isUnit

/-- Continuity of factor prices need not be assumed under factor price insensitivity (Feenstra,
p. 68). Let unit costs be differentiable on `w ≫ 0` with P-matrix Jacobians, and `C¹` at `w(t)`.
Then every path of positive factor prices with zero profits is continuous wherever goods prices
are. -/
theorem equation_3_8_solved_continuousAt {c : Fin N → (Fin N → ℝ) → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hd : ∀ w, (∀ j, 0 < w j) → HasFDerivAt (fun w i => c i w) (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p w : ℝ → Fin N → ℝ} {t : ℝ} (hC1 : ∀ i, ContDiffAt ℝ 1 (c i) (w t))
    (hp : ContinuousAt p t) (hpos : ∀ᶠ s in 𝓝 t, ∀ j, 0 < w s j)
    (hzp : ∀ᶠ s in 𝓝 t, gdpZeroProfit c (p s) (w s)) : ContinuousAt w t := by
  have hw0 := hpos.self_of_nhds
  obtain ⟨hc, hA⟩ := jonesRequirements_of_pMatrix (hd _ hw0) (hP _ hw0)
  obtain ⟨ω, h0, h1, h2, -⟩ := equation_3_8_solved_exists hC1 hc hA hzp.self_of_nhds
  have hω : ContinuousAt (fun s => ω (p s)) t :=
    ContinuousAt.comp (f := p) (g := ω) h1.continuousAt hp
  have hωpos : ∀ᶠ s in 𝓝 t, ∀ j, 0 < ω (p s) j := by
    refine eventually_all.2 fun j => ?_
    refine (continuousAt_pi.1 hω j).eventually (lt_mem_nhds ?_)
    simp only [h0]
    exact hw0 j
  refine hω.congr ?_
  filter_upwards [hpos, hzp, hp.eventually h2, hωpos] with s g1 g2 g3 g4
  exact factorPriceInsensitivity hd hP g4 g1 g3 g2

/-! ### Weak Stolper–Samuelson and Jones–Scheinkman -/

/-- Feenstra (3.8), p. 69 and fn 3, the weak Stolper–Samuelson theorem, **solved** (`N = M`). Under
the hypotheses of `equation_3_8_solved`, with positive factor prices, `aᵢⱼ > 0` in industries `i`
and `l`, `pᵢ(t) > 0`, `pₗ(t) ≠ 0`, `pᵢ` rising and `pₗ` stationary at `t`: factor prices are
differentiable, some factor gains in proportion more than `p̂ᵢ`, and some factor price falls. -/
theorem weakStolperSamuelson_solved {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p w : ℝ → Fin N → ℝ} {p' : Fin N → ℝ} {t : ℝ}
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) (w t)) (hA : IsUnit (Matrix.of a).det)
    (hp : HasDerivAt p p' t) (hw : ContinuousAt w t)
    (hzp : ∀ᶠ s in 𝓝 t, gdpZeroProfit c (p s) (w s)) (hw0 : ∀ j, 0 < w t j)
    (hp0 : ∀ i, 0 < p t i) (hae : ∀ i, p t i = ∑ j, a i j * w t j) {i l : Fin N}
    (hai : ∀ j, 0 < a i j) (hal : ∀ j, 0 < a l j) (hi : 0 < p' i) (hl : p' l = 0) :
    ∃ w' : Fin N → ℝ, HasDerivAt w w' t ∧ (∃ j, p' i / p t i < w' j / w t j) ∧
      ∃ k, w' k < 0 := by
  obtain ⟨hd, h38⟩ := equation_3_8_solved hc hA hp hw hzp
  have hz := hzp.self_of_nhds
  have hθ : ∀ i, (∀ j, 0 < a i j) → ∀ j,
      0 < jonesTheta a (fun k => c k (w t)) (w t) i j := fun i hi j => by
    simp only [jonesTheta]
    rw [← hz i]
    exact div_pos (mul_pos (hw0 j) (hi j)) (hp0 i)
  obtain ⟨h1, k, hk⟩ := weakStolperSamuelson_strict (phat := fun i => p' i / p t i)
    (what := fun j => ((Matrix.of a)⁻¹ *ᵥ p') j / w t j)
    (fun i => jonesTheta_sum_one ((hz i).symm.trans (hae i)) (by rw [← hz i]; exact (hp0 i).ne'))
    (fun i => h38 (fun j => (hw0 j).ne') i (hp0 i).ne') (hθ i hai) (hθ l hal)
    (div_pos hi (hp0 i)) (by simp [hl])
  refine ⟨_, hd, h1, k, ?_⟩
  rwa [div_lt_iff₀ (hw0 k), zero_mul] at hk

/-- The sign pattern of `A⁻¹` for a nonsingular `A` with positive entries and `N ≥ 2`: every row has
a positive and a negative entry. (Weak Rybczynski, p. 69: row `k` of `A⁻¹` solves (3.9) for factor
`k`.) With `∂wₖ/∂pⱼ = (A⁻¹)ₖⱼ`, each factor price rises with some goods price and falls with
another. -/
theorem jonesScheinkman_inverse_signs {a : Fin N → Fin N → ℝ} (ha : ∀ i j, 0 < a i j)
    (hN : 2 ≤ N) (hA : IsUnit (Matrix.of a).det) (k : Fin N) :
    (∃ j, 0 < (Matrix.of a)⁻¹ k j) ∧ ∃ j, (Matrix.of a)⁻¹ k j < 0 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine weakRybczynski ha (exists_ne k) fun j => ?_
  have h := congrFun (congrFun (nonsing_inv_mul (Matrix.of a) hA) k) j
  rw [mul_apply, one_apply] at h
  simp only [of_apply] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

/-- **Theorem (Jones and Scheinkman 1977)**, Feenstra p. 70, **solved** from the zero-profit
conditions. Let `N = M ≥ 2`, `p₀ = c(w₀)` with `w₀, p₀ ≫ 0`, unit costs with gradients `aᵢ` at `w₀`,
`aᵢⱼ > 0`, and `A` nonsingular. For each factor `k` there is a good `j`, its natural enemy, such
that along every path of zero-profit factor prices through `w₀`, continuous at `p₀ⱼ`, on which only
the price of good `j` moves: `wₖ` is differentiable with negative derivative, and so is its
real return `wₖ/pᵢ` in terms of every good `i`. -/
theorem jonesScheinkman_solved {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p₀ w₀ : Fin N → ℝ} (hN : 2 ≤ N) (hw₀ : ∀ j, 0 < w₀ j) (hp₀ : ∀ i, 0 < p₀ i)
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) w₀) (ha : ∀ i j, 0 < a i j)
    (hA : IsUnit (Matrix.of a).det) (k : Fin N) :
    ∃ j, ∃ d < 0, ∀ w : ℝ → Fin N → ℝ, w (p₀ j) = w₀ → ContinuousAt w (p₀ j) →
      (∀ᶠ s in 𝓝 (p₀ j), gdpZeroProfit c (Function.update p₀ j s) (w s)) →
      HasDerivAt (fun s => w s k) d (p₀ j) ∧
        ∀ i, ∃ d' < 0, HasDerivAt (fun s => w s k / Function.update p₀ j s i) d' (p₀ j) := by
  obtain ⟨-, j, hj⟩ := jonesScheinkman_inverse_signs ha hN hA k
  refine ⟨j, _, hj, fun w hw0 hw hzp => ?_⟩
  have hd := (equation_3_8_solved (by rw [hw0]; exact hc) hA (hasDerivAt_update p₀ j (p₀ j)) hw
    hzp).1
  have hk : HasDerivAt (fun s => w s k) ((Matrix.of a)⁻¹ k j) (p₀ j) :=
    (hasDerivAt_pi.1 hd k).congr_deriv (by simp)
  refine ⟨hk, fun i => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := jonesScheinkman_realReturn hk hj (by simp only [hw0]; exact hw₀ k)
    (hp₀ j) (hp₀ i)
  by_cases hij : i = j
  · subst hij
    refine ⟨_, r2, ?_⟩
    simpa only [Function.update_self] using r1
  · refine ⟨_, r4, ?_⟩
    simpa only [Function.update_of_ne hij] using r3

/-- **Jones–Scheinkman, real returns**, Feenstra p. 70, **solved** without assuming that factor
prices are continuous, and with existence. Let `N ≥ 2`, let unit costs be differentiable on `w ≫ 0`
with P-matrix Jacobians (factor price insensitivity, p. 68), `C¹` at `w₀ ≫ 0` with `aᵢⱼ > 0` there,
and `p₀ = c(w₀) ≫ 0`. For each factor `k` there is a good `j` such that, as `pⱼ` alone moves from
`p₀ⱼ`: a path of positive factor prices with zero profits exists, and along every such path `wₖ`
and `wₖ/pᵢ`, for every good `i`, have negative derivatives. -/
theorem jonesScheinkman_realReturn_solved {c : Fin N → (Fin N → ℝ) → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hd : ∀ w, (∀ j, 0 < w j) → HasFDerivAt (fun w i => c i w) (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p₀ w₀ : Fin N → ℝ} (hN : 2 ≤ N) (hw₀ : ∀ j, 0 < w₀ j) (hp₀ : ∀ i, 0 < p₀ i)
    (hC1 : ∀ i, ContDiffAt ℝ 1 (c i) w₀) (ha : ∀ i j, 0 < univalenceJacobian (c' w₀) i j)
    (hzp : gdpZeroProfit c p₀ w₀) (k : Fin N) :
    ∃ j, ∃ d < 0,
      (∃ w : ℝ → Fin N → ℝ, w (p₀ j) = w₀ ∧
        ∀ᶠ s in 𝓝 (p₀ j), (∀ l, 0 < w s l) ∧ gdpZeroProfit c (Function.update p₀ j s) (w s)) ∧
      ∀ w : ℝ → Fin N → ℝ,
        (∀ᶠ s in 𝓝 (p₀ j), (∀ l, 0 < w s l) ∧
          gdpZeroProfit c (Function.update p₀ j s) (w s)) →
        HasDerivAt (fun s => w s k) d (p₀ j) ∧
          ∀ i, ∃ d' < 0, HasDerivAt (fun s => w s k / Function.update p₀ j s i) d' (p₀ j) := by
  obtain ⟨hc, hA⟩ := jonesRequirements_of_pMatrix (hd _ hw₀) (hP _ hw₀)
  obtain ⟨j, d, hd0, h⟩ := jonesScheinkman_solved (a := fun i j => univalenceJacobian (c' w₀) i j)
    hN hw₀ hp₀ hc ha hA k
  have hupd : ContinuousAt (fun s => Function.update p₀ j s) (p₀ j) :=
    (hasDerivAt_update p₀ j (p₀ j)).continuousAt
  refine ⟨j, d, hd0, ?_, fun w hw => ?_⟩
  · obtain ⟨ω, h0, h1, h2, -⟩ := equation_3_8_solved_exists hC1 hc hA hzp
    have h1' : ContinuousAt ω (Function.update p₀ j (p₀ j)) := by
      rw [Function.update_eq_self]; exact h1.continuousAt
    have hω : ContinuousAt (fun s => ω (Function.update p₀ j s)) (p₀ j) :=
      ContinuousAt.comp (f := fun s => Function.update p₀ j s) (g := ω) h1' hupd
    have h0' : ω (Function.update p₀ j (p₀ j)) = w₀ := by rw [Function.update_eq_self, h0]
    refine ⟨fun s => ω (Function.update p₀ j s), h0', ?_⟩
    have h2' : ∀ᶠ p in 𝓝 (Function.update p₀ j (p₀ j)), gdpZeroProfit c p (ω p) := by
      rw [Function.update_eq_self]; exact h2
    refine Filter.Eventually.and (eventually_all.2 fun l => ?_) (hupd.eventually h2')
    refine (continuousAt_pi.1 hω l).eventually (lt_mem_nhds ?_)
    simp only [h0']
    exact hw₀ l
  · have h3 := hw.self_of_nhds
    rw [Function.update_eq_self] at h3
    have h4 : w (p₀ j) = w₀ := factorPriceInsensitivity hd hP h3.1 hw₀ h3.2 hzp
    exact h w h4 (equation_3_8_solved_continuousAt hd hP (by rw [h4]; exact hC1) hupd
      (hw.mono fun s hs => hs.1) (hw.mono fun s hs => hs.2)) (hw.mono fun s hs => hs.2)

/-! ### Nonsingularity, and an instance -/

/-- Nonsingularity of `A` is needed in `equation_3_8_solved`, even with a continuous path: when two
goods use the two factors in the same proportions, `aᵢⱼ = 1`, and both prices equal `s`, the factor
prices `w = (s/2 + |s - 2|/4, s/2 - |s - 2|/4)` are positive at `s = 2` and continuous, and give
zero profits for all `s`, but are not differentiable at `s = 2`. -/
theorem equation_3_8_solved_needs_regular :
    ∃ w : ℝ → Fin 2 → ℝ, Continuous w ∧ (∀ j, 0 < w 2 j) ∧
      (∀ s, gdpZeroProfit (fun _ => gdpLinear (fun _ : Fin 2 => (1 : ℝ))) (fun _ : Fin 2 => s)
        (w s)) ∧ ¬ DifferentiableAt ℝ w 2 := by
  refine ⟨fun s => ![s / 2 + |s - 2| / 4, s / 2 - |s - 2| / 4], ?_, ?_, fun s i => ?_, fun h => ?_⟩
  · refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous fun s : ℝ => s / 2 + |s - 2| / 4
      fun_prop
    · change Continuous fun s : ℝ => s / 2 - |s - 2| / 4
      fun_prop
  · intro j
    fin_cases j <;> simp
  · change s = gdpLinear (fun _ => 1) ![s / 2 + |s - 2| / 4, s / 2 - |s - 2| / 4]
    rw [gdpLinear_apply, Fin.sum_univ_two]
    simp
  · have h0 : DifferentiableAt ℝ (fun s : ℝ => s / 2 + |s - 2| / 4) 2 := by
      simpa using differentiableAt_pi.1 h 0
    have h1 : DifferentiableAt ℝ (fun s : ℝ => |s - 2|) 2 := by
      refine ((h0.sub (differentiableAt_id.div_const 2)).mul_const 4).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp
    have h1' : DifferentiableAt ℝ (fun s : ℝ => |s - 2|) ((0 : ℝ) + 2) := by simpa using h1
    have h2 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      have := DifferentiableAt.comp (0 : ℝ) h1'
        ((differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).add_const 2)
      simpa [Function.comp_def] using this
    exact not_differentiableAt_abs_zero h2

/-- Non-vacuity of the solved Jones–Scheinkman theorem: the Leontief economy `A = [[2, 1], [1, 2]]`
with `cᵢ(w) = ∑ⱼ aᵢⱼ wⱼ`, at `w₀ = (1, 1)` and `p₀ = (3, 3)`. All hypotheses of
`jonesScheinkman_realReturn_solved` hold, so each factor has a natural enemy. -/
theorem jonesScheinkman_solved_instance (k : Fin 2) :
    ∃ j : Fin 2, ∃ d < 0,
      (∃ w : ℝ → Fin 2 → ℝ, w 3 = (fun _ => 1) ∧
        ∀ᶠ s in 𝓝 3, (∀ l, 0 < w s l) ∧
          gdpZeroProfit (fun i => gdpLinear ((!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i))
            (Function.update (fun _ => 3) j s) (w s)) ∧
      ∀ w : ℝ → Fin 2 → ℝ,
        (∀ᶠ s in 𝓝 3, (∀ l, 0 < w s l) ∧
          gdpZeroProfit (fun i => gdpLinear ((!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i))
            (Function.update (fun _ => 3) j s) (w s)) →
        HasDerivAt (fun s => w s k) d 3 ∧
          ∀ i, ∃ d' < 0,
            HasDerivAt (fun s => w s k / Function.update (fun _ => (3 : ℝ)) j s i) d' 3 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2] with hA
  have hJ : univalenceJacobian (ContinuousLinearMap.pi fun i => gdpLinear (A i)) = A := by
    ext i j
    simp [univalenceJacobian, gdpLinear_apply, Pi.single_apply]
  refine jonesScheinkman_realReturn_solved (c := fun i => gdpLinear (A i))
    (c' := fun _ => ContinuousLinearMap.pi fun i => gdpLinear (A i)) (p₀ := fun _ => 3)
    (w₀ := fun _ => 1) (fun w _ => ?_) (fun w _ => ?_) le_rfl (fun _ => one_pos)
    (fun _ => by norm_num) (fun i => (gdpLinear (A i)).contDiff.contDiffAt) ?_ ?_ k
  · exact hasFDerivAt_pi.2 fun i => (gdpLinear (A i)).hasFDerivAt
  · rw [hJ, univalenceIsPMatrix_fin_two_iff, det_fin_two]
    norm_num [hA]
  · intro i j
    rw [hJ]
    fin_cases i <;> fin_cases j <;> norm_num [hA]
  · intro i
    change (3 : ℝ) = gdpLinear (A i) (fun _ => 1)
    rw [gdpLinear_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num [hA]

end Feenstra.ManyGoodsFactors

set_option linter.style.longLine false
#print axioms Feenstra.ManyGoodsFactors.univalenceMask
#print axioms Feenstra.ManyGoodsFactors.univalenceIsPMatrix
#print axioms Feenstra.ManyGoodsFactors.univalenceMask_det
#print axioms Feenstra.ManyGoodsFactors.univalenceMask_mulVec_of_not_mem
#print axioms Feenstra.ManyGoodsFactors.univalenceMask_mulVec_of_mem
#print axioms Feenstra.ManyGoodsFactors.univalenceMask_mulVec_of_support
#print axioms Feenstra.ManyGoodsFactors.univalenceMask_transpose
#print axioms Feenstra.ManyGoodsFactors.univalenceIsPMatrix_transpose
#print axioms Feenstra.ManyGoodsFactors.univalence_det_of_col_single
#print axioms Feenstra.ManyGoodsFactors.univalence_cramer_diag
#print axioms Feenstra.ManyGoodsFactors.univalence_nonneg_eq_zero
#print axioms Feenstra.ManyGoodsFactors.univalence_clm_apply
#print axioms Feenstra.ManyGoodsFactors.univalence_gordan
#print axioms Feenstra.ManyGoodsFactors.univalence_semipositive
#print axioms Feenstra.ManyGoodsFactors.univalenceJacobian
#print axioms Feenstra.ManyGoodsFactors.univalenceJacobian_mulVec
#print axioms Feenstra.ManyGoodsFactors.univalence_block
#print axioms Feenstra.ManyGoodsFactors.univalenceReflect
#print axioms Feenstra.ManyGoodsFactors.univalenceReflect_apply
#print axioms Feenstra.ManyGoodsFactors.univalenceReflect_reflect
#print axioms Feenstra.ManyGoodsFactors.univalenceIsPMatrix_reflect
#print axioms Feenstra.ManyGoodsFactors.univalence_galeNikaido
#print axioms Feenstra.ManyGoodsFactors.gdpZeroProfit
#print axioms Feenstra.ManyGoodsFactors.gdpFullEmployment
#print axioms Feenstra.ManyGoodsFactors.equation_3_2
#print axioms Feenstra.ManyGoodsFactors.gdpRevenueSet
#print axioms Feenstra.ManyGoodsFactors.gdpFunction
#print axioms Feenstra.ManyGoodsFactors.gdp_isGreatest
#print axioms Feenstra.ManyGoodsFactors.equation_3_3
#print axioms Feenstra.ManyGoodsFactors.gdp_fderiv_eq_of_support
#print axioms Feenstra.ManyGoodsFactors.gdpLinear
#print axioms Feenstra.ManyGoodsFactors.gdpLinear_apply
#print axioms Feenstra.ManyGoodsFactors.gdpLinear_single
#print axioms Feenstra.ManyGoodsFactors.equation_3_4a
#print axioms Feenstra.ManyGoodsFactors.equation_3_4b
#print axioms Feenstra.ManyGoodsFactors.gdpOutput
#print axioms Feenstra.ManyGoodsFactors.gdpFactorPrice
#print axioms Feenstra.ManyGoodsFactors.gdp_fderiv_apply_const
#print axioms Feenstra.ManyGoodsFactors.equation_3_4c
#print axioms Feenstra.ManyGoodsFactors.gdpOneGood
#print axioms Feenstra.ManyGoodsFactors.gdpOneGood_eqm
#print axioms Feenstra.ManyGoodsFactors.gdpOneGood_gdp
#print axioms Feenstra.ManyGoodsFactors.gdp_oneGood_instance
#print axioms Feenstra.ManyGoodsFactors.factorIntensityReversal_det_zero
#print axioms Feenstra.ManyGoodsFactors.factorIntensityReversal_minor_zero
#print axioms Feenstra.ManyGoodsFactors.univalenceIsPMatrix_fin_two_iff
#print axioms Feenstra.ManyGoodsFactors.factorPriceInsensitivity
#print axioms Feenstra.ManyGoodsFactors.fpiLeontief
#print axioms Feenstra.ManyGoodsFactors.fpiLeontief_conditions
#print axioms Feenstra.ManyGoodsFactors.factorPriceInsensitivity_printed_false
#print axioms Feenstra.ManyGoodsFactors.fpiLeontiefDeriv
#print axioms Feenstra.ManyGoodsFactors.factorPriceInsensitivity_instance
#print axioms Feenstra.ManyGoodsFactors.gdp_euler
#print axioms Feenstra.ManyGoodsFactors.equation_3_7
#print axioms Feenstra.ManyGoodsFactors.equation_3_7_secondDeriv
#print axioms Feenstra.ManyGoodsFactors.factorPriceEqualization_square
#print axioms Feenstra.ManyGoodsFactors.fpeSet_eq_image_box
#print axioms Feenstra.ManyGoodsFactors.equation_3_10
#print axioms Feenstra.ManyGoodsFactors.jonesTheta
#print axioms Feenstra.ManyGoodsFactors.jonesTheta_sum_one
#print axioms Feenstra.ManyGoodsFactors.equation_3_8
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_exists_ge
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_exists_le
#print axioms Feenstra.ManyGoodsFactors.weakStolperSamuelson
#print axioms Feenstra.ManyGoodsFactors.weakStolperSamuelson_strict
#print axioms Feenstra.ManyGoodsFactors.equation_3_9
#print axioms Feenstra.ManyGoodsFactors.weakRybczynski
#print axioms Feenstra.ManyGoodsFactors.weakRybczynski_printed_false
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_realReturn
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkmanBilinear
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkmanBilinear_apply
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_bilinear_output
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_bilinear_rybczynski
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_instance
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkmanFriendA
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkmanFriend_w3
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_noNaturalFriend
#print axioms Feenstra.ManyGoodsFactors.specificFactors_equation_3_12
#print axioms Feenstra.ManyGoodsFactors.specificFactors_equation_3_12_instance
#print axioms Feenstra.ManyGoodsFactors.specificFactors_wage_strictMono_K1
#print axioms Feenstra.ManyGoodsFactors.specificFactors_wage_p1
#print axioms Feenstra.ManyGoodsFactors.equation_3_13
#print axioms Feenstra.ManyGoodsFactors.specificFactors_labour_noNaturalEnemy
#print axioms Feenstra.ManyGoodsFactors.equation_3_14
#print axioms Feenstra.ManyGoodsFactors.specificFactors_wage_between
#print axioms Feenstra.ManyGoodsFactors.equation_3_14_prime
#print axioms Feenstra.ManyGoodsFactors.specificFactors_footnote_6
#print axioms Feenstra.ManyGoodsFactors.specificFactors_footnote_7
#print axioms Feenstra.ManyGoodsFactors.specificFactors_footnote_7_instance
#print axioms Feenstra.ManyGoodsFactors.specificFactors_increase_K1
#print axioms Feenstra.ManyGoodsFactors.specificFactors_footnote_8
#print axioms Feenstra.ManyGoodsFactors.specificFactors_increase_L
#print axioms Feenstra.ManyGoodsFactors.problem_3_3_a
#print axioms Feenstra.ManyGoodsFactors.problem_3_3_b
#print axioms Feenstra.ManyGoodsFactors.problem_3_3_wage_ambiguous
#print axioms Feenstra.ManyGoodsFactors.problem_3_3_wage_rises
#print axioms Feenstra.ManyGoodsFactors.TranslogParams
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.mk
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.α₀
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.α
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.β
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.γ
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.δ
#print axioms Feenstra.ManyGoodsFactors.TranslogParams.φ
#print axioms Feenstra.ManyGoodsFactors.translogLnG
#print axioms Feenstra.ManyGoodsFactors.translogGDP
#print axioms Feenstra.ManyGoodsFactors.translogPriceRestrictions
#print axioms Feenstra.ManyGoodsFactors.translogEndowmentRestrictions
#print axioms Feenstra.ManyGoodsFactors.translogOutputShare
#print axioms Feenstra.ManyGoodsFactors.translogFactorShare
#print axioms Feenstra.ManyGoodsFactors.translogOutput
#print axioms Feenstra.ManyGoodsFactors.translogFactorPrice
#print axioms Feenstra.ManyGoodsFactors.translogSwap
#print axioms Feenstra.ManyGoodsFactors.translogLnG_swap
#print axioms Feenstra.ManyGoodsFactors.translogFactorShare_eq_swap
#print axioms Feenstra.ManyGoodsFactors.translogFactorPrice_eq_swap
#print axioms Feenstra.ManyGoodsFactors.translogPriceRestrictions_swap
#print axioms Feenstra.ManyGoodsFactors.translogEndowmentRestrictions_swap
#print axioms Feenstra.ManyGoodsFactors.translogQuad
#print axioms Feenstra.ManyGoodsFactors.translogLnG_line
#print axioms Feenstra.ManyGoodsFactors.translog_update_eq
#print axioms Feenstra.ManyGoodsFactors.translog_sum_single_mul
#print axioms Feenstra.ManyGoodsFactors.translogOutputShare_line
#print axioms Feenstra.ManyGoodsFactors.translog_hasDerivAt_quadratic
#print axioms Feenstra.ManyGoodsFactors.translog_hasDerivAt_line
#print axioms Feenstra.ManyGoodsFactors.equation_3_18
#print axioms Feenstra.ManyGoodsFactors.equation_3_19
#print axioms Feenstra.ManyGoodsFactors.translog_log_update
#print axioms Feenstra.ManyGoodsFactors.equation_3_18_level
#print axioms Feenstra.ManyGoodsFactors.equation_3_19_level
#print axioms Feenstra.ManyGoodsFactors.translogOutputShare_sum_eq
#print axioms Feenstra.ManyGoodsFactors.translogOutputShare_sum
#print axioms Feenstra.ManyGoodsFactors.translogFactorShare_sum
#print axioms Feenstra.ManyGoodsFactors.problem_3_2_a
#print axioms Feenstra.ManyGoodsFactors.problem_3_2_b
#print axioms Feenstra.ManyGoodsFactors.equation_3_16
#print axioms Feenstra.ManyGoodsFactors.equation_3_17
#print axioms Feenstra.ManyGoodsFactors.translog_hasDerivAt_logLevel
#print axioms Feenstra.ManyGoodsFactors.translogOutputShare_hasDerivAt_line
#print axioms Feenstra.ManyGoodsFactors.translog_sum_mul_single
#print axioms Feenstra.ManyGoodsFactors.equation_3_20
#print axioms Feenstra.ManyGoodsFactors.translog_supply_elasticity
#print axioms Feenstra.ManyGoodsFactors.equation_3_21
#print axioms Feenstra.ManyGoodsFactors.equation_3_22
#print axioms Feenstra.ManyGoodsFactors.equation_3_22_ne
#print axioms Feenstra.ManyGoodsFactors.translog_fpi_local_iff
#print axioms Feenstra.ManyGoodsFactors.translog_fpi_not_global
#print axioms Feenstra.ManyGoodsFactors.translogTechGDP
#print axioms Feenstra.ManyGoodsFactors.equation_3_24
#print axioms Feenstra.ManyGoodsFactors.equation_3_25
#print axioms Feenstra.ManyGoodsFactors.translogSumZero
#print axioms Feenstra.ManyGoodsFactors.translogSymColSumZero
#print axioms Feenstra.ManyGoodsFactors.translogSymmetric
#print axioms Feenstra.ManyGoodsFactors.translogRowSumZero
#print axioms Feenstra.ManyGoodsFactors.translogColSumZero
#print axioms Feenstra.ManyGoodsFactors.translogRowColSumZero
#print axioms Feenstra.ManyGoodsFactors.translog_finrank_eq_of_bijective
#print axioms Feenstra.ManyGoodsFactors.translogSumZero_finrank
#print axioms Feenstra.ManyGoodsFactors.translogRowSumZero_finrank
#print axioms Feenstra.ManyGoodsFactors.translogColSumZero_finrank
#print axioms Feenstra.ManyGoodsFactors.translogRowColSumZero_finrank
#print axioms Feenstra.ManyGoodsFactors.translogSymmetric_finrank
#print axioms Feenstra.ManyGoodsFactors.translogSymColSumZero_finrank
#print axioms Feenstra.ManyGoodsFactors.footnote_11_gamma
#print axioms Feenstra.ManyGoodsFactors.footnote_11_delta
#print axioms Feenstra.ManyGoodsFactors.footnote_11_phi
#print axioms Feenstra.ManyGoodsFactors.footnote_11
#print axioms Feenstra.ManyGoodsFactors.kohli_observation_count
#print axioms Feenstra.ManyGoodsFactors.footnote_16_gamma
#print axioms Feenstra.ManyGoodsFactors.footnote_16
#print axioms Feenstra.ManyGoodsFactors.footnote_16_printed_false
#print axioms Feenstra.ManyGoodsFactors.footnote_16_total
#print axioms Feenstra.ManyGoodsFactors.moreGoodsFeasible
#print axioms Feenstra.ManyGoodsFactors.moreGoodsGDP
#print axioms Feenstra.ManyGoodsFactors.moreGoods_zeroProfit_nongeneric
#print axioms Feenstra.ManyGoodsFactors.moreGoods_zeroProfit_measure_zero
#print axioms Feenstra.ManyGoodsFactors.moreGoods_exists_ker
#print axioms Feenstra.ManyGoodsFactors.moreGoods_outputs_indeterminate
#print axioms Feenstra.ManyGoodsFactors.moreGoods_gdp_eq
#print axioms Feenstra.ManyGoodsFactors.moreGoods_ruled_segment
#print axioms Feenstra.ManyGoodsFactors.moreGoods_bddAbove
#print axioms Feenstra.ManyGoodsFactors.moreGoods_deriv_eq_of_optimal
#print axioms Feenstra.ManyGoodsFactors.footnote_17
#print axioms Feenstra.ManyGoodsFactors.footnote_17_instance
#print axioms Feenstra.ManyGoodsFactors.moreGoodsFPESet
#print axioms Feenstra.ManyGoodsFactors.equation_3_26
#print axioms Feenstra.ManyGoodsFactors.moreGoods_fpeSet_iff
#print axioms Feenstra.ManyGoodsFactors.moreGoods_fpeSet_zonotope
#print axioms Feenstra.ManyGoodsFactors.moreGoods_fpeSet_foreign
#print axioms Feenstra.ManyGoodsFactors.moreGoods_chain_mem
#print axioms Feenstra.ManyGoodsFactors.moreGoods_chain_foreign_mem
#print axioms Feenstra.ManyGoodsFactors.moreGoods_fpe_gdp
#print axioms Feenstra.ManyGoodsFactors.moreGoods_fpeSet_indeterminate
#print axioms Feenstra.ManyGoodsFactors.equation_3_27
#print axioms Feenstra.ManyGoodsFactors.moreGoodsDeterminate
#print axioms Feenstra.ManyGoodsFactors.bernsteinWeinstein_identity_regressors
#print axioms Feenstra.ManyGoodsFactors.bernsteinWeinstein_identity
#print axioms Feenstra.ManyGoodsFactors.bernsteinWeinsteinRegressors
#print axioms Feenstra.ManyGoodsFactors.bernsteinWeinstein_identity_intercept
#print axioms Feenstra.ManyGoodsFactors.bernsteinWeinstein_test_uninformative
#print axioms Feenstra.ManyGoodsFactors.bernsteinWeinstein_test_printed_false
#print axioms Feenstra.ManyGoodsFactors.hoContinuumUnitCost
#print axioms Feenstra.ManyGoodsFactors.hoContinuumLeontief
#print axioms Feenstra.ManyGoodsFactors.hoContinuumLeontiefCost
#print axioms Feenstra.ManyGoodsFactors.hoContinuumLeontief_hom
#print axioms Feenstra.ManyGoodsFactors.hoContinuumUnitCost_leontief
#print axioms Feenstra.ManyGoodsFactors.hoContinuumLogUtility
#print axioms Feenstra.ManyGoodsFactors.hoContinuumDemand
#print axioms Feenstra.ManyGoodsFactors.equation_3_30_budget
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_gibbs_pointwise
#print axioms Feenstra.ManyGoodsFactors.equation_3_30
#print axioms Feenstra.ManyGoodsFactors.hoContinuumAutarkyOutput
#print axioms Feenstra.ManyGoodsFactors.equation_3_31
#print axioms Feenstra.ManyGoodsFactors.hoContinuumRelDemand
#print axioms Feenstra.ManyGoodsFactors.equation_3_32
#print axioms Feenstra.ManyGoodsFactors.footnote_20_output
#print axioms Feenstra.ManyGoodsFactors.footnote_20
#print axioms Feenstra.ManyGoodsFactors.equation_3_31_prime_indeterminate
#print axioms Feenstra.ManyGoodsFactors.equation_3_31_prime_instance
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.mk
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.hom
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.shephard
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.euler
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.costMin
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.aL_pos
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.aK_pos
#print axioms Feenstra.ManyGoodsFactors.HOContinuumTechnology.fir
#print axioms Feenstra.ManyGoodsFactors.hoContinuumTechnology_leontief
#print axioms Feenstra.ManyGoodsFactors.hoContinuumTechnology_leontief_strictFIR
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_costRatio_antitoneOn
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_costRatio_strictAntiOn
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_cost_eq_rental_mul
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_cost_pos
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_ratio_le_of_scaled
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_ratio_lt_of_scaled
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_singleCrossing
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_singleCrossing_strict
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_singleCrossing_instance
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_crossing_unique
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_specialisation
#print axioms Feenstra.ManyGoodsFactors.hoContinuumTechnology_uniform
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_crossing_unique_printed_false
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_chain_strict_printed_false
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_cheapest_somewhere
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_crossing_exists
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_specialisation_instance
#print axioms Feenstra.ManyGoodsFactors.hoContinuumPrice
#print axioms Feenstra.ManyGoodsFactors.equation_3_33_home
#print axioms Feenstra.ManyGoodsFactors.equation_3_33_foreign
#print axioms Feenstra.ManyGoodsFactors.equation_3_34a
#print axioms Feenstra.ManyGoodsFactors.equation_3_34b
#print axioms Feenstra.ManyGoodsFactors.equation_3_34
#print axioms Feenstra.ManyGoodsFactors.equation_3_35a
#print axioms Feenstra.ManyGoodsFactors.equation_3_35b
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_relDemand_scale
#print axioms Feenstra.ManyGoodsFactors.figure_3_11_antitone
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_income_eq_output_value
#print axioms Feenstra.ManyGoodsFactors.equation_3_36_iff
#print axioms Feenstra.ManyGoodsFactors.equation_3_36
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_labourIntensity_le
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_chain
#print axioms Feenstra.ManyGoodsFactors.hoContinuum_chain_strict
#print axioms Feenstra.ManyGoodsFactors.dfsHOPredictedReq
#print axioms Feenstra.ManyGoodsFactors.dfsHOResidual
#print axioms Feenstra.ManyGoodsFactors.equation_3_37
#print axioms Feenstra.ManyGoodsFactors.equation_3_37_perfectFit
#print axioms Feenstra.ManyGoodsFactors.dfsHO_capitalIntensity_lt
#print axioms Feenstra.ManyGoodsFactors.dfsHODelta
#print axioms Feenstra.ManyGoodsFactors.footnote_22
#print axioms Feenstra.ManyGoodsFactors.footnote_22_delta_eq_one
#print axioms Feenstra.ManyGoodsFactors.footnote_22_delta_lt_one
#print axioms Feenstra.ManyGoodsFactors.bilateralHOVFactorContent
#print axioms Feenstra.ManyGoodsFactors.bilateralHOVPropExports
#print axioms Feenstra.ManyGoodsFactors.bilateralHOV_equation_3_40
#print axioms Feenstra.ManyGoodsFactors.bilateralHOV_perfectFit
#print axioms Feenstra.ManyGoodsFactors.bilateralHOVSignTest
#print axioms Feenstra.ManyGoodsFactors.bilateralHOV_signTest
#print axioms Feenstra.ManyGoodsFactors.bilateralHOV_equation_3_40_needs_proportional
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.mk
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.f₁
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.f₁L
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.f₁K
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.f₂
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.f₂L
#print axioms Feenstra.ManyGoodsFactors.SpecificFactorsTech.f₂K
#print axioms Feenstra.ManyGoodsFactors.specificFactorsIsTech
#print axioms Feenstra.ManyGoodsFactors.specificFactorsIsModel
#print axioms Feenstra.ManyGoodsFactors.specificFactorsEquilibrium
#print axioms Feenstra.ManyGoodsFactors.specificFactors_chain
#print axioms Feenstra.ManyGoodsFactors.specificFactors_euler
#print axioms Feenstra.ManyGoodsFactors.specificFactors_marginal_homogeneous
#print axioms Feenstra.ManyGoodsFactors.specificFactors_cross_eq
#print axioms Feenstra.ManyGoodsFactors.specificFactors_rental_eq
#print axioms Feenstra.ManyGoodsFactors.specificFactors_gap_strictAntiOn
#print axioms Feenstra.ManyGoodsFactors.specificFactors_unique
#print axioms Feenstra.ManyGoodsFactors.specificFactors_local_exists
#print axioms Feenstra.ManyGoodsFactors.specificFactors_path_exists
#print axioms Feenstra.ManyGoodsFactors.specificFactors_path_hasDerivAt
#print axioms Feenstra.ManyGoodsFactors.specificFactors_jones
#print axioms Feenstra.ManyGoodsFactors.equation_3_13_solved
#print axioms Feenstra.ManyGoodsFactors.specificFactors_labour_noNaturalEnemy_solved
#print axioms Feenstra.ManyGoodsFactors.equation_3_14_prime_solved
#print axioms Feenstra.ManyGoodsFactors.equation_3_14_solved
#print axioms Feenstra.ManyGoodsFactors.equation_3_14_prime_solved_exists
#print axioms Feenstra.ManyGoodsFactors.specificFactors_increase_K1_solved
#print axioms Feenstra.ManyGoodsFactors.specificFactors_footnote_8_solved
#print axioms Feenstra.ManyGoodsFactors.specificFactors_increase_L_solved
#print axioms Feenstra.ManyGoodsFactors.specificFactors_solved_needs_secondOrder
#print axioms Feenstra.ManyGoodsFactors.specificFactorsSqrtTech
#print axioms Feenstra.ManyGoodsFactors.specificFactorsSqrtTech_isModel
#print axioms Feenstra.ManyGoodsFactors.specificFactorsSqrtTech_secondOrder
#print axioms Feenstra.ManyGoodsFactors.specificFactors_solved_instance
#print axioms Feenstra.ManyGoodsFactors.jonesRequirementsEquiv
#print axioms Feenstra.ManyGoodsFactors.jonesRequirementsEquiv_apply
#print axioms Feenstra.ManyGoodsFactors.jonesRequirementsEquiv_symm_apply
#print axioms Feenstra.ManyGoodsFactors.jonesRequirements_hasFDerivAt
#print axioms Feenstra.ManyGoodsFactors.equation_3_8_solved
#print axioms Feenstra.ManyGoodsFactors.equation_3_8_solved_exists
#print axioms Feenstra.ManyGoodsFactors.jonesRequirements_of_pMatrix
#print axioms Feenstra.ManyGoodsFactors.equation_3_8_solved_continuousAt
#print axioms Feenstra.ManyGoodsFactors.weakStolperSamuelson_solved
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_inverse_signs
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_solved
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_realReturn_solved
#print axioms Feenstra.ManyGoodsFactors.equation_3_8_solved_needs_regular
#print axioms Feenstra.ManyGoodsFactors.jonesScheinkman_solved_instance
