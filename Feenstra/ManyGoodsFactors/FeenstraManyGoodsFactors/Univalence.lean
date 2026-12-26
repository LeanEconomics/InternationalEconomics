/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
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
