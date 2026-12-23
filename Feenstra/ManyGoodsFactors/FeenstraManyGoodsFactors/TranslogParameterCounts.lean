/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Free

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
