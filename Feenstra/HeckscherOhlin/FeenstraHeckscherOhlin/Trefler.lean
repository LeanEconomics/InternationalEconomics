/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraHeckscherOhlin.HOV
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Technology differences: Trefler (1993a, 1995, 1998) (Feenstra, Chapter 2, pp. 50–56)

* (2.7), p. 50: the HOV equation in efficiency units, `F i k = π i k V i k - s i ∑ⱼ π j k V j k`.
* **Theorem (Trefler 1993a)**, p. 50: with the United States as numeraire (`π US = 1`), the
  productivities solving (2.7) for every country exist and are unique whenever the factor
  contents balance over the world, `s US ≠ 0` and every other country's endowment is nonzero
  (`trefler1993a`, all factors at once `trefler1993a_all_factors`). This holds for **all** such
  data, not only "almost all": the coefficient matrix of the reduced system (the US equations
  dropped) has determinant `s US ∏ V i` (`trefler1993a_reduced_mulVec`,
  `trefler1993a_reduced_det`,
  `trefler1993a_reduced_isUnit`). Without the hypotheses uniqueness fails
  (`trefler1993a_not_unique_zero_endowment`, `trefler1993a_not_unique_zero_share`), and the
  solution need not be positive (`trefler1993a_negative_productivity`).
* **Problem 2.1**, p. 61: with zero factor content of trade, `π i = (s i / V i)/(s US / V US)`,
  so `π i / π j = (s i / V i)/(s j / V j)`; for labour this is relative GDP per capita (fn 16,
  Gabaix) (`problem_2_1`, `problem_2_1_ratio`, `problem_2_1_gabaix`).
* (2.8)–(2.10), pp. 52–53: uniform technology differences `δ i A i = A US` give
  `A US T i = δ i V i - s i ∑ⱼ δ j V j` (`equation_2_8`, `equation_2_9`, `equation_2_10`).
* (2.11)–(2.13), pp. 55–56: if every country's output is exported to each country in
  proportion to the importer's GDP share, `X i j = s j Y i` (2.11), the factor content of
  bilateral exports is `F i j = s j V i` (2.11′); with the algebra (2.12), the
  **Theorem (Trefler 1998)** (2.13) `V i - s i ∑ⱼ V j = ∑_{j≠i} F i j - ∑_{j≠i} F j i` holds as
  an identity (`equation_2_11_prime`, `equation_2_12`, `trefler1998_equation_2_13`); the implied
  net exports are `Y i - s i Y w` (`trefler1998_net_exports`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- Feenstra, (2.7), p. 50: the HOV equation in efficiency units for factor `k` (written for one
factor): `F i = π i V i - s i ∑ⱼ π j V j` for every country `i`. -/
def treflerEquation_2_7 {ι : Type*} [Fintype ι] (s V F π : ι → ℝ) : Prop :=
  ∀ i, F i = π i * V i - s i * ∑ j, π j * V j

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50, for one factor. Let the consumption shares sum
to one, the US share be nonzero, every non-US endowment be nonzero, and the factor contents
balance over the world, `∑ᵢ F i = 0` (as `F = A T` does when world trade balances). Then there
is exactly one productivity vector `π` with `π US = 1` solving (2.7) for **every** country
(the US included). -/
theorem trefler1993a {ι : Type*} [Fintype ι] (us : ι) (s V F : ι → ℝ)
    (hs : ∑ i, s i = 1) (hus : s us ≠ 0) (hV : ∀ i, i ≠ us → V i ≠ 0) (hF : ∑ i, F i = 0) :
    ∃! π : ι → ℝ, π us = 1 ∧ treflerEquation_2_7 s V F π := by
  classical
  set Z := (V us - F us) / s us with hZ
  have hZus : V us = F us + s us * Z := by
    rw [hZ, mul_div_cancel₀ _ hus]
    ring
  set π : ι → ℝ := fun i => if i = us then 1 else (F i + s i * Z) / V i with hπ
  have hz : ∀ i, π i * V i = F i + s i * Z := by
    intro i
    by_cases hi : i = us
    · subst hi
      simp [hπ, hZus]
    · simp only [hπ, hi, ↓reduceIte]
      exact div_mul_cancel₀ _ (hV i hi)
  have hsum : ∑ j, π j * V j = Z := by
    rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_add_distrib, hF, ← Finset.sum_mul, hs]
    ring
  refine ⟨π, ⟨by simp [hπ], fun i => ?_⟩, ?_⟩
  · rw [hsum, hz]
    ring
  · rintro π' ⟨h1, h2⟩
    have hZ' : ∑ j, π' j * V j = Z := by
      have := h2 us
      rw [h1, one_mul] at this
      rw [hZ, eq_div_iff hus]
      linarith
    funext i
    by_cases hi : i = us
    · rw [hi, h1]
      simp [hπ]
    · have := h2 i
      rw [hZ'] at this
      simp only [hπ, hi, ↓reduceIte]
      rw [eq_div_iff (hV i hi)]
      linarith

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50, all factors at once: under the hypotheses of
`trefler1993a` for every factor `k`, there is exactly one productivity array `π i k` with
`π US k = 1` such that (2.7) holds for every country and factor. -/
theorem trefler1993a_all_factors {ι κ : Type*} [Fintype ι] (us : ι)
    (s : ι → ℝ) (V F : ι → κ → ℝ) (hs : ∑ i, s i = 1) (hus : s us ≠ 0)
    (hV : ∀ i, i ≠ us → ∀ k, V i k ≠ 0) (hF : ∀ k, ∑ i, F i k = 0) :
    ∃! π : ι → κ → ℝ, (∀ k, π us k = 1) ∧
      ∀ i k, F i k = π i k * V i k - s i * ∑ j, π j k * V j k := by
  have h := fun k => trefler1993a us s (fun i => V i k) (fun i => F i k) hs hus
    (fun i hi => hV i hi k) (hF k)
  choose π hπ huniq using h
  refine ⟨fun i k => π k i, ⟨fun k => (hπ k).1, fun i k => (hπ k).2 i⟩, ?_⟩
  rintro π' ⟨h1, h2⟩
  funext i k
  have := huniq k (fun i => π' i k) ⟨h1 k, fun i => h2 i k⟩
  exact congrFun this i

/-- Feenstra, p. 50: the coefficient matrix `(I - s 1ᵀ) diag(V)` of the reduced system (2.7)
(US equations dropped, `π US = 1` moved to the right side): it maps `π` to
`π i V i - s i ∑ⱼ π j V j`. -/
theorem trefler1993a_reduced_mulVec {σ : Type*} [Fintype σ] [DecidableEq σ] (s V x : σ → ℝ) :
    ((1 - replicateCol Unit s * replicateRow Unit (fun _ => (1 : ℝ))) * diagonal V) *ᵥ x =
      fun i => x i * V i - s i * ∑ j, x j * V j := by
  ext i
  simp only [mulVec, dotProduct, diagonal, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    univ_unique, PUnit.default_eq_unit, replicateCol_apply, replicateRow_apply, mul_one, sum_const,
    card_singleton, one_smul, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [mul_comm (x i)]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- Feenstra, p. 50 (the determinant behind Trefler 1993a): by the matrix determinant lemma,
`det((I - s 1ᵀ) diag(V)) = (1 - ∑ s) ∏ V`. -/
theorem trefler1993a_det {σ : Type*} [Fintype σ] [DecidableEq σ] (s V : σ → ℝ) :
    ((1 - replicateCol Unit s * replicateRow Unit (fun _ => (1 : ℝ))) * diagonal V).det =
      (1 - ∑ i, s i) * ∏ i, V i := by
  have h : (1 : Matrix σ σ ℝ) - replicateCol Unit s * replicateRow Unit (fun _ => (1 : ℝ)) =
      1 + replicateCol Unit (-s) * replicateRow Unit (fun _ => (1 : ℝ)) := by
    ext i j
    simp [sub_eq_add_neg, Matrix.mul_apply]
  rw [det_mul, det_diagonal, h, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, sub_eq_add_neg]

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50, corrected from "for almost all datasets": the
reduced system over the non-US countries has determinant `s US ∏_{i ≠ US} V i` when the shares
sum to one, so it is nonsingular for every dataset with `s US ≠ 0` and nonzero endowments. -/
theorem trefler1993a_reduced_det {ι : Type*} [Fintype ι] [DecidableEq ι] (us : ι) (s V : ι → ℝ)
    (hs : ∑ i, s i = 1) :
    ((1 - replicateCol Unit (fun i : {i // i ≠ us} => s i) *
        replicateRow Unit (fun _ => (1 : ℝ))) * diagonal (fun i : {i // i ≠ us} => V i)).det =
      s us * ∏ i : {i // i ≠ us}, V i := by
  rw [trefler1993a_det]
  congr 1
  have h1 : ∑ i : {i // i ≠ us}, s i = ∑ i ∈ univ.erase us, s i :=
    (Finset.sum_subtype (univ.erase us) (fun i => by simp) s).symm
  rw [h1, Finset.sum_erase_eq_sub (mem_univ us), hs]
  ring

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50: the reduced system is nonsingular for every
dataset with `s US ≠ 0` and nonzero non-US endowments (so it has a unique solution for any
factor contents of trade). -/
theorem trefler1993a_reduced_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (us : ι)
    (s V : ι → ℝ) (hs : ∑ i, s i = 1) (hus : s us ≠ 0) (hV : ∀ i, i ≠ us → V i ≠ 0) :
    IsUnit ((1 - replicateCol Unit (fun i : {i // i ≠ us} => s i) *
        replicateRow Unit (fun _ => (1 : ℝ))) * diagonal (fun i : {i // i ≠ us} => V i)).det := by
  rw [trefler1993a_reduced_det us s V hs, isUnit_iff_ne_zero]
  exact mul_ne_zero hus (Finset.prod_ne_zero_iff.2 fun i _ => hV i i.2)

/-- Feenstra, p. 50: without nonzero endowments the productivities are not unique. With two
countries (US = 0), shares `(1/2, 1/2)`, endowments `(1, 0)` and factor contents
`(1/2, -1/2)`, both `π = (1, 0)` and `π = (1, 1)` solve (2.7). -/
theorem trefler1993a_not_unique_zero_endowment :
    treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 0] ![1 / 2, -1 / 2] ![1, 0] ∧
      treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 0] ![1 / 2, -1 / 2] ![1, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  refine ⟨fun i => ?_, fun i => ?_, fun h => by simpa using congrFun h 1⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> norm_num

/-- Feenstra, p. 50: without `s US ≠ 0` the productivities are not unique. With two countries
(US = 0), shares `(0, 1)`, endowments `(1, 1)` and factor contents `(1, -1)`, both `π = (1, 0)`
and `π = (1, 1)` solve (2.7). -/
theorem trefler1993a_not_unique_zero_share :
    treflerEquation_2_7 ![0, 1] ![1, 1] ![1, -1] ![1, 0] ∧
      treflerEquation_2_7 ![0, 1] ![1, 1] ![1, -1] ![1, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  refine ⟨fun i => ?_, fun i => ?_, fun h => by simpa using congrFun h 1⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_succ]

/-- Feenstra, pp. 50–51: nothing in the inversion of (2.7) guarantees positive productivities.
With two countries (US = 0), shares `(1/2, 1/2)`, endowments `(1, 1)` and factor contents
`(3, -3)`, the unique solution with `π US = 1` has `π 1 = -5 < 0`. -/
theorem trefler1993a_negative_productivity :
    ∀ π : Fin 2 → ℝ, π 0 = 1 → treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 1] ![3, -3] π →
      π 1 = -5 := by
  intro π h0 h
  have huniq := trefler1993a (0 : Fin 2) ![1 / 2, 1 / 2] ![1, 1] ![3, -3]
    (by simp [Fin.sum_univ_succ]; norm_num) (by norm_num)
    (fun i _ => by fin_cases i <;> simp) (by simp [Fin.sum_univ_succ])
  have hsol : treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 1] ![3, -3] ![1, -5] := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> norm_num
  have := huniq.unique ⟨h0, h⟩ ⟨by simp, hsol⟩
  rw [this]
  simp

/-- Feenstra, **Problem 2.1**, p. 61: if the factor content of trade is zero, the solution of
(2.7) with `π US = 1` is `π i = (s i / V i) / (s US / V US)`. -/
theorem problem_2_1 {ι : Type*} [Fintype ι] (us : ι) (s V π : ι → ℝ) (hus : s us ≠ 0)
    (hVus : V us ≠ 0) (h1 : π us = 1) (h : treflerEquation_2_7 s V (fun _ => 0) π) (i : ι)
    (hVi : V i ≠ 0) :
    π i = (s i / V i) / (s us / V us) := by
  have hZ : ∑ j, π j * V j = V us / s us := by
    have := h us
    rw [h1, one_mul] at this
    rw [eq_div_iff hus]
    linarith
  have hπV : π i * V i = s i * (V us / s us) := by
    have := h i
    rw [hZ] at this
    simp only at this
    linarith
  rw [eq_div_of_mul_eq hVi hπV]
  field_simp

/-- Feenstra, **Problem 2.1**, p. 61: with zero factor content of trade, relative productivities
are `π i / π j = (s i / V i) / (s j / V j)`. -/
theorem problem_2_1_ratio {ι : Type*} [Fintype ι] (us : ι) (s V π : ι → ℝ) (hus : s us ≠ 0)
    (hVus : V us ≠ 0) (h1 : π us = 1) (h : treflerEquation_2_7 s V (fun _ => 0) π) (i j : ι)
    (hVi : V i ≠ 0) (hVj : V j ≠ 0) (hsj : s j ≠ 0) :
    π i / π j = (s i / V i) / (s j / V j) := by
  rw [problem_2_1 us s V π hus hVus h1 h i hVi, problem_2_1 us s V π hus hVus h1 h j hVj]
  field_simp

/-- Feenstra, **Problem 2.1** and fn 16, p. 52 (Gabaix 1999): for labour, with GDP shares
`s i = GDP i / GDP w`, the zero-trade solution is relative GDP per capita,
`π i = (GDP i / L i) / (GDP US / L US)`. -/
theorem problem_2_1_gabaix {ι : Type*} [Fintype ι] (us : ι) (G L π : ι → ℝ) (Gw : ℝ)
    (hGw : Gw ≠ 0) (hGus : G us ≠ 0) (hLus : L us ≠ 0) (h1 : π us = 1)
    (h : treflerEquation_2_7 (fun i => G i / Gw) L (fun _ => 0) π) (i : ι) (hLi : L i ≠ 0) :
    π i = (G i / L i) / (G us / L us) := by
  rw [problem_2_1 us (fun i => G i / Gw) L π (div_ne_zero hGus hGw) hLus h1 h i hLi]
  field_simp

/-- Feenstra, (2.8), p. 52: uniform technology differences `δ i A i = A US` mean
`A i = A US / δ i` (for `δ i ≠ 0`). -/
theorem equation_2_8 {κ γ : Type*} (AUS Ai : Matrix κ γ ℝ) (δi : ℝ) (hδ : δi • Ai = AUS)
    (hδ0 : δi ≠ 0) : Ai = δi⁻¹ • AUS := by
  rw [← hδ, smul_smul, inv_mul_cancel₀ hδ0, one_smul]

/-- Feenstra, (2.9), p. 52: with country-specific technologies, full employment `A i Y i = V i`
and proportional consumption `D i = s i D w`, `D w = ∑ⱼ Y j`, the factor content of trade
measured with country `i`'s technology is `A i T i = V i - A i (s i ∑ⱼ Y j)`. -/
theorem equation_2_9 {ι γ κ : Type*} [Fintype ι] [Fintype γ] (A : ι → Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (Dw : γ → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (i : ι) :
    A i *ᵥ (Y i - D i) = V i - A i *ᵥ (s i • ∑ j, Y j) := by
  rw [mulVec_sub, hfull, hD, hDw]

/-- Feenstra, (2.10), p. 53: the HOV equation with uniform technology differences. If
`δ i A i = A US` for every country, then the factor content of trade measured with the US
technology is `F i US = A US T i = δ i V i - s i ∑ⱼ δ j V j`. -/
theorem equation_2_10 {ι γ κ : Type*} [Fintype ι] [Fintype γ] (AUS : Matrix κ γ ℝ)
    (A : ι → Matrix κ γ ℝ) (δ : ι → ℝ) (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (hδ : ∀ i, δ i • A i = AUS) (hfull : ∀ i, A i *ᵥ Y i = V i)
    (hD : ∀ i, D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (i : ι) :
    AUS *ᵥ (Y i - D i) = δ i • V i - s i • ∑ j, δ j • V j := by
  have hAY : ∀ j, AUS *ᵥ Y j = δ j • V j := by
    intro j
    rw [← hδ j, smul_mulVec, hfull]
  rw [mulVec_sub, hAY, hD, mulVec_smul, hDw, mulVec_sum]
  simp only [hAY]

/-- Feenstra, (2.11′), p. 55: if country `i`'s exports to `j ≠ i` are `X i j = s j Y i` (2.11)
and their factor content is measured with the exporter's technology, `F i j = A i X i j`, then
by full employment `F i j = s j V i`. -/
theorem equation_2_11_prime {ι γ κ : Type*} [Fintype γ] (A : ι → Matrix κ γ ℝ)
    (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (X : ι → ι → γ → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hX : ∀ i j, j ≠ i → X i j = s j • Y i) (i j : ι)
    (hji : j ≠ i) :
    A i *ᵥ X i j = s j • V i := by
  rw [hX i j hji, mulVec_smul, hfull]

/-- Feenstra, (2.12), p. 55: with the shares summing to one, country `i`'s relative endowment is
`V i - s i ∑ⱼ V j = (∑_{j≠i} s j) V i - s i ∑_{j≠i} V j`. -/
theorem equation_2_12 {ι κ : Type*} [Fintype ι] [DecidableEq ι] (V : ι → κ → ℝ) (s : ι → ℝ)
    (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j = (1 - s i) • V i - s i • ∑ j ∈ univ.erase i, V j ∧
      V i - s i • ∑ j, V j = (∑ j ∈ univ.erase i, s j) • V i - s i • ∑ j ∈ univ.erase i, V j := by
  have hV : ∑ j, V j = V i + ∑ j ∈ univ.erase i, V j := (add_sum_erase _ _ (mem_univ i)).symm
  have hsi : ∑ j ∈ univ.erase i, s j = 1 - s i := by
    rw [Finset.sum_erase_eq_sub (mem_univ i), hs]
  have h1 : V i - s i • ∑ j, V j = (1 - s i) • V i - s i • ∑ j ∈ univ.erase i, V j := by
    rw [hV, smul_add, sub_smul, one_smul]
    abel
  exact ⟨h1, by rw [hsi, h1]⟩

/-- Feenstra, **Theorem (Trefler 1998)**, (2.13), p. 56: if every country's output is exported
to each other country in proportion to the importer's GDP share (2.11), and bilateral factor
contents are measured with the exporter's technology, then the HOV equation holds as an
identity: `V i - s i ∑ⱼ V j = ∑_{j≠i} F i j - ∑_{j≠i} F j i`. -/
theorem trefler1998_equation_2_13 {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (A : ι → Matrix κ γ ℝ) (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (X : ι → ι → γ → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hX : ∀ i j, j ≠ i → X i j = s j • Y i)
    (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j =
      ∑ j ∈ univ.erase i, A i *ᵥ X i j - ∑ j ∈ univ.erase i, A j *ᵥ X j i := by
  have h1 : ∑ j ∈ univ.erase i, A i *ᵥ X i j = (∑ j ∈ univ.erase i, s j) • V i := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj =>
      equation_2_11_prime A Y V s X hfull hX i j (ne_of_mem_erase hj)
  have h2 : ∑ j ∈ univ.erase i, A j *ᵥ X j i = s i • ∑ j ∈ univ.erase i, V j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      equation_2_11_prime A Y V s X hfull hX j i (ne_of_mem_erase hj).symm
  rw [h1, h2]
  exact (equation_2_12 V s hs i).2

/-- Feenstra, p. 55: under (2.11) the net exports `T i = ∑_{j≠i} X i j - ∑_{j≠i} X j i` are
`Y i - s i ∑ⱼ Y j`, the same as with proportional consumption `D i = s i Y w`. -/
theorem trefler1998_net_exports {ι γ : Type*} [Fintype ι] [DecidableEq ι] (Y : ι → γ → ℝ)
    (s : ι → ℝ) (X : ι → ι → γ → ℝ) (hX : ∀ i j, j ≠ i → X i j = s j • Y i)
    (hs : ∑ i, s i = 1) (i : ι) :
    ∑ j ∈ univ.erase i, X i j - ∑ j ∈ univ.erase i, X j i = Y i - s i • ∑ j, Y j := by
  have h1 : ∑ j ∈ univ.erase i, X i j = (∑ j ∈ univ.erase i, s j) • Y i := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => hX i j (ne_of_mem_erase hj)
  have h2 : ∑ j ∈ univ.erase i, X j i = s i • ∑ j ∈ univ.erase i, Y j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj => hX j i (ne_of_mem_erase hj).symm
  rw [h1, h2]
  exact ((equation_2_12 Y s hs i).2).symm

end Feenstra.HeckscherOhlin
