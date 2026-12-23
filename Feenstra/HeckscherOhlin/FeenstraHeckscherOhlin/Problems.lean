/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraHeckscherOhlin.HOV
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Problem 2.2: HOV with nonhomothetic (linear expenditure system) tastes (Feenstra, pp. 61–62)

Stone–Geary utility `U = ∏ᵢ (dᵢ - d̄ᵢ)^φᵢ` with `φᵢ > 0`, `∑ φᵢ = 1` (Hunter and Markusen 1988).

* (a): with income `I > p·d̄`, the demand `dᵢ = d̄ᵢ + φᵢ (I - p·d̄)/pᵢ` exhausts the budget and
  maximises `U` over all affordable bundles with `d ≥ d̄` (`problem_2_2_a_budget`,
  `problem_2_2_a`), by the weighted AM–GM inequality.
* (b): at unit prices, `dᵢ = δᵢ + φᵢ I` with `δᵢ = d̄ᵢ - φᵢ ∑ⱼ d̄ⱼ` and `∑ δᵢ = 0`
  (`problem_2_2_b`, `problem_2_2_b_sum`); interpretation: the budget share of good `i` falls with
  income exactly when `δᵢ > 0` (a necessity) (`problem_2_2_b_share`).
* (c): with total demand `D j = δ L j + φ E j`, the HOV equation becomes
  `A T i = V i - s i V w - A δ (L i - s i L w)` with `s i = E i / E w` the expenditure share
  (`problem_2_2_c`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- Feenstra, Problem 2.2(a), p. 62: the linear expenditure system demand
`dᵢ = d̄ᵢ + φᵢ (I - p·d̄)/pᵢ`. -/
noncomputable def problemLESDemand {γ : Type*} [Fintype γ] (p dbar φ : γ → ℝ) (I : ℝ) :
    γ → ℝ :=
  fun i => dbar i + φ i * (I - p ⬝ᵥ dbar) / p i

/-- Feenstra, Problem 2.2(a), p. 62: the LES demand spends the whole income, `p·d = I`. -/
theorem problem_2_2_a_budget {γ : Type*} [Fintype γ] (p dbar φ : γ → ℝ) (I : ℝ)
    (hp : ∀ i, 0 < p i) (hφ : ∑ i, φ i = 1) :
    p ⬝ᵥ problemLESDemand p dbar φ I = I := by
  have h : ∀ i, p i * problemLESDemand p dbar φ I i = p i * dbar i + φ i * (I - p ⬝ᵥ dbar) := by
    intro i
    rw [problemLESDemand, mul_add, mul_div_cancel₀ _ (hp i).ne']
  rw [dotProduct, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.sum_mul,
    hφ, one_mul, dotProduct]
  ring

/-- Feenstra, **Problem 2.2(a)**, p. 62: with positive prices, weights `φᵢ > 0` summing to one
and income above the cost of minimum consumption, the LES demand maximises the Stone–Geary
utility `∏ᵢ (dᵢ - d̄ᵢ)^φᵢ` over all bundles `d ≥ d̄` with `p·d ≤ I`. -/
theorem problem_2_2_a {γ : Type*} [Fintype γ] (p dbar φ : γ → ℝ) (I : ℝ) (hp : ∀ i, 0 < p i)
    (hφpos : ∀ i, 0 < φ i) (hφ : ∑ i, φ i = 1) (hI : p ⬝ᵥ dbar < I) (d : γ → ℝ)
    (hd : ∀ i, dbar i ≤ d i) (hbudget : p ⬝ᵥ d ≤ I) :
    ∏ i, (d i - dbar i) ^ φ i ≤ ∏ i, (problemLESDemand p dbar φ I i - dbar i) ^ φ i := by
  set m := I - p ⬝ᵥ dbar with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  -- rewrite both sides as `∏ (φᵢ/pᵢ)^φᵢ · ∏ xᵢ^φᵢ` with `xᵢ = pᵢ (dᵢ - d̄ᵢ)/φᵢ`
  have hsplit : ∀ e : γ → ℝ, (∀ i, 0 ≤ e i) →
      ∏ i, e i ^ φ i = (∏ i, (φ i / p i) ^ φ i) * ∏ i, (p i * e i / φ i) ^ φ i := by
    intro e he
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.mul_rpow (div_pos (hφpos i) (hp i)).le
      (div_nonneg (mul_nonneg (hp i).le (he i)) (hφpos i).le)]
    congr 1
    have := (hp i).ne'
    have := (hφpos i).ne'
    field_simp
  have hstar : ∀ i, problemLESDemand p dbar φ I i - dbar i = φ i * m / p i := by
    intro i
    rw [problemLESDemand, hm]
    ring
  have hxstar : ∀ i, p i * (problemLESDemand p dbar φ I i - dbar i) / φ i = m := by
    intro i
    rw [hstar i]
    have := (hp i).ne'
    have := (hφpos i).ne'
    field_simp
  have hC : 0 ≤ ∏ i, (φ i / p i) ^ φ i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (div_pos (hφpos i) (hp i)).le _
  have hL := hsplit (fun i => d i - dbar i) (fun i => sub_nonneg.2 (hd i))
  have hR := hsplit (fun i => problemLESDemand p dbar φ I i - dbar i)
    (fun i => by rw [hstar i]; exact (div_pos (mul_pos (hφpos i) hm0) (hp i)).le)
  beta_reduce at hL hR
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_ hC
  simp only [hxstar]
  rw [← Real.rpow_sum_of_pos hm0, hφ, Real.rpow_one]
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ φ
    (fun i => p i * (d i - dbar i) / φ i) (fun i _ => (hφpos i).le) hφ
    (fun i _ => div_nonneg (mul_nonneg (hp i).le (sub_nonneg.2 (hd i))) (hφpos i).le)
  have hsum : ∑ i, φ i * (p i * (d i - dbar i) / φ i) = p ⬝ᵥ d - p ⬝ᵥ dbar := by
    rw [← dotProduct_sub, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hφpos i).ne'
    field_simp
    rfl
  rw [hsum] at hamgm
  linarith

/-- Feenstra, **Problem 2.2(b)**, p. 62: at unit prices the LES demand is `dᵢ = δᵢ + φᵢ I` with
`δᵢ = d̄ᵢ - φᵢ ∑ⱼ d̄ⱼ`. -/
theorem problem_2_2_b {γ : Type*} [Fintype γ] (dbar φ : γ → ℝ) (I : ℝ) (i : γ) :
    problemLESDemand (fun _ => 1) dbar φ I i = (dbar i - φ i * ∑ j, dbar j) + φ i * I := by
  simp [problemLESDemand, dotProduct]
  ring

/-- Feenstra, Problem 2.2(b), p. 62: the coefficients `δᵢ = d̄ᵢ - φᵢ ∑ⱼ d̄ⱼ` sum to zero (they
are minimum consumptions measured relative to their mean). -/
theorem problem_2_2_b_sum {γ : Type*} [Fintype γ] (dbar φ : γ → ℝ) (hφ : ∑ i, φ i = 1) :
    ∑ i, (dbar i - φ i * ∑ j, dbar j) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hφ, one_mul, sub_self]

/-- Feenstra, Problem 2.2(b), p. 62, interpretation: with `dᵢ = δᵢ + φᵢ I` the budget share
`dᵢ / I = δᵢ / I + φᵢ` falls as income rises (`I < I'`) exactly when `δᵢ > 0`: goods with
positive `δᵢ` are necessities (Engel's law), goods with negative `δᵢ` luxuries. -/
theorem problem_2_2_b_share {δ φ I I' : ℝ} (hI : 0 < I) (hII' : I < I') :
    (δ + φ * I') / I' < (δ + φ * I) / I ↔ 0 < δ := by
  have hI' : 0 < I' := hI.trans hII'
  rw [div_lt_div_iff₀ hI' hI]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Feenstra, **Problem 2.2(c)**, p. 62: with total demand `D j = δ L j + φ E j` (`L j` the
population, `E j` total expenditure), full employment, world demand equal to world output and
`s i = E i / E w`, the HOV equation becomes `A T i = V i - s i V w - A δ (L i - s i L w)`: the
per-capita-income correction adds the factor content of the minimum-consumption terms. -/
theorem problem_2_2_c {ι γ κ : Type*} [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (δ φ : γ → ℝ) (L E : ι → ℝ)
    (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ j, D j = L j • δ + E j • φ)
    (hDw : ∑ j, D j = ∑ j, Y j) (hE : ∑ j, E j ≠ 0) (i : ι) :
    A *ᵥ (Y i - D i) = V i - (E i / ∑ j, E j) • ∑ j, V j -
      (L i - (E i / ∑ j, E j) * ∑ j, L j) • (A *ᵥ δ) := by
  set s := E i / ∑ j, E j with hs
  have hsum : ∑ j, D j = (∑ j, L j) • δ + (∑ j, E j) • φ := by
    rw [Finset.sum_congr rfl fun j _ => hD j, Finset.sum_add_distrib, Finset.sum_smul,
      Finset.sum_smul]
  have hEi : E i = s * ∑ j, E j := by rw [hs, div_mul_cancel₀ _ hE]
  have hDi : D i = s • ∑ j, Y j + (L i - s * ∑ j, L j) • δ := by
    rw [← hDw, hsum, hD i, hEi, smul_add, smul_smul, smul_smul, sub_smul, mul_comm s]
    abel
  rw [mulVec_sub, hfull, hDi, mulVec_add, mulVec_smul, mulVec_smul, mulVec_sum]
  simp only [hfull]
  abel

end Feenstra.HeckscherOhlin
