/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraManyGoodsFactors.GDPFunction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Basic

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
