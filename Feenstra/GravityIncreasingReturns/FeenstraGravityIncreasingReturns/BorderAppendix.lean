/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin

/-!
# Appendix: the geometric mean of the border effects

Feenstra, *Advanced International Trade* (2004), Chapter 5, Appendix, pp. 169–171, (5.48)–(5.50′)
and the Lemma (geometric mean of the Canada and U.S. border effects `= e^{−γ̂}`).

Write `aⁱ = (P̃ⁱ)^{σ−1}/(P̄ⁱ)^{σ−1} > 0` for the `n_C` Canadian provinces and `bⁱ` likewise for the
`n_U` U.S. states. By (5.38), trade with the border relative to trade without it is `aⁱaʲ` within
Canada, `bⁱbʲ` within the U.S., and `e^{γ̂}bⁱaʲ` across the border.

* (5.48)/(5.48′): the geometric mean over the `n(n−1)` ordered pairs `i ≠ j` of `aⁱaʲ` is
  `(Πᵢ aⁱ)^{2/n}` (`borderLemma_intra_prod`, `equation_5_48_prime`); for `n = 10` this is the
  book's exponent `1/5`, for `n = 30` (5.49′) it is `1/15`.
* (5.50)/(5.50′): the geometric mean over the `n_U n_C` pairs of `e^{γ̂}bⁱaʲ` is
  `e^{γ̂}(Πbⁱ)^{1/n_U}(Πaʲ)^{1/n_C}` (`borderLemma_cross_prod`, `equation_5_50_prime`), exponents
  `1/30` and `1/10` in the book; Canada-to-U.S. flows give the same value
  (`borderLemma_cross_symm`).
* **Lemma** (p. 170): the geometric mean of the two country border effects, (5.48′)/(5.50′) and
  (5.49′)/(5.50′), is `e^{−γ̂}` (`borderLemma`).
* **Correction** (p. 171): the proof says to take the geometric mean of (5.48′) and (5.49′) and
  divide "by the square of (5.50′)"; the divisor is (5.50′) itself
  (`borderLemma_square_printed_false`).
* The book's counting: 90, 180, 18, 1/5; 870, 1740, 58, 1/15; 300, 1/30, 1/10
  (`borderLemma_counting`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset

/-- The product over ordered pairs `i ≠ j` of `aⁱaʲ` is `(Πa)^{n−1}(Πa)^{n−1}`. -/
theorem borderLemma_intra_prod {n : ℕ} (hn : n ≠ 0) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∏ i, ∏ j ∈ univ.erase i, a i * a j = (∏ i, a i) ^ (n - 1) * (∏ i, a i) ^ (n - 1) := by
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have h1 : ∏ i, ∏ j ∈ univ.erase i, a i = (∏ i, a i) ^ (n - 1) := by
    simp only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [prod_pow]
  have h2 : ∏ i, ∏ j ∈ univ.erase i, a j = (∏ i, a i) ^ (n - 1) := by
    have e : (∏ i, ∏ j ∈ univ.erase i, a j) * ∏ i, a i = (∏ i, a i) ^ n := by
      rw [← prod_mul_distrib]
      simp only [prod_erase_mul _ _ (mem_univ _), prod_const, card_univ, Fintype.card_fin]
    rw [← pow_sub_one_mul hn] at e
    exact mul_right_cancel₀ hP.ne' e
  rw [prod_congr rfl fun i _ => prod_mul_distrib, prod_mul_distrib, h1, h2]

/-- Feenstra, (5.48)–(5.48′), p. 170 (and (5.49)–(5.49′), p. 171): for `n ≥ 2` regions, the
geometric mean over the `n(n−1)` ordered pairs `i ≠ j` of `aⁱaʲ` is `(Πᵢ aⁱ)^{2/n}`. -/
theorem equation_5_48_prime {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ i, ∏ j ∈ univ.erase i, a i * a j) ^ (1 / ((n : ℝ) * (n - 1))) =
      (∏ i, a i) ^ (2 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  rw [borderLemma_intra_prod hn0 a ha, ← pow_add, ← rpow_natCast, ← rpow_mul hP.le]
  congr 1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hcast : ((n - 1 + (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The product over the `n_U n_C` cross-border pairs of `e^{γ}bⁱaʲ` is
`(e^γ)^{n_U n_C}(Πb)^{n_C}(Πa)^{n_U}`. -/
theorem borderLemma_cross_prod {nU nC : ℕ} (b : Fin nU → ℝ) (a : Fin nC → ℝ) (γ : ℝ) :
    ∏ i, ∏ j, exp γ * b i * a j =
      exp γ ^ (nU * nC) * (∏ i, b i) ^ nC * (∏ j, a j) ^ nU := by
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
  ring

/-- Feenstra, (5.50)–(5.50′), p. 171: for `n_U, n_C ≥ 1`, the geometric mean over the
`n_U n_C` pairs (state `i`, province `j`) of `e^{γ}bⁱaʲ` is `e^{γ}(Πbⁱ)^{1/n_U}(Πaʲ)^{1/n_C}`. -/
theorem equation_5_50_prime {nU nC : ℕ} (hU : nU ≠ 0) (hC : nC ≠ 0) (b : Fin nU → ℝ)
    (a : Fin nC → ℝ) (hb : ∀ i, 0 < b i) (ha : ∀ j, 0 < a j) (γ : ℝ) :
    (∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((nU : ℝ) * nC)) =
      exp γ * (∏ i, b i) ^ (1 / (nU : ℝ)) * (∏ j, a j) ^ (1 / (nC : ℝ)) := by
  have hB : 0 < ∏ i, b i := prod_pos fun i _ => hb i
  have hA : 0 < ∏ j, a j := prod_pos fun j _ => ha j
  have hU' : (nU : ℝ) ≠ 0 := by exact_mod_cast hU
  have hC' : (nC : ℝ) ≠ 0 := by exact_mod_cast hC
  rw [borderLemma_cross_prod, mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_natCast (∏ i, b i),
    ← rpow_natCast (∏ j, a j), ← rpow_mul (exp_pos γ).le, ← rpow_mul hB.le, ← rpow_mul hA.le]
  push_cast
  rw [show (nU : ℝ) * nC * (1 / (nU * nC)) = 1 by field_simp,
    show (nC : ℝ) * (1 / (nU * nC)) = 1 / nU by field_simp,
    show (nU : ℝ) * (1 / (nU * nC)) = 1 / nC by field_simp, rpow_one]

/-- Feenstra, p. 171: the Canada-to-U.S. flows give the same geometric mean as (5.50). -/
theorem borderLemma_cross_symm {nU nC : ℕ} (b : Fin nU → ℝ) (a : Fin nC → ℝ) (γ : ℝ) :
    ∏ j, ∏ i, exp γ * a j * b i = ∏ i, ∏ j, exp γ * b i * a j := by
  rw [prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

/-- The square-root step: `√(A^{2/n}B^{2/m}) = A^{1/n}B^{1/m}`. -/
theorem borderLemma_sqrt {A B x y : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.sqrt (A ^ (2 * x) * B ^ (2 * y)) = A ^ x * B ^ y := by
  rw [show A ^ (2 * x) * B ^ (2 * y) = (A ^ x * B ^ y) ^ 2 by
      rw [mul_pow, mul_comm 2 x, mul_comm 2 y, rpow_mul hA.le, rpow_mul hB.le]
      norm_cast]
  exact Real.sqrt_sq (by positivity)

/-- **Lemma** (Feenstra, Appendix, p. 170). With `n_C, n_U ≥ 2` regions and positive ratios
`aⁱ, bⁱ` of multilateral-resistance terms with and without the border, let (5.48′), (5.49′) and
(5.50′) be the geometric means of the with/without trade ratios within Canada, within the U.S. and
across the border. The country border effects are (5.48′)/(5.50′) and (5.49′)/(5.50′), and their
geometric mean is `e^{−γ̂}`. -/
theorem borderLemma {nC nU : ℕ} (hC : 2 ≤ nC) (hU : 2 ≤ nU) (a : Fin nC → ℝ)
    (b : Fin nU → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (γ : ℝ) :
    Real.sqrt ((∏ i, ∏ j ∈ univ.erase i, a i * a j) ^ (1 / ((nC : ℝ) * (nC - 1))) /
        (∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((nU : ℝ) * nC)) *
      ((∏ i, ∏ j ∈ univ.erase i, b i * b j) ^ (1 / ((nU : ℝ) * (nU - 1))) /
        (∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((nU : ℝ) * nC)))) = exp (-γ) := by
  have hA : 0 < ∏ j, a j := prod_pos fun j _ => ha j
  have hB : 0 < ∏ i, b i := prod_pos fun i _ => hb i
  rw [equation_5_48_prime hC a ha, equation_5_48_prime hU b hb,
    equation_5_50_prime (by omega) (by omega) b a hb ha γ]
  set G := exp γ * (∏ i, b i) ^ (1 / (nU : ℝ)) * (∏ j, a j) ^ (1 / (nC : ℝ)) with hG
  have hG0 : 0 < G := by positivity
  have e : (∏ i, a i) ^ (2 / (nC : ℝ)) / G * ((∏ i, b i) ^ (2 / (nU : ℝ)) / G) =
      ((∏ i, a i) ^ (2 * (1 / (nC : ℝ))) * (∏ i, b i) ^ (2 * (1 / (nU : ℝ)))) / G ^ 2 := by
    rw [mul_one_div, mul_one_div]
    field_simp
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hG0.le, borderLemma_sqrt hA hB, hG,
    exp_neg]
  have h1 : 0 < (∏ i, b i) ^ (1 / (nU : ℝ)) := by positivity
  have h2 : 0 < (∏ j, a j) ^ (1 / (nC : ℝ)) := by positivity
  field_simp

/-- Feenstra, Appendix proof, p. 171, printed step false: "taking the geometric mean of (5.48′)
and (5.49′), and dividing by the square of (5.50′), we obtain `e^{−γ̂}`". With the book's
`n_C = 10`, `n_U = 30`, all ratios `aⁱ = bⁱ = 1` and `γ̂ = 1` this gives `e^{−2} ≠ e^{−1}`. -/
theorem borderLemma_square_printed_false :
    ¬ ∀ (a : Fin 10 → ℝ) (b : Fin 30 → ℝ) (γ : ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      Real.sqrt ((∏ i, ∏ j ∈ univ.erase i, a i * a j) ^ (1 / ((10 : ℝ) * (10 - 1))) *
        (∏ i, ∏ j ∈ univ.erase i, b i * b j) ^ (1 / ((30 : ℝ) * (30 - 1)))) /
        ((∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((30 : ℝ) * 10))) ^ 2 = exp (-γ) := by
  intro h
  have := h (fun _ => 1) (fun _ => 1) 1 (fun _ => one_pos) (fun _ => one_pos)
  have e := equation_5_50_prime (nU := 30) (nC := 10) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) 1
  have e' : (30 : ℝ) * 10 = ((30 : ℕ) : ℝ) * ((10 : ℕ) : ℝ) := by norm_num
  rw [e', e] at this
  simp only [mul_one, prod_const_one, one_rpow, Real.sqrt_one] at this
  rw [exp_neg, one_div] at this
  have h2 : exp 1 ^ 2 = exp 1 := inv_injective this
  have h3 := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  nlinarith

/-- Feenstra, Appendix, pp. 170–171, the counting: `10·9 = 90` flows, `180` indexes, each province
`18` times, `18/90 = 1/5`; `30·29 = 870`, `1740`, `58`, `58/870 = 1/15`; `30·10 = 300`,
`10/300 = 1/30`, `30/300 = 1/10`; in general `2(n−1)/(n(n−1)) = 2/n`. -/
theorem borderLemma_counting :
    10 * 9 = 90 ∧ 2 * 90 = 180 ∧ 180 / 10 = 18 ∧ (18 / 90 : ℚ) = 1 / 5 ∧
      30 * 29 = 870 ∧ 2 * 870 = 1740 ∧ 1740 / 30 = 58 ∧ (58 / 870 : ℚ) = 1 / 15 ∧
      30 * 10 = 300 ∧ (10 / 300 : ℚ) = 1 / 30 ∧ (30 / 300 : ℚ) = 1 / 10 ∧
      ∀ n : ℚ, 1 < n → 2 * (n - 1) / (n * (n - 1)) = 2 / n := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun n hn => ?_⟩
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n ≠ 0 := by linarith
  field_simp

end Feenstra.GravityIncreasingReturns
