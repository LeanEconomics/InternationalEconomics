/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib

/-!
# Measuring quality upgrading: hedonic regressions (Feenstra, Ch. 8, pp. 271–281)

Marginal costs are `ln gᵢ(z) = β·z + ξ` (`hedonicCost`). The hedonic specifications are the
first-order conditions (8.10) and (8.15) in logs and levels.

* `equation_8_17`: `pᵢ = μgᵢ` gives `ln pᵢ = α + β·zᵢ + ξᵢ`, `α = ln μ`.
* `equation_8_18`: `pᵢ = μ(gᵢ + λ)` gives `pᵢ = exp(α + β·zᵢ + ξᵢ) + s`, `s = μλ`.
* `hedonicError`, `equation_8_19`: `ε = exp(α + β·z + ξ) − exp(α + β·z) = (e^ξ − 1)exp(α + β·z)`.
* `equation_8_20`: `pᵢ = exp(α + β·zᵢ) + s + εᵢ`.
* `equation_8_21`: for trucks under an ad valorem tariff, `p* = (1 + τ)μ*g*` is again log-linear,
  with the tariff absorbed into `α* = ln μ* + ln(1 + τ)`.
* `hedonic_fn17_variance`: `Var(ε) = exp(α + β·z)²·Var(e^ξ)` (fn 17; the book writes `ω`).
* `hedonic_width_coefficient`, `hedonic_horsepower_coefficient` (p. 273): `exp(0.36) ≈ 1.43`,
  `exp(0.69) ≈ 2`.
* `hedonic_table_8_3` (p. 278): the cumulative changes `(8153 − 5175)/5175 ≈ 57.5%` and
  `(6130 − 4473)/4473 ≈ 37%`, the 1980–81 unit-value change `≈ 20%`, and the quota rents
  `$1000 × 2.2 million = $2.2 billion` (p. 276).
* `hedonic_table_8_2` (p. 272): the difference column and footnote a of Table 8.2;
  `table_8_2_footnote_b_printed_false`: footnote b's total "2.106 million" is not the limit
  2,016,000 shown in the table (transposed digits).
* `hedonic_fn19_passThrough` (fn 19): `0.16/0.21 ≈ 0.76` (the book rounds to 0.75).
-/

namespace Feenstra.QuotasSubsidies

open ProbabilityTheory MeasureTheory

variable {K : Type*} [Fintype K]

/-- Feenstra, p. 271: marginal costs `gᵢ(z) = exp(β·z + ξ)`, i.e. `ln g = β·z + ξ`. -/
noncomputable def hedonicCost (β z : K → ℝ) (ξ : ℝ) : ℝ := Real.exp (β ⬝ᵥ z + ξ)

/-- Feenstra, (8.17), p. 271: with `pᵢ = μgᵢ` (8.10), `ln pᵢ = α + β·zᵢ + ξᵢ`, `α = ln μ`. -/
theorem equation_8_17 {β z : K → ℝ} {ξ μ p : ℝ} (hμ : 0 < μ) (hp : p = μ * hedonicCost β z ξ) :
    Real.log p = Real.log μ + β ⬝ᵥ z + ξ := by
  rw [hp, hedonicCost, Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Feenstra, (8.18), p. 272: with `pᵢ = μ(gᵢ + λ)` (8.15),
`pᵢ = exp(α + β·zᵢ + ξᵢ) + s` with `α = ln μ` and `s = μλ`. -/
theorem equation_8_18 {β z : K → ℝ} {ξ μ lam p : ℝ} (hμ : 0 < μ)
    (hp : p = μ * (hedonicCost β z ξ + lam)) :
    p = Real.exp (Real.log μ + β ⬝ᵥ z + ξ) + μ * lam := by
  rw [hp, add_assoc, Real.exp_add, Real.exp_log hμ, hedonicCost]; ring

/-- Feenstra, (8.19), p. 273: the additive error `ε = exp(α + β·z + ξ) − exp(α + β·z)`. -/
noncomputable def hedonicError (α : ℝ) (β z : K → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (α + β ⬝ᵥ z + ξ) - Real.exp (α + β ⬝ᵥ z)

/-- Feenstra, (8.19), p. 273: `ε = (e^ξ − 1)·exp(α + β·z)`. -/
theorem equation_8_19 (α : ℝ) (β z : K → ℝ) (ξ : ℝ) :
    hedonicError α β z ξ = (Real.exp ξ - 1) * Real.exp (α + β ⬝ᵥ z) := by
  unfold hedonicError; rw [Real.exp_add (α + β ⬝ᵥ z)]; ring

/-- Feenstra, (8.20), p. 273: `pᵢ = exp(α + β·zᵢ) + s + εᵢ`. -/
theorem equation_8_20 {β z : K → ℝ} {ξ μ lam p : ℝ} (hμ : 0 < μ)
    (hp : p = μ * (hedonicCost β z ξ + lam)) :
    p = Real.exp (Real.log μ + β ⬝ᵥ z) + μ * lam + hedonicError (Real.log μ) β z ξ := by
  rw [equation_8_18 hμ hp, hedonicError]; ring

/-- Feenstra, (8.21), p. 276: Japanese trucks faced an ad valorem tariff `τ` rather than the
VER; with `p* = (1 + τ)μ*g*` the hedonic equation stays log-linear,
`ln p* = α* + β*·z* + ξ*` with `α* = ln μ* + ln(1 + τ)` and no specific term. -/
theorem equation_8_21 {β z : K → ℝ} {ξ μ τ p : ℝ} (hμ : 0 < μ) (hτ : 0 < 1 + τ)
    (hp : p = (1 + τ) * (μ * hedonicCost β z ξ)) :
    Real.log p = (Real.log μ + Real.log (1 + τ)) + β ⬝ᵥ z + ξ := by
  have hg : 0 < μ * hedonicCost β z ξ := mul_pos hμ (Real.exp_pos _)
  rw [hp, Real.log_mul hτ.ne' hg.ne', equation_8_17 hμ rfl]; ring

/-- Feenstra, fn 17, p. 273: if the errors `ξ` are random, the additive error
`ε = (e^ξ − 1)exp(α + β·z)` of (8.19) has variance `exp(α + β·z)²·Var(e^ξ)`, proportional to
`exp(α + β·z)²` (the book calls it `ω`; it is `ε`). -/
theorem hedonic_fn17_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEStronglyMeasurable (fun ω => Real.exp (ξ ω)) P)
    (α : ℝ) (β z : K → ℝ) :
    variance (fun ω => hedonicError α β z (ξ ω)) P =
      Real.exp (α + β ⬝ᵥ z) ^ 2 * variance (fun ω => Real.exp (ξ ω)) P := by
  simp only [equation_8_19]
  rw [variance_mul_const, variance_sub_const hξ]
  ring

/-- Feenstra, p. 273: one more foot of width multiplies the price by `exp(0.36) ≈ 1.43`. -/
theorem hedonic_width_coefficient :
    (1.43 : ℝ) < Real.exp 0.36 ∧ Real.exp 0.36 < (1.44 : ℝ) := by
  have h := Real.exp_bound (x := 0.36) (by norm_num [abs_of_pos]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial, abs_of_pos] at h
  constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

/-- Feenstra, p. 273: 100 more horsepower multiplies the price by `exp(0.69) ≈ 2`. -/
theorem hedonic_horsepower_coefficient :
    (1.99 : ℝ) < Real.exp 0.69 ∧ Real.exp 0.69 < (2 : ℝ) := by
  have h := Real.exp_bound (x := 0.69) (by norm_num [abs_of_pos]) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial, abs_of_pos] at h
  constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

/-- Feenstra, Table 8.3 and pp. 273–278: the cumulative 1980–85 rise of the unit-value
`(8153 − 5175)/5175 ≈ 57.5%` and of the unit-quality `(6130 − 4473)/4473 ≈ 37%`, the
1980–81 unit-value rise `6211/5175 − 1 ≈ 20%`, and (p. 276) quota rents of about
`$1000 × 2.2` million `= $2.2` billion. -/
theorem hedonic_table_8_3 :
    (0.575 : ℝ) < (8153 - 5175) / 5175 ∧ (8153 - 5175) / 5175 < (0.576 : ℝ) ∧
      (0.370 : ℝ) < (6130 - 4473) / 4473 ∧ (6130 - 4473) / 4473 < (0.371 : ℝ) ∧
      (0.200 : ℝ) < 6211 / 5175 - 1 ∧ 6211 / 5175 - 1 < (0.201 : ℝ) ∧
      (1000 : ℝ) * 2.2e6 = 2.2e9 := by
  norm_num

/-- Feenstra, Table 8.2, p. 272: the difference column (imports − VER limit) is the arithmetic
difference in every year with a limit, and footnote a's components sum to the 1981–82 limit
`1.68M + 82,500 + 70,000 = 1,832,500`. -/
theorem hedonic_table_8_2 :
    (1833313 : ℤ) - 1832500 = 813 ∧ (1831198 : ℤ) - 1832500 = -1302 ∧
      (1851694 : ℤ) - 1832500 = 19194 ∧ (2031250 : ℤ) - 2016000 = 15250 ∧
      (2605407 : ℤ) - 2506000 = 99407 ∧ (2518707 : ℤ) - 2506000 = 12707 ∧
      (2377383 : ℤ) - 2506000 = -128617 ∧ (2115304 : ℤ) - 2506000 = -390696 ∧
      (2015920 : ℤ) - 2506000 = -490080 ∧ (1911828 : ℤ) - 2506000 = -594172 ∧
      (1728446 : ℤ) - 2506000 = -777554 ∧ (1637519 : ℤ) - 1650000 = -12481 ∧
      (1549587 : ℤ) - 1650000 = -100413 ∧ (1680000 : ℤ) + 82500 + 70000 = 1832500 := by
  norm_num

/-- Feenstra, Table 8.2, footnote b, p. 272: the printed total "2.106 million" differs from the
limit 2,016,000 in the table (and from "2.02 million" on p. 271); it should read 2.016 million. -/
theorem table_8_2_footnote_b_printed_false : (2106000 : ℤ) ≠ 2016000 := by norm_num

/-- Feenstra, fn 19, p. 276: a 16% retail increase from the 21-point tariff increase is a
pass-through of `0.16/0.21 ≈ 0.76` (printed "0.75"). -/
theorem hedonic_fn19_passThrough : (0.76 : ℝ) < 0.16 / 0.21 ∧ 0.16 / 0.21 < (0.77 : ℝ) := by
  norm_num

end Feenstra.QuotasSubsidies
