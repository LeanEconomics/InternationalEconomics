/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.Formulas

/-!
# The terms of trade index

Feenstra, Appendix A, "Terms of Trade and Productivity", (A.31)–(A.32), pp. 424–425.

* `termsOfTrade` (A.31): the GDP price index divided by the cost-of-living index.
* `termsOfTrade_shares`: under balanced trade `p·y = p·q`, the difference between the production
  share and the consumption share of good `i` is its net-export share `pᵢxᵢ/p·y`.
* `equation_A_32`: under balanced trade in both periods,
  `ln P_T(p⁰, p¹, y⁰, y¹) − ln P_T(p⁰, p¹, q⁰, q¹) = ∑ ½ (pᵢ⁰xᵢ⁰/p⁰·y⁰ + pᵢ¹xᵢ¹/p¹·y¹) ln(pᵢ¹/pᵢ⁰)`
  with net exports `x = y − q`; `equation_A_32_termsOfTrade`: the same for the log of the
  Törnqvist terms of trade index.
* `termsOfTrade_instance`: a two-good example with an export price rise, where the index is `> 1`.
-/

namespace Feenstra.IndexNumbers

variable {ι : Type*} [Fintype ι]

/-- Feenstra (A.31), p. 425: the terms of trade index is the GDP price index divided by the
cost-of-living index (both over the final goods of the economy). -/
noncomputable def termsOfTrade (gdpIndex costOfLivingIndex : ℝ) : ℝ :=
  gdpIndex / costOfLivingIndex

/-- With balanced trade `p·(y − q) = 0`, the production share of good `i` minus its consumption
share is its net-export share `pᵢ(yᵢ − qᵢ)/p·y`. No positivity is needed. -/
lemma termsOfTrade_shares {p y q : ι → ℝ} (hbal : ∑ i, p i * (y i - q i) = 0) (i : ι) :
    expenditureShare p y i - expenditureShare p q i = p i * (y i - q i) / ∑ j, p j * y j := by
  have hpq : ∑ j, p j * q j = ∑ j, p j * y j := by
    have : ∑ j, p j * (y j - q j) = ∑ j, p j * y j - ∑ j, p j * q j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  unfold expenditureShare
  rw [hpq, ← sub_div, mul_sub]

/-- Feenstra (A.32), p. 425: with balanced trade in both periods, `pᵗ·xᵗ = 0` where `xᵗ = yᵗ − qᵗ`
are net exports, the log Törnqvist GDP price index (production weights `y`) minus the log
Törnqvist cost-of-living index (consumption weights `q`) is the price index weighted by the
average net-export shares of GDP: `∑ ½ (pᵢ⁰xᵢ⁰/p⁰·y⁰ + pᵢ¹xᵢ¹/p¹·y¹) ln(pᵢ¹/pᵢ⁰)`. -/
theorem equation_A_32 {p₀ p₁ y₀ y₁ q₀ q₁ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hbal₀ : ∑ i, p₀ i * (y₀ i - q₀ i) = 0) (hbal₁ : ∑ i, p₁ i * (y₁ i - q₁ i) = 0) :
    Real.log (tornqvist p₀ p₁ y₀ y₁) - Real.log (tornqvist p₀ p₁ q₀ q₁) =
      ∑ i, (1 / 2) * (p₀ i * (y₀ i - q₀ i) / ∑ j, p₀ j * y₀ j +
        p₁ i * (y₁ i - q₁ i) / ∑ j, p₁ j * y₁ j) * Real.log (p₁ i / p₀ i) := by
  rw [equation_A_4_prime _ _ _ _ hp₀ hp₁, equation_A_4_prime _ _ _ _ hp₀ hp₁,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← termsOfTrade_shares hbal₀ i, ← termsOfTrade_shares hbal₁ i]
  ring

/-- Feenstra (A.31)–(A.32), p. 425: the log of the Törnqvist terms of trade index (Törnqvist GDP
price index over Törnqvist cost-of-living index) is the net-export-weighted price index of
(A.32), under balanced trade. -/
theorem equation_A_32_termsOfTrade {p₀ p₁ y₀ y₁ q₀ q₁ : ι → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) (hbal₀ : ∑ i, p₀ i * (y₀ i - q₀ i) = 0)
    (hbal₁ : ∑ i, p₁ i * (y₁ i - q₁ i) = 0) :
    Real.log (termsOfTrade (tornqvist p₀ p₁ y₀ y₁) (tornqvist p₀ p₁ q₀ q₁)) =
      ∑ i, (1 / 2) * (p₀ i * (y₀ i - q₀ i) / ∑ j, p₀ j * y₀ j +
        p₁ i * (y₁ i - q₁ i) / ∑ j, p₁ j * y₁ j) * Real.log (p₁ i / p₀ i) := by
  unfold termsOfTrade
  rw [Real.log_div (tornqvist_pos _ _ _ _ hp₀ hp₁).ne' (tornqvist_pos _ _ _ _ hp₀ hp₁).ne']
  exact equation_A_32 hp₀ hp₁ hbal₀ hbal₁

/-- Non-vacuity of `equation_A_32`: two goods, production `y = (2, 0)`, consumption
`q = (1, 1)` at prices `p⁰ = (1, 1)` (balanced trade: good 1 exported, good 2 imported), and
`p¹ = (e, 1)`, consumption `q¹ = (1, e)`: trade is balanced in both periods and the log terms of
trade index is `1/2 > 0` (the export price rose). -/
theorem termsOfTrade_instance :
    Real.log (termsOfTrade (tornqvist ![1, 1] ![Real.exp 1, 1] ![2, 0] ![2, 0])
      (tornqvist ![1, 1] ![Real.exp 1, 1] ![1, 1] ![1, Real.exp 1])) = 1 / 2 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hp₀ : ∀ i, (0 : ℝ) < ![1, 1] i := by intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) < ![Real.exp 1, 1] i := by
    intro i; fin_cases i
    · exact he
    · norm_num
  rw [equation_A_32_termsOfTrade hp₀ hp₁ (by norm_num [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two]; ring)]
  simp [Fin.sum_univ_two]
  field_simp
  norm_num

end Feenstra.IndexNumbers
