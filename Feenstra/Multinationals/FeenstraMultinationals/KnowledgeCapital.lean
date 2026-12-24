/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Estimating the knowledge-capital model (Feenstra, Chapter 11, pp. 390–396)

The regression (11.9) of Carr, Markusen and Maskus (2001): real affiliate sales of a parent in
`i` with an affiliate in `j` on the GDP sum, the squared GDP difference, the skill difference,
its interaction with the GDP difference, investment and trade costs, and distance. Only the
sign predictions are formalised, as definitions and algebra; the estimates (and Tables
11.2–11.3) are data.

* The regression function (`knowledgeCapitalSales`), the horizontal sign pattern
  `β₁ > 0, β₂ < 0, β₃ < 0, β₄ < 0` (`knowledgeCapitalHorizontal`) and the vertical pattern
  `β₁ = β₂ = 0, β₃ > 0, β₄ > 0` (`knowledgeCapitalVertical`); the two patterns are exclusive, so
  the test discriminates (`knowledgeCapital_predictions_exclusive`).
* Horizontal pattern: sales rise with the GDP sum at a fixed GDP difference
  (`knowledgeCapital_horizontal_sum`), fall with the GDP dispersion at a fixed sum when skills
  are equal (`knowledgeCapital_horizontal_dispersion`), and fall with the skill difference when
  the parent country is the larger one (`knowledgeCapital_horizontal_skill`).
* Vertical pattern: the GDP sum does not matter (`knowledgeCapital_vertical_sum`), and sales rise
  with the skill difference when the parent country is the larger one and the trade-cost
  interaction does not offset it (`knowledgeCapital_vertical_skill`).
* Instances of both patterns (`knowledgeCapital_instances`).
-/

namespace Feenstra.Multinationals

/-- Feenstra, (11.9), p. 391: the regression function of real affiliate sales, coefficients
`β 0, …, β 9`, with `GDPᵢ, GDPⱼ` (parent, host), skills, host investment cost `αⱼ`, trade costs
`τⱼ, τᵢ` and distance. -/
def knowledgeCapitalSales (β : Fin 10 → ℝ) (GDPi GDPj Skilli Skillj αj τj τi dist : ℝ) : ℝ :=
  β 0 + β 1 * (GDPi + GDPj) + β 2 * (GDPi - GDPj) ^ 2 + β 3 * (Skilli - Skillj) +
    β 4 * (GDPi - GDPj) * (Skilli - Skillj) + β 5 * αj + β 6 * τj +
    β 7 * τj * (Skilli - Skillj) ^ 2 + β 8 * τi + β 9 * dist

/-- Feenstra, p. 392: the signs predicted by the horizontal model:
`β₁ > 0`, `β₂ < 0`, `β₃ < 0`, `β₄ < 0`. -/
def knowledgeCapitalHorizontal (β : Fin 10 → ℝ) : Prop :=
  0 < β 1 ∧ β 2 < 0 ∧ β 3 < 0 ∧ β 4 < 0

/-- Feenstra, p. 392: the signs predicted by the vertical (Helpman) model:
`β₁ = β₂ = 0`, `β₃ > 0`, `β₄ > 0`. -/
def knowledgeCapitalVertical (β : Fin 10 → ℝ) : Prop :=
  β 1 = 0 ∧ β 2 = 0 ∧ 0 < β 3 ∧ 0 < β 4

/-- Feenstra, p. 392: the horizontal and vertical sign patterns are mutually exclusive (already
on `β₁`, and again on `β₃`). -/
theorem knowledgeCapital_predictions_exclusive (β : Fin 10 → ℝ) :
    ¬ (knowledgeCapitalHorizontal β ∧ knowledgeCapitalVertical β) := by
  rintro ⟨⟨h1, -, -, -⟩, ⟨h1', -, -, -⟩⟩
  linarith

/-- Feenstra, p. 392: under the horizontal pattern, raising both GDPs by `d > 0` (the GDP sum
rises by `2d`, the difference is unchanged) raises affiliate sales, by `2dβ₁`. -/
theorem knowledgeCapital_horizontal_sum {β : Fin 10 → ℝ} (hH : knowledgeCapitalHorizontal β)
    {GDPi GDPj Skilli Skillj αj τj τi dist d : ℝ} (hd : 0 < d) :
    knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist -
        knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist = 2 * d * β 1 ∧
      knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist <
        knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist := by
  have e : knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist -
      knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist = 2 * d * β 1 := by
    unfold knowledgeCapitalSales; ring
  refine ⟨e, ?_⟩
  have : 0 < 2 * d * β 1 := by have := hH.1; positivity
  linarith

/-- Feenstra, p. 392: under the horizontal pattern, with equal skills (so the interaction term
is off), a larger squared GDP difference at the same GDP sum lowers affiliate sales. -/
theorem knowledgeCapital_horizontal_dispersion {β : Fin 10 → ℝ}
    (hH : knowledgeCapitalHorizontal β) {GDPi GDPj GDPi' GDPj' Skill αj τj τi dist : ℝ}
    (hsum : GDPi' + GDPj' = GDPi + GDPj) (hdisp : (GDPi - GDPj) ^ 2 < (GDPi' - GDPj') ^ 2) :
    knowledgeCapitalSales β GDPi' GDPj' Skill Skill αj τj τi dist <
      knowledgeCapitalSales β GDPi GDPj Skill Skill αj τj τi dist := by
  unfold knowledgeCapitalSales
  rw [hsum]
  have := mul_lt_mul_of_neg_left hdisp hH.2.1
  simp only [sub_self, mul_zero, zero_pow two_ne_zero]
  linarith

/-- Feenstra, p. 392: under the horizontal pattern, if the parent country is at least as large
(`GDPᵢ ≥ GDPⱼ`) and the trade-cost interaction does not raise sales (`β₇τⱼ ≤ 0`), a larger
(nonnegative) skill difference lowers affiliate sales. -/
theorem knowledgeCapital_horizontal_skill {β : Fin 10 → ℝ} (hH : knowledgeCapitalHorizontal β)
    {GDPi GDPj s s' αj τj τi dist : ℝ} (hG : GDPj ≤ GDPi) (h7 : β 7 * τj ≤ 0) (hs : 0 ≤ s)
    (hss : s < s') :
    knowledgeCapitalSales β GDPi GDPj s' 0 αj τj τi dist <
      knowledgeCapitalSales β GDPi GDPj s 0 αj τj τi dist := by
  unfold knowledgeCapitalSales
  have h3 := mul_lt_mul_of_neg_left hss hH.2.2.1
  have h4 : β 4 * (GDPi - GDPj) * s' ≤ β 4 * (GDPi - GDPj) * s :=
    mul_le_mul_of_nonpos_left hss.le (mul_nonpos_of_nonpos_of_nonneg hH.2.2.2.le (by linarith))
  have hsq : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs hss.le 2
  have h7' : β 7 * τj * s' ^ 2 ≤ β 7 * τj * s ^ 2 := mul_le_mul_of_nonpos_left hsq h7
  simp only [sub_zero]
  linarith

/-- Feenstra, p. 392: under the vertical pattern the GDP sum does not affect affiliate sales
(raising both GDPs by `d` leaves them unchanged). -/
theorem knowledgeCapital_vertical_sum {β : Fin 10 → ℝ} (hV : knowledgeCapitalVertical β)
    (GDPi GDPj Skilli Skillj αj τj τi dist d : ℝ) :
    knowledgeCapitalSales β (GDPi + d) (GDPj + d) Skilli Skillj αj τj τi dist =
      knowledgeCapitalSales β GDPi GDPj Skilli Skillj αj τj τi dist := by
  unfold knowledgeCapitalSales
  rw [hV.1, hV.2.1]
  ring

/-- Feenstra, p. 392: under the vertical pattern, if the parent country is at least as large and
the trade-cost interaction does not lower sales (`β₇τⱼ ≥ 0`), a larger (nonnegative) skill
difference raises affiliate sales. -/
theorem knowledgeCapital_vertical_skill {β : Fin 10 → ℝ} (hV : knowledgeCapitalVertical β)
    {GDPi GDPj s s' αj τj τi dist : ℝ} (hG : GDPj ≤ GDPi) (h7 : 0 ≤ β 7 * τj) (hs : 0 ≤ s)
    (hss : s < s') :
    knowledgeCapitalSales β GDPi GDPj s 0 αj τj τi dist <
      knowledgeCapitalSales β GDPi GDPj s' 0 αj τj τi dist := by
  unfold knowledgeCapitalSales
  have h3 := mul_lt_mul_of_pos_left hss hV.2.2.1
  have h4 : β 4 * (GDPi - GDPj) * s ≤ β 4 * (GDPi - GDPj) * s' :=
    mul_le_mul_of_nonneg_left hss.le (mul_nonneg hV.2.2.2.le (by linarith))
  have hsq : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs hss.le 2
  have h7' : β 7 * τj * s ^ 2 ≤ β 7 * τj * s' ^ 2 := mul_le_mul_of_nonneg_left hsq h7
  simp only [sub_zero]
  linarith

/-- Non-vacuity: coefficient vectors with the horizontal and the vertical sign patterns. -/
theorem knowledgeCapital_instances :
    knowledgeCapitalHorizontal ![0, 1, -1, -1, -1, 0, 0, 0, 0, 0] ∧
      knowledgeCapitalVertical ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp

end Feenstra.Multinationals
