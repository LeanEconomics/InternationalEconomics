/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.Nonequivalence

/-!
# Problems 8.1 and 8.2: VERs under Cournot and Bertrand duopoly (Feenstra, Ch. 8, pp. 297–298)

Problem 8.1 (Cournot, fn 6, p. 261). Linear instance: inverse demand `P = a − x − y`, zero costs;
the foreign firm (exports `x`) faces the VER `x ≤ x̄`.
* `verCournotIsNash`; `problem_8_1_freeTrade`: without the VER the unique Nash equilibrium is
  `x = y = a/3`.
* `verCournot_nash_iff`: for `0 ≤ x̄ ≤ a/3` the unique equilibrium under the VER is
  `x = x̄`, `y = (a − x̄)/2` (the home firm moves along its reaction curve).
* `problem_8_1_a`: a VER at the free-trade quantity leaves the equilibrium unchanged.
* `problem_8_1_b`: below it, foreign sales fall to `x̄`, and home output, the price and home
  profit all rise.

Problem 8.2 (Bertrand, fn 9, p. 263), in the linear model of `Nonequivalence`:
* `problem_8_2_profit_falls`: with `x̄ = 1/3 < 2/3` the home firm leads along the kinked foreign
  reaction curve to `S = (10/9, 8/9)`; home profit rises (`16/27 > 4/9`) but foreign profit falls
  (`10/27 < 4/9`).
* `problem_8_2_profit_rises`: with `x̄ = 3/5 < 2/3`, `S = (4/5, 4/5)` and both profits rise
  (`12/25 > 4/9`): the effect on foreign profit is ambiguous, as fn 9 says.
-/

namespace Feenstra.QuotasSubsidies

/-- Feenstra, Problem 8.1: foreign profit `x(a − x − y)` (zero costs). -/
def verCournotForeignProfit (a x y : ℝ) : ℝ := x * (a - x - y)

/-- Feenstra, Problem 8.1: home profit `y(a − x − y)` (zero costs). -/
def verCournotHomeProfit (a x y : ℝ) : ℝ := y * (a - x - y)

/-- Feenstra, Problem 8.1: `(x, y)` is a Cournot–Nash equilibrium when the foreign firm is limited
to `0 ≤ x ≤ x̄`. -/
def verCournotIsNash (a xbar x y : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ xbar) ∧
    (∀ x', 0 ≤ x' → x' ≤ xbar → verCournotForeignProfit a x' y ≤ verCournotForeignProfit a x y) ∧
    ∀ y', verCournotHomeProfit a x y' ≤ verCournotHomeProfit a x y

/-- Feenstra, Problem 8.1 (free trade): the unique Cournot–Nash equilibrium is `x = y = a/3`. -/
theorem problem_8_1_freeTrade (a x y : ℝ) :
    ((∀ x', verCournotForeignProfit a x' y ≤ verCournotForeignProfit a x y) ∧
        ∀ y', verCournotHomeProfit a x y' ≤ verCournotHomeProfit a x y) ↔
      x = a / 3 ∧ y = a / 3 := by
  unfold verCournotForeignProfit verCournotHomeProfit
  constructor
  · rintro ⟨hx, hy⟩
    have h1 := hx ((a - y) / 2)
    have h2 := hy ((a - x) / 2)
    have e1 : x = (a - y) / 2 := by nlinarith [sq_nonneg (x - (a - y) / 2)]
    have e2 : y = (a - x) / 2 := by nlinarith [sq_nonneg (y - (a - x) / 2)]
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun x' => by nlinarith [sq_nonneg (x' - a / 3)],
      fun y' => by nlinarith [sq_nonneg (y' - a / 3)]⟩

/-- Feenstra, Problem 8.1: with the VER `0 ≤ x̄ ≤ a/3` (at or below the free-trade quantity) the
unique equilibrium is `x = x̄`, `y = (a − x̄)/2`, on the home reaction curve `y = (a − x)/2`. -/
theorem verCournot_nash_iff {a xbar x y : ℝ} (h0 : 0 ≤ xbar) (h3 : 3 * xbar ≤ a) :
    verCournotIsNash a xbar x y ↔ x = xbar ∧ y = (a - xbar) / 2 := by
  unfold verCournotIsNash verCournotForeignProfit verCournotHomeProfit
  constructor
  · rintro ⟨⟨hx0, hxb⟩, hx, hy⟩
    have h2 := hy ((a - x) / 2)
    have ey : y = (a - x) / 2 := by nlinarith [sq_nonneg (y - (a - x) / 2)]
    have ex : x = xbar := by
      by_contra hne
      have hlt : x < xbar := lt_of_le_of_ne hxb hne
      have hpos : 0 < a - 3 * x := by linarith
      set ε := min (xbar - x) ((a - 3 * x) / 4) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hε1 : ε ≤ xbar - x := min_le_left _ _
      have hε2 : ε ≤ (a - 3 * x) / 4 := min_le_right _ _
      have h := hx (x + ε) (by linarith) (by linarith)
      rw [ey] at h
      nlinarith
    exact ⟨ex, by rw [ey, ex]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨h0, le_rfl⟩, fun x' hx0 hxb => ?_, fun y' => ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hxb) (show 0 ≤ (a - x) / 2 - x' by linarith)]
    · nlinarith [sq_nonneg (y' - (a - x) / 2)]

/-- Feenstra, Problem 8.1(a): a VER at the free-trade quantity `x̄ = a/3` (`a ≥ 0`) leaves the
equilibrium unchanged, `x = y = a/3`. -/
theorem problem_8_1_a {a x y : ℝ} (ha : 0 ≤ a) :
    verCournotIsNash a (a / 3) x y ↔ x = a / 3 ∧ y = a / 3 := by
  rw [verCournot_nash_iff (by positivity) (by linarith)]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith

/-- Feenstra, Problem 8.1(b): a VER below the free-trade quantity (`0 ≤ x̄ < a/3`) gives the
equilibrium `x = x̄`, `y = (a − x̄)/2`: foreign sales fall, home output and the price
`a − x − y = (a − x̄)/2` rise above `a/3`, and home profit rises above `(a/3)²`. -/
theorem problem_8_1_b {a xbar : ℝ} (h0 : 0 ≤ xbar) (h3 : 3 * xbar < a) :
    verCournotIsNash a xbar xbar ((a - xbar) / 2) ∧ xbar < a / 3 ∧ a / 3 < (a - xbar) / 2 ∧
      a / 3 < a - xbar - (a - xbar) / 2 ∧
      verCournotHomeProfit a (a / 3) (a / 3) < verCournotHomeProfit a xbar ((a - xbar) / 2) := by
  refine ⟨(verCournot_nash_iff h0 h3.le).2 ⟨rfl, rfl⟩, by linarith, by linarith, by linarith, ?_⟩
  unfold verCournotHomeProfit
  nlinarith

/-- Feenstra, Problem 8.2: with the VER `x̄ = 1/3`, below the free-trade exports `2/3`, the home
firm's optimum along the foreign constrained reaction curve is `S = (p, q) = (10/9, 8/9)`; home
profit rises to `16/27 > 4/9` while foreign profit falls to `10/27 < 4/9`. -/
theorem problem_8_2_profit_falls :
    verForeignReaction (1 / 3) (8 / 9) = 10 / 9 ∧
      (∀ q, verHomeProfit (verForeignReaction (1 / 3) q) q ≤
        verHomeProfit (verForeignReaction (1 / 3) (8 / 9)) (8 / 9)) ∧
      verForeignDemand (10 / 9) (8 / 9) = 1 / 3 ∧
      verHomeProfit (10 / 9) (8 / 9) = 16 / 27 ∧ verForeignProfit (10 / 9) (8 / 9) = 10 / 27 ∧
      (4 / 9 : ℝ) < 16 / 27 ∧ (10 / 27 : ℝ) < 4 / 9 := by
  have hS : verForeignReaction (1 / 3) (8 / 9) = 10 / 9 := by
    unfold verForeignReaction; rw [max_eq_right (by norm_num)]; norm_num
  refine ⟨hS, fun q => ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [hS]
    unfold verHomeProfit verHomeDemand verForeignReaction
    rcases max_choice ((1 + q / 2) / 2) (1 - 1 / 3 + q / 2) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (q - 8 / 9), sq_nonneg (q - 5 / 7)]
  all_goals simp only [verForeignDemand, verHomeProfit, verHomeDemand, verForeignProfit]
  all_goals norm_num

/-- Feenstra, Problem 8.2: with the VER `x̄ = 3/5`, also below `2/3`, the optimum is
`S = (4/5, 4/5)` and both profits rise: `π_S = π*_S = 12/25 > 4/9`. With
`problem_8_2_profit_falls`, the effect of a tighter VER on foreign profit is ambiguous. -/
theorem problem_8_2_profit_rises :
    verForeignReaction (3 / 5) (4 / 5) = 4 / 5 ∧
      (∀ q, verHomeProfit (verForeignReaction (3 / 5) q) q ≤
        verHomeProfit (verForeignReaction (3 / 5) (4 / 5)) (4 / 5)) ∧
      verForeignDemand (4 / 5) (4 / 5) = 3 / 5 ∧
      verHomeProfit (4 / 5) (4 / 5) = 12 / 25 ∧ verForeignProfit (4 / 5) (4 / 5) = 12 / 25 ∧
      (4 / 9 : ℝ) < 12 / 25 := by
  have hS : verForeignReaction (3 / 5) (4 / 5) = 4 / 5 := by
    unfold verForeignReaction; rw [max_eq_right (by norm_num)]; norm_num
  refine ⟨hS, fun q => ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [hS]
    unfold verHomeProfit verHomeDemand verForeignReaction
    rcases max_choice ((1 + q / 2) / 2) (1 - 3 / 5 + q / 2) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (q - 4 / 5), sq_nonneg (q - 5 / 7)]
  all_goals simp only [verForeignDemand, verHomeProfit, verHomeDemand, verForeignProfit]
  all_goals norm_num

end Feenstra.QuotasSubsidies
