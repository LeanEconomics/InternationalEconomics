/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Monotone.Defs

/-!
# Outputs under a factor intensity reversal (Problem 1.5)

Feenstra (2004), Chapter 1, p. 25 (footnote 13) and Problem 1.5, p. 30: with factor intensity
reversals, outputs depend non-monotonically on the endowments.

The book's problem asks for a drawing; we prove the claim behind it for a concrete technology
with a factor intensity reversal. There are three activities (inputs per unit of output,
labour first): good 1 uses `(1, 1)`; good 2 can use `(3, 1)` or `(1, 3)`. Prices are
`p_1 = 5/9`, `p_2 = 1`. The zero-profit conditions have two solutions:
`A = (w, r) = (2/9, 1/3)` (good 2 uses `(3, 1)` and is labour-intensive) and
`B = (1/3, 2/9)` (good 2 uses `(1, 3)` and is capital-intensive), so cone `A` spans
`K/L ∈ [1/3, 1]` and cone `B` spans `K/L ∈ [1, 3]`.

Outputs are those maximising GDP `p_1 y_1 + p_2 y_2` subject to full employment (the GDP function
of p. 6). With labour `L = 3` and capital `K` growing:

* `fir_optimal_specialised_low`: `K ≤ 1` (below cone `A`): only good 2 is produced, `y_2 = K`;
* `fir_optimal_coneA`: `1 ≤ K ≤ 3` (cone `A`): `y_1 = (3K − 3)/2`, `y_2 = (3 − K)/2`, GDP
  `(K + 2)/3` (slope `r_A = 1/3`);
* `fir_optimal_coneB`: `3 ≤ K ≤ 9` (cone `B`): `y_1 = (9 − K)/2`, `y_2 = (K − 3)/2`, GDP
  `(2K + 9)/9` (slope `r_B = 2/9`);
* `fir_optimal_specialised_high`: `K ≥ 9` (beyond cone `B`): only good 2, `y_2 = 3`.

Each characterisation is an `↔`: the plan is the unique GDP maximiser. `problem_1_5` collects
the non-monotonicity: `y_1` rises through cone `A` and falls through cone `B`, while `y_2` rises,
falls, then rises again. The two cones meet on the ray `K = L` because good 1 is Leontief; with
smooth isoquants there is a band between the cones where only good 1 is produced.
-/

namespace Feenstra.TwoSectorModels

/-- GDP of the activity levels `x_1` (good 1, inputs `(1, 1)`), `x_a` (good 2, inputs `(3, 1)`)
and `x_b` (good 2, inputs `(1, 3)`) at prices `p_1 = 5/9`, `p_2 = 1`. -/
noncomputable def firGDP (x1 xa xb : ℝ) : ℝ := 5 / 9 * x1 + xa + xb

/-- Feasibility of the activity levels with endowments `(L, K)` (inputs used do not exceed the
endowments). -/
def firFeasible (L K x1 xa xb : ℝ) : Prop :=
  0 ≤ x1 ∧ 0 ≤ xa ∧ 0 ≤ xb ∧ x1 + 3 * xa + xb ≤ L ∧ x1 + xa + 3 * xb ≤ K

/-- The plan `(x_1, x_a, x_b)` maximises GDP at endowments `(L, K)` (the competitive outputs). -/
def firOptimal (L K x1 xa xb : ℝ) : Prop :=
  firFeasible L K x1 xa xb ∧
    ∀ x1' xa' xb', firFeasible L K x1' xa' xb' → firGDP x1' xa' xb' ≤ firGDP x1 xa xb

/-- Problem 1.5, cone `A` (`1 ≤ K ≤ 3`, `L = 3`): the unique GDP maximiser produces both goods,
good 2 with the labour-intensive technique `(3, 1)`: `y_1 = (3K − 3)/2`, `y_2 = (3 − K)/2`.
GDP is `(K + 2)/3 = w_A L + r_A K` with `(w_A, r_A) = (2/9, 1/3)`. -/
theorem fir_optimal_coneA {K x1 xa xb : ℝ} (hK1 : 1 ≤ K) (hK3 : K ≤ 3) :
    firOptimal 3 K x1 xa xb ↔ x1 = (3 * K - 3) / 2 ∧ xa = (3 - K) / 2 ∧ xb = 0 := by
  -- every feasible plan has GDP at most `(K + 2)/3`, with slack `(2/9) x_b`
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ (K + 2) / 3 := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K ((3 * K - 3) / 2) ((3 - K) / 2) 0 := by
    refine ⟨?_, ?_, le_rfl, ?_, ?_⟩ <;> linarith
  have hval : firGDP ((3 * K - 3) / 2) ((3 - K) / 2) 0 = (K + 2) / 3 := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Problem 1.5, cone `B` (`3 ≤ K ≤ 9`, `L = 3`): the unique GDP maximiser produces both goods,
good 2 with the capital-intensive technique `(1, 3)`: `y_1 = (9 − K)/2`, `y_2 = (K − 3)/2`.
GDP is `(2K + 9)/9 = w_B L + r_B K` with `(w_B, r_B) = (1/3, 2/9)`. -/
theorem fir_optimal_coneB {K x1 xa xb : ℝ} (hK3 : 3 ≤ K) (hK9 : K ≤ 9) :
    firOptimal 3 K x1 xa xb ↔ x1 = (9 - K) / 2 ∧ xa = 0 ∧ xb = (K - 3) / 2 := by
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ (2 * K + 9) / 9 := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K ((9 - K) / 2) 0 ((K - 3) / 2) := by
    refine ⟨?_, le_rfl, ?_, ?_, ?_⟩ <;> linarith
  have hval : firGDP ((9 - K) / 2) 0 ((K - 3) / 2) = (2 * K + 9) / 9 := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Problem 1.5, below cone `A` (`0 ≤ K ≤ 1`, `L = 3`): the economy specialises in good 2 with
the technique `(3, 1)`, `y_2 = K`, and some labour is idle when `K < 1` (`w = 0`, `r = 1`). -/
theorem fir_optimal_specialised_low {K x1 xa xb : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    firOptimal 3 K x1 xa xb ↔ x1 = 0 ∧ xa = K ∧ xb = 0 := by
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ K := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K 0 K 0 := by
    refine ⟨le_rfl, hK0, le_rfl, ?_, ?_⟩ <;> linarith
  have hval : firGDP 0 K 0 = K := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Problem 1.5, beyond cone `B` (`K ≥ 9`, `L = 3`): the economy specialises in good 2 with the
technique `(1, 3)`, `y_2 = 3`, and some capital is idle when `K > 9` (`w = 1`, `r = 0`). -/
theorem fir_optimal_specialised_high {K x1 xa xb : ℝ} (hK9 : 9 ≤ K) :
    firOptimal 3 K x1 xa xb ↔ x1 = 0 ∧ xa = 0 ∧ xb = 3 := by
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ 3 := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K 0 0 3 := by
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> linarith
  have hval : firGDP 0 0 3 = 3 := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Feenstra, p. 25 and Problem 1.5, p. 30: outputs depend non-monotonically on the
endowments. With `L = 3`, as capital grows the GDP-maximising output of good 1,
`y_1 = x_1`, strictly rises through cone `A` (`1 ≤ K < K' ≤ 3`) and strictly falls through
cone `B` (`3 ≤ K < K' ≤ 9`); the output of good 2, `y_2 = x_a + x_b`, strictly rises below
cone `A`, falls through cone `A` and rises again through cone `B`. -/
theorem problem_1_5 :
    (∀ K K' x1 xa xb x1' xa' xb', 1 ≤ K → K < K' → K' ≤ 3 → firOptimal 3 K x1 xa xb →
      firOptimal 3 K' x1' xa' xb' → x1 < x1' ∧ xa' + xb' < xa + xb) ∧
    (∀ K K' x1 xa xb x1' xa' xb', 3 ≤ K → K < K' → K' ≤ 9 → firOptimal 3 K x1 xa xb →
      firOptimal 3 K' x1' xa' xb' → x1' < x1 ∧ xa + xb < xa' + xb') ∧
    (∀ K K' x1 xa xb x1' xa' xb', 0 ≤ K → K < K' → K' ≤ 1 → firOptimal 3 K x1 xa xb →
      firOptimal 3 K' x1' xa' xb' → x1 = 0 ∧ x1' = 0 ∧ xa + xb < xa' + xb') := by
  refine ⟨?_, ?_, ?_⟩
  · intro K K' x1 xa xb x1' xa' xb' h1 hlt h3 hopt hopt'
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneA h1 (by linarith)).mp hopt
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneA (by linarith) h3).mp hopt'
    constructor <;> linarith
  · intro K K' x1 xa xb x1' xa' xb' h3 hlt h9 hopt hopt'
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneB h3 (by linarith)).mp hopt
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneB (by linarith) h9).mp hopt'
    constructor <;> linarith
  · intro K K' x1 xa xb x1' xa' xb' h0 hlt h1 hopt hopt'
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_specialised_low h0 (by linarith)).mp hopt
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_specialised_low (by linarith) h1).mp hopt'
    exact ⟨rfl, rfl, by linarith⟩

/-- Problem 1.5, the turning point: the output of good 1 is not monotone in capital. At
`K = 2` (cone `A`), `K = 3` (the common ray) and `K = 6` (cone `B`) the GDP-maximising outputs
are `3/2`, `3` and `3/2`. -/
theorem problem_1_5_nonMonotone :
    firOptimal 3 2 (3 / 2) (1 / 2) 0 ∧ firOptimal 3 3 3 0 0 ∧ firOptimal 3 6 (3 / 2) 0 (3 / 2) ∧
      ¬ Monotone (fun K : ℝ => if K ≤ 3 then (3 * K - 3) / 2 else (9 - K) / 2) ∧
      ¬ Antitone (fun K : ℝ => if K ≤ 3 then (3 * K - 3) / 2 else (9 - K) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (fir_optimal_coneA (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num, rfl⟩
  · exact (fir_optimal_coneA (by norm_num) le_rfl).mpr ⟨by norm_num, by norm_num, rfl⟩
  · exact (fir_optimal_coneB (by norm_num) (by norm_num)).mpr ⟨by norm_num, rfl, by norm_num⟩
  · intro h
    have := h (show (3 : ℝ) ≤ 6 by norm_num)
    norm_num at this
  · intro h
    have := h (show (2 : ℝ) ≤ 3 by norm_num)
    norm_num at this

end Feenstra.TwoSectorModels
