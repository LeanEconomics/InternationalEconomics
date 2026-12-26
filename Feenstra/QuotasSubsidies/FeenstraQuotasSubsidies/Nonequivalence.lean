/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib

/-!
# Nonequivalence of tariffs and quotas under imperfect competition (Feenstra, Ch. 8, pp. 259–263)

Domestic monopoly (Bhagwati 1965, Figure 8.3). Under a tariff `t` the monopolist is a price taker
at `p* + t` and produces `y₁` with `C'(y₁) = p* + t`; imports are `m₁ = D(p* + t) − y₁`. Under the
quota `m₁` it faces the residual demand `D − m₁`, with inverse `P` (`D(P(y)) = y + m₁`).
* `bhagwati_mr_below`: at `y₁ > 0` the marginal revenue on the residual curve is below
  `P(y₁) = C'(y₁)`.
* `bhagwati_quota_price` (p. 260): if `MR − MC` is decreasing, the quota output `y₂`
  (`MR(y₂) = MC(y₂)`) is below `y₁` and the quota price is `p₂ = P(y₂) > p* + t`.
* `bhagwati_example_output_falls`, `bhagwati_example_output_rises`: linear demand `D = 10 − p`,
  costs `y²/2`; both `y₂ < y₀` and `y₂ > y₀` (free-trade output `y₀`) occur, with `y₂` the
  profit maximiser on the residual demand.

Bertrand duopoly with a VER (Harris 1985, Figure 8.4). The text argues graphically; we use the
concrete linear model `x = 1 − p + q/2` (foreign), `y = 1 − q + p/2` (home), zero costs.
* `harris_bertrand_eqm`: the free-trade Bertrand equilibrium is `B = (2/3, 2/3)`, and it is the
  only one; `harris_reaction_elasticity` (fn 7): the foreign reaction elasticity is below one.
* `verForeignReaction`, `verForeignReaction_isBest`: under the VER `x ≤ x̄` the foreign firm's
  best response is the kinked curve `R*BX̄` (maximum of the free reaction and the constraint).
* `harris_leader_weak_gain`: the home firm, leading along that curve, gains weakly (`π_S ≥ π_B`)
  whenever `B` lies on it.
* `harris_ver_stackelberg` (p. 262): with `x̄` at the free-trade level `2/3`, the leader's optimum
  is `S = (13/18, 7/9)`; both prices rise, imports are unchanged, and both profits rise:
  `π_S = 49/108 > 4/9 = π_B` and `π*_S = 13/27 > 4/9 = π*_B` (p. 262, "facilitating practice").
-/

namespace Feenstra.QuotasSubsidies

/-- Feenstra, p. 260: on the residual inverse demand `P` (with `P' < 0`), marginal revenue at
`y₁ > 0` is `P(y₁) + y₁P'(y₁) < P(y₁)`. -/
theorem bhagwati_mr_below {P : ℝ → ℝ} {y1 dP mr : ℝ} (hP : HasDerivAt P dP y1)
    (hmr : HasDerivAt (fun y => y * P y) mr y1) (hdP : dP < 0) (hy : 0 < y1) : mr < P y1 := by
  have h2 : HasDerivAt (fun y => y * P y) (1 * P y1 + y1 * dP) y1 := (hasDerivAt_id y1).mul hP
  rw [hmr.unique h2]
  nlinarith

/-- Feenstra, Bhagwati (1965), Figure 8.3, p. 260: with strictly decreasing demand `D`, residual
inverse demand `P` (`D(P y) = y + m₁`), tariff output `y₁` (`C'(y₁) = p* + t`, imports
`m₁ = D(p* + t) − y₁`), `MR(y₁) < P(y₁)`, and `MR − MC` decreasing, the quota output `y₂`
(`MR(y₂) = MC(y₂)`) satisfies `y₂ < y₁` and the quota price exceeds the tariff price:
`p₂ = P(y₂) > p* + t`. -/
theorem bhagwati_quota_price {D P mr mc : ℝ → ℝ} {pstar t y1 y2 m1 : ℝ}
    (hD : StrictAnti D) (hres : ∀ y, D (P y) = y + m1) (hm1 : m1 = D (pstar + t) - y1)
    (htariff : mc y1 = pstar + t) (hmr1 : mr y1 < P y1)
    (hφ : Antitone fun y => mr y - mc y) (hfoc : mr y2 = mc y2) :
    y2 < y1 ∧ pstar + t < P y2 := by
  have hP1 : P y1 = pstar + t := hD.injective (by rw [hres, hm1]; ring)
  have hy : y2 < y1 := by
    by_contra h
    have := hφ (le_of_not_gt h)
    simp only at this
    linarith
  refine ⟨hy, ?_⟩
  rw [← hP1]
  by_contra h
  have h1 := hD.antitone (le_of_not_gt h)
  rw [hres, hres] at h1
  linarith

/-- Feenstra, Figure 8.3, p. 260, `y₂ < y₀` is possible: `D = 10 − p`, `C = y²/2`, `p* = 2`,
`t = 1/2`. Then `y₀ = 2`, `y₁ = 5/2`, `m₁ = 5`, `P(y) = 5 − y`; the quota output `y₂ = 5/3`
maximises `yP(y) − y²/2`, and `y₂ < y₀` while `p₂ = 10/3 > p* + t`. -/
theorem bhagwati_example_output_falls :
    (5 / 3 : ℝ) < 2 ∧ (2 : ℝ) + 1 / 2 < 5 - 5 / 3 ∧
      (∀ y : ℝ, y * (5 - y) - y ^ 2 / 2 ≤ 5 / 3 * (5 - 5 / 3) - (5 / 3) ^ 2 / 2) ∧
      (5 / 3 : ℝ) < 5 / 2 ∧ 2 + 1 / 2 < (5 : ℝ) - 5 / 3 := by
  have h := bhagwati_quota_price (D := fun p => 10 - p) (P := fun y => 5 - y)
    (mr := fun y => 5 - 2 * y) (mc := fun y => y) (pstar := 2) (t := 1 / 2) (y1 := 5 / 2)
    (y2 := 5 / 3) (m1 := 5) (fun a b hab => by simp only; linarith) (fun y => by ring)
    (by norm_num) (by norm_num) (by norm_num) (fun a b hab => by simp only; linarith)
    (by norm_num)
  refine ⟨by norm_num, by norm_num, fun y => by nlinarith [sq_nonneg (y - 5 / 3)], h.1, h.2⟩

/-- Feenstra, Figure 8.3, p. 260, `y₂ > y₀` is also possible: `D = 10 − p`, `C = y²/2`, `p* = 2`,
`t = 2`. Then `y₀ = 2`, `y₁ = 4`, `m₁ = 2`, `P(y) = 8 − y`; the quota output `y₂ = 8/3`
maximises `yP(y) − y²/2`, `y₀ < y₂ < y₁` and `p₂ = 16/3 > p* + t = 4`. -/
theorem bhagwati_example_output_rises :
    (2 : ℝ) < 8 / 3 ∧
      (∀ y : ℝ, y * (8 - y) - y ^ 2 / 2 ≤ 8 / 3 * (8 - 8 / 3) - (8 / 3) ^ 2 / 2) ∧
      (8 / 3 : ℝ) < 4 ∧ 2 + 2 < (8 : ℝ) - 8 / 3 := by
  have h := bhagwati_quota_price (D := fun p => 10 - p) (P := fun y => 8 - y)
    (mr := fun y => 8 - 2 * y) (mc := fun y => y) (pstar := 2) (t := 2) (y1 := 4)
    (y2 := 8 / 3) (m1 := 2) (fun a b hab => by simp only; linarith) (fun y => by ring)
    (by norm_num) (by norm_num) (by norm_num) (fun a b hab => by simp only; linarith)
    (by norm_num)
  exact ⟨by norm_num, fun y => by nlinarith [sq_nonneg (y - 8 / 3)], h.1, h.2⟩

/-- Feenstra, p. 261, linear Bertrand instance: demand for the foreign (imported) good
`x(p, q) = 1 − p + q/2`. -/
noncomputable def verForeignDemand (p q : ℝ) : ℝ := 1 - p + q / 2

/-- Feenstra, p. 261, linear Bertrand instance: demand for the home good `y(p, q) = 1 − q + p/2`. -/
noncomputable def verHomeDemand (p q : ℝ) : ℝ := 1 - q + p / 2

/-- Foreign profit `π* = p·x(p, q)` (zero costs). -/
noncomputable def verForeignProfit (p q : ℝ) : ℝ := p * verForeignDemand p q

/-- Home profit `π = q·y(p, q)` (zero costs). -/
noncomputable def verHomeProfit (p q : ℝ) : ℝ := q * verHomeDemand p q

/-- Feenstra, Figure 8.4(a), p. 262: in the linear instance the free-trade Bertrand equilibrium is
`B = (p, q) = (2/3, 2/3)`: each price is a global best response, and no other price pair is a
Bertrand equilibrium. -/
theorem harris_bertrand_eqm :
    ((∀ p', verForeignProfit p' (2 / 3) ≤ verForeignProfit (2 / 3) (2 / 3)) ∧
      ∀ q', verHomeProfit (2 / 3) q' ≤ verHomeProfit (2 / 3) (2 / 3)) ∧
    ∀ p q : ℝ, (∀ p', verForeignProfit p' q ≤ verForeignProfit p q) →
      (∀ q', verHomeProfit p q' ≤ verHomeProfit p q) → p = 2 / 3 ∧ q = 2 / 3 := by
  unfold verForeignProfit verHomeProfit verForeignDemand verHomeDemand
  refine ⟨⟨fun p' => by nlinarith [sq_nonneg (p' - 2 / 3)],
    fun q' => by nlinarith [sq_nonneg (q' - 2 / 3)]⟩, fun p q hp hq => ?_⟩
  have h1 := hp ((1 + q / 2) / 2)
  have h2 := hq ((1 + p / 2) / 2)
  have e1 : p = (1 + q / 2) / 2 := by nlinarith [sq_nonneg (p - (1 + q / 2) / 2)]
  have e2 : q = (1 + p / 2) / 2 := by nlinarith [sq_nonneg (q - (1 + p / 2) / 2)]
  constructor <;> linarith

/-- Feenstra, p. 261 and fn 7: the foreign reaction curve `r*(q) = (1 + q/2)/2` has slope `1/4`,
and its elasticity `r*'(q)·q/r*(q)` is below one for `q ≥ 0` (dampened response). -/
theorem harris_reaction_elasticity (q : ℝ) (hq : 0 ≤ q) :
    HasDerivAt (fun q : ℝ => (1 + q / 2) / 2) (1 / 4) q ∧ 1 / 4 * q / ((1 + q / 2) / 2) < 1 := by
  refine ⟨?_, ?_⟩
  · have := (((hasDerivAt_id q).div_const 2).const_add 1).div_const 2
    convert this using 1 <;> norm_num
  · rw [div_lt_one (by positivity)]; linarith

/-- Feenstra, Figure 8.4(b), p. 262: the foreign firm's reaction curve under the VER
`x(p, q) ≤ x̄`, the kinked curve `R*BX̄`: the larger of its free reaction `(1 + q/2)/2` and the
price `1 − x̄ + q/2` at which the constraint binds. -/
noncomputable def verForeignReaction (xbar q : ℝ) : ℝ := max ((1 + q / 2) / 2) (1 - xbar + q / 2)

/-- Feenstra, p. 262: `verForeignReaction` is the foreign firm's best response under the VER: it
satisfies the constraint and maximises `π*` among all constrained prices. -/
theorem verForeignReaction_isBest (xbar q : ℝ) :
    verForeignDemand (verForeignReaction xbar q) q ≤ xbar ∧
      ∀ p, verForeignDemand p q ≤ xbar →
        verForeignProfit p q ≤ verForeignProfit (verForeignReaction xbar q) q := by
  unfold verForeignReaction verForeignProfit verForeignDemand
  refine ⟨by linarith [le_max_right ((1 + q / 2) / 2) (1 - xbar + q / 2)], fun p hp => ?_⟩
  rcases le_total (1 - xbar + q / 2) ((1 + q / 2) / 2) with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (p - (1 + q / 2) / 2)]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (show 0 ≤ p - (1 - xbar + q / 2) by linarith)
      (show 0 ≤ p + (1 - xbar + q / 2) - (1 + q / 2) by linarith)]

/-- Feenstra, p. 262: a Stackelberg leader moving along a follower reaction curve `r` that passes
through the Bertrand point (`r q_B = p_B`) does at least as well as at `B`: `π_S ≥ π_B`. -/
theorem harris_leader_weak_gain {π : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {pB qB qS : ℝ} (hB : r qB = pB)
    (hS : ∀ q, π (r q) q ≤ π (r qS) qS) : π pB qB ≤ π (r qS) qS := by
  rw [← hB]; exact hS qB

/-- Feenstra, Harris (1985), Figure 8.4(b), p. 262: with the VER at the free-trade exports
`x̄ = 2/3`, the curve `R*BX̄` passes through `B`, the home firm's optimum along it is
`S = (p, q) = (13/18, 7/9)` (on the constraint), both prices rise, imports stay at `x̄`, and both
firms' profits rise: `π_S = 49/108 > π_B = 4/9` and `π*_S = 13/27 > π*_B = 4/9`. -/
theorem harris_ver_stackelberg :
    verForeignReaction (2 / 3) (2 / 3) = 2 / 3 ∧
      verForeignReaction (2 / 3) (7 / 9) = 13 / 18 ∧
      (∀ q, verHomeProfit (verForeignReaction (2 / 3) q) q ≤
        verHomeProfit (verForeignReaction (2 / 3) (7 / 9)) (7 / 9)) ∧
      (2 / 3 : ℝ) < 13 / 18 ∧ (2 / 3 : ℝ) < 7 / 9 ∧
      verForeignDemand (13 / 18) (7 / 9) = 2 / 3 ∧ verForeignDemand (2 / 3) (2 / 3) = 2 / 3 ∧
      verHomeProfit (13 / 18) (7 / 9) = 49 / 108 ∧ verHomeProfit (2 / 3) (2 / 3) = 4 / 9 ∧
      verForeignProfit (13 / 18) (7 / 9) = 13 / 27 ∧ verForeignProfit (2 / 3) (2 / 3) = 4 / 9 ∧
      (4 / 9 : ℝ) < 49 / 108 ∧ (4 / 9 : ℝ) < 13 / 27 := by
  have hS : verForeignReaction (2 / 3) (7 / 9) = 13 / 18 := by
    unfold verForeignReaction; rw [max_eq_right (by norm_num)]; norm_num
  refine ⟨?_, hS, fun q => ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num⟩
  · unfold verForeignReaction; rw [max_eq_left (by norm_num)]; norm_num
  · rw [hS]
    unfold verHomeProfit verHomeDemand verForeignReaction
    rcases max_choice ((1 + q / 2) / 2) (1 - 2 / 3 + q / 2) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (q - 7 / 9), sq_nonneg (q - 5 / 7)]
  all_goals simp only [verForeignDemand, verHomeProfit, verHomeDemand, verForeignProfit]
  all_goals norm_num

end Feenstra.QuotasSubsidies
