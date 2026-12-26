/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.FactorPrices
import FeenstraTwoSectorModels.JonesAlgebra
import Mathlib.Algebra.Order.Star.Real

/-!
# Problems 4.1 and 4.2 (Feenstra, Ch. 4, pp. 134–135)

* Problem 4.1, labour demand in a 2 × 2 economy:
  (a) in autarky with a representative consumer, the economy acts like one sector producing
  utility. With a concave aggregate the real wage `U'(L)` is nonincreasing in `L`
  (`problem_4_1_a`), and strictly decreasing with diminishing marginal product
  (`problem_4_1_a_strict`, via Ch. 1's `oneSector_wage_strictAntiOn`). The verbal tracing and
  the graph are not formalised.
  (b) with free trade at fixed world prices and both goods produced, the real wage does not
  depend on the labour endowment (`problem_4_1_b`, factor price insensitivity from Ch. 1).
  (c) outside the cone, with only the labour-intensive good produced, the real wage in terms of
  either good falls as labour grows (`problem_4_1_c`).
* Problem 4.2, two industries and three factors, product prices fixed, `r̂ > 0`:
  (a) if industry 1 has the higher cost shares of both unskilled labour and capital, then
  `|θ| > 0` and `ŵ − q̂ = r̂(θ₂K − θ₁K)/|θ| < 0`, so the relative unskilled wage definitely falls,
  and `ŵ < 0` (`problem_4_2_a`). The skilled wage can move either way
  (`problem_4_2_a_skilled_wage_ambiguous`).
  (b) a nontraded good using only `L` and `H` has `p̂_N = θ_NL ŵ + θ_NH q̂`, between `ŵ` and
  `q̂`. A more skill-intensive nontraded good has the larger price change
  (`problem_4_2_b`). The *sign* of `p̂_N` is not determined: the Sachs–Shatz example on p. 132
  (skill-intensive nontradables rise, unskilled-intensive fall) occurs, and so does a fall in
  both (`problem_4_2_b_examples`).
-/

namespace Feenstra.IntermediateInputs

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Set

/-- Feenstra, Problem 4.1(a), p. 134: in autarky, with a representative consumer, welfare is
an aggregate `U(L)` of the labour endowment (capital fixed) and the real wage in utility units
is `U'(L)`. If `U` is concave and differentiable, the real wage is nonincreasing in `L`. -/
theorem problem_4_1_a {U : ℝ → ℝ} (hU : ConcaveOn ℝ (Ioi 0) U)
    (hd : ∀ L ∈ Ioi (0 : ℝ), DifferentiableAt ℝ U L) : AntitoneOn (deriv U) (Ioi 0) :=
  hU.antitoneOn_deriv hd

/-- Feenstra, Problem 4.1(a), p. 134, strict form: with diminishing marginal product of the
aggregate, `ω'(L) < 0` where `ω = U'` is the real wage, the real wage is strictly decreasing in
the labour endowment (Ch. 1's `oneSector_wage_strictAntiOn` with unit price); the instance
`U(L) = √(LK)` is Ch. 1's `oneSector_wage_instance`. -/
theorem problem_4_1_a_strict {ω ω' : ℝ → ℝ} (hd : ∀ L, 0 < L → HasDerivAt ω (ω' L) L)
    (hneg : ∀ L, 0 < L → ω' L < 0) : StrictAntiOn ω (Ioi 0) := by
  simpa using Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn one_pos hd hneg

/-- Feenstra, Problem 4.1(b), p. 135: with free trade at fixed world prices `p` and both goods
produced (inside the cone of diversification, no factor-intensity reversal), two equilibria with
different endowments `(L, K)`, `(L', K')` have the same wage, so the real wage `w/pᵢ` in terms of
either good does not change with the labour endowment (factor price insensitivity, Ch. 1). -/
theorem problem_4_1_b {M : TwoByTwo} (hM : M.IsModel)
    (hNo : Feenstra.TwoSectorModels.twoSectorNoFIR M) {p y y' : Fin 2 → ℝ}
    {w r w' r' L K L' K' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r')
    (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i)
    (h : IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]))
    (h' : IsFactorEqm M.f p ![L', K'] ![w', r'] (fun j => y' j • M.a j ![w', r'])) :
    ∀ i, w / p i = w' / p i := by
  have e := (Feenstra.TwoSectorModels.factorPriceInsensitivity_endowments hM hNo hw hr hw' hr'
    hy hy' h h').1
  intro i
  rw [e]

/-- Feenstra, Problem 4.1(c), p. 135: once labour is so abundant that only the labour-intensive
good 1 is produced, `w = p₁ f_L(L, K)`. With diminishing marginal product the real wage falls as
labour grows, whether measured in good 1 (`w/p₁ = f_L`) or in good 2
(`w/p₂ = (p₁/p₂) f_L`). -/
theorem problem_4_1_c {fL fLL : ℝ → ℝ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hd : ∀ L, 0 < L → HasDerivAt fL (fLL L) L) (hneg : ∀ L, 0 < L → fLL L < 0) :
    StrictAntiOn (fun L => p1 * fL L / p1) (Ioi 0) ∧
      StrictAntiOn (fun L => p1 * fL L / p2) (Ioi 0) := by
  have h1 := Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn one_pos hd hneg
  have h2 := Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn (div_pos hp1 hp2) hd hneg
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have := h1 ha hb hab
    simp only [one_mul] at this
    simp only [mul_div_cancel_left₀ _ hp1.ne']
    exact this
  · have := h2 ha hb hab
    simp only at this ⊢
    rw [mul_div_right_comm, mul_div_right_comm p1]
    exact this

/-- Feenstra, Problem 4.2(a), p. 135: two industries, three factors, product prices fixed
(`p̂₁ = p̂₂ = 0` in (4.6)) and a rise in the rental `r̂ > 0`. If industry 1 has the higher cost
shares of both unskilled labour and capital (`θ₁L > θ₂L`, `θ₁K > θ₂K`; the positivity of `θ₁K`
and `θ₂L` is not needed), then
`|θ| = θ₁Lθ₂H − θ₁Hθ₂L > 0`, `ŵ − q̂ = r̂(θ₂K − θ₁K)/|θ| < 0` (the relative wage of unskilled labour
definitely falls), and the unskilled wage itself falls, `ŵ < 0`. -/
theorem problem_4_2_a {θ1L θ1H θ1K θ2L θ2H θ2K wh qh rh : ℝ} (h1L : 0 < θ1L) (h1H : 0 < θ1H)
    (h2H : 0 < θ2H) (h2K : 0 < θ2K)
    (h1 : θ1L + θ1H + θ1K = 1) (h2 : θ2L + θ2H + θ2K = 1) (hL : θ2L < θ1L) (hK : θ2K < θ1K)
    (e1 : 0 = θ1L * wh + θ1H * qh + θ1K * rh) (e2 : 0 = θ2L * wh + θ2H * qh + θ2K * rh)
    (hr : 0 < rh) :
    0 < θ1L * θ2H - θ1H * θ2L ∧
      wh - qh = rh * (θ2K - θ1K) / (θ1L * θ2H - θ1H * θ2L) ∧ wh - qh < 0 ∧ wh < 0 := by
  have hH : θ1H < θ2H := by linarith
  have hdet : 0 < θ1L * θ2H - θ1H * θ2L := by nlinarith
  have ew : wh * (θ1L * θ2H - θ1H * θ2L) = rh * (θ1H * θ2K - θ2H * θ1K) := by
    linear_combination θ1H * e2 - θ2H * e1
  have ewq : (wh - qh) * (θ1L * θ2H - θ1H * θ2L) = rh * (θ2K - θ1K) := by
    linear_combination (θ1H + θ1L) * e2 - (θ2H + θ2L) * e1 + rh * θ2K * h1 - rh * θ1K * h2
  refine ⟨hdet, by rw [eq_div_iff hdet.ne', ewq], ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : 0 ≤ (wh - qh) * (θ1L * θ2H - θ1H * θ2L) := mul_nonneg hc hdet.le
    nlinarith
  · by_contra hc
    push Not at hc
    have : 0 ≤ wh * (θ1L * θ2H - θ1H * θ2L) := mul_nonneg hc hdet.le
    nlinarith [mul_lt_mul_of_pos_right hH h2K, mul_lt_mul_of_pos_left hK h2H]

/-- Feenstra, Problem 4.2(a), p. 135: the skilled wage `q̂` is not determined in sign. With
`θ₁ = (1/2, 1/10, 2/5)`, `θ₂ = (1/5, 7/10, 1/10)` and `r̂ = 1`, the solution is
`(ŵ, q̂) = (−9/11, 1/11)`. With `θ₁ = (3/5, 1/10, 3/10)`, `θ₂ = (1/10, 7/10, 1/5)` it is
`(ŵ, q̂) = (−19/41, −9/41)`. Both satisfy the hypotheses of `problem_4_2_a`. -/
theorem problem_4_2_a_skilled_wage_ambiguous :
    ((0 : ℝ) = 1 / 2 * (-9 / 11) + 1 / 10 * (1 / 11) + 2 / 5 * 1 ∧
      (0 : ℝ) = 1 / 5 * (-9 / 11) + 7 / 10 * (1 / 11) + 1 / 10 * 1 ∧ (0 : ℝ) < 1 / 11) ∧
    ((0 : ℝ) = 3 / 5 * (-19 / 41) + 1 / 10 * (-9 / 41) + 3 / 10 * 1 ∧
      (0 : ℝ) = 1 / 10 * (-19 / 41) + 7 / 10 * (-9 / 41) + 1 / 5 * 1 ∧ (-9 / 41 : ℝ) < 0) := by
  norm_num

/-- Feenstra, Problem 4.2(b), p. 135: a nontraded good using only unskilled and skilled labour
has `p̂_N = θ_NL ŵ + θ_NH q̂` (`θ_NL + θ_NH = 1`). When `ŵ < q̂` (as in (a)) its price change lies
strictly between `ŵ` and `q̂`. Of two nontraded goods, the more skill-intensive one
(`θ_NH > θ_N'H`) has the larger price change. -/
theorem problem_4_2_b {θNL θNH θNL' θNH' wh qh : ℝ} (hN : θNL + θNH = 1) (hN' : θNL' + θNH' = 1)
    (hL : 0 < θNL) (hH : 0 < θNH) (hwq : wh < qh) (hmore : θNH' < θNH) :
    wh < θNL * wh + θNH * qh ∧ θNL * wh + θNH * qh < qh ∧
      θNL' * wh + θNH' * qh < θNL * wh + θNH * qh := by
  have hb := Feenstra.TwoSectorModels.jonesWeightedAverage_between (θL := θNH) (θK := θNL)
    (by linarith) hH hL hwq
  refine ⟨by linarith [hb.1], by linarith [hb.2], ?_⟩
  have e : θNL * wh + θNH * qh - (θNL' * wh + θNH' * qh) = (θNH - θNH') * (qh - wh) := by
    have a : θNL = 1 - θNH := by linarith
    have b : θNL' = 1 - θNH' := by linarith
    rw [a, b]; ring
  nlinarith [mul_pos (sub_pos.2 hmore) (sub_pos.2 hwq)]

/-- Feenstra, Problem 4.2(b) and p. 132 (Sachs and Shatz): in the first example of
`problem_4_2_a_skilled_wage_ambiguous` (`ŵ = −9/11`, `q̂ = 1/11`), a skill-intensive nontraded
good (`θ_N = (1/20, 19/20)`) rises in price and an unskilled-intensive one (`(9/10, 1/10)`)
falls, as on p. 132. In the second (`ŵ = −19/41`, `q̂ = −9/41`) even the skill-intensive
nontraded good falls in price. -/
theorem problem_4_2_b_examples :
    (0 : ℝ) < 1 / 20 * (-9 / 11) + 19 / 20 * (1 / 11) ∧
      9 / 10 * (-9 / 11) + 1 / 10 * (1 / 11) < (0 : ℝ) ∧
      1 / 20 * (-19 / 41) + 19 / 20 * (-9 / 41) < (0 : ℝ) := by
  norm_num

end Feenstra.IntermediateInputs
