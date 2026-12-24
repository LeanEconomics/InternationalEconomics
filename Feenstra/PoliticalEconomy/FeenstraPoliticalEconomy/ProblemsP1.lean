/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.EndogenousLobbies

/-!
# Problems 9.1–9.3 (Feenstra, Chapter 9, pp. 335–336)

In Mitra's symmetric model, world prices are one, `p_o = 1 + t_o` in organised and
`p_u = 1 + t_u` in unorganised industries, and every industry has the same return `π(p)`.

* Problem 9.1: with `f_LL < 0`, differentiating the first-order condition of (9.8) gives
  `y′(p) = −f_L²/(p f_LL) > 0`, and with Hotelling's lemma `π′ = y` the return `π` is convex
  (`problem_9_1`, instance `problem_9_1_instance`);
* Problem 9.2: with the import derivative `m′` held fixed, implicit differentiation of
  `t_j = −((δ_j − λ_o)/(α + λ_o)) y(1 + t_j)/m′` gives closed forms for `dt_o/dλ_o` and
  `dt_u/dλ_o`, and `dt_o/dλ_o < dt_u/dλ_o` (`problem_9_2`). This needs the government's
  second-order condition `(1 − λ_o) y′(p_o) + (α + λ_o) m′ < 0`, which the book does not state;
* Problem 9.3: `ΔW′(λ_o) = π′(p_o) dt_o/dλ_o − π′(p_u) dt_u/dλ_o < 0` (`problem_9_3`);
* a worked instance of Problems 9.2 and 9.3 (`problems_9_2_9_3_instance`).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, Problem 9.1, p. 336: let `L(p)` be labour demand in a specific-factor industry on an
open convex set `D` of positive prices, differentiable and satisfying `p f′(L(p)) = 1`, with
`f″ < 0`. Then output `y(p) = f(L(p))` has `y′(p) = −f′(L)²/(p f″(L)) > 0`, and the return to the
specific factor `π(p) = p f(L(p)) − L(p)` is convex on `D`. -/
theorem problem_9_1 {f f' f'' Lsel : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hDpos : ∀ p ∈ D, 0 < p) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hneg : ∀ x, f'' x < 0)
    (hL : ∀ p ∈ D, DifferentiableAt ℝ Lsel p) (hfoc : ∀ p ∈ D, p * f' (Lsel p) = 1) :
    (∀ p ∈ D, HasDerivAt (fun q => f (Lsel q)) (-f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) p ∧
      0 < -f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) ∧
      ConvexOn ℝ D (fun q => q * f (Lsel q) - Lsel q) := by
  have hy : ∀ p ∈ D, HasDerivAt (fun q => f (Lsel q)) (-f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) p ∧
      0 < -f' (Lsel p) ^ 2 / (p * f'' (Lsel p)) := by
    intro p hp
    have hLd := (hL p hp).hasDerivAt
    have hpos := hDpos p hp
    have hden : p * f'' (Lsel p) < 0 := mul_neg_of_pos_of_neg hpos (hneg _)
    have hf'ne : f' (Lsel p) ≠ 0 := by
      intro h0
      have := hfoc p hp
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    -- differentiate the first-order condition, which holds near `p`
    have hφ : HasDerivAt (fun q => q * f' (Lsel q))
        (1 * f' (Lsel p) + p * (f'' (Lsel p) * deriv Lsel p)) p :=
      (hasDerivAt_id' p).fun_mul ((hf' (Lsel p)).comp p hLd)
    have h1 : HasDerivAt (fun q => q * f' (Lsel q)) 0 p := by
      refine (hasDerivAt_const p (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hDo.mem_nhds hp] with q hq using hfoc q hq
    have hu := hφ.unique h1
    have hLval : deriv Lsel p = -f' (Lsel p) / (p * f'' (Lsel p)) := by
      rw [eq_div_iff hden.ne]
      linear_combination hu
    refine ⟨((hf (Lsel p)).comp p hLd).congr_deriv ?_, ?_⟩
    · rw [hLval]
      ring
    · apply div_pos_of_neg_of_neg _ hden
      have := pow_pos (abs_pos.2 hf'ne) 2
      rw [sq_abs] at this
      linarith
  refine ⟨hy, ?_⟩
  have hπ : ∀ p ∈ D, HasDerivAt (fun q => q * f (Lsel q) - Lsel q) (f (Lsel p)) p :=
    fun p hp => equation_9_8 (hf (Lsel p)) (hL p hp).hasDerivAt (hfoc p hp)
  have hint : interior D = D := hDo.interior_eq
  have hymono : StrictMonoOn (fun q => f (Lsel q)) D := by
    refine strictMonoOn_of_deriv_pos hD (fun p hp => (hy p hp).1.continuousAt.continuousWithinAt)
      fun p hp => ?_
    rw [hint] at hp
    rw [(hy p hp).1.deriv]
    exact (hy p hp).2
  refine MonotoneOn.convexOn_of_deriv hD
    (fun p hp => (hπ p hp).continuousAt.continuousWithinAt) ?_ ?_
  · rw [hint]
    exact fun p hp => (hπ p hp).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro a ha b hb hab
    rw [(hπ a ha).deriv, (hπ b hb).deriv]
    exact hymono.monotoneOn ha hb hab

/-- Non-vacuity of Problem 9.1: `f(L) = L − L²/2` on prices `p > 1`, with labour demand
`L(p) = 1 − 1/p`, output `y(p) = (1 − 1/p²)/2` and return `π(p) = p/2 + 1/(2p) − 1`, which is
convex. -/
theorem problem_9_1_instance :
    ConvexOn ℝ (Ioi 1) (fun q : ℝ => q * ((1 - 1 / q) - (1 - 1 / q) ^ 2 / 2) - (1 - 1 / q)) := by
  have h := problem_9_1 (f := fun x => x - x ^ 2 / 2) (f' := fun x => 1 - x) (f'' := fun _ => -1)
    (Lsel := fun p => 1 - 1 / p) (D := Ioi 1) (convex_Ioi 1) isOpen_Ioi
    (fun p hp => lt_trans one_pos hp)
    (fun x => ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num))
    (fun x => ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring))
    (fun _ => by norm_num)
    (fun p hp => by
      have hp0 : p ≠ 0 := (lt_trans one_pos hp).ne'
      exact (differentiableAt_const _).sub ((differentiableAt_const _).div differentiableAt_id hp0))
    (fun p hp => by
      have hp0 : p ≠ 0 := (lt_trans one_pos hp).ne'
      field_simp
      ring)
  exact h.2

/-- Feenstra, Problem 9.2, p. 336: fix the import derivative `m′ = m₁ < 0`, and let `t_o(λ)`,
`t_u(λ)` be differentiable solutions near `λ₀ ∈ (0, 1)` of
`t_o = −((1 − λ)/(α + λ)) y(1 + t_o)/m₁` and `t_u = −((0 − λ)/(α + λ)) y(1 + t_u)/m₁` (the
book's `t_j = −((δ_j − λ_o)/(α + λ_o)) y(p_j)/m′`, with `δ_o = 1`, `δ_u = 0`). With output
increasing and positive, `α ≥ 0`, and the second-order condition
`(1 − λ₀) y′(p_o) + (α + λ₀) m₁ < 0`, implicit differentiation gives
`dt_o/dλ = (α + 1) y(p_o)/((α + λ₀)((α + λ₀) m₁ + (1 − λ₀) y′(p_o)))` and
`dt_u/dλ = α y(p_u)/((α + λ₀)((α + λ₀) m₁ − λ₀ y′(p_u)))`, and `dt_o/dλ < dt_u/dλ`, with
`dt_o/dλ < 0` and `y(p_u) ≤ y(p_o)`. -/
theorem problem_9_2 {y tO tU : ℝ → ℝ} {m₁ α lam₀ yo' yu' to' tu' : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y)
    (hyo : HasDerivAt y yo' (1 + tO lam₀)) (hyu : HasDerivAt y yu' (1 + tU lam₀))
    (hyo' : 0 ≤ yo') (hyu' : 0 ≤ yu') (hpo : 0 < y (1 + tO lam₀)) (hpu : 0 < y (1 + tU lam₀))
    (hto : HasDerivAt tO to' lam₀) (htu : HasDerivAt tU tu' lam₀)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁)
    (hsoc : (1 - lam₀) * yo' + (α + lam₀) * m₁ < 0) :
    to' = (α + 1) * y (1 + tO lam₀) / ((α + lam₀) * ((α + lam₀) * m₁ + (1 - lam₀) * yo')) ∧
      tu' = α * y (1 + tU lam₀) / ((α + lam₀) * ((α + lam₀) * m₁ - lam₀ * yu')) ∧
      to' < tu' ∧ to' < 0 ∧ y (1 + tU lam₀) ≤ y (1 + tO lam₀) := by
  have hA : 0 < α + lam₀ := by linarith
  have hAne : α + lam₀ ≠ 0 := hA.ne'
  have hm0 : m₁ ≠ 0 := hm.ne
  set yo := y (1 + tO lam₀) with hyo_def
  set yu := y (1 + tU lam₀) with hyu_def
  -- the coefficient functions and their derivatives
  have hg : ∀ δ : ℝ,
      HasDerivAt (fun μ => -((δ - μ) / (α + μ))) ((α + δ) / (α + lam₀) ^ 2) lam₀ := by
    intro δ
    have h := (((hasDerivAt_const lam₀ δ).sub (hasDerivAt_id' lam₀)).div
      ((hasDerivAt_id' lam₀).const_add α) hAne).neg
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp
    ring
  -- organised industry
  have hFo : HasDerivAt (fun μ => -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
      (((α + 1) / (α + lam₀) ^ 2 * yo + -((1 - lam₀) / (α + lam₀)) * (yo' * to')) / m₁) lam₀ :=
    ((hg 1).fun_mul (hyo.comp lam₀ (hto.const_add 1))).div_const m₁
  have huo := hto.unique (hFo.congr_of_eventuallyEq hO)
  have hDo : (α + lam₀) * m₁ + (1 - lam₀) * yo' ≠ 0 := by linarith
  have hto_eq : to' = (α + 1) * yo / ((α + lam₀) * ((α + lam₀) * m₁ + (1 - lam₀) * yo')) := by
    rw [eq_div_iff (mul_ne_zero hAne hDo)]
    field_simp at huo
    linear_combination huo
  -- unorganised industry
  have hFu : HasDerivAt (fun μ => -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁)
      (((α + 0) / (α + lam₀) ^ 2 * yu + -((0 - lam₀) / (α + lam₀)) * (yu' * tu')) / m₁) lam₀ :=
    ((hg 0).fun_mul (hyu.comp lam₀ (htu.const_add 1))).div_const m₁
  have huu := htu.unique (hFu.congr_of_eventuallyEq hU)
  have hDu : (α + lam₀) * m₁ - lam₀ * yu' < 0 := by nlinarith [mul_neg_of_pos_of_neg hA hm]
  have htu_eq : tu' = α * yu / ((α + lam₀) * ((α + lam₀) * m₁ - lam₀ * yu')) := by
    rw [eq_div_iff (mul_ne_zero hAne hDu.ne)]
    field_simp at huu
    linear_combination huu
  -- output is higher in the organised industry
  have htO : 0 < tO lam₀ := by
    rw [hO.self_of_nhds]
    have : 0 < (1 - lam₀) / (α + lam₀) * yo := mul_pos (div_pos (by linarith) hA) hpo
    rw [neg_mul, neg_div, ← div_neg]
    exact div_pos this (by linarith)
  have htU : tU lam₀ < 0 := by
    rw [hU.self_of_nhds]
    have : 0 < lam₀ / (α + lam₀) * yu := mul_pos (div_pos hl0 hA) hpu
    have e : -((0 - lam₀) / (α + lam₀)) * yu / m₁ = lam₀ / (α + lam₀) * yu / m₁ := by ring
    rw [e]
    exact div_neg_of_pos_of_neg this hm
  have hyle : yu ≤ yo := hy (by linarith)
  -- comparison
  set P := -((α + lam₀) * ((α + lam₀) * m₁ + (1 - lam₀) * yo')) with hP
  set Q := -((α + lam₀) * ((α + lam₀) * m₁ - lam₀ * yu')) with hQ
  have hPpos : 0 < P := by
    rw [hP]
    nlinarith
  have hPQ : P ≤ Q := by
    rw [hP, hQ]
    nlinarith [mul_nonneg hA.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam₀) hyo'),
      mul_nonneg hA.le (mul_nonneg hl0.le hyu')]
  have hQpos : 0 < Q := lt_of_lt_of_le hPpos hPQ
  have eo : to' = -((α + 1) * yo / P) := by
    rw [hto_eq, hP, div_neg, neg_neg]
  have eu : tu' = -(α * yu / Q) := by
    rw [htu_eq, hQ, div_neg, neg_neg]
  refine ⟨hto_eq, htu_eq, ?_, ?_, hyle⟩
  · rw [eo, eu, neg_lt_neg_iff, div_lt_div_iff₀ hQpos hPpos]
    nlinarith [mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ (α + 1) * yo),
      mul_nonneg hα (sub_nonneg.2 hyle)]
  · rw [eo, neg_lt_zero]
    positivity

/-- Feenstra, Problem 9.3, p. 336: under the hypotheses of Problem 9.2, with Hotelling's lemma
`π′ = y` at both prices, the gross benefit of organising `ΔW(λ) = π(1 + t_o(λ)) − π(1 + t_u(λ))`
has derivative `π′(p_o) dt_o/dλ − π′(p_u) dt_u/dλ`, which is negative. -/
theorem problem_9_3 {y tO tU π : ℝ → ℝ} {m₁ α lam₀ yo' yu' to' tu' : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y)
    (hyo : HasDerivAt y yo' (1 + tO lam₀)) (hyu : HasDerivAt y yu' (1 + tU lam₀))
    (hyo' : 0 ≤ yo') (hyu' : 0 ≤ yu') (hpo : 0 < y (1 + tO lam₀)) (hpu : 0 < y (1 + tU lam₀))
    (hto : HasDerivAt tO to' lam₀) (htu : HasDerivAt tU tu' lam₀)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁)
    (hsoc : (1 - lam₀) * yo' + (α + lam₀) * m₁ < 0)
    (hπo : HasDerivAt π (y (1 + tO lam₀)) (1 + tO lam₀))
    (hπu : HasDerivAt π (y (1 + tU lam₀)) (1 + tU lam₀)) :
    HasDerivAt (lobbyGrossBenefit π tO tU)
        (y (1 + tO lam₀) * to' - y (1 + tU lam₀) * tu') lam₀ ∧
      y (1 + tO lam₀) * to' - y (1 + tU lam₀) * tu' < 0 := by
  obtain ⟨-, -, hlt, hneg, hle⟩ := problem_9_2 hm hα hl0 hl1 hy hyo hyu hyo' hyu' hpo hpu hto
    htu hO hU hsoc
  refine ⟨(hπo.comp lam₀ (hto.const_add 1)).fun_sub (hπu.comp lam₀ (htu.const_add 1)), ?_⟩
  nlinarith [mul_le_mul_of_nonpos_right hle hneg.le]

/-- Non-vacuity of Problems 9.2 and 9.3: `y(p) = p`, `π(p) = p²/2`, `m′ = −2`, `α = 1` and
`λ₀ = 1/2`. The policies are `t_o(λ) = (1 − λ)/(1 + 3λ)` and `t_u(λ) = −λ/(2 + 3λ)`, so
`t_o = 1/5`, `t_u = −1/7`, `dt_o/dλ = −16/25 < dt_u/dλ = −8/49`, and
`ΔW′ = (6/5)(−16/25) − (6/7)(−8/49) < 0`. -/
theorem problems_9_2_9_3_instance :
    (-16 / 25 : ℝ) < -8 / 49 ∧ (6 / 5 : ℝ) * (-16 / 25) - 6 / 7 * (-8 / 49) < 0 := by
  have hpos : ∀ᶠ μ : ℝ in 𝓝 (1 / 2), 0 < μ :=
    isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)
  have hto : HasDerivAt (fun μ : ℝ => (1 - μ) / (1 + 3 * μ)) (-16 / 25) (1 / 2) := by
    have h := ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2 : ℝ))).div
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).const_add 1) (by norm_num)
    exact h.congr_deriv (by norm_num)
  have htu : HasDerivAt (fun μ : ℝ => -μ / (2 + 3 * μ)) (-8 / 49) (1 / 2) := by
    have h := (hasDerivAt_id' (1 / 2 : ℝ)).neg.div
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).const_add 2) (by norm_num)
    exact h.congr_deriv (by norm_num)
  have hO : ∀ᶠ μ : ℝ in 𝓝 (1 / 2), (1 - μ) / (1 + 3 * μ) =
      -((1 - μ) / (1 + μ)) * (1 + (1 - μ) / (1 + 3 * μ)) / (-2) := by
    filter_upwards [hpos] with μ hμ
    have h1 : 1 + μ ≠ 0 := by linarith
    have h2 : 1 + 3 * μ ≠ 0 := by linarith
    field_simp
    ring
  have hU : ∀ᶠ μ : ℝ in 𝓝 (1 / 2), -μ / (2 + 3 * μ) =
      -((0 - μ) / (1 + μ)) * (1 + -μ / (2 + 3 * μ)) / (-2) := by
    filter_upwards [hpos] with μ hμ
    have h1 : 1 + μ ≠ 0 := by linarith
    have h2 : 2 + 3 * μ ≠ 0 := by linarith
    field_simp
    ring
  have h3 := problem_9_3 (y := id) (π := fun p => p ^ 2 / 2) (m₁ := -2) (α := 1)
    (lam₀ := 1 / 2) (yo' := 1) (yu' := 1) (by norm_num) zero_le_one (by norm_num) (by norm_num)
    monotone_id (hasDerivAt_id _) (hasDerivAt_id _) zero_le_one zero_le_one (by norm_num)
    (by norm_num) hto htu hO hU (by norm_num)
    (((hasDerivAt_pow 2 _).div_const 2).congr_deriv (by simp))
    (((hasDerivAt_pow 2 _).div_const 2).congr_deriv (by simp))
  refine ⟨by norm_num, ?_⟩
  have h := h3.2
  norm_num at h ⊢

end Feenstra.PoliticalEconomy
