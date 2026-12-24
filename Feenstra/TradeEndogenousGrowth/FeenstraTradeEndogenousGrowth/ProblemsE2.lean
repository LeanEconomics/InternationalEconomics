/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.Feenstra1996
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Chapter 10, Problems 10.3–10.5

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 368–370.

* Problem 10.3 (the Euler equation (10.20)): `problem_10_3_pointwise` — for each `τ` the
  integrand of the Lagrangian, `e^{−ρτ} ln E − λe^{−R(τ)}E` (plus terms free of `E`), is
  maximised over `E > 0` exactly at `E = e^{R(τ)−ρτ}/λ`; `problem_10_3`: along that path
  `Ė/E = Ṙ − ρ`.
* Problem 10.4 (the planner): `problem104Welfare` is the planner's objective along a
  steady-state path; `problem_10_4_integral` computes it from the integral
  `∫₀^∞ e^{−ρs} ln y(s) ds`; `problem_10_4`: the optimum is `g^{opt} = L/α − (σ−1)ρ = σ g_a`
  (unique maximiser on `αg < L`), so `g^{opt} > g_a` iff `g_a > 0`; `problem_10_4_foc` is the
  first-order condition.
* Problem 10.5: `problem105Share` is the home share `s = wσ(L − αg)/[(E + E*)(σ−1)]` of world
  spending. `problem_10_5_share_hasDerivAt`: `ṡ/s = ŵ − αġ/(L − αg) − (Ṙ − ρ)`, given (10.20)
  in both countries. The printed identity drops the factor `α` (`problem_10_5_printed_false`).
  `problem_10_5_realRate`: `Ṙ − ŵ = ρ − ṡ/s − αġ/(L − αg)`.
  `problem_10_5_a`: if `ṡ/s → 0` and `αġ/(L − αg) → 0` (hypotheses the problem leaves
  unstated; `s → 1` alone does not give them), the home real interest rate tends to `ρ` and
  `g → g_a`. `problem_10_5_b`: given part (b) of the theorem, the foreign real rate tends to
  `ρ + (σ/(σ−1))(Δ−1)(L−L*)/(ασ) > ρ`, and `ṡ*/s* + αġ*/(L* − αg*)` to minus that excess, so the
  foreign share shrinks at a positive asymptotic rate.
* `feenstra1996_of_problem_10_5`: the Feenstra (1996) theorem with hypothesis (a) discharged by
  Problem 10.5(a). `problem_10_5_instance`: the hypotheses are satisfiable.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Filter Topology MeasureTheory Set

/-- Feenstra, Problem 10.3, p. 368: for each date, `c ln E − kE` with `c = e^{−ρτ} > 0` and
`k = λe^{−R(τ)} > 0` is maximised over `E > 0` exactly at `E = c/k`; with these `c, k`,
`c/k = e^{R(τ)−ρτ}/λ`. The remaining terms of the integrand do not involve `E`. -/
theorem problem_10_3_pointwise {ρ τ R lam : ℝ} (hlam : 0 < lam) :
    (∀ E : ℝ, 0 < E → Real.exp (-ρ * τ) * Real.log E - lam * Real.exp (-R) * E ≤
      Real.exp (-ρ * τ) * Real.log (Real.exp (R - ρ * τ) / lam) -
        lam * Real.exp (-R) * (Real.exp (R - ρ * τ) / lam)) ∧
    ∀ E : ℝ, 0 < E → (Real.exp (-ρ * τ) * Real.log E - lam * Real.exp (-R) * E =
      Real.exp (-ρ * τ) * Real.log (Real.exp (R - ρ * τ) / lam) -
        lam * Real.exp (-R) * (Real.exp (R - ρ * τ) / lam) ↔ E = Real.exp (R - ρ * τ) / lam) := by
  set c := Real.exp (-ρ * τ) with hc
  set k := lam * Real.exp (-R) with hk
  have hc0 : 0 < c := Real.exp_pos _
  have hk0 : 0 < k := mul_pos hlam (Real.exp_pos _)
  have hEstar : Real.exp (R - ρ * τ) / lam = c / k := by
    rw [hc, hk, div_mul_eq_div_div, eq_div_iff (Real.exp_pos _).ne', div_mul_eq_mul_div,
      ← Real.exp_add]
    ring_nf
  rw [hEstar]
  -- `c ln E − kE − (c ln(c/k) − c) = c (ln(Ek/c) − Ek/c + 1)`
  have hdiff : ∀ E : ℝ, 0 < E → c * Real.log E - k * E - (c * Real.log (c / k) - k * (c / k)) =
      c * (Real.log (E * k / c) - E * k / c + 1) := by
    intro E hE
    rw [Real.log_div (mul_pos hE hk0).ne' hc0.ne', Real.log_mul hE.ne' hk0.ne',
      Real.log_div hc0.ne' hk0.ne']
    field_simp
    ring
  refine ⟨fun E hE => ?_, fun E hE => ⟨fun heq => ?_, fun h => by rw [h]⟩⟩
  · have := hdiff E hE
    have hq : 0 < E * k / c := div_pos (mul_pos hE hk0) hc0
    have := Real.log_le_sub_one_of_pos hq
    nlinarith
  · have h0 := hdiff E hE
    rw [heq, sub_self] at h0
    have hq : 0 < E * k / c := div_pos (mul_pos hE hk0) hc0
    have h1 : Real.log (E * k / c) - E * k / c + 1 = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd h hc0.ne'
      · exact h
    -- `ln x = x − 1` forces `x = 1`
    have hx : E * k / c = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos hq hne
      linarith
    field_simp at hx
    field_simp
    linarith

/-- Feenstra, Problem 10.3, p. 368, giving (10.20), p. 350: if expenditure follows the
first-order condition `E(τ) = e^{R(τ)−ρτ}/λ` and `R` is differentiable, then
`Ė = E(Ṙ − ρ)`, i.e. `Ė/E = Ṙ − ρ`. -/
theorem problem_10_3 {ρ lam τ Rd : ℝ} {R E : ℝ → ℝ}
    (hE : ∀ s, E s = Real.exp (R s - ρ * s) / lam) (hR : HasDerivAt R Rd τ) :
    HasDerivAt E (E τ * (Rd - ρ)) τ := by
  have h : HasDerivAt (fun s => Real.exp (R s - ρ * s) / lam)
      (Real.exp (R τ - ρ * τ) * (Rd - ρ * 1) / lam) τ :=
    ((hR.sub ((hasDerivAt_id τ).const_mul ρ)).exp).div_const lam
  have hfun : E = fun s => Real.exp (R s - ρ * s) / lam := funext hE
  rw [hfun]
  refine h.congr_deriv ?_
  ring

/-- Feenstra, Problem 10.4, p. 369: the planner's objective on the steady-state path
`N(τ) = N(t)e^{g(τ−t)}`, `X = L − αg`:
`W(g) = ln N(t)/[(σ−1)ρ] + g/[(σ−1)ρ²] + ln(L − αg)/ρ`. -/
noncomputable def problem104Welfare (σ α ρ L N0 g : ℝ) : ℝ :=
  Real.log N0 / ((σ - 1) * ρ) + g / ((σ - 1) * ρ ^ 2) + Real.log (L - α * g) / ρ

/-- Feenstra, Problem 10.4, p. 369: on the steady-state path, with `s = τ − t`,
`y(s) = N(t)^{1/(σ−1)} e^{gs/(σ−1)} (L − αg)` and
`∫₀^∞ e^{−ρs} ln y(s) ds = W(g)` (`ρ > 0`, `N(t) > 0`, `L − αg > 0`). -/
theorem problem_10_4_integral {σ α ρ L N0 g : ℝ} (hρ : 0 < ρ) (hN0 : 0 < N0)
    (hX : 0 < L - α * g) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) *
        Real.log (N0 ^ (1 / (σ - 1)) * Real.exp (g * s / (σ - 1)) * (L - α * g)) =
      problem104Welfare σ α ρ L N0 g := by
  set K := Real.log N0 / (σ - 1) + Real.log (L - α * g) with hK
  have hlog : ∀ s : ℝ, Real.log (N0 ^ (1 / (σ - 1)) * Real.exp (g * s / (σ - 1)) * (L - α * g)) =
      K + g / (σ - 1) * s := by
    intro s
    rw [Real.log_mul (mul_pos (rpow_pos_of_pos hN0 _) (Real.exp_pos _)).ne' hX.ne',
      Real.log_mul (rpow_pos_of_pos hN0 _).ne' (Real.exp_pos _).ne', Real.log_rpow hN0,
      Real.log_exp, hK]
    ring
  have hI1 : ∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) = 1 / ρ := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hint1 : IntegrableOn (fun s : ℝ => Real.exp (-ρ * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have key := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hρ
  have hcongr : EqOn (fun s : ℝ => s ^ ((2 : ℝ) - 1) * Real.exp (-(ρ * s)))
      (fun s : ℝ => s * Real.exp (-ρ * s)) (Ioi 0) := by
    intro s _
    simp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, neg_mul]
  have hint2 : IntegrableOn (fun s : ℝ => s * Real.exp (-ρ * s)) (Ioi 0) := by
    have : IntegrableOn (fun s : ℝ => s ^ ((2 : ℝ) - 1) * Real.exp (-(ρ * s))) (Ioi 0) :=
      .of_integral_ne_zero (by rw [key]; positivity)
    exact this.congr_fun hcongr measurableSet_Ioi
  have hI2 : ∫ s in Ioi (0 : ℝ), s * Real.exp (-ρ * s) = 1 / ρ ^ 2 := by
    have hG : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, key, hG, mul_one, Real.rpow_two,
      div_pow, one_pow]
  have e : (fun s : ℝ => Real.exp (-ρ * s) *
      Real.log (N0 ^ (1 / (σ - 1)) * Real.exp (g * s / (σ - 1)) * (L - α * g))) =
      fun s => K * Real.exp (-ρ * s) + g / (σ - 1) * (s * Real.exp (-ρ * s)) := by
    funext s; rw [hlog]; ring
  rw [e, integral_add (hint1.const_mul K) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, hI1, hI2, problem104Welfare, hK]
  have hρ0 := hρ.ne'
  rcases eq_or_ne (σ - 1) 0 with h | h
  · simp [h, div_eq_mul_inv]
  · field_simp
    ring

/-- Feenstra, Problem 10.4, p. 369: the first-order condition
`dW/dg = 1/[(σ−1)ρ²] − α/[ρ(L − αg)]` vanishes at `g^{opt} = L/α − (σ−1)ρ`. -/
theorem problem_10_4_foc {σ α ρ L N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hρ : 0 < ρ) :
    HasDerivAt (problem104Welfare σ α ρ L N0)
      (1 / ((σ - 1) * ρ ^ 2) - α / (ρ * (L - α * (L / α - (σ - 1) * ρ))))
      (L / α - (σ - 1) * ρ) ∧
    1 / ((σ - 1) * ρ ^ 2) - α / (ρ * (L - α * (L / α - (σ - 1) * ρ))) = 0 := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hX : L - α * (L / α - (σ - 1) * ρ) = (σ - 1) * ρ * α := by field_simp; ring
  have hXpos : 0 < L - α * (L / α - (σ - 1) * ρ) := by
    rw [hX]; exact mul_pos (mul_pos (by linarith) hρ) hα
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun g : ℝ => L - α * g) (0 - α * 1) (L / α - (σ - 1) * ρ) :=
      (hasDerivAt_const _ L).sub ((hasDerivAt_id _).const_mul α)
    have h2 := (h1.log hXpos.ne').div_const ρ
    have h3 := ((hasDerivAt_id (L / α - (σ - 1) * ρ)).div_const ((σ - 1) * ρ ^ 2)).const_add
      (Real.log N0 / ((σ - 1) * ρ))
    have h := h3.add h2
    refine h.congr_deriv ?_
    field_simp
    ring
  · rw [hX]; field_simp; ring

/-- Feenstra, Problem 10.4, p. 369: the planner's growth rate `g^{opt} = L/α − (σ−1)ρ` is the
unique maximiser of `W` over growth rates with `αg < L`, and `g^{opt} = σ g_a`. Hence
`g^{opt} > g_a` exactly when `g_a > 0`, i.e. under the maintained condition `L/α > (σ−1)ρ`
(p. 352): the market grows too slowly. -/
theorem problem_10_4 {σ α ρ L N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hρ : 0 < ρ) :
    (∀ g : ℝ, α * g < L →
      problem104Welfare σ α ρ L N0 g ≤ problem104Welfare σ α ρ L N0 (L / α - (σ - 1) * ρ)) ∧
    (∀ g : ℝ, α * g < L →
      problem104Welfare σ α ρ L N0 g = problem104Welfare σ α ρ L N0 (L / α - (σ - 1) * ρ) →
        g = L / α - (σ - 1) * ρ) ∧
    L / α - (σ - 1) * ρ = σ * spilloverGrowthRate σ α ρ L ∧
    (spilloverGrowthRate σ α ρ L < L / α - (σ - 1) * ρ ↔ 0 < spilloverGrowthRate σ α ρ L) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  set us := (σ - 1) * ρ * α with hus
  have huspos : 0 < us := mul_pos (mul_pos hσ1 hρ) hα
  have hX : L - α * (L / α - (σ - 1) * ρ) = us := by rw [hus]; field_simp; ring
  -- `W(g) − W(g^{opt}) = (1/ρ)[(1 − u/u*) + ln(u/u*)]` with `u = L − αg`
  have hdiff : ∀ g : ℝ, α * g < L →
      problem104Welfare σ α ρ L N0 g - problem104Welfare σ α ρ L N0 (L / α - (σ - 1) * ρ) =
        (1 / ρ) * ((1 - (L - α * g) / us) + Real.log ((L - α * g) / us)) := by
    intro g hg
    have hu : 0 < L - α * g := by linarith
    unfold problem104Welfare
    rw [hX, Real.log_div hu.ne' huspos.ne', hus]
    field_simp
    ring
  refine ⟨fun g hg => ?_, fun g hg heq => ?_, ?_, ?_⟩
  · have hq : 0 < (L - α * g) / us := div_pos (by linarith) huspos
    have h1 := Real.log_le_sub_one_of_pos hq
    have h2 := hdiff g hg
    have : (1 / ρ) * ((1 - (L - α * g) / us) + Real.log ((L - α * g) / us)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · have hq : 0 < (L - α * g) / us := div_pos (by linarith) huspos
    have h2 := hdiff g hg
    rw [heq, sub_self] at h2
    have h3 : (1 - (L - α * g) / us) + Real.log ((L - α * g) / us) = 0 := by
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact absurd h (by positivity)
      · exact h
    have hx : (L - α * g) / us = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos hq hne
      linarith
    rw [div_eq_one_iff_eq huspos.ne'] at hx
    rw [← hX] at hx
    have : α * g = α * (L / α - (σ - 1) * ρ) := by linarith
    exact mul_left_cancel₀ hα.ne' this
  · unfold spilloverGrowthRate; field_simp
  · have e : L / α - (σ - 1) * ρ = σ * spilloverGrowthRate σ α ρ L := by
      unfold spilloverGrowthRate; field_simp
    rw [e]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- Feenstra, Problem 10.5, p. 369: the home share of world spending on final goods,
`s = wσ(L − αg)/[(E + E*)(σ−1)]`. -/
noncomputable def problem105Share (σ α L w g E Es : ℝ) : ℝ :=
  w * σ * (L - α * g) / ((E + Es) * (σ - 1))

/-- Feenstra, Problem 10.5, p. 369: the bracket in the log-derivative of `s` is the
expenditure-weighted mean of `Ė/E` and `Ė*/E*`, which equals `Ṙ − ρ` when both countries
satisfy (10.20). -/
theorem problem_10_5_bracket {E Es Rd ρ : ℝ} (hE : 0 < E) (hEs : 0 < Es) :
    (E * (Rd - ρ) / E) * (E / (E + Es)) + (Es * (Rd - ρ) / Es) * (Es / (E + Es)) = Rd - ρ := by
  have : 0 < E + Es := add_pos hE hEs
  field_simp

/-- Feenstra, Problem 10.5, pp. 369–370, corrected: if `w, g, E, E*` are differentiable with
`Ė = E(Ṙ − ρ)` and `Ė* = E*(Ṙ − ρ)` (10.20), then the share `s` satisfies
`ṡ/s = ŵ − αġ/(L − αg) − (Ṙ − ρ)`. The book prints `ġ/(L − αg)`, without `α`. -/
theorem problem_10_5_share_hasDerivAt {σ α L ρ Rd t w' g' : ℝ} {w g E Es : ℝ → ℝ}
    (hσ : 1 < σ) (hw : HasDerivAt w w' t) (hg : HasDerivAt g g' t)
    (hE : HasDerivAt E (E t * (Rd - ρ)) t) (hEs : HasDerivAt Es (Es t * (Rd - ρ)) t)
    (hw0 : 0 < w t) (hX0 : 0 < L - α * g t) (hE0 : 0 < E t) (hEs0 : 0 < Es t) :
    HasDerivAt (fun s => problem105Share σ α L (w s) (g s) (E s) (Es s))
      (problem105Share σ α L (w t) (g t) (E t) (Es t) *
        (w' / w t - α * g' / (L - α * g t) - (Rd - ρ))) t := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hsum : 0 < E t + Es t := add_pos hE0 hEs0
  have hnum := (hw.mul_const σ).mul ((hasDerivAt_const t L).sub (hg.const_mul α))
  have hden := (hE.add hEs).mul_const (σ - 1)
  have h := hnum.div hden (mul_ne_zero hsum.ne' hσ1)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at h
  unfold problem105Share
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Feenstra, Problem 10.5, p. 370, corrected: the home real interest rate is
`Ṙ − ŵ = ρ − ṡ/s − αġ/(L − αg)` (the same form holds abroad). -/
theorem problem_10_5_realRate {ρ Rd wh sh q : ℝ} (h : sh = wh - q - (Rd - ρ)) :
    Rd - wh = ρ - sh - q := by linarith

/-- Feenstra, Problem 10.5, pp. 369–370: the printed log-derivative
`ṡ/s = ŵ − ġ/(L − αg) − (Ṙ − ρ)` is false. Take `σ = 2`, `α = 2`, `L = 8`, `ρ = Ṙ = 0`,
`w = E = E* = 1` (constant) and `g(t) = t` at `t = 1`: then `s(t) = 8 − 2t`, so
`ṡ/s = −1/3`, while the printed formula gives `−1/6`. -/
theorem problem_10_5_printed_false :
    ¬ ∀ (σ α L ρ Rd t w' g' sd : ℝ) (w g E Es : ℝ → ℝ),
      HasDerivAt w w' t → HasDerivAt g g' t → HasDerivAt E (E t * (Rd - ρ)) t →
      HasDerivAt Es (Es t * (Rd - ρ)) t →
      HasDerivAt (fun s => problem105Share σ α L (w s) (g s) (E s) (Es s)) sd t →
      sd / problem105Share σ α L (w t) (g t) (E t) (Es t) =
        w' / w t - g' / (L - α * g t) - (Rd - ρ) := by
  intro h
  have hw : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 1 := hasDerivAt_const _ _
  have hg : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id' 1
  have hE : HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ : ℝ => (1 : ℝ)) 1 * (0 - 0)) 1 := by
    simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  have hs := problem_10_5_share_hasDerivAt (σ := 2) (α := 2) (L := 8) one_lt_two hw hg hE hE
    one_pos (by norm_num) one_pos one_pos
  have := h 2 2 8 0 0 1 0 1 _ (fun _ => 1) (fun s => s) (fun _ => 1) (fun _ => 1) hw hg hE hE hs
  norm_num [problem105Share] at this

/-- Feenstra, Problem 10.5(a), p. 370, with the needed hypotheses explicit. Suppose at every date
the home growth rate obeys (10.35), `g = L/(ασ) − ((σ−1)/σ)r` with real rate `r = Ṙ − ŵ`, and
`r = ρ − ṡ/s − αġ/(L − αg)` (`problem_10_5_realRate`). If `ṡ/s → 0` and `αġ/(L − αg) → 0`,
then `r → ρ` and `g → g_a = [L/α − (σ−1)ρ]/σ`. (The problem argues from `s → 1`, which alone
does not make `ṡ/s` tend to zero.) -/
theorem problem_10_5_a {σ α ρ L : ℝ} {g r sr q : ℝ → ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (h35 : ∀ t, g t = L / (α * σ) - ((σ - 1) / σ) * r t) (hr : ∀ t, r t = ρ - sr t - q t)
    (hsr : Tendsto sr atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 ρ) ∧ Tendsto g atTop (𝓝 (spilloverGrowthRate σ α ρ L)) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hrl : Tendsto r atTop (𝓝 ρ) := by
    have := (tendsto_const_nhds (x := ρ)).sub hsr |>.sub hq
    rw [sub_zero, sub_zero] at this
    exact this.congr fun t => (hr t).symm
  refine ⟨hrl, ?_⟩
  have := (tendsto_const_nhds (x := L / (α * σ))).sub (hrl.const_mul ((σ - 1) / σ))
  have e : L / (α * σ) - (σ - 1) / σ * ρ = spilloverGrowthRate σ α ρ L := by
    unfold spilloverGrowthRate; field_simp
  rw [e] at this
  exact this.congr fun t => (h35 t).symm

/-- Feenstra, Problem 10.5(b), p. 370. Suppose the foreign growth rate obeys (10.35),
`g* = L*/(ασ) − ((σ−1)/σ)r*`, with `r* = ρ − ṡ*/s* − αġ*/(L* − αg*)`, and part (b) of the
Feenstra (1996) theorem holds, `g* → g_a* − (Δ−1)A` with `A = (L − L*)/(ασ) > 0`. Then the
foreign real rate tends to `ρ + (σ/(σ−1))(Δ−1)A > ρ`, and
`ṡ*/s* + αġ*/(L* − αg*) → −(σ/(σ−1))(Δ−1)A < 0`. -/
theorem problem_10_5_b {σ η α ρ L Ls : ℝ} {gs rs srs qs : ℝ → ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hL : Ls < L) (h35 : ∀ t, gs t = Ls / (α * σ) - ((σ - 1) / σ) * rs t)
    (hr : ∀ t, rs t = ρ - srs t - qs t)
    (hb : Tendsto gs atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
      (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))))) :
    Tendsto rs atTop (𝓝 (ρ + σ / (σ - 1) * ((feenstra1996Delta η σ - 1) *
      ((L - Ls) / (α * σ))))) ∧
    ρ < ρ + σ / (σ - 1) * ((feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))) ∧
    Tendsto (fun t => srs t + qs t) atTop (𝓝 (-(σ / (σ - 1) * ((feenstra1996Delta η σ - 1) *
      ((L - Ls) / (α * σ)))))) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ1' : σ - 1 ≠ 0 := hσ1.ne'
  set A := (L - Ls) / (α * σ) with hA
  have hApos : 0 < A := div_pos (by linarith) (mul_pos hα hσ0)
  have hΔ := equation_10_40 hη hσ
  -- invert (10.35): `r* = (σ/(σ−1)) (L*/(ασ) − g*)`
  have hinv : ∀ t, rs t = σ / (σ - 1) * (Ls / (α * σ) - gs t) := by
    intro t; rw [h35 t]; field_simp; ring
  have hlim : Tendsto rs atTop (𝓝 (σ / (σ - 1) * (Ls / (α * σ) -
      (spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * A)))) :=
    ((tendsto_const_nhds.sub hb).const_mul _).congr fun t => (hinv t).symm
  have e : σ / (σ - 1) * (Ls / (α * σ) - (spilloverGrowthRate σ α ρ Ls -
      (feenstra1996Delta η σ - 1) * A)) = ρ + σ / (σ - 1) * ((feenstra1996Delta η σ - 1) * A) := by
    unfold spilloverGrowthRate; field_simp; ring
  rw [e] at hlim
  refine ⟨hlim, ?_, ?_⟩
  · have : 0 < σ / (σ - 1) * ((feenstra1996Delta η σ - 1) * A) :=
      mul_pos (div_pos hσ0 hσ1) (mul_pos (by linarith) hApos)
    linarith
  · have := (tendsto_const_nhds (x := ρ)).sub hlim
    rw [sub_add_cancel_left] at this
    exact this.congr fun t => by rw [hr t]; ring

/-- Feenstra, **Feenstra (1996) theorem** (a)–(c), with part (a) derived from Problem 10.5(a)
rather than assumed. Hypotheses: (10.35) at home with the real-rate identity of Problem 10.5,
`ṡ/s → 0`, `αġ/(L − αg) → 0`, the relations (10.36)–(10.38) and `X̂ − X̂* → 0`. -/
theorem feenstra1996_of_problem_10_5 {σ η α ρ L Ls : ℝ} {g gs ω pd ξ r sr q : ℝ → ℝ}
    (hσ : 1 < σ) (hη : 1 < η) (hα : 0 < α) (hL : Ls < L)
    (h35 : ∀ t, g t = L / (α * σ) - ((σ - 1) / σ) * r t) (hr : ∀ t, r t = ρ - sr t - q t)
    (hsr : Tendsto sr atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (h36 : ∀ t, g t - gs t = (L - Ls) / (α * σ) + ((σ - 1) / σ) * ω t)
    (h37 : ∀ t, pd t = ω t - (g t - gs t) / (σ - 1))
    (h38 : ∀ t, pd t = -(1 / η) * ((g t - gs t) / (σ - 1) + ξ t))
    (hξ : Tendsto ξ atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 (spilloverGrowthRate σ α ρ L)) ∧
      Tendsto gs atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
        (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)))) ∧
      spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)) <
        spilloverGrowthRate σ α ρ Ls ∧
      Tendsto ω atTop (𝓝 (feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) /
        (σ - 1))) ∧
      0 < feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) / (σ - 1) ∧
      Tendsto pd atTop (𝓝 (-(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)))) ∧
      -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)) < 0 := by
  have ha := (problem_10_5_a hσ hα h35 hr hsr hq).2
  obtain ⟨-, hb, hb', hc1, hc1', hc2, hc2'⟩ := feenstra1996 hσ hη hα hL h36 h37 h38 hξ ha
  exact ⟨ha, hb, hb', hc1, hc1', hc2, hc2'⟩

/-- Non-vacuity of `problem_10_5_a` and `feenstra1996_of_problem_10_5`: with `σ = 2`, `α = 1`,
`ρ = 0`, `L = 2`, the constant paths `g = 1`, `r = ṡ/s = αġ/(L − αg) = 0` satisfy (10.35) and the
real-rate identity. -/
theorem problem_10_5_instance :
    (∀ _t : ℝ, (1 : ℝ) = 2 / (1 * 2) - ((2 - 1) / 2) * 0) ∧ (∀ _t : ℝ, (0 : ℝ) = 0 - 0 - 0) ∧
      Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
  ⟨fun _ => by norm_num, fun _ => by norm_num, tendsto_const_nhds⟩

end Feenstra.TradeEndogenousGrowth
