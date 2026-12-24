/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.TradePathsSolved
import FeenstraTradeEndogenousGrowth.StablePath
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Existence of the equilibrium of the Feenstra (1996) theorem (Feenstra, Ch. 10, pp. 354–357)

`feenstra1996_solved` assumes an equilibrium without knowledge spillovers, `NoSpilloverEquilibrium`,
with `L > L*`, `X̂ − X̂* → 0` and `g → g_a`. Here such equilibria are shown to exist for all
parameters `σ > 1`, `η > 1`, `α > 0`, `ρ > 0`, `L > L* > 0` and all expenditures `E₀, E₀* > 0`, so
the theorem is not vacuous.

* `varietyEconomy_of_hasDerivAt`: the differential equations for `N` and `w`, with production labour
  bounded away from zero, give back the levels conditions of `VarietyEconomy` (the transversality
  condition holds). `noSpillover_market_of_share`: market clearing in terms of market shares.
* `noSpilloverEquilibrium_of_reduced`: with constant expenditure the equilibrium reduces to three
  equations in production labour `X`, `X*` and the foreign final good's share `u` of world spending.
* `noSpillover_reduced_exists`: these have a rest point `u = 0`, `X = L − αg_a`,
  `X* = L* − αg*_∞`, with two unstable directions and `u` decaying, and a solution converging to it
  (`stablePath_exists`). The odds `(1 − u)/u` grow there at a positive rate
  (`noSpillover_restPoint`), for every parameter value.
* `noSpilloverEquilibrium_exists`: existence, with every hypothesis of `feenstra1996_solved` and of
  `problem_10_5_a_solved`; `noSpilloverEquilibrium_exists_innovating`: both countries innovate at
  every date if the limiting growth rates are positive.
* `feenstra1996_exists`: the theorem applied to it; `feenstra1996_exists_instance`: `σ = η = 2`,
  `α = ρ = 1`, `L = 5`, `L* = 4`.

The solution starts near the rest point: the initial ratio `N/N*` is large and is not prescribed.
Existence from an arbitrary initial ratio, and uniqueness, are not proved.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology MeasureTheory

/-! ### From differential equations to the levels of the equilibrium -/

/-- An economy whose varieties and wage satisfy `Ṅ = N(L − X)/α` and
`ẇ = w[ρ + (L − X)/α − X/(α(σ − 1))]`, with production labour bounded away from zero, is a
`VarietyEconomy` at the interest rate `ρ`: the present value of profits is then the fixed cost,
because `e^{−ρt}w/N` falls to zero. Converse of `VarietyEconomy.hasDerivAt`. -/
theorem varietyEconomy_of_hasDerivAt {σ α ρ L a m : ℝ} {w N X : ℝ → ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (hm : 0 < m) (hwc : Continuous w) (hNc : Continuous N) (hXc : Continuous X)
    (hw : ∀ t, 0 < w t) (hN : ∀ t, 0 < N t) (hX : ∀ t, m ≤ X t)
    (dN : ∀ t, a < t → HasDerivAt N (N t * ((L - X t) / α)) t)
    (dw : ∀ t, a < t → HasDerivAt w (w t * (ρ + (L - X t) / α - X t / (α * (σ - 1)))) t) :
    VarietyEconomy σ α L a (fun τ => ρ * τ) w N X := by
  have hσ1 : 0 < σ - 1 := by linarith
  have hN0 : ∀ t, N t ≠ 0 := fun t => (hN t).ne'
  -- the discounted fixed cost
  set G : ℝ → ℝ := fun t => -(Real.exp (-(ρ * t)) * (α * w t / N t)) with hG
  have hGc : Continuous G := by
    have : Continuous fun t => α * w t / N t := (continuous_const.mul hwc).div hNc hN0
    fun_prop
  have dG : ∀ t, a < t →
      HasDerivAt G (Real.exp (-(ρ * t)) * (w t * (X t / N t) / (σ - 1))) t := by
    intro t ht
    have h1 := ((((hasDerivAt_id' t).const_mul ρ).neg.exp).mul
      (((dw t ht).const_mul α).div (dN t ht) (hN0 t))).neg
    refine h1.congr_deriv ?_
    have := hN0 t
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  have hG0 : Tendsto G atTop (𝓝 0) := by
    set d := m / (α * (σ - 1)) with hd
    have hd0 : 0 < d := by positivity
    -- `e^{dt}·(−G)` is nonincreasing
    have hanti : AntitoneOn (fun t => Real.exp (d * t) * -G t) (Ici a) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
        (f' := fun t => Real.exp (d * t) * (-G t * (d - X t / (α * (σ - 1)))))
        (by fun_prop) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Ici] at ht
        have h1 := (((hasDerivAt_id' t).const_mul d).exp).mul (dG t ht).neg
        refine (h1.congr_deriv ?_).hasDerivWithinAt
        have := hN0 t
        simp only [hG, Pi.neg_apply]
        field_simp
        ring
      · have h1 : 0 < -G t := by
          have := hw t
          have := hN t
          simp only [hG, neg_neg]
          positivity
        have h2 : d ≤ X t / (α * (σ - 1)) := div_le_div_of_nonneg_right (hX t) (by positivity)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith))
    have hlim : Tendsto (fun t => (Real.exp (d * a) * -G a) * Real.exp (-(d * t))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hd0)).const_mul (Real.exp (d * a) * -G a)
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop a] with t ht
    have h1 := hanti self_mem_Ici ht ht
    simp only at h1
    have h2 : 0 < -G t := by
      have := hw t
      have := hN t
      simp only [hG, neg_neg]
      positivity
    have h3 : Real.exp (d * t) * Real.exp (-(d * t)) = 1 := by rw [← Real.exp_add]; simp
    rw [← norm_neg, Real.norm_eq_abs, abs_of_pos h2]
    calc -G t = (Real.exp (d * t) * -G t) * Real.exp (-(d * t)) := by
          linear_combination (G t) * h3
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hpos : ∀ t, 0 ≤ Real.exp (-(ρ * t)) * (w t * (X t / N t) / (σ - 1)) := fun t => by
    have := hw t
    have := hN t
    have := hm.trans_le (hX t)
    positivity
  have hgc : Continuous fun t => N t / α * (L - X t) := by fun_prop
  refine ⟨hσ, hα, fun s _ => hw s, fun s _ => hN s, fun s hs => ?_, ?_, fun s hs => ?_,
    fun s _ => hgc.intervalIntegrable _ _⟩
  · have h1 := integral_Ioi_of_hasDerivAt_of_nonneg (a := s) hGc.continuousWithinAt
      (fun t ht => dG t (hs.trans ht)) (fun t _ => hpos t) hG0
    have h2 : growthPathsValue (fun τ => ρ * τ) (fun τ => w τ * (X τ / N τ) / (σ - 1)) s =
        Real.exp (ρ * s) * ∫ t in Ioi s, Real.exp (-(ρ * t)) * (w t * (X t / N t) / (σ - 1)) := by
      unfold growthPathsValue
      rw [← integral_const_mul]
      congr 1
      funext τ
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    have h3 : Real.exp (ρ * s) * Real.exp (-(ρ * s)) = 1 := by rw [← Real.exp_add]; simp
    rw [h2, h1]
    simp only [hG]
    linear_combination (α * w s / N s) * h3
  · exact integrableOn_Ioi_deriv_of_nonneg hGc.continuousWithinAt (fun t ht => dG t ht)
      (fun t _ => hpos t) hG0
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hNc.continuousOn
      (f' := fun τ => N τ / α * (L - X τ))
      (fun t ht => (dN t ht.1).congr_deriv (by ring)) (hgc.intervalIntegrable _ _)
    rw [h1]
    ring

/-- Spending on a final good is its CES share `p^{1−η}/(p^{1−η} + q^{1−η})` of expenditure. -/
theorem spilloverDemand_share {η p q e : ℝ} (hη : 1 < η) (hp : 0 < p) (hq : 0 < q) :
    p * spilloverDemand η p q e p = e * (p ^ (1 - η) / (p ^ (1 - η) + q ^ (1 - η))) := by
  have hP := spilloverPriceIndex_pos (η := η) hp hq
  have h1 : 1 - η ≠ 0 := by linarith
  have h2 : spilloverPriceIndex η p q ^ (1 - η) = p ^ (1 - η) + q ^ (1 - η) := by
    unfold spilloverPriceIndex
    rw [← rpow_mul (add_pos (rpow_pos_of_pos hp _) (rpow_pos_of_pos hq _)).le,
      one_div_mul_cancel h1, rpow_one]
  unfold spilloverDemand
  rw [← h2, ← div_rpow hp.le hP.le, show (1 - η) = -η + 1 by ring,
    rpow_add_one (div_pos hp hP).ne']
  ring

/-- If the two final-good prices satisfy `ln p − ln q = (ln u − ln(1 − u))/(η − 1)`, the market
shares are `1 − u` and `u`. -/
theorem spilloverDemand_share_of_log {η p q u : ℝ} (hη : 1 < η) (hp : 0 < p) (hq : 0 < q)
    (hu : 0 < u) (hu1 : u < 1)
    (h : Real.log p - Real.log q = (Real.log u - Real.log (1 - u)) / (η - 1)) :
    p ^ (1 - η) / (p ^ (1 - η) + q ^ (1 - η)) = 1 - u ∧
      q ^ (1 - η) / (q ^ (1 - η) + p ^ (1 - η)) = u := by
  have hη1 : η - 1 ≠ 0 := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hq' := rpow_pos_of_pos hq (1 - η)
  have h1 : p ^ (1 - η) = (1 - u) / u * q ^ (1 - η) := by
    rw [rpow_def_of_pos hp, rpow_def_of_pos hq, ← Real.exp_log (div_pos h1u hu), ← Real.exp_add,
      Real.log_div h1u.ne' hu.ne']
    congr 1
    have h2 : Real.log p = Real.log q + (Real.log u - Real.log (1 - u)) / (η - 1) := by linarith
    rw [h2]
    field_simp
    ring
  rw [h1]
  constructor <;> · field_simp; ring

/-- Goods-market clearing (10.30) in value terms: if the wage bill `wX` of production is
`(σ − 1)/σ` times the final good's share of world expenditure, output is world demand. -/
theorem noSpillover_market_of_share {σ η w N w' N' X E E' S : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hw : 0 < w) (hN : 0 < N) (hw' : 0 < w') (hN' : 0 < N')
    (hS : noSpilloverFinalPrice σ w N ^ (1 - η) / (noSpilloverFinalPrice σ w N ^ (1 - η) +
      noSpilloverFinalPrice σ w' N' ^ (1 - η)) = S)
    (hX : w * X = (E + E') * ((σ - 1) / σ) * S) :
    N ^ (1 / (σ - 1)) * X = noSpilloverWorldDemand σ η w N w' N' E E' := by
  have hp := noSpilloverFinalPrice_pos hσ hw hN
  have hq := noSpilloverFinalPrice_pos hσ hw' hN'
  have hσ1 : 0 < σ - 1 := by linarith
  have hNr := rpow_pos_of_pos hN (1 / (σ - 1))
  have h1 := spilloverDemand_share (e := E + E') hη hp hq
  rw [hS, ← noSpilloverWorldDemand_eq] at h1
  refine mul_left_cancel₀ hp.ne' ?_
  rw [h1]
  have h2 : noSpilloverFinalPrice σ w N * (N ^ (1 / (σ - 1)) * X) = σ / (σ - 1) * (w * X) := by
    unfold noSpilloverFinalPrice
    field_simp
  rw [h2, hX]
  field_simp

/-- The final-good price in logs. -/
theorem noSpillover_log_finalPrice {σ w N : ℝ} (hσ : 1 < σ) (hw : 0 < w) (hN : 0 < N) :
    Real.log (noSpilloverFinalPrice σ w N) =
      Real.log w + Real.log σ - Real.log (σ - 1) - Real.log N / (σ - 1) := by
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have hNr := rpow_pos_of_pos hN (1 / (σ - 1))
  unfold noSpilloverFinalPrice
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hw.ne' hσ0.ne',
    Real.log_mul hσ1.ne' hNr.ne', Real.log_rpow hN]
  ring

/-- The growth rate of the odds `(1 − u)/u` of the home final good's market share, as a function of
production labour: `[(η − 1)/α][(L − L*)(2 − σ)/(σ − 1) + X − X*]`. -/
noncomputable def noSpilloverOddsGrowth (σ η α L Ls X Xs : ℝ) : ℝ :=
  (η - 1) / α * ((L - Ls) * (2 - σ) / (σ - 1) + X - Xs)

/-- **Reduction to three equations.** With `E ≡ E₀`, `E* ≡ E₀*`, `R = ρt`, production labour `X`,
`X*` and the foreign final good's share `u` of world spending determine the equilibrium. If they
satisfy, with `z = noSpilloverOddsGrowth`,
`Ẋ = X[σX/(α(σ−1)) − ρ − L/α + uz]`, `Ẋ* = X*[σX*/(α(σ−1)) − ρ − L*/α − (1−u)z]`,
`u̇ = −u(1−u)z` for `t > a`, then wages `w`, `w*` and varieties `N`, `N*` exist that make them an
equilibrium. -/
theorem noSpilloverEquilibrium_of_reduced {σ η α ρ L Ls a E0 Es0 m : ℝ} {X Xs u : ℝ → ℝ}
    (hσ : 1 < σ) (hη : 1 < η) (hα : 0 < α) (hE : 0 < E0) (hEs : 0 < Es0) (hm : 0 < m)
    (hXc : Continuous X) (hXsc : Continuous Xs) (huc : Continuous u)
    (hX : ∀ t, m ≤ X t) (hXs : ∀ t, m ≤ Xs t) (hu : ∀ t, 0 < u t) (hu1 : ∀ t, u t < 1)
    (dX : ∀ t, a < t → HasDerivAt X (X t * (σ / (α * (σ - 1)) * X t - (ρ + L / α) +
      u t * noSpilloverOddsGrowth σ η α L Ls (X t) (Xs t))) t)
    (dXs : ∀ t, a < t → HasDerivAt Xs (Xs t * (σ / (α * (σ - 1)) * Xs t - (ρ + Ls / α) -
      (1 - u t) * noSpilloverOddsGrowth σ η α L Ls (X t) (Xs t))) t)
    (du : ∀ t, a < t → HasDerivAt u
      (-(u t * ((1 - u t) * noSpilloverOddsGrowth σ η α L Ls (X t) (Xs t)))) t) :
    ∃ w ws N Ns : ℝ → ℝ, NoSpilloverEquilibrium σ η α ρ L Ls a (fun τ => ρ * τ) w ws N Ns X Xs
      (fun _ => E0) (fun _ => Es0) := by
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have hη1 : 0 < η - 1 := by linarith
  have hX0 : ∀ t, 0 < X t := fun t => hm.trans_le (hX t)
  have hXs0 : ∀ t, 0 < Xs t := fun t => hm.trans_le (hXs t)
  have h1u : ∀ t, 0 < 1 - u t := fun t => by linarith [hu1 t]
  set κ := (E0 + Es0) * ((σ - 1) / σ) with hκdef
  have hκ : 0 < κ := by positivity
  set w : ℝ → ℝ := fun t => κ * (1 - u t) / X t with hwdef
  set ws : ℝ → ℝ := fun t => κ * u t / Xs t with hwsdef
  set I : ℝ → ℝ := fun t => ∫ τ in a..t, (Ls - Xs τ) / α with hI
  set J : ℝ → ℝ := fun t => I t + (σ - 1) * (Real.log (Xs t) - Real.log (X t)) +
    (σ - 1) * η / (η - 1) * (Real.log (1 - u t) - Real.log (u t)) with hJ
  have hgc : Continuous fun τ => (Ls - Xs τ) / α := by fun_prop
  have dI : ∀ t, HasDerivAt I ((Ls - Xs t) / α) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a t)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (dI t).continuousAt
  have hJc : Continuous J := by
    have c1 := hXc.log fun t => (hX0 t).ne'
    have c2 := hXsc.log fun t => (hXs0 t).ne'
    have c3 := huc.log fun t => (hu t).ne'
    have c4 := (continuous_const.sub huc).log fun t => (h1u t).ne'
    exact (hIc.add (continuous_const.mul (c2.sub c1))).add (continuous_const.mul (c4.sub c3))
  have hw0 : ∀ t, 0 < w t := fun t => div_pos (mul_pos hκ (h1u t)) (hX0 t)
  have hws0 : ∀ t, 0 < ws t := fun t => div_pos (mul_pos hκ (hu t)) (hXs0 t)
  have hwc : Continuous w :=
    (continuous_const.mul (continuous_const.sub huc)).div hXc fun t => (hX0 t).ne'
  have hwsc : Continuous ws := (continuous_const.mul huc).div hXsc fun t => (hXs0 t).ne'
  have home : VarietyEconomy σ α L a (fun τ => ρ * τ) w (fun t => Real.exp (J t)) X := by
    refine varietyEconomy_of_hasDerivAt hσ hα hm hwc hJc.rexp hXc hw0 (fun t => Real.exp_pos _) hX
      (fun t ht => ?_) (fun t ht => ?_)
    · have e0 := (hX0 t).ne'
      have e1 := (hXs0 t).ne'
      have e2 := (hu t).ne'
      have e3 := (h1u t).ne'
      have h1 := (((dI t).add ((((dXs t ht).log e1).sub ((dX t ht).log e0)).const_mul
        (σ - 1))).add (((((du t ht).const_sub 1).log e3).sub ((du t ht).log e2)).const_mul
          ((σ - 1) * η / (η - 1)))).exp
      refine h1.congr_deriv ?_
      refine congrArg (fun y => Real.exp (J t) * y) ?_
      rw [mul_div_cancel_left₀ _ e0, mul_div_cancel_left₀ _ e1]
      unfold noSpilloverOddsGrowth
      field_simp
      ring
    · have e0 := (hX0 t).ne'
      have h1 := (((du t ht).const_sub 1).const_mul κ).div (dX t ht) e0
      refine h1.congr_deriv ?_
      simp only [hwdef]
      field_simp
      ring
  have foreign : VarietyEconomy σ α Ls a (fun τ => ρ * τ) ws (fun t => Real.exp (I t)) Xs := by
    refine varietyEconomy_of_hasDerivAt hσ hα hm hwsc hIc.rexp hXsc hws0 (fun t => Real.exp_pos _)
      hXs (fun t _ => (dI t).exp) (fun t ht => ?_)
    have e0 := (hXs0 t).ne'
    have h1 := ((du t ht).const_mul κ).div (dXs t ht) e0
    refine h1.congr_deriv ?_
    simp only [hwsdef]
    field_simp
    ring
  have hshare : ∀ t, noSpilloverFinalPrice σ (w t) (Real.exp (J t)) ^ (1 - η) /
        (noSpilloverFinalPrice σ (w t) (Real.exp (J t)) ^ (1 - η) +
          noSpilloverFinalPrice σ (ws t) (Real.exp (I t)) ^ (1 - η)) = 1 - u t ∧
      noSpilloverFinalPrice σ (ws t) (Real.exp (I t)) ^ (1 - η) /
        (noSpilloverFinalPrice σ (ws t) (Real.exp (I t)) ^ (1 - η) +
          noSpilloverFinalPrice σ (w t) (Real.exp (J t)) ^ (1 - η)) = u t := by
    intro t
    refine spilloverDemand_share_of_log hη
      (noSpilloverFinalPrice_pos hσ (hw0 t) (Real.exp_pos _))
      (noSpilloverFinalPrice_pos hσ (hws0 t) (Real.exp_pos _)) (hu t) (hu1 t) ?_
    rw [noSpillover_log_finalPrice hσ (hw0 t) (Real.exp_pos _),
      noSpillover_log_finalPrice hσ (hws0 t) (Real.exp_pos _), Real.log_exp, Real.log_exp]
    simp only [hwdef, hwsdef, hJ]
    rw [Real.log_div (mul_pos hκ (h1u t)).ne' (hX0 t).ne', Real.log_mul hκ.ne' (h1u t).ne',
      Real.log_div (mul_pos hκ (hu t)).ne' (hXs0 t).ne', Real.log_mul hκ.ne' (hu t).ne']
    field_simp
    ring
  have heu : ∀ e : ℝ, ∃ lam, ∀ s, a < s →
      Real.exp (-ρ * s) / e = lam * Real.exp (-(ρ * s)) := fun e =>
    ⟨e⁻¹, fun s _ => by rw [neg_mul, div_eq_inv_mul]⟩
  refine ⟨w, ws, fun t => Real.exp (J t), fun t => Real.exp (I t), home, foreign, hη,
    fun _ _ => hE, fun _ _ => hEs, heu E0, heu Es0, fun s _ => ?_, fun s _ => ?_⟩
  · refine noSpillover_market_of_share hσ hη (hw0 s) (Real.exp_pos _) (hws0 s) (Real.exp_pos _)
      (hshare s).1 ?_
    simp only [hwdef]
    rw [div_mul_cancel₀ _ (hX0 s).ne']
  · refine noSpillover_market_of_share hσ hη (hws0 s) (Real.exp_pos _) (hw0 s) (Real.exp_pos _)
      (hshare s).2 ?_
    simp only [hwsdef]
    rw [div_mul_cancel₀ _ (hXs0 s).ne']

/-! ### The reduced system has a converging solution -/

/-- The reduced system near its rest point `u = 0`, `X = A`, `X* = B`. With `z = k(D + X − X*)` and
`δ = D + A − B > 0`, there is for every `tol > 0` a solution on `t > a` that stays within `tol` of
the rest point and converges to it. -/
theorem noSpillover_reduced_exists {c k D A B r rs tol : ℝ} (a : ℝ) (hc : 0 < c) (hk : 0 < k)
    (hA : 0 < A) (hB : 0 < B) (hδ : 0 < D + A - B) (hAr : c * A = r)
    (hBr : c * B = rs + k * (D + A - B)) (htol : 0 < tol) :
    ∃ X Xs u : ℝ → ℝ, Continuous X ∧ Continuous Xs ∧ Continuous u ∧
      (∀ t, |X t - A| ≤ tol) ∧ (∀ t, |Xs t - B| ≤ tol) ∧ (∀ t, 0 < u t) ∧ (∀ t, u t < 1) ∧
      Tendsto X atTop (𝓝 A) ∧ Tendsto Xs atTop (𝓝 B) ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ t, a < t → HasDerivAt X
        (X t * (c * X t - r + u t * (k * (D + X t - Xs t)))) t) ∧
      (∀ t, a < t → HasDerivAt Xs
        (Xs t * (c * Xs t - rs - (1 - u t) * (k * (D + X t - Xs t)))) t) ∧
      ∀ t, a < t → HasDerivAt u (-(u t * ((1 - u t) * (k * (D + X t - Xs t))))) t := by
  set δ := D + A - B with hδdef
  -- the nonlinear parts after the change of scale `X = A + εx`, `X* = B + 4εy`, `u = ε²v`
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun q => c * q.2.1 ^ 2 +
    (A + q.1 * q.2.1) * q.2.2.2 * (k * (δ + q.1 * (q.2.1 - 4 * q.2.2.1)))
  let G : ℝ × ℝ × ℝ × ℝ → ℝ := fun q => q.2.2.1 * (4 * (c + k) * q.2.2.1 - k * q.2.1) +
    (B + 4 * q.1 * q.2.2.1) * q.2.2.2 * (k * (δ + q.1 * (q.2.1 - 4 * q.2.2.1))) / 4
  let H : ℝ × ℝ × ℝ × ℝ → ℝ := fun q => k * (q.2.1 - 4 * q.2.2.1) -
    q.1 * q.2.2.2 * (k * (δ + q.1 * (q.2.1 - 4 * q.2.2.1)))
  have hFs : ContDiff ℝ 1 F := by fun_prop
  have hGs : ContDiff ℝ 1 G := by fun_prop
  have hHs : ContDiff ℝ 1 H := by fun_prop
  obtain ⟨K1, hK1⟩ := hFs.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × ℝ × ℝ × ℝ) 1) (isCompact_closedBall _ _)
  obtain ⟨K2, hK2⟩ := hGs.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × ℝ × ℝ × ℝ) 1) (isCompact_closedBall _ _)
  obtain ⟨K3, hK3⟩ := hHs.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × ℝ × ℝ × ℝ) 1) (isCompact_closedBall _ _)
  set K : ℝ := K1 + K2 + K3 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set q0 := min (c * A / 2) (min (B * (c + k) / 4) (k * δ / 4)) with hq0
  have hq0p : 0 < q0 := by positivity
  set ε := min (1 / 2) (min (tol / 4) (q0 / (K + 1))) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : 4 * ε ≤ tol := by
    have : ε ≤ tol / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε3 : ε * K ≤ q0 := by
    have h1 : ε ≤ q0 / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hq1 : q0 ≤ c * A / 2 := min_le_left _ _
  have hq2 : q0 ≤ B * (c + k) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hq3 : q0 ≤ k * δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hlip : ∀ (Φ : ℝ × ℝ × ℝ × ℝ → ℝ) (K' : NNReal), (K' : ℝ) ≤ K →
      LipschitzOnWith K' Φ (Metric.closedBall 0 1) → ∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
        |ε * Φ (ε, z) - ε * Φ (ε, z')| ≤ q0 * ‖z - z'‖ := by
    intro Φ K' hK' hΦ z z' hz hz'
    have hb : ∀ y : ℝ × ℝ × ℝ, ‖y‖ ≤ 1 → (ε, y) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ) 1 := by
      intro y hy
      rw [mem_closedBall_zero_iff]
      refine norm_prod_le_iff.2 ⟨?_, hy⟩
      rw [Real.norm_eq_abs, abs_of_pos hε]
      linarith
    have h1 := hΦ.dist_le_mul _ (hb z hz) _ (hb z' hz')
    have h2 : dist ((ε, z) : ℝ × ℝ × ℝ × ℝ) (ε, z') = ‖z - z'‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    rw [h2, Real.dist_eq] at h1
    rw [← mul_sub, abs_mul, abs_of_pos hε]
    calc ε * |Φ (ε, z) - Φ (ε, z')| ≤ ε * (K * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)))
            hε.le
      _ = ε * K * ‖z - z'‖ := by ring
      _ ≤ q0 * ‖z - z'‖ := mul_le_mul_of_nonneg_right hε3 (norm_nonneg _)
  have hl1 := hlip F K1 (by rw [hKdef]; linarith [K2.coe_nonneg, K3.coe_nonneg]) hK1
  have hl2 := hlip G K2 (by rw [hKdef]; linarith [K1.coe_nonneg, K3.coe_nonneg]) hK2
  have hl3 := hlip H K3 (by rw [hKdef]; linarith [K1.coe_nonneg, K2.coe_nonneg]) hK3
  have hkδ : 0 < k * δ := mul_pos hk hδ
  obtain ⟨x, y, v, hxc, hyc, hvc, hx, hy, hv0, hv1, tx, ty, tv, dx, dy, dv⟩ :=
    stablePath_exists (lam := c * A) (mu := B * (c + k)) (m := k * δ / 2) (by positivity)
      (by positivity) (by positivity) a
      (f := fun z => ε * F (ε, z)) (g := fun z => -(B * k / 4) * z.1 + ε * G (ε, z))
      (h := fun z => k * δ + ε * H (ε, z))
      (continuous_const.mul (hFs.continuous.comp (by fun_prop)))
      ((continuous_const.mul continuous_fst).add
        (continuous_const.mul (hGs.continuous.comp (by fun_prop))))
      (continuous_const.add (continuous_const.mul (hHs.continuous.comp (by fun_prop))))
      (by simp [F]) (by simp [G])
      (fun z z' hz _ hz' _ => (hl1 z z' hz hz').trans
        (mul_le_mul_of_nonneg_right hq1 (norm_nonneg _)))
      (fun z z' hz _ hz' _ => by
        have h1 := (hl2 z z' hz hz').trans (mul_le_mul_of_nonneg_right hq2 (norm_nonneg _))
        have h2 : |z.1 - z'.1| ≤ ‖z - z'‖ := norm_fst_le (z - z')
        have h3 : |-(B * k / 4) * z.1 - -(B * k / 4) * z'.1| ≤ B * (c + k) / 4 * ‖z - z'‖ := by
          rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity)]
          exact mul_le_mul (by nlinarith) h2 (abs_nonneg _) (by positivity)
        have h4 := abs_add_le (-(B * k / 4) * z.1 - -(B * k / 4) * z'.1)
          (ε * G (ε, z) - ε * G (ε, z'))
        rw [show -(B * k / 4) * z.1 + ε * G (ε, z) - (-(B * k / 4) * z'.1 + ε * G (ε, z')) =
          -(B * k / 4) * z.1 - -(B * k / 4) * z'.1 + (ε * G (ε, z) - ε * G (ε, z')) by ring]
        linarith)
      (fun z z' hz _ hz' _ => by
        rw [add_sub_add_left_eq_sub]
        refine (hl3 z z' hz hz').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        linarith)
      (fun z hz _ => by
        have h1 := hl3 z 0 hz (by simp)
        have h2 : H (ε, 0) = 0 := by simp [H]
        rw [h2, mul_zero, sub_zero, sub_zero] at h1
        have h3 : q0 * ‖z‖ ≤ q0 * 1 := mul_le_mul_of_nonneg_left hz hq0p.le
        have h4 := neg_le_of_abs_le (h1.trans h3)
        linarith)
  have hε21 : ε ^ 2 < 1 := by nlinarith
  refine ⟨fun t => A + ε * x t, fun t => B + 4 * ε * y t, fun t => ε ^ 2 * v t,
    by fun_prop, by fun_prop, by fun_prop, fun t => ?_, fun t => ?_,
    fun t => mul_pos (by positivity) (hv0 t), fun t => ?_, ?_, ?_, ?_, fun t _ => ?_,
    fun t _ => ?_, fun t ht => ?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith [hx t]
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
    nlinarith [hy t]
  · nlinarith [hv1 t, hv0 t]
  · simpa using (tx.const_mul ε).const_add A
  · simpa using (ty.const_mul (4 * ε)).const_add B
  · simpa using tv.const_mul (ε ^ 2)
  · refine (((dx t).const_mul ε).const_add A).congr_deriv ?_
    simp only [F, hδdef]
    rw [← hAr]
    ring
  · refine (((dy t).const_mul (4 * ε)).const_add B).congr_deriv ?_
    have hrs : rs = c * B - k * (D + A - B) := by linarith
    simp only [G, hδdef]
    rw [hrs]
    ring
  · refine ((dv t ht).const_mul (ε ^ 2)).congr_deriv ?_
    simp only [H, hδdef]
    ring

/-! ### Existence for `L > L*` -/

/-- The rest point `A = L − αg_a`, `B = L* − αg*_∞`, where
`g*_∞ = g_a* − (Δ − 1)(L − L*)/(ασ)` is the foreign growth rate of the Feenstra (1996) theorem:
both are positive, they solve the reduced system at `u = 0`, and the odds of the home final good's
market share grow there at a positive rate. -/
theorem noSpillover_restPoint {σ η α ρ L Ls : ℝ} (hσ : 1 < σ) (hη : 1 < η) (hα : 0 < α)
    (hρ : 0 < ρ) (hLs : 0 < Ls) (hL : Ls < L) :
    let A := L - α * spilloverGrowthRate σ α ρ L
    let B := Ls - α * (spilloverGrowthRate σ α ρ Ls -
      (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)))
    0 < A ∧ 0 < B ∧ 0 < noSpilloverOddsGrowth σ η α L Ls A B ∧
      σ / (α * (σ - 1)) * A = ρ + L / α ∧
      σ / (α * (σ - 1)) * B = ρ + Ls / α + noSpilloverOddsGrowth σ η α L Ls A B := by
  intro A B
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have hη1 : 0 < η - 1 := by linarith
  have hden : 0 < η * σ - (η - 1) := by nlinarith
  have hΔ : feenstra1996Delta η σ = η * σ / (η * σ - (η - 1)) := by
    have : η ≠ 0 := by linarith
    unfold feenstra1996Delta
    rw [show 1 - (η - 1) / (η * σ) = (η * σ - (η - 1)) / (η * σ) by field_simp, inv_div]
  have hz : noSpilloverOddsGrowth σ η α L Ls A B =
      (η - 1) * (L - Ls) / (α * (σ - 1) * (η * σ - (η - 1))) := by
    simp only [A, B]
    rw [hΔ]
    unfold noSpilloverOddsGrowth spilloverGrowthRate
    field_simp
    ring
  have hz0 : 0 < noSpilloverOddsGrowth σ η α L Ls A B := by
    have : 0 < L - Ls := by linarith
    rw [hz]
    positivity
  have h1 : σ / (α * (σ - 1)) * A = ρ + L / α := by
    simp only [A]
    unfold spilloverGrowthRate
    field_simp
    ring
  have h2 : σ / (α * (σ - 1)) * B = ρ + Ls / α + noSpilloverOddsGrowth σ η α L Ls A B := by
    have hΔ1 : feenstra1996Delta η σ - 1 = (η - 1) / (η * σ - (η - 1)) := by
      rw [hΔ, div_sub_one hden.ne', sub_sub_cancel]
    rw [hz]
    simp only [B]
    rw [hΔ1]
    unfold spilloverGrowthRate
    generalize η * σ - (η - 1) = d at hden
    field_simp
    ring
  have hc : 0 < σ / (α * (σ - 1)) := by positivity
  have hL0 : 0 < L := by linarith
  refine ⟨pos_of_mul_pos_right (h1 ▸ by positivity) hc.le,
    pos_of_mul_pos_right (h2 ▸ by positivity) hc.le, hz0, h1, h2⟩

/-- **The equilibrium of the Feenstra (1996) theorem exists**, pp. 354–357. For all `σ > 1`,
`η > 1`, `α > 0`, `ρ > 0`, `L > L* > 0`, any constant expenditures `E₀, E₀* > 0` and any initial
date `a`, there is an equilibrium without knowledge spillovers, with interest rate `ρ`, for which
all the asymptotic hypotheses of `feenstra1996_solved` and `problem_10_5_a_solved` hold:
`X̂ − X̂* → 0`, `g → g_a`, `ṡ/s → 0` for the home share of world spending and `αġ/(L − αg) → 0`.
It can be chosen with production labour within any `tol > 0` of its limits at every date. -/
theorem noSpilloverEquilibrium_exists {σ η α ρ L Ls E0 Es0 tol : ℝ} (a : ℝ) (hσ : 1 < σ)
    (hη : 1 < η) (hα : 0 < α) (hρ : 0 < ρ) (hLs : 0 < Ls) (hL : Ls < L) (hE : 0 < E0)
    (hEs : 0 < Es0) (htol : 0 < tol) :
    ∃ w ws N Ns X Xs : ℝ → ℝ,
      NoSpilloverEquilibrium σ η α ρ L Ls a (fun τ => ρ * τ) w ws N Ns X Xs
        (fun _ => E0) (fun _ => Es0) ∧
      Tendsto (fun t => logDeriv X t - logDeriv Xs t) atTop (𝓝 0) ∧
      Tendsto (logDeriv N) atTop (𝓝 (spilloverGrowthRate σ α ρ L)) ∧
      Tendsto (logDeriv fun s => problem105Share σ α L (w s) (logDeriv N s) E0 Es0) atTop (𝓝 0) ∧
      Tendsto (fun t => α * deriv (logDeriv N) t / (L - α * logDeriv N t)) atTop (𝓝 0) ∧
      (∀ s, a < s → |X s - (L - α * spilloverGrowthRate σ α ρ L)| ≤ tol) ∧
      ∀ s, a < s → |Xs s - (Ls - α * (spilloverGrowthRate σ α ρ Ls -
        (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))))| ≤ tol := by
  obtain ⟨hA, hB, hz, h1, h2⟩ := noSpillover_restPoint hσ hη hα hρ hLs hL
  set A := L - α * spilloverGrowthRate σ α ρ L with hAdef
  set B := Ls - α * (spilloverGrowthRate σ α ρ Ls -
    (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))) with hBdef
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have hk : 0 < (η - 1) / α := div_pos (by linarith) hα
  have hc : 0 < σ / (α * (σ - 1)) := by positivity
  have hδ : 0 < (L - Ls) * (2 - σ) / (σ - 1) + A - B := pos_of_mul_pos_right hz hk.le
  set m := min A B / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hA hB)
  have hmA : 2 * m ≤ A := by rw [hm]; linarith [min_le_left A B]
  have hmB : 2 * m ≤ B := by rw [hm]; linarith [min_le_right A B]
  obtain ⟨X, Xs, u, hXc, hXsc, huc, bX, bXs, hu, hu1, tX, tXs, tu, dX, dXs, du⟩ :=
    noSpillover_reduced_exists (tol := min tol m) a hc hk hA hB hδ h1 h2 (lt_min htol hm0)
  have hX : ∀ t, m ≤ X t := fun t => by
    linarith [(abs_le.1 ((bX t).trans (min_le_right _ _))).1]
  have hXs : ∀ t, m ≤ Xs t := fun t => by
    linarith [(abs_le.1 ((bXs t).trans (min_le_right _ _))).1]
  obtain ⟨w, ws, N, Ns, h⟩ := noSpilloverEquilibrium_of_reduced hσ hη hα hE hEs hm0 hXc hXsc huc
    hX hXs hu hu1 dX dXs du
  have hR : ∀ t, HasDerivAt (fun τ => ρ * τ) ρ t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul ρ
  have hRd : ∀ s, a < s → DifferentiableAt ℝ (fun τ => ρ * τ) s := fun s _ =>
    (hR s).differentiableAt
  -- the odds growth and the growth rates of production labour converge
  have tz : Tendsto (fun t => noSpilloverOddsGrowth σ η α L Ls (X t) (Xs t)) atTop
      (𝓝 (noSpilloverOddsGrowth σ η α L Ls A B)) :=
    ((tX.const_add _).sub tXs).const_mul _
  have tXh : Tendsto (logDeriv X) atTop (𝓝 0) := by
    have h3 := ((tX.const_mul (σ / (α * (σ - 1)))).sub_const (ρ + L / α)).add (tu.mul tz)
    rw [h1, sub_self, zero_mul, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [logDeriv_apply, (dX t ht).deriv, mul_div_cancel_left₀ _ (hm0.trans_le (hX t)).ne']
    rfl
  have tXsh : Tendsto (logDeriv Xs) atTop (𝓝 0) := by
    have h3 := ((tXs.const_mul (σ / (α * (σ - 1)))).sub_const (ρ + Ls / α)).sub
      ((tu.const_sub 1).mul tz)
    rw [h2, sub_zero, one_mul, add_sub_cancel_left, sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [logDeriv_apply, (dXs t ht).deriv, mul_div_cancel_left₀ _ (hm0.trans_le (hXs t)).ne']
    rfl
  have hg : ∀ t, a < t → logDeriv N t = (L - X t) / α := fun t ht => by
    rw [(noSpillover_growthRates_solved h ht (hRd t ht)).1]
    field_simp
    ring
  have tg : Tendsto (logDeriv N) atTop (𝓝 (spilloverGrowthRate σ α ρ L)) := by
    have h3 := (tX.const_sub L).div_const α
    rw [hAdef, sub_sub_cancel, mul_div_cancel_left₀ _ hα.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht using (hg t ht).symm
  have tq : Tendsto (fun t => α * deriv (logDeriv N) t / (L - α * logDeriv N t)) atTop
      (𝓝 0) := by
    have h3 := tXh.neg
    rw [neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht
    have hev : logDeriv N =ᶠ[𝓝 t] fun s => (L - X s) / α := by
      filter_upwards [lt_mem_nhds ht] with s hs using hg s hs
    rw [← (noSpillover_growthRates_solved h ht (hRd t ht)).1, hev.deriv_eq,
      (((dX t ht).const_sub L).div_const α).deriv, logDeriv_apply, (dX t ht).deriv]
    field_simp
  refine ⟨w, ws, N, Ns, X, Xs, h, by simpa using tXh.sub tXsh, tg, ?_, tq,
    fun s _ => (bX s).trans (min_le_left _ _), fun s _ => (bXs s).trans (min_le_left _ _)⟩
  -- `ṡ/s = ŵ − αġ/(L − αg)`, and `ŵ = ρ + L/α − σX/(α(σ − 1)) → 0`
  have tw : Tendsto (logDeriv w) atTop (𝓝 0) := by
    have h3 := (tX.const_mul (σ / (α * (σ - 1)))).const_sub (ρ + L / α)
    rw [h1, sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [logDeriv_apply, (h.hasDerivAt ht (hR t)).2.1.deriv,
      mul_div_cancel_left₀ _ (h.home.wage_pos t ht).ne']
    field_simp
    ring
  have h3 := tw.sub tq
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop a] with t ht
  rw [(problem_10_5_share_hasDerivAt_solved h hRd ht).2.2.1, (hR t).deriv, sub_self, sub_zero]

/-- The equilibrium with innovation in both countries, `Ṅ > 0` and `Ṅ* > 0` at every date, as in the
book: it exists if the two limiting growth rates are positive, `L/α > (σ − 1)ρ` and
`g_a* > (Δ − 1)(L − L*)/(ασ)`. Production labour is then below the labour force everywhere. -/
theorem noSpilloverEquilibrium_exists_innovating {σ η α ρ L Ls E0 Es0 : ℝ} (a : ℝ) (hσ : 1 < σ)
    (hη : 1 < η) (hα : 0 < α) (hρ : 0 < ρ) (hLs : 0 < Ls) (hL : Ls < L) (hE : 0 < E0)
    (hEs : 0 < Es0) (hg : 0 < spilloverGrowthRate σ α ρ L)
    (hgs : 0 < spilloverGrowthRate σ α ρ Ls -
      (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))) :
    ∃ w ws N Ns X Xs : ℝ → ℝ,
      NoSpilloverEquilibrium σ η α ρ L Ls a (fun τ => ρ * τ) w ws N Ns X Xs
        (fun _ => E0) (fun _ => Es0) ∧
      Tendsto (fun t => logDeriv X t - logDeriv Xs t) atTop (𝓝 0) ∧
      Tendsto (logDeriv N) atTop (𝓝 (spilloverGrowthRate σ α ρ L)) ∧
      ∀ s, a < s → X s < L ∧ Xs s < Ls ∧ 0 < deriv N s ∧ 0 < deriv Ns s := by
  set g := spilloverGrowthRate σ α ρ L
  set gs := spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))
  have hmin : 0 < min g gs := lt_min hg hgs
  obtain ⟨w, ws, N, Ns, X, Xs, h, h1, h2, -, -, h3, h4⟩ :=
    noSpilloverEquilibrium_exists (tol := α * min g gs / 2) a hσ hη hα hρ hLs hL hE hEs
      (by positivity)
  refine ⟨w, ws, N, Ns, X, Xs, h, h1, h2, fun s hs => ?_⟩
  have hR : HasDerivAt (fun τ => ρ * τ) ρ s := by
    simpa using (hasDerivAt_id' s).const_mul ρ
  have hX : X s < L := by
    have e1 := (abs_le.1 (h3 s hs)).2
    have e2 : α * min g gs ≤ α * g := mul_le_mul_of_nonneg_left (min_le_left _ _) hα.le
    have e3 := mul_pos hα hmin
    linarith
  have hXs : Xs s < Ls := by
    have e1 := (abs_le.1 (h4 s hs)).2
    have e2 : α * min g gs ≤ α * gs := mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le
    have e3 := mul_pos hα hmin
    linarith
  refine ⟨hX, hXs, ?_, ?_⟩
  · rw [(h.hasDerivAt hs hR).1.deriv]
    exact mul_pos (h.home.variety_pos s hs) (div_pos (by linarith) hα)
  · rw [(h.symm.hasDerivAt hs hR).1.deriv]
    exact mul_pos (h.foreign.variety_pos s hs) (div_pos (by linarith) hα)

/-- **Feenstra (1996) theorem**, pp. 356–357, with existence. For all `σ > 1`, `η > 1`, `α > 0`,
`ρ > 0`, `L > L* > 0` and `E₀, E₀* > 0` there is an equilibrium without knowledge spillovers along
which (a) `g → g_a`; (b) `g − g* → Δ(L − L*)/(ασ)` and `g* → g_a* − (Δ − 1)(L − L*)/(ασ) < g_a*`;
(c) `ŵ − ŵ* → Δ(1 − 1/η)(L − L*)/[ασ(σ − 1)] > 0` and
`p̂_y − p̂_y* → −Δ(L − L*)/[ασ η(σ − 1)] < 0`. The limits are those of `feenstra1996_solved`,
applied to the equilibrium of `noSpilloverEquilibrium_exists`. -/
theorem feenstra1996_exists {σ η α ρ L Ls E0 Es0 : ℝ} (a : ℝ) (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hρ : 0 < ρ) (hLs : 0 < Ls) (hL : Ls < L) (hE : 0 < E0) (hEs : 0 < Es0) :
    ∃ w ws N Ns X Xs : ℝ → ℝ,
      NoSpilloverEquilibrium σ η α ρ L Ls a (fun τ => ρ * τ) w ws N Ns X Xs
        (fun _ => E0) (fun _ => Es0) ∧
      Tendsto (logDeriv N) atTop (𝓝 (spilloverGrowthRate σ α ρ L)) ∧
      Tendsto (fun t => logDeriv N t - logDeriv Ns t) atTop
        (𝓝 (feenstra1996Delta η σ * ((L - Ls) / (α * σ)))) ∧
      Tendsto (logDeriv Ns) atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
        (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)))) ∧
      spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)) <
        spilloverGrowthRate σ α ρ Ls ∧
      Tendsto (fun t => logDeriv w t - logDeriv ws t) atTop
        (𝓝 (feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) / (σ - 1))) ∧
      0 < feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) / (σ - 1) ∧
      Tendsto (fun t => logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) t -
          logDeriv (fun s => noSpilloverFinalPrice σ (ws s) (Ns s)) t) atTop
        (𝓝 (-(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)))) ∧
      -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)) < 0 := by
  obtain ⟨w, ws, N, Ns, X, Xs, h, h1, h2, -⟩ :=
    noSpilloverEquilibrium_exists a hσ hη hα hρ hLs hL hE hEs one_pos
  exact ⟨w, ws, N, Ns, X, Xs, h, h2,
    feenstra1996_solved h hL (fun s _ => by fun_prop) h1 h2⟩

/-- An instance with numbers: `σ = η = 2`, `α = ρ = 1`, `L = 5`, `L* = 4`, `E = E* = 1`. There is an
equilibrium on `t > 0` in which both countries innovate at every date, and along it `g → 2`,
`g* → 4/3` (the autarky rates are `2` and `3/2`), `ŵ − ŵ* → 1/3` and `p̂_y − p̂_y* → −1/3`. -/
theorem feenstra1996_exists_instance :
    ∃ w ws N Ns X Xs : ℝ → ℝ,
      NoSpilloverEquilibrium 2 2 1 1 5 4 0 (fun τ => 1 * τ) w ws N Ns X Xs
        (fun _ => 1) (fun _ => 1) ∧
      (∀ s, 0 < s → 0 < deriv N s ∧ 0 < deriv Ns s) ∧
      Tendsto (logDeriv N) atTop (𝓝 2) ∧ Tendsto (logDeriv Ns) atTop (𝓝 (4 / 3)) ∧
      Tendsto (fun t => logDeriv w t - logDeriv ws t) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun t => logDeriv (fun s => noSpilloverFinalPrice 2 (w s) (N s)) t -
        logDeriv (fun s => noSpilloverFinalPrice 2 (ws s) (Ns s)) t) atTop (𝓝 (-(1 / 3))) := by
  have e1 : spilloverGrowthRate 2 1 1 5 = 2 := by unfold spilloverGrowthRate; norm_num
  have e2 : spilloverGrowthRate 2 1 1 4 = 3 / 2 := by unfold spilloverGrowthRate; norm_num
  have e3 : feenstra1996Delta 2 2 = 4 / 3 := by unfold feenstra1996Delta; norm_num
  obtain ⟨w, ws, N, Ns, X, Xs, h, h1, h2, h3⟩ :=
    noSpilloverEquilibrium_exists_innovating (σ := 2) (η := 2) (α := 1) (ρ := 1) (L := 5)
      (Ls := 4) (E0 := 1) (Es0 := 1) 0 one_lt_two one_lt_two one_pos one_pos (by norm_num)
      (by norm_num) one_pos one_pos (by rw [e1]; norm_num) (by rw [e2, e3]; norm_num)
  obtain ⟨-, c2, -, c4, -, c6, -⟩ :=
    feenstra1996_solved h (by norm_num) (fun s _ => by fun_prop) h1 h2
  rw [e1] at h2
  rw [e2, e3] at c2
  rw [e3] at c4 c6
  refine ⟨w, ws, N, Ns, X, Xs, h, fun s hs => (h3 s hs).2.2, h2, ?_, ?_, ?_⟩
  · convert c2 using 2; norm_num
  · convert c4 using 2; norm_num
  · convert c6 using 2; norm_num

end Feenstra.TradeEndogenousGrowth
