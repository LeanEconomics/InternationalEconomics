/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.KnowledgeSpillovers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Trade without knowledge spillovers: Feenstra (1996)

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 354–358, (10.33)–(10.40), the
Feenstra (1996) theorem and footnote 18.

Growth rates are log-derivatives: `ŵ = ẇ/w`, `g = Ṅ/N`, `X̂ = Ẋ/X`, and `Ṙ` is the nominal
interest rate.

* `equation_10_35`: the arbitrage condition (10.33) with full employment `X = L − αg` gives
  `g = L/(ασ) − ((σ−1)/σ)(Ṙ − ŵ)`; `equation_10_36` is the home-minus-foreign difference.
* `noSpillover_hasDerivAt_rpow_mul`: the log-derivative of `c u^a v^b` is `a û + b v̂`. From it,
  `noSpillover_finalPrice_hasDerivAt` (`p_y = wσ/[(σ−1)N^{1/(σ−1)}]` grows at `ŵ − g/(σ−1)`)
  and `noSpillover_output_hasDerivAt` (`y = N^{1/(σ−1)}X` grows at `g/(σ−1) + X̂`).
  `equation_10_37` and `equation_10_38` are the resulting differences.
* `noSpillover_priceRatio_of_demand`: the CES demands (10.30) give `p_y/p_y* = (y/y*)^{−1/η}`;
  `noSpillover_priceRatio_logDeriv`: then `p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)`.
* `feenstra1996_no_steadyState`: constant wages in both countries are inconsistent with
  (10.36)–(10.38) when `L > L*` (p. 355).
* `feenstra1996Delta` is `Δ` of (10.40); `equation_10_40`: `Δ > 1` for `η > 1`, `σ > 1`.
* `equation_10_39`: (10.36)–(10.38) imply
  `g − g* = Δ(L − L*)/(ασ) − Δ((σ−1)/(ησ))(X̂ − X̂*)`.
* `feenstra1996`: **Feenstra (1996) theorem** (a)–(c), as a conditional limit theorem with the
  book's two unstated asymptotic hypotheses made explicit: `X̂ − X̂* → 0` (the book "presumes"
  it) and (a) `g → g_a` (deferred by the book to Problem 10.5; derived there in
  `feenstra1996_of_problem_10_5` from explicit hypotheses on `ṡ/s` and `ġ`). Then
  (b) `g* → g_a* − (Δ−1)(L−L*)/(ασ) < g_a*`, and (c) `ŵ − ŵ* → Δ(1 − 1/η)(L−L*)/[ασ(σ−1)] > 0`,
  `p̂_y − p̂_y* → −Δ(L−L*)/[ασ η(σ−1)] < 0`.
* `feenstra1996_instance`: constant paths satisfying every hypothesis (non-vacuity);
  `feenstra1996_without_hypothesis_false`: without `X̂ − X̂* → 0` conclusion (b) fails.
* `noSpillover_priceIndex_hasDerivAt`: the CES price index (10.31) grows at the
  expenditure-share-weighted average of `p̂_y` and `p̂_y*`;
  `feenstra1996_priceIndex_tendsto` and `feenstra1996_footnote18`: footnote 18 / p. 357 made
  precise at the level of asymptotic growth rates, with `w* = 1`. The foreign price index under
  trade eventually grows faster than in autarky iff `η > σ + 1`. This is the reverse of the
  printed direction (see the notes: correction 3).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Filter Topology

/-- Feenstra, (10.40), p. 356: `Δ = [1 − (η−1)/(ησ)]⁻¹`. -/
noncomputable def feenstra1996Delta (η σ : ℝ) : ℝ := (1 - (η - 1) / (η * σ))⁻¹

/-- Feenstra, p. 355: the price of the final good, `p_y = wσ/[(σ−1)N^{1/(σ−1)}]`, its marginal
cost when inputs sell at `wσ/(σ−1)`. -/
noncomputable def noSpilloverFinalPrice (σ w N : ℝ) : ℝ := w * σ / ((σ - 1) * N ^ (1 / (σ - 1)))

/-- Feenstra, (10.35), p. 355: the arbitrage condition (10.33),
`(1/(σ−1))(X/α) + ŵ − g = Ṙ`, with full employment `X = L − αg`, gives
`g = L/(ασ) − ((σ−1)/σ)(Ṙ − ŵ)`. -/
theorem equation_10_35 {σ α L X g Rd wh : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hfe : X = L - α * g)
    (harb : (1 / (σ - 1)) * (X / α) + wh - g = Rd) :
    g = L / (α * σ) - ((σ - 1) / σ) * (Rd - wh) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  rw [hfe] at harb
  field_simp at harb ⊢
  linarith

/-- Feenstra, (10.36), p. 355: the difference of the two growth rates (10.35),
`g − g* = (L − L*)/(ασ) + ((σ−1)/σ)(ŵ − ŵ*)`. -/
theorem equation_10_36 {σ α L Ls g gs Rd wh whs : ℝ}
    (hg : g = L / (α * σ) - ((σ - 1) / σ) * (Rd - wh))
    (hgs : gs = Ls / (α * σ) - ((σ - 1) / σ) * (Rd - whs)) :
    g - gs = (L - Ls) / (α * σ) + ((σ - 1) / σ) * (wh - whs) := by
  rw [hg, hgs]; ring

/-- The log-derivative of `c u^a v^b`: if `u, v > 0` are differentiable at `t`, then
`d/dt [c u^a v^b] = c u^a v^b (a u̇/u + b v̇/v)`. -/
theorem noSpillover_hasDerivAt_rpow_mul {u v : ℝ → ℝ} {u' v' c a b t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : 0 < u t) (hv0 : 0 < v t) :
    HasDerivAt (fun s => c * (u s ^ a * v s ^ b))
      (c * (u t ^ a * v t ^ b) * (a * (u' / u t) + b * (v' / v t))) t := by
  have h := ((hu.rpow_const (p := a) (Or.inl hu0.ne')).mul
    (hv.rpow_const (p := b) (Or.inl hv0.ne'))).const_mul c
  refine h.congr_deriv ?_
  rw [rpow_sub_one hu0.ne', rpow_sub_one hv0.ne']
  field_simp

/-- Feenstra, p. 355: along differentiable paths `w(t), N(t) > 0`, the final-good price
`p_y = wσ/[(σ−1)N^{1/(σ−1)}]` grows at `ŵ − g/(σ−1)`. -/
theorem noSpillover_finalPrice_hasDerivAt {σ : ℝ} {w N : ℝ → ℝ} {w' N' t : ℝ} (hσ : 1 < σ)
    (hw : HasDerivAt w w' t) (hN : HasDerivAt N N' t) (hw0 : 0 < w t) (hN0 : 0 < N t) :
    HasDerivAt (fun s => noSpilloverFinalPrice σ (w s) (N s))
      (noSpilloverFinalPrice σ (w t) (N t) * (w' / w t - (N' / N t) / (σ - 1))) t := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hform : ∀ s, 0 < N s → noSpilloverFinalPrice σ (w s) (N s) =
      σ / (σ - 1) * (w s ^ (1 : ℝ) * N s ^ (-(1 / (σ - 1)))) := by
    intro s hs
    rw [noSpilloverFinalPrice, rpow_one, rpow_neg hs.le]
    field_simp
  have h := noSpillover_hasDerivAt_rpow_mul (c := σ / (σ - 1)) (a := 1) (b := -(1 / (σ - 1)))
    hw hN hw0 hN0
  have hev : (fun s => noSpilloverFinalPrice σ (w s) (N s)) =ᶠ[𝓝 t]
      (fun s => σ / (σ - 1) * (w s ^ (1 : ℝ) * N s ^ (-(1 / (σ - 1))))) := by
    filter_upwards [hN.continuousAt.eventually (lt_mem_nhds hN0)] with s hs
    exact hform s hs
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← hform t hN0]
  ring

/-- Feenstra, p. 356: along differentiable paths `N(t), X(t) > 0`, final output
`y = N^{1/(σ−1)}X` grows at `g/(σ−1) + X̂`. -/
theorem noSpillover_output_hasDerivAt {σ : ℝ} {N X : ℝ → ℝ} {N' X' t : ℝ}
    (hN : HasDerivAt N N' t) (hX : HasDerivAt X X' t) (hN0 : 0 < N t) (hX0 : 0 < X t) :
    HasDerivAt (fun s => N s ^ (1 / (σ - 1)) * X s)
      (N t ^ (1 / (σ - 1)) * X t * ((N' / N t) / (σ - 1) + X' / X t)) t := by
  have h := noSpillover_hasDerivAt_rpow_mul (c := 1) (a := 1 / (σ - 1)) (b := 1) hN hX hN0 hX0
  simp only [one_mul, rpow_one] at h
  refine h.congr_deriv ?_
  ring

/-- Feenstra, (10.37), p. 355: with `p̂_y = ŵ − g/(σ−1)` at home and abroad,
`p̂_y − p̂_y* = (ŵ − ŵ*) − (g − g*)/(σ−1)`. -/
theorem equation_10_37 {σ g gs wh whs ph phs : ℝ} (hp : ph = wh - g / (σ - 1))
    (hps : phs = whs - gs / (σ - 1)) :
    ph - phs = (wh - whs) - (g - gs) / (σ - 1) := by
  rw [hp, hps]; ring

/-- Feenstra, p. 356: the CES demands (10.30) for the two final goods imply
`p_y/p_y* = (y/y*)^{−1/η}`. -/
theorem noSpillover_priceRatio_of_demand {η py pys E : ℝ} (hη : 0 < η) (hpy : 0 < py)
    (hpys : 0 < pys) :
    py / pys = (spilloverDemand η py pys E py / spilloverDemand η py pys E pys) ^ (-(1 / η)) ∨
      E = 0 := by
  rcases eq_or_ne E 0 with hE | hE
  · exact Or.inr hE
  left
  have hP := spilloverPriceIndex_pos (η := η) hpy hpys
  set P := spilloverPriceIndex η py pys
  have hratio : spilloverDemand η py pys E py / spilloverDemand η py pys E pys =
      (py / pys) ^ (-η) := by
    unfold spilloverDemand
    rw [mul_div_mul_right _ _ (div_ne_zero hE hP.ne'),
      ← div_rpow (div_pos hpy hP).le (div_pos hpys hP).le, div_div_div_cancel_right₀ hP.ne']
  rw [hratio, ← rpow_mul (div_pos hpy hpys).le, show -η * -(1 / η) = 1 by field_simp, rpow_one]

/-- Feenstra, p. 356: if `p_y/p_y* = (y/y*)^{−1/η}` along positive differentiable paths, then
`p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)`. -/
theorem noSpillover_priceRatio_logDeriv {η : ℝ} {py pys y ys : ℝ → ℝ} {py' pys' y' ys' t : ℝ}
    (hpy : HasDerivAt py py' t) (hpys : HasDerivAt pys pys' t) (hy : HasDerivAt y y' t)
    (hys : HasDerivAt ys ys' t) (hpy0 : ∀ s, 0 < py s) (hpys0 : ∀ s, 0 < pys s)
    (hy0 : ∀ s, 0 < y s) (hys0 : ∀ s, 0 < ys s)
    (hrel : ∀ s, py s / pys s = (y s / ys s) ^ (-(1 / η))) :
    py' / py t - pys' / pys t = -(1 / η) * (y' / y t - ys' / ys t) := by
  have hlog : (fun s => Real.log (py s) - Real.log (pys s)) =
      (fun s => -(1 / η) * (Real.log (y s) - Real.log (ys s))) := by
    funext s
    rw [← Real.log_div (hpy0 s).ne' (hpys0 s).ne', hrel s,
      Real.log_rpow (div_pos (hy0 s) (hys0 s)), Real.log_div (hy0 s).ne' (hys0 s).ne']
  have h1 : HasDerivAt (fun s => Real.log (py s) - Real.log (pys s))
      (py' / py t - pys' / pys t) t := (hpy.log (hpy0 t).ne').sub (hpys.log (hpys0 t).ne')
  have h2 : HasDerivAt (fun s => -(1 / η) * (Real.log (y s) - Real.log (ys s)))
      (-(1 / η) * (y' / y t - ys' / ys t)) t :=
    ((hy.log (hy0 t).ne').sub (hys.log (hys0 t).ne')).const_mul (-(1 / η))
  rw [hlog] at h1
  exact h1.unique h2

/-- Feenstra, (10.38), p. 356: combining `p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)` with
`ŷ = g/(σ−1) + X̂` (and the same abroad) gives
`p̂_y − p̂_y* = −(1/η)[(g − g*)/(σ−1) + X̂ − X̂*]`. -/
theorem equation_10_38 {σ η g gs ph phs yh yhs Xh Xhs : ℝ}
    (hrel : ph - phs = -(1 / η) * (yh - yhs)) (hy : yh = g / (σ - 1) + Xh)
    (hys : yhs = gs / (σ - 1) + Xhs) :
    ph - phs = -(1 / η) * ((g - gs) / (σ - 1) + (Xh - Xhs)) := by
  rw [hrel, hy, hys]; ring

/-- Feenstra, (10.40), p. 356: `1 − (η−1)/(ησ) ∈ (0, 1)` for `η > 1`, `σ > 1`. -/
lemma feenstra1996_denom_mem {η σ : ℝ} (hη : 1 < η) (hσ : 1 < σ) :
    0 < 1 - (η - 1) / (η * σ) ∧ 1 - (η - 1) / (η * σ) < 1 := by
  have hησ : 0 < η * σ := by positivity
  constructor
  · rw [sub_pos, div_lt_one hησ]; nlinarith
  · have : 0 < (η - 1) / (η * σ) := div_pos (by linarith) hησ
    linarith

/-- Feenstra, (10.40), p. 356: `Δ > 1` for `η > 1` and `σ > 1`. -/
theorem equation_10_40 {η σ : ℝ} (hη : 1 < η) (hσ : 1 < σ) : 1 < feenstra1996Delta η σ := by
  obtain ⟨h0, h1⟩ := feenstra1996_denom_mem hη hσ
  exact one_lt_inv_iff₀.2 ⟨h0, h1⟩

/-- Feenstra, (10.39), p. 356: (10.36)–(10.38) imply the fundamental relation
`g − g* = Δ(L − L*)/(ασ) − Δ((σ−1)/(ησ))(X̂ − X̂*)`. Here `d = g − g*`, `ω = ŵ − ŵ*`,
`pd = p̂_y − p̂_y*`, `ξ = X̂ − X̂*`. -/
theorem equation_10_39 {σ η α L Ls d ω pd ξ : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (h36 : d = (L - Ls) / (α * σ) + ((σ - 1) / σ) * ω) (h37 : pd = ω - d / (σ - 1))
    (h38 : pd = -(1 / η) * (d / (σ - 1) + ξ)) :
    d = feenstra1996Delta η σ * ((L - Ls) / (α * σ)) -
      feenstra1996Delta η σ * ((σ - 1) / (η * σ)) * ξ := by
  obtain ⟨h0, -⟩ := feenstra1996_denom_mem hη hσ
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  have hη0 : η ≠ 0 := by linarith
  have hω : ω = d / (σ - 1) - (1 / η) * (d / (σ - 1) + ξ) := by linarith
  have key : d * (1 - (η - 1) / (η * σ)) = (L - Ls) / (α * σ) - ((σ - 1) / (η * σ)) * ξ := by
    have e : ((σ - 1) / σ) * (d / (σ - 1) - (1 / η) * (d / (σ - 1) + ξ)) =
        d * ((η - 1) / (η * σ)) - ((σ - 1) / (η * σ)) * ξ := by
      field_simp; ring
    have h36' : d = (L - Ls) / (α * σ) + (d * ((η - 1) / (η * σ)) - ((σ - 1) / (η * σ)) * ξ) := by
      rw [← e, ← hω]; exact h36
    linear_combination h36'
  unfold feenstra1996Delta
  have e2 : (1 - (η - 1) / (η * σ))⁻¹ * ((L - Ls) / (α * σ)) -
      (1 - (η - 1) / (η * σ))⁻¹ * ((σ - 1) / (η * σ)) * ξ =
      (1 - (η - 1) / (η * σ))⁻¹ * ((L - Ls) / (α * σ) - ((σ - 1) / (η * σ)) * ξ) := by ring
  rw [e2, ← key, mul_comm d, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

/-- Feenstra, **Feenstra (1996) theorem**, pp. 356–357, with its asymptotic hypotheses made
explicit. Let the home country be larger, `L > L*`, with `η > 1`, `σ > 1`, `α > 0`, and let the
paths `g, g*` (variety growth), `ω = ŵ − ŵ*`, `pd = p̂_y − p̂_y*` and `ξ = X̂ − X̂*` satisfy
(10.36)–(10.38) at every date. Assume `ξ → 0` (the book: "we can safely presume") and
(a) `g → g_a = [L/α − (σ−1)ρ]/σ` (the book defers this to Problem 10.5; see
`feenstra1996_of_problem_10_5`). Then
(b) `g* → g_a* − (Δ−1)(L−L*)/(ασ)`, which is below `g_a* = [L*/α − (σ−1)ρ]/σ`;
(c) `ŵ − ŵ* → Δ(1 − 1/η)(L−L*)/[ασ(σ−1)] > 0` and `p̂_y − p̂_y* → −Δ(L−L*)/[ασ η(σ−1)] < 0`.
The gap `g − g*` tends to `Δ(L−L*)/(ασ)`, the autarky gap magnified by `Δ > 1`. -/
theorem feenstra1996 {σ η α ρ L Ls : ℝ} {g gs ω pd ξ : ℝ → ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hL : Ls < L)
    (h36 : ∀ t, g t - gs t = (L - Ls) / (α * σ) + ((σ - 1) / σ) * ω t)
    (h37 : ∀ t, pd t = ω t - (g t - gs t) / (σ - 1))
    (h38 : ∀ t, pd t = -(1 / η) * ((g t - gs t) / (σ - 1) + ξ t))
    (hξ : Tendsto ξ atTop (𝓝 0)) (ha : Tendsto g atTop (𝓝 (spilloverGrowthRate σ α ρ L))) :
    Tendsto (fun t => g t - gs t) atTop
        (𝓝 (feenstra1996Delta η σ * ((L - Ls) / (α * σ)))) ∧
      Tendsto gs atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
        (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)))) ∧
      spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)) <
        spilloverGrowthRate σ α ρ Ls ∧
      Tendsto ω atTop (𝓝 (feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) /
        (σ - 1))) ∧
      0 < feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) / (σ - 1) ∧
      Tendsto pd atTop (𝓝 (-(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)))) ∧
      -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)) < 0 := by
  set A := (L - Ls) / (α * σ) with hA
  set Δ := feenstra1996Delta η σ with hΔ
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hη0 : 0 < η := by linarith
  have hApos : 0 < A := div_pos (by linarith) (mul_pos hα hσ0)
  have hΔ1 : 1 < Δ := equation_10_40 hη hσ
  have h39 : ∀ t, g t - gs t = Δ * A - Δ * ((σ - 1) / (η * σ)) * ξ t := fun t =>
    equation_10_39 hσ hη (h36 t) (h37 t) (h38 t)
  have hd : Tendsto (fun t => g t - gs t) atTop (𝓝 (Δ * A)) := by
    have : Tendsto (fun t => Δ * A - Δ * ((σ - 1) / (η * σ)) * ξ t) atTop
        (𝓝 (Δ * A - Δ * ((σ - 1) / (η * σ)) * 0)) :=
      tendsto_const_nhds.sub (hξ.const_mul _)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun t => (h39 t).symm
  have hgap : spilloverGrowthRate σ α ρ L - spilloverGrowthRate σ α ρ Ls = A := by
    rw [hA]; unfold spilloverGrowthRate; field_simp; ring
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha.sub hd
    have e : spilloverGrowthRate σ α ρ L - Δ * A = spilloverGrowthRate σ α ρ Ls - (Δ - 1) * A := by
      linarith
    rw [e] at this
    exact this.congr fun t => by ring
  · nlinarith
  · -- `ω = pd + d/(σ−1)` with `pd = −(1/η)(d/(σ−1) + ξ)`
    have hpd : Tendsto pd atTop (𝓝 (-(1 / η) * (Δ * A / (σ - 1) + 0))) := by
      have := ((hd.div_const (σ - 1)).add hξ).const_mul (-(1 / η))
      exact this.congr fun t => (h38 t).symm
    have hω := hpd.add (hd.div_const (σ - 1))
    have e : -(1 / η) * (Δ * A / (σ - 1) + 0) + Δ * A / (σ - 1) =
        Δ * (1 - 1 / η) * A / (σ - 1) := by ring
    rw [e] at hω
    exact hω.congr fun t => by rw [h37 t]; ring
  · have : 0 < 1 - 1 / η := by
      rw [sub_pos, div_lt_one hη0]; exact hη
    positivity
  · have := ((hd.div_const (σ - 1)).add hξ).const_mul (-(1 / η))
    have e : -(1 / η) * (Δ * A / (σ - 1) + 0) = -(Δ * A) / (η * (σ - 1)) := by
      field_simp; ring
    rw [e] at this
    exact this.congr fun t => (h38 t).symm
  · have : 0 < Δ * A := mul_pos (by linarith) hApos
    have : 0 < η * (σ - 1) := mul_pos hη0 hσ1
    rw [neg_div]
    exact neg_neg_of_pos (by positivity)

/-- Feenstra, p. 355: no steady state with constant wages in both countries. If `ŵ = ŵ* = 0`
and `X̂ = X̂* = 0` at some date, (10.36)–(10.38) cannot all hold when `L > L*`: (10.36) gives
`g − g* = (L−L*)/(ασ)` while (10.39) gives `Δ` times that, and `Δ > 1`. -/
theorem feenstra1996_no_steadyState {σ η α L Ls d pd : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hL : Ls < L) :
    ¬ (d = (L - Ls) / (α * σ) + ((σ - 1) / σ) * 0 ∧ pd = 0 - d / (σ - 1) ∧
        pd = -(1 / η) * (d / (σ - 1) + 0)) := by
  rintro ⟨h36, h37, h38⟩
  have h39 := equation_10_39 hσ hη h36 h37 h38
  have hΔ := equation_10_40 hη hσ
  have hA : 0 < (L - Ls) / (α * σ) := div_pos (by linarith) (mul_pos hα (by linarith))
  rw [mul_zero, add_zero] at h36
  rw [mul_zero, sub_zero, h36] at h39
  nlinarith

/-- `Δ = 4/3` at `η = σ = 2`. -/
lemma feenstra1996Delta_two_two : feenstra1996Delta 2 2 = 4 / 3 := by
  norm_num [feenstra1996Delta]

/-- Non-vacuity of `feenstra1996`: with `σ = η = 2`, `α = 1`, `ρ = 0`, `L = 2`, `L* = 1`
(so `g_a = 1`, `g_a* = 1/2`, `Δ = 4/3`), the constant paths `g = 1`, `g* = 1/3`,
`ŵ − ŵ* = 1/3`, `p̂_y − p̂_y* = −1/3`, `X̂ − X̂* = 0` satisfy every hypothesis. -/
theorem feenstra1996_instance :
    (∀ _t : ℝ, (1 : ℝ) - 1 / 3 = (2 - 1) / (1 * 2) + ((2 - 1) / 2) * (1 / 3)) ∧
    (∀ _t : ℝ, (-1 / 3 : ℝ) = 1 / 3 - (1 - 1 / 3) / (2 - 1)) ∧
    (∀ _t : ℝ, (-1 / 3 : ℝ) = -(1 / 2) * ((1 - 1 / 3) / (2 - 1) + 0)) ∧
    Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 (spilloverGrowthRate 2 1 0 2)) ∧
    spilloverGrowthRate 2 1 0 1 - (feenstra1996Delta 2 2 - 1) * ((2 - 1) / (1 * 2)) = 1 / 3 := by
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, tendsto_const_nhds,
    ?_, ?_⟩
  · have : spilloverGrowthRate 2 1 0 2 = 1 := by norm_num [spilloverGrowthRate]
    rw [this]; exact tendsto_const_nhds
  · rw [feenstra1996Delta_two_two]; norm_num [spilloverGrowthRate]

/-- The missing hypothesis of the Feenstra (1996) theorem matters: without `X̂ − X̂* → 0`,
conclusion (b) can fail. With `σ = η = 2`, `α = 1`, `ρ = 0`, `L = 2`, `L* = 1`, the constant
paths `g = 1`, `g* = 2/3`, `ŵ − ŵ* = −1/3`, `p̂_y − p̂_y* = −2/3`, `X̂ − X̂* = 1` satisfy
(10.36)–(10.38) and (a), but `g* → 2/3`, not the theorem's `1/3`. -/
theorem feenstra1996_without_hypothesis_false :
    ¬ ∀ g gs ω pd ξ : ℝ → ℝ,
      (∀ t, g t - gs t = (2 - 1) / (1 * 2) + ((2 - 1) / 2) * ω t) →
      (∀ t, pd t = ω t - (g t - gs t) / (2 - 1)) →
      (∀ t, pd t = -(1 / 2) * ((g t - gs t) / (2 - 1) + ξ t)) →
      Tendsto g atTop (𝓝 (spilloverGrowthRate 2 1 0 2)) →
      Tendsto gs atTop (𝓝 (spilloverGrowthRate 2 1 0 1 -
        (feenstra1996Delta 2 2 - 1) * ((2 - 1) / (1 * 2)))) := by
  intro h
  have hg : spilloverGrowthRate 2 1 0 2 = 1 := by norm_num [spilloverGrowthRate]
  have := h (fun _ => 1) (fun _ => 2 / 3) (fun _ => -1 / 3) (fun _ => -2 / 3) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (by rw [hg]; exact tendsto_const_nhds)
  have hlim := tendsto_nhds_unique tendsto_const_nhds this
  rw [feenstra1996Delta_two_two] at hlim
  norm_num [spilloverGrowthRate] at hlim

/-- Feenstra, (10.31), p. 353: along positive differentiable price paths the CES price index
grows at the share-weighted average `P̂ = s p̂_y + (1 − s) p̂_y*`, where
`s = p_y^{1−η}/(p_y^{1−η} + (p_y*)^{1−η})` is the expenditure share of the home good. -/
theorem noSpillover_priceIndex_hasDerivAt {η : ℝ} {py pys : ℝ → ℝ} {py' pys' t : ℝ}
    (hη : η ≠ 1) (hpy : HasDerivAt py py' t) (hpys : HasDerivAt pys pys' t) (hpy0 : 0 < py t)
    (hpys0 : 0 < pys t) :
    HasDerivAt (fun s => spilloverPriceIndex η (py s) (pys s))
      (spilloverPriceIndex η (py t) (pys t) *
        ((py t ^ (1 - η) / (py t ^ (1 - η) + pys t ^ (1 - η))) * (py' / py t) +
          (1 - py t ^ (1 - η) / (py t ^ (1 - η) + pys t ^ (1 - η))) * (pys' / pys t))) t := by
  have h1η : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have ha := hpy.rpow_const (p := 1 - η) (Or.inl hpy0.ne')
  have hb := hpys.rpow_const (p := 1 - η) (Or.inl hpys0.ne')
  have hS : 0 < py t ^ (1 - η) + pys t ^ (1 - η) :=
    add_pos (rpow_pos_of_pos hpy0 _) (rpow_pos_of_pos hpys0 _)
  have h := (ha.add hb).rpow_const (p := 1 / (1 - η)) (Or.inl hS.ne')
  simp only [Pi.add_apply] at h
  refine h.congr_deriv ?_
  unfold spilloverPriceIndex
  rw [rpow_sub_one hpy0.ne', rpow_sub_one hpys0.ne', rpow_sub_one hS.ne']
  have hA := (rpow_pos_of_pos hpy0 (1 - η)).ne'
  have hB := (rpow_pos_of_pos hpys0 (1 - η)).ne'
  field_simp
  ring

/-- Footnote 18 (p. 357) at the level of growth rates, with the foreign wage as numeraire
(`w* = 1`): if the foreign price index grows at `P̂ = s p̂_y + (1 − s) p̂_y*`, with
`p̂_y* = −g*/(σ−1)` and `p̂_y = p̂_y* + (p̂_y − p̂_y*)`, the home good's share `s → 1` (the home
good becomes ever cheaper, (c)), `g* → G` and `p̂_y − p̂_y* → Pl`, then
`P̂ → −G/(σ−1) + Pl`. -/
theorem feenstra1996_priceIndex_tendsto {σ G Pl : ℝ} {sh gs pd Ph : ℝ → ℝ}
    (hP : ∀ t, Ph t = sh t * (-gs t / (σ - 1) + pd t) + (1 - sh t) * (-gs t / (σ - 1)))
    (hs : Tendsto sh atTop (𝓝 1)) (hgs : Tendsto gs atTop (𝓝 G))
    (hpd : Tendsto pd atTop (𝓝 Pl)) : Tendsto Ph atTop (𝓝 (-G / (σ - 1) + Pl)) := by
  have h := (hs.mul ((hgs.neg.div_const (σ - 1)).add hpd)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul (hgs.neg.div_const (σ - 1)))
  rw [one_mul, sub_self, zero_mul, add_zero] at h
  exact h.congr fun t => by rw [hP t, neg_div]

/-- Feenstra, footnote 18 and p. 357, made precise at the level of asymptotic growth rates
(`w* = 1`). Under the limits of the Feenstra (1996) theorem, the foreign price index grows
asymptotically at `−[g_a* − (Δ−1)A]/(σ−1) − ΔA/[η(σ−1)]` under trade (with `A = (L−L*)/(ασ)`),
against `−g_a*/(σ−1)` in autarky. The difference is `A(Δ − 1 − Δ/η)/(σ−1)`, which is positive
(trade eventually raises the foreign price index relative to autarky) **iff `η > σ + 1`**.
The text states the reverse: a loss is possible when `η ≤ σ + 1` and the price index under trade
eventually exceeds autarky "when `η ≤ σ + 1`" (see the notes, correction 3). -/
theorem feenstra1996_footnote18 {σ η α ρ L Ls : ℝ} (hσ : 1 < σ) (hη : 1 < η) (hα : 0 < α)
    (hL : Ls < L) :
    (-(spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))) /
        (σ - 1) + -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1))) -
      (-spilloverGrowthRate σ α ρ Ls / (σ - 1)) =
      (L - Ls) / (α * σ) / (σ - 1) * (feenstra1996Delta η σ - 1 - feenstra1996Delta η σ / η) ∧
    (0 < (L - Ls) / (α * σ) / (σ - 1) * (feenstra1996Delta η σ - 1 - feenstra1996Delta η σ / η)
      ↔ σ + 1 < η) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hη0 : 0 < η := by linarith
  obtain ⟨hD, -⟩ := feenstra1996_denom_mem hη hσ
  have hApos : 0 < (L - Ls) / (α * σ) / (σ - 1) :=
    div_pos (div_pos (by linarith) (mul_pos hα hσ0)) hσ1
  refine ⟨by field_simp; ring, ?_⟩
  have key : feenstra1996Delta η σ - 1 - feenstra1996Delta η σ / η =
      (η - σ - 1) / (η * σ * (1 - (η - 1) / (η * σ))) := by
    have hne : 1 - η + η * σ ≠ 0 := by nlinarith
    have hDform : 1 - (η - 1) / (η * σ) = (1 - η + η * σ) / (η * σ) := by
      field_simp; ring
    unfold feenstra1996Delta
    rw [hDform, inv_div]
    field_simp
    ring
  rw [mul_pos_iff_of_pos_left hApos, key, div_pos_iff_of_pos_right (by positivity), sub_sub,
    sub_pos, add_comm]

/-- Non-vacuity of `feenstra1996_priceIndex_tendsto`: constant paths with `s = 1`. -/
theorem feenstra1996_priceIndex_instance :
    ∀ t : ℝ, (fun _ : ℝ => (-(1 / 3) / (2 - 1) + -(1 / 3) : ℝ)) t =
      (fun _ : ℝ => (1 : ℝ)) t * (-(fun _ : ℝ => (1 / 3 : ℝ)) t / (2 - 1) +
        (fun _ : ℝ => (-(1 / 3) : ℝ)) t) +
      (1 - (fun _ : ℝ => (1 : ℝ)) t) * (-(fun _ : ℝ => (1 / 3 : ℝ)) t / (2 - 1)) := by
  intro t; norm_num

end Feenstra.TradeEndogenousGrowth
