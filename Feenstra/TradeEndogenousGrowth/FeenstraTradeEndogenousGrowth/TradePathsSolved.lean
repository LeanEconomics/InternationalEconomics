/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.GrowthPathsSolved

/-!
# Trade without knowledge spillovers: the paths solved (Feenstra, Ch. 10, pp. 354–357, 369–370)

`Feenstra1996` and `ProblemsE2` take the paths of wages, varieties, production labour, growth rates
and expenditures as differentiable. Here the equilibrium is stated in levels, with integrability as
the only regularity (`NoSpilloverEquilibrium`), and differentiability is proved.

* The static block: world demand `noSpilloverWorldDemand` is a differentiable function of wages,
  varieties and expenditures (`noSpilloverWorldDemand_differentiableAt`), so production labour is
  too.
* `NoSpilloverEquilibrium.hasDerivAt`: at every date where the cumulative interest rate `R` is
  differentiable, so are `N`, `w`, `E`, `X`, with explicit derivatives for the first three.
* `R` is pinned down by the choice of numeraire: `Ṙ = ρ` when `E ≡ E₀`
  (`noSpillover_rate_of_expenditure`), and `R` is differentiable when `w* ≡ 1`
  (`noSpillover_rate_of_foreignWage`). With an arbitrary numeraire it need not be:
  `NoSpilloverEquilibrium.rescale`, `noSpillover_numeraire_needed`.
* Solved versions: `noSpillover_finalPrice_hasDerivAt_solved`,
  `noSpillover_output_hasDerivAt_solved`, `noSpillover_priceRatio_logDeriv_solved`,
  `noSpillover_priceIndex_hasDerivAt_solved`, `noSpillover_growthRates_solved` ((10.35)),
  `equation_10_39_solved` ((10.36)–(10.39)), `problem_10_5_share_hasDerivAt_solved` (the growth
  rate `g` is itself differentiable), `problem_10_5_a_solved`, and the theorem of Feenstra (1996)
  for the equilibrium in levels, `feenstra1996_solved`, with only its asymptotic hypotheses left.
* Instance: `noSpilloverEquilibrium_instance` (two equal countries).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology MeasureTheory

/-! ### The static block -/

/-- World demand (10.30) for the final good of the country with wage `w` and `N` inputs, when the
other country has wage `w'` and `N'` inputs and expenditures are `E` and `E'`: each final good sells
at its unit cost `wσ/[(σ−1)N^{1/(σ−1)}]`. -/
noncomputable def noSpilloverWorldDemand (σ η w N w' N' E E' : ℝ) : ℝ :=
  spilloverDemand η (noSpilloverFinalPrice σ w N) (noSpilloverFinalPrice σ w' N') E
      (noSpilloverFinalPrice σ w N) +
    spilloverDemand η (noSpilloverFinalPrice σ w N) (noSpilloverFinalPrice σ w' N') E'
      (noSpilloverFinalPrice σ w N)

/-- The final-good price is positive. -/
theorem noSpilloverFinalPrice_pos {σ w N : ℝ} (hσ : 1 < σ) (hw : 0 < w) (hN : 0 < N) :
    0 < noSpilloverFinalPrice σ w N := by
  have : 0 < σ - 1 := by linarith
  have : 0 < N ^ (1 / (σ - 1)) := rpow_pos_of_pos hN _
  unfold noSpilloverFinalPrice
  positivity

/-- Demand is linear in expenditure, so world demand is demand at world expenditure. -/
theorem noSpilloverWorldDemand_eq (σ η w N w' N' E E' : ℝ) :
    noSpilloverWorldDemand σ η w N w' N' E E' =
      spilloverDemand η (noSpilloverFinalPrice σ w N) (noSpilloverFinalPrice σ w' N') (E + E')
        (noSpilloverFinalPrice σ w N) := by
  unfold noSpilloverWorldDemand spilloverDemand
  ring

/-- The price index (10.31) is symmetric in the two prices. -/
theorem spilloverPriceIndex_comm (η p q : ℝ) :
    spilloverPriceIndex η p q = spilloverPriceIndex η q p := by
  unfold spilloverPriceIndex
  rw [add_comm]

/-- Quotients of differentiable real functions of several variables. -/
theorem noSpillover_differentiableAt_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} {v : V} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v)
    (h0 : g v ≠ 0) : DifferentiableAt ℝ (fun u => f u / g u) v := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

/-- World demand is a differentiable function of wages, varieties and expenditures. -/
theorem noSpilloverWorldDemand_differentiableAt {σ η : ℝ} {v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (hσ : 1 < σ) (h1 : 0 < v.1) (h2 : 0 < v.2.1) (h3 : 0 < v.2.2.1) (h4 : 0 < v.2.2.2.1) :
    DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      noSpilloverWorldDemand σ η v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) v := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hp : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      noSpilloverFinalPrice σ v.1 v.2.1) v := by
    have e1 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.1 * σ) v := by fun_prop
    have e2 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.1) v := by fun_prop
    have e3 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        (σ - 1) * v.2.1 ^ (1 / (σ - 1))) v := (e2.rpow_const (Or.inl h2.ne')).const_mul _
    exact noSpillover_differentiableAt_div e1 e3 (mul_ne_zero hσ1 (rpow_pos_of_pos h2 _).ne')
  have hq : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      noSpilloverFinalPrice σ v.2.2.1 v.2.2.2.1) v := by
    have e1 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.1 * σ) v := by fun_prop
    have e2 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v.2.2.2.1) v := by fun_prop
    have e3 : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        (σ - 1) * v.2.2.2.1 ^ (1 / (σ - 1))) v := (e2.rpow_const (Or.inl h4.ne')).const_mul _
    exact noSpillover_differentiableAt_div e1 e3 (mul_ne_zero hσ1 (rpow_pos_of_pos h4 _).ne')
  have hp0 := noSpilloverFinalPrice_pos hσ h1 h2
  have hq0 := noSpilloverFinalPrice_pos hσ h3 h4
  have hP : DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => spilloverPriceIndex η
      (noSpilloverFinalPrice σ v.1 v.2.1) (noSpilloverFinalPrice σ v.2.2.1 v.2.2.2.1)) v := by
    unfold spilloverPriceIndex
    exact ((hp.rpow_const (Or.inl hp0.ne')).add (hq.rpow_const (Or.inl hq0.ne'))).rpow_const
      (Or.inl (add_pos (rpow_pos_of_pos hp0 _) (rpow_pos_of_pos hq0 _)).ne')
  have hP0 := spilloverPriceIndex_pos (η := η) hp0 hq0
  have hd := noSpillover_differentiableAt_div hp hP hP0.ne'
  have hr := hd.rpow_const (p := -η) (Or.inl (div_pos hp0 hP0).ne')
  unfold noSpilloverWorldDemand spilloverDemand
  exact (hr.mul (noSpillover_differentiableAt_div (by fun_prop) hP hP0.ne')).add
    (hr.mul (noSpillover_differentiableAt_div (by fun_prop) hP hP0.ne'))

/-! ### The equilibrium -/

/-- The equilibrium without knowledge spillovers (Feenstra, pp. 354–357) in levels, on the dates
`s > a`: only final goods and financial capital are traded, and nothing is assumed about the paths
beyond integrability.
* `home`, `foreign`: each country is a `VarietyEconomy` (zero profits (10.23) and R&D (10.26) with
  its own stock of knowledge), at the common world interest rate path `R`;
* `euler`, `euler_foreign`: the first-order condition behind (10.20), `e^{−ρs}/E = λe^{−R}`;
* `market`, `market_foreign`: output `N^{1/(σ−1)}X` equals world demand (10.30). -/
structure NoSpilloverEquilibrium (σ η α ρ L Ls a : ℝ) (R w ws N Ns X Xs E Es : ℝ → ℝ) : Prop where
  home : VarietyEconomy σ α L a R w N X
  foreign : VarietyEconomy σ α Ls a R ws Ns Xs
  eta : 1 < η
  exp_pos : ∀ s, a < s → 0 < E s
  exp_pos_foreign : ∀ s, a < s → 0 < Es s
  euler : ∃ lam, ∀ s, a < s → Real.exp (-ρ * s) / E s = lam * Real.exp (-R s)
  euler_foreign : ∃ lam, ∀ s, a < s → Real.exp (-ρ * s) / Es s = lam * Real.exp (-R s)
  market : ∀ s, a < s → N s ^ (1 / (σ - 1)) * X s =
    noSpilloverWorldDemand σ η (w s) (N s) (ws s) (Ns s) (E s) (Es s)
  market_foreign : ∀ s, a < s → Ns s ^ (1 / (σ - 1)) * Xs s =
    noSpilloverWorldDemand σ η (ws s) (Ns s) (w s) (N s) (E s) (Es s)

/-- The first-order condition of Problem 10.3 on the dates `s > a` determines expenditure:
`E = e^{R − ρs}/λ`. -/
theorem noSpillover_euler_eq {E R : ℝ → ℝ} {ρ lam a s : ℝ} (hE : 0 < E s) (hs : a < s)
    (h : ∀ s, a < s → Real.exp (-ρ * s) / E s = lam * Real.exp (-R s)) :
    E s = Real.exp (R s - ρ * s) / lam := by
  have h1 := h s hs
  have hlam : lam ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact (div_pos (Real.exp_pos _) hE).ne' h1
  rw [div_eq_iff hE.ne'] at h1
  rw [eq_div_iff hlam, sub_eq_add_neg, Real.exp_add, show -(ρ * s) = -ρ * s by ring, h1]
  have : Real.exp (R s) * Real.exp (-R s) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-lam * E s) * this

/-- Feenstra, (10.20), p. 350, on the dates `s > a`: expenditure is continuous where `R` is, and
`Ė = E(Ṙ − ρ)` where `R` is differentiable. -/
theorem noSpillover_euler {E R : ℝ → ℝ} {ρ a t : ℝ} (ht : a < t) (hE : ∀ s, a < s → 0 < E s)
    (h : ∃ lam, ∀ s, a < s → Real.exp (-ρ * s) / E s = lam * Real.exp (-R s)) :
    (ContinuousAt R t → ContinuousAt E t) ∧
      ∀ R', HasDerivAt R R' t → HasDerivAt E (E t * (R' - ρ)) t := by
  obtain ⟨lam, hlam⟩ := h
  have hev : E =ᶠ[𝓝 t] fun s => Real.exp (R s - ρ * s) / lam := by
    filter_upwards [lt_mem_nhds ht] with s hs using noSpillover_euler_eq (hE s hs) hs hlam
  refine ⟨fun hR => ?_, fun R' hR => ?_⟩
  · exact ((hR.sub (by fun_prop)).rexp.div_const lam).congr hev.symm
  · have hd := ((hR.sub ((hasDerivAt_id' t).const_mul ρ)).exp.div_const lam).congr_of_eventuallyEq
      hev
    refine hd.congr_deriv ?_
    rw [noSpillover_euler_eq (hE t ht) ht hlam]
    simp only [Pi.sub_apply]
    ring

/-- The equilibrium is symmetric: exchanging the countries gives an equilibrium. -/
theorem NoSpilloverEquilibrium.symm {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) :
    NoSpilloverEquilibrium σ η α ρ Ls L a R ws w Ns N Xs X Es E := by
  refine ⟨h.foreign, h.home, h.eta, h.exp_pos_foreign, h.exp_pos, h.euler_foreign, h.euler,
    fun s hs => ?_, fun s hs => ?_⟩
  · rw [h.market_foreign s hs, noSpilloverWorldDemand_eq, noSpilloverWorldDemand_eq, add_comm]
  · rw [h.market s hs, noSpilloverWorldDemand_eq, noSpilloverWorldDemand_eq, add_comm]

/-- Home production labour is world demand divided by `N^{1/(σ−1)}`. -/
theorem NoSpilloverEquilibrium.production_eq {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {s : ℝ} (hs : a < s) :
    X s = noSpilloverWorldDemand σ η (w s) (N s) (ws s) (Ns s) (E s) (Es s) /
      N s ^ (1 / (σ - 1)) := by
  have := (rpow_pos_of_pos (h.home.variety_pos s hs) (1 / (σ - 1))).ne'
  rw [← h.market s hs]
  field_simp

/-- Production labour is positive in equilibrium. -/
theorem NoSpilloverEquilibrium.production_pos {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {s : ℝ} (hs : a < s) :
    0 < X s := by
  have hN := rpow_pos_of_pos (h.home.variety_pos s hs) (1 / (σ - 1))
  have hp := noSpilloverFinalPrice_pos h.home.sigma (h.home.wage_pos s hs)
    (h.home.variety_pos s hs)
  have hq := noSpilloverFinalPrice_pos h.home.sigma (h.foreign.wage_pos s hs)
    (h.foreign.variety_pos s hs)
  have hP := spilloverPriceIndex_pos (η := η) hp hq
  have hE := add_pos (h.exp_pos s hs) (h.exp_pos_foreign s hs)
  rw [h.production_eq hs, noSpilloverWorldDemand_eq]
  unfold spilloverDemand
  exact div_pos (mul_pos (rpow_pos_of_pos (div_pos hp hP) _) (div_pos hE hP)) hN

/-- Home production labour is continuous wherever the interest rate path is. -/
theorem NoSpilloverEquilibrium.continuousAt_production {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t : ℝ} (ht : a < t)
    (hR : ContinuousAt R t) : ContinuousAt X t := by
  have hN := h.home.continuousAt_variety ht
  have hv : ContinuousAt (fun s => (w s, N s, ws s, Ns s, E s, Es s)) t :=
    (h.home.continuousAt_wage ht hR).prodMk (hN.prodMk ((h.foreign.continuousAt_wage ht hR).prodMk
      ((h.foreign.continuousAt_variety ht).prodMk
        (((noSpillover_euler ht h.exp_pos h.euler).1 hR).prodMk
          ((noSpillover_euler ht h.exp_pos_foreign h.euler_foreign).1 hR)))))
  have hD := (noSpilloverWorldDemand_differentiableAt (η := η)
    (v := (w t, N t, ws t, Ns t, E t, Es t)) h.home.sigma (h.home.wage_pos t ht)
    (h.home.variety_pos t ht) (h.foreign.wage_pos t ht) (h.foreign.variety_pos t ht)).continuousAt
  have hc := ContinuousAt.comp (f := fun s => (w s, N s, ws s, Ns s, E s, Es s)) hD hv
  have hN0 := h.home.variety_pos t ht
  refine (hc.div (hN.rpow_const (Or.inl hN0.ne'))
    (rpow_pos_of_pos hN0 (1 / (σ - 1))).ne').congr ?_
  filter_upwards [lt_mem_nhds ht] with s hs using (h.production_eq hs).symm

/-- **The equilibrium paths without spillovers are differentiable.** At any date `t > a` at which
the cumulative interest rate `R` (the choice of numeraire) is differentiable, the levels equations
alone give: `Ṅ = N(L − X)/α`, `ẇ = w[Ṙ + (L − X)/α − X/(α(σ − 1))]`, `Ė = E(Ṙ − ρ)`, and `X` is
differentiable. The foreign paths follow by `NoSpilloverEquilibrium.symm`. -/
theorem NoSpilloverEquilibrium.hasDerivAt {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t R' : ℝ} (ht : a < t)
    (hR : HasDerivAt R R' t) :
    HasDerivAt N (N t * ((L - X t) / α)) t ∧
      HasDerivAt w (w t * (R' + (L - X t) / α - X t / (α * (σ - 1)))) t ∧
      HasDerivAt E (E t * (R' - ρ)) t ∧ DifferentiableAt ℝ X t := by
  obtain ⟨hN, hw⟩ := h.home.hasDerivAt ht hR (h.continuousAt_production ht hR.continuousAt)
  obtain ⟨hNs, hws⟩ :=
    h.foreign.hasDerivAt ht hR (h.symm.continuousAt_production ht hR.continuousAt)
  have hE := (noSpillover_euler ht h.exp_pos h.euler).2 R' hR
  have hEs := (noSpillover_euler ht h.exp_pos_foreign h.euler_foreign).2 R' hR
  refine ⟨hN, hw, hE, ?_⟩
  have hv : DifferentiableAt ℝ (fun s => (w s, N s, ws s, Ns s, E s, Es s)) t :=
    hw.differentiableAt.prodMk (hN.differentiableAt.prodMk (hws.differentiableAt.prodMk
      (hNs.differentiableAt.prodMk (hE.differentiableAt.prodMk hEs.differentiableAt))))
  have hD := noSpilloverWorldDemand_differentiableAt (η := η)
    (v := (w t, N t, ws t, Ns t, E t, Es t)) h.home.sigma (h.home.wage_pos t ht)
    (h.home.variety_pos t ht) (h.foreign.wage_pos t ht) (h.foreign.variety_pos t ht)
  have hc := DifferentiableAt.comp (f := fun s => (w s, N s, ws s, Ns s, E s, Es s)) t hD hv
  have hN0 := h.home.variety_pos t ht
  refine (hc.div (hN.differentiableAt.rpow_const (Or.inl hN0.ne'))
    (rpow_pos_of_pos hN0 (1 / (σ - 1))).ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs using h.production_eq hs

/-! ### Normalisations that make the interest rate path differentiable -/

/-- Feenstra, p. 353: with the normalisation `E ≡ E₀` (`E ≡ 1` in the book) the Euler equation gives
`R = ρs + constant`, so `R` is differentiable with `Ṙ = ρ`; no assumption on `R` is left. -/
theorem noSpillover_rate_of_expenditure {σ η α ρ L Ls a E0 : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es)
    (hE : ∀ s, a < s → E s = E0) {t : ℝ} (ht : a < t) : HasDerivAt R ρ t := by
  obtain ⟨lam, hlam⟩ := h.euler
  have hev : R =ᶠ[𝓝 t] fun s => ρ * s + Real.log (E0 * lam) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have h1 := noSpillover_euler_eq (h.exp_pos s hs) hs hlam
    have hl : lam ≠ 0 := by
      rintro rfl
      rw [div_zero] at h1
      exact (h.exp_pos s hs).ne' h1
    rw [eq_div_iff hl, hE s hs] at h1
    rw [h1, Real.log_exp]
    ring
  have hd := ((hasDerivAt_id' t).const_mul ρ).add_const (Real.log (E0 * lam))
  rw [mul_one] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Feenstra, p. 357: with the foreign wage as numeraire, `w* ≡ 1`, foreign zero profits
`V* = α/N*` determine `R`, and make it differentiable; no assumption on `R` is left. -/
theorem noSpillover_rate_of_foreignWage {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es)
    (hw : ∀ s, a < s → ws s = 1) {t : ℝ} (ht : a < t) : DifferentiableAt ℝ R t := by
  set f : ℝ → ℝ := fun τ => Real.exp (-R τ) * (ws τ * (Xs τ / Ns τ) / (σ - 1)) with hf
  set J : ℝ → ℝ := fun s => (∫ τ in Ioi a, f τ) - ∫ τ in a..s, f τ with hJ
  have hα := h.home.alpha
  -- `e^R J = α/N*`, so `R = log (α/(N* J))`
  have hkey : ∀ s, a < s → 0 < J s ∧ R s = Real.log (α / (Ns s * J s)) := by
    intro s hs
    have h1 := h.foreign.value s hs
    rw [growthPathsValue_eq hs.le h.foreign.value_int, hw s hs, mul_one] at h1
    have hN := h.foreign.variety_pos s hs
    have h2 : 0 < Real.exp (R s) * J s := by
      change 0 < Real.exp (R s) * ((∫ τ in Ioi a, f τ) - ∫ τ in a..s, f τ)
      rw [h1]
      positivity
    have hJ0 : 0 < J s := pos_of_mul_pos_right h2 (Real.exp_pos _).le
    refine ⟨hJ0, ?_⟩
    have h3 : Real.exp (R s) = α / (Ns s * J s) := by
      have h4 : Real.exp (R s) * J s = α / Ns s := h1
      field_simp at h4 ⊢
      linarith
    rw [← h3, Real.log_exp]
  have hev : R =ᶠ[𝓝 t] fun s => Real.log (α / (Ns s * J s)) := by
    filter_upwards [lt_mem_nhds ht] with s hs using (hkey s hs).2
  have hN0 := h.foreign.variety_pos t ht
  have hJ0 := (hkey t ht).1
  have hNJ : Ns t * J t ≠ 0 := (mul_pos hN0 hJ0).ne'
  have hNc := h.foreign.continuousAt_variety ht
  have htail := growthPaths_tail ht h.foreign.value_int
  have hRc : ContinuousAt R t :=
    ((continuousAt_const.div (hNc.mul htail.1) hNJ).log (div_pos hα (mul_pos hN0 hJ0)).ne').congr
      hev.symm
  have hXc := h.symm.continuousAt_production ht hRc
  have hfc : ContinuousAt f t :=
    hRc.neg.rexp.mul (((h.foreign.continuousAt_wage ht hRc).mul (hXc.div hNc hN0.ne')).div_const _)
  have hNd := growthPaths_cumulated_hasDerivAt ht h.foreign.variety_int h.foreign.variety
    ((hNc.div_const α).mul (continuousAt_const.sub hXc))
  exact (((differentiableAt_const α).div (hNd.mul (htail.2 hfc)).differentiableAt hNJ).log
    (div_pos hα (mul_pos hN0 hJ0)).ne').congr_of_eventuallyEq hev

/-! ### Growth rates in equilibrium: (10.35)–(10.39) and Problem 10.5 -/

/-- Feenstra, p. 355, solved: in equilibrium the final-good price `p_y = wσ/[(σ−1)N^{1/(σ−1)}]` is
differentiable and grows at `ŵ − g/(σ−1)`, `g = (L − X)/α`,
`ŵ = Ṙ + (L − X)/α − X/(α(σ − 1))`. -/
theorem noSpillover_finalPrice_hasDerivAt_solved {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t R' : ℝ} (ht : a < t)
    (hR : HasDerivAt R R' t) :
    HasDerivAt (fun s => noSpilloverFinalPrice σ (w s) (N s))
      (noSpilloverFinalPrice σ (w t) (N t) * ((R' + (L - X t) / α - X t / (α * (σ - 1))) -
        ((L - X t) / α) / (σ - 1))) t := by
  obtain ⟨hN, hw, -, -⟩ := h.hasDerivAt ht hR
  have hw0 := h.home.wage_pos t ht
  have hN0 := h.home.variety_pos t ht
  refine (noSpillover_finalPrice_hasDerivAt h.home.sigma hw hN hw0 hN0).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hw0.ne', mul_div_cancel_left₀ _ hN0.ne']

/-- Feenstra, p. 356, solved: in equilibrium final output `y = N^{1/(σ−1)}X` is differentiable and
grows at `g/(σ−1) + X̂`, `g = (L − X)/α`. -/
theorem noSpillover_output_hasDerivAt_solved {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t : ℝ} (ht : a < t)
    (hR : DifferentiableAt ℝ R t) :
    HasDerivAt (fun s => N s ^ (1 / (σ - 1)) * X s)
      (N t ^ (1 / (σ - 1)) * X t * (((L - X t) / α) / (σ - 1) + logDeriv X t)) t := by
  obtain ⟨hN, -, -, hX⟩ := h.hasDerivAt ht hR.hasDerivAt
  have hN0 := h.home.variety_pos t ht
  refine (noSpillover_output_hasDerivAt hN hX.hasDerivAt hN0 (h.production_pos ht)).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hN0.ne', logDeriv_apply]

/-- Feenstra, p. 356, solved: along the equilibrium `p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)`, with
`y = N^{1/(σ−1)}X` and hats for logarithmic derivatives. -/
theorem noSpillover_priceRatio_logDeriv_solved {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t : ℝ} (ht : a < t)
    (hR : DifferentiableAt ℝ R t) :
    logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) t -
        logDeriv (fun s => noSpilloverFinalPrice σ (ws s) (Ns s)) t =
      -(1 / η) * (logDeriv (fun s => N s ^ (1 / (σ - 1)) * X s) t -
        logDeriv (fun s => Ns s ^ (1 / (σ - 1)) * Xs s) t) := by
  obtain ⟨hN, hw, -, hX⟩ := h.hasDerivAt ht hR.hasDerivAt
  obtain ⟨hNs, hws, -, hXs⟩ := h.symm.hasDerivAt ht hR.hasDerivAt
  have hσ := h.home.sigma
  have hη : 0 < η := by linarith [h.eta]
  have hpy := noSpillover_finalPrice_hasDerivAt hσ hw hN (h.home.wage_pos t ht)
    (h.home.variety_pos t ht)
  have hpys := noSpillover_finalPrice_hasDerivAt hσ hws hNs (h.foreign.wage_pos t ht)
    (h.foreign.variety_pos t ht)
  have hy := noSpillover_output_hasDerivAt (σ := σ) hN hX.hasDerivAt (h.home.variety_pos t ht)
    (h.production_pos ht)
  have hys := noSpillover_output_hasDerivAt (σ := σ) hNs hXs.hasDerivAt
    (h.foreign.variety_pos t ht) (h.symm.production_pos ht)
  have p1 : ∀ s, a < s → 0 < noSpilloverFinalPrice σ (w s) (N s) := fun s hs =>
    noSpilloverFinalPrice_pos hσ (h.home.wage_pos s hs) (h.home.variety_pos s hs)
  have p2 : ∀ s, a < s → 0 < noSpilloverFinalPrice σ (ws s) (Ns s) := fun s hs =>
    noSpilloverFinalPrice_pos hσ (h.foreign.wage_pos s hs) (h.foreign.variety_pos s hs)
  have p3 : ∀ s, a < s → 0 < N s ^ (1 / (σ - 1)) * X s := fun s hs =>
    mul_pos (rpow_pos_of_pos (h.home.variety_pos s hs) _) (h.production_pos hs)
  have p4 : ∀ s, a < s → 0 < Ns s ^ (1 / (σ - 1)) * Xs s := fun s hs =>
    mul_pos (rpow_pos_of_pos (h.foreign.variety_pos s hs) _) (h.symm.production_pos hs)
  -- the CES demands in logs
  have hlog : (fun s => Real.log (noSpilloverFinalPrice σ (w s) (N s)) -
        Real.log (noSpilloverFinalPrice σ (ws s) (Ns s))) =ᶠ[𝓝 t]
      fun s => -(1 / η) * (Real.log (N s ^ (1 / (σ - 1)) * X s) -
        Real.log (Ns s ^ (1 / (σ - 1)) * Xs s)) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have hE := (add_pos (h.exp_pos s hs) (h.exp_pos_foreign s hs)).ne'
    have hr := (noSpillover_priceRatio_of_demand (E := E s + Es s) hη (p1 s hs)
      (p2 s hs)).resolve_right hE
    have e2 : Ns s ^ (1 / (σ - 1)) * Xs s = spilloverDemand η (noSpilloverFinalPrice σ (w s) (N s))
        (noSpilloverFinalPrice σ (ws s) (Ns s)) (E s + Es s)
        (noSpilloverFinalPrice σ (ws s) (Ns s)) := by
      rw [h.market_foreign s hs, noSpilloverWorldDemand_eq]
      unfold spilloverDemand
      rw [spilloverPriceIndex_comm]
    rw [← noSpilloverWorldDemand_eq, ← h.market s hs, ← e2] at hr
    rw [← Real.log_div (p1 s hs).ne' (p2 s hs).ne', hr,
      Real.log_rpow (div_pos (p3 s hs) (p4 s hs)),
      Real.log_div (p3 s hs).ne' (p4 s hs).ne']
  have h1 := (hpy.log (p1 t ht).ne').sub (hpys.log (p2 t ht).ne')
  have h2 := ((hy.log (p3 t ht).ne').sub (hys.log (p4 t ht).ne')).const_mul (-(1 / η))
  have hu := h1.unique (h2.congr_of_eventuallyEq hlog)
  rw [logDeriv_apply, logDeriv_apply, logDeriv_apply, logDeriv_apply, hpy.deriv, hpys.deriv,
    hy.deriv, hys.deriv]
  exact hu

/-- Feenstra, (10.26), (10.35), p. 355, and the growth rates of the final-good price and of output,
solved: in equilibrium, with hats for logarithmic derivatives and `g = Ṅ/N`,
`X = L − αg`, `g = L/(ασ) − ((σ−1)/σ)(Ṙ − ŵ)`, `p̂_y = ŵ − g/(σ−1)` and `ŷ = g/(σ−1) + X̂`. -/
theorem noSpillover_growthRates_solved {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t : ℝ} (ht : a < t)
    (hR : DifferentiableAt ℝ R t) :
    X t = L - α * logDeriv N t ∧
      logDeriv N t = L / (α * σ) - ((σ - 1) / σ) * (deriv R t - logDeriv w t) ∧
      logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) t =
        logDeriv w t - logDeriv N t / (σ - 1) ∧
      logDeriv (fun s => N s ^ (1 / (σ - 1)) * X s) t =
        logDeriv N t / (σ - 1) + logDeriv X t := by
  obtain ⟨hN, hw, -, hX⟩ := h.hasDerivAt ht hR.hasDerivAt
  have hσ := h.home.sigma
  have hα := h.home.alpha
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hw0 := h.home.wage_pos t ht
  have hN0 := h.home.variety_pos t ht
  have hX0 := h.production_pos ht
  have eN : logDeriv N t = (L - X t) / α := by
    rw [logDeriv_apply, hN.deriv, mul_div_cancel_left₀ _ hN0.ne']
  have ew : logDeriv w t = deriv R t + (L - X t) / α - X t / (α * (σ - 1)) := by
    rw [logDeriv_apply, hw.deriv, mul_div_cancel_left₀ _ hw0.ne']
  have hfe : X t = L - α * logDeriv N t := by
    rw [eN]
    field_simp
    ring
  refine ⟨hfe, equation_10_35 hσ hα hfe ?_, ?_, ?_⟩
  · rw [eN, ew]
    field_simp
    ring
  · have hp := noSpillover_finalPrice_hasDerivAt hσ hw hN hw0 hN0
    rw [logDeriv_apply, hp.deriv, mul_div_cancel_left₀ _ (noSpilloverFinalPrice_pos hσ hw0 hN0).ne',
      ← hw.deriv, ← hN.deriv, logDeriv_apply, logDeriv_apply]
  · have hy := noSpillover_output_hasDerivAt (σ := σ) hN hX.hasDerivAt hN0 hX0
    rw [logDeriv_apply, hy.deriv, mul_div_cancel_left₀ _
      (mul_pos (rpow_pos_of_pos hN0 (1 / (σ - 1))) hX0).ne', ← hN.deriv, logDeriv_apply,
      logDeriv_apply]

/-- Feenstra, (10.36)–(10.39), pp. 355–356, from the levels of the equilibrium: at every date
`t > a` where the numeraire path `R` is differentiable the three difference equations and the
fundamental relation (10.39) hold, `g`, `ŵ`, `p̂_y`, `X̂` being the logarithmic derivatives of the
equilibrium paths. -/
theorem equation_10_39_solved {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t : ℝ} (ht : a < t)
    (hR : DifferentiableAt ℝ R t) :
    logDeriv N t - logDeriv Ns t =
        (L - Ls) / (α * σ) + ((σ - 1) / σ) * (logDeriv w t - logDeriv ws t) ∧
      logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) t -
          logDeriv (fun s => noSpilloverFinalPrice σ (ws s) (Ns s)) t =
        (logDeriv w t - logDeriv ws t) - (logDeriv N t - logDeriv Ns t) / (σ - 1) ∧
      logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) t -
          logDeriv (fun s => noSpilloverFinalPrice σ (ws s) (Ns s)) t =
        -(1 / η) * ((logDeriv N t - logDeriv Ns t) / (σ - 1) +
          (logDeriv X t - logDeriv Xs t)) ∧
      logDeriv N t - logDeriv Ns t = feenstra1996Delta η σ * ((L - Ls) / (α * σ)) -
        feenstra1996Delta η σ * ((σ - 1) / (η * σ)) * (logDeriv X t - logDeriv Xs t) := by
  obtain ⟨-, hg, hp, hy⟩ := noSpillover_growthRates_solved h ht hR
  obtain ⟨-, hgs, hps, hys⟩ := noSpillover_growthRates_solved h.symm ht hR
  have h36 := equation_10_36 hg hgs
  have h37 := equation_10_37 hp hps
  have h38 := equation_10_38 (noSpillover_priceRatio_logDeriv_solved h ht hR) hy hys
  exact ⟨h36, h37, h38, equation_10_39 h.home.sigma h.eta h36 h37 h38⟩

/-- Feenstra, p. 357, solved: in equilibrium the price index (10.31) of final goods grows at the
share-weighted average of the two final-good inflation rates. -/
theorem noSpillover_priceIndex_hasDerivAt_solved {σ η α ρ L Ls a : ℝ}
    {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) {t : ℝ} (ht : a < t)
    (hR : DifferentiableAt ℝ R t) :
    let py := fun s => noSpilloverFinalPrice σ (w s) (N s)
    let pys := fun s => noSpilloverFinalPrice σ (ws s) (Ns s)
    HasDerivAt (fun s => spilloverPriceIndex η (py s) (pys s))
      (spilloverPriceIndex η (py t) (pys t) *
        ((py t ^ (1 - η) / (py t ^ (1 - η) + pys t ^ (1 - η))) * logDeriv py t +
          (1 - py t ^ (1 - η) / (py t ^ (1 - η) + pys t ^ (1 - η))) * logDeriv pys t)) t := by
  intro py pys
  obtain ⟨hN, hw, -, -⟩ := h.hasDerivAt ht hR.hasDerivAt
  obtain ⟨hNs, hws, -, -⟩ := h.symm.hasDerivAt ht hR.hasDerivAt
  have hσ := h.home.sigma
  have p1 := noSpilloverFinalPrice_pos hσ (h.home.wage_pos t ht) (h.home.variety_pos t ht)
  have p2 := noSpilloverFinalPrice_pos hσ (h.foreign.wage_pos t ht) (h.foreign.variety_pos t ht)
  have d1 : HasDerivAt py (deriv py t) t := (noSpillover_finalPrice_hasDerivAt hσ hw hN
    (h.home.wage_pos t ht) (h.home.variety_pos t ht)).differentiableAt.hasDerivAt
  have d2 : HasDerivAt pys (deriv pys t) t := (noSpillover_finalPrice_hasDerivAt hσ hws hNs
    (h.foreign.wage_pos t ht) (h.foreign.variety_pos t ht)).differentiableAt.hasDerivAt
  exact noSpillover_priceIndex_hasDerivAt (ne_of_gt h.eta) d1 d2 p1 p2

/-- Feenstra, Problem 10.5, pp. 369–370, corrected and solved: in equilibrium, with `R`
differentiable at the dates `s > a`, the growth rate `g = Ṅ/N` is itself differentiable, the home
share of world spending satisfies `ṡ/s = ŵ − αġ/(L − αg) − (Ṙ − ρ)`, and the home real interest
rate is `Ṙ − ŵ = ρ − ṡ/s − αġ/(L − αg)`. -/
theorem problem_10_5_share_hasDerivAt_solved {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es)
    (hR : ∀ s, a < s → DifferentiableAt ℝ R s) {t : ℝ} (ht : a < t) :
    DifferentiableAt ℝ (logDeriv N) t ∧
      DifferentiableAt ℝ
        (fun s => problem105Share σ α L (w s) (logDeriv N s) (E s) (Es s)) t ∧
      logDeriv (fun s => problem105Share σ α L (w s) (logDeriv N s) (E s) (Es s)) t =
        logDeriv w t - α * deriv (logDeriv N) t / (L - α * logDeriv N t) - (deriv R t - ρ) ∧
      deriv R t - logDeriv w t = ρ -
        logDeriv (fun s => problem105Share σ α L (w s) (logDeriv N s) (E s) (Es s)) t -
        α * deriv (logDeriv N) t / (L - α * logDeriv N t) := by
  obtain ⟨hN, hw, hE, hX⟩ := h.hasDerivAt ht (hR t ht).hasDerivAt
  obtain ⟨-, -, hEs, -⟩ := h.symm.hasDerivAt ht (hR t ht).hasDerivAt
  have hσ := h.home.sigma
  have hσ1 : 0 < σ - 1 := by linarith
  have hw0 := h.home.wage_pos t ht
  have hE0 := h.exp_pos t ht
  have hEs0 := h.exp_pos_foreign t ht
  have hXeq := (noSpillover_growthRates_solved h ht (hR t ht)).1
  have hX0 : 0 < L - α * logDeriv N t := hXeq ▸ h.production_pos ht
  -- `g = (L − X)/α` near `t`
  have hg : DifferentiableAt ℝ (logDeriv N) t := by
    refine ((hX.const_sub L).div_const α).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    have := (noSpillover_growthRates_solved h hs (hR s hs)).1
    have hα := h.home.alpha.ne'
    rw [this]
    field_simp
    ring
  have hs := problem_10_5_share_hasDerivAt (α := α) (L := L) hσ hw hg.hasDerivAt hE hEs hw0 hX0
    hE0 hEs0
  have hpos : 0 < problem105Share σ α L (w t) (logDeriv N t) (E t) (Es t) := by
    unfold problem105Share
    positivity
  have key : logDeriv (fun s => problem105Share σ α L (w s) (logDeriv N s) (E s) (Es s)) t =
      logDeriv w t - α * deriv (logDeriv N) t / (L - α * logDeriv N t) - (deriv R t - ρ) := by
    rw [logDeriv_apply, hs.deriv, mul_div_cancel_left₀ _ hpos.ne', ← hw.deriv, ← logDeriv_apply]
  exact ⟨hg, hs.differentiableAt, key, problem_10_5_realRate key⟩

/-- **Feenstra (1996) theorem**, pp. 356–357, for the equilibrium in levels. Let the paths form an
equilibrium without spillovers with `L > L*`, with a numeraire for which `R` is differentiable. If
`X̂ − X̂* → 0` and (a) `g → g_a`, the actual growth rates (logarithmic derivatives of `N`, `N*`,
`w`, `w*`, `p_y`, `p_y*`) have the limits (b) and (c) of `feenstra1996`. The relations
(10.36)–(10.38) and the differentiability of the paths are proved, not assumed. An equilibrium with
`L > L*` satisfying all these hypotheses exists for all parameter values:
`noSpilloverEquilibrium_exists`, `feenstra1996_exists` (module `TradeExistence`). -/
theorem feenstra1996_solved {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) (hL : Ls < L)
    (hR : ∀ s, a < s → DifferentiableAt ℝ R s)
    (hξ : Tendsto (fun t => logDeriv X t - logDeriv Xs t) atTop (𝓝 0))
    (ha : Tendsto (logDeriv N) atTop (𝓝 (spilloverGrowthRate σ α ρ L))) :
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
  -- the relations hold for `t > a`; read every path at `max t (a + 1)`, which is `t` eventually
  have hm : ∀ t : ℝ, a < max t (a + 1) := fun t => lt_max_of_lt_right (lt_add_one a)
  have hev : ∀ f : ℝ → ℝ, (fun t => f (max t (a + 1))) =ᶠ[atTop] f := fun f => by
    filter_upwards [eventually_ge_atTop (a + 1)] with t ht
    rw [max_eq_left ht]
  have hrel := fun t => equation_10_39_solved h (hm t) (hR _ (hm t))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := feenstra1996 (ρ := ρ)
    (g := fun t => logDeriv N (max t (a + 1))) (gs := fun t => logDeriv Ns (max t (a + 1)))
    (ω := fun t => logDeriv w (max t (a + 1)) - logDeriv ws (max t (a + 1)))
    (pd := fun t => logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) (max t (a + 1)) -
      logDeriv (fun s => noSpilloverFinalPrice σ (ws s) (Ns s)) (max t (a + 1)))
    (ξ := fun t => logDeriv X (max t (a + 1)) - logDeriv Xs (max t (a + 1)))
    h.home.sigma h.eta h.home.alpha hL (fun t => (hrel t).1) (fun t => (hrel t).2.1)
    (fun t => (hrel t).2.2.1) (hξ.congr' (hev _).symm) (ha.congr' (hev _).symm)
  exact ⟨h1.congr' (hev fun t => logDeriv N t - logDeriv Ns t), h2.congr' (hev _), h3,
    h4.congr' (hev fun t => logDeriv w t - logDeriv ws t), h5,
    h6.congr' (hev fun t => logDeriv (fun s => noSpilloverFinalPrice σ (w s) (N s)) t -
      logDeriv (fun s => noSpilloverFinalPrice σ (ws s) (Ns s)) t), h7⟩

/-- Feenstra, Problem 10.5(a), p. 370, and part (a) of the theorem, for the equilibrium in levels:
if `ṡ/s → 0` for the home share of world spending and `αġ/(L − αg) → 0`, then the home real
interest rate tends to `ρ` and `g → g_a`. With `feenstra1996_solved` this leaves only the
asymptotic hypotheses `ṡ/s → 0`, `αġ/(L − αg) → 0` and `X̂ − X̂* → 0`. -/
theorem problem_10_5_a_solved {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es)
    (hR : ∀ s, a < s → DifferentiableAt ℝ R s)
    (hs : Tendsto (logDeriv fun s => problem105Share σ α L (w s) (logDeriv N s) (E s) (Es s))
      atTop (𝓝 0))
    (hq : Tendsto (fun t => α * deriv (logDeriv N) t / (L - α * logDeriv N t)) atTop (𝓝 0)) :
    Tendsto (fun t => deriv R t - logDeriv w t) atTop (𝓝 ρ) ∧
      Tendsto (logDeriv N) atTop (𝓝 (spilloverGrowthRate σ α ρ L)) := by
  have hm : ∀ t : ℝ, a < max t (a + 1) := fun t => lt_max_of_lt_right (lt_add_one a)
  have hev : ∀ f : ℝ → ℝ, (fun t => f (max t (a + 1))) =ᶠ[atTop] f := fun f => by
    filter_upwards [eventually_ge_atTop (a + 1)] with t ht
    rw [max_eq_left ht]
  obtain ⟨h1, h2⟩ := problem_10_5_a (ρ := ρ) (L := L)
    (g := fun t => logDeriv N (max t (a + 1)))
    (r := fun t => deriv R (max t (a + 1)) - logDeriv w (max t (a + 1)))
    h.home.sigma h.home.alpha
    (fun t => (noSpillover_growthRates_solved h (hm t) (hR _ (hm t))).2.1)
    (fun t => (problem_10_5_share_hasDerivAt_solved h hR (hm t)).2.2.2) (hs.congr' (hev _).symm)
    (hq.congr' (hev _).symm)
  exact ⟨h1.congr' (hev fun t => deriv R t - logDeriv w t), h2.congr' (hev _)⟩

/-! ### An equilibrium -/

/-- With equal prices each final good gets half of expenditure: demand is `E/(2p)`. -/
theorem spilloverDemand_equal {η p E : ℝ} (hη : 1 < η) (hp : 0 < p) :
    spilloverDemand η p p E p = E / (2 * p) := by
  have h1 : 1 - η ≠ 0 := by linarith
  have hP : spilloverPriceIndex η p p = (2 : ℝ) ^ (1 / (1 - η)) * p := by
    unfold spilloverPriceIndex
    rw [← two_mul, Real.mul_rpow two_pos.le (rpow_nonneg hp.le _), ← rpow_mul hp.le,
      mul_one_div_cancel h1, rpow_one]
  have h2 : (0 : ℝ) < 2 ^ (1 / (1 - η)) := rpow_pos_of_pos two_pos _
  have h3 : ((2 : ℝ) ^ (1 / (1 - η))) ^ η = 2 ^ (1 / (1 - η)) * 2⁻¹ := by
    rw [← rpow_mul two_pos.le, ← rpow_neg_one, ← rpow_add two_pos]
    congr 1
    field_simp
    ring
  have h4 : p / ((2 : ℝ) ^ (1 / (1 - η)) * p) = (2 ^ (1 / (1 - η)))⁻¹ := by field_simp
  unfold spilloverDemand
  rw [hP, h4, inv_rpow h2.le, rpow_neg h2.le, inv_inv, h3]
  field_simp

/-- Non-vacuity of `NoSpilloverEquilibrium` and of the theorems about it: two equal countries on the
autarky balanced growth path, `w = w* = 1`, `N = N* = N₀e^{gt}`, `g = g_a`, `X = X* = L − αg`,
`E = E* = σX/(σ − 1)`, `R = ρt`. (For `L > L*` there is no balanced growth path,
`feenstra1996_no_steadyState`, and no equilibrium in closed form is given here.) -/
theorem noSpilloverEquilibrium_instance {σ η α L ρ N0 a : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hN0 : 0 < N0) (hρ : 0 < ρ) (hL : (σ - 1) * ρ < L / α) :
    NoSpilloverEquilibrium σ η α ρ L L a (fun τ => ρ * τ) (fun _ => 1) (fun _ => 1)
      (fun s => N0 * Real.exp (spilloverGrowthRate σ α ρ L * s))
      (fun s => N0 * Real.exp (spilloverGrowthRate σ α ρ L * s))
      (fun _ => L - α * spilloverGrowthRate σ α ρ L) (fun _ => L - α * spilloverGrowthRate σ α ρ L)
      (fun _ => σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1))
      (fun _ => σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1)) := by
  have hV := autarkyPath_bgp (a := a) hσ hα hN0 hρ hL
  have hσ1 : 0 < σ - 1 := by linarith
  have hL0 : 0 < L := by
    have : 0 < L / α := lt_trans (by positivity) hL
    exact (div_pos_iff_of_pos_right hα).1 this
  have hX : 0 < L - α * spilloverGrowthRate σ α ρ L :=
    varietyGrowth_production_labour_pos hσ hα hL0 hρ.le
  have hE : 0 < σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1) := by positivity
  have hmk : ∀ N : ℝ, 0 < N → N ^ (1 / (σ - 1)) * (L - α * spilloverGrowthRate σ α ρ L) =
      noSpilloverWorldDemand σ η 1 N 1 N (σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1))
        (σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1)) := by
    intro N hN
    rw [noSpilloverWorldDemand_eq, spilloverDemand_equal hη
      (noSpilloverFinalPrice_pos hσ one_pos hN)]
    have := (rpow_pos_of_pos hN (1 / (σ - 1))).ne'
    unfold noSpilloverFinalPrice
    field_simp
    ring
  have heu : ∃ lam, ∀ s, a < s →
      Real.exp (-ρ * s) / (σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1)) =
        lam * Real.exp (-(ρ * s)) :=
    ⟨(σ * (L - α * spilloverGrowthRate σ α ρ L) / (σ - 1))⁻¹, fun s _ => by
      rw [neg_mul, div_eq_inv_mul]⟩
  exact ⟨hV, hV, hη, fun _ _ => hE, fun _ _ => hE, heu, heu,
    fun s _ => hmk _ (by positivity), fun s _ => hmk _ (by positivity)⟩

/-! ### Why the numeraire must be a differentiable one -/

/-- The price index (10.31) is homogeneous of degree one. -/
theorem spilloverPriceIndex_smul {η k p q : ℝ} (hη : 1 < η) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) :
    spilloverPriceIndex η (k * p) (k * q) = k * spilloverPriceIndex η p q := by
  have h1 : 1 - η ≠ 0 := by linarith
  unfold spilloverPriceIndex
  rw [Real.mul_rpow hk.le hp.le, Real.mul_rpow hk.le hq.le, ← mul_add,
    Real.mul_rpow (rpow_nonneg hk.le _) (add_nonneg (rpow_nonneg hp.le _) (rpow_nonneg hq.le _)),
    ← rpow_mul hk.le, mul_one_div_cancel h1, rpow_one]

/-- World demand is homogeneous of degree zero in wages and expenditures. -/
theorem noSpilloverWorldDemand_smul {σ η k w N w' N' E E' : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hk : 0 < k) (hw : 0 < w) (hN : 0 < N) (hw' : 0 < w') (hN' : 0 < N') :
    noSpilloverWorldDemand σ η (k * w) N (k * w') N' (k * E) (k * E') =
      noSpilloverWorldDemand σ η w N w' N' E E' := by
  have e : ∀ u M : ℝ, noSpilloverFinalPrice σ (k * u) M = k * noSpilloverFinalPrice σ u M := by
    intro u M
    unfold noSpilloverFinalPrice
    ring
  have hp := noSpilloverFinalPrice_pos hσ hw hN
  have hq := noSpilloverFinalPrice_pos hσ hw' hN'
  unfold noSpilloverWorldDemand spilloverDemand
  rw [e, e, spilloverPriceIndex_smul hη hk hp hq, mul_div_mul_left _ _ hk.ne',
    mul_div_mul_left _ _ hk.ne', mul_div_mul_left _ _ hk.ne']

/-- One economy in another numeraire: if nominal variables are multiplied by `k(s) > 0` and
`R` is raised by `ln k`, the levels equations still hold. -/
theorem VarietyEconomy.rescale {σ α L a : ℝ} {R w N X k : ℝ → ℝ}
    (h : VarietyEconomy σ α L a R w N X) (hk : ∀ s, 0 < k s) :
    VarietyEconomy σ α L a (fun s => R s + Real.log (k s)) (fun s => k s * w s) N X := by
  refine ⟨h.sigma, h.alpha, fun s hs => mul_pos (hk s) (h.wage_pos s hs), h.variety_pos,
    fun s hs => ?_, ?_, h.variety, h.variety_int⟩
  · have hv := h.value s hs
    have e : growthPathsValue (fun s => R s + Real.log (k s))
        (fun τ => k τ * w τ * (X τ / N τ) / (σ - 1)) s =
        k s * growthPathsValue R (fun τ => w τ * (X τ / N τ) / (σ - 1)) s := by
      unfold growthPathsValue
      rw [← integral_const_mul]
      congr 1
      funext τ
      rw [show -(R τ + Real.log (k τ) - (R s + Real.log (k s))) =
        -(R τ - R s) + Real.log (k s) + -Real.log (k τ) by ring, Real.exp_add, Real.exp_add,
        Real.exp_neg (Real.log (k τ)), Real.exp_log (hk s), Real.exp_log (hk τ)]
      have := (hk τ).ne'
      field_simp
    rw [e, hv]
    ring
  · refine h.value_int.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (k τ)), Real.exp_log (hk τ)]
    have := (hk τ).ne'
    field_simp

/-- The numeraire is arbitrary: an equilibrium stays one when all nominal variables are multiplied
by any path `k(s) > 0` and `R` is raised by `ln k`. Hence the levels equations cannot make nominal
paths differentiable by themselves, and some assumption on the numeraire is needed. -/
theorem NoSpilloverEquilibrium.rescale {σ η α ρ L Ls a : ℝ} {R w ws N Ns X Xs E Es k : ℝ → ℝ}
    (h : NoSpilloverEquilibrium σ η α ρ L Ls a R w ws N Ns X Xs E Es) (hk : ∀ s, 0 < k s) :
    NoSpilloverEquilibrium σ η α ρ L Ls a (fun s => R s + Real.log (k s)) (fun s => k s * w s)
      (fun s => k s * ws s) N Ns X Xs (fun s => k s * E s) (fun s => k s * Es s) := by
  have heu : ∀ F : ℝ → ℝ, (∃ lam, ∀ s, a < s → Real.exp (-ρ * s) / F s = lam * Real.exp (-R s)) →
      ∃ lam, ∀ s, a < s → Real.exp (-ρ * s) / (k s * F s) =
        lam * Real.exp (-(R s + Real.log (k s))) := by
    rintro F ⟨lam, hl⟩
    refine ⟨lam, fun s hs => ?_⟩
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (k s)), Real.exp_log (hk s), ← mul_assoc,
      ← hl s hs, div_mul_eq_div_div_swap, div_eq_mul_inv (Real.exp (-ρ * s) / F s)]
  refine ⟨h.home.rescale hk, h.foreign.rescale hk, h.eta,
    fun s hs => mul_pos (hk s) (h.exp_pos s hs),
    fun s hs => mul_pos (hk s) (h.exp_pos_foreign s hs),
    heu E h.euler, heu Es h.euler_foreign, fun s hs => ?_, fun s hs => ?_⟩
  · rw [h.market s hs, noSpilloverWorldDemand_smul h.home.sigma h.eta (hk s) (h.home.wage_pos s hs)
      (h.home.variety_pos s hs) (h.foreign.wage_pos s hs) (h.foreign.variety_pos s hs)]
  · rw [h.market_foreign s hs, noSpilloverWorldDemand_smul h.home.sigma h.eta (hk s)
      (h.foreign.wage_pos s hs) (h.foreign.variety_pos s hs) (h.home.wage_pos s hs)
      (h.home.variety_pos s hs)]

/-- The hypothesis that `R` is differentiable cannot be dropped: with a numeraire that has a kink
(`k(s) = 1 + |s − 1|`) there is an equilibrium whose wage is not differentiable at `t = 1`
(`σ = η = 2`, `α = 1`, `ρ = 1`, `L = L* = 2`). -/
theorem noSpillover_numeraire_needed :
    ∃ R w ws N Ns X Xs E Es : ℝ → ℝ, NoSpilloverEquilibrium 2 2 1 1 2 2 0 R w ws N Ns X Xs E Es ∧
      ¬ DifferentiableAt ℝ w 1 := by
  have h := (noSpilloverEquilibrium_instance (σ := 2) (η := 2) (α := 1) (L := 2) (ρ := 1)
    (N0 := 1) (a := 0) one_lt_two one_lt_two one_pos one_pos one_pos (by norm_num)).rescale
    (k := fun s => 1 + |s - 1|) (fun s => by positivity)
  refine ⟨_, _, _, _, _, _, _, _, _, h, fun hd => ?_⟩
  have h1 : DifferentiableAt ℝ (fun s : ℝ => |s - 1|) 1 := by
    have := hd.sub_const 1
    simpa using this
  have h2 : DifferentiableAt ℝ (fun s : ℝ => |s|) 0 := by
    have h3 : DifferentiableAt ℝ (fun s : ℝ => |s - 1|) (0 + 1) := by simpa using h1
    have := h3.comp (0 : ℝ) (f := fun s : ℝ => s + 1) (by fun_prop)
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero h2

end Feenstra.TradeEndogenousGrowth
