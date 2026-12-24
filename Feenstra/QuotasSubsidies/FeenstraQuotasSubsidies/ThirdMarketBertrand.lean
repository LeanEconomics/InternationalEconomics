/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.ThirdMarketCournot

/-! # Export subsidies with a Bertrand duopoly in a third market; the Brander–Spencer /
Eaton–Grossman theorem

Feenstra, Chapter 8, "Bertrand Duopoly", pp. 289–291, (8.29)–(8.32), Figures 8.10–8.11, and the
Theorem (Brander and Spencer 1985; Eaton and Grossman 1986), p. 291.

The home firm sets price `p`, the foreign firm `p*`; home sales are `x(p, p*)`, cost `C(x)`, and the
home firm receives `p + s` per unit.

* `thirdMarketBertrandProfit` (8.29); `equation_8_30`: the first-order condition
  `x + (p + s)x_p - C'(x)x_p = 0` at a local profit maximum.
* `equation_8_31`: along the home reaction curve, `dp/ds = -x_p/π_pp < 0`.
* `equation_8_32`: welfare `W = (p + s)x - C - sx = px - C`.
* `thirdMarketBertrand_stability_of_elasticities`: the book's reaction-curve conditions
  `r_{p*} p*/p < 1` and `r*_p p/p* < 1` (p. 289) give stability `r' r*' < 1`.
* `thirdMarketBertrand_equilibrium_dp_ds`: at the equilibrium, `dp/ds = -x_p/(π_pp(1 - r' r*'))`,
  negative under `x_p < 0`, `π_pp < 0` and stability.
* `eatonGrossman_bertrand`: part (b) of the theorem, with upward-sloping foreign reaction curve,
  stability and `π_{p*} = (p - C')x_{p*} > 0`: a small subsidy lowers welfare and a small export
  tax raises it.
* `branderSpencerEatonGrossman`: the theorem of p. 291, (a) and (b) together, with the
  slope conditions that the printed statement omits.
* Linear instance `x = a - p + d p*` with cost `cx`: `eatonGrossman_bertrand_instance` checks the
  hypotheses of `eatonGrossman_bertrand` and draws its conclusion.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology

/-- Home profit from exports to the third market under Bertrand competition with a specific
subsidy `s`, Feenstra (8.29), p. 289: `π = (p + s)x(p, p*) - C[x(p, p*)]`. -/
def thirdMarketBertrandProfit (x : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s p ps : ℝ) : ℝ :=
  (p + s) * x p ps - C (x p ps)

/-- Home welfare, Feenstra (8.32), p. 290: subsidised profit minus the subsidy cost `s x`. -/
def thirdMarketBertrandWelfare (x : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s p ps : ℝ) : ℝ :=
  thirdMarketBertrandProfit x C s p ps - s * x p ps

/-- Feenstra (8.30), p. 289: at a local maximum of profit (8.29) in `p`,
`π_p = x(p, p*) + (p + s)x_p - C'(x)x_p = 0`. -/
theorem equation_8_30 {x : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {s ps p0 xp c' : ℝ}
    (hmax : IsLocalMax (fun p => thirdMarketBertrandProfit x C s p ps) p0)
    (hx : HasDerivAt (fun p => x p ps) xp p0) (hC : HasDerivAt C c' (x p0 ps)) :
    x p0 ps + (p0 + s) * xp - c' * xp = 0 := by
  have hd : HasDerivAt (fun p => thirdMarketBertrandProfit x C s p ps)
      (1 * x p0 ps + (p0 + s) * xp - c' * xp) p0 :=
    (((hasDerivAt_id p0).add_const s).mul hx).sub (hC.comp p0 hx)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra (8.31), p. 290: along the home reaction curve `p = r(p*, s)` (foreign price fixed)
the first-order condition (8.30) reads `φ(p(s)) + s ψ(p(s)) = 0`, where `φ` is the un-subsidised
marginal profit and `ψ = x_p`. With `π_pp = φ' + s ψ'` (the derivative of (8.30) in `p`),
`dp/ds = -x_p/π_pp`, negative when `x_p < 0` and `π_pp < 0`. -/
theorem equation_8_31 {φ ψ p : ℝ → ℝ} {s0 p' φ' ψ' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 s0, φ (p s) + s * ψ (p s) = 0) (hp : HasDerivAt p p' s0)
    (hφ : HasDerivAt φ φ' (p s0)) (hψ : HasDerivAt ψ ψ' (p s0))
    (hxp : ψ (p s0) < 0) (hsoc : φ' + s0 * ψ' < 0) :
    p' = -ψ (p s0) / (φ' + s0 * ψ') ∧ p' < 0 := by
  have hg : HasDerivAt (fun s => φ (p s) + s * ψ (p s))
      (φ' * p' + (1 * ψ (p s0) + s0 * (ψ' * p'))) s0 :=
    (hφ.comp s0 hp).add ((hasDerivAt_id s0).mul (hψ.comp s0 hp))
  have h0 : HasDerivAt (fun s => φ (p s) + s * ψ (p s)) 0 s0 :=
    (hasDerivAt_const s0 (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  have hp' : p' = -ψ (p s0) / (φ' + s0 * ψ') := by
    rw [eq_div_iff hsoc.ne]
    linarith
  refine ⟨hp', ?_⟩
  rw [hp']
  exact div_neg_of_pos_of_neg (by linarith) hsoc

/-- Feenstra (8.32), p. 290: welfare equals the un-subsidised profit,
`(p + s)x - C(x) - sx = px - C(x)`. -/
theorem equation_8_32 (x : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s p ps : ℝ) :
    thirdMarketBertrandWelfare x C s p ps = thirdMarketBertrandProfit x C 0 p ps := by
  unfold thirdMarketBertrandWelfare thirdMarketBertrandProfit
  ring

/-- Feenstra p. 289: the reaction-curve conditions `r_{p*}·p*/p < 1` and `r*_p·p/p* < 1`, with
both curves upward sloping, imply the stability condition `r' r*' < 1`. -/
theorem thirdMarketBertrand_stability_of_elasticities {p ps r' rs' : ℝ} (hp : 0 < p)
    (hps : 0 < ps) (hr : 0 < r') (hrs : 0 < rs') (he : r' * ps / p < 1) (hes : rs' * p / ps < 1) :
    r' * rs' < 1 := by
  have h1 : 0 < r' * ps / p := by positivity
  have h2 : 0 < rs' * p / ps := by positivity
  have hprod : r' * ps / p * (rs' * p / ps) = r' * rs' := by
    field_simp
  have : r' * ps / p * (rs' * p / ps) < 1 := by nlinarith
  linarith

/-- Feenstra pp. 289–290, the equilibrium response to the subsidy. The home first-order condition
(8.30) is `Ψ(p, p*) + s X(p, p*) = 0` (`Ψ` the un-subsidised marginal profit, `X = x_p`), with
`π_pp = Ψ'(1,0)` and home reaction slope `r' = -Ψ'(0,1)/Ψ'(1,0)`; the foreign firm stays on its
reaction curve `p* = r*(p)`. Then at `s = 0`, `dp/ds = -x_p/(π_pp(1 - r' r*'))`, negative when
`x_p < 0`, `π_pp < 0` and `r' r*' < 1`. -/
theorem thirdMarketBertrand_equilibrium_dp_ds {Ψ X : ℝ × ℝ → ℝ} {Ψ' X' : ℝ × ℝ →L[ℝ] ℝ}
    {p ps rs : ℝ → ℝ} {p' rs' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 0, Ψ (p s, ps s) + s * X (p s, ps s) = 0)
    (hreact : ∀ s, ps s = rs (p s)) (hp : HasDerivAt p p' 0) (hrs : HasDerivAt rs rs' (p 0))
    (hΨ : HasFDerivAt Ψ Ψ' (p 0, ps 0)) (hX : HasFDerivAt X X' (p 0, ps 0))
    (hxp : X (p 0, ps 0) < 0) (hsoc : Ψ' (1, 0) < 0)
    (hstab : -Ψ' (0, 1) / Ψ' (1, 0) * rs' < 1) :
    p' = -X (p 0, ps 0) / (Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs')) ∧ p' < 0 := by
  have hc := thirdMarket_path_hasDerivAt hreact hp hrs
  have hΨc := hΨ.comp_hasDerivAt (x := 0) (f := fun s => (p s, ps s)) hc
  have hXc := hX.comp_hasDerivAt (x := 0) (f := fun s => (p s, ps s)) hc
  have hg : HasDerivAt (fun s => Ψ (p s, ps s) + s * X (p s, ps s))
      (Ψ' (p', rs' * p') + (1 * X (p 0, ps 0) + 0 * X' (p', rs' * p'))) 0 :=
    hΨc.add ((hasDerivAt_id (0 : ℝ)).mul hXc)
  have h0 : HasDerivAt (fun s => Ψ (p s, ps s) + s * X (p s, ps s)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  rw [thirdMarket_clm_apply] at he
  have hne : Ψ' (1, 0) ≠ 0 := hsoc.ne
  have hbr : Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs') = Ψ' (1, 0) + Ψ' (0, 1) * rs' := by
    field_simp
    ring
  have hneg : Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs') < 0 :=
    mul_neg_of_neg_of_pos hsoc (by linarith)
  have hp' : p' = -X (p 0, ps 0) / (Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs')) := by
    rw [eq_div_iff hneg.ne, hbr]
    linarith
  refine ⟨hp', ?_⟩
  rw [hp']
  exact div_neg_of_pos_of_neg (by linarith) hneg

/-- **Theorem (Eaton and Grossman 1986), part (b)**, Feenstra p. 291, with the conditions of
pp. 289–290: Bertrand duopoly in a third market; `p(s)`, `p*(s)` the equilibrium prices, the
foreign firm on its reaction curve `p* = r*(p)` with `r*' > 0` (upward sloping); the home
first-order condition (8.30) `Ψ(p, p*) + s x_p = 0` with `Ψ = ∂π/∂p` (so `π'(1,0) = Ψ` at the
free-trade point); `x_p < 0`; `π_pp < 0`; stability `r' r*' < 1`; and
`π_{p*} = (p - C')x_{p*} > 0`. Then welfare (8.32) falls with a small subsidy and rises with a
small export tax: there is `ε > 0` with `W(s) < W(0)` for `0 < s < ε` and `W(0) < W(s)` for
`-ε < s < 0`. -/
theorem eatonGrossman_bertrand {x : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {Ψ X : ℝ × ℝ → ℝ}
    {Ψ' X' π' : ℝ × ℝ →L[ℝ] ℝ} {p ps rs : ℝ → ℝ} {p' rs' : ℝ}
    (hπ : HasFDerivAt (fun v : ℝ × ℝ => v.1 * x v.1 v.2 - C (x v.1 v.2)) π' (p 0, ps 0))
    (hpartial : π' (1, 0) = Ψ (p 0, ps 0))
    (hfoc : ∀ᶠ s in 𝓝 0, Ψ (p s, ps s) + s * X (p s, ps s) = 0)
    (hreact : ∀ s, ps s = rs (p s)) (hp : HasDerivAt p p' 0) (hrs : HasDerivAt rs rs' (p 0))
    (hΨ : HasFDerivAt Ψ Ψ' (p 0, ps 0)) (hX : HasFDerivAt X X' (p 0, ps 0))
    (hxp : X (p 0, ps 0) < 0) (hsoc : Ψ' (1, 0) < 0)
    (hstab : -Ψ' (0, 1) / Ψ' (1, 0) * rs' < 1) (hup : 0 < rs') (hstrat : 0 < π' (0, 1)) :
    p' < 0 ∧ ∃ ε > 0,
      (∀ s, 0 < s → s < ε → thirdMarketBertrandWelfare x C s (p s) (ps s) <
        thirdMarketBertrandWelfare x C 0 (p 0) (ps 0)) ∧
      (∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare x C 0 (p 0) (ps 0) <
        thirdMarketBertrandWelfare x C s (p s) (ps s)) := by
  have hp' := (thirdMarketBertrand_equilibrium_dp_ds hfoc hreact hp hrs hΨ hX hxp hsoc hstab).2
  have hfoc0 : π' (1, 0) = 0 := by
    rw [hpartial]
    have := hfoc.self_of_nhds
    simpa using this
  have hW := thirdMarketCournot_welfare_hasDerivAt hπ hfoc0 hreact hp hrs
  have hneg : π' (0, 1) * rs' * p' < 0 := mul_neg_of_pos_of_neg (mul_pos hstrat hup) hp'
  obtain ⟨ε, hε, h1, h2⟩ := thirdMarket_local_decrease hW hneg
  refine ⟨hp', ε, hε, fun s hs hsε => ?_, fun s hs hs0 => ?_⟩
  · have := h1 s hs (by linarith)
    simp only [equation_8_32, thirdMarketBertrandProfit]
    simpa using this
  · have := h2 s (by linarith) hs0
    simp only [equation_8_32, thirdMarketBertrandProfit]
    simpa using this

/-- **Theorem (Brander and Spencer 1985; Eaton and Grossman 1986)**, Feenstra p. 291, stated with
the reaction-curve slope conditions that the printed statement omits (they are given in the text
on pp. 286–290). (a) Under Cournot duopoly with downward-sloping reaction curves, stability,
the second-order condition and `p_{x*} < 0`, a small export subsidy raises home welfare.
(b) Under Bertrand duopoly with upward-sloping reaction curves, stability, `x_p < 0`, the
second-order condition and `π_{p*} > 0`, a small export tax raises home welfare. -/
theorem branderSpencerEatonGrossman
    -- Cournot data
    {p : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ} {Φ' π' : ℝ × ℝ →L[ℝ] ℝ}
    {x xs rs : ℝ → ℝ} {x' rs' : ℝ}
    (hπ : HasFDerivAt (fun v : ℝ × ℝ => p v.1 v.2 * v.1 - C v.1) π' (x 0, xs 0))
    (hpartial : π' (1, 0) = Φ (x 0, xs 0)) (hfoc : ∀ᶠ s in 𝓝 0, Φ (x s, xs s) + s = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0))
    (hΦ : HasFDerivAt Φ Φ' (x 0, xs 0)) (hsoc : Φ' (1, 0) < 0)
    (hstab : -Φ' (0, 1) / Φ' (1, 0) * rs' < 1) (hdown : rs' < 0) (hstrat : π' (0, 1) < 0)
    -- Bertrand data
    {xB : ℝ → ℝ → ℝ} {CB : ℝ → ℝ} {Ψ X : ℝ × ℝ → ℝ} {Ψ' X' πB' : ℝ × ℝ →L[ℝ] ℝ}
    {pB psB rsB : ℝ → ℝ} {pB' rsB' : ℝ}
    (hπB : HasFDerivAt (fun v : ℝ × ℝ => v.1 * xB v.1 v.2 - CB (xB v.1 v.2)) πB' (pB 0, psB 0))
    (hpartialB : πB' (1, 0) = Ψ (pB 0, psB 0))
    (hfocB : ∀ᶠ s in 𝓝 0, Ψ (pB s, psB s) + s * X (pB s, psB s) = 0)
    (hreactB : ∀ s, psB s = rsB (pB s)) (hpB : HasDerivAt pB pB' 0)
    (hrsB : HasDerivAt rsB rsB' (pB 0)) (hΨ : HasFDerivAt Ψ Ψ' (pB 0, psB 0))
    (hX : HasFDerivAt X X' (pB 0, psB 0)) (hxp : X (pB 0, psB 0) < 0) (hsocB : Ψ' (1, 0) < 0)
    (hstabB : -Ψ' (0, 1) / Ψ' (1, 0) * rsB' < 1) (hup : 0 < rsB') (hstratB : 0 < πB' (0, 1)) :
    (∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare p C 0 (x 0) (xs 0) <
        thirdMarketCournotWelfare p C s (x s) (xs s)) ∧
    (∃ ε > 0, ∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare xB CB 0 (pB 0) (psB 0) <
        thirdMarketBertrandWelfare xB CB s (pB s) (psB s)) := by
  refine ⟨(branderSpencer_cournot hπ hpartial hfoc hreact hx hrs hΦ hsoc hstab hdown hstrat).2,
    ?_⟩
  obtain ⟨-, ε, hε, -, h2⟩ := eatonGrossman_bertrand hπB hpartialB hfocB hreactB hpB hrsB hΨ hX
    hxp hsocB hstabB hup hstratB
  exact ⟨ε, hε, h2⟩

/-- Linear third-market demand for the home good under Bertrand competition,
`x(p, p*) = a - p + d p*`. -/
def thirdMarketBertrandLinX (a d : ℝ) (p ps : ℝ) : ℝ := a - p + d * ps

/-- Linear instance of `eatonGrossman_bertrand`: demand `x = a - p + d p*`, cost `cx`, symmetric
foreign reaction `r*(p) = (a + c + dp)/2`, with `0 < d < 1` and `0 ≤ c < a`. The equilibrium
home price is `p(s) = ((2 + d)(a + c) - 2s)/(4 - d²)`, the hypotheses of
`eatonGrossman_bertrand` hold, and so a small export tax raises home welfare. -/
theorem eatonGrossman_bertrand_instance {a c d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hc : 0 ≤ c)
    (hca : c < a) :
    ∃ ε > 0, ∀ s, -ε < s → s < 0 →
      thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) 0
          (((2 + d) * (a + c) - 2 * 0) / (4 - d ^ 2))
          ((a + c + d * (((2 + d) * (a + c) - 2 * 0) / (4 - d ^ 2))) / 2) <
        thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) s
          (((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2))
          ((a + c + d * (((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2))) / 2) := by
  set K := a + c with hK
  have h4 : 0 < 4 - d ^ 2 := by nlinarith
  set pf : ℝ → ℝ := fun s => ((2 + d) * K - 2 * s) / (4 - d ^ 2) with hpf
  set rf : ℝ → ℝ := fun q => (K + d * q) / 2 with hrf
  set P0 : ℝ × ℝ := (pf 0, rf (pf 0)) with hP0
  have hp : HasDerivAt pf (-2 / (4 - d ^ 2)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub ((2 + d) * K)).div_const
      (4 - d ^ 2)
    simpa [hpf, neg_div] using this
  have hrs : HasDerivAt rf (d / 2) (pf 0) := by
    have := (((hasDerivAt_id (pf 0)).const_mul d).const_add K).div_const 2
    simpa [hrf] using this
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P0)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P0)
  have hΨ : HasFDerivAt (fun v : ℝ × ℝ => a - 2 * v.1 + d * v.2 + c)
      (-(2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) P0 := by
    have := (((hasFDerivAt_const a _).sub (hfst.const_smul (2 : ℝ))).add
      (hsnd.const_smul d)).add_const c
    convert this using 1
    ext
    · simp
    · simp
  have hX : HasFDerivAt (fun _ : ℝ × ℝ => (-1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) P0 :=
    hasFDerivAt_const _ _
  have hlin : HasFDerivAt (fun v : ℝ × ℝ => a - v.1 + d * v.2)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) P0 := by
    have := ((hasFDerivAt_const a _).sub hfst).add (hsnd.const_smul d)
    convert this using 1
    ext
    · simp
    · simp
  have hπ : HasFDerivAt (fun v : ℝ × ℝ => v.1 * thirdMarketBertrandLinX a d v.1 v.2 -
        c * thirdMarketBertrandLinX a d v.1 v.2)
      ((a - P0.1 + d * P0.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (P0.1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) P0 := by
    have h := (hfst.sub_const c).mul hlin
    convert h using 1
    · funext v
      simp only [Pi.mul_apply, thirdMarketBertrandLinX]
      ring
    · ext
      · simp
        ring
      · simp
  have hfoc : ∀ᶠ s in 𝓝 (0 : ℝ),
      (fun v : ℝ × ℝ => a - 2 * v.1 + d * v.2 + c) (pf s, rf (pf s)) +
        s * (fun _ : ℝ × ℝ => (-1 : ℝ)) (pf s, rf (pf s)) = 0 := by
    refine Eventually.of_forall (fun s => ?_)
    simp only [hpf, hrf]
    field_simp
    rw [hK]
    ring
  have hstrat : 0 < ((a - P0.1 + d * P0.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (P0.1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (0, 1) := by
    have hp0 : pf 0 = K / (2 - d) := by
      simp only [hpf]
      have h2 : (2 : ℝ) - d ≠ 0 := by linarith
      field_simp
      ring
    simp only [hP0, hp0, add_apply, smul_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have h2 : 0 < 2 - d := by linarith
    have : c < K / (2 - d) := by
      rw [lt_div_iff₀ h2, hK]
      nlinarith
    have : 0 < K / (2 - d) - c := by linarith
    nlinarith
  obtain ⟨-, ε, hε, -, h2⟩ := eatonGrossman_bertrand (x := thirdMarketBertrandLinX a d)
    (C := fun q => c * q) (p := pf) (ps := fun s => rf (pf s)) (rs := rf) hπ
    (by simp [hP0]; ring) hfoc (fun _ => rfl) hp hrs hΨ hX
    (by norm_num) (by simp) (by simp; nlinarith) (by linarith) hstrat
  exact ⟨ε, hε, fun s hs hs0 => h2 s hs hs0⟩

end Feenstra.QuotasSubsidies
