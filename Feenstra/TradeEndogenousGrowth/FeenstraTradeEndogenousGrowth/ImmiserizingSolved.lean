/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.ImmiserizingGrowth
import FeenstraTwoSectorModels.SolutionPaths

/-!
# Immiserizing growth without assuming differentiable solutions (Feenstra, Ch. 10, pp. 343–346)

The module `ImmiserizingGrowth` takes the outputs `y₁(p, α)`, `y₂(p, α)` and the equilibrium price
path `P(α)` as differentiable. Here both are solved from the equations that define them.

* Primitives: a production frontier `y₂ = h(y₁, α)` (`SmoothFrontier`: open domain, strictly
  decreasing slope), quasi-linear utility `u(c₁) + c₂`, foreign import demand `m₁*(p)`.
* Outputs: `immiserizingSolved_foc`, `immiserizingSolved_supply_mono` (supply rises with the
  price), `immiserizingSolved_output_hasFDerivAt`, `immiserizingSolved_output2_hasFDerivAt`;
  the second-order condition is needed, `immiserizingSolved_output_needs_secondOrder`; hence
  `immiserizing_envelope_solved` and (10.7), `equation_10_7_solved`. With the envelope
  theorem alone, for a continuous maximiser: `equation_10_7_solved_envelope`.
* Demand: `immiserizingSolved_demand`.
* (10.10): `equation_10_10_solved` (every market-clearing price path is differentiable; its
  continuity is derived from monotone supply and demand) and `equation_10_10_solved_exists`.
* (10.8) and the theorem of Bhagwati (1958) from primitives and market clearing:
  `equation_10_8_solved`, `bhagwati_solved`.
* Instances: `immiserizing_example_solved` (the endowment economy, any market-clearing path) and
  `bhagwati_solved_instance` (an economy with production, `dW/dα = −2/3`), with
  `immiserizingFrontier`, `immiserizingFrontierPrice`, `immiserizingFrontierPrice_spec`.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology
open Feenstra.TwoSectorModels

/-- A smooth, strictly concave production frontier near the shift parameter `α`: `y₂ = h(y₁, a)`
for `y₁` in the open set `D`, with slope `hy = ∂h/∂y₁`, strictly decreasing in `y₁` for `a` near
`α` and continuous in `a` at `α`. -/
structure SmoothFrontier (h hy : ℝ × ℝ → ℝ) (D : Set ℝ) (α : ℝ) : Prop where
  isOpen : IsOpen D
  slope : ∀ᶠ a in 𝓝 α, ∀ y ∈ D, HasDerivAt (fun z => h (z, a)) (hy (y, a)) y
  anti : ∀ᶠ a in 𝓝 α, StrictAntiOn (fun y => hy (y, a)) D
  cont : ∀ y ∈ D, ContinuousAt (fun a => hy (y, a)) α

/-- An interior maximiser of revenue `py + H(y)` satisfies `H′(y) = −p`: the frontier's slope is
minus the relative price. -/
theorem immiserizingSolved_foc {H : ℝ → ℝ} {D : Set ℝ} {p y H' : ℝ} (hD : IsOpen D) (hy : y ∈ D)
    (hmax : IsMaxOn (fun z => p * z + H z) D y) (hH : HasDerivAt H H' y) : p + H' = 0 := by
  have hloc : IsLocalMax (fun z => p * z + H z) y := hmax.isLocalMax (hD.mem_nhds hy)
  have hd := ((hasDerivAt_id' y).const_mul p).add hH
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Outputs that maximise revenue rise with the price: if `y` is best at `p` and `y'` at
`p' ≥ p`, on the same frontier, then `y ≤ y'` when `p < p'`. -/
theorem immiserizingSolved_supply_mono {H : ℝ → ℝ} {D : Set ℝ} {p p' y y' : ℝ} (hy : y ∈ D)
    (hy' : y' ∈ D) (h : IsMaxOn (fun z => p * z + H z) D y)
    (h' : IsMaxOn (fun z => p' * z + H z) D y') (hp : p < p') : y ≤ y' := by
  have h1 : p * y' + H y' ≤ p * y + H y := h hy'
  have h2 : p' * y + H y ≤ p' * y' + H y' := h' hy
  nlinarith

/-- Feenstra, p. 343 (outputs as functions of `(p, α)`): on a smooth strictly concave frontier
with `∂²h/∂y₁² = hyy ≠ 0`, the revenue-maximising output `y₁(p, α)` is differentiable, with
`∂y₁/∂p = −1/hyy` and `∂y₁/∂α = −hyα/hyy`. Neither continuity nor differentiability of `y₁` is
assumed. -/
theorem immiserizingSolved_output_hasFDerivAt {h hy y1 : ℝ × ℝ → ℝ} {D : Set ℝ} {p α hyy hya : ℝ}
    (hF : SmoothFrontier h hy D α)
    (hmax : ∀ᶠ q in 𝓝 (p, α), y1 q ∈ D ∧ IsMaxOn (fun y => q.1 * y + h (y, q.2)) D (y1 q))
    (hd : HasFDerivAt hy (hyy • ContinuousLinearMap.fst ℝ ℝ ℝ +
      hya • ContinuousLinearMap.snd ℝ ℝ ℝ) (y1 (p, α), α)) (h0 : hyy ≠ 0) :
    HasFDerivAt y1 ((-1 / hyy) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-hya / hyy) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, α) := by
  have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (p, α)) (𝓝 α) := continuous_snd.continuousAt
  have hsol : ∀ᶠ q in 𝓝 (p, α),
      (fun v : (ℝ × ℝ) × ℝ => v.1.1 + hy (v.2, v.1.2)) (q, y1 q) = 0 := by
    filter_upwards [hmax, hsnd.eventually hF.slope] with q hq hs
    exact immiserizingSolved_foc hF.isOpen hq.1 hq.2 (hs _ hq.1)
  have hcont : ContinuousAt y1 (p, α) := by
    refine scalarPath_continuousAt_of_strictAntiOn
      (F := fun v : (ℝ × ℝ) × ℝ => v.1.1 + hy (v.2, v.1.2))
      (hF.isOpen.mem_nhds hmax.self_of_nhds.1) ?_ ?_ (hmax.mono fun q hq => hq.1) hsol
    · filter_upwards [hsnd.eventually hF.anti] with q hq a ha b hb hab
      exact add_lt_add_right (hq ha hb hab) _
    · intro y hyD
      have h2 : ContinuousAt (fun q : ℝ × ℝ => hy (y, q.2)) (p, α) :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ => q.2) (g := fun a => hy (y, a))
          (hF.cont y hyD) continuous_snd.continuousAt
      exact continuous_fst.continuousAt.add h2
  have hpath : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => (v.2, v.1.2))
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
      ((p, α), y1 (p, α)) :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_snd.comp _ hasFDerivAt_fst)
  have hG := (hasFDerivAt_fst.comp ((p, α), y1 (p, α)) hasFDerivAt_fst).add
    (HasFDerivAt.comp ((p, α), y1 (p, α)) (f := fun v : (ℝ × ℝ) × ℝ => (v.2, v.1.2)) hd hpath)
  have h := scalarPath_hasFDerivAt (F := fun v : (ℝ × ℝ) × ℝ => v.1.1 + hy (v.2, v.1.2)) hG
    (by simpa using h0) hcont hsol
  refine h.congr_fderiv ?_
  ext <;> simp <;> field_simp

/-- The second-order condition `hyy ≠ 0` cannot be dropped from
`immiserizingSolved_output_hasFDerivAt`: on the smooth, strictly concave frontier
`y₂ = −y₁ − y₁⁴` (net trade of good 1 around zero) the maximising output solves
`4y₁³ = p − 1`, and is not differentiable at `p = 1`, where `hyy = 0`. -/
theorem immiserizingSolved_output_needs_secondOrder :
    ∃ y1 : ℝ × ℝ → ℝ,
      SmoothFrontier (fun v => -v.1 - v.1 ^ 4) (fun v => -1 - 4 * v.1 ^ 3) univ 0 ∧
      (∀ q : ℝ × ℝ, IsMaxOn (fun y => q.1 * y + (-y - y ^ 4)) univ (y1 q)) ∧
      ¬ DifferentiableAt ℝ y1 (1, 0) := by
  have hcube : ∀ c : ℝ, ∃ z : ℝ, z ^ 3 = c := by
    have hpos : ∀ c : ℝ, 0 ≤ c → ∃ z : ℝ, z ^ 3 = c := fun c hc =>
      ⟨c ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow hc (by norm_num)⟩
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · obtain ⟨z, hz⟩ := hpos (-c) (by linarith)
      exact ⟨-z, by linear_combination -hz⟩
  choose z hz using hcube
  refine ⟨fun q => z ((q.1 - 1) / 4), ⟨isOpen_univ, Filter.Eventually.of_forall fun a y _ => ?_,
    Filter.Eventually.of_forall fun a x _ y _ hxy => ?_, fun y _ => continuousAt_const⟩,
    fun q y _ => ?_, fun hd => ?_⟩
  · refine ((hasDerivAt_id' y).neg.sub (hasDerivAt_pow 4 y)).congr_deriv ?_
    push_cast
    ring
  · have h3 : x ^ 3 < y ^ 3 := (Odd.strictMono_pow (by decide)) hxy
    simp only
    linarith
  · have h := hz ((q.1 - 1) / 4)
    set c := z ((q.1 - 1) / 4)
    have hq : q.1 = 1 + 4 * c ^ 3 := by linarith
    change q.1 * y + (-y - y ^ 4) ≤ q.1 * c + (-c - c ^ 4)
    rw [hq]
    nlinarith [mul_nonneg (sq_nonneg (y - c)) (add_nonneg (sq_nonneg (y + c)) (sq_nonneg c)),
      mul_nonneg (sq_nonneg (y - c)) (sq_nonneg c)]
  · have hp : DifferentiableAt ℝ (fun p : ℝ => z ((p - 1) / 4)) 1 :=
      DifferentiableAt.comp (1 : ℝ) (f := fun p : ℝ => ((p, 0) : ℝ × ℝ)) hd (by fun_prop)
    have h0 : z ((1 - 1) / 4) = 0 := by
      have := hz ((1 - 1) / 4)
      rw [sub_self, zero_div] at this ⊢
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have h1 := hp.hasDerivAt.pow 3
    rw [h0] at h1
    have h2 : HasDerivAt (fun p : ℝ => (p - 1) / 4) (1 / 4) 1 :=
      ((hasDerivAt_id' (1 : ℝ)).sub_const 1).div_const 4
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => hz ((p - 1) / 4)))
    norm_num at h3

/-- Feenstra, p. 343: the output of the importable, `y₂ = h(y₁(p, α), α)`, is differentiable, with
`∂y₂/∂p = −p ∂y₁/∂p` and `∂y₂/∂α = ∂h/∂α − p ∂y₁/∂α`. -/
theorem immiserizingSolved_output2_hasFDerivAt {h hy y1 : ℝ × ℝ → ℝ} {D : Set ℝ}
    {p α hyy hya h2 : ℝ} (hF : SmoothFrontier h hy D α)
    (hmax : ∀ᶠ q in 𝓝 (p, α), y1 q ∈ D ∧ IsMaxOn (fun y => q.1 * y + h (y, q.2)) D (y1 q))
    (hd : HasFDerivAt hy (hyy • ContinuousLinearMap.fst ℝ ℝ ℝ +
      hya • ContinuousLinearMap.snd ℝ ℝ ℝ) (y1 (p, α), α)) (h0 : hyy ≠ 0)
    (hh : DifferentiableAt ℝ h (y1 (p, α), α))
    (hha : HasDerivAt (fun a => h (y1 (p, α), a)) h2 α) :
    HasFDerivAt (fun q => h (y1 q, q.2)) ((p / hyy) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (h2 - p * (-hya / hyy)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, α) := by
  have hy1 := immiserizingSolved_output_hasFDerivAt hF hmax hd h0
  obtain ⟨hmem, hmx⟩ := hmax.self_of_nhds
  have hs := hF.slope.self_of_nhds _ hmem
  have hfoc := immiserizingSolved_foc hF.isOpen hmem hmx hs
  obtain ⟨e2, e1⟩ : (fderiv ℝ h (y1 (p, α), α)) (1, 0) = hy (y1 (p, α), α) ∧
      (fderiv ℝ h (y1 (p, α), α)) (0, 1) = h2 :=
    scalarPath_partials_eq hh.hasFDerivAt hs hha
  have hc := HasFDerivAt.comp (p, α) (f := fun q : ℝ × ℝ => (y1 q, q.2)) hh.hasFDerivAt
    (hy1.prodMk hasFDerivAt_snd)
  refine hc.congr_fderiv ?_
  have key : ∀ u v : ℝ, (fderiv ℝ h (y1 (p, α), α)) (u, v) = u * hy (y1 (p, α), α) + v * h2 := by
    intro u v
    rw [productivity_clm_apply, e2, e1]
    ring
  have hs' : hy (y1 (p, α), α) = -p := by linarith
  ext
  · simp [key, hs']; ring
  · simp [key, hs']; ring

/-- Feenstra, p. 343 (envelope step in (10.7)), with the outputs solved from the frontier:
`y₁(p, α)` and `y₂ = h(y₁, α)` are differentiable and `p ∂y₁/∂p + ∂y₂/∂p = 0`. -/
theorem immiserizing_envelope_solved {h hy y1 : ℝ × ℝ → ℝ} {D : Set ℝ} {p α hyy hya : ℝ}
    (hF : SmoothFrontier h hy D α)
    (hmax : ∀ᶠ q in 𝓝 (p, α), y1 q ∈ D ∧ IsMaxOn (fun y => q.1 * y + h (y, q.2)) D (y1 q))
    (hd : HasFDerivAt hy (hyy • ContinuousLinearMap.fst ℝ ℝ ℝ +
      hya • ContinuousLinearMap.snd ℝ ℝ ℝ) (y1 (p, α), α)) (h0 : hyy ≠ 0)
    (hh : DifferentiableAt ℝ h (y1 (p, α), α)) :
    ∃ D1 D2 : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt y1 D1 (p, α) ∧
      HasFDerivAt (fun q => h (y1 q, q.2)) D2 (p, α) ∧ p * D1 (1, 0) + D2 (1, 0) = 0 := by
  have hha : HasDerivAt (fun a => h (y1 (p, α), a))
      ((fderiv ℝ h (y1 (p, α), α)) (0, 1)) α :=
    hh.hasFDerivAt.comp_hasDerivAt α ((hasDerivAt_const α (y1 (p, α))).prodMk (hasDerivAt_id α))
  refine ⟨_, _, immiserizingSolved_output_hasFDerivAt hF hmax hd h0,
    immiserizingSolved_output2_hasFDerivAt hF hmax hd h0 hh hha, ?_⟩
  simp [div_eq_mul_inv]

/-- Feenstra, (10.7), p. 343, with the outputs solved from the frontier: GDP `G = py₁ + y₂`
has `dG = y₁dp + (p ∂y₁/∂α + ∂y₂/∂α)dα`, where `D₁`, `D₂` are the derivatives of the outputs, and
the coefficient of `dα` is the direct shift `∂h/∂α` of the frontier. -/
theorem equation_10_7_solved {h hy y1 : ℝ × ℝ → ℝ} {D : Set ℝ} {p α hyy hya h2 : ℝ}
    (hF : SmoothFrontier h hy D α)
    (hmax : ∀ᶠ q in 𝓝 (p, α), y1 q ∈ D ∧ IsMaxOn (fun y => q.1 * y + h (y, q.2)) D (y1 q))
    (hd : HasFDerivAt hy (hyy • ContinuousLinearMap.fst ℝ ℝ ℝ +
      hya • ContinuousLinearMap.snd ℝ ℝ ℝ) (y1 (p, α), α)) (h0 : hyy ≠ 0)
    (hh : DifferentiableAt ℝ h (y1 (p, α), α))
    (hha : HasDerivAt (fun a => h (y1 (p, α), a)) h2 α) :
    ∃ D1 D2 DG : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt y1 D1 (p, α) ∧
      HasFDerivAt (fun q => h (y1 q, q.2)) D2 (p, α) ∧
      HasFDerivAt (fun q : ℝ × ℝ => q.1 * y1 q + h (y1 q, q.2)) DG (p, α) ∧
      (∀ dp dα : ℝ, DG (dp, dα) = y1 (p, α) * dp + (p * D1 (0, 1) + D2 (0, 1)) * dα) ∧
      p * D1 (0, 1) + D2 (0, 1) = h2 := by
  have h1 := immiserizingSolved_output_hasFDerivAt hF hmax hd h0
  have h2' := immiserizingSolved_output2_hasFDerivAt hF hmax hd h0 hh hha
  refine ⟨_, _, _, h1, h2', (hasFDerivAt_fst.mul h1).add h2', fun dp dα => ?_, ?_⟩
  · simp; ring
  · simp

/-- Feenstra, (10.7), p. 343, by the envelope theorem alone: if `y₁(p, α)` is a *continuous*
maximiser of `py + h(y, α)` and `h` is strictly differentiable at the point, then GDP is
differentiable with `dG = y₁dp + (∂h/∂α)dα`. No concavity, no second-order condition, and no
differentiability of the outputs. -/
theorem equation_10_7_solved_envelope {h y1 : ℝ × ℝ → ℝ} {D : Set ℝ} {p α : ℝ}
    {Dh : ℝ × ℝ →L[ℝ] ℝ}
    (hmax : ∀ᶠ q in 𝓝 (p, α), y1 q ∈ D ∧ IsMaxOn (fun y => q.1 * y + h (y, q.2)) D (y1 q))
    (hcont : ContinuousAt y1 (p, α)) (hh : HasStrictFDerivAt h Dh (y1 (p, α), α)) :
    ∃ DG : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => q.1 * y1 q + h (y1 q, q.2)) DG (p, α) ∧
        ∀ dp dα : ℝ, DG (dp, dα) = y1 (p, α) * dp + Dh (0, 1) * dα := by
  have hpath : HasStrictFDerivAt (fun v : (ℝ × ℝ) × ℝ => (v.2, v.1.2))
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
      ((p, α), y1 (p, α)) :=
    hasStrictFDerivAt_snd.prodMk (hasStrictFDerivAt_snd.comp _ hasStrictFDerivAt_fst)
  have hΦ := ((hasStrictFDerivAt_fst.comp ((p, α), y1 (p, α)) hasStrictFDerivAt_fst).mul
    (hasStrictFDerivAt_snd (p := ((p, α), y1 (p, α))))).add
    (HasStrictFDerivAt.comp ((p, α), y1 (p, α)) (f := fun v : (ℝ × ℝ) × ℝ => (v.2, v.1.2)) hh
      hpath)
  obtain ⟨hm0, hx0⟩ := hmax.self_of_nhds
  have hG := envelopePath_hasFDerivAt (Φ := fun v : (ℝ × ℝ) × ℝ => v.1.1 * v.2 + h (v.2, v.1.2))
    hΦ hcont (hmax.mono fun q hq => hq.2 hm0) (hmax.mono fun q hq => hx0 hq.1)
  refine ⟨_, hG, fun dp dα => ?_⟩
  have e := productivity_clm_apply Dh 0 dα
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.snd_comp_inl, smul_zero, zero_add, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd'] at e ⊢
  rw [e]
  ring

/-- Feenstra, p. 344 (`c₁ = d₁(p)`): the demand that maximises `u(c) − pc`, with `u′` strictly
decreasing and `u″ ≠ 0`, satisfies `u′(c₁(p)) = p`, is strictly decreasing in `p`, and is
differentiable with `c₁′(p) = 1/u″`. -/
theorem immiserizingSolved_demand {u du c1 : ℝ → ℝ} {C Q : Set ℝ} (hC : IsOpen C) (hQ : IsOpen Q)
    (hu : ∀ c ∈ C, HasDerivAt u (du c) c) (hanti : StrictAntiOn du C)
    (hmax : ∀ p ∈ Q, c1 p ∈ C ∧ IsMaxOn (fun c => u c - p * c) C (c1 p)) :
    (∀ p ∈ Q, du (c1 p) = p) ∧ StrictAntiOn c1 Q ∧
      ∀ p ∈ Q, ∀ uu : ℝ, HasDerivAt du uu (c1 p) → uu ≠ 0 → HasDerivAt c1 (1 / uu) p := by
  have hfoc : ∀ p ∈ Q, du (c1 p) = p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmax p hp
    have hl : IsLocalMax (fun c => u c - p * c) (c1 p) := h2.isLocalMax (hC.mem_nhds h1)
    have := hl.hasDerivAt_eq_zero ((hu _ h1).sub ((hasDerivAt_id' (c1 p)).const_mul p))
    linarith
  refine ⟨hfoc, fun p hp q hq hpq => ?_, fun p hp uu huu h0 => ?_⟩
  · by_contra hle
    have := hanti.antitoneOn (hmax p hp).1 (hmax q hq).1 (not_lt.1 hle)
    rw [hfoc p hp, hfoc q hq] at this
    linarith
  · exact separablePath_hasDerivAt_of_strictAntiOn (s := fun q => q) (hC.mem_nhds (hmax p hp).1)
      hanti (by filter_upwards [hQ.mem_nhds hp] with q hq using (hmax q hq).1)
      (by filter_upwards [hQ.mem_nhds hp] with q hq using hfoc q hq) huu (hasDerivAt_id' p) h0

/-- Feenstra, (10.10), p. 345, with the equilibrium price solved from market clearing. On an open
set `Q` of prices let supply `y₁(·, a)` be nondecreasing, home demand `c₁` strictly decreasing and
foreign import demand `m₁*` nonincreasing, all differentiable at the initial equilibrium. Then
any price path in `Q` with `y₁(P, a) − c₁(P) = m₁*(P)` is differentiable, with
`P′ = (∂y₁/∂α)/[dm₁*/dp − (∂y₁/∂p − ∂c₁/∂p)]`. Neither continuity nor differentiability of `P` is
assumed. -/
theorem equation_10_10_solved {y1 : ℝ × ℝ → ℝ} {D1 : ℝ × ℝ →L[ℝ] ℝ} {c1 m P : ℝ → ℝ}
    {Q : Set ℝ} {α c1' m' : ℝ} (hQ : IsOpen Q) (hPQ : ∀ᶠ a in 𝓝 α, P a ∈ Q)
    (hsup : ∀ᶠ a in 𝓝 α, MonotoneOn (fun p => y1 (p, a)) Q) (hdem : StrictAntiOn c1 Q)
    (hfor : AntitoneOn m Q) (hcont : ∀ p ∈ Q, ContinuousAt (fun a => y1 (p, a)) α)
    (h1 : HasFDerivAt y1 D1 (P α, α)) (hc : HasDerivAt c1 c1' (P α)) (hm : HasDerivAt m m' (P α))
    (hclear : ∀ᶠ a in 𝓝 α, y1 (P a, a) - c1 (P a) = m (P a))
    (hden : m' - (D1 (1, 0) - c1') ≠ 0) :
    HasDerivAt P (D1 (0, 1) / (m' - (D1 (1, 0) - c1'))) α := by
  have hpath : HasFDerivAt (fun v : ℝ × ℝ => (v.2, v.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (α, P α) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hyF := HasFDerivAt.comp (α, P α) (f := fun v : ℝ × ℝ => (v.2, v.1)) h1 hpath
  have hcF := HasFDerivAt.comp (α, P α) (f := fun v : ℝ × ℝ => v.2) hc.hasFDerivAt hasFDerivAt_snd
  have hmF := HasFDerivAt.comp (α, P α) (f := fun v : ℝ × ℝ => v.2) hm.hasFDerivAt hasFDerivAt_snd
  have hα : HasDerivAt (fun a => y1 (P α, a)) (D1 (0, 1)) α :=
    h1.comp_hasDerivAt α ((hasDerivAt_const α (P α)).prodMk (hasDerivAt_id α))
  have hp : HasDerivAt (fun p => y1 (p, α)) (D1 (1, 0)) (P α) :=
    h1.comp_hasDerivAt (P α) ((hasDerivAt_id (P α)).prodMk (hasDerivAt_const (P α) α))
  have ha : HasDerivAt (fun a => y1 (P α, a) - c1 (P α) - m (P α)) (D1 (0, 1)) α :=
    (hα.sub_const _).sub_const _
  have hb : HasDerivAt (fun p => y1 (p, α) - c1 p - m p) (D1 (1, 0) - c1' - m') (P α) :=
    (hp.sub hc).sub hm
  have h := scalarPath_hasDerivAt_of_strictMonoOn
    (F := fun v : ℝ × ℝ => y1 (v.2, v.1) - c1 v.2 - m v.2) (D := Q) (p := P) (t₀ := α)
    (a := D1 (0, 1)) (b := D1 (1, 0) - c1' - m') (hQ.mem_nhds hPQ.self_of_nhds) ?_ ?_ hPQ ?_
    ((hyF.sub hcF).sub hmF).differentiableAt ha hb
    (fun h => hden (by linarith))
  · refine h.congr_deriv ?_
    rw [← div_neg]
    congr 1
    ring
  · filter_upwards [hsup] with a ha p hp q hq hpq
    have e1 := ha hp hq hpq.le
    have e2 := hdem hp hq hpq
    have e3 := hfor hp hq hpq.le
    simp only at e1 ⊢
    linarith
  · intro p hp
    exact ((hcont p hp).sub continuousAt_const).sub continuousAt_const
  · filter_upwards [hclear] with a ha
    linarith

/-- Feenstra, (10.10), p. 345, existence: if supply, demand and foreign import demand are `C¹` at an
initial equilibrium price `p₀` and `dm₁*/dp ≠ ∂y₁/∂p − ∂c₁/∂p`, there is a `C¹` equilibrium price
path through `p₀`, locally the only one, with the derivative (10.10). -/
theorem equation_10_10_solved_exists {y1 : ℝ × ℝ → ℝ} {D1 : ℝ × ℝ →L[ℝ] ℝ} {c1 m : ℝ → ℝ}
    {α p₀ c1' m' : ℝ} (hy : ContDiffAt ℝ 1 y1 (p₀, α)) (hcC : ContDiffAt ℝ 1 c1 p₀)
    (hmC : ContDiffAt ℝ 1 m p₀) (h1 : HasFDerivAt y1 D1 (p₀, α)) (hc : HasDerivAt c1 c1' p₀)
    (hm : HasDerivAt m m' p₀) (hclear : y1 (p₀, α) - c1 p₀ = m p₀)
    (hden : m' - (D1 (1, 0) - c1') ≠ 0) :
    ∃ P : ℝ → ℝ, P α = p₀ ∧ ContDiffAt ℝ 1 P α ∧
      HasDerivAt P (D1 (0, 1) / (m' - (D1 (1, 0) - c1'))) α ∧
      (∀ᶠ a in 𝓝 α, y1 (P a, a) - c1 (P a) = m (P a)) ∧
      ∀ᶠ v in 𝓝 (α, p₀), y1 (v.2, v.1) - c1 v.2 = m v.2 ↔ v.2 = P v.1 := by
  have hα : HasDerivAt (fun a => y1 (p₀, a)) (D1 (0, 1)) α :=
    h1.comp_hasDerivAt α ((hasDerivAt_const α p₀).prodMk (hasDerivAt_id α))
  have hp : HasDerivAt (fun p => y1 (p, α)) (D1 (1, 0)) p₀ :=
    h1.comp_hasDerivAt p₀ ((hasDerivAt_id p₀).prodMk (hasDerivAt_const p₀ α))
  have hC : ContDiffAt ℝ 1 (fun v : ℝ × ℝ => y1 (v.2, v.1) - c1 v.2 - m v.2) (α, p₀) :=
    ((ContDiffAt.comp (α, p₀) (f := fun v : ℝ × ℝ => (v.2, v.1)) hy
      (contDiffAt_snd.prodMk contDiffAt_fst)).sub
      (ContDiffAt.comp (α, p₀) (f := fun v : ℝ × ℝ => v.2) hcC contDiffAt_snd)).sub
      (ContDiffAt.comp (α, p₀) (f := fun v : ℝ × ℝ => v.2) hmC contDiffAt_snd)
  have ha : HasDerivAt (fun a => y1 (p₀, a) - c1 p₀ - m p₀) (D1 (0, 1)) α :=
    (hα.sub_const _).sub_const _
  have hb : HasDerivAt (fun p => y1 (p, α) - c1 p - m p) (D1 (1, 0) - c1' - m') p₀ :=
    (hp.sub hc).sub hm
  obtain ⟨P, h0, hPC, hPd, hsol, huniq⟩ := scalarPath_exists_real one_ne_zero hC
    (sub_eq_zero.2 hclear) ha hb (fun h => hden (by linarith))
  refine ⟨P, h0, hPC, hPd.congr_deriv ?_, hsol.mono fun a ha => by simp only at ha; linarith,
    huniq.mono fun v hv => ?_⟩
  · rw [← div_neg]
    congr 1
    ring
  · rw [← hv]
    constructor <;> intro h <;> linarith

/-- Feenstra, (10.8) and (10.10), pp. 344–345, with every endogenous function solved. Primitives: a
smooth strictly concave frontier `y₂ = h(y₁, α)`, quasi-linear utility `u(c₁) + c₂` and foreign
import demand `m₁*(p)`, nonincreasing. Outputs `y₁(p, a)` maximise GDP, consumption `c₁(p)`
maximises `u(c) − pc`, and the export market clears at `P(a)`. Then `P` is differentiable at `α`
with `P′ = (∂y₁/∂α)/[dm₁*/dp − (∂y₁/∂p − ∂c₁/∂p)]`, where `∂y₁/∂α = −hyα/hyy`, `∂y₁/∂p = −1/hyy`,
`∂c₁/∂p = 1/u″`; and welfare `u(c₁) − Pc₁ + (Py₁ + y₂)` has derivative `(y₁ − c₁)P′ + ∂h/∂α`. -/
theorem equation_10_8_solved {h hy y1 : ℝ × ℝ → ℝ} {D C Q : Set ℝ} {u du c1 m P : ℝ → ℝ}
    {α hyy hya h2 uu m' : ℝ} (hF : SmoothFrontier h hy D α) (hC : IsOpen C) (hQ : IsOpen Q)
    (hsup : ∀ᶠ a in 𝓝 α, ∀ p ∈ Q,
      y1 (p, a) ∈ D ∧ IsMaxOn (fun y => p * y + h (y, a)) D (y1 (p, a)))
    (hd : HasFDerivAt hy (hyy • ContinuousLinearMap.fst ℝ ℝ ℝ +
      hya • ContinuousLinearMap.snd ℝ ℝ ℝ) (y1 (P α, α), α)) (hyy0 : hyy < 0)
    (hh : DifferentiableAt ℝ h (y1 (P α, α), α))
    (hha : HasDerivAt (fun a => h (y1 (P α, α), a)) h2 α)
    (hu : ∀ c ∈ C, HasDerivAt u (du c) c) (hanti : StrictAntiOn du C)
    (hdem : ∀ p ∈ Q, c1 p ∈ C ∧ IsMaxOn (fun c => u c - p * c) C (c1 p))
    (huu : HasDerivAt du uu (c1 (P α))) (huu0 : uu < 0)
    (hfor : AntitoneOn m Q) (hm : HasDerivAt m m' (P α)) (hPQ : ∀ᶠ a in 𝓝 α, P a ∈ Q)
    (hclear : ∀ᶠ a in 𝓝 α, y1 (P a, a) - c1 (P a) = m (P a)) :
    m' - (-1 / hyy - 1 / uu) < 0 ∧
      HasDerivAt P (-hya / hyy / (m' - (-1 / hyy - 1 / uu))) α ∧
      HasDerivAt (fun a => u (c1 (P a)) - P a * c1 (P a) +
          (P a * y1 (P a, a) + h (y1 (P a, a), a)))
        ((y1 (P α, α) - c1 (P α)) * (-hya / hyy / (m' - (-1 / hyy - 1 / uu))) + h2) α := by
  have hPα : P α ∈ Q := hPQ.self_of_nhds
  have hmaxP : ∀ p ∈ Q, ∀ᶠ q in 𝓝 (p, α),
      y1 q ∈ D ∧ IsMaxOn (fun y => q.1 * y + h (y, q.2)) D (y1 q) := by
    intro p hp
    have e1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (p, α), q.1 ∈ Q :=
      continuous_fst.continuousAt.eventually (hQ.mem_nhds hp)
    have e2 := (continuous_snd.continuousAt (x := ((p, α) : ℝ × ℝ))).eventually hsup
    filter_upwards [e1, e2] with q h1 h2 using h2 q.1 h1
  obtain ⟨hfoc, hcanti, hcder⟩ := immiserizingSolved_demand hC hQ hu hanti hdem
  have hc := hcder _ hPα uu huu huu0.ne
  have h1 := immiserizingSolved_output_hasFDerivAt hF (hmaxP _ hPα) hd hyy0.ne
  have h2' := immiserizingSolved_output2_hasFDerivAt hF (hmaxP _ hPα) hd hyy0.ne hh hha
  -- foreign demand is nonincreasing, so `m' ≤ 0` and the denominator is negative
  have hm0 : m' ≤ 0 := by
    have := (hm.hasDerivWithinAt (s := Q)).derivWithin (hQ.uniqueDiffWithinAt hPα)
    rw [← this]
    exact hfor.derivWithin_nonpos
  have hneg : m' - (-1 / hyy - 1 / uu) < 0 := by
    have e1 : 0 < -1 / hyy := div_pos_of_neg_of_neg (by norm_num) hyy0
    have e2 : 1 / uu < 0 := div_neg_of_pos_of_neg one_pos huu0
    linarith
  -- continuity of supply in the shift parameter, from strict concavity
  have hcont : ∀ p ∈ Q, ContinuousAt (fun a => y1 (p, a)) α := by
    intro p hp
    refine scalarPath_continuousAt_of_strictAntiOn (F := fun v : ℝ × ℝ => p + hy (v.2, v.1))
      (hF.isOpen.mem_nhds (hsup.self_of_nhds p hp).1) ?_ ?_ (hsup.mono fun a ha => (ha p hp).1) ?_
    · filter_upwards [hF.anti] with a ha x hx y hy hxy
      exact add_lt_add_right (ha hx hy hxy) _
    · intro y hyD
      exact continuousAt_const.add (hF.cont y hyD)
    · filter_upwards [hsup, hF.slope] with a ha hs
      exact immiserizingSolved_foc hF.isOpen (ha p hp).1 (ha p hp).2 (hs _ (ha p hp).1)
  have hP := equation_10_10_solved hQ hPQ
    (by
      filter_upwards [hsup] with a ha p hp q hq hpq
      rcases hpq.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact immiserizingSolved_supply_mono (ha p hp).1 (ha q hq).1 (ha p hp).2 (ha q hq).2 hlt)
    hcanti hfor hcont h1 hc hm hclear (by simpa using hneg.ne)
  have hP' : HasDerivAt P (-hya / hyy / (m' - (-1 / hyy - 1 / uu))) α := by simpa using hP
  refine ⟨hneg, hP', ?_⟩
  -- indirect utility `v(p) = u(c₁(p)) − p c₁(p)` has `v′ = −c₁`
  have hv : HasDerivAt (fun p => u (c1 p) - p * c1 p) (-c1 (P α)) (P α) := by
    have e := ((hu _ (hdem _ hPα).1).comp (P α) hc).sub ((hasDerivAt_id' (P α)).mul hc)
    refine e.congr_deriv ?_
    rw [hfoc _ hPα]
    ring
  -- GDP along the price path, by the envelope form of (10.7)
  have hG := (hP'.mul (HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => ((P a, a) : ℝ × ℝ)) α h1
    (hP'.prodMk (hasDerivAt_id α)))).add (HasFDerivAt.comp_hasDerivAt
      (f := fun a : ℝ => ((P a, a) : ℝ × ℝ)) α h2' (hP'.prodMk (hasDerivAt_id α)))
  have hall := (hv.comp α hP').add hG
  refine hall.congr_deriv ?_
  simp
  ring

/-- **Feenstra, Theorem (Bhagwati 1958), p. 346, from primitives.** In the economy of
`equation_10_8_solved`, with a positive price, positive exports `x = y₁ − c₁` and growth that
raises GDP at constant prices (`G_α = ∂h/∂α > 0`), welfare is differentiable in `α` at equilibrium
and falls iff (10.12) holds: `sp/x + ε* < p(∂y₁/∂α)/G_α`, where `s = ∂y₁/∂p − ∂c₁/∂p` and
`ε* = −(dm₁*/dp)p/m₁*`; and it can fall only if foreign demand is inelastic (`ε* < 1`) or growth
lowers the output of the importable, `∂y₂/∂α = G_α − p ∂y₁/∂α < 0`. No endogenous function is
assumed differentiable or continuous. -/
theorem bhagwati_solved {h hy y1 : ℝ × ℝ → ℝ} {D C Q : Set ℝ} {u du c1 m P : ℝ → ℝ}
    {α hyy hya h2 uu m' : ℝ} (hF : SmoothFrontier h hy D α) (hC : IsOpen C) (hQ : IsOpen Q)
    (hsup : ∀ᶠ a in 𝓝 α, ∀ p ∈ Q,
      y1 (p, a) ∈ D ∧ IsMaxOn (fun y => p * y + h (y, a)) D (y1 (p, a)))
    (hd : HasFDerivAt hy (hyy • ContinuousLinearMap.fst ℝ ℝ ℝ +
      hya • ContinuousLinearMap.snd ℝ ℝ ℝ) (y1 (P α, α), α)) (hyy0 : hyy < 0)
    (hh : DifferentiableAt ℝ h (y1 (P α, α), α))
    (hha : HasDerivAt (fun a => h (y1 (P α, α), a)) h2 α)
    (hu : ∀ c ∈ C, HasDerivAt u (du c) c) (hanti : StrictAntiOn du C)
    (hdem : ∀ p ∈ Q, c1 p ∈ C ∧ IsMaxOn (fun c => u c - p * c) C (c1 p))
    (huu : HasDerivAt du uu (c1 (P α))) (huu0 : uu < 0)
    (hfor : AntitoneOn m Q) (hm : HasDerivAt m m' (P α)) (hPQ : ∀ᶠ a in 𝓝 α, P a ∈ Q)
    (hclear : ∀ᶠ a in 𝓝 α, y1 (P a, a) - c1 (P a) = m (P a))
    (hp0 : 0 < P α) (hx : 0 < m (P α)) (hG : 0 < h2) :
    ∃ W' : ℝ, HasDerivAt (fun a => u (c1 (P a)) - P a * c1 (P a) +
          (P a * y1 (P a, a) + h (y1 (P a, a), a))) W' α ∧
      (W' < 0 ↔ (-1 / hyy - 1 / uu) * P α / m (P α) + -m' * P α / m (P α) <
        P α * (-hya / hyy) / h2) ∧
      (W' < 0 → -m' * P α / m (P α) < 1 ∨ h2 - P α * (-hya / hyy) < 0) := by
  obtain ⟨hneg, -, hW⟩ := equation_10_8_solved hF hC hQ hsup hd hyy0 hh hha hu hanti hdem huu huu0
    hfor hm hPQ hclear
  have hs : 0 ≤ -1 / hyy - 1 / uu := by
    have e1 : 0 < -1 / hyy := div_pos_of_neg_of_neg (by norm_num) hyy0
    have e2 : 1 / uu < 0 := div_neg_of_pos_of_neg one_pos huu0
    linarith
  have e : P α * (-hya / hyy) + (h2 - P α * (-hya / hyy)) = h2 := by ring
  have hB := bhagwati (y1a := -hya / hyy) (y2a := h2 - P α * (-hya / hyy)) hp0 hx
    (by rw [e]; exact hG) hs hneg rfl
  rw [e] at hB
  rw [hclear.self_of_nhds] at hW
  exact ⟨_, hW, hB⟩

/-- Feenstra, (10.8) and (10.10) in the endowment economy of `immiserizing_example` (`y₁ = α`,
`y₂ = 1`, utility `ln c₁ + c₂`, `m₁* = 1`), for *any* positive price path that clears the market
near `α = 3/2`: the path is differentiable, `P′ = −4`, and welfare changes at rate `−2`. -/
theorem immiserizing_example_solved {P : ℝ → ℝ} (hP0 : ∀ᶠ a in 𝓝 (3 / 2 : ℝ), 0 < P a)
    (hclear : ∀ᶠ a in 𝓝 (3 / 2 : ℝ), a - (P a)⁻¹ = 1) :
    HasDerivAt P (-4) (3 / 2) ∧
      HasDerivAt (fun a => immiserizingWelfare (P a, P a * a + 1)) (-2) (3 / 2) := by
  have hPv : P (3 / 2) = 2 := by
    have h1 := hP0.self_of_nhds
    have h2 := hclear.self_of_nhds
    have h3 : (P (3 / 2))⁻¹ = 1 / 2 := by linarith
    rw [← inv_inv (P (3 / 2)), h3]
    norm_num
  have hc : HasDerivAt (fun p : ℝ => p⁻¹) (-(1 / 4)) (P (3 / 2)) := by
    rw [hPv]
    convert hasDerivAt_inv (two_ne_zero (α := ℝ)) using 1
    norm_num
  have hP : HasDerivAt P (-4) (3 / 2) := by
    have h := equation_10_10_solved (y1 := fun q : ℝ × ℝ => q.2) (c1 := fun p => p⁻¹)
      (m := fun _ => 1) (Q := Ioi 0) (m' := 0) isOpen_Ioi hP0
      (Filter.Eventually.of_forall fun a => monotoneOn_const)
      (fun p hp q _ hpq => inv_strictAnti₀ hp hpq) antitoneOn_const
      (fun _ _ => continuousAt_id) hasFDerivAt_snd hc (hasDerivAt_const _ _) hclear (by norm_num)
    refine h.congr_deriv ?_
    norm_num
  refine ⟨hP, ?_⟩
  have h := ((hP.log (by rw [hPv]; norm_num)).neg.add
    ((hP.mul (hasDerivAt_id' (3 / 2 : ℝ))).add_const 1)).sub_const 1
  refine h.congr_deriv ?_
  rw [hPv]
  norm_num

/-- The frontier `y₂ = 1 − 4(y₁ − α)²` of the production example: growth `α` shifts output towards
the exportable. -/
noncomputable def immiserizingFrontier (v : ℝ × ℝ) : ℝ := 1 - 4 * (v.1 - v.2) ^ 2

/-- The equilibrium export price in the production example: the positive root of
`P²/8 + (a − 1)P − 1 = 0`. -/
noncomputable def immiserizingFrontierPrice (a : ℝ) : ℝ := 4 * (√((a - 1) ^ 2 + 1 / 2) - (a - 1))

/-- The price of the production example is positive and clears the export market:
`(a + P/8) − 1/P = 1`. -/
theorem immiserizingFrontierPrice_spec (a : ℝ) : 0 < immiserizingFrontierPrice a ∧
    (a + immiserizingFrontierPrice a / 8) - (immiserizingFrontierPrice a)⁻¹ = 1 := by
  have hs : √((a - 1) ^ 2 + 1 / 2) ^ 2 = (a - 1) ^ 2 + 1 / 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < immiserizingFrontierPrice a := by
    have : a - 1 < √((a - 1) ^ 2 + 1 / 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    unfold immiserizingFrontierPrice
    linarith
  refine ⟨hpos, ?_⟩
  have hq : immiserizingFrontierPrice a ^ 2 / 8 + (a - 1) * immiserizingFrontierPrice a = 1 := by
    unfold immiserizingFrontierPrice
    linear_combination 2 * hs
  field_simp
  linear_combination 8 * hq

/-- Non-vacuity of `equation_10_8_solved` and `bhagwati_solved`: an economy with production in
which growth immiserizes. Frontier `y₂ = 1 − 4(y₁ − α)²`, utility `ln c₁ + c₂`, foreign import
demand `m₁* = 1`. Outputs are `y₁ = α + p/8`, demand is `c₁ = 1/p`; at `α = 5/4` the price is `2`,
it falls at rate `P′ = −8/3`, and welfare changes at rate `−8/3 + 2 = −2/3 < 0`. -/
theorem bhagwati_solved_instance :
    immiserizingFrontierPrice (5 / 4) = 2 ∧
      HasDerivAt immiserizingFrontierPrice (-(8 / 3)) (5 / 4) ∧
      HasDerivAt (fun a => Real.log ((immiserizingFrontierPrice a)⁻¹) -
          immiserizingFrontierPrice a * (immiserizingFrontierPrice a)⁻¹ +
          (immiserizingFrontierPrice a * (a + immiserizingFrontierPrice a / 8) +
            immiserizingFrontier (a + immiserizingFrontierPrice a / 8, a))) (-(2 / 3))
        (5 / 4) := by
  have hPv : immiserizingFrontierPrice (5 / 4) = 2 := by
    have : √((5 / 4 - 1 : ℝ) ^ 2 + 1 / 2) = 3 / 4 := by
      rw [show ((5 / 4 - 1 : ℝ) ^ 2 + 1 / 2) = (3 / 4) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [immiserizingFrontierPrice, this]
    norm_num
  have hF : SmoothFrontier immiserizingFrontier (fun v => -8 * (v.1 - v.2)) univ (5 / 4) := by
    refine ⟨isOpen_univ, Filter.Eventually.of_forall fun a y _ => ?_,
      Filter.Eventually.of_forall fun a x _ y _ hxy => ?_, fun y _ => by fun_prop⟩
    · have h := (((hasDerivAt_id' y).sub_const a).pow 2).const_mul 4 |>.const_sub 1
      refine h.congr_deriv ?_
      push_cast
      ring
    · simp only
      linarith
  have hd : HasFDerivAt (fun v : ℝ × ℝ => -8 * (v.1 - v.2))
      ((-8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun q : ℝ × ℝ => q.2 + q.1 / 8) (immiserizingFrontierPrice (5 / 4), 5 / 4), 5 / 4) := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub hasFDerivAt_snd).const_mul (-8 : ℝ)
      (x := ((fun q : ℝ × ℝ => q.2 + q.1 / 8) (immiserizingFrontierPrice (5 / 4), 5 / 4), 5 / 4))
    refine h.congr_fderiv ?_
    ext <;> simp
  have hha : HasDerivAt (fun a => immiserizingFrontier
      ((fun q : ℝ × ℝ => q.2 + q.1 / 8) (immiserizingFrontierPrice (5 / 4), 5 / 4), a)) 2
      (5 / 4) := by
    rw [hPv]
    have h := (((hasDerivAt_id' (5 / 4 : ℝ)).const_sub (5 / 4 + 2 / 8)).pow 2).const_mul 4
      |>.const_sub 1
    refine h.congr_deriv ?_
    norm_num
  have h := equation_10_8_solved (u := Real.log) (du := fun c => c⁻¹) (c1 := fun p => p⁻¹)
    (m := fun _ => 1) (m' := 0) (uu := -4) (C := Ioi 0) (Q := Ioi 0)
    (y1 := fun q : ℝ × ℝ => q.2 + q.1 / 8) (P := immiserizingFrontierPrice) hF isOpen_Ioi isOpen_Ioi
    (Filter.Eventually.of_forall fun a p _ => ⟨mem_univ _, fun y _ => ?_⟩) hd (by norm_num)
    (by unfold immiserizingFrontier; fun_prop) hha
    (fun c hc => Real.hasDerivAt_log (ne_of_gt hc)) (fun p hp q _ hpq => inv_strictAnti₀ hp hpq)
    (fun p hp => ⟨inv_pos.2 (mem_Ioi.1 hp), fun c hc => ?_⟩) ?_ (by norm_num) antitoneOn_const
    (hasDerivAt_const _ _)
    (Filter.Eventually.of_forall fun a => (immiserizingFrontierPrice_spec a).1)
    (Filter.Eventually.of_forall fun a => (immiserizingFrontierPrice_spec a).2)
  · refine ⟨hPv, h.2.1.congr_deriv (by norm_num), h.2.2.congr_deriv ?_⟩
    simp only [hPv]
    norm_num
  · simp only [immiserizingFrontier, mem_ofPred_eq]
    nlinarith [sq_nonneg (y - (a + p / 8))]
  · have hp' : (0 : ℝ) < p := hp
    have hc' : (0 : ℝ) < c := hc
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hp' hc')
    rw [Real.log_mul hp'.ne' hc'.ne'] at h1
    simp only [mem_ofPred_eq]
    rw [Real.log_inv, mul_inv_cancel₀ hp'.ne']
    linarith
  · rw [hPv]
    convert hasDerivAt_inv (inv_ne_zero (two_ne_zero (α := ℝ))) using 1
    norm_num

end Feenstra.TradeEndogenousGrowth
