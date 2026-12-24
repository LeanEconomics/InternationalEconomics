/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.CournotDuopoly
import FeenstraTariffsDumping.MonopolyPaths

/-!
# Cournot duopoly: equilibrium paths without assuming differentiability
(Feenstra, Ch. 7, pp. 224–227)

The comparative statics of `CournotDuopoly` with the differentiability of the reaction curves and of
the equilibrium path `(x(t), y(t))` proved from primitives. Marginal costs may carry any exogenous
differentiable shifters `s₁(t)`, `s₂(t)` (tariffs, or minus subsidies), so that the results can be
reused for export subsidies.

* One firm, given its rival's sales `y(t)`: `cournotReaction_hasDerivAt`, `cournotReaction_exists`;
  `problem_7_3_foreign_solved`, `problem_7_3_home_solved`, `cournotTariff_reaction_shift_solved`.
  Continuity of the reaction curve is derived from the second-order condition.
* Constant marginal costs: `cournotIndustry_hasDerivAt` (total sales), `equation_7_24a_solved`,
  `equation_7_24b_solved`, `cournotConstMC_hasDerivAt`, `cournotConstMC_exists`,
  `problem_7_4_b_constMC_solved`, and the welfare results `cournotTariff_small_tariff_gain_solved`
  and `cournotTariff_small_tariff_gain_exists` (from a free-trade equilibrium only). Continuity of
  the path is derived: total sales solve a strictly monotone equation.
* General costs: `cournotPath_hasDerivAt`, `cournotPath_exists` (implicit function theorem),
  `cournotTariff_totalDiff_solved`, `cournotTariff_totalDiff_exists`, `equation_7_3_prime_solved`,
  `problem_7_4_b_solved`. Here a *given* path is assumed continuous at `t₀` (not differentiable);
  the existence theorem supplies such a path and shows that it is locally the only equilibrium.
* Instances: `cournotTariff_small_tariff_gain_exists_example`,
  `cournotTariff_totalDiff_exists_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- For given rival sales `y`, the second-order condition makes a Cournot firm's marginal profit
strictly decreasing in its own sales `x`, where `x ∈ D` and `x + y ∈ Z`. -/
theorem cournotReaction_strictAntiOn {P dP d2P dCs d2Cs : ℝ → ℝ} {Z D : Set ℝ} {y k : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, x + y ∈ Z → 2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0) :
    StrictAntiOn (fun x => P (x + y) + x * dP (x + y) - (dCs x + k)) {x | x ∈ D ∧ x + y ∈ Z} :=
  strictAntiOn_of_hasDerivAt_neg (hDc.inter (hP.convex.translate_preimage_left y))
    (fun x hx => (cournotTariff_partials (dC := fun _ => 0) (y := y) (hP.hasDeriv _ hx.2)
      (hP.hasDeriv2 _ hx.2) (hdC x hx.1) (hasDerivAt_const _ 0)).1)
    fun x hx => hsoc x hx.1 hx.2

/-- Best response of a Cournot firm along exogenous differentiable paths of its rival's sales
`y(t)` and of a marginal-cost shifter `s(t)`: if the second-order condition holds for own sales in
the open interval `D` and rival sales near `y(t₀)`, and `x(t) ∈ D` solves the first-order condition
near `t₀`, then `x' = [s' - (p' + x p'') y']/(2p' + x p'' - C*'')`. Neither continuity nor
differentiability of `x` is assumed. -/
theorem cournotReaction_hasDerivAt {P dP d2P dCs d2Cs s xp yp : ℝ → ℝ} {Z D : Set ℝ} {t₀ s' y' : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ᶠ y in 𝓝 (yp t₀), ∀ x ∈ D, x + y ∈ Z →
      2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hs : HasDerivAt s s' t₀) (hy : HasDerivAt yp y' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, (xp t ∈ D ∧ xp t + yp t ∈ Z) ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s t) = 0) :
    HasDerivAt xp ((s' - (dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀)) * y') /
      (2 * dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀) - d2Cs (xp t₀))) t₀ := by
  obtain ⟨⟨hD0, hZ0⟩, -⟩ := hfoc.self_of_nhds
  have hnear : ∀ᶠ x in 𝓝 (xp t₀), x ∈ D ∧ x + yp t₀ ∈ Z :=
    (hDo.eventually_mem hD0).and ((continuousAt_id.add continuousAt_const).eventually
      (hP.isOpen.mem_nhds hZ0))
  have hc : ContinuousAt xp t₀ := by
    refine antitonePath_continuousAt
      (F := fun t x => P (x + yp t) + x * dP (x + yp t) - (dCs x + s t))
      (D := fun t => {x | x ∈ D ∧ x + yp t ∈ Z}) ?_ ?_ ?_ hfoc
    · filter_upwards [hy.continuousAt.eventually hsoc] with t ht
      exact cournotReaction_strictAntiOn hP hDc hdC ht
    · filter_upwards [hnear] with x hx
      filter_upwards [(continuousAt_const.add hy.continuousAt).eventually
        (hP.isOpen.mem_nhds hx.2)] with t ht using ⟨hx.1, ht⟩
    · filter_upwards [hnear] with x hx
      have h : ContinuousAt (fun t => x + yp t) t₀ := continuousAt_const.add hy.continuousAt
      have h1 : ContinuousAt (fun t => P (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv _ hx.2).continuousAt h
      have h2 : ContinuousAt (fun t => dP (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv2 _ hx.2).continuousAt h
      exact (h1.add (continuousAt_const.mul h2)).sub (continuousAt_const.add hs.continuousAt)
  have hPd := hP.hasDeriv _ hZ0
  have hdPd := hP.hasDeriv2 _ hZ0
  have hz : DifferentiableAt ℝ (fun v : ℝ × ℝ => v.2 + yp v.1) (t₀, xp t₀) :=
    differentiableAt_snd.add (hy.differentiableAt.comp (t₀, xp t₀) differentiableAt_fst)
  have hyc : HasDerivAt (fun t => xp t₀ + yp t) y' t₀ := hy.const_add _
  have h := TwoSectorModels.scalarPath_hasDerivAt (p := xp)
    (F := fun v : ℝ × ℝ => P (v.2 + yp v.1) + v.2 * dP (v.2 + yp v.1) - (dCs v.2 + s v.1))
    (a := (dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀)) * y' - s')
    (b := 2 * dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀) - d2Cs (xp t₀)) ?_ ?_ ?_
    (hsoc.self_of_nhds _ hD0 hZ0).ne hc (hfoc.mono fun _ h => h.2)
  · exact h.congr_deriv (by rw [← neg_div, neg_sub])
  · exact ((DifferentiableAt.comp (t₀, xp t₀) (g := P) hPd.differentiableAt hz).add
      (differentiableAt_snd.mul (DifferentiableAt.comp (t₀, xp t₀) (g := dP)
        hdPd.differentiableAt hz))).sub
      (((hdC _ hD0).differentiableAt.comp (t₀, xp t₀) differentiableAt_snd).add
        (hs.differentiableAt.comp (t₀, xp t₀) differentiableAt_fst))
  · refine (((hPd.comp (h := fun t => xp t₀ + yp t) t₀ hyc).fun_add
      ((hdPd.comp (h := fun t => xp t₀ + yp t) t₀ hyc).const_mul (xp t₀))).fun_sub
      (hs.const_add (dCs (xp t₀)))).congr_deriv ?_
    ring
  · exact (cournotTariff_partials (dC := fun _ => 0) (t := s t₀) hPd hdPd (hdC _ hD0)
      (hasDerivAt_const _ 0)).1

/-- Existence of the best response path of `cournotReaction_hasDerivAt` near a best response `x₀` at
`t₀`, and its uniqueness among own sales in `D` with total sales in `Z`. -/
theorem cournotReaction_exists {P dP d2P dCs d2Cs s yp : ℝ → ℝ} {Z D : Set ℝ} {t₀ s' y' x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ᶠ y in 𝓝 (yp t₀), ∀ x ∈ D, x + y ∈ Z →
      2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hs : HasDerivAt s s' t₀) (hy : HasDerivAt yp y' t₀) (hD0 : x₀ ∈ D) (hZ0 : x₀ + yp t₀ ∈ Z)
    (h0 : P (x₀ + yp t₀) + x₀ * dP (x₀ + yp t₀) - (dCs x₀ + s t₀) = 0) :
    ∃ xp : ℝ → ℝ, xp t₀ = x₀ ∧
      (∀ᶠ t in 𝓝 t₀, (xp t ∈ D ∧ xp t + yp t ∈ Z) ∧
        P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s t) = 0) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x, x ∈ D → x + yp t ∈ Z →
        P (x + yp t) + x * dP (x + yp t) - (dCs x + s t) = 0 → x = xp t := by
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ D ∧ x + yp t₀ ∈ Z :=
    (hDo.eventually_mem hD0).and ((continuousAt_id.add continuousAt_const).eventually
      (hP.isOpen.mem_nhds hZ0))
  have hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn
      (fun x => P (x + yp t) + x * dP (x + yp t) - (dCs x + s t)) {x | x ∈ D ∧ x + yp t ∈ Z} := by
    filter_upwards [hy.continuousAt.eventually hsoc] with t ht
    exact cournotReaction_strictAntiOn hP hDc hdC ht
  obtain ⟨xp, h1, h2, -, h4⟩ := antitonePath_exists
    (F := fun t x => P (x + yp t) + x * dP (x + yp t) - (dCs x + s t))
    (D := fun t => {x | x ∈ D ∧ x + yp t ∈ Z}) (t₀ := t₀) (p₀ := x₀) hanti
    ((continuousAt_snd.eventually (hDo.mem_nhds hD0)).and
      ((continuousAt_snd.add (ContinuousAt.comp (x := (t₀, x₀)) (g := yp) hy.continuousAt
        continuousAt_fst)).eventually (hP.isOpen.mem_nhds hZ0)))
    (Eventually.of_forall fun t x hx => (cournotTariff_partials (dC := fun _ => 0) (t := s t)
      (hP.hasDeriv _ hx.2) (hP.hasDeriv2 _ hx.2) (hdC x hx.1)
      (hasDerivAt_const _ 0)).1.continuousAt.continuousWithinAt)
    (by
      filter_upwards [hnear] with x hx
      have h : ContinuousAt (fun t => x + yp t) t₀ := continuousAt_const.add hy.continuousAt
      have h1 : ContinuousAt (fun t => P (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv _ hx.2).continuousAt h
      have h2 : ContinuousAt (fun t => dP (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv2 _ hx.2).continuousAt h
      exact (h1.add (continuousAt_const.mul h2)).sub (continuousAt_const.add hs.continuousAt)) h0
  exact ⟨xp, h1, h2, h4.mono fun t ht x hx1 hx2 hx3 => ht x ⟨hx1, hx2⟩ hx3⟩

/-- The slope `-π*ₓᵧ/π*ₓₓ` of a reaction curve is negative iff `π*ₓᵧ < 0`, when `π*ₓₓ < 0`. -/
theorem cournotReaction_slope_neg_iff {sxy sxx : ℝ} (hsxx : sxx < 0) :
    -sxy / sxx < 0 ↔ sxy < 0 := by
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩) <;> linarith
  · exact fun h => Or.inl ⟨neg_pos.2 h, hsxx⟩

/-- Feenstra, Problem 7.3, p. 251 (foreign reaction curve, Figure 7.4), with the differentiability
of the curve proved: if the second-order condition holds for own sales in `D` and rival sales near
`y₀`, the reaction curve `x = r*(y) ∈ D` solving (7.22a) has slope `r*' = -π*ₓᵧ/π*ₓₓ`, negative iff
`p' + x p'' < 0`. -/
theorem problem_7_3_foreign_solved {P dP d2P dCs d2Cs r : ℝ → ℝ} {Z D : Set ℝ} {t y₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ D, x + y ∈ Z → 2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hfoc : ∀ᶠ y in 𝓝 y₀, (r y ∈ D ∧ r y + y ∈ Z) ∧
      P (r y + y) + r y * dP (r y + y) - (dCs (r y) + t) = 0) :
    HasDerivAt r (-(dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀)) /
        (2 * dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀) - d2Cs (r y₀))) y₀ ∧
      (-(dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀)) /
        (2 * dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀) - d2Cs (r y₀)) < 0 ↔
          dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀) < 0) := by
  obtain ⟨⟨hD0, hZ0⟩, -⟩ := hfoc.self_of_nhds
  have h := cournotReaction_hasDerivAt (yp := fun y => y) (s := fun _ => t) hP hDo hDc hdC hsoc
    (hasDerivAt_const y₀ t) (hasDerivAt_id' y₀) hfoc
  exact ⟨h.congr_deriv (by rw [zero_sub, mul_one]),
    cournotReaction_slope_neg_iff (hsoc.self_of_nhds _ hD0 hZ0)⟩

/-- Feenstra, Problem 7.3, p. 251 (home reaction curve, Figure 7.4), with the differentiability of
the curve proved: `y = r(x)` solving (7.22b) has slope `r' = -π_yx/π_yy`, negative iff
`p' + y p'' < 0`. -/
theorem problem_7_3_home_solved {P dP d2P dC d2C r : ℝ → ℝ} {Z D : Set ℝ} {x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ y ∈ D, HasDerivAt dC (d2C y) y)
    (hsoc : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ D, x + y ∈ Z → 2 * dP (x + y) + y * d2P (x + y) - d2C y < 0)
    (hfoc : ∀ᶠ x in 𝓝 x₀, (r x ∈ D ∧ x + r x ∈ Z) ∧
      P (x + r x) + r x * dP (x + r x) - dC (r x) = 0) :
    HasDerivAt r (-(dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀)) /
        (2 * dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀) - d2C (r x₀))) x₀ ∧
      (-(dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀)) /
        (2 * dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀) - d2C (r x₀)) < 0 ↔
          dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀) < 0) := by
  have h := problem_7_3_foreign_solved (t := 0) (y₀ := x₀) (r := r) hP hDo hDc hdC
    (hsoc.mono fun x h y hy hz => by rw [add_comm y x] at hz ⊢; exact h y hy hz)
    (hfoc.mono fun x h => by rw [add_comm (r x) x, add_zero]; exact h)
  rwa [add_comm (r x₀) x₀] at h

/-- Feenstra, p. 225 (Figure 7.5), with the differentiability of the path proved: for fixed home
sales `y`, the tariff lowers foreign sales, `dx/dt = 1/π*ₓₓ < 0`. -/
theorem cournotTariff_reaction_shift_solved {P dP d2P dCs d2Cs xp : ℝ → ℝ} {Z D : Set ℝ} {y t₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, x + y ∈ Z → 2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, (xp t ∈ D ∧ xp t + y ∈ Z) ∧
      P (xp t + y) + xp t * dP (xp t + y) - (dCs (xp t) + t) = 0) :
    HasDerivAt xp (1 / (2 * dP (xp t₀ + y) + xp t₀ * d2P (xp t₀ + y) - d2Cs (xp t₀))) t₀ ∧
      1 / (2 * dP (xp t₀ + y) + xp t₀ * d2P (xp t₀ + y) - d2Cs (xp t₀)) < 0 := by
  obtain ⟨⟨hD0, hZ0⟩, -⟩ := hfoc.self_of_nhds
  -- the residual demand `x ↦ p(x + y)` of the foreign firm
  have hPy : SmoothDemandOn (fun x => P (x + y)) (fun x => dP (x + y)) (fun x => d2P (x + y))
      {x | x ∈ D ∧ x + y ∈ Z} :=
    { isOpen := hDo.inter (hP.isOpen.preimage (continuous_id.add continuous_const))
      convex := hDc.inter (hP.convex.translate_preimage_left y)
      hasDeriv := fun x hx => by
        have := (hP.hasDeriv _ hx.2).comp x ((hasDerivAt_id' x).add_const y)
        rwa [mul_one] at this
      hasDeriv2 := fun x hx => by
        have := (hP.hasDeriv2 _ hx.2).comp x ((hasDerivAt_id' x).add_const y)
        rwa [mul_one] at this }
  exact equation_7_15_solved hPy (fun x hx => hdC x hx.1) (fun x hx => hsoc x hx.1 hx.2) hfoc

/-- Total sales with constant marginal costs whose sum is any exogenous differentiable path `K(t)`:
if industry marginal revenue satisfies `3p' + zp'' < 0` on the open interval `Z` and `z(t) ∈ Z`
solves the summed first-order condition (7.23), `2p(z) + z p'(z) = K(t)`, then
`dz/dt = K'/(3p' + zp'')`. Neither continuity nor differentiability of `z` is assumed. -/
theorem cournotIndustry_hasDerivAt {P dP d2P K zp : ℝ → ℝ} {Z : Set ℝ} {t₀ K' : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hK : HasDerivAt K K' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, zp t ∈ Z ∧ 2 * P (zp t) + zp t * dP (zp t) = K t) :
    HasDerivAt zp (K' / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀))) t₀ := by
  have hd : ∀ z ∈ Z, HasDerivAt (fun z => 2 * P z + z * dP z) (3 * dP z + z * d2P z) z :=
    fun z hz => (((hP.hasDeriv z hz).const_mul 2).fun_add
      ((hasDerivAt_id' z).fun_mul (hP.hasDeriv2 z hz))).congr_deriv (by ring)
  have hz := hfoc.self_of_nhds.1
  exact TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (hP.isOpen.mem_nhds hz)
    (strictAntiOn_of_hasDerivAt_neg hP.convex hd h3) (hfoc.mono fun _ h => h.1)
    (hfoc.mono fun _ h => h.2) (hd _ hz) hK (h3 _ hz).ne

/-- Feenstra, (7.24a), p. 225, with the differentiability of total sales proved: with constant
marginal costs, `dz/dt = 1/(3p' + zp'') < 0`. -/
theorem equation_7_24a_solved {P dP d2P zp : ℝ → ℝ} {Z : Set ℝ} {t₀ c cs : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, zp t ∈ Z ∧ 2 * P (zp t) + zp t * dP (zp t) - (c + (cs + t)) = 0) :
    HasDerivAt zp (1 / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀))) t₀ ∧
      1 / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀)) < 0 :=
  ⟨cournotIndustry_hasDerivAt hP h3 (((hasDerivAt_id' t₀).const_add cs).const_add c)
    (hfoc.mono fun _ h => ⟨h.1, sub_eq_zero.1 h.2⟩), one_div_neg.2 (h3 _ hfoc.self_of_nhds.1)⟩

/-- Feenstra, (7.24b) and (7.25), p. 226, with the differentiability of total sales proved: the
import price moves by `dp/dt = p'/(3p' + zp'')`, which is below one iff `2p' + zp'' < 0`. -/
theorem equation_7_24b_solved {P dP d2P zp : ℝ → ℝ} {Z : Set ℝ} {t₀ c cs : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, zp t ∈ Z ∧ 2 * P (zp t) + zp t * dP (zp t) - (c + (cs + t)) = 0) :
    HasDerivAt (fun t => P (zp t)) (dP (zp t₀) / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀))) t₀ ∧
      (dP (zp t₀) / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀)) < 1 ↔
        2 * dP (zp t₀) + zp t₀ * d2P (zp t₀) < 0) := by
  have hz := hfoc.self_of_nhds.1
  exact ⟨equation_7_24b (hfoc.mono fun _ h => h.2) (equation_7_24a_solved hP h3 hfoc).1
    (hP.hasDeriv _ hz) (hP.hasDeriv2 _ hz) (h3 _ hz).ne, equation_7_25 (h3 _ hz)⟩

/-- Cournot equilibrium path with constant marginal costs that are any exogenous differentiable
paths, `k*(t)` for the foreign firm and `k(t)` for the home firm (including tariffs or minus
subsidies): if `3p' + zp'' < 0` on the open interval `Z`, `p' < 0` at the equilibrium, total sales
lie in `Z` and both first-order conditions hold near `t₀`, then, with `z' = (k*' + k')/(3p' +
zp'')`, `x' = [k*' - (p' + xp'') z']/p'` and `y' = [k' - (p' + yp'') z']/p'`. Neither continuity
nor differentiability of `x`, `y` is assumed. -/
theorem cournotConstMC_hasDerivAt {P dP d2P ks kh xp yp : ℝ → ℝ} {Z : Set ℝ} {t₀ ks' kh' : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hks : HasDerivAt ks ks' t₀) (hkh : HasDerivAt kh kh' t₀) (hslope : dP (xp t₀ + yp t₀) < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t + yp t ∈ Z ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - ks t = 0 ∧
      P (xp t + yp t) + yp t * dP (xp t + yp t) - kh t = 0) :
    ∃ z', z' = (ks' + kh') / (3 * dP (xp t₀ + yp t₀) + (xp t₀ + yp t₀) * d2P (xp t₀ + yp t₀)) ∧
      HasDerivAt (fun t => xp t + yp t) z' t₀ ∧
      HasDerivAt xp ((ks' - (dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀)) * z') /
        dP (xp t₀ + yp t₀)) t₀ ∧
      HasDerivAt yp ((kh' - (dP (xp t₀ + yp t₀) + yp t₀ * d2P (xp t₀ + yp t₀)) * z') /
        dP (xp t₀ + yp t₀)) t₀ := by
  obtain ⟨hZ0, -, -⟩ := hfoc.self_of_nhds
  have hz := cournotIndustry_hasDerivAt (zp := fun t => xp t + yp t) hP h3 (hks.fun_add hkh)
    (hfoc.mono fun t h => ⟨h.1, by linear_combination h.2.1 + h.2.2⟩)
  set z' := (ks' + kh') / (3 * dP (xp t₀ + yp t₀) + (xp t₀ + yp t₀) * d2P (xp t₀ + yp t₀))
  have hPz : HasDerivAt (fun t => P (xp t + yp t)) (dP (xp t₀ + yp t₀) * z') t₀ :=
    (hP.hasDeriv _ hZ0).comp (h := fun t => xp t + yp t) t₀ hz
  have hdPz : HasDerivAt (fun t => dP (xp t + yp t)) (d2P (xp t₀ + yp t₀) * z') t₀ :=
    (hP.hasDeriv2 _ hZ0).comp (h := fun t => xp t + yp t) t₀ hz
  have hne : ∀ᶠ t in 𝓝 t₀, dP (xp t + yp t) ≠ 0 := hdPz.continuousAt.eventually_ne hslope.ne
  -- one firm's sales, `w = (k - p(z))/p'(z)`
  have key : ∀ {w k : ℝ → ℝ} {k' : ℝ}, HasDerivAt k k' t₀ →
      (∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + w t * dP (xp t + yp t) - k t = 0) →
      HasDerivAt w ((k' - (dP (xp t₀ + yp t₀) + w t₀ * d2P (xp t₀ + yp t₀)) * z') /
        dP (xp t₀ + yp t₀)) t₀ := by
    intro w k k' hk hw
    have h := (hk.fun_sub hPz).fun_div hdPz hslope.ne
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hw, hne] with t h1 h2
      rw [eq_div_iff h2]
      linarith
    · have h0 : k t₀ - P (xp t₀ + yp t₀) = w t₀ * dP (xp t₀ + yp t₀) := by
        linarith [hw.self_of_nhds]
      rw [h0]
      have := hslope.ne
      field_simp
      ring
  exact ⟨z', rfl, hz, key hks (hfoc.mono fun _ h => h.2.1), key hkh (hfoc.mono fun _ h => h.2.2)⟩

/-- Existence of the Cournot equilibrium path of `cournotConstMC_hasDerivAt` near an equilibrium
`(x₀, y₀)` at `t₀`, and its uniqueness among pairs with total sales in `Z`. Only the
differentiability of `p'` is used, not its continuous differentiability. -/
theorem cournotConstMC_exists {P dP d2P ks kh : ℝ → ℝ} {Z : Set ℝ} {t₀ ks' kh' x₀ y₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hslope : ∀ z ∈ Z, dP z < 0) (hks : HasDerivAt ks ks' t₀) (hkh : HasDerivAt kh kh' t₀)
    (hZ0 : x₀ + y₀ ∈ Z) (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) - ks t₀ = 0)
    (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) - kh t₀ = 0) :
    ∃ xp yp : ℝ → ℝ, xp t₀ = x₀ ∧ yp t₀ = y₀ ∧
      (∀ᶠ t in 𝓝 t₀, xp t + yp t ∈ Z ∧
        P (xp t + yp t) + xp t * dP (xp t + yp t) - ks t = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - kh t = 0) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x y, x + y ∈ Z → P (x + y) + x * dP (x + y) - ks t = 0 →
        P (x + y) + y * dP (x + y) - kh t = 0 → x = xp t ∧ y = yp t := by
  have hd : ∀ z ∈ Z, HasDerivAt (fun z => 2 * P z + z * dP z) (3 * dP z + z * d2P z) z :=
    fun z hz => (((hP.hasDeriv z hz).const_mul 2).fun_add
      ((hasDerivAt_id' z).fun_mul (hP.hasDeriv2 z hz))).congr_deriv (by ring)
  obtain ⟨zp, h1, h2, -, h4⟩ := separableAntitonePath_exists hP.isOpen
    (strictAntiOn_of_hasDerivAt_neg hP.convex hd h3)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt) hZ0 (s := fun t => ks t + kh t)
    (by linear_combination ha + hb) (hd _ hZ0) (h3 _ hZ0).ne (hks.fun_add hkh)
  have hsum : ∀ t, zp t - (kh t - P (zp t)) / dP (zp t) + (kh t - P (zp t)) / dP (zp t) = zp t :=
    fun t => by ring
  have hy0 : (kh t₀ - P (zp t₀)) / dP (zp t₀) = y₀ := by
    rw [h1, div_eq_iff (hslope _ hZ0).ne]
    linarith
  refine ⟨fun t => zp t - (kh t - P (zp t)) / dP (zp t), fun t => (kh t - P (zp t)) / dP (zp t),
    ?_, hy0, ?_, ?_⟩
  · simp only [hy0]
    rw [h1, add_sub_cancel_right]
  · filter_upwards [h2] with t ht
    have hne := (hslope _ ht.1).ne
    have hy : (kh t - P (zp t)) / dP (zp t) * dP (zp t) = kh t - P (zp t) :=
      div_mul_cancel₀ _ hne
    simp only [hsum]
    refine ⟨ht.1, ?_, ?_⟩
    · linear_combination ht.2 - hy
    · linear_combination hy
  · filter_upwards [h4] with t ht x y hz hx hy
    have e : x + y = zp t := ht _ hz (by linear_combination hx + hy)
    have hne := (hslope _ hz).ne
    rw [← e]
    have hy' : y = (kh t - P (x + y)) / dP (x + y) := by
      rw [eq_div_iff hne]
      linarith
    exact ⟨by rw [← hy']; ring, hy'⟩

/-- Feenstra, pp. 226–227, from primitives and the first-order conditions only: under Cournot
duopoly with constant marginal costs `c`, `c*`, demand and industry marginal revenue sloping down on
the range `Z` of total sales (`p' < 0`, `2p' + zp'' < 0`, (7.25)), and `p' + y p'' < 0` at free
trade, the tariff lowers the foreign price `p - t`, raises home sales, and a small tariff raises
home welfare. -/
theorem cournotTariff_small_tariff_gain_solved {V C P dP d2P xp yp : ℝ → ℝ} {Z : Set ℝ}
    {L c cs : ℝ} (hP : SmoothDemandOn P dP d2P Z) (hslope : ∀ z ∈ Z, dP z < 0)
    (h725 : ∀ z ∈ Z, 2 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 0, xp t + yp t ∈ Z ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (cs + t) = 0 ∧
      P (xp t + yp t) + yp t * dP (xp t + yp t) - c = 0)
    (hC : HasDerivAt C c (yp 0)) (hV : HasDerivAt V (-(xp 0 + yp 0)) (P (xp 0 + yp 0)))
    (hmr : dP (xp 0 + yp 0) + yp 0 * d2P (xp 0 + yp 0) < 0) (hx0 : 0 < xp 0) (hy0 : 0 < yp 0) :
    (∃ q < 0, HasDerivAt (fun t => P (xp t + yp t) - t) q 0) ∧ (∃ y' > 0, HasDerivAt yp y' 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, cournotWelfare V C P xp yp L 0 < cournotWelfare V C P xp yp L t := by
  have hZ0 := hfoc.self_of_nhds.1
  obtain ⟨z', -, -, hx, hy⟩ := cournotConstMC_hasDerivAt (ks := fun t => cs + t) (kh := fun _ => c)
    hP (fun z hz => by linarith [hslope z hz, h725 z hz]) ((hasDerivAt_id' (0 : ℝ)).const_add cs)
    (hasDerivAt_const 0 c) (hslope _ hZ0) hfoc
  obtain ⟨h1, h2, h3⟩ := cournotTariff_small_tariff_gain (L := L) (hfoc.mono fun _ h => h.2.1)
    (hfoc.mono fun _ h => h.2.2) hx hy (hP.hasDeriv _ hZ0) (hP.hasDeriv2 _ hZ0) hC hV
    (hslope _ hZ0) (h725 _ hZ0) hmr hx0 hy0
  exact ⟨⟨_, sub_neg.2 h1, ((hP.hasDeriv _ hZ0).comp (h := fun t => xp t + yp t) 0
    (hx.fun_add hy)).fun_sub (hasDerivAt_id' 0)⟩, ⟨_, h2, hy⟩, h3⟩

/-- Feenstra, pp. 226–227, starting from a free-trade Cournot equilibrium `x₀, y₀ > 0` only: the
path of tariff equilibria exists near free trade (and is unique with total sales in `Z`), the
foreign price falls, home sales rise, and a small tariff raises home welfare. -/
theorem cournotTariff_small_tariff_gain_exists {V C P dP d2P : ℝ → ℝ} {Z : Set ℝ}
    {L c cs x₀ y₀ : ℝ} (hP : SmoothDemandOn P dP d2P Z) (hslope : ∀ z ∈ Z, dP z < 0)
    (h725 : ∀ z ∈ Z, 2 * dP z + z * d2P z < 0) (hZ0 : x₀ + y₀ ∈ Z)
    (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) = cs) (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) = c)
    (hC : HasDerivAt C c y₀) (hV : HasDerivAt V (-(x₀ + y₀)) (P (x₀ + y₀)))
    (hmr : dP (x₀ + y₀) + y₀ * d2P (x₀ + y₀) < 0) (hx0 : 0 < x₀) (hy0 : 0 < y₀) :
    ∃ xp yp : ℝ → ℝ, xp 0 = x₀ ∧ yp 0 = y₀ ∧
      (∀ᶠ t in 𝓝 0, xp t + yp t ∈ Z ∧
        P (xp t + yp t) + xp t * dP (xp t + yp t) - (cs + t) = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - c = 0) ∧
      (∀ᶠ t in 𝓝 0, ∀ x y, x + y ∈ Z → P (x + y) + x * dP (x + y) - (cs + t) = 0 →
        P (x + y) + y * dP (x + y) - c = 0 → x = xp t ∧ y = yp t) ∧
      (∃ q < 0, HasDerivAt (fun t => P (xp t + yp t) - t) q 0) ∧ (∃ y' > 0, HasDerivAt yp y' 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, cournotWelfare V C P xp yp L 0 < cournotWelfare V C P xp yp L t := by
  obtain ⟨xp, yp, h1, h2, h3, h4⟩ := cournotConstMC_exists (t₀ := 0) (ks := fun t => cs + t)
    (kh := fun _ => c) hP (fun z hz => by linarith [hslope z hz, h725 z hz]) hslope
    ((hasDerivAt_id' (0 : ℝ)).const_add cs) (hasDerivAt_const 0 c) hZ0 (by linarith)
    (by linarith)
  subst h1 h2
  obtain ⟨h5, h6, h7⟩ := cournotTariff_small_tariff_gain_solved (L := L) hP hslope h725 h3 hC hV
    hmr hx0 hy0
  exact ⟨xp, yp, rfl, rfl, h3, h4, h5, h6, h7⟩

/-- Feenstra, Problem 7.4(b), p. 251, with constant marginal costs, from primitives and the
first-order conditions only: under the demand conditions of `cournotTariff_small_tariff_gain_solved`
(at any tariff `t₀`) and `y > 0`, home profits `y p - C(y)` rise with the tariff. -/
theorem problem_7_4_b_constMC_solved {C P dP d2P xp yp : ℝ → ℝ} {Z : Set ℝ} {t₀ c cs : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hslope : ∀ z ∈ Z, dP z < 0)
    (h725 : ∀ z ∈ Z, 2 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t + yp t ∈ Z ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (cs + t) = 0 ∧
      P (xp t + yp t) + yp t * dP (xp t + yp t) - c = 0)
    (hC : HasDerivAt C c (yp t₀)) (hmr : dP (xp t₀ + yp t₀) + yp t₀ * d2P (xp t₀ + yp t₀) < 0)
    (hy0 : 0 < yp t₀) :
    ∃ v > 0, HasDerivAt (fun t => cournotHomeProfit P C (xp t) (yp t)) v t₀ := by
  obtain ⟨hZ0, -, hb0⟩ := hfoc.self_of_nhds
  have h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0 := fun z hz => by linarith [hslope z hz, h725 z hz]
  obtain ⟨z', hz', -, hx, hy⟩ := cournotConstMC_hasDerivAt (ks := fun t => cs + t)
    (kh := fun _ => c) hP h3 ((hasDerivAt_id' t₀).const_add cs)
    (hasDerivAt_const t₀ c) (hslope _ hZ0) hfoc
  obtain ⟨h1, h2⟩ := problem_7_4_b hx hy (hP.hasDeriv _ hZ0) hC hb0
  refine ⟨_, h2 hy0 (hslope _ hZ0) ?_, h1⟩
  have hs := hslope _ hZ0
  have h3' := h3 _ hZ0
  set p' := dP (xp t₀ + yp t₀)
  set p'' := d2P (xp t₀ + yp t₀)
  refine div_neg_of_pos_of_neg ?_ hs
  have e : 1 - (p' + xp t₀ * p'') * z' =
      (2 * p' + yp t₀ * p'') / (3 * p' + (xp t₀ + yp t₀) * p'') := by
    rw [hz', add_zero, eq_div_iff h3'.ne, sub_mul, mul_one_div, div_mul_cancel₀ _ h3'.ne]
    ring
  rw [e]
  exact div_pos_of_neg_of_neg (by linarith) h3'

/-- The first-order conditions (7.22a,b) as functions of `(x, y)`: their derivatives have the
entries `π*ₓₓ`, `π*ₓᵧ` and `π_yx`, `π_yy` of `cournotTariff_partials`. -/
theorem cournot_marginalProfit_hasFDerivAt {P dP dCs dC : ℝ → ℝ} {x y p'' cs'' c'' : ℝ}
    (hP : HasDerivAt P (dP (x + y)) (x + y)) (hdP : HasDerivAt dP p'' (x + y))
    (hdCs : HasDerivAt dCs cs'' x) (hdC : HasDerivAt dC c'' y) :
    HasFDerivAt (fun v : ℝ × ℝ => P (v.1 + v.2) + v.1 * dP (v.1 + v.2) - dCs v.1)
        ((2 * dP (x + y) + x * p'' - cs'') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (dP (x + y) + x * p'') • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) ∧
      HasFDerivAt (fun v : ℝ × ℝ => P (v.1 + v.2) + v.2 * dP (v.1 + v.2) - dC v.2)
        ((dP (x + y) + y * p'') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * dP (x + y) + y * p'' - c'') • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  have hz := h1.fun_add h2
  have hPz := hP.comp_hasFDerivAt (x, y) hz
  have hdPz := hdP.comp_hasFDerivAt (x, y) hz
  constructor
  · refine ((hPz.fun_add (h1.fun_mul hdPz)).fun_sub
      (hdCs.comp_hasFDerivAt (x, y) h1)).congr_fderiv ?_
    ext
    · simp
      ring
    · simp
  · refine ((hPz.fun_add (h2.fun_mul hdPz)).fun_sub
      (hdC.comp_hasFDerivAt (x, y) h2)).congr_fderiv ?_
    ext
    · simp
    · simp
      ring

/-- Cournot equilibrium path with general costs and exogenous differentiable shifters `s₁(t)`,
`s₂(t)` of the foreign and home marginal cost: if the path `(x(t), y(t))` is continuous at `t₀`,
solves both first-order conditions near `t₀`, and `Δ = π*ₓₓπ_yy - π*ₓᵧπ_yx ≠ 0`, then it is
differentiable at `t₀` with `x' = (π_yy s₁' - π*ₓᵧ s₂')/Δ` and `y' = (π*ₓₓ s₂' - π_yx s₁')/Δ`. -/
theorem cournotPath_hasDerivAt {P dP dCs dC s₁ s₂ xp yp : ℝ → ℝ} {t₀ s₁' s₂' p'' cs'' c'' : ℝ}
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hdC : HasDerivAt dC c'' (yp t₀)) (hs₁ : HasDerivAt s₁ s₁' t₀) (hs₂ : HasDerivAt s₂ s₂' t₀)
    (hΔ : (2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') *
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') -
      (dP (xp t₀ + yp t₀) + xp t₀ * p'') * (dP (xp t₀ + yp t₀) + yp t₀ * p'') ≠ 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hfa : ∀ᶠ t in 𝓝 t₀,
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s₁ t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀,
      P (xp t + yp t) + yp t * dP (xp t + yp t) - (dC (yp t) + s₂ t) = 0) :
    HasDerivAt xp (((2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') * s₁' -
        (dP (xp t₀ + yp t₀) + xp t₀ * p'') * s₂') /
      ((2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') *
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') -
      (dP (xp t₀ + yp t₀) + xp t₀ * p'') * (dP (xp t₀ + yp t₀) + yp t₀ * p''))) t₀ ∧
    HasDerivAt yp (((2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') * s₂' -
        (dP (xp t₀ + yp t₀) + yp t₀ * p'') * s₁') /
      ((2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') *
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') -
      (dP (xp t₀ + yp t₀) + xp t₀ * p'') * (dP (xp t₀ + yp t₀) + yp t₀ * p''))) t₀ := by
  obtain ⟨h1, h2⟩ := cournot_marginalProfit_hasFDerivAt hP hdP hdCs hdC
  exact TwoSectorModels.separablePair_hasDerivAt h1 h2 hs₁ hs₂ hΔ hx hy
    (hfa.mono fun t h => by linear_combination h) (hfb.mono fun t h => by linear_combination h)

/-- Existence of the Cournot equilibrium path with general costs (implicit function theorem): if
`p`, `p'`, `C*'`, `C'` are continuously differentiable at an equilibrium `(x₀, y₀)` at `t₀` with `Δ
≠ 0`, there is a path of equilibria through `(x₀, y₀)`, differentiable at `t₀` with the derivatives
of `cournotPath_hasDerivAt`, and near `(t₀, x₀, y₀)` there are no other equilibria. The shifters
need only be differentiable at `t₀`. -/
theorem cournotPath_exists {P dP dCs dC s₁ s₂ : ℝ → ℝ} {t₀ s₁' s₂' p'' cs'' c'' x₀ y₀ : ℝ}
    (hPC : ContDiffAt ℝ 1 P (x₀ + y₀)) (hdPC : ContDiffAt ℝ 1 dP (x₀ + y₀))
    (hdCsC : ContDiffAt ℝ 1 dCs x₀) (hdCC : ContDiffAt ℝ 1 dC y₀)
    (hP : HasDerivAt P (dP (x₀ + y₀)) (x₀ + y₀)) (hdP : HasDerivAt dP p'' (x₀ + y₀))
    (hdCs : HasDerivAt dCs cs'' x₀) (hdC : HasDerivAt dC c'' y₀)
    (hs₁ : HasDerivAt s₁ s₁' t₀) (hs₂ : HasDerivAt s₂ s₂' t₀)
    (hΔ : (2 * dP (x₀ + y₀) + x₀ * p'' - cs'') * (2 * dP (x₀ + y₀) + y₀ * p'' - c'') -
      (dP (x₀ + y₀) + x₀ * p'') * (dP (x₀ + y₀) + y₀ * p'') ≠ 0)
    (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) - (dCs x₀ + s₁ t₀) = 0)
    (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) - (dC y₀ + s₂ t₀) = 0) :
    ∃ xp yp : ℝ → ℝ, xp t₀ = x₀ ∧ yp t₀ = y₀ ∧ ContinuousAt xp t₀ ∧ ContinuousAt yp t₀ ∧
      (∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s₁ t) = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - (dC (yp t) + s₂ t) = 0) ∧
      ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (t₀, x₀, y₀),
        (P (v.2.1 + v.2.2) + v.2.1 * dP (v.2.1 + v.2.2) - (dCs v.2.1 + s₁ v.1) = 0 ∧
          P (v.2.1 + v.2.2) + v.2.2 * dP (v.2.1 + v.2.2) - (dC v.2.2 + s₂ v.1) = 0) ↔
        v.2 = (xp v.1, yp v.1) := by
  obtain ⟨h1, h2⟩ := cournot_marginalProfit_hasFDerivAt hP hdP hdCs hdC
  have hz : ContDiffAt ℝ 1 (fun v : ℝ × ℝ => v.1 + v.2) (x₀, y₀) :=
    contDiffAt_fst.add contDiffAt_snd
  have hPz := ContDiffAt.comp (x₀, y₀) (g := P) hPC hz
  have hdPz := ContDiffAt.comp (x₀, y₀) (g := dP) hdPC hz
  obtain ⟨X, Y, hX0, hY0, hXC, hYC, -, -, hsol, hiff⟩ := TwoSectorModels.separablePair_exists
    one_ne_zero (s₀ := (s₁ t₀, s₂ t₀))
    (φ₁ := fun v : ℝ × ℝ => P (v.1 + v.2) + v.1 * dP (v.1 + v.2) - dCs v.1)
    (φ₂ := fun v : ℝ × ℝ => P (v.1 + v.2) + v.2 * dP (v.1 + v.2) - dC v.2)
    ((hPz.add (contDiffAt_fst.mul hdPz)).sub (ContDiffAt.comp (x₀, y₀) (g := dCs) hdCsC
      contDiffAt_fst))
    ((hPz.add (contDiffAt_snd.mul hdPz)).sub (ContDiffAt.comp (x₀, y₀) (g := dC) hdCC
      contDiffAt_snd)) h1 h2 (by linear_combination ha) (by linear_combination hb) hΔ
  have hs : ContinuousAt (fun t => (s₁ t, s₂ t)) t₀ := hs₁.continuousAt.prodMk hs₂.continuousAt
  refine ⟨fun t => X (s₁ t, s₂ t), fun t => Y (s₁ t, s₂ t), hX0, hY0,
    ContinuousAt.comp (g := X) hXC.continuousAt hs, ContinuousAt.comp (g := Y) hYC.continuousAt hs,
    ?_, ?_⟩
  · filter_upwards [hs.eventually hsol] with t ht
    exact ⟨by linear_combination ht.1, by linear_combination ht.2⟩
  · have hc : ContinuousAt (fun v : ℝ × ℝ × ℝ => ((s₁ v.1, s₂ v.1), v.2)) (t₀, x₀, y₀) :=
      (ContinuousAt.comp (g := fun t => (s₁ t, s₂ t)) hs continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [hc.eventually hiff] with v hv
    rw [← hv]
    constructor
    · rintro ⟨k1, k2⟩
      exact ⟨by linear_combination k1, by linear_combination k2⟩
    · rintro ⟨k1, k2⟩
      exact ⟨by linear_combination k1, by linear_combination k2⟩

/-- Feenstra, p. 225 (movement from C to D) and Problem 7.4(a), with general costs and the path's
differentiability proved: along a continuous path of Cournot equilibria with `π_yy < 0` and
stability `Δ > 0`, `dx/dt = π_yy/Δ < 0`, and `dy/dt = -π_yx/Δ` is positive iff `p' + y p'' < 0`. -/
theorem cournotTariff_totalDiff_solved {P dP dCs dC xp yp : ℝ → ℝ}
    {t₀ p'' cs'' c'' sxx sxy syx syy : ℝ}
    (hfa : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hdC : HasDerivAt dC c'' (yp t₀))
    (hsxx : sxx = 2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'')
    (hsxy : sxy = dP (xp t₀ + yp t₀) + xp t₀ * p'')
    (hsyx : syx = dP (xp t₀ + yp t₀) + yp t₀ * p'')
    (hsyy : syy = 2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') (hsoc : syy < 0)
    (hΔ : 0 < sxx * syy - sxy * syx) :
    HasDerivAt xp (syy / (sxx * syy - sxy * syx)) t₀ ∧ syy / (sxx * syy - sxy * syx) < 0 ∧
      HasDerivAt yp (-syx / (sxx * syy - sxy * syx)) t₀ ∧
      (0 < -syx / (sxx * syy - sxy * syx) ↔ syx < 0) := by
  have h := cournotPath_hasDerivAt (s₁ := fun t => t) (s₂ := fun _ => 0) hP hdP hdCs hdC
    (hasDerivAt_id' t₀) (hasDerivAt_const t₀ 0)
    (by rw [← hsxx, ← hsxy, ← hsyx, ← hsyy]; exact hΔ.ne') hx hy hfa
    (hfb.mono fun t h => by linear_combination h)
  rw [← hsxx, ← hsxy, ← hsyx, ← hsyy] at h
  exact ⟨h.1.congr_deriv (by ring), div_neg_of_neg_of_pos hsoc hΔ, h.2.congr_deriv (by ring),
    problem_7_4_a rfl hΔ⟩

/-- Feenstra, p. 225, starting from one Cournot equilibrium `(x₀, y₀)` at the tariff `t₀`, general
costs: with `p`, `p'`, `C*'`, `C'` continuously differentiable there, `π_yy < 0` and stability
`Δ > 0`, a path of equilibria exists near `t₀`, is locally unique, and has the comparative statics
of `cournotTariff_totalDiff_solved`. -/
theorem cournotTariff_totalDiff_exists {P dP dCs dC : ℝ → ℝ}
    {t₀ p'' cs'' c'' x₀ y₀ sxx sxy syx syy : ℝ}
    (hPC : ContDiffAt ℝ 1 P (x₀ + y₀)) (hdPC : ContDiffAt ℝ 1 dP (x₀ + y₀))
    (hdCsC : ContDiffAt ℝ 1 dCs x₀) (hdCC : ContDiffAt ℝ 1 dC y₀)
    (hP : HasDerivAt P (dP (x₀ + y₀)) (x₀ + y₀)) (hdP : HasDerivAt dP p'' (x₀ + y₀))
    (hdCs : HasDerivAt dCs cs'' x₀) (hdC : HasDerivAt dC c'' y₀)
    (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) - (dCs x₀ + t₀) = 0)
    (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) - dC y₀ = 0)
    (hsxx : sxx = 2 * dP (x₀ + y₀) + x₀ * p'' - cs'') (hsxy : sxy = dP (x₀ + y₀) + x₀ * p'')
    (hsyx : syx = dP (x₀ + y₀) + y₀ * p'') (hsyy : syy = 2 * dP (x₀ + y₀) + y₀ * p'' - c'')
    (hsoc : syy < 0) (hΔ : 0 < sxx * syy - sxy * syx) :
    ∃ xp yp : ℝ → ℝ, xp t₀ = x₀ ∧ yp t₀ = y₀ ∧
      (∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0) ∧
      (∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (t₀, x₀, y₀),
        (P (v.2.1 + v.2.2) + v.2.1 * dP (v.2.1 + v.2.2) - (dCs v.2.1 + v.1) = 0 ∧
          P (v.2.1 + v.2.2) + v.2.2 * dP (v.2.1 + v.2.2) - dC v.2.2 = 0) ↔
        v.2 = (xp v.1, yp v.1)) ∧
      HasDerivAt xp (syy / (sxx * syy - sxy * syx)) t₀ ∧ syy / (sxx * syy - sxy * syx) < 0 ∧
      HasDerivAt yp (-syx / (sxx * syy - sxy * syx)) t₀ := by
  obtain ⟨xp, yp, h1, h2, h3, h4, h5, h6⟩ := cournotPath_exists (s₁ := fun t => t)
    (s₂ := fun _ => 0) hPC hdPC hdCsC hdCC hP hdP hdCs hdC (hasDerivAt_id' t₀)
    (hasDerivAt_const t₀ 0) (by rw [← hsxx, ← hsxy, ← hsyx, ← hsyy]; exact hΔ.ne') ha
    (by linear_combination hb)
  simp only [add_zero] at h5 h6
  subst h1 h2
  obtain ⟨k1, k2, k3, -⟩ := cournotTariff_totalDiff_solved (h5.mono fun _ h => h.1)
    (h5.mono fun _ h => h.2) h3 h4 hP hdP hdCs hdC hsxx hsxy hsyx hsyy hsoc hΔ
  exact ⟨xp, yp, rfl, rfl, h5, h6, k1, k2, k3⟩

/-- Feenstra, (7.3′), p. 227, with general costs and the path's differentiability proved: along a
continuous path of Cournot equilibria with `Δ > 0`, `π_yy < 0`,
`dW/dt = t x' - x (p'(x' + y') - 1) + [p - C'(y)] y'` with `x' = π_yy/Δ`, `y' = -π_yx/Δ`. -/
theorem equation_7_3_prime_solved {V C P dP dCs dC xp yp : ℝ → ℝ}
    {L t₀ p'' cs'' c'' sxx sxy syx syy : ℝ}
    (hfa : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hC : HasDerivAt C (dC (yp t₀)) (yp t₀)) (hdC : HasDerivAt dC c'' (yp t₀))
    (hV : HasDerivAt V (-(xp t₀ + yp t₀)) (P (xp t₀ + yp t₀)))
    (hsxx : sxx = 2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'')
    (hsxy : sxy = dP (xp t₀ + yp t₀) + xp t₀ * p'')
    (hsyx : syx = dP (xp t₀ + yp t₀) + yp t₀ * p'')
    (hsyy : syy = 2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') (hsoc : syy < 0)
    (hΔ : 0 < sxx * syy - sxy * syx) :
    HasDerivAt (cournotWelfare V C P xp yp L)
      (t₀ * (syy / (sxx * syy - sxy * syx)) -
        xp t₀ * (dP (xp t₀ + yp t₀) * (syy / (sxx * syy - sxy * syx) +
          -syx / (sxx * syy - sxy * syx)) - 1) +
        (P (xp t₀ + yp t₀) - dC (yp t₀)) * (-syx / (sxx * syy - sxy * syx))) t₀ := by
  obtain ⟨h1, -, h2, -⟩ := cournotTariff_totalDiff_solved hfa hfb hx hy hP hdP hdCs hdC hsxx hsxy
    hsyx hsyy hsoc hΔ
  exact equation_7_3_prime hV h1 h2 hP hC

/-- Feenstra, Problem 7.4(b), p. 251 (and p. 227), with general costs and the path's
differentiability proved: along a continuous path of Cournot equilibria with `π_yy < 0`, stability
`Δ > 0`, `y > 0` and `p' < 0`, home profits rise, `dπ/dt = y p' π_yy/Δ > 0`. -/
theorem problem_7_4_b_solved {C P dP dCs dC xp yp : ℝ → ℝ}
    {t₀ p'' cs'' c'' sxx sxy syx syy : ℝ}
    (hfa : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hC : HasDerivAt C (dC (yp t₀)) (yp t₀)) (hdC : HasDerivAt dC c'' (yp t₀))
    (hsxx : sxx = 2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'')
    (hsxy : sxy = dP (xp t₀ + yp t₀) + xp t₀ * p'')
    (hsyx : syx = dP (xp t₀ + yp t₀) + yp t₀ * p'')
    (hsyy : syy = 2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') (hsoc : syy < 0)
    (hΔ : 0 < sxx * syy - sxy * syx) (hy0 : 0 < yp t₀) (hslope : dP (xp t₀ + yp t₀) < 0) :
    HasDerivAt (fun t => cournotHomeProfit P C (xp t) (yp t))
        (yp t₀ * dP (xp t₀ + yp t₀) * (syy / (sxx * syy - sxy * syx))) t₀ ∧
      0 < yp t₀ * dP (xp t₀ + yp t₀) * (syy / (sxx * syy - sxy * syx)) := by
  obtain ⟨h1, h2, h3, -⟩ := cournotTariff_totalDiff_solved hfa hfb hx hy hP hdP hdCs hdC hsxx hsxy
    hsyx hsyy hsoc hΔ
  obtain ⟨k1, k2⟩ := problem_7_4_b h1 h3 hP hC hfb.self_of_nhds
  exact ⟨k1, k2 hy0 hslope h2⟩

/-- Feenstra, pp. 226–227, an instance of `cournotTariff_small_tariff_gain_exists`: inverse demand
`p(z) = 10 - z` on `z > 0`, marginal costs `1`, free-trade equilibrium `x = y = 3`. -/
theorem cournotTariff_small_tariff_gain_exists_example (L : ℝ) :
    ∃ xp yp : ℝ → ℝ, xp 0 = 3 ∧ yp 0 = 3 ∧
      (∀ᶠ t in 𝓝 0, 0 < xp t + yp t ∧
        10 - 1 * (xp t + yp t) + xp t * (-1) - (1 + t) = 0 ∧
        10 - 1 * (xp t + yp t) + yp t * (-1) - 1 = 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - 1 * z) xp yp L 0 <
          cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - 1 * z) xp yp L
            t := by
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-(3 + 3)) (10 - 1 * (3 + 3)) := by
    refine ((((hasDerivAt_id' (10 - 1 * (3 + 3) : ℝ)).const_sub 10).pow 2).div_const
      2).congr_deriv ?_
    norm_num
  obtain ⟨xp, yp, h1, h2, h3, -, -, -, h4⟩ := cournotTariff_small_tariff_gain_exists (L := L)
    (C := fun y => y) (c := 1) (cs := 1) (smoothDemandOn_linear 10 1 isOpen_Ioi (convex_Ioi 0))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (show (3 + 3 : ℝ) ∈ Ioi 0 by norm_num)
    (by norm_num) (by norm_num) (hasDerivAt_id' _) hV (by norm_num) (by norm_num) (by norm_num)
  exact ⟨xp, yp, h1, h2, h3, h4⟩

/-- Feenstra, p. 225, an instance of `cournotTariff_totalDiff_exists` with increasing marginal
costs: inverse demand `p(z) = 10 - z`, costs `x²/2` and `y²/2`, free-trade equilibrium `x = y =
5/2`; the responses to the tariff are `dx/dt = -3/8` and `dy/dt = 1/8`. -/
theorem cournotTariff_totalDiff_exists_example :
    ∃ xp yp : ℝ → ℝ, xp 0 = 5 / 2 ∧ yp 0 = 5 / 2 ∧
      (∀ᶠ t in 𝓝 0, 10 - (xp t + yp t) + xp t * (-1) - (xp t + t) = 0 ∧
        10 - (xp t + yp t) + yp t * (-1) - yp t = 0) ∧
      HasDerivAt xp (-3 / 8) 0 ∧ HasDerivAt yp (1 / 8) 0 := by
  obtain ⟨xp, yp, h1, h2, h3, -, h4, -, h5⟩ := cournotTariff_totalDiff_exists (t₀ := 0)
    (P := fun z => 10 - z) (dP := fun _ => -1) (dCs := fun x => x) (dC := fun y => y)
    (x₀ := 5 / 2) (y₀ := 5 / 2) (p'' := 0) (cs'' := 1) (c'' := 1) (sxx := -3) (sxy := -1)
    (syx := -1) (syy := -3) (contDiffAt_const.sub contDiffAt_id) contDiffAt_const contDiffAt_id
    contDiffAt_id ((hasDerivAt_id' _).const_sub 10) (hasDerivAt_const _ _) (hasDerivAt_id' _)
    (hasDerivAt_id' _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨xp, yp, h1, h2, h3, h4.congr_deriv (by norm_num), h5.congr_deriv (by norm_num)⟩

end Feenstra.TariffsDumping
