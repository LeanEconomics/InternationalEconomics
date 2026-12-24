/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.ForeignMonopoly
import FeenstraTariffsDumping.MonotonePaths

/-!
# Foreign monopoly: equilibrium paths without assuming differentiability (Feenstra, pp. 221–224)

The results of `ForeignMonopoly` along solution paths of the first-order condition, with the
differentiability (and even the continuity) of the path proved from primitives. The primitives are
the inverse demand `P` with derivatives `dP`, `d2P` on an open interval `D` of sales
(`SmoothDemandOn`), marginal cost `dCs` with derivative `d2Cs`, and the second-order condition
`2p' + xp'' - C*'' < 0` on `D`; the equilibrium condition is that sales `x(t) ∈ D` solve the
first-order condition for `t` near `t₀`. No continuity of `d2P` is used.

* Reusable, any exogenous specific shifter `s(t)` of marginal cost (tariff, minus a subsidy, an
  exchange rate): `monopoly_marginalProfit_strictAntiOn`, `monopolyPath_foc_of_isLocalMax` (profit
  maximisers solve the first-order condition), `monopolyPath_hasDerivAt`
  (`x' = s'/(2p' + xp'' - C*'')`), `monopolyPath_exists` (existence and uniqueness in `D`).
* Specific tariff: `equation_7_15_solved`, `equation_7_16_solved`,
  `foreignMonopoly_welfare_deriv_solved`; `branderSpencer_a_solved`, and `branderSpencer_a_exists`
  from a free-trade equilibrium only. `equation_7_15_solved_atPoint_false`: with the second-order
  condition only at the equilibrium itself, a path of solutions of the first-order condition can
  jump, so the condition on `D` (or continuity) cannot be dropped.
* Ad valorem tariff: `foreignMonopoly_adValorem_dx_solved`, `equation_7_20_solved`,
  `adValoremWelfare_deriv_solved`, `branderSpencer_b_solved`, `branderSpencer_b_exists`; here the
  elasticity is `η(x) = -p(x)/(x p'(x))`, the foreign price is `p(x(τ))/(1 + τ)`, and `η > 1`,
  `p > 0` and (7.19′) are derived.
* Instances: `smoothDemandOn_linear`, `smoothDemandOn_constElasticity`,
  `branderSpencer_a_exists_example`, `branderSpencer_b_exists_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Twice differentiable inverse demand on an open interval (open convex set) `D` of quantities:
`P' = dP` and `dP' = d2P` on `D`; `d2P` need not be continuous. -/
structure SmoothDemandOn (P dP d2P : ℝ → ℝ) (D : Set ℝ) : Prop where
  isOpen : IsOpen D
  convex : Convex ℝ D
  hasDeriv : ∀ z ∈ D, HasDerivAt P (dP z) z
  hasDeriv2 : ∀ z ∈ D, HasDerivAt dP (d2P z) z

/-- Linear inverse demand `a - bz` is an instance of `SmoothDemandOn` on any open interval. -/
theorem smoothDemandOn_linear (a b : ℝ) {D : Set ℝ} (hDo : IsOpen D) (hDc : Convex ℝ D) :
    SmoothDemandOn (fun z => a - b * z) (fun _ => -b) (fun _ => 0) D where
  isOpen := hDo
  convex := hDc
  hasDeriv := fun z _ => by simpa using ((hasDerivAt_id' z).const_mul b).const_sub a
  hasDeriv2 := fun z _ => hasDerivAt_const z _

/-- Constant-elasticity inverse demand `A z^(-k)` is an instance of `SmoothDemandOn` on `z > 0`. -/
theorem smoothDemandOn_constElasticity (A k : ℝ) :
    SmoothDemandOn (fun x => A * x ^ (-k)) (fun x => -k * A * x ^ (-k - 1))
      (fun x => k * (k + 1) * A * x ^ (-k - 2)) (Ioi 0) where
  isOpen := isOpen_Ioi
  convex := convex_Ioi 0
  hasDeriv := fun _ hx => (foreignMonopoly_constElasticity_hasDerivAt A k hx).1
  hasDeriv2 := fun _ hx => (foreignMonopoly_constElasticity_hasDerivAt A k hx).2

/-- The derivative of `p(x) + x p'(x) - C*'(x)` is `2p' + xp'' - C*''`. -/
theorem monopoly_marginalProfit_hasDerivAt {P dP d2P dCs d2Cs : ℝ → ℝ} {D : Set ℝ} {x : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x) (hx : x ∈ D) :
    HasDerivAt (fun x => P x + x * dP x - dCs x) (2 * dP x + x * d2P x - d2Cs x) x := by
  have h := equation_7_14_second (t := 0) (hP.hasDeriv x hx) (hP.hasDeriv2 x hx) (hdC x hx)
  simpa only [add_zero] using h

/-- The second-order condition on an interval `D` makes marginal profit strictly decreasing. -/
theorem monopoly_marginalProfit_strictAntiOn {P dP d2P dCs d2Cs : ℝ → ℝ} {D : Set ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0) :
    StrictAntiOn (fun x => P x + x * dP x - dCs x) D :=
  strictAntiOn_of_hasDerivAt_neg hP.convex
    (fun _ hx => monopoly_marginalProfit_hasDerivAt hP hdC hx) hsoc

/-- Feenstra, (7.14), p. 221: a local maximiser of the monopolist's profits (7.13) solves the
first-order condition; so the equilibrium condition below holds for paths of profit maximisers. -/
theorem monopolyPath_foc_of_isLocalMax {P dP d2P Cs dCs : ℝ → ℝ} {D : Set ℝ} {t x : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hC : ∀ x ∈ D, HasDerivAt Cs (dCs x) x) (hx : x ∈ D)
    (hmax : IsLocalMax (foreignMonopolyProfit P Cs t) x) :
    P x + x * dP x - (dCs x + t) = 0 :=
  hmax.hasDerivAt_eq_zero (equation_7_14 (hP.hasDeriv x hx) (hC x hx))

/-- Equilibrium path of a monopolist whose marginal cost is `C*'(x) + s(t)`, `s` any exogenous
differentiable path: if the second-order condition holds on the open interval `D` and sales
`x(t) ∈ D` solve the first-order condition for `t` near `t₀`, then `x` is differentiable at `t₀` and
`x' = s'/(2p' + xp'' - C*'')`. Neither continuity nor differentiability of `x` is assumed. -/
theorem monopolyPath_hasDerivAt {P dP d2P dCs d2Cs s xp : ℝ → ℝ} {D : Set ℝ} {t₀ s' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0) (hs : HasDerivAt s s' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + s t) = 0) :
    HasDerivAt xp (s' / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀))) t₀ := by
  have hx := hfoc.self_of_nhds.1
  exact TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (hP.isOpen.mem_nhds hx)
    (monopoly_marginalProfit_strictAntiOn hP hdC hsoc) (hfoc.mono fun _ h => h.1)
    (hfoc.mono fun t h => by linarith [h.2]) (monopoly_marginalProfit_hasDerivAt hP hdC hx) hs
    (hsoc _ hx).ne

/-- Existence of the equilibrium path of `monopolyPath_hasDerivAt` near an equilibrium `x₀ ∈ D` at
`t₀`, and its uniqueness in `D`. -/
theorem monopolyPath_exists {P dP d2P dCs d2Cs s : ℝ → ℝ} {D : Set ℝ} {t₀ s' x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0) (hs : HasDerivAt s s' t₀)
    (hx₀ : x₀ ∈ D) (h0 : P x₀ + x₀ * dP x₀ - (dCs x₀ + s t₀) = 0) :
    ∃ xp : ℝ → ℝ, xp t₀ = x₀ ∧
      (∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + s t) = 0) ∧
      HasDerivAt xp (s' / (2 * dP x₀ + x₀ * d2P x₀ - d2Cs x₀)) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x ∈ D, P x + x * dP x - (dCs x + s t) = 0 → x = xp t := by
  obtain ⟨xp, h1, h2, h3, h4⟩ := separableAntitonePath_exists hP.isOpen
    (monopoly_marginalProfit_strictAntiOn hP hdC hsoc)
    (fun x hx => (monopoly_marginalProfit_hasDerivAt hP hdC hx).continuousAt.continuousWithinAt)
    hx₀ (s := s) (by linarith) (monopoly_marginalProfit_hasDerivAt hP hdC hx₀) (hsoc _ hx₀).ne hs
  exact ⟨xp, h1, h2.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩, h3,
    h4.mono fun t ht x hx hx0 => ht x hx (by linarith)⟩

/-- Feenstra, (7.15), p. 221, with the path's differentiability proved: under the second-order
condition on `D`, sales solving (7.14) near `t₀` satisfy `dx/dt = 1/π*'' < 0`. -/
theorem equation_7_15_solved {P dP d2P dCs d2Cs xp : ℝ → ℝ} {D : Set ℝ} {t₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + t) = 0) :
    HasDerivAt xp (1 / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀))) t₀ ∧
      1 / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) < 0 :=
  ⟨monopolyPath_hasDerivAt hP hdC hsoc (hasDerivAt_id' t₀) hfoc,
    one_div_neg.2 (hsoc _ hfoc.self_of_nhds.1)⟩

/-- Feenstra, (7.16), p. 221, with the path's differentiability proved: the import price rises,
`dp/dt = p'/π*'' > 0`. -/
theorem equation_7_16_solved {P dP d2P dCs d2Cs xp : ℝ → ℝ} {D : Set ℝ} {t₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + t) = 0)
    (hslope : dP (xp t₀) < 0) :
    HasDerivAt (fun t => P (xp t))
        (dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀))) t₀ ∧
      0 < dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) := by
  have hx := hfoc.self_of_nhds.1
  exact equation_7_16 (hfoc.mono fun _ h => h.2) (equation_7_15_solved hP hdC hsoc hfoc).1
    (hP.hasDeriv _ hx) (hP.hasDeriv2 _ hx) (hdC _ hx) (hsoc _ hx) hslope

/-- Feenstra, (7.3) and (7.8), pp. 215–218, under foreign monopoly, with the path's
differentiability proved: `dW/dt = t/π*'' - x (p'/π*'' - 1)`. -/
theorem foreignMonopoly_welfare_deriv_solved {V P dP d2P dCs d2Cs xp : ℝ → ℝ} {D : Set ℝ}
    {L t₀ : ℝ} (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + t) = 0)
    (hV : HasDerivAt V (-xp t₀) (P (xp t₀))) :
    HasDerivAt (foreignMonopolyWelfare V P xp L)
      (t₀ / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) -
        xp t₀ * (dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) - 1)) t₀ := by
  refine (foreignMonopoly_welfare_deriv (L := L) hV (equation_7_15_solved hP hdC hsoc hfoc).1
    (hP.hasDeriv _ hfoc.self_of_nhds.1)).congr_deriv ?_
  ring

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, from primitives and the equilibrium
condition only: against a foreign monopolist with constant marginal cost `c`, second-order condition
`2p' + xp'' < 0` on `D`, if marginal revenue is steeper than demand at free trade
(`p' + x p'' < 0`), a specific tariff lowers the foreign price `p(x(t)) - t` and a small tariff
raises home welfare. -/
theorem branderSpencer_a_solved {V P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {L c : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ t in 𝓝 0, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (c + t) = 0)
    (hmr : dP (xp 0) + xp 0 * d2P (xp 0) < 0) (hx0 : 0 < xp 0)
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    (∃ q < 0, HasDerivAt (fun t => P (xp t) - t) q 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare V P xp L 0 < foreignMonopolyWelfare V P xp L t := by
  have hdC : ∀ x ∈ D, HasDerivAt (fun _ => c) ((fun _ => (0 : ℝ)) x) x := fun x _ =>
    hasDerivAt_const x c
  have hsoc' : ∀ x ∈ D, 2 * dP x + x * d2P x - (fun _ => (0 : ℝ)) x < 0 := fun x hx => by
    simpa using hsoc x hx
  have hD0 := hfoc.self_of_nhds.1
  have hs0 := hsoc' _ hD0
  have hx := (equation_7_15_solved (t₀ := 0) hP hdC hsoc' hfoc).1
  have hpt := (equation_7_17 (p' := dP (xp 0)) hs0).1.2 (by simp only; linarith)
  have hq : dP (xp 0) / (2 * dP (xp 0) + xp 0 * d2P (xp 0) - 0) - 1 < 0 := by simpa using hpt
  refine ⟨⟨_, hq, ?_⟩, tariff_small_gain_of_deriv_pos
    (foreignMonopoly_welfare_deriv_solved (L := L) hP hdC hsoc' hfoc hV) ?_⟩
  · refine (((hP.hasDeriv _ hD0).comp 0 hx).fun_sub (hasDerivAt_id' 0)).congr_deriv ?_
    ring
  · rw [zero_div, zero_sub]
    nlinarith

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, starting from a free-trade
equilibrium `x₀ > 0` only: the path of tariff equilibria exists near free trade (and is unique in
`D`), the foreign price falls and a small tariff raises home welfare. -/
theorem branderSpencer_a_exists {V P dP d2P : ℝ → ℝ} {D : Set ℝ} {L c x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x < 0) (hx₀ : x₀ ∈ D)
    (h0 : P x₀ + x₀ * dP x₀ = c) (hmr : dP x₀ + x₀ * d2P x₀ < 0) (hpos : 0 < x₀)
    (hV : HasDerivAt V (-x₀) (P x₀)) :
    ∃ xp : ℝ → ℝ, xp 0 = x₀ ∧
      (∀ᶠ t in 𝓝 0, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (c + t) = 0) ∧
      (∀ᶠ t in 𝓝 0, ∀ x ∈ D, P x + x * dP x - (c + t) = 0 → x = xp t) ∧
      (∃ q < 0, HasDerivAt (fun t => P (xp t) - t) q 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare V P xp L 0 < foreignMonopolyWelfare V P xp L t := by
  obtain ⟨xp, h1, h2, -, h4⟩ := monopolyPath_exists (dCs := fun _ => c) (d2Cs := fun _ => 0)
    (s := fun t => t) (t₀ := 0) hP (fun x _ => hasDerivAt_const x c)
    (fun x hx => by simpa using hsoc x hx) (hasDerivAt_id' 0) hx₀ (by linarith)
  subst h1
  obtain ⟨h5, h6⟩ := branderSpencer_a_solved (L := L) hP hsoc h2 hmr hpos hV
  exact ⟨xp, rfl, h2, h4, h5, h6⟩

/-- Feenstra, (7.15), p. 221: the second-order condition at the equilibrium itself is not enough for
a path of solutions of the first-order condition to be differentiable, because the path may jump to
another solution. Here `p(x) = 7/2 - (3/2)x + x²/3`, `C*' = 3/2`, so (7.14) reads
`(x - 1)(x - 2) = t`; the path that is `1` at `t = 0` and `3/2 + √(1/4 + t)` elsewhere solves it,
and `p' < 0` and `π*'' = -1 < 0` hold at `x = 1`. So the condition on an interval containing the
path (or continuity of the path) is needed in `equation_7_15_solved`. -/
theorem equation_7_15_solved_atPoint_false :
    ¬ ∀ P dP d2P xp : ℝ → ℝ, ∀ c : ℝ, (∀ x, HasDerivAt P (dP x) x) →
      (∀ x, HasDerivAt dP (d2P x) x) →
      (∀ᶠ t in 𝓝 0, P (xp t) + xp t * dP (xp t) - (c + t) = 0) → dP (xp 0) < 0 →
      2 * dP (xp 0) + xp 0 * d2P (xp 0) < 0 → DifferentiableAt ℝ xp 0 := by
  intro h
  have hd := h (fun x => 7 / 2 - 3 / 2 * x + x ^ 2 / 3) (fun x => -(3 / 2) + 2 * x / 3)
    (fun _ => 2 / 3) (fun t => if t = 0 then 1 else 3 / 2 + √(1 / 4 + t)) (3 / 2) ?_ ?_ ?_
    (by norm_num) (by norm_num)
  · have hc := hd.continuousAt
    have h1 : Tendsto (fun t : ℝ => if t = 0 then (1 : ℝ) else 3 / 2 + √(1 / 4 + t)) (𝓝[≠] 0)
        (𝓝 1) := by
      simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (if t = 0 then (1 : ℝ) else 3 / 2 + √(1 / 4 + t)) < 3 / 2 :=
      h1.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    have h4' : t ≠ 0 := h4
    rw [ite_eq_right h4'] at h3
    linarith [Real.sqrt_nonneg (1 / 4 + t)]
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (3 / 2)).const_sub (7 / 2)).fun_add
      ((hasDerivAt_pow 2 x).div_const 3)).congr_deriv ?_
    push_cast
    ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul 2).div_const 3).const_add (-(3 / 2))).congr_deriv ?_
    ring
  · filter_upwards [lt_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)] with t ht
    by_cases ht0 : t = 0
    · simp only [ht0, ite_true]
      norm_num
    · simp only [ht0, ite_false]
      have hsq : √(1 / 4 + t) ^ 2 = 1 / 4 + t := Real.sq_sqrt (by linarith)
      linear_combination hsq

/-- Feenstra, p. 223 (above (7.19′)), with the path's differentiability proved: under an ad valorem
tariff with constant marginal cost `c > 0` and downward-sloping marginal revenue on `D`,
`dx/dτ = c/(2p' + xp'') < 0`, and `dp/dτ = p' dx/dτ > 0` when `p' < 0`. -/
theorem foreignMonopoly_adValorem_dx_solved {P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {τ₀ c : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hslope : dP (xp τ₀) < 0) :
    HasDerivAt xp (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀))) τ₀ ∧
      c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)) < 0 ∧
      HasDerivAt (fun τ => P (xp τ))
        (dP (xp τ₀) * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)))) τ₀ ∧
      0 < dP (xp τ₀) * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀))) := by
  have hs : HasDerivAt (fun τ : ℝ => (1 + τ) * c) c τ₀ := by
    simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const c
  have hx := monopolyPath_hasDerivAt (dCs := fun _ => 0) (d2Cs := fun _ => 0) hP
    (fun x _ => hasDerivAt_const x 0) (fun x hx => by simpa using hmr x hx) hs
    (hfoc.mono fun t ht => ⟨ht.1, by simpa using ht.2⟩)
  simp only [sub_zero] at hx
  have hD0 := hfoc.self_of_nhds.1
  have hneg := div_neg_of_pos_of_neg hc (hmr _ hD0)
  exact ⟨hx, hneg, (hP.hasDeriv _ hD0).comp τ₀ hx, mul_pos_of_neg_of_neg hslope hneg⟩

/-- Under (7.18) with `c > 0`, `1 + τ > 0`, `x > 0` and `p' < 0`, the price is positive, demand is
elastic (`η > 1`) and the foreign price is `p/(1 + τ) = c η/(η - 1)`, (7.19′). -/
theorem monopoly_adValorem_elasticity {p x p' τ c : ℝ} (hx : 0 < x) (hp' : p' < 0) (hc : 0 < c)
    (hτ : 0 < 1 + τ) (hfoc : p + x * p' - (1 + τ) * c = 0) :
    0 < p ∧ 1 < foreignMonopolyElasticity p x p' ∧
      p / (1 + τ) = c * (foreignMonopolyElasticity p x p' /
        (foreignMonopolyElasticity p x p' - 1)) := by
  have hxp : x * p' < 0 := mul_neg_of_pos_of_neg hx hp'
  have hτc : 0 < (1 + τ) * c := mul_pos hτ hc
  have hp : 0 < p := by linarith
  have hη : 1 < foreignMonopolyElasticity p x p' := by
    unfold foreignMonopolyElasticity
    rw [lt_div_iff_of_neg hxp]
    linarith
  refine ⟨hp, hη, ?_⟩
  rw [mul_comm c]
  exact equation_7_19_prime hτ.ne' (by linarith) (by linarith)
    ((equation_7_19 hp.ne').2.1 (by linarith))

/-- Feenstra, (7.20), p. 223, with the path's differentiability and (7.19′) proved: with constant
marginal cost `c > 0`, `p*(τ) = p(x(τ))/(1 + τ)` and `η(x) = -p(x)/(x p'(x))`,
`dp*/dτ = -η' (dx/dτ) c/(η - 1)²` with `dx/dτ = c/(2p' + xp'')`, and `dp*/dτ < 0` iff `η' < 0`. -/
theorem equation_7_20_solved {P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {τ₀ c η' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hτ : 0 < 1 + τ₀) (hx0 : 0 < xp τ₀) (hslope : dP (xp τ₀) < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' (xp τ₀)) :
    HasDerivAt (fun τ => P (xp τ) / (1 + τ))
        (-(η' * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)))) * c /
          (foreignMonopolyElasticity (P (xp τ₀)) (xp τ₀) (dP (xp τ₀)) - 1) ^ 2) τ₀ ∧
      (-(η' * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)))) * c /
          (foreignMonopolyElasticity (P (xp τ₀)) (xp τ₀) (dP (xp τ₀)) - 1) ^ 2 < 0 ↔ η' < 0) := by
  obtain ⟨hx, hneg, -, -⟩ := foreignMonopoly_adValorem_dx_solved hP hmr hfoc hc hslope
  have hD0 := hfoc.self_of_nhds.1
  have hη1 := (monopoly_adValorem_elasticity hx0 hslope hc hτ hfoc.self_of_nhds.2).2.1
  have hη1' : foreignMonopolyElasticity (P (xp τ₀)) (xp τ₀) (dP (xp τ₀)) - 1 ≠ 0 := by linarith
  have hps : ∀ᶠ s in 𝓝 τ₀, P (xp s) / (1 + s) =
      c * (foreignMonopolyElasticity (P (xp s)) (xp s) (dP (xp s)) /
        (foreignMonopolyElasticity (P (xp s)) (xp s) (dP (xp s)) - 1)) := by
    filter_upwards [hfoc, hx.continuousAt.eventually (lt_mem_nhds hx0),
      ((hP.hasDeriv2 _ hD0).continuousAt.comp hx.continuousAt).eventually (Iio_mem_nhds hslope),
      (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hτ)] with s k1 k2 k3 k4
    exact (monopoly_adValorem_elasticity k2 k3 hc k4 k1.2).2.2
  exact ⟨(equation_7_20 hps hx hη hη1').1, equation_7_20_sign hneg hc hη1'⟩

/-- Feenstra, p. 223, with the path's differentiability proved: at free trade the derivative of
welfare under an ad valorem tariff is `-x dp*/dτ`, with `dp*/dτ` from (7.20). -/
theorem adValoremWelfare_deriv_solved {V P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {L c η' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 0, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hx0 : 0 < xp 0) (hslope : dP (xp 0) < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' (xp 0))
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    HasDerivAt (adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L)
      (-xp 0 * (-(η' * (c / (2 * dP (xp 0) + xp 0 * d2P (xp 0)))) * c /
        (foreignMonopolyElasticity (P (xp 0)) (xp 0) (dP (xp 0)) - 1) ^ 2)) 0 :=
  adValoremWelfare_deriv (by simpa using hV)
    (equation_7_20_solved hP hmr hfoc hc (by norm_num) hx0 hslope hη).1
    (foreignMonopoly_adValorem_dx_solved hP hmr hfoc hc hslope).1

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, from primitives and the equilibrium
condition only: with constant marginal cost `c > 0`, downward-sloping demand and marginal revenue,
and an elasticity `η(x) = -p/(x p')` that rises as imports fall (`η' < 0`), an ad valorem tariff
lowers the foreign price `p* = p/(1 + τ)` and a small tariff raises home welfare. -/
theorem branderSpencer_b_solved {V P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {L c η' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 0, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hx0 : 0 < xp 0) (hslope : dP (xp 0) < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' (xp 0)) (hηd : η' < 0)
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    (∃ q < 0, HasDerivAt (fun τ => P (xp τ) / (1 + τ)) q 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L 0 <
        adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L τ := by
  obtain ⟨h1, h2⟩ := equation_7_20_solved hP hmr hfoc hc (by norm_num) hx0 hslope hη
  refine ⟨⟨_, h2.2 hηd, h1⟩, tariff_small_gain_of_deriv_pos
    (adValoremWelfare_deriv_solved hP hmr hfoc hc hx0 hslope hη hV) ?_⟩
  exact mul_pos_of_neg_of_neg (by linarith) (h2.2 hηd)

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, starting from a free-trade
equilibrium `x₀ > 0` only: the path of tariff equilibria exists near free trade. -/
theorem branderSpencer_b_exists {V P dP d2P : ℝ → ℝ} {D : Set ℝ} {L c η' x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0) (hx₀ : x₀ ∈ D)
    (h0 : P x₀ + x₀ * dP x₀ = c) (hc : 0 < c) (hpos : 0 < x₀) (hslope : dP x₀ < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' x₀) (hηd : η' < 0)
    (hV : HasDerivAt V (-x₀) (P x₀)) :
    ∃ xp : ℝ → ℝ, xp 0 = x₀ ∧
      (∀ᶠ τ in 𝓝 0, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) ∧
      (∀ᶠ τ in 𝓝 0, ∀ x ∈ D, P x + x * dP x - (1 + τ) * c = 0 → x = xp τ) ∧
      (∃ q < 0, HasDerivAt (fun τ => P (xp τ) / (1 + τ)) q 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L 0 <
        adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L τ := by
  have hs : HasDerivAt (fun τ : ℝ => (1 + τ) * c) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const c
  obtain ⟨xp, h1, h2, -, h4⟩ := monopolyPath_exists (dCs := fun _ => 0) (d2Cs := fun _ => 0)
    hP (fun x _ => hasDerivAt_const x 0) (fun x hx => by simpa using hmr x hx) hs hx₀
    (by linarith)
  simp only [zero_add] at h2 h4
  subst h1
  obtain ⟨h5, h6⟩ := branderSpencer_b_solved (L := L) hP hmr h2 hc hpos hslope hη hηd hV
  exact ⟨xp, rfl, h2, h4, h5, h6⟩

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, an instance of
`branderSpencer_a_exists`: demand `p(x) = 10 - x`, consumer surplus `V(p) = (10 - p)²/2`, marginal
cost `2`, free-trade sales `4`. -/
theorem branderSpencer_a_exists_example (L : ℝ) :
    ∃ xp : ℝ → ℝ, xp 0 = 4 ∧
      (∀ᶠ t in 𝓝 0, 0 < xp t ∧ 10 - 1 * xp t + xp t * (-1) - (2 + t) = 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - 1 * x) xp L 0 <
          foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - 1 * x) xp L t := by
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-4) (10 - 1 * 4) := by
    refine ((((hasDerivAt_id' (10 - 1 * 4 : ℝ)).const_sub 10).pow 2).div_const 2).congr_deriv ?_
    norm_num
  obtain ⟨xp, h1, h2, -, -, h5⟩ := branderSpencer_a_exists (L := L) (c := 2)
    (smoothDemandOn_linear 10 1 isOpen_Ioi (convex_Ioi 0)) (fun x _ => by norm_num)
    (show (4 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (by norm_num) (by norm_num) hV
  exact ⟨xp, h1, h2, h5⟩

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, an instance of
`branderSpencer_b_exists`: demand `p(x) = 10 - x` (elasticity `(10 - x)/x`, decreasing), marginal
cost `2`, free-trade sales `4`. -/
theorem branderSpencer_b_exists_example (L : ℝ) :
    ∃ xp : ℝ → ℝ, xp 0 = 4 ∧
      (∀ᶠ τ in 𝓝 0, 0 < xp τ ∧ 10 - 1 * xp τ + xp τ * (-1) - (1 + τ) * 2 = 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        adValoremWelfare (fun p => (10 - p) ^ 2 / 2) (fun τ => (10 - 1 * xp τ) / (1 + τ)) xp L 0 <
          adValoremWelfare (fun p => (10 - p) ^ 2 / 2) (fun τ => (10 - 1 * xp τ) / (1 + τ)) xp L
            τ := by
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-4) (10 - 1 * 4) := by
    refine ((((hasDerivAt_id' (10 - 1 * 4 : ℝ)).const_sub 10).pow 2).div_const 2).congr_deriv ?_
    norm_num
  have hη : HasDerivAt (fun x : ℝ => foreignMonopolyElasticity (10 - 1 * x) x (-1)) (-5 / 8) 4 := by
    unfold foreignMonopolyElasticity
    refine ((((hasDerivAt_id' (4 : ℝ)).const_mul 1).const_sub 10).fun_neg.fun_div
      ((hasDerivAt_id' (4 : ℝ)).mul_const (-1)) (by norm_num)).congr_deriv ?_
    norm_num
  obtain ⟨xp, h1, h2, -, -, h5⟩ := branderSpencer_b_exists (L := L) (c := 2)
    (smoothDemandOn_linear 10 1 isOpen_Ioi (convex_Ioi 0)) (fun x _ => by norm_num)
    (show (4 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη
    (by norm_num) hV
  exact ⟨xp, h1, h2, h5⟩

end Feenstra.TariffsDumping
