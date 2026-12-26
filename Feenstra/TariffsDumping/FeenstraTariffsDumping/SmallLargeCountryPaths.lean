/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.LargeCountry
import FeenstraTariffsDumping.MonotonePaths
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Small and large country: supply and world prices without assuming differentiability
(Feenstra, Ch. 7, pp. 215–220)

The results of `SmallCountry` and `LargeCountry` with the differentiability (and continuity) of the
supply function `S(p)` and of the world price `p*(t)` proved from primitives.

* `CompetitiveHome`: demand `d` and consumer surplus `V` (`V' = -d`) on an open interval `Q` of
  prices, a cost function with `C'' > 0` on an open interval `D` of outputs, and supply `S(p) ∈ D`
  with price equal to marginal cost, `C'(S(p)) = p`, on `Q`. Nothing is assumed about `S` beyond
  this equation. Instance: `competitiveHome_example`.
* Supply: `competitiveSupply_hasDerivAt` (`S' = 1/C''`, local form), `competitiveSupply_exists`,
  `smallCountry_supply_deriv_solved`, `smallCountry_dm_dp_solved`.
* Small country: `equation_7_4_solved`, `equation_7_4_prime_solved`, `equation_7_5_solved`,
  `smallCountry_unique_critical_solved`, `smallCountry_globalMax_solved` (the optimal tariff is
  zero), with the instance `smallCountry_solved_example`. All hold for tariffs that keep the price
  in `Q`, for example `Q = (0, ∞)`; `Q = ℝ` gives the statements of `SmallCountry`.
* Large country: `largeCountryPath_hasDerivAt`, `largeCountryPath_exists` (reusable: any
  exogenous wedge `s(t)` in `M(p* + s(t)) = X(p*)`), `largeCountry_foreignPrice_deriv_solved`,
  `equation_7_8_solved`, `largeCountry_small_tariff_gain_solved`, and
  `largeCountry_small_tariff_gain_exists` from a free-trade equilibrium only, with the instance
  `largeCountry_solved_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Primitives of a competitive home economy (Feenstra, pp. 213–216) on an open interval `Q` of
prices and an open interval `D` of outputs: demand `d` with derivative `d'`, consumer surplus `V`
with `V' = -d` (7.1), costs `C` with `C' = dC`, `C'' = d2C > 0`, and supply `S` defined by
`C'(S(p)) = p`. -/
structure CompetitiveHome (V C d d' dC d2C S : ℝ → ℝ) (Q D : Set ℝ) : Prop where
  isOpen_prices : IsOpen Q
  convex_prices : Convex ℝ Q
  isOpen_outputs : IsOpen D
  convex_outputs : Convex ℝ D
  surplus : ∀ q ∈ Q, HasDerivAt V (-d q) q
  demand : ∀ q ∈ Q, HasDerivAt d (d' q) q
  cost : ∀ y ∈ D, HasDerivAt C (dC y) y
  marginalCost : ∀ y ∈ D, HasDerivAt dC (d2C y) y
  marginalCost_pos : ∀ y ∈ D, 0 < d2C y
  supply_mem : ∀ q ∈ Q, S q ∈ D
  supply_foc : ∀ q ∈ Q, dC (S q) = q

/-- An instance of `CompetitiveHome` on positive prices and outputs: demand `d(p) = 2/p`, consumer
surplus `V(p) = -2 log p`, costs `C(y) = y²/2`, supply `S(p) = p`. -/
theorem competitiveHome_example :
    CompetitiveHome (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
      (fun q => 2 * -(q ^ 2)⁻¹) (fun y => y) (fun _ => 1) (fun q => q) (Ioi 0) (Ioi 0) where
  isOpen_prices := isOpen_Ioi
  convex_prices := convex_Ioi 0
  isOpen_outputs := isOpen_Ioi
  convex_outputs := convex_Ioi 0
  surplus := fun q hq =>
    ((Real.hasDerivAt_log (ne_of_gt hq)).const_mul (-2)).congr_deriv (by ring)
  demand := fun q hq => (hasDerivAt_inv (ne_of_gt hq)).const_mul 2
  cost := fun y _ => ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by push_cast; ring)
  marginalCost := fun y _ => hasDerivAt_id' y
  marginalCost_pos := fun _ _ => one_pos
  supply_mem := fun _ hq => hq
  supply_foc := fun _ _ => rfl

/-- Feenstra, p. 216 (below (7.5)): price equal to marginal cost near `q`, `C'(S(r)) = r` with
`C'' > 0` on an open interval `D` containing the outputs, makes supply differentiable with
`S'(q) = 1/C''(S(q))`; neither continuity nor differentiability of `S` is assumed. -/
theorem competitiveSupply_hasDerivAt {S dC d2C : ℝ → ℝ} {D : Set ℝ} {q : ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hdC : ∀ y ∈ D, HasDerivAt dC (d2C y) y) (hpos : ∀ y ∈ D, 0 < d2C y)
    (hS : ∀ᶠ r in 𝓝 q, S r ∈ D ∧ dC (S r) = r) : HasDerivAt S (1 / d2C (S q)) q := by
  have hq := hS.self_of_nhds.1
  exact TwoSectorModels.separablePath_hasDerivAt_of_strictMonoOn (hDo.mem_nhds hq)
    (strictMonoOn_of_hasDerivAt_pos hDc hdC hpos) (hS.mono fun _ h => h.1)
    (hS.mono fun _ h => h.2) (hdC _ hq) (hasDerivAt_id' q) (hpos _ hq).ne'

/-- Existence and uniqueness of the supply function: if `C'' > 0` on `D` and marginal cost takes
every price in `Q` on `D`, there is a supply function on `Q` with price equal to marginal cost, and
any two agree on `Q`. -/
theorem competitiveSupply_exists {dC d2C : ℝ → ℝ} {Q D : Set ℝ} (hDc : Convex ℝ D)
    (hdC : ∀ y ∈ D, HasDerivAt dC (d2C y) y) (hpos : ∀ y ∈ D, 0 < d2C y) (hQ : Q ⊆ dC '' D) :
    ∃ S : ℝ → ℝ, (∀ q ∈ Q, S q ∈ D ∧ dC (S q) = q) ∧
      ∀ S₁ : ℝ → ℝ, (∀ q ∈ Q, S₁ q ∈ D ∧ dC (S₁ q) = q) → EqOn S₁ S Q := by
  refine ⟨Function.invFunOn dC D, fun q hq => Function.invFunOn_pos (hQ hq), fun S₁ h₁ q hq => ?_⟩
  have h := Function.invFunOn_pos (hQ hq)
  exact (strictMonoOn_of_hasDerivAt_pos hDc hdC hpos).injOn (h₁ q hq).1 h.1
    ((h₁ q hq).2.trans h.2.symm)

/-- Feenstra, p. 216 (below (7.5)), with the differentiability of supply proved: `S'(p) = 1/C''`. -/
theorem smallCountry_supply_deriv_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {q : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hq : q ∈ Q) :
    HasDerivAt S (1 / d2C (S q)) q :=
  competitiveSupply_hasDerivAt H.isOpen_outputs H.convex_outputs H.marginalCost H.marginalCost_pos
    (Filter.mem_of_superset (H.isOpen_prices.mem_nhds hq) fun r hr =>
      ⟨H.supply_mem r hr, H.supply_foc r hr⟩)

/-- Feenstra, p. 216 (below (7.5)), with the differentiability of supply proved: import demand
`M = d - S` has slope `dm/dp = d'(p) - 1/C''`, negative when `d'(p) ≤ 0`. -/
theorem smallCountry_dm_dp_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {q : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hq : q ∈ Q) :
    HasDerivAt (fun r => d r - S r) (d' q - 1 / d2C (S q)) q ∧
      (d' q ≤ 0 → d' q - 1 / d2C (S q) < 0) := by
  refine ⟨(H.demand q hq).fun_sub (smallCountry_supply_deriv_solved H hq), fun hd => ?_⟩
  have := one_div_pos.2 (H.marginalCost_pos _ (H.supply_mem q hq))
  linarith

/-- Feenstra, (7.8), p. 218, at one tariff `t` and with the differentiability of supply proved: if
the world price has derivative `q` at `t` and the domestic price `p*(t) + t` lies in `Q`, then
`dW/dt = t (dm/dp)(dp/dt) - m dp*/dt` with `dm/dp = d' - 1/C''`. -/
theorem largeCountry_welfare_hasDerivAt {V C d d' dC d2C S pstar : ℝ → ℝ} {Q D : Set ℝ} {L t q : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (ht : pstar t + t ∈ Q)
    (hps : HasDerivAt pstar q t) :
    HasDerivAt (largeCountryWelfare V C d S pstar L)
      (t * (d' (pstar t + t) - 1 / d2C (S (pstar t + t))) * (q + 1) -
        (d (pstar t + t) - S (pstar t + t)) * q) t := by
  have hp : HasDerivAt (fun s => pstar s + s) (q + 1) t := hps.fun_add (hasDerivAt_id' t)
  have hy : HasDerivAt (fun s => S (pstar s + s)) (1 / d2C (S (pstar t + t)) * (q + 1)) t :=
    (smallCountry_supply_deriv_solved H ht).comp (h := fun s => pstar s + s) t hp
  have hm : HasDerivAt (fun s => d (pstar s + s) - S (pstar s + s))
      ((d' (pstar t + t) - 1 / d2C (S (pstar t + t))) * (q + 1)) t :=
    (smallCountry_dm_dp_solved H ht).1.comp (h := fun s => pstar s + s) t hp
  have hV' : HasDerivAt V
      (-((d (pstar t + t) - S (pstar t + t)) + S (pstar t + t))) (pstar t + t) := by
    simpa using H.surplus _ ht
  have h := equation_7_3_tariff (L := L) hV' hps hm hy (H.cost _ (H.supply_mem _ ht))
  rw [H.supply_foc _ ht] at h
  unfold largeCountryWelfare
  refine h.congr_deriv ?_
  ring

/-- Feenstra, (7.4), p. 216, with the differentiability of supply proved: at every tariff that keeps
the price in `Q`, `dW/dt = t (dm/dp)`, `dm/dp = d'(p) - 1/C''(S(p))`, `p = p* + t`. -/
theorem equation_7_4_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar t : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (ht : pstar + t ∈ Q) :
    HasDerivAt (smallCountryWelfare V C d S L pstar)
      (t * (d' (pstar + t) - 1 / d2C (S (pstar + t)))) t := by
  have h := largeCountry_welfare_hasDerivAt (L := L) H ht (hasDerivAt_const t pstar)
  exact h.congr_deriv (by ring)

/-- Feenstra, (7.4′), p. 216, with the differentiability of supply proved: free trade is a critical
point of welfare. -/
theorem equation_7_4_prime_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hp : pstar ∈ Q) :
    HasDerivAt (smallCountryWelfare V C d S L pstar) 0 0 := by
  simpa using equation_7_4_solved (L := L) (pstar := pstar) (t := 0) H (by simpa using hp)

/-- Feenstra, (7.5), p. 216, with the differentiability of supply proved: if `d'` is continuous at
`p*` and `C''` at `S(p*)`, the second derivative of welfare at free trade is
`dm/dp = d'(p*) - 1/C''`, negative when `d'(p*) ≤ 0`. -/
theorem equation_7_5_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hp : pstar ∈ Q) (hd'c : ContinuousAt d' pstar)
    (hd2C : ContinuousAt d2C (S pstar)) :
    HasDerivAt (deriv (smallCountryWelfare V C d S L pstar)) (d' pstar - 1 / d2C (S pstar)) 0 ∧
      (d' pstar ≤ 0 → d' pstar - 1 / d2C (S pstar) < 0) := by
  refine ⟨?_, (smallCountry_dm_dp_solved H hp).2⟩
  have hadd : ContinuousAt (fun t : ℝ => pstar + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), pstar + t ∈ Q :=
    hadd.eventually (by simpa using H.isOpen_prices.mem_nhds hp)
  have hne : d2C (S pstar) ≠ 0 := (H.marginalCost_pos _ (H.supply_mem _ hp)).ne'
  have hg : ContinuousAt (fun q => d' q - 1 / d2C (S q)) pstar :=
    hd'c.sub (continuousAt_const.div (ContinuousAt.comp (g := d2C) hd2C
      (smallCountry_supply_deriv_solved H hp).continuousAt) hne)
  have hg' : ContinuousAt (fun t => d' (pstar + t) - 1 / d2C (S (pstar + t))) 0 :=
    ContinuousAt.comp (g := fun q => d' q - 1 / d2C (S q)) (by simpa using hg) hadd
  have h := smallCountry_hasDerivAt_mul_zero hg'
  simp only [add_zero] at h
  exact h.congr_of_eventuallyEq
    (hev.mono fun t ht => (equation_7_4_solved (L := L) H ht).deriv)

/-- Feenstra, p. 216, from primitives and price = marginal cost only: with `d' ≤ 0`, `t = 0` is the
only critical point of welfare among the tariffs that keep the price in `Q`. -/
theorem smallCountry_unique_critical_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ}
    {L pstar t : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D) (hd' : ∀ q ∈ Q, d' q ≤ 0)
    (ht : pstar + t ∈ Q) :
    deriv (smallCountryWelfare V C d S L pstar) t = 0 ↔ t = 0 := by
  rw [(equation_7_4_solved (L := L) H ht).deriv, mul_eq_zero, or_iff_left]
  exact ((smallCountry_dm_dp_solved H ht).2 (hd' _ ht)).ne

/-- A function whose derivative is `t g(t)` with `g < 0` on a convex set `T` containing `0` has a
strict maximum over `T` at `0`. -/
theorem smallCountry_globalMaxOn_of_deriv {W g : ℝ → ℝ} {T : Set ℝ} (hT : Convex ℝ T)
    (h0 : (0 : ℝ) ∈ T) (hW : ∀ t ∈ T, HasDerivAt W (t * g t) t) (hg : ∀ t ∈ T, g t < 0) {t : ℝ}
    (htT : t ∈ T) (ht : t ≠ 0) : W t < W 0 := by
  have hc : ∀ s ∈ T, ContinuousAt W s := fun s hs => (hW s hs).continuousAt
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hmono : StrictMonoOn W (T ∩ Iic 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (hT.inter (convex_Iic 0))
        (fun s hs => (hc s hs.1).continuousWithinAt)
        (fun s hs => (hW s (interior_subset hs).1).hasDerivWithinAt) fun s hs => ?_
      have hs0 : s < 0 := by
        have := interior_mono inter_subset_right hs
        rwa [interior_Iic] at this
      exact mul_pos_of_neg_of_neg hs0 (hg s (interior_subset hs).1)
    exact hmono ⟨htT, hlt.le⟩ ⟨h0, mem_Iic.2 le_rfl⟩ hlt
  · have hanti : StrictAntiOn W (T ∩ Ici 0) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (hT.inter (convex_Ici 0))
        (fun s hs => (hc s hs.1).continuousWithinAt)
        (fun s hs => (hW s (interior_subset hs).1).hasDerivWithinAt) fun s hs => ?_
      have hs0 : 0 < s := by
        have := interior_mono inter_subset_right hs
        rwa [interior_Ici] at this
      exact mul_neg_of_pos_of_neg hs0 (hg s (interior_subset hs).1)
    exact hanti ⟨h0, mem_Ici.2 le_rfl⟩ ⟨htT, hgt.le⟩ hgt

/-- Feenstra, p. 216, from primitives and price = marginal cost only: the optimal tariff for a small
country is zero. With `d' ≤ 0` and `C'' > 0`, free trade gives strictly higher welfare than any
other tariff (or import subsidy) that keeps the price in `Q`. -/
theorem smallCountry_globalMax_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar t : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hd' : ∀ q ∈ Q, d' q ≤ 0) (hp : pstar ∈ Q)
    (htQ : pstar + t ∈ Q) (ht : t ≠ 0) :
    smallCountryWelfare V C d S L pstar t < smallCountryWelfare V C d S L pstar 0 := by
  refine smallCountry_globalMaxOn_of_deriv (T := (fun s => pstar + s) ⁻¹' Q)
    (g := fun s => d' (pstar + s) - 1 / d2C (S (pstar + s)))
    (H.convex_prices.translate_preimage_right _) (by simpa using hp)
    (fun s hs => equation_7_4_solved H hs)
    (fun s hs => (smallCountry_dm_dp_solved H hs).2 (hd' _ hs)) htQ ht

/-- Feenstra, p. 216, an instance of `smallCountry_globalMax_solved` on positive prices: demand
`2/p`, consumer surplus `-2 log p`, costs `y²/2`; any tariff `t ≠ 0` with `p* + t > 0` lowers
welfare. -/
theorem smallCountry_solved_example {L pstar t : ℝ} (hp : 0 < pstar) (htQ : 0 < pstar + t)
    (ht : t ≠ 0) :
    smallCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
        (fun q => q) L pstar t <
      smallCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
        (fun q => q) L pstar 0 :=
  smallCountry_globalMax_solved competitiveHome_example
    (fun q _ => by have : 0 ≤ (q ^ 2)⁻¹ := by positivity
                   linarith) hp htQ ht

/-- The excess supply `X(r) - M(r + w)` in the market for imports is strictly increasing in the
world price `r` where `r ∈ E` and `r + w ∈ Q`, when `X' > 0` on `E` and `M' ≤ 0` on `Q`. -/
theorem largeCountry_excessSupply_strictMonoOn {M M' X X' : ℝ → ℝ} {Q E : Set ℝ} (hQc : Convex ℝ Q)
    (hEc : Convex ℝ E) (hM : ∀ r ∈ Q, HasDerivAt M (M' r) r) (hM' : ∀ r ∈ Q, M' r ≤ 0)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (w : ℝ) :
    StrictMonoOn (fun r => X r - M (r + w)) {r | r ∈ E ∧ r + w ∈ Q} := by
  have h1 := strictMonoOn_of_hasDerivAt_pos hEc hX hX'
  have h2 : AntitoneOn M Q := antitoneOn_of_hasDerivWithinAt_nonpos hQc
    (fun x hx => (hM x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hM x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => hM' x (interior_subset hx)
  intro a ha b hb hab
  have := h1 ha.1 hb.1 hab
  have := h2 ha.2 hb.2 (show a + w ≤ b + w by linarith)
  simp only
  linarith

/-- Equilibrium world price with an exogenous wedge `s(t)` between the domestic and the world price
(a specific tariff when `s(t) = t`): if home import demand `M` slopes down on the open interval `Q`,
foreign export supply `X` slopes up on the open interval `E`, and `p*(t) ∈ E` clears the market,
`M(p*(t) + s(t)) = X(p*(t))` with `p*(t) + s(t) ∈ Q`, for `t` near `t₀`, then `p*` is differentiable
and `dp*/dt = M' s'/(X' - M')`. Neither continuity nor differentiability of `p*` is assumed. -/
theorem largeCountryPath_hasDerivAt {M M' X X' s pstar : ℝ → ℝ} {Q E : Set ℝ} {t₀ s' : ℝ}
    (hQo : IsOpen Q) (hQc : Convex ℝ Q) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hM : ∀ r ∈ Q, HasDerivAt M (M' r) r) (hM' : ∀ r ∈ Q, M' r ≤ 0)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (hs : HasDerivAt s s' t₀)
    (hclear : ∀ᶠ t in 𝓝 t₀,
      (pstar t ∈ E ∧ pstar t + s t ∈ Q) ∧ M (pstar t + s t) = X (pstar t)) :
    HasDerivAt pstar (M' (pstar t₀ + s t₀) * s' /
      (X' (pstar t₀) - M' (pstar t₀ + s t₀))) t₀ := by
  obtain ⟨⟨hE0, hQ0⟩, -⟩ := hclear.self_of_nhds
  have hsol : ∀ᶠ t in 𝓝 t₀, pstar t ∈ {r | r ∈ E ∧ r + s t ∈ Q} ∧
      X (pstar t) - M (pstar t + s t) = 0 :=
    hclear.mono fun t ht => ⟨ht.1, by rw [ht.2, sub_self]⟩
  have hnear : ∀ᶠ r in 𝓝 (pstar t₀), r ∈ E ∧ r + s t₀ ∈ Q :=
    (hEo.eventually_mem hE0).and ((continuousAt_id.add continuousAt_const).eventually
      (hQo.mem_nhds hQ0))
  have hc : ContinuousAt pstar t₀ := by
    refine monotonePath_continuousAt (F := fun t r => X r - M (r + s t))
      (D := fun t => {r | r ∈ E ∧ r + s t ∈ Q})
      (Eventually.of_forall fun t =>
        largeCountry_excessSupply_strictMonoOn hQc hEc hM hM' hX hX' (s t)) ?_ ?_ hsol
    · filter_upwards [hnear] with r hr
      filter_upwards [(continuousAt_const.add hs.continuousAt).eventually (hQo.mem_nhds hr.2)]
        with t ht using ⟨hr.1, ht⟩
    · filter_upwards [hnear] with r hr
      exact continuousAt_const.sub (ContinuousAt.comp (g := M) (hM _ hr.2).continuousAt
        (continuousAt_const.add hs.continuousAt))
  have hXd := hX _ hE0
  have hMd := hM _ hQ0
  have h := TwoSectorModels.scalarPath_hasDerivAt (p := pstar)
    (F := fun v : ℝ × ℝ => X v.2 - M (v.2 + s v.1)) (a := -(M' (pstar t₀ + s t₀) * s'))
    (b := X' (pstar t₀) - M' (pstar t₀ + s t₀)) ?_ ?_ ?_ ?_ hc (hsol.mono fun _ h => h.2)
  · exact h.congr_deriv (by rw [neg_div, neg_neg])
  · refine (hXd.differentiableAt.comp (t₀, pstar t₀) differentiableAt_snd).sub ?_
    exact DifferentiableAt.comp (t₀, pstar t₀) (g := M) (f := fun v : ℝ × ℝ => v.2 + s v.1)
      hMd.differentiableAt (differentiableAt_snd.add
        (hs.differentiableAt.comp (t₀, pstar t₀) differentiableAt_fst))
  · exact (hMd.comp (h := fun t => pstar t₀ + s t) t₀ (hs.const_add _)).const_sub (X (pstar t₀))
  · have h2 := hMd.comp (h := fun r => r + s t₀) (pstar t₀) ((hasDerivAt_id' _).add_const _)
    rw [mul_one] at h2
    exact hXd.fun_sub h2
  · have := hX' _ hE0
    have := hM' _ hQ0
    linarith

/-- Existence of the equilibrium world price of `largeCountryPath_hasDerivAt` near an equilibrium
`p₀` at `t₀`, and its uniqueness among the prices in `E` that keep the domestic price in `Q`. -/
theorem largeCountryPath_exists {M M' X X' s : ℝ → ℝ} {Q E : Set ℝ} {t₀ s' p₀ : ℝ}
    (hQo : IsOpen Q) (hQc : Convex ℝ Q) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hM : ∀ r ∈ Q, HasDerivAt M (M' r) r) (hM' : ∀ r ∈ Q, M' r ≤ 0)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (hs : HasDerivAt s s' t₀)
    (hE0 : p₀ ∈ E) (hQ0 : p₀ + s t₀ ∈ Q) (h0 : M (p₀ + s t₀) = X p₀) :
    ∃ pstar : ℝ → ℝ, pstar t₀ = p₀ ∧
      (∀ᶠ t in 𝓝 t₀, (pstar t ∈ E ∧ pstar t + s t ∈ Q) ∧ M (pstar t + s t) = X (pstar t)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ r, r ∈ E → r + s t ∈ Q → M (r + s t) = X r → r = pstar t := by
  have hnear : ∀ᶠ r in 𝓝 p₀, r ∈ E ∧ r + s t₀ ∈ Q :=
    (hEo.eventually_mem hE0).and ((continuousAt_id.add continuousAt_const).eventually
      (hQo.mem_nhds hQ0))
  obtain ⟨p, h1, h2, -, h4⟩ := monotonePath_exists (F := fun t r => X r - M (r + s t))
    (D := fun t => {r | r ∈ E ∧ r + s t ∈ Q}) (t₀ := t₀) (p₀ := p₀)
    (Eventually.of_forall fun t =>
      largeCountry_excessSupply_strictMonoOn hQc hEc hM hM' hX hX' (s t))
    ((continuousAt_snd.eventually (hEo.mem_nhds hE0)).and
      ((continuousAt_snd.add (ContinuousAt.comp (x := (t₀, p₀)) (g := s) hs.continuousAt
        continuousAt_fst)).eventually (hQo.mem_nhds hQ0)))
    (Eventually.of_forall fun t r hr => (ContinuousAt.sub (hX r hr.1).continuousAt
      (ContinuousAt.comp (g := M) (hM _ hr.2).continuousAt
        (continuousAt_id.add continuousAt_const))).continuousWithinAt)
    (by
      filter_upwards [hnear] with r hr
      exact continuousAt_const.sub (ContinuousAt.comp (g := M) (hM _ hr.2).continuousAt
        (continuousAt_const.add hs.continuousAt)))
    (by rw [h0, sub_self])
  exact ⟨p, h1, h2.mono fun t ht => ⟨ht.1, (sub_eq_zero.1 ht.2).symm⟩,
    h4.mono fun t ht r hr1 hr2 hr3 => ht r ⟨hr1, hr2⟩ (by rw [hr3, sub_self])⟩

/-- Feenstra, p. 218 and Figure 7.2, from primitives and market clearing only: with home demand
sloping down, `C'' > 0` and foreign export supply sloping up, the tariff lowers the world price,
`dp*/dt = M'/(X' - M') < 0` with `M' = d' - 1/C''`, and raises the domestic price by less than the
tariff, `0 < dp/dt < 1`. -/
theorem largeCountry_foreignPrice_deriv_solved {V C d d' dC d2C S X X' pstar : ℝ → ℝ}
    {Q D E : Set ℝ} {t₀ : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r)
    (hclear : ∀ᶠ t in 𝓝 t₀, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
      d (pstar t + t) - S (pstar t + t) = X (pstar t)) :
    ∃ q, q = (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀))) /
          (X' (pstar t₀) - (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀)))) ∧
      HasDerivAt pstar q t₀ ∧ q < 0 ∧ 0 < q + 1 ∧ q + 1 < 1 := by
  obtain ⟨⟨hE0, hQ0⟩, -⟩ := hclear.self_of_nhds
  have hneg : ∀ r ∈ Q, d' r - 1 / d2C (S r) < 0 := fun r hr =>
    (smallCountry_dm_dp_solved H hr).2 (hd' r hr)
  have h := largeCountryPath_hasDerivAt (M := fun r => d r - S r)
    (M' := fun r => d' r - 1 / d2C (S r)) (s := fun t => t) H.isOpen_prices H.convex_prices hEo
    hEc (fun r hr => (smallCountry_dm_dp_solved H hr).1) (fun r hr => (hneg r hr).le) hX hX'
    (hasDerivAt_id' t₀) hclear
  simp only [mul_one] at h
  exact ⟨_, rfl, h, largeCountry_foreignPrice_falls (hneg _ hQ0) (hX' _ hE0) rfl⟩

/-- Feenstra, (7.8), p. 218, from primitives and market clearing only:
`dW/dt = t (dm/dp)(dp/dt) - m dp*/dt` with `dm/dp = M' = d' - 1/C''` and
`dp*/dt = M'/(X' - M')`, `dp/dt = 1 + dp*/dt`. -/
theorem equation_7_8_solved {V C d d' dC d2C S X X' pstar : ℝ → ℝ}
    {Q D E : Set ℝ} {L t₀ : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r)
    (hclear : ∀ᶠ t in 𝓝 t₀, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
      d (pstar t + t) - S (pstar t + t) = X (pstar t)) :
    ∃ q, q = (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀))) /
          (X' (pstar t₀) - (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀)))) ∧
      HasDerivAt (largeCountryWelfare V C d S pstar L)
        (t₀ * (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀))) * (q + 1) -
          (d (pstar t₀ + t₀) - S (pstar t₀ + t₀)) * q) t₀ := by
  obtain ⟨q, hq, hps, -⟩ := largeCountry_foreignPrice_deriv_solved H hd' hEo hEc hX hX' hclear
  exact ⟨q, hq, largeCountry_welfare_hasDerivAt H hclear.self_of_nhds.1.2 hps⟩

/-- Feenstra, (7.9), p. 219, from primitives and market clearing only: for a large country with
positive imports at free trade, a small tariff lowers the world price and raises welfare. -/
theorem largeCountry_small_tariff_gain_solved {V C d d' dC d2C S X X' pstar : ℝ → ℝ}
    {Q D E : Set ℝ} {L : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r)
    (hclear : ∀ᶠ t in 𝓝 0, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
      d (pstar t + t) - S (pstar t + t) = X (pstar t)) (hm : 0 < X (pstar 0)) :
    (∃ q < 0, HasDerivAt pstar q 0) ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      largeCountryWelfare V C d S pstar L 0 < largeCountryWelfare V C d S pstar L t := by
  obtain ⟨q, -, hps, hq, -⟩ := largeCountry_foreignPrice_deriv_solved H hd' hEo hEc hX hX' hclear
  obtain ⟨⟨-, hQ0⟩, hc0⟩ := hclear.self_of_nhds
  refine ⟨⟨q, hq, hps⟩, tariff_small_gain_of_deriv_pos
    (largeCountry_welfare_hasDerivAt (L := L) H hQ0 hps) ?_⟩
  rw [hc0]
  nlinarith

/-- Feenstra, (7.9), p. 219, starting from a free-trade equilibrium `p₀` only: the equilibrium world
price exists for tariffs near zero (and is unique), falls with the tariff, and a small tariff raises
welfare. -/
theorem largeCountry_small_tariff_gain_exists {V C d d' dC d2C S X X' : ℝ → ℝ}
    {Q D E : Set ℝ} {L p₀ : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (hE0 : p₀ ∈ E) (hQ0 : p₀ ∈ Q)
    (h0 : d p₀ - S p₀ = X p₀) (hm : 0 < X p₀) :
    ∃ pstar : ℝ → ℝ, pstar 0 = p₀ ∧
      (∀ᶠ t in 𝓝 0, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
        d (pstar t + t) - S (pstar t + t) = X (pstar t)) ∧
      (∀ᶠ t in 𝓝 0, ∀ r, r ∈ E → r + t ∈ Q → d (r + t) - S (r + t) = X r → r = pstar t) ∧
      (∃ q < 0, HasDerivAt pstar q 0) ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        largeCountryWelfare V C d S pstar L 0 < largeCountryWelfare V C d S pstar L t := by
  obtain ⟨p, h1, h2, h3⟩ := largeCountryPath_exists (M := fun r => d r - S r)
    (M' := fun r => d' r - 1 / d2C (S r)) (s := fun t => t) (t₀ := 0) H.isOpen_prices
    H.convex_prices hEo hEc (fun r hr => (smallCountry_dm_dp_solved H hr).1)
    (fun r hr => ((smallCountry_dm_dp_solved H hr).2 (hd' r hr)).le) hX hX' (hasDerivAt_id' 0) hE0
    (by simpa using hQ0) (by simpa using h0)
  subst h1
  obtain ⟨h4, h5⟩ := largeCountry_small_tariff_gain_solved (L := L) H hd' hEo hEc hX hX' h2 hm
  exact ⟨p, rfl, h2, h3, h4, h5⟩

/-- Feenstra, pp. 218–219, an instance of `largeCountry_small_tariff_gain_exists`: demand `2/p`,
costs `y²/2` (supply `S(p) = p`) and foreign export supply `X(p*) = p*`; the free-trade price is
`1`. -/
theorem largeCountry_solved_example (L : ℝ) :
    ∃ pstar : ℝ → ℝ, pstar 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, 0 < pstar t ∧ 2 * (pstar t + t)⁻¹ - (pstar t + t) = pstar t) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        largeCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
            (fun q => q) pstar L 0 <
          largeCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
            (fun q => q) pstar L t := by
  obtain ⟨p, h1, h2, -, -, h5⟩ := largeCountry_small_tariff_gain_exists (L := L) (p₀ := 1)
    competitiveHome_example
    (fun q _ => by have : 0 ≤ (q ^ 2)⁻¹ := by positivity
                   linarith) isOpen_Ioi (convex_Ioi 0) (X := fun r => r) (X' := fun _ => 1)
    (fun r _ => hasDerivAt_id' r) (fun _ _ => one_pos) (show (1 : ℝ) ∈ Ioi 0 by simp)
    (show (1 : ℝ) ∈ Ioi 0 by simp) (by norm_num) one_pos
  exact ⟨p, h1, h2.mono fun t ht => ⟨ht.1.1, ht.2⟩, h5⟩

end Feenstra.TariffsDumping
