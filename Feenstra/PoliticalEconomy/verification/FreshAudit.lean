import MWGSocialChoice.SinglePeaked
import FeenstraTwoSectorModels.StolperSamuelson
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Deriv
import FeenstraTariffsDumping.LargeCountry
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Probability.Moments.Variance
import FeenstraTwoSectorModels.DifferentiablePaths
import FeenstraTariffsDumping.MonotonePaths
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The median voter model of the tariff (Feenstra, Chapter 9, pp. 301–304)

Mayer's (1984) median voter model on a 2 × 2 Heckscher–Ohlin production side, with quasi-linear
utility `c₀ + U(c)`. The import good has domestic price `p = p* + t`.

* (9.1) the indirect utility `V(p, I) = I − p d(p) + U(d(p))` (`medianVoterIndirectUtility`) and
  Roy's identity `∂V/∂p = −d(p)` in the quasi-linear case (`medianVoter_roy`, `equation_9_1`);
* (9.2) and (9.2′) household income in terms of `ρʰ = Kʰ/(K/L)` (`equation_9_2`,
  `equation_9_2_prime`);
* (9.3) the effect of the tariff on household utility,
  `dVʰ/dt = (ρʰ − 1) r′(p) K/L + t m′(p)/L` (`equation_9_3`), from Roy's identity, the GDP envelope
  property `G′(p) = y(p)` and tariff revenue `T = t m(p)`;
* (9.4) the median voter's tariff `tᵐ = (1 − ρᵐ) r′(p) K/m′(p)` (`equation_9_4`) and its sign
  (`equation_9_4_sign`); the sign of `r′` comes from Stolper–Samuelson (Chapter 1,
  `Feenstra.TwoSectorModels.equation_1_9_prime_prices`): `r′ < 0` when the import is labour
  intensive (`medianVoter_rental_falls_of_laborIntensive_import`) and `r′ > 0` when it is capital
  intensive (`medianVoter_rental_rises_of_capitalIntensive_import`), giving
  `medianVoter_tariff_pos_of_laborIntensive_import` and
  `medianVoter_tariff_neg_of_capitalIntensive_import`;
* (9.5) the comparative statics of the median voter's tariff in inequality `1 − ρᵐ`, along a
  differentiable solution path of the first-order condition (`equation_9_5`, signs in
  `equation_9_5_sign`, instance `equation_9_5_instance`); the second derivative used there is the
  derivative of (9.3) in `t` (`medianVoter_secondDerivative`);
* (9.6′) the Dutt–Mitra turning point `(K/L) = −α₁/α₂` (`equation_9_6_prime`);
* majority voting: with single-peaked preferences over the tariff (made explicit as strict
  increase to the left and strict decrease to the right of the peak, `medianVoter_isPeak`), the
  median voter's ideal tariff is a Condorcet winner, by MWG's Proposition 21.D.1
  (`medianVoter_condorcet`). In the model with constant `r′` and `m′ < 0`, household utilities
  are concave quadratics whose peaks are (9.4); the voter with the median capital ratio `ρ` is a
  median agent for the peaks, and (9.4) at that voter's `ρᵐ` is the Condorcet winner
  (`medianVoter_tariff_condorcet`).
-/

namespace Feenstra.PoliticalEconomy

open MWG.SocialChoice Kreps.ChoicePreferenceUtility MWG.GeneralEquilibriumExamples
open Feenstra.TwoSectorModels Finset Filter Topology Set

/-- Feenstra, (9.1), p. 302: indirect utility with quasi-linear preferences `c₀ + U(c)`, where
`d(p)` is the demand for the import good and the rest of income `I` buys the numeraire. -/
def medianVoterIndirectUtility (d U : ℝ → ℝ) (p I : ℝ) : ℝ := I - p * d p + U (d p)

/-- Roy's identity in the quasi-linear case: if demand satisfies the first-order condition
`U′(d(p)) = p` then the consumer surplus `U(d(p)) − p d(p)` has derivative `−d(p)`. -/
theorem medianVoter_roy {d U : ℝ → ℝ} {d' p : ℝ} (hd : HasDerivAt d d' p)
    (hU : HasDerivAt U p (d p)) : HasDerivAt (fun q => U (d q) - q * d q) (-d p) p := by
  have h1 : HasDerivAt (fun q => U (d q)) (p * d') p := hU.comp p hd
  have h2 : HasDerivAt (fun q => q * d q) (1 * d p + p * d') p := (hasDerivAt_id p).mul hd
  convert h1.sub h2 using 1
  ring

/-- Feenstra, (9.1) and Roy's identity, pp. 302–303: `∂V/∂p = −d(p)` at fixed income. -/
theorem equation_9_1 {d U : ℝ → ℝ} {d' p : ℝ} (I : ℝ) (hd : HasDerivAt d d' p)
    (hU : HasDerivAt U p (d p)) :
    HasDerivAt (fun q => medianVoterIndirectUtility d U q I) (-d p) p := by
  have h := (medianVoter_roy hd hU).const_add I
  convert h using 1
  funext q
  simp only [medianVoterIndirectUtility]
  ring

/-- Feenstra, p. 302: the capital/labour ratio of household `h` relative to the economy's,
`ρʰ = Kʰ/(K/L)`. -/
noncomputable def medianVoterRho (Kh K L : ℝ) : ℝ := Kh / (K / L)

/-- Feenstra, (9.2), p. 302: income `Iʰ = w + r Kʰ + T/L` of a household with one unit of labour
and `Kʰ` units of capital equals `(1/L)(wL + ρʰ r K + T)`. -/
theorem equation_9_2 {w r Kh K L T : ℝ} (hK : K ≠ 0) (hL : L ≠ 0) :
    w + r * Kh + T / L = 1 / L * (w * L + medianVoterRho Kh K L * r * K + T) := by
  simp only [medianVoterRho]
  field_simp

/-- Feenstra, (9.2′), p. 302: with GDP `y₀(p) + p y(p) = wL + rK`, household income is
`(1/L)[(ρʰ − 1) r K + y₀(p) + p y(p) + T]`. -/
theorem equation_9_2_prime {w r Kh K L T y0 p y : ℝ} (hK : K ≠ 0) (hL : L ≠ 0)
    (hGDP : y0 + p * y = w * L + r * K) :
    w + r * Kh + T / L =
      1 / L * ((medianVoterRho Kh K L - 1) * r * K + y0 + p * y + T) := by
  rw [equation_9_2 hK hL]
  linear_combination (-1 / L) * hGDP

/-- Imports `m(p) = d(p)L − y(p)` of the import good (Feenstra, p. 302). -/
def medianVoterImports (d y : ℝ → ℝ) (L p : ℝ) : ℝ := d p * L - y p

/-- Feenstra, (9.2′) and (9.1), p. 302: the utility of household `h` (relative capital `ρ`) as a
function of the specific tariff `t`, with domestic price `p = p* + t`, GDP function `G`, rental
`r(p)` and tariff revenue `T = t m(p)` redistributed equally. -/
noncomputable def medianVoterUtilityOfTariff (d U y G r : ℝ → ℝ) (pstar K L ρ t : ℝ) : ℝ :=
  medianVoterIndirectUtility d U (pstar + t)
    (1 / L * ((ρ - 1) * r (pstar + t) * K + G (pstar + t) +
      t * medianVoterImports d y L (pstar + t)))

/-- Feenstra, (9.3), p. 302: by Roy's identity, the GDP envelope property `G′(p) = y(p)` and
`T = t m(p)`, `dVʰ/dt = (ρʰ − 1) r′(p) K/L + t m′(p)/L`, with `m′ = d′L − y′`. -/
theorem equation_9_3 {d U y G r : ℝ → ℝ} {pstar K L ρ t d' y' r' : ℝ} (hL : L ≠ 0)
    (hd : HasDerivAt d d' (pstar + t)) (hU : HasDerivAt U (pstar + t) (d (pstar + t)))
    (hy : HasDerivAt y y' (pstar + t)) (hG : HasDerivAt G (y (pstar + t)) (pstar + t))
    (hr : HasDerivAt r r' (pstar + t)) :
    HasDerivAt (medianVoterUtilityOfTariff d U y G r pstar K L ρ)
      ((ρ - 1) * r' * K / L + t * (d' * L - y') / L) t := by
  have hd' := hd.comp_const_add pstar t
  have hy' := hy.comp_const_add pstar t
  have hG' := hG.comp_const_add pstar t
  have hr' := hr.comp_const_add pstar t
  have hs := (medianVoter_roy hd hU).comp_const_add pstar t
  have hm : HasDerivAt (fun s => medianVoterImports d y L (pstar + s)) (d' * L - y') t :=
    (hd'.mul_const L).sub hy'
  have hT : HasDerivAt (fun s => s * medianVoterImports d y L (pstar + s))
      (1 * medianVoterImports d y L (pstar + t) + t * (d' * L - y')) t :=
    (hasDerivAt_id t).mul hm
  have hI := ((((hr'.mul_const K).const_mul (ρ - 1)).add hG').add hT).const_mul (1 / L)
  have h := hI.add hs
  convert h using 1
  · funext s
    simp only [medianVoterUtilityOfTariff, medianVoterIndirectUtility, Pi.add_apply]
    ring
  · simp only [medianVoterImports]
    field_simp
    ring

/-- Feenstra, (9.4), p. 303: setting (9.3) to zero, the median voter's tariff is
`tᵐ = (1 − ρᵐ) r′ K/m′` (given `m′ ≠ 0`). -/
theorem equation_9_4 {ρ r' K L m' t : ℝ} (hL : L ≠ 0) (hm : m' ≠ 0) :
    (ρ - 1) * r' * K / L + t * m' / L = 0 ↔ t = (1 - ρ) * r' * K / m' := by
  constructor
  · intro h
    field_simp at h
    field_simp
    linarith
  · intro h
    subst h
    field_simp
    ring

/-- Feenstra, p. 303: with `ρᵐ < 1`, `K > 0` and `m′ < 0`, the median voter's tariff (9.4) is
positive exactly when `dr/dp < 0`, and negative exactly when `dr/dp > 0`. -/
theorem equation_9_4_sign {ρ r' K m' : ℝ} (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) :
    (0 < (1 - ρ) * r' * K / m' ↔ r' < 0) ∧ ((1 - ρ) * r' * K / m' < 0 ↔ 0 < r') := by
  have hc : (1 - ρ) * K / m' < 0 := div_neg_of_pos_of_neg (mul_pos (by linarith) hK) hm
  have e : (1 - ρ) * r' * K / m' = r' * ((1 - ρ) * K / m') := by ring
  rw [e]
  refine ⟨⟨fun h => ?_, fun h => mul_pos_of_neg_of_neg h hc⟩,
    ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg h hc⟩⟩
  · by_contra h'
    rw [not_lt] at h'
    nlinarith
  · by_contra h'
    rw [not_lt] at h'
    nlinarith

/-- Feenstra, p. 303, via Stolper–Samuelson (Chapter 1): in the 2 × 2 model (MWG's `TwoByTwo`,
good `0` labour intensive), let the labour-intensive good `0` be the import with price `s` and
good `1` the numeraire (price `1`); along a path of break-even factor prices `(w(s), r(s))`, the
rental falls as the import price rises: `dr/dp < 0`. -/
theorem medianVoter_rental_falls_of_laborIntensive_import {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {w' r' p : ℝ} (hp : 0 < p) (hwp : 0 < w p)
    (hrp : 0 < r p) (hdw : HasDerivAt w w' p) (hdr : HasDerivAt r r' p)
    (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = s) (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = 1) :
    r' < 0 := by
  have e0 := equation_1_9_prime_prices hM 0 hwp hrp hdw hdr hzp0 (hasDerivAt_id p)
  have e1 := equation_1_9_prime_prices hM 1 hwp hrp hdw hdr hzp1 (hasDerivAt_const p (1 : ℝ))
  have a0 := jonesTheta_add hM 0 hwp hrp
  have a1 := jonesTheta_add hM 1 hwp hrp
  have hlt := jonesThetaL_lt hM hFI hwp hrp
  set θ0 := jonesThetaL M 0 (w p) (r p)
  set θ1 := jonesThetaL M 1 (w p) (r p)
  set κ0 := jonesThetaK M 0 (w p) (r p)
  set κ1 := jonesThetaK M 1 (w p) (r p)
  have hθ1 := (jonesTheta_pos hM 1 hwp hrp).1
  have key : θ1 * (1 / p) = (r' / r p) * (θ1 - θ0) := by
    have hk0 : κ0 = 1 - θ0 := by linarith
    have hk1 : κ1 = 1 - θ1 := by linarith
    rw [hk0] at e0
    rw [hk1] at e1
    linear_combination θ1 * e0 - θ0 * e1
  have hpos : 0 < θ1 * (1 / p) := mul_pos hθ1 (by positivity)
  have hrhat : r' / r p < 0 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  exact (div_neg_iff.1 hrhat).elim (fun h => absurd hrp (not_lt.2 h.2.le)) fun h => h.1

/-- Feenstra, p. 303, via Stolper–Samuelson (Chapter 1): if instead the import is the
capital-intensive good `1` (price `s`) and the labour-intensive good `0` is the numeraire, the
rental rises with the import price: `dr/dp > 0`. -/
theorem medianVoter_rental_rises_of_capitalIntensive_import {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {w' r' p : ℝ} (hp : 0 < p) (hwp : 0 < w p)
    (hrp : 0 < r p) (hdw : HasDerivAt w w' p) (hdr : HasDerivAt r r' p)
    (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = 1) (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = s) :
    0 < r' := by
  have e0 := equation_1_9_prime_prices hM 0 hwp hrp hdw hdr hzp0 (hasDerivAt_const p (1 : ℝ))
  have e1 := equation_1_9_prime_prices hM 1 hwp hrp hdw hdr hzp1 (hasDerivAt_id p)
  have a0 := jonesTheta_add hM 0 hwp hrp
  have a1 := jonesTheta_add hM 1 hwp hrp
  have hlt := jonesThetaL_lt hM hFI hwp hrp
  set θ0 := jonesThetaL M 0 (w p) (r p)
  set θ1 := jonesThetaL M 1 (w p) (r p)
  set κ0 := jonesThetaK M 0 (w p) (r p)
  set κ1 := jonesThetaK M 1 (w p) (r p)
  have hθ0 := (jonesTheta_pos hM 0 hwp hrp).1
  have key : θ0 * (1 / p) = (r' / r p) * (θ0 - θ1) := by
    have hk0 : κ0 = 1 - θ0 := by linarith
    have hk1 : κ1 = 1 - θ1 := by linarith
    rw [hk0] at e0
    rw [hk1] at e1
    linear_combination θ0 * e1 - θ1 * e0
  have hpos : 0 < θ0 * (1 / p) := mul_pos hθ0 (by positivity)
  have hrhat : 0 < r' / r p := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  exact (div_pos_iff.1 hrhat).elim (fun h => h.1) fun h => absurd hrp (not_lt.2 h.2.le)

/-- Feenstra, p. 303: with a labour-intensive import, `ρᵐ < 1` and `m′ < 0`, the median voter's
tariff (9.4) is positive (an import tariff). -/
theorem medianVoter_tariff_pos_of_laborIntensive_import {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {w' r' p ρ K m' : ℝ} (hp : 0 < p) (hwp : 0 < w p)
    (hrp : 0 < r p) (hdw : HasDerivAt w w' p) (hdr : HasDerivAt r r' p)
    (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = s) (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = 1)
    (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) : 0 < (1 - ρ) * r' * K / m' :=
  ((equation_9_4_sign hρ hK hm).1).2
    (medianVoter_rental_falls_of_laborIntensive_import hM hFI hp hwp hrp hdw hdr hzp0 hzp1)

/-- Feenstra, p. 303: with a capital-intensive import, `ρᵐ < 1` and `m′ < 0`, the median voter's
tariff (9.4) is negative (an import subsidy). -/
theorem medianVoter_tariff_neg_of_capitalIntensive_import {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {w' r' p ρ K m' : ℝ} (hp : 0 < p) (hwp : 0 < w p)
    (hrp : 0 < r p) (hdw : HasDerivAt w w' p) (hdr : HasDerivAt r r' p)
    (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = 1) (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = s)
    (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) : (1 - ρ) * r' * K / m' < 0 :=
  ((equation_9_4_sign hρ hK hm).2).2
    (medianVoter_rental_rises_of_capitalIntensive_import hM hFI hp hwp hrp hdw hdr hzp0 hzp1)

/-- Feenstra, p. 303: the second derivative `d²Vᵐ/dt²` used in (9.5). Writing `R(t) = r′(p* + t)`
and `M(t) = m′(p* + t)`, the first-order expression (9.3) with inequality `s = 1 − ρᵐ` is
`−s R(t) K/L + t M(t)/L`; its derivative in `t` is `−s R′ K/L + (M + t M′)/L`. -/
theorem medianVoter_secondDerivative {R M : ℝ → ℝ} {R' M' s K L t : ℝ}
    (hR : HasDerivAt R R' t) (hM : HasDerivAt M M' t) :
    HasDerivAt (fun τ => -s * R τ * K / L + τ * M τ / L)
      (-s * R' * K / L + (M t + t * M') / L) t := by
  have h := (((hR.const_mul (-s)).mul_const K).div_const L).fun_add
    (((hasDerivAt_id' t).fun_mul hM).div_const L)
  convert h using 1
  ring

/-- Feenstra, (9.5), p. 303: let `τ(s)` be a differentiable path of solutions of the median voter's
first-order condition `−s R(τ) K/L + τ M(τ)/L = 0` in the inequality measure `s = 1 − ρᵐ`. If the
second derivative `V₂ = d²Vᵐ/dt²` is nonzero, then `dtᵐ/d(1 − ρᵐ) = (R K/L)/V₂`, that is,
`(dr/dp)(K/L)/(d²Vᵐ/dt²)`. (The existence of the path is the implicit function theorem; it is a
hypothesis here, with an instance in `equation_9_5_instance`.) -/
theorem equation_9_5 {R M τ : ℝ → ℝ} {R' M' τ' s₀ K L : ℝ}
    (hR : HasDerivAt R R' (τ s₀)) (hM : HasDerivAt M M' (τ s₀)) (hτ : HasDerivAt τ τ' s₀)
    (hfoc : ∀ᶠ s in 𝓝 s₀, -s * R (τ s) * K / L + τ s * M (τ s) / L = 0)
    (hV2 : -s₀ * R' * K / L + (M (τ s₀) + τ s₀ * M') / L ≠ 0) :
    τ' = (R (τ s₀) * K / L) / (-s₀ * R' * K / L + (M (τ s₀) + τ s₀ * M') / L) := by
  have hRc : HasDerivAt (fun s => R (τ s)) (R' * τ') s₀ := hR.comp s₀ hτ
  have hMc : HasDerivAt (fun s => M (τ s)) (M' * τ') s₀ := hM.comp s₀ hτ
  have hφ := ((((hasDerivAt_id' s₀).fun_neg.fun_mul hRc).mul_const K).div_const L).fun_add
    ((hτ.fun_mul hMc).div_const L)
  have h0 : HasDerivAt (fun s => -s * R (τ s) * K / L + τ s * M (τ s) / L) 0 s₀ := by
    refine (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    exact hfoc.mono fun s hs => hs
  have hu := hφ.unique h0
  rw [eq_div_iff hV2]
  linear_combination hu

/-- Feenstra, p. 303: signs in (9.5). With the second-order condition `d²Vᵐ/dt² < 0`, a rise in
inequality `1 − ρᵐ` raises the median voter's tariff when `dr/dp < 0` (labour-intensive imports)
and lowers it when `dr/dp > 0`. -/
theorem equation_9_5_sign {Rv K L V2 : ℝ} (hK : 0 < K) (hL : 0 < L) (hV2 : V2 < 0) :
    (Rv < 0 → 0 < (Rv * K / L) / V2) ∧ (0 < Rv → (Rv * K / L) / V2 < 0) := by
  refine ⟨fun h => div_pos_of_neg_of_neg ?_ hV2, fun h => div_neg_of_pos_of_neg ?_ hV2⟩
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hK) hL
  · exact div_pos (mul_pos h hK) hL

/-- Non-vacuity of (9.5): with constant `r′ = r₁` and `m′ = m₁ ≠ 0`, the path
`τ(s) = s r₁ K/m₁` solves the first-order condition, and (9.5) gives `τ′ = r₁ K/m₁`. -/
theorem equation_9_5_instance {r₁ m₁ K L : ℝ} (hm : m₁ ≠ 0) (hL : L ≠ 0) (s₀ : ℝ) :
    r₁ * K / m₁ =
      (r₁ * K / L) / (-s₀ * 0 * K / L + (m₁ + s₀ * r₁ * K / m₁ * 0) / L) := by
  have h := equation_9_5 (R := fun _ => r₁) (M := fun _ => m₁) (τ := fun s => s * r₁ * K / m₁)
    (R' := 0) (M' := 0) (τ' := r₁ * K / m₁) (s₀ := s₀) (K := K) (L := L)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (by
      have := ((hasDerivAt_id s₀).mul_const r₁).mul_const K
      simpa [id, mul_assoc] using this.div_const m₁)
    (Eventually.of_forall fun s => by field_simp; ring)
    (by simp [hm, hL])
  exact h

/-- Feenstra, (9.6′), p. 304: if `α₁ < 0 < α₂`, the marginal effect `α₁ + α₂ k` of inequality on
trade restrictions is zero at the positive turning point `k* = −α₁/α₂`, negative below it and
positive above it. -/
theorem equation_9_6_prime {α₁ α₂ : ℝ} (h1 : α₁ < 0) (h2 : 0 < α₂) :
    0 < -α₁ / α₂ ∧ α₁ + α₂ * (-α₁ / α₂) = 0 ∧ (∀ k, k < -α₁ / α₂ → α₁ + α₂ * k < 0) ∧
      ∀ k, -α₁ / α₂ < k → 0 < α₁ + α₂ * k := by
  refine ⟨div_pos (by linarith) h2, by field_simp; ring, fun k hk => ?_, fun k hk => ?_⟩
  · rw [lt_div_iff₀ h2] at hk
    linarith
  · rw [div_lt_iff₀ h2] at hk
    linarith

/-- The preference over tariffs induced by a utility function `V`: `t ≿ t'` iff `V t' ≤ V t`. -/
def medianVoterPref (V : ℝ → ℝ) : ℝ → ℝ → Prop := fun t t' => V t' ≤ V t

/-- Single-peakedness made explicit (Feenstra, p. 301): if `V` strictly increases up to `t₀` and
strictly decreases from `t₀`, the induced preference has peak `t₀` in MWG's sense
(Definition 21.D.3). -/
theorem medianVoter_isPeak {V : ℝ → ℝ} {t₀ : ℝ} (hinc : StrictMonoOn V (Iic t₀))
    (hdec : StrictAntiOn V (Ici t₀)) : IsPeak (medianVoterPref V) t₀ := by
  intro y z
  refine ⟨fun hz hyz => ?_, fun hz hzy => ?_⟩
  · have h := hinc (show y ∈ Iic t₀ from (hyz.trans_le hz).le) (show z ∈ Iic t₀ from hz) hyz
    exact ⟨h.le, not_le.2 h⟩
  · have h := hdec (show z ∈ Ici t₀ from hz) (show y ∈ Ici t₀ from hz.trans hzy.le) hzy
    exact ⟨h.le, not_le.2 h⟩

open Classical in
/-- Feenstra, p. 301 (the median voter theorem, by MWG's Proposition 21.D.1): if every voter's
utility over the tariff is single peaked with ideal tariff `peak i`, and `h` is a median agent for
these peaks, then `peak h` is a Condorcet winner, and with an odd number of voters it strictly
defeats every other tariff in pairwise majority votes. -/
theorem medianVoter_condorcet {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ} {peak : ι → ℝ}
    (hinc : ∀ i, StrictMonoOn (V i) (Iic (peak i))) (hdec : ∀ i, StrictAntiOn (V i) (Ici (peak i)))
    {h : ι} (hh : IsMedianAgent peak h) :
    IsCondorcetWinner (fun i => medianVoterPref (V i)) (peak h) ∧
      (Odd (Fintype.card ι) → ∀ y, y ≠ peak h →
        (univ.filter fun i => Strict (medianVoterPref (V i)) y (peak h)).card <
          (univ.filter fun i => Strict (medianVoterPref (V i)) (peak h) y).card) :=
  proposition_21_D_1 (fun i => medianVoter_isPeak (hinc i) (hdec i)) hh

/-- A median agent for `ρ` is a median agent for `f ∘ ρ` when `f` is monotone. -/
theorem medianVoter_isMedianAgent_monotone {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {f : ℝ → ℝ}
    (hf : Monotone f) {h : ι} (hh : IsMedianAgent ρ h) : IsMedianAgent (fun i => f (ρ i)) h := by
  classical
  refine ⟨hh.1.trans ?_, hh.2.trans ?_⟩
  · exact Nat.mul_le_mul_left 2 (card_le_card fun i => by simpa using fun hi => hf hi)
  · exact Nat.mul_le_mul_left 2 (card_le_card fun i => by simpa using fun hi => hf hi)

/-- A median agent for `ρ` is a median agent for `f ∘ ρ` when `f` is antitone. -/
theorem medianVoter_isMedianAgent_antitone {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {f : ℝ → ℝ}
    (hf : Antitone f) {h : ι} (hh : IsMedianAgent ρ h) : IsMedianAgent (fun i => f (ρ i)) h := by
  classical
  refine ⟨hh.2.trans ?_, hh.1.trans ?_⟩
  · exact Nat.mul_le_mul_left 2 (card_le_card fun i => by simpa using fun hi => hf hi)
  · exact Nat.mul_le_mul_left 2 (card_le_card fun i => by simpa using fun hi => hf hi)

/-- The utility of a household with relative capital `ρ` over the tariff when `r′ = r₁` and
`m′ = m₁` are constant: `c + (ρ − 1) r₁ K t/L + m₁ t²/(2L)`, the antiderivative of (9.3). -/
noncomputable def medianVoterQuadraticUtility (c ρ r₁ m₁ K L t : ℝ) : ℝ :=
  c + (ρ - 1) * r₁ * K * t / L + m₁ * t ^ 2 / (2 * L)

/-- The quadratic utility has derivative (9.3): `(ρ − 1) r₁ K/L + t m₁/L`. -/
theorem medianVoterQuadraticUtility_hasDerivAt (c ρ r₁ m₁ K L t : ℝ) :
    HasDerivAt (medianVoterQuadraticUtility c ρ r₁ m₁ K L)
      ((ρ - 1) * r₁ * K / L + t * m₁ / L) t := by
  have h := ((((hasDerivAt_id' t).const_mul ((ρ - 1) * r₁ * K)).div_const L).const_add c).fun_add
    (((hasDerivAt_pow 2 t).const_mul m₁).div_const (2 * L))
  refine h.congr_deriv ?_
  norm_num
  ring

/-- With `m₁ < 0` and `L > 0`, the quadratic utility strictly increases up to the tariff (9.4)
and strictly decreases from it: preferences over the tariff are single peaked. -/
theorem medianVoterQuadraticUtility_peak {c ρ r₁ m₁ K L : ℝ} (hm : m₁ < 0) (hL : 0 < L) :
    StrictMonoOn (medianVoterQuadraticUtility c ρ r₁ m₁ K L) (Iic ((1 - ρ) * r₁ * K / m₁)) ∧
      StrictAntiOn (medianVoterQuadraticUtility c ρ r₁ m₁ K L) (Ici ((1 - ρ) * r₁ * K / m₁)) := by
  have hm0 : m₁ ≠ 0 := hm.ne
  set t₀ := (1 - ρ) * r₁ * K / m₁ with ht₀
  have hkey : (ρ - 1) * r₁ * K = -(m₁ * t₀) := by rw [ht₀]; field_simp; ring
  have hdiff : ∀ a b, medianVoterQuadraticUtility c ρ r₁ m₁ K L b -
      medianVoterQuadraticUtility c ρ r₁ m₁ K L a = (b - a) * m₁ * (a + b - 2 * t₀) / (2 * L) := by
    intro a b
    simp only [medianVoterQuadraticUtility]
    rw [hkey]
    field_simp
    ring
  constructor
  · intro a ha b hb hab
    simp only [Set.mem_Iic] at ha hb
    have := hdiff a b
    have hpos : 0 < (b - a) * m₁ * (a + b - 2 * t₀) / (2 * L) := by
      apply div_pos _ (by positivity)
      have h1 : 0 < b - a := by linarith
      have h2 : a + b - 2 * t₀ < 0 := by linarith
      nlinarith [mul_neg_of_pos_of_neg h1 hm]
    linarith
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    have := hdiff a b
    have hneg : (b - a) * m₁ * (a + b - 2 * t₀) / (2 * L) < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      have h1 : 0 < b - a := by linarith
      have h2 : 0 < a + b - 2 * t₀ := by linarith
      nlinarith [mul_neg_of_pos_of_neg h1 hm]
    linarith

open Classical in
/-- Feenstra, pp. 301–303: majority voting over the tariff. With constant `r′ = r₁`, `m′ = m₁ < 0`
and `L > 0`, household `i` (relative capital `ρ i`) has single-peaked utility with ideal tariff
(9.4) `(1 − ρ i) r₁ K/m₁`. If `h` is a median agent for the capital ratios `ρ`, the median
voter's tariff `(1 − ρ h) r₁ K/m₁` is a Condorcet winner, and strictly defeats every other tariff
when the number of voters is odd. -/
theorem medianVoter_tariff_condorcet {ι : Type*} [Fintype ι] {c ρ : ι → ℝ} {r₁ m₁ K L : ℝ}
    (hm : m₁ < 0) (hL : 0 < L) {h : ι} (hh : IsMedianAgent ρ h) :
    IsCondorcetWinner (fun i => medianVoterPref (medianVoterQuadraticUtility (c i) (ρ i) r₁ m₁ K L))
        ((1 - ρ h) * r₁ * K / m₁) ∧
      (Odd (Fintype.card ι) → ∀ y, y ≠ (1 - ρ h) * r₁ * K / m₁ →
        (univ.filter fun i => Strict
            (medianVoterPref (medianVoterQuadraticUtility (c i) (ρ i) r₁ m₁ K L)) y
            ((1 - ρ h) * r₁ * K / m₁)).card <
          (univ.filter fun i => Strict
            (medianVoterPref (medianVoterQuadraticUtility (c i) (ρ i) r₁ m₁ K L))
            ((1 - ρ h) * r₁ * K / m₁) y).card) := by
  have hmed : IsMedianAgent (fun i => (1 - ρ i) * r₁ * K / m₁) h := by
    rcases le_total 0 (r₁ * K / m₁) with hc | hc
    · refine medianVoter_isMedianAgent_antitone (f := fun x => (1 - x) * r₁ * K / m₁)
        (fun a b hab => ?_) hh
      have e : ∀ x, (1 - x) * r₁ * K / m₁ = (1 - x) * (r₁ * K / m₁) := fun x => by ring
      simp only [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hc
    · refine medianVoter_isMedianAgent_monotone (f := fun x => (1 - x) * r₁ * K / m₁)
        (fun a b hab => ?_) hh
      have e : ∀ x, (1 - x) * r₁ * K / m₁ = (1 - x) * (r₁ * K / m₁) := fun x => by ring
      simp only [e]
      exact mul_le_mul_of_nonpos_right (by linarith) hc
  exact medianVoter_condorcet (peak := fun i => (1 - ρ i) * r₁ * K / m₁)
    (fun i => (medianVoterQuadraticUtility_peak hm hL).1)
    (fun i => (medianVoterQuadraticUtility_peak hm hL).2) hmed

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Truthful contribution schedules (Feenstra, Chapter 9, pp. 306–307)

The lobbying game behind Grossman and Helpman's (1994) "protection for sale", stated over an
abstract set `P` of policies (price vectors). Lobbies `j ∈ J_o` offer contribution schedules
`R_j : P → ℝ≥0`; the government picks a policy maximising `Σ_j R_j + α W` (9.11).

* `grossmanHelpmanObjective` is (9.11) and `grossmanHelpmanTruthful` the truthful schedule (9.12)
  `R_j = max{0, W_j − B_j}`;
* `grossmanHelpmanEquilibrium` is a menu-auction equilibrium: the government's choice is a best
  response to the schedules, and no lobby gains by switching to any other nonnegative schedule,
  whatever best response the government then picks;
* `bernheimWhinstonTruthfulEquilibrium` is the Bernheim–Whinston (1986) result the book accepts
  (p. 307): a truthful equilibrium exists, with contributions in the region `W_j ≥ B_j`. It is
  proved here for a single lobby (`bernheimWhinston_singleLobby`), with a concrete instance
  (`bernheimWhinston_instance`), and for any finite set of lobbies in `BernheimWhinston`;
* with truthful schedules and `W_j ≥ B_j` at the equilibrium, (9.11) equals
  `Σ_{J_o} (W_j − B_j) + α W` there (`grossmanHelpman_objective_truthful_eq`), and the equilibrium
  policy maximises that function over all policies (`grossmanHelpman_truthful_maximizes`), which
  is the substitution leading to (9.11′); footnote 3's net welfare `W_j − R_j = min{W_j, B_j}`
  is `grossmanHelpman_footnote_3`.
-/

namespace Feenstra.PoliticalEconomy

open Finset

variable {ι P : Type*}

/-- The government's choice `p` is a best response: it maximises the objective `G`. -/
def grossmanHelpmanGovBest (G : P → ℝ) (p : P) : Prop := ∀ q, G q ≤ G p

/-- Feenstra, (9.11), p. 306: the government objective `Σ_{j ∈ J_o} R_j(p) + α W(p)`. -/
def grossmanHelpmanObjective (Jo : Finset ι) (W : P → ℝ) (α : ℝ) (R : ι → P → ℝ) (q : P) : ℝ :=
  ∑ j ∈ Jo, R j q + α * W q

/-- Feenstra, (9.12), p. 307: the truthful contribution schedule `R_j(p) = max{0, W_j(p) − B_j}`. -/
noncomputable def grossmanHelpmanTruthful (Wl : ι → P → ℝ) (B : ι → ℝ) (j : ι) (q : P) : ℝ :=
  max 0 (Wl j q - B j)

/-- Feenstra, p. 307: a (menu-auction) equilibrium of the lobbying game with schedules `R` and
policy `p₀`: schedules are nonnegative, `p₀` maximises (9.11), and no lobby `j` can do better with
another nonnegative schedule `R'`, for any policy `p'` that is then a government best response. -/
def grossmanHelpmanEquilibrium [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (R : ι → P → ℝ) (p₀ : P) : Prop :=
  (∀ j ∈ Jo, ∀ q, 0 ≤ R j q) ∧ grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α R) p₀ ∧
    ∀ j ∈ Jo, ∀ R' : P → ℝ, (∀ q, 0 ≤ R' q) → ∀ p',
      grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α (Function.update R j R')) p' →
        Wl j p' - R' p' ≤ Wl j p₀ - R j p₀

/-- Feenstra, p. 307 (Bernheim and Whinston 1986, accepted by the book): there are constants
`B_j` and a policy `p₀` forming an equilibrium with the truthful schedules (9.12), with
contributions in the region `W_j(p₀) ≥ B_j`. Proved in `BernheimWhinston`. -/
def bernheimWhinstonTruthfulEquilibrium [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ)
    (W : P → ℝ) (α : ℝ) : Prop :=
  ∃ B : ι → ℝ, ∃ p₀ : P,
    grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀

/-- Truthful schedules are nonnegative. -/
theorem grossmanHelpmanTruthful_nonneg (Wl : ι → P → ℝ) (B : ι → ℝ) (j : ι) (q : P) :
    0 ≤ grossmanHelpmanTruthful Wl B j q := le_max_left _ _

/-- Feenstra, footnote 3, p. 307: with a truthful schedule, the lobby's welfare net of its
contribution is `W_j − R_j = min{W_j, B_j}`, so `B_j` bounds net welfare. -/
theorem grossmanHelpman_footnote_3 (Wl : ι → P → ℝ) (B : ι → ℝ) (j : ι) (q : P) :
    Wl j q - grossmanHelpmanTruthful Wl B j q = min (Wl j q) (B j) := by
  simp only [grossmanHelpmanTruthful]
  rcases le_total (Wl j q - B j) 0 with h | h
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring

/-- Feenstra, p. 307, toward (9.11′): where every organised lobby has `W_j ≥ B_j`, the objective
(9.11) with truthful schedules is `Σ_{J_o} (W_j − B_j) + α W`. -/
theorem grossmanHelpman_objective_truthful_eq (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) {q : P} (hB : ∀ j ∈ Jo, B j ≤ Wl j q) :
    grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q =
      ∑ j ∈ Jo, (Wl j q - B j) + α * W q := by
  simp only [grossmanHelpmanObjective, grossmanHelpmanTruthful]
  congr 1
  exact sum_congr rfl fun j hj => max_eq_right (by linarith [hB j hj])

/-- With truthful schedules, (9.11) is never below `Σ_{J_o} (W_j − B_j) + α W`. -/
theorem grossmanHelpman_objective_truthful_ge (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) (q : P) :
    ∑ j ∈ Jo, (Wl j q - B j) + α * W q ≤
      grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q := by
  simp only [grossmanHelpmanObjective, grossmanHelpmanTruthful]
  have := sum_le_sum fun j (_ : j ∈ Jo) => le_max_right (0 : ℝ) (Wl j q - B j)
  linarith

/-- Feenstra, p. 307: in a truthful equilibrium with `W_j(p₀) ≥ B_j`, the equilibrium policy
maximises `Σ_{J_o} (W_j − B_j) + α W` over all policies; this is the objective (9.11′). -/
theorem grossmanHelpman_truthful_maximizes [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (heq : grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ Wl j p₀) (q : P) :
    ∑ j ∈ Jo, (Wl j q - B j) + α * W q ≤ ∑ j ∈ Jo, (Wl j p₀ - B j) + α * W p₀ := by
  rw [← grossmanHelpman_objective_truthful_eq Jo Wl W α B hB]
  exact (grossmanHelpman_objective_truthful_ge Jo Wl W α B q).trans (heq.2.1 q)

/-- Feenstra, p. 307: the Bernheim–Whinston result for a single lobby `j`. Let `p₀` maximise
`W_j + α W` and `p_f` maximise `W`, with `α ≥ 0`. The truthful schedule with
`B_j = W_j(p₀) + α W(p₀) − α W(p_f)` and the policy `p₀` form an equilibrium, with
`W_j(p₀) ≥ B_j`: the lobby pays exactly the government's loss `α (W(p_f) − W(p₀))`, and no other
schedule leaves it more than `B_j`. -/
theorem bernheimWhinston_singleLobby [DecidableEq ι] (j : ι) {Wl : ι → P → ℝ} {W : P → ℝ}
    {α : ℝ} (hα : 0 ≤ α) {p₀ pf : P} (hp₀ : ∀ q, Wl j q + α * W q ≤ Wl j p₀ + α * W p₀)
    (hpf : ∀ q, W q ≤ W pf) :
    grossmanHelpmanEquilibrium {j} Wl W α
        (grossmanHelpmanTruthful Wl fun _ => Wl j p₀ + α * W p₀ - α * W pf) p₀ ∧
      ∀ i ∈ ({j} : Finset ι), Wl j p₀ + α * W p₀ - α * W pf ≤ Wl i p₀ := by
  have hloss : 0 ≤ α * W pf - α * W p₀ := by nlinarith [hpf p₀]
  have hR₀ : grossmanHelpmanTruthful Wl (fun _ => Wl j p₀ + α * W p₀ - α * W pf) j p₀ =
      α * W pf - α * W p₀ := by
    simp only [grossmanHelpmanTruthful]
    rw [max_eq_right (by linarith)]
    ring
  refine ⟨⟨fun i _ q => grossmanHelpmanTruthful_nonneg _ _ i q, fun q => ?_, ?_⟩, ?_⟩
  · simp only [grossmanHelpmanObjective, sum_singleton]
    rw [hR₀]
    simp only [grossmanHelpmanTruthful]
    rcases le_total (Wl j q - (Wl j p₀ + α * W p₀ - α * W pf)) 0 with h | h
    · rw [max_eq_left h]
      nlinarith [hpf q]
    · rw [max_eq_right h]
      linarith [hp₀ q]
  · intro i hi R' hR' p' hbest
    rw [mem_singleton] at hi
    subst hi
    have hb := hbest pf
    simp only [grossmanHelpmanObjective, sum_singleton, Function.update_self] at hb
    rw [hR₀]
    linarith [hp₀ p', hR' pf]
  · intro i hi
    rw [mem_singleton] at hi
    subst hi
    linarith

/-- Non-vacuity of the Bernheim–Whinston hypothesis: one lobby with welfare `−(q − 1)²`, social
welfare `−q²` and `α = 1` over policies `q ∈ ℝ`. Here `p₀ = 1/2` maximises `W_j + W` and `p_f = 0`
maximises `W`. -/
theorem bernheimWhinston_instance :
    bernheimWhinstonTruthfulEquilibrium ({0} : Finset (Fin 1)) (fun _ q => -(q - 1) ^ 2)
      (fun q : ℝ => -q ^ 2) 1 :=
  ⟨_, _, bernheimWhinston_singleLobby (Wl := fun _ q => -(q - 1) ^ 2) (W := fun q : ℝ => -q ^ 2)
    0 zero_le_one (p₀ := 1 / 2) (pf := 0)
    (fun q => by nlinarith [sq_nonneg (q - 1 / 2)]) (fun q => by nlinarith [sq_nonneg q])⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Truthful equilibria with several lobbies (Feenstra, Chapter 9, p. 307)

The Bernheim–Whinston (1986) result the book accepts, proved for any finite set `J_o` of lobbies.
For `S ⊆ J_o` let `V(S) = sup_p [α W(p) + Σ_{j ∈ S} W_j(p)]` (`bernheimWhinstonValue`).

* `bernheimWhinston_truthful_iff`: a policy `p₀` and constants `B` with `B_j ≤ W_j(p₀)` form a
  truthful equilibrium exactly when each `α W + Σ_S W_j` is bounded above, `p₀` maximises
  `α W + Σ_{J_o} W_j`, `Σ_S B_j ≤ V(J_o) − V(J_o ∖ S)` for every `S ⊆ J_o`
  (`bernheimWhinstonFeasible`), and every lobby belongs to some `S` where this binds
  (`bernheimWhinstonTight`). Given the inequalities, the last condition says that `B` is on the
  Pareto frontier of the region (`bernheimWhinston_tight_iff_maximal`);
* `bernheimWhinston_equilibrium_iff`: `bernheimWhinstonTruthfulEquilibrium` holds if and only if
  each `α W + Σ_S W_j` is bounded above and `α W + Σ_{J_o} W_j` attains its maximum; hence it holds
  for continuous welfare on a compact set of policies (`bernheimWhinston_compact`,
  `bernheimWhinston_compactOn`) and for finitely many policies (`bernheimWhinston_finite`);
* `bernheimWhinston_policy_iff`: the policies of truthful equilibria are the maximisers of
  `α W + Σ_{J_o} W_j`;
* `bernheimWhinston_truthful_bestResponse`: against any schedules of the other lobbies, a lobby
  can do no better than with a truthful schedule;
* `bernheimWhinston_unbounded_false`: without boundedness there may be no truthful equilibrium;
  `bernheimWhinston_region_needed`: without `B_j ≤ W_j(p₀)` the equilibrium policy need not
  maximise `α W + Σ_{J_o} W_j`;
* `bernheimWhinston_twoLobby_iff` and `bernheimWhinston_twoLobby_instance`: two lobbies with
  opposed interests over two policies, where the contributions are those of a second-price auction.
-/

namespace Feenstra.PoliticalEconomy

open Finset

variable {ι P : Type*}

/-- The joint surplus `α W(q) + Σ_{j ∈ S} W_j(q)` of the government and the lobbies in `S`. -/
def bernheimWhinstonSurplus (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) (S : Finset ι) (q : P) : ℝ :=
  α * W q + ∑ j ∈ S, Wl j q

/-- The value `V(S) = sup_q [α W(q) + Σ_{j ∈ S} W_j(q)]` of the coalition `S`. -/
noncomputable def bernheimWhinstonValue (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) (S : Finset ι) : ℝ :=
  ⨆ q, bernheimWhinstonSurplus Wl W α S q

/-- The coalition inequalities on net payoffs: `Σ_{j ∈ S} B_j ≤ V(J_o) − V(J_o ∖ S)`. -/
def bernheimWhinstonFeasible [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) : Prop :=
  ∀ S ⊆ Jo, ∑ j ∈ S, B j ≤
    bernheimWhinstonValue Wl W α Jo - bernheimWhinstonValue Wl W α (Jo \ S)

/-- Some coalition inequality involving lobby `j` binds. -/
def bernheimWhinstonTight [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) (j : ι) : Prop :=
  ∃ S ⊆ Jo, j ∈ S ∧ ∑ i ∈ S, B i =
    bernheimWhinstonValue Wl W α Jo - bernheimWhinstonValue Wl W α (Jo \ S)

/-- Raising the coordinate `j` of `B` by `δ` raises the sum over `S` by `δ` if `j ∈ S`. -/
theorem bernheimWhinston_sum_update [DecidableEq ι] (S : Finset ι) (B : ι → ℝ) (j : ι) (δ : ℝ) :
    ∑ i ∈ S, Function.update B j (B j + δ) i = ∑ i ∈ S, B i + if j ∈ S then δ else 0 := by
  split_ifs with hj
  · rw [sum_update_of_mem hj, ← add_sum_erase S B hj, sdiff_singleton_eq_erase]
    ring
  · rw [sum_update_of_notMem hj, add_zero]

/-- If all constraints `Σ_S B ≤ c S` hold and `j ∈ J_o`, the coordinate `j` can be raised by some
`δ ≥ 0` keeping them all, with one that contains `j` then binding; `δ > 0` if none bound before. -/
theorem bernheimWhinston_raise [DecidableEq ι] {Jo : Finset ι} {c : Finset ι → ℝ} {B : ι → ℝ}
    (hB : ∀ S ⊆ Jo, ∑ i ∈ S, B i ≤ c S) {j : ι} (hj : j ∈ Jo) :
    ∃ δ, 0 ≤ δ ∧ (∀ S ⊆ Jo, ∑ i ∈ S, Function.update B j (B j + δ) i ≤ c S) ∧
      (∀ S ⊆ Jo, j ∈ S → δ ≤ c S - ∑ i ∈ S, B i) ∧
      ∃ S ⊆ Jo, j ∈ S ∧ δ = c S - ∑ i ∈ S, B i := by
  obtain ⟨S₀, hS₀, hmin⟩ := exists_min_image (Jo.powerset.filter (j ∈ ·))
    (fun S => c S - ∑ i ∈ S, B i) ⟨{j}, by simpa using hj⟩
  simp only [mem_filter, mem_powerset] at hS₀ hmin
  refine ⟨c S₀ - ∑ i ∈ S₀, B i, by linarith [hB S₀ hS₀.1], fun S hS => ?_,
    fun S hS hjS => hmin S ⟨hS, hjS⟩, S₀, hS₀.1, hS₀.2, rfl⟩
  rw [bernheimWhinston_sum_update]
  split_ifs with hjS
  · linarith [hmin S ⟨hS, hjS⟩]
  · linarith [hB S hS]

/-- The greedy step behind Bernheim–Whinston: for any bounds `c S` with `c ∅ ≥ 0` there is a `B`
with `Σ_S B ≤ c S` for every `S ⊆ J_o` such that each `j ∈ J_o` belongs to an `S` where this
binds. -/
theorem bernheimWhinston_exists_tight (Jo : Finset ι) (c : Finset ι → ℝ)
    (hc : 0 ≤ c ∅) :
    ∃ B : ι → ℝ, (∀ S ⊆ Jo, ∑ i ∈ S, B i ≤ c S) ∧
      ∀ j ∈ Jo, ∃ S ⊆ Jo, j ∈ S ∧ ∑ i ∈ S, B i = c S := by
  classical
  suffices h : ∀ T ⊆ Jo, ∃ B : ι → ℝ, (∀ S ⊆ Jo, ∑ i ∈ S, B i ≤ c S) ∧
      ∀ j ∈ T, ∃ S ⊆ Jo, j ∈ S ∧ ∑ i ∈ S, B i = c S from h Jo Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => -∑ S ∈ Jo.powerset, |c S|, fun S hS => ?_, by simp⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hc
    · have h1 : |c S| ≤ ∑ S ∈ Jo.powerset, |c S| :=
        single_le_sum (f := fun S => |c S|) (fun _ _ => abs_nonneg _) (mem_powerset.2 hS)
      have h2 : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      rw [sum_const, nsmul_eq_mul]
      nlinarith [neg_abs_le (c S), abs_nonneg (c S)]
  | insert j T _ ih =>
    intro hT
    obtain ⟨B, hB, htight⟩ := ih ((subset_insert j T).trans hT)
    obtain ⟨δ, hδ, hB', hle, S₀, hS₀, hjS₀, hδeq⟩ :=
      bernheimWhinston_raise hB (hT (mem_insert_self j T))
    refine ⟨_, hB', fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · refine ⟨S₀, hS₀, hjS₀, ?_⟩
      rw [bernheimWhinston_sum_update, ite_eq_left hjS₀]
      linarith
    · obtain ⟨S, hS, hiS, hSeq⟩ := htight i hi
      refine ⟨S, hS, hiS, ?_⟩
      rw [bernheimWhinston_sum_update]
      split_ifs with hjS
      · linarith [hle S hS hjS]
      · linarith

/-- With truthful schedules the government's objective is at least the surplus net of `B` of any
coalition `S ⊆ T`. -/
theorem bernheimWhinston_objective_ge {S T : Finset ι} (hST : S ⊆ T) (Wl : ι → P → ℝ)
    (W : P → ℝ) (α : ℝ) (B : ι → ℝ) (q : P) :
    bernheimWhinstonSurplus Wl W α S q - ∑ j ∈ S, B j ≤
      grossmanHelpmanObjective T W α (grossmanHelpmanTruthful Wl B) q := by
  have h1 : ∑ j ∈ S, (Wl j q - B j) ≤ ∑ j ∈ S, grossmanHelpmanTruthful Wl B j q :=
    sum_le_sum fun j _ => le_max_right _ _
  have h2 : ∑ j ∈ S, grossmanHelpmanTruthful Wl B j q ≤
      ∑ j ∈ T, grossmanHelpmanTruthful Wl B j q :=
    sum_le_sum_of_subset_of_nonneg hST fun j _ _ => grossmanHelpmanTruthful_nonneg Wl B j q
  rw [sum_sub_distrib] at h1
  simp only [bernheimWhinstonSurplus, grossmanHelpmanObjective]
  linarith

/-- With truthful schedules the government's objective equals the surplus net of `B` of the
coalition of lobbies that contribute at `q`. -/
theorem bernheimWhinston_objective_eq (Jo : Finset ι) (Wl : ι → P → ℝ)
    (W : P → ℝ) (α : ℝ) (B : ι → ℝ) (q : P) :
    ∃ S ⊆ Jo, grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q =
      bernheimWhinstonSurplus Wl W α S q - ∑ j ∈ S, B j := by
  classical
  refine ⟨Jo.filter fun j => 0 ≤ Wl j q - B j, filter_subset _ _, ?_⟩
  have h : ∑ j ∈ Jo, grossmanHelpmanTruthful Wl B j q =
      ∑ j ∈ Jo.filter (fun j => 0 ≤ Wl j q - B j), (Wl j q - B j) := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [grossmanHelpmanTruthful]
    split_ifs with h
    · exact max_eq_right h
    · exact max_eq_left (not_le.1 h).le
  simp only [bernheimWhinstonSurplus, grossmanHelpmanObjective]
  rw [h, sum_sub_distrib]
  ring

/-- The surplus of a coalition at any policy is at most its value. -/
theorem bernheimWhinston_le_value {Wl : ι → P → ℝ} {W : P → ℝ} {α : ℝ} {S : Finset ι}
    (hb : BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) (q : P) :
    bernheimWhinstonSurplus Wl W α S q ≤ bernheimWhinstonValue Wl W α S :=
  le_ciSup hb q

/-- If `p₀` maximises the surplus of `S`, the value of `S` is attained there. -/
theorem bernheimWhinston_value_eq {Wl : ι → P → ℝ} {W : P → ℝ} {α : ℝ} {S : Finset ι} {p₀ : P}
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α S q ≤ bernheimWhinstonSurplus Wl W α S p₀) :
    bernheimWhinstonValue Wl W α S = bernheimWhinstonSurplus Wl W α S p₀ :=
  have : Nonempty P := ⟨p₀⟩
  le_antisymm (ciSup_le hp₀) (le_ciSup ⟨_, by rintro _ ⟨q, rfl⟩; exact hp₀ q⟩ p₀)

/-- The coalition inequalities bound the government's objective under truthful schedules by
`V(J_o) − Σ_{J_o} B_j`. -/
theorem bernheimWhinston_objective_le [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hB : bernheimWhinstonFeasible Jo Wl W α B) (q : P) :
    grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q ≤
      bernheimWhinstonValue Wl W α Jo - ∑ j ∈ Jo, B j := by
  obtain ⟨S, hS, heq⟩ := bernheimWhinston_objective_eq Jo Wl W α B q
  have h1 := hB (Jo \ S) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hS] at h1
  have h2 := sum_sdiff (f := B) hS
  linarith [bernheimWhinston_le_value (hb S hS) q]

/-- Under the coalition inequalities, a maximiser `p₀` of the joint surplus has `B_j ≤ W_j(p₀)`
(from the inequality for `{j}`). -/
theorem bernheimWhinston_region [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀)
    (hB : bernheimWhinstonFeasible Jo Wl W α B) : ∀ j ∈ Jo, B j ≤ Wl j p₀ := by
  intro j hj
  have h1 := hB {j} (singleton_subset_iff.2 hj)
  rw [sum_singleton, bernheimWhinston_value_eq hp₀] at h1
  have h2 := bernheimWhinston_le_value (hb (Jo \ {j}) sdiff_subset) p₀
  have h3 := sum_sdiff (f := fun i => Wl i p₀) (singleton_subset_iff.2 hj)
  rw [sum_singleton] at h3
  simp only [bernheimWhinstonSurplus] at h1 h2
  linarith

/-- Under the coalition inequalities, a maximiser `p₀` of the joint surplus is a best choice of
the government facing the truthful schedules. -/
theorem bernheimWhinston_govBest [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀)
    (hB : bernheimWhinstonFeasible Jo Wl W α B) :
    grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B))
      p₀ := by
  intro q
  have h := bernheimWhinston_objective_le hb hB q
  rw [bernheimWhinston_value_eq hp₀] at h
  exact h.trans (bernheimWhinston_objective_ge Subset.rfl Wl W α B p₀)

/-- The government's objective when lobby `j` alone switches to the schedule `R'`. -/
theorem bernheimWhinston_objective_update [DecidableEq ι] {Jo : Finset ι} {j : ι} (hj : j ∈ Jo)
    (W : P → ℝ) (α : ℝ) (R : ι → P → ℝ) (R' : P → ℝ) (q : P) :
    grossmanHelpmanObjective Jo W α (Function.update R j R') q =
      R' q + grossmanHelpmanObjective (Jo.erase j) W α R q := by
  simp only [grossmanHelpmanObjective]
  rw [← add_sum_erase Jo _ hj, Function.update_self,
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  ring

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), sufficiency: if `p₀` maximises the joint surplus
`α W + Σ_{J_o} W_j`, and `B` satisfies the coalition inequalities with each lobby in one that
binds, then `p₀` and the truthful schedules (9.12) with constants `B` form an equilibrium in the
region `B_j ≤ W_j(p₀)`. -/
theorem bernheimWhinston_equilibrium_of_tight [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀)
    (hB : bernheimWhinstonFeasible Jo Wl W α B)
    (ht : ∀ j ∈ Jo, bernheimWhinstonTight Jo Wl W α B j) :
    grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀ := by
  have hreg := bernheimWhinston_region hb hp₀ hB
  refine ⟨⟨fun j _ q => grossmanHelpmanTruthful_nonneg Wl B j q,
    bernheimWhinston_govBest hb hp₀ hB, fun j hj R' hR' p' hbest => ?_⟩, hreg⟩
  have : Nonempty P := ⟨p₀⟩
  rw [grossmanHelpman_footnote_3, min_eq_right (hreg j hj)]
  obtain ⟨S, hS, hjS, hSeq⟩ := ht j hj
  have hsub : Jo \ S ⊆ Jo.erase j := fun i hi => by
    rw [mem_sdiff] at hi
    exact mem_erase.2 ⟨fun h => hi.2 (h ▸ hjS), hi.1⟩
  -- the government secures at least `V(J_o ∖ S) − Σ_{J_o ∖ S} B` without lobby `j`
  have h1 : bernheimWhinstonValue Wl W α (Jo \ S) ≤
      grossmanHelpmanObjective Jo W α (Function.update (grossmanHelpmanTruthful Wl B) j R') p' +
        ∑ i ∈ Jo \ S, B i := by
    refine ciSup_le fun q => ?_
    have h2 := hbest q
    rw [bernheimWhinston_objective_update hj] at h2
    linarith [bernheimWhinston_objective_ge hsub Wl W α B q, hR' q]
  rw [bernheimWhinston_objective_update hj] at h1
  have h3 := bernheimWhinston_objective_le hb hB p'
  have h4 : grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) p' =
      grossmanHelpmanTruthful Wl B j p' +
        grossmanHelpmanObjective (Jo.erase j) W α (grossmanHelpmanTruthful Wl B) p' := by
    rw [← bernheimWhinston_objective_update hj, Function.update_eq_self]
  have h5 : Wl j p' - B j ≤ grossmanHelpmanTruthful Wl B j p' := le_max_right _ _
  have h6 := sum_sdiff (f := B) hS
  linarith

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), the characterisation: `p₀` and the truthful
schedules (9.12) with constants `B` form an equilibrium with `B_j ≤ W_j(p₀)` if and only if every
partial surplus `α W + Σ_S W_j` is bounded above, `p₀` maximises `α W + Σ_{J_o} W_j`, and `B`
satisfies all the coalition inequalities with each lobby in one that binds. -/
theorem bernheimWhinston_truthful_iff [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P} :
    (grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀) ↔
    (∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) ∧
      (∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀) ∧
      bernheimWhinstonFeasible Jo Wl W α B ∧
      ∀ j ∈ Jo, bernheimWhinstonTight Jo Wl W α B j := by
  refine ⟨fun ⟨heq, hreg⟩ => ?_, fun ⟨hb, hp₀, hB, ht⟩ =>
    bernheimWhinston_equilibrium_of_tight hb hp₀ hB ht⟩
  have : Nonempty P := ⟨p₀⟩
  have hG : grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) p₀ =
      bernheimWhinstonSurplus Wl W α Jo p₀ - ∑ j ∈ Jo, B j := by
    rw [grossmanHelpman_objective_truthful_eq Jo Wl W α B hreg, sum_sub_distrib]
    simp only [bernheimWhinstonSurplus]
    ring
  have hle : ∀ S ⊆ Jo, ∀ q, bernheimWhinstonSurplus Wl W α S q ≤
      bernheimWhinstonSurplus Wl W α Jo p₀ - ∑ j ∈ Jo, B j + ∑ j ∈ S, B j := fun S hS q => by
    linarith [bernheimWhinston_objective_ge hS Wl W α B q, heq.2.1 q]
  have hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)) := fun S hS =>
    ⟨_, by rintro _ ⟨q, rfl⟩; exact hle S hS q⟩
  have hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀ :=
    fun q => by linarith [hle Jo Subset.rfl q]
  have hB : bernheimWhinstonFeasible Jo Wl W α B := fun S hS => by
    have h1 : bernheimWhinstonValue Wl W α (Jo \ S) ≤ _ := ciSup_le (hle (Jo \ S) sdiff_subset)
    rw [bernheimWhinston_value_eq hp₀]
    linarith [sum_sdiff (f := B) hS]
  refine ⟨hb, hp₀, hB, fun j hj => ?_⟩
  obtain ⟨δ, hδ, hB', -, S, hS, hjS, hδeq⟩ := bernheimWhinston_raise hB hj
  -- if no inequality with `j` binds, `j` gains by asking for `B_j + δ`
  have hreg' := bernheimWhinston_region hb hp₀ hB' j hj
  rw [Function.update_self] at hreg'
  have hsched : Function.update (grossmanHelpmanTruthful Wl B) j
      (grossmanHelpmanTruthful Wl (Function.update B j (B j + δ)) j) =
      grossmanHelpmanTruthful Wl (Function.update B j (B j + δ)) := by
    funext i q
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
    · simp only [Function.update_of_ne hij, grossmanHelpmanTruthful]
  have hdev := heq.2.2 j hj _ (grossmanHelpmanTruthful_nonneg Wl _ j) p₀
    (by rw [hsched]; exact bernheimWhinston_govBest hb hp₀ hB')
  rw [grossmanHelpman_footnote_3, grossmanHelpman_footnote_3, Function.update_self,
    min_eq_right hreg', min_eq_right (hreg j hj)] at hdev
  exact ⟨S, hS, hjS, by linarith⟩

/-- The constants `B` that support a truthful equilibrium are the Pareto frontier of the region cut
out by the coalition inequalities: given those, every lobby is in one that binds if and only if no
other `B'` in the region is at least as good for every lobby. -/
theorem bernheimWhinston_tight_iff_maximal [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} (hB : bernheimWhinstonFeasible Jo Wl W α B) :
    (∀ j ∈ Jo, bernheimWhinstonTight Jo Wl W α B j) ↔
      ∀ B', bernheimWhinstonFeasible Jo Wl W α B' → (∀ j ∈ Jo, B j ≤ B' j) →
        ∀ j ∈ Jo, B' j = B j := by
  constructor
  · intro ht B' hB' hle j hj
    obtain ⟨S, hS, hjS, hSeq⟩ := ht j hj
    have h1 : ∑ i ∈ S, B i = ∑ i ∈ S, B' i :=
      le_antisymm (sum_le_sum fun i hi => hle i (hS hi)) (hSeq ▸ hB' S hS)
    exact ((sum_eq_sum_iff_of_le fun i hi => hle i (hS hi)).1 h1 j hjS).symm
  · intro hmax j hj
    obtain ⟨δ, hδ, hB', -, S, hS, hjS, hδeq⟩ := bernheimWhinston_raise hB hj
    have h := hmax _ hB' (fun i _ => by
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        linarith
      · rw [Function.update_of_ne hij]) j hj
    rw [Function.update_self] at h
    exact ⟨S, hS, hjS, by linarith⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), existence at a given policy: if every partial
surplus is bounded above and `p₀` maximises `α W + Σ_{J_o} W_j`, then truthful schedules exist that
form an equilibrium with `p₀`, in the region `B_j ≤ W_j(p₀)`. -/
theorem bernheimWhinston_exists_of_max [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀) :
    ∃ B : ι → ℝ, grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀ := by
  obtain ⟨B, hB, ht⟩ := bernheimWhinston_exists_tight Jo
    (fun S => bernheimWhinstonValue Wl W α Jo - bernheimWhinstonValue Wl W α (Jo \ S)) (by simp)
  exact ⟨B, bernheimWhinston_equilibrium_of_tight hb hp₀ hB ht⟩

/-- Feenstra, p. 307: the policies of truthful equilibria (in the region `B_j ≤ W_j(p₀)`) are
exactly the maximisers of the joint surplus `α W + Σ_{J_o} W_j`. -/
theorem bernheimWhinston_policy_iff [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) :
    (∃ B : ι → ℝ, grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀) ↔
    ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀ :=
  ⟨fun ⟨_, h⟩ => (bernheimWhinston_truthful_iff.1 h).2.1, bernheimWhinston_exists_of_max hb⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986): a truthful equilibrium exists if and only if
every partial surplus `α W + Σ_S W_j`, `S ⊆ J_o`, is bounded above and the joint surplus
`α W + Σ_{J_o} W_j` attains its maximum. -/
theorem bernheimWhinston_equilibrium_iff [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} :
    bernheimWhinstonTruthfulEquilibrium Jo Wl W α ↔
      (∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) ∧
        ∃ p₀, ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀ := by
  constructor
  · rintro ⟨B, p₀, h⟩
    obtain ⟨hb, hp₀, -⟩ := bernheimWhinston_truthful_iff.1 h
    exact ⟨hb, p₀, hp₀⟩
  · rintro ⟨hb, p₀, hp₀⟩
    obtain ⟨B, h⟩ := bernheimWhinston_exists_of_max hb hp₀
    exact ⟨B, p₀, h⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986): for any finite set of lobbies, any weight `α`,
and welfare functions continuous on a nonempty compact space of policies, a truthful equilibrium
exists. -/
theorem bernheimWhinston_compact [DecidableEq ι] [TopologicalSpace P] [CompactSpace P]
    [Nonempty P] {Jo : Finset ι} {Wl : ι → P → ℝ} {W : P → ℝ} (α : ℝ)
    (hWl : ∀ j ∈ Jo, Continuous (Wl j)) (hW : Continuous W) :
    bernheimWhinstonTruthfulEquilibrium Jo Wl W α := by
  have hcont : ∀ S ⊆ Jo, Continuous (bernheimWhinstonSurplus Wl W α S) := fun S hS =>
    (continuous_const.mul hW).add (continuous_finsetSum S fun j hj => hWl j (hS hj))
  refine bernheimWhinston_equilibrium_iff.2 ⟨fun S hS =>
    (isCompact_range (hcont S hS)).bddAbove, ?_⟩
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hcont Jo Subset.rfl).continuousOn
  exact ⟨p₀, fun q => hp₀ (Set.mem_univ q)⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), for policies restricted to a nonempty compact set
`K` on which the welfare functions are continuous. -/
theorem bernheimWhinston_compactOn [DecidableEq ι] [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) (hne : K.Nonempty) {Jo : Finset ι} {Wl : ι → P → ℝ} {W : P → ℝ} (α : ℝ)
    (hWl : ∀ j ∈ Jo, ContinuousOn (Wl j) K) (hW : ContinuousOn W K) :
    bernheimWhinstonTruthfulEquilibrium Jo (fun j (q : K) => Wl j q) (fun q : K => W q) α :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hne.to_subtype
  bernheimWhinston_compact α (fun j hj => (hWl j hj).domRestrict) hW.domRestrict

/-- Feenstra, p. 307 (Bernheim and Whinston 1986): with finitely many policies (at least one), a
truthful equilibrium exists for any finite set of lobbies and any welfare functions. -/
theorem bernheimWhinston_finite [DecidableEq ι] [Finite P] [Nonempty P] (Jo : Finset ι)
    (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) : bernheimWhinstonTruthfulEquilibrium Jo Wl W α :=
  bernheimWhinston_equilibrium_iff.2 ⟨fun _ _ => (Set.finite_range _).bddAbove,
    Finite.exists_max _⟩

/-- Feenstra, p. 307: a lobby can do no better than with a truthful schedule. Take any schedules `R`
of the other lobbies, with `K = Σ_{i ≠ j} R_i + α W` bounded above, and let `p₀` maximise
`W_j + K`. The truthful schedule of `j` with `B_j = W_j(p₀) + K(p₀) − sup K` makes `p₀` a best
choice of the government and leaves `j` with `B_j`; no nonnegative schedule `R'` leaves `j` with
more, whatever best choice `p'` the government makes. -/
theorem bernheimWhinston_truthful_bestResponse [DecidableEq ι] {Jo : Finset ι} {j : ι}
    (hj : j ∈ Jo) (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) (R : ι → P → ℝ) {p₀ : P}
    (hb : BddAbove (Set.range (grossmanHelpmanObjective (Jo.erase j) W α R)))
    (hp₀ : ∀ q, Wl j q + grossmanHelpmanObjective (Jo.erase j) W α R q ≤
      Wl j p₀ + grossmanHelpmanObjective (Jo.erase j) W α R p₀)
    {B : ι → ℝ} (hB : B j = Wl j p₀ + grossmanHelpmanObjective (Jo.erase j) W α R p₀ -
      ⨆ q, grossmanHelpmanObjective (Jo.erase j) W α R q) :
    grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α
        (Function.update R j (grossmanHelpmanTruthful Wl B j))) p₀ ∧
      Wl j p₀ - grossmanHelpmanTruthful Wl B j p₀ = B j ∧
      ∀ R' : P → ℝ, (∀ q, 0 ≤ R' q) → ∀ p',
        grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α (Function.update R j R')) p' →
          Wl j p' - R' p' ≤ B j := by
  have : Nonempty P := ⟨p₀⟩
  have hsup : ∀ q, grossmanHelpmanObjective (Jo.erase j) W α R q ≤
    ⨆ q, grossmanHelpmanObjective (Jo.erase j) W α R q := le_ciSup hb
  refine ⟨fun q => ?_, ?_, fun R' hR' p' hbest => ?_⟩
  · rw [bernheimWhinston_objective_update hj, bernheimWhinston_objective_update hj]
    have h1 : Wl j p₀ - B j ≤ grossmanHelpmanTruthful Wl B j p₀ := le_max_right _ _
    have h2 : grossmanHelpmanTruthful Wl B j q ≤
        Wl j p₀ - B j + grossmanHelpmanObjective (Jo.erase j) W α R p₀ -
          grossmanHelpmanObjective (Jo.erase j) W α R q :=
      max_le (by linarith [hsup q]) (by linarith [hp₀ q])
    linarith
  · rw [grossmanHelpman_footnote_3]
    exact min_eq_right (by linarith [hsup p₀])
  · have h1 : ⨆ q, grossmanHelpmanObjective (Jo.erase j) W α R q ≤
        R' p' + grossmanHelpmanObjective (Jo.erase j) W α R p' := ciSup_le fun q => by
      have h := hbest q
      rw [bernheimWhinston_objective_update hj, bernheimWhinston_objective_update hj] at h
      linarith [hR' q]
    linarith [hp₀ p']

/-- The Bernheim–Whinston result needs partial surpluses to be bounded above: over policies `q ∈ ℝ`
with two lobbies `W_0 = q`, `W_1 = −q` and `W = 0`, every policy maximises the joint surplus
(which is zero), but there is no truthful equilibrium. -/
theorem bernheimWhinston_unbounded_false :
    (∀ p₀ q : ℝ, bernheimWhinstonSurplus ![fun q => q, fun q => -q] (fun _ => 0) 1 univ q ≤
      bernheimWhinstonSurplus ![fun q => q, fun q => -q] (fun _ => 0) 1 univ p₀) ∧
    ¬ bernheimWhinstonTruthfulEquilibrium (univ : Finset (Fin 2))
      ![fun q : ℝ => q, fun q => -q] (fun _ => 0) 1 := by
  refine ⟨fun p₀ q => by simp [bernheimWhinstonSurplus], fun h => ?_⟩
  obtain ⟨M, hM⟩ := (bernheimWhinston_equilibrium_iff.1 h).1 {0} (subset_univ _)
  have := hM ⟨M + 1, rfl⟩
  simp [bernheimWhinstonSurplus] at this
  linarith

/-- The region `B_j ≤ W_j(p₀)` matters. Two lobbies each gain `1` from policy `0`, and policy `1` is
worth `3/2` to the government. With `B_j = 5` no lobby contributes, `p₀ = 1` is chosen, and neither
lobby alone would pay `3/2` to change it. This is an equilibrium with schedules of the form (9.12),
but policy `0` has the larger joint surplus, `2 > 3/2`. -/
theorem bernheimWhinston_region_needed :
    grossmanHelpmanEquilibrium (univ : Finset (Fin 2)) (fun _ => ![1, 0]) ![0, 3 / 2] 1
        (grossmanHelpmanTruthful (fun _ => ![1, 0]) fun _ => 5) (1 : Fin 2) ∧
      bernheimWhinstonSurplus (fun _ : Fin 2 => ![1, 0]) ![0, 3 / 2] 1 univ (1 : Fin 2) <
        bernheimWhinstonSurplus (fun _ : Fin 2 => ![1, 0]) ![0, 3 / 2] 1 univ (0 : Fin 2) := by
  have hT : ∀ i q : Fin 2,
      grossmanHelpmanTruthful (fun _ : Fin 2 => (![1, 0] : Fin 2 → ℝ)) (fun _ => 5) i q = 0 := by
    intro i q
    fin_cases q <;> norm_num [grossmanHelpmanTruthful]
  refine ⟨⟨fun j _ q => (hT j q).ge, fun q => ?_, fun j hj R' hR' p' hbest => ?_⟩, ?_⟩
  · fin_cases q <;> norm_num [grossmanHelpmanObjective, hT]
  · have h := hbest 1
    rw [bernheimWhinston_objective_update hj, bernheimWhinston_objective_update hj] at h
    simp only [grossmanHelpmanObjective, hT, sum_const_zero] at h
    have h1 := hR' 1
    rw [hT]
    fin_cases p'
    · norm_num at h ⊢
      linarith
    · simpa using h1
  · norm_num [bernheimWhinstonSurplus, Fin.sum_univ_two]

/-- Two lobbies with opposed interests over two policies: lobby `0` gains `a ≥ b` from policy `0`,
lobby `1` gains `b ≥ 0` from policy `1`, and the government is indifferent. Policy `0` and truthful
schedules with constants `B` form an equilibrium (with `B_j ≤ W_j(p₀)`) exactly when `B_0 = a − b`
and `B_1 = 0`: as in a second-price auction, lobby `0` pays `b` and lobby `1` pays nothing. -/
theorem bernheimWhinston_twoLobby_iff {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) {B : Fin 2 → ℝ} :
    (grossmanHelpmanEquilibrium univ ![![a, 0], ![0, b]] (fun _ => 0) 1
        (grossmanHelpmanTruthful ![![a, 0], ![0, b]] B) (0 : Fin 2) ∧
      ∀ j ∈ univ, B j ≤ (![![a, 0], ![0, b]] : Fin 2 → Fin 2 → ℝ) j 0) ↔
    B 0 = a - b ∧ B 1 = 0 := by
  have hv : ∀ S : Finset (Fin 2), ∀ p₀ : Fin 2, (∀ q,
      bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 S q ≤
        bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 S p₀) →
      bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 S =
        bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 S p₀ :=
    fun _ _ h => bernheimWhinston_value_eq h
  have ha : 0 ≤ a := hb.trans hab
  have hall : ∀ q : Fin 2, bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 univ q ≤
      bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 univ 0 := fun q => by
    fin_cases q <;> simp [bernheimWhinstonSurplus, hab]
  have v01 : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 univ = a := by
    rw [hv _ 0 hall]
    simp [bernheimWhinstonSurplus]
  have v0 : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 {0} = a := by
    rw [hv _ 0 fun q => by fin_cases q <;> simp [bernheimWhinstonSurplus, ha]]
    simp [bernheimWhinstonSurplus]
  have v1 : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 {1} = b := by
    rw [hv _ 1 fun q => by fin_cases q <;> simp [bernheimWhinstonSurplus, hb]]
    simp [bernheimWhinstonSurplus]
  have v : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 ∅ = 0 := by
    rw [hv _ 0 fun q => by simp [bernheimWhinstonSurplus]]
    simp [bernheimWhinstonSurplus]
  have d0 : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have d1 : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
  rw [bernheimWhinston_truthful_iff]
  constructor
  · rintro ⟨-, -, hB, ht⟩
    have h0 := hB {0} (subset_univ _)
    have h1 := hB {1} (subset_univ _)
    rw [d0, sum_singleton, v01, v1] at h0
    rw [d1, sum_singleton, v01, v0] at h1
    have key : ∀ j, (∑ i ∈ {j}, B i = bernheimWhinstonValue ![![a, 0], ![0, b]]
          (fun _ : Fin 2 => 0) 1 univ - bernheimWhinstonValue ![![a, 0], ![0, b]]
          (fun _ : Fin 2 => 0) 1 (univ \ {j})) ∨ B 0 + B 1 = a := by
      intro j
      obtain ⟨S, -, hjS, hS⟩ := ht j (mem_univ j)
      have hSc : S = {j} ∨ S = univ := by
        clear hS
        revert j S
        decide
      rcases hSc with rfl | rfl
      · exact Or.inl hS
      · right
        rw [sdiff_self, v01, Fin.sum_univ_two] at hS
        simpa [v] using hS
    have k0 := key 0
    have k1 := key 1
    rw [d0, sum_singleton, v01, v1] at k0
    rw [d1, sum_singleton, v01, v0] at k1
    constructor
    · rcases k0 with h | h <;> linarith
    · rcases k1 with h | h <;> linarith
  · rintro ⟨hB0, hB1⟩
    refine ⟨fun _ _ => (Set.finite_range _).bddAbove, hall, fun S _ => ?_, fun j _ => ?_⟩
    · have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by
        revert S
        decide
      rcases hS with rfl | rfl | rfl | rfl
      · simp
      · rw [d0, sum_singleton, v01, v1, hB0]
      · rw [d1, sum_singleton, v01, v0, hB1, sub_self]
      · rw [sdiff_self, Fin.sum_univ_two, v01, hB0, hB1]
        simp only [bot_eq_empty, v]
        linarith
    · fin_cases j
      · exact ⟨{0}, subset_univ _, by simp, by
          rw [d0, sum_singleton, v01, v1, hB0]⟩
      · exact ⟨{1}, subset_univ _, by simp, by
          rw [d1, sum_singleton, v01, v0, hB1, sub_self]⟩

/-- A concrete instance with two lobbies in conflict: lobby `0` gains `3` from policy `0` and lobby
`1` gains `2` from policy `1`. Truthful schedules with `B = (1, 0)` support policy `0`; lobby `0`
contributes `2`, just enough to outbid lobby `1`, which contributes nothing. -/
theorem bernheimWhinston_twoLobby_instance :
    grossmanHelpmanEquilibrium univ ![![3, 0], ![0, 2]] (fun _ => 0) 1
        (grossmanHelpmanTruthful ![![3, 0], ![0, 2]] ![1, 0]) (0 : Fin 2) ∧
      grossmanHelpmanTruthful (![![3, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) ![1, 0] 0 0 = 2 ∧
      grossmanHelpmanTruthful (![![3, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) ![1, 0] 1 0 = 0 := by
  refine ⟨((bernheimWhinston_twoLobby_iff (a := 3) (b := 2) (by norm_num) (by norm_num)).2
    ⟨by norm_num, by norm_num⟩).1, ?_, ?_⟩ <;> norm_num [grossmanHelpmanTruthful]

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Protection for sale (Feenstra, Chapter 9, pp. 305–310)

Grossman and Helpman's (1994) model: `N` goods `i ∈ ι` with additively separable quasi-linear
utility, specific capital in each industry owned by `H_i` people, labour paid a wage of one,
population `L`, world prices `p*`, and tariff revenue returned per head. A
`ProtectionForSaleEconomy` collects the primitives.

* (9.7′) consumer surplus `S(p)` with `∂S/∂p_j = −d_j` (`equation_9_7_prime`, Roy's identity
  `medianVoter_roy`);
* (9.8) the return to the specific factor and Hotelling's lemma `π_i′ = y_i` (`equation_9_8`),
  with the first-order condition a maximum when `f` is concave (`equation_9_8_max`);
* (9.9a,b) the welfare of owners and of workers, (9.10) total welfare (`equation_9_10`);
* (9.11) and (9.12): the objective and truthful schedules from `TruthfulContributions`; with
  `W_j ≥ B_j` the objective is (9.11′) (`equation_9_11_prime`), whose closed form is
  `grossmanHelpman_objective_closedForm`;
* (9.13a–c) the partial derivatives of the welfare levels (`equation_9_13a`, `equation_9_13b`,
  `equation_9_13c`, from `protectionForSale_owners_hasDerivAt`), and (9.14) for organised and
  unorganised industries (`equation_9_14`, `equation_9_14_unorganized`) simplified to (9.14′)
  (`equation_9_14_prime`);
* (9.15) the equilibrium tariff formula (`equation_9_15`), derived from a truthful
  equilibrium (`grossmanHelpman_equation_9_15`), with a worked one-industry instance
  (`grossmanHelpman_instance`);
* the sign corollaries for `0 < λ_o < 1` (`grossmanHelpman_tariff_sign`); the free-trade claim for
  `λ_o ∈ {0, 1}` holds when every industry has owners (`grossmanHelpman_freeTrade`) and fails as
  printed otherwise (`grossmanHelpman_freeTrade_printed_false`);
* (9.16) the Goldberg–Maggi reparametrisation and its inversion (`equation_9_16`,
  `grossmanHelpman_beta_inversion`, `grossmanHelpman_beta_signs`), and the recovered values of
  `α` and `λ_o` from both reported estimates (`goldbergMaggi_recovery`,
  `gawandeBandyopadhyay_recovery`).
-/

namespace Feenstra.PoliticalEconomy

open Finset Filter Topology Set

/-- Feenstra, pp. 305–306: the primitives of the protection-for-sale economy: utilities `u i`,
per-capita demands `d i`, outputs `y i`, returns to specific factors `profit i`, owners `H i`,
population `L` and world prices `pstar i`. -/
structure ProtectionForSaleEconomy (ι : Type*) where
  u : ι → ℝ → ℝ
  d : ι → ℝ → ℝ
  y : ι → ℝ → ℝ
  profit : ι → ℝ → ℝ
  H : ι → ℝ
  L : ℝ
  pstar : ι → ℝ

variable {ι : Type*} [Fintype ι] (E : ProtectionForSaleEconomy ι)

/-- Feenstra, (9.7′), p. 305: per-capita consumer surplus `S(p) = Σ u_i(d_i(p_i)) − p·d(p)`. -/
noncomputable def protectionForSaleSurplus (p : ι → ℝ) : ℝ :=
  ∑ i, (E.u i (E.d i (p i)) - p i * E.d i (p i))

/-- Feenstra, p. 306: imports `m_i(p_i) = d_i(p_i) L − y_i(p_i)` (negative for exports). -/
noncomputable def protectionForSaleImports (i : ι) (x : ℝ) : ℝ := E.d i x * E.L - E.y i x

/-- Feenstra, p. 306: tariff revenue `T(p) = Σ (p_i − p_i*) m_i(p_i)`. -/
noncomputable def protectionForSaleRevenue (p : ι → ℝ) : ℝ :=
  ∑ i, (p i - E.pstar i) * protectionForSaleImports E i (p i)

/-- Feenstra, (9.9a), p. 306: the welfare of the owners of the specific factor in industry `i`,
`W_i = π_i(p_i) + H_i [1 + S(p)] + (H_i/L) T(p)`. -/
noncomputable def protectionForSaleOwners (i : ι) (p : ι → ℝ) : ℝ :=
  E.profit i (p i) + E.H i * (1 + protectionForSaleSurplus E p) +
    E.H i / E.L * protectionForSaleRevenue E p

/-- Feenstra, (9.9b), p. 306: the welfare of the `L − H` people owning only labour,
`W_0 = (L − H)[1 + S(p)] + [(L − H)/L] T(p)`. -/
noncomputable def protectionForSaleWorkers (p : ι → ℝ) : ℝ :=
  (E.L - ∑ i, E.H i) * (1 + protectionForSaleSurplus E p) +
    (E.L - ∑ i, E.H i) / E.L * protectionForSaleRevenue E p

/-- Feenstra, (9.10), p. 306: total welfare `W = Σ_i W_i + W_0`. -/
noncomputable def protectionForSaleWelfare (p : ι → ℝ) : ℝ :=
  ∑ i, protectionForSaleOwners E i p + protectionForSaleWorkers E p

/-- Feenstra, p. 308: `λ_o = Σ_{j ∈ J_o} H_j/L`, the share of the population owning a specific
factor in an organised industry. -/
noncomputable def grossmanHelpmanLambda (Jo : Finset ι) : ℝ := ∑ j ∈ Jo, E.H j / E.L

/-- Feenstra, p. 308: the indicator `δ_j` of an organised industry. -/
def grossmanHelpmanDelta [DecidableEq ι] (Jo : Finset ι) (j : ι) : ℝ := if j ∈ Jo then 1 else 0

/-- Feenstra, (9.11′), p. 307: the government objective after substituting truthful schedules,
`Σ_{J_o} [(1 + α) W_j − B_j] + Σ_{j ∉ J_o} α W_j + α W_0`. -/
noncomputable def grossmanHelpmanObjectivePrime [DecidableEq ι]
    (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j ∈ Jo, ((1 + α) * protectionForSaleOwners E j p - B j) +
    ∑ j ∈ Joᶜ, α * protectionForSaleOwners E j p + α * protectionForSaleWorkers E p

/-- Feenstra, (9.10), p. 306: total welfare is `W = Σ π_i(p_i) + L[1 + S(p)] + T(p)`. -/
theorem equation_9_10 (hL : E.L ≠ 0) (p : ι → ℝ) :
    protectionForSaleWelfare E p = ∑ i, E.profit i (p i) +
      E.L * (1 + protectionForSaleSurplus E p) + protectionForSaleRevenue E p := by
  simp only [protectionForSaleWelfare, protectionForSaleOwners, protectionForSaleWorkers,
    sum_add_distrib, ← sum_mul, ← sum_div]
  field_simp
  ring

/-- Feenstra, (9.11′), p. 307: where every organised lobby has `W_j(p) ≥ B_j`, the objective (9.11)
with truthful schedules (9.12) equals (9.11′). -/
theorem equation_9_11_prime [DecidableEq ι] (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) {p : ι → ℝ}
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p) :
    grossmanHelpmanObjective Jo (protectionForSaleWelfare E) α
        (grossmanHelpmanTruthful (protectionForSaleOwners E) B) p =
      grossmanHelpmanObjectivePrime E Jo α B p := by
  rw [grossmanHelpman_objective_truthful_eq Jo _ _ α B hB]
  simp only [grossmanHelpmanObjectivePrime, protectionForSaleWelfare]
  rw [← sum_add_sum_compl Jo, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

/-- The sum form of (9.11′): `Σ_{J_o} (W_j − B_j) + α W = (9.11′)`. -/
theorem grossmanHelpman_objectivePrime_eq [DecidableEq ι]
    (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) (p : ι → ℝ) :
    ∑ j ∈ Jo, (protectionForSaleOwners E j p - B j) + α * protectionForSaleWelfare E p =
      grossmanHelpmanObjectivePrime E Jo α B p := by
  simp only [grossmanHelpmanObjectivePrime, protectionForSaleWelfare]
  rw [← sum_add_sum_compl Jo, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

/-- Closed form of (9.11′): with `H_o = Σ_{J_o} H_j`, it is
`(1 + α) Σ_{J_o} π_j + α Σ_{j ∉ J_o} π_j + (H_o + αL)[1 + S] + ((H_o + αL)/L) T − Σ_{J_o} B_j`. -/
theorem grossmanHelpman_objective_closedForm [DecidableEq ι] (Jo : Finset ι) (α : ℝ) (B : ι → ℝ)
    (p : ι → ℝ) :
    grossmanHelpmanObjectivePrime E Jo α B p =
      (1 + α) * ∑ j ∈ Jo, E.profit j (p j) + α * ∑ j ∈ Joᶜ, E.profit j (p j) +
        (∑ j ∈ Jo, E.H j + α * E.L) * (1 + protectionForSaleSurplus E p) +
        (∑ j ∈ Jo, E.H j + α * E.L) / E.L * protectionForSaleRevenue E p - ∑ j ∈ Jo, B j := by
  have hsplit := sum_add_sum_compl Jo E.H
  simp only [grossmanHelpmanObjectivePrime, protectionForSaleOwners, protectionForSaleWorkers,
    mul_add, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_div]
  rw [← hsplit]
  ring

omit [Fintype ι] in
/-- A sum over `s` of `g_i` evaluated at `p` with coordinate `j` moved to `x` has derivative `g′`
in `x` if `j ∈ s` (and `0` otherwise) when `g_j` has derivative `g′` at `p_j`. -/
theorem protectionForSale_hasDerivAt_sum_update [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ → ℝ) (p : ι → ℝ)
    (j : ι) {g' : ℝ} (hg : HasDerivAt (g j) g' (p j)) :
    HasDerivAt (fun x => ∑ i ∈ s, g i (Function.update p j x i)) (if j ∈ s then g' else 0)
      (p j) := by
  split_ifs with hj
  · have e : (fun x => ∑ i ∈ s, g i (Function.update p j x i)) =
        fun x => g j x + ∑ i ∈ s.erase j, g i (p i) := by
      funext x
      rw [← add_sum_erase s _ hj, Function.update_self]
      congr 1
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [e]
    exact hg.add_const _
  · have e : (fun x => ∑ i ∈ s, g i (Function.update p j x i)) = fun _ => ∑ i ∈ s, g i (p i) := by
      funext x
      exact sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    rw [e]
    exact hasDerivAt_const _ _

/-- Feenstra, (9.7′), p. 305: by Roy's identity, `∂S/∂p_j = −d_j(p_j)`, when demand satisfies
`u_j′(d_j(p_j)) = p_j`. -/
theorem equation_9_7_prime [DecidableEq ι]
    (p : ι → ℝ) (j : ι) {d' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) :
    HasDerivAt (fun x => protectionForSaleSurplus E (Function.update p j x)) (-E.d j (p j))
      (p j) := by
  have h := protectionForSale_hasDerivAt_sum_update univ
    (fun i x => E.u i (E.d i x) - x * E.d i x) p j (medianVoter_roy hd hu)
  simpa [protectionForSaleSurplus] using h

/-- Feenstra, p. 306: `∂T/∂p_j = m_j + (p_j − p_j*) m_j′`, with `m_j′ = d_j′ L − y_j′`. -/
theorem protectionForSale_revenue_hasDerivAt [DecidableEq ι] (p : ι → ℝ) (j : ι) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p j)) (hy : HasDerivAt (E.y j) y' (p j)) :
    HasDerivAt (fun x => protectionForSaleRevenue E (Function.update p j x))
      (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')) (p j) := by
  have hm : HasDerivAt (protectionForSaleImports E j) (d' * E.L - y') (p j) :=
    (hd.mul_const E.L).sub hy
  have hg : HasDerivAt (fun x => (x - E.pstar j) * protectionForSaleImports E j x)
      (1 * protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')) (p j) :=
    ((hasDerivAt_id' (p j)).sub_const (E.pstar j)).fun_mul hm
  have h := protectionForSale_hasDerivAt_sum_update univ
    (fun i x => (x - E.pstar i) * protectionForSaleImports E i x) p j hg
  simpa [protectionForSaleRevenue] using h

/-- Feenstra, (9.13), p. 307: the derivative of the welfare (9.9a) of the owners in industry `i`
with respect to `p_j`: `[i = j] y_j − H_i d_j + (H_i/L)[m_j + (p_j − p_j*) m_j′]`, using
Hotelling's lemma `π_j′ = y_j`. -/
theorem protectionForSale_owners_hasDerivAt [DecidableEq ι] (p : ι → ℝ) (i j : ι) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p j)) (hu : HasDerivAt (E.u j) (p j) (E.d j (p j)))
    (hy : HasDerivAt (E.y j) y' (p j)) (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => protectionForSaleOwners E i (Function.update p j x))
      ((if i = j then E.y j (p j) else 0) - E.H i * E.d j (p j) +
        E.H i / E.L * (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')))
      (p j) := by
  have hS := equation_9_7_prime E p j hd hu
  have hT := protectionForSale_revenue_hasDerivAt E p j hd hy
  have hP : HasDerivAt (fun x => E.profit i (Function.update p j x i))
      (if i = j then E.y j (p j) else 0) (p j) := by
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, ↓reduceIte]
      exact hπ
    · simp only [hij, ↓reduceIte, Function.update_of_ne hij]
      exact hasDerivAt_const _ _
  have h := (hP.fun_add ((hS.const_add 1).const_mul (E.H i))).fun_add
    (hT.const_mul (E.H i / E.L))
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.13a), p. 307: `∂W_j/∂p_j = y_j − H_j d_j + (H_j/L)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_13a [DecidableEq ι]
    (p : ι → ℝ) (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => protectionForSaleOwners E j (Function.update p j x))
      (E.y j (p j) - E.H j * E.d j (p j) +
        E.H j / E.L * (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')))
      (p j) := by
  simpa using protectionForSale_owners_hasDerivAt E p j j hd hu hy hπ

/-- Feenstra, (9.13b), p. 307: for an industry `i ≠ j` (organised or not),
`∂W_i/∂p_j = −H_i d_j + (H_i/L)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_13b [DecidableEq ι] (p : ι → ℝ) {i j : ι} (hij : i ≠ j) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p j)) (hu : HasDerivAt (E.u j) (p j) (E.d j (p j)))
    (hy : HasDerivAt (E.y j) y' (p j)) (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => protectionForSaleOwners E i (Function.update p j x))
      (-E.H i * E.d j (p j) +
        E.H i / E.L * (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')))
      (p j) := by
  have h := protectionForSale_owners_hasDerivAt E p i j hd hu hy hπ
  simp only [hij, ↓reduceIte] at h
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.13c), p. 308: `∂W_0/∂p_j = −(L − H) d_j + ((L − H)/L)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_13c [DecidableEq ι]
    (p : ι → ℝ) (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j)) :
    HasDerivAt (fun x => protectionForSaleWorkers E (Function.update p j x))
      (-(E.L - ∑ i, E.H i) * E.d j (p j) + (E.L - ∑ i, E.H i) / E.L *
        (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have hS := equation_9_7_prime E p j hd hu
  have hT := protectionForSale_revenue_hasDerivAt E p j hd hy
  have h := ((hS.const_add 1).const_mul (E.L - ∑ i, E.H i)).fun_add
    (hT.const_mul ((E.L - ∑ i, E.H i) / E.L))
  exact h.congr_deriv (by ring)

/-- The derivative of the closed form of (9.11′) with respect to `p_j`. -/
theorem grossmanHelpman_objectivePrime_hasDerivAt [DecidableEq ι]
    (Jo : Finset ι) (α : ℝ) (B : ι → ℝ)
    (p : ι → ℝ) (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      ((1 + α) * (if j ∈ Jo then E.y j (p j) else 0) +
        α * (if j ∈ Joᶜ then E.y j (p j) else 0) +
        (∑ i ∈ Jo, E.H i + α * E.L) * -E.d j (p j) +
        (∑ i ∈ Jo, E.H i + α * E.L) / E.L *
          (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have hS := equation_9_7_prime E p j hd hu
  have hT := protectionForSale_revenue_hasDerivAt E p j hd hy
  have hPo := protectionForSale_hasDerivAt_sum_update Jo E.profit p j hπ
  have hPu := protectionForSale_hasDerivAt_sum_update Joᶜ E.profit p j hπ
  have h := (((((hPo.const_mul (1 + α)).fun_add (hPu.const_mul α)).fun_add
    ((hS.const_add 1).const_mul (∑ i ∈ Jo, E.H i + α * E.L))).fun_add
    (hT.const_mul ((∑ i ∈ Jo, E.H i + α * E.L) / E.L))).sub_const (∑ i ∈ Jo, B i))
  have e : (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x)) =
      fun x => (1 + α) * ∑ i ∈ Jo, E.profit i (Function.update p j x i) +
        α * ∑ i ∈ Joᶜ, E.profit i (Function.update p j x i) +
        (∑ i ∈ Jo, E.H i + α * E.L) * (1 + protectionForSaleSurplus E (Function.update p j x)) +
        (∑ i ∈ Jo, E.H i + α * E.L) / E.L * protectionForSaleRevenue E (Function.update p j x) -
        ∑ i ∈ Jo, B i :=
    funext fun x => grossmanHelpman_objective_closedForm E Jo α B _
  rw [e]
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.14), p. 308, for an organised industry `j ∈ J_o`:
`∂G/∂p_j = (1 + α) y_j − (Σ_{J_o} H_i) d_j − α L d_j + (λ_o + α)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_14 [DecidableEq ι]
    (hL : E.L ≠ 0) {Jo : Finset ι} (α : ℝ) (B : ι → ℝ) (p : ι → ℝ) {j : ι}
    (hj : j ∈ Jo) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      ((1 + α) * E.y j (p j) - (∑ i ∈ Jo, E.H i) * E.d j (p j) - α * E.L * E.d j (p j) +
        (grossmanHelpmanLambda E Jo + α) *
          (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have h := grossmanHelpman_objectivePrime_hasDerivAt E Jo α B p j hd hu hy hπ
  have hjc : j ∉ Joᶜ := by simpa using hj
  simp only [hj, hjc, ↓reduceIte] at h
  convert h using 1
  simp only [grossmanHelpmanLambda, ← sum_div]
  field_simp
  ring

/-- Feenstra, p. 308, (9.14) for an unorganised industry `j ∉ J_o`: the term `(1 + α) y_j` is
replaced by `α y_j`. -/
theorem equation_9_14_unorganized [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} (α : ℝ) (B : ι → ℝ)
    (p : ι → ℝ) {j : ι} (hj : j ∉ Jo) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      (α * E.y j (p j) - (∑ i ∈ Jo, E.H i) * E.d j (p j) - α * E.L * E.d j (p j) +
        (grossmanHelpmanLambda E Jo + α) *
          (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have h := grossmanHelpman_objectivePrime_hasDerivAt E Jo α B p j hd hu hy hπ
  have hjc : j ∈ Joᶜ := by simpa using hj
  simp only [hj, hjc, ↓reduceIte] at h
  convert h using 1
  simp only [grossmanHelpmanLambda, ← sum_div]
  field_simp
  ring

/-- Feenstra, (9.14′), p. 308: using `m_j = d_j L − y_j`,
`dG/dp_j = y_j (δ_j − λ_o) + (α + λ_o)(p_j − p_j*) m_j′`: `y_j (1 − λ_o)` for organised and
`−y_j λ_o` for unorganised industries. -/
theorem equation_9_14_prime [DecidableEq ι]
    (hL : E.L ≠ 0) (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) (p : ι → ℝ)
    (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      (E.y j (p j) * (grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) +
        (α + grossmanHelpmanLambda E Jo) * (p j - E.pstar j) * (d' * E.L - y')) (p j) := by
  have hlam : (∑ i ∈ Jo, E.H i) = grossmanHelpmanLambda E Jo * E.L := by
    simp only [grossmanHelpmanLambda, ← sum_div]
    field_simp
  by_cases hj : j ∈ Jo
  · have h := equation_9_14 E hL α B p hj hd hu hy hπ
    convert h using 1
    simp only [grossmanHelpmanDelta, hj, ↓reduceIte, protectionForSaleImports, hlam]
    ring
  · have h := equation_9_14_unorganized E hL α B p hj hd hu hy hπ
    convert h using 1
    simp only [grossmanHelpmanDelta, hj, ↓reduceIte, protectionForSaleImports, hlam]
    ring

/-- Feenstra, (9.15), p. 308: setting (9.14′) to zero, the equilibrium trade policy is
`t_j/p_j = −((δ_j − λ_o)/(α + λ_o)) (y_j/m_j) (m_j′ p_j/m_j)⁻¹`. -/
theorem equation_9_15 {y m m' p t δ lam α : ℝ} (hα : α + lam ≠ 0) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hp : p ≠ 0) :
    y * (δ - lam) + (α + lam) * t * m' = 0 ↔
      t / p = -((δ - lam) / (α + lam)) * (y / m) * (m' * p / m)⁻¹ := by
  rw [inv_div]
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    field_simp at h
    linear_combination h

/-- The tariff solving (9.14′) = 0: `t_j = −(δ_j − λ_o) y_j/((α + λ_o) m_j′)`. -/
theorem grossmanHelpman_tariff_eq {y m' t δ lam α : ℝ} (hα : α + lam ≠ 0) (hm' : m' ≠ 0) :
    y * (δ - lam) + (α + lam) * t * m' = 0 ↔ t = -(δ - lam) * y / ((α + lam) * m') := by
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

/-- Feenstra, pp. 308–309: for `0 < λ_o < 1`, `α + λ_o > 0`, output `y_j > 0` and `m_j′ < 0`, the
trade policy solving (9.14′) = 0 is positive (import tariff or export subsidy) in an organised
industry and negative (import subsidy or export tax) in an unorganised one. -/
theorem grossmanHelpman_tariff_sign {y m' lam α : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hα : 0 < α + lam) (hy : 0 < y) (hm' : m' < 0) :
    0 < -(1 - lam) * y / ((α + lam) * m') ∧ -(0 - lam) * y / ((α + lam) * m') < 0 := by
  have hden : (α + lam) * m' < 0 := mul_neg_of_pos_of_neg hα hm'
  constructor
  · exact div_pos_of_neg_of_neg (by nlinarith) hden
  · exact div_neg_of_pos_of_neg (by nlinarith) hden

/-- Feenstra, p. 309, corrected: if every industry has owners (`H_i > 0`), `Σ H_i ≤ L` and
`λ_o ∈ {0, 1}`, then `δ_j = λ_o` in every industry (no industry or every industry is organised),
so the policy solving (9.14′) = 0 is free trade, `t_j = 0`. -/
theorem grossmanHelpman_freeTrade [DecidableEq ι]
    {Jo : Finset ι} (hL : 0 < E.L) (hH : ∀ i, 0 < E.H i)
    (hHL : ∑ i, E.H i ≤ E.L)
    (hlam : grossmanHelpmanLambda E Jo = 0 ∨ grossmanHelpmanLambda E Jo = 1) (j : ι) {α : ℝ} :
    grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo = 0 ∧
      ∀ y m', -(grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) * y /
        ((α + grossmanHelpmanLambda E Jo) * m') = 0 := by
  have hdelta : grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo = 0 := by
    have hlamL : grossmanHelpmanLambda E Jo * E.L = ∑ i ∈ Jo, E.H i := by
      simp only [grossmanHelpmanLambda, ← sum_div]
      field_simp
    rcases hlam with h0 | h1
    · have hsum : ∑ i ∈ Jo, E.H i = 0 := by rw [← hlamL, h0, zero_mul]
      have hJo : Jo = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
        have := sum_pos (fun i _ => hH i) ⟨i, hi⟩
        linarith
      rw [h0]
      simp [grossmanHelpmanDelta, hJo]
    · have hsum : ∑ i ∈ Jo, E.H i = E.L := by rw [← hlamL, h1, one_mul]
      have hc : Joᶜ = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
        have hpos := sum_pos (fun i _ => hH i) ⟨i, hi⟩
        have := sum_add_sum_compl Jo E.H
        linarith
      have hj : j ∈ Jo := by
        by_contra hj
        have : j ∈ Joᶜ := by simpa using hj
        rw [hc] at this
        simp at this
      rw [h1]
      simp [grossmanHelpmanDelta, hj]
  exact ⟨hdelta, fun y m' => by rw [hdelta]; simp⟩

/-- Feenstra, p. 309: the free-trade claim for `λ_o = 1` is false as printed (without owners in
every industry): with two industries, all `L = 1` people owning capital in the organised industry
`0` (`H = (1, 0)`, so `λ_o = 1`), the unorganised industry `1` with `y_1 = 1`, `m_1′ = −1` and
`α = 1` gets the import subsidy `t_1 = −1/2 ≠ 0` from (9.14′) = 0. -/
theorem grossmanHelpman_freeTrade_printed_false :
    ¬ ∀ (H : Fin 2 → ℝ) (L : ℝ) (Jo : Finset (Fin 2)) (y m' α : ℝ), 0 < L → (∀ i, 0 ≤ H i) →
      ∑ i, H i ≤ L → 0 < α → m' < 0 → ∑ i ∈ Jo, H i / L = 1 →
        ∀ j, -((if j ∈ Jo then 1 else 0) - ∑ i ∈ Jo, H i / L) * y /
          ((α + ∑ i ∈ Jo, H i / L) * m') = 0 := by
  intro h
  have := h ![1, 0] 1 {0} 1 (-1) 1 one_pos (fun i => by fin_cases i <;> norm_num) (by simp)
    one_pos (by norm_num) (by simp) 1
  norm_num at this

/-- Feenstra, (9.16), p. 309: multiplying (9.15) by the (positive) import elasticity
`e_j = −m_j′ p_j/m_j` gives `e_j t_j/p_j = β₁ (y_j/m_j) + β₂ δ_j (y_j/m_j)` with
`β₁ = −λ_o/(α + λ_o)` and `β₂ = 1/(α + λ_o)` (Goldberg–Maggi's equation, with `β₀ = 0` and no
error term). -/
theorem equation_9_16 {y m m' p t δ lam α : ℝ} (hα : α + lam ≠ 0) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hp : p ≠ 0) (h : t / p = -((δ - lam) / (α + lam)) * (y / m) * (m' * p / m)⁻¹) :
    -(m' * p / m) * (t / p) = -lam / (α + lam) * (y / m) + 1 / (α + lam) * δ * (y / m) := by
  rw [h, inv_div]
  field_simp
  ring

/-- Feenstra, pp. 309–310: inverting the Goldberg–Maggi coefficients: from `β₁ = −λ_o/(α + λ_o)`
and `β₂ = 1/(α + λ_o)` one recovers `λ_o = −β₁/β₂` and `α = 1/β₂ + β₁/β₂`. -/
theorem grossmanHelpman_beta_inversion {lam α : ℝ} (hα : α + lam ≠ 0) :
    lam = -(-lam / (α + lam)) / (1 / (α + lam)) ∧
      α = 1 / (1 / (α + lam)) + (-lam / (α + lam)) / (1 / (α + lam)) := by
  constructor
  · field_simp
  · field_simp
    ring

/-- Feenstra, p. 309: for `0 < λ_o < 1` and `α + λ_o > 0`, `β₁ < 0 < β₂` and
`β₁ + β₂ = (1 − λ_o)/(α + λ_o) > 0`. -/
theorem grossmanHelpman_beta_signs {lam α : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hα : 0 < α + lam) :
    -lam / (α + lam) < 0 ∧ 0 < 1 / (α + lam) ∧
      -lam / (α + lam) + 1 / (α + lam) = (1 - lam) / (α + lam) ∧
      0 < -lam / (α + lam) + 1 / (α + lam) := by
  refine ⟨div_neg_of_neg_of_pos (by linarith) hα, by positivity, by ring, ?_⟩
  rw [← add_div]
  exact div_pos (by linarith) hα

/-- Feenstra, p. 310: Goldberg and Maggi's estimates `β₁ = −0.0093`, `β₂ = 0.0106` give
`λ_o = −β₁/β₂ ≈ 0.877` and `α = 1/β₂ + β₁/β₂ ≈ 93.5`, as the book's `α ≈ 93`, `λ_o ≈ 0.88`. -/
theorem goldbergMaggi_recovery :
    (0.87 : ℝ) < -(-0.0093) / 0.0106 ∧ -(-0.0093) / 0.0106 < (0.88 : ℝ) ∧
      (93 : ℝ) < 1 / 0.0106 + (-0.0093) / 0.0106 ∧ 1 / 0.0106 + (-0.0093) / 0.0106 < (94 : ℝ) := by
  norm_num

/-- Feenstra, p. 310: Gawande and Bandyopadhyay's estimates `β₁ = −0.000309`, `β₂ = 0.000315`
give `λ_o ≈ 0.981` and `α ≈ 3173.6`; the book's `λ_o ≈ 0.98` agrees, while its `α = 3,175` is a
rounding slip (the value lies strictly between 3173 and 3174). -/
theorem gawandeBandyopadhyay_recovery :
    (0.98 : ℝ) < -(-0.000309) / 0.000315 ∧ -(-0.000309) / 0.000315 < (0.99 : ℝ) ∧
      (3173 : ℝ) < 1 / 0.000315 + (-0.000309) / 0.000315 ∧
      1 / 0.000315 + (-0.000309) / 0.000315 < (3174 : ℝ) := by
  norm_num

/-- Feenstra, (9.8), p. 305 (Hotelling's lemma, the envelope argument): let `L(p)` be labour demand
in a specific-factor industry, differentiable, with the first-order condition `p f′(L(p)) = 1`.
Then the return to the specific factor `π(p) = p f(L(p)) − L(p)` has `π′(p) = y(p) = f(L(p))`. -/
theorem equation_9_8 {f Lsel : ℝ → ℝ} {f' L' p : ℝ} (hf : HasDerivAt f f' (Lsel p))
    (hL : HasDerivAt Lsel L' p) (hfoc : p * f' = 1) :
    HasDerivAt (fun q => q * f (Lsel q) - Lsel q) (f (Lsel p)) p := by
  have h := ((hasDerivAt_id' p).fun_mul (hf.comp p hL)).fun_sub hL
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  linear_combination L' * hfoc

/-- Feenstra, (9.8), p. 305: with `f` concave and `p ≥ 0`, labour `ℓ₀` satisfying the first-order
condition `p f′(ℓ₀) = 1` maximises `p f(ℓ) − ℓ`, so `π(p)` in (9.8) is attained at `ℓ₀`. -/
theorem equation_9_8_max {f : ℝ → ℝ} {f' p ℓ₀ : ℝ} (hconc : ConcaveOn ℝ univ f) (hp : 0 ≤ p)
    (hf : HasDerivAt f f' ℓ₀) (hfoc : p * f' = 1) (ℓ : ℝ) :
    p * f ℓ - ℓ ≤ p * f ℓ₀ - ℓ₀ := by
  have hg : ConcaveOn ℝ univ (fun x => p * f x - x) := by
    have h := (hconc.smul hp).sub (convexOn_id convex_univ)
    convert h using 1
    funext x
    simp [smul_eq_mul]
  have hd : HasDerivAt (fun x => p * f x - x) 0 ℓ₀ :=
    ((hf.const_mul p).sub (hasDerivAt_id' ℓ₀)).congr_deriv (by linarith)
  rcases lt_trichotomy ℓ ℓ₀ with h | h | h
  · have hs := hg.le_slope_of_hasDerivAt (mem_univ ℓ) (mem_univ ℓ₀) h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    linarith
  · rw [h]
  · have hs := hg.slope_le_of_hasDerivAt (mem_univ ℓ₀) (mem_univ ℓ) h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
    linarith

/-- Feenstra, (9.15), p. 308, derived from the equilibrium of the lobbying game: in a truthful
equilibrium `p₀` with `W_j(p₀) ≥ B_j` for the organised lobbies, `p₀` maximises (9.11′), so the
first-order condition (9.14′) holds in every industry `j` and the trade policy satisfies
`t_j/p_j = −((δ_j − λ_o)/(α + λ_o)) (y_j/m_j) (m_j′ p_j/m_j)⁻¹`. -/
theorem grossmanHelpman_equation_9_15 [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {B : ι → ℝ} {p₀ : ι → ℝ}
    (heq : grossmanHelpmanEquilibrium Jo (protectionForSaleOwners E) (protectionForSaleWelfare E)
      α (grossmanHelpmanTruthful (protectionForSaleOwners E) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p₀ j)) (hu : HasDerivAt (E.u j) (p₀ j) (E.d j (p₀ j)))
    (hy : HasDerivAt (E.y j) y' (p₀ j)) (hπ : HasDerivAt (E.profit j) (E.y j (p₀ j)) (p₀ j))
    (hα : α + grossmanHelpmanLambda E Jo ≠ 0) (hm : protectionForSaleImports E j (p₀ j) ≠ 0)
    (hm' : d' * E.L - y' ≠ 0) (hp : p₀ j ≠ 0) :
    (p₀ j - E.pstar j) / p₀ j =
      -((grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) /
        (α + grossmanHelpmanLambda E Jo)) *
        (E.y j (p₀ j) / protectionForSaleImports E j (p₀ j)) *
        ((d' * E.L - y') * p₀ j / protectionForSaleImports E j (p₀ j))⁻¹ := by
  have hmax : ∀ q, grossmanHelpmanObjectivePrime E Jo α B q ≤
      grossmanHelpmanObjectivePrime E Jo α B p₀ := fun q => by
    rw [← grossmanHelpman_objectivePrime_eq, ← grossmanHelpman_objectivePrime_eq]
    exact grossmanHelpman_truthful_maximizes heq hB q
  have hloc : IsLocalMax (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p₀ j x))
      (p₀ j) := Eventually.of_forall fun x => by
    simpa [Function.update_eq_self] using hmax (Function.update p₀ j x)
  have h0 := hloc.hasDerivAt_eq_zero (equation_9_14_prime E hL Jo α B p₀ j hd hu hy hπ)
  exact (equation_9_15 hα hm hm' hp).1 (by linear_combination h0)

/-- A one-industry protection-for-sale economy: `u(c) = 4c − c²/2` (so `d(p) = 4 − p`),
`π(p) = p²/2` (so `y(p) = p`), half of the population `L = 1` owns the specific factor, and the
world price is `p* = 1`. -/
noncomputable def grossmanHelpmanExampleEconomy : ProtectionForSaleEconomy (Fin 1) where
  u := fun _ c => 4 * c - c ^ 2 / 2
  d := fun _ x => 4 - x
  y := fun _ x => x
  profit := fun _ x => x ^ 2 / 2
  H := fun _ => 1 / 2
  L := 1
  pstar := fun _ => 1

/-- Total welfare in the example economy: `W(p) = p²/2 + 1 + (4 − p)²/2 + (p − 1)(4 − 2p)`. -/
theorem grossmanHelpmanExample_welfare (q : Fin 1 → ℝ) :
    protectionForSaleWelfare grossmanHelpmanExampleEconomy q =
      q 0 ^ 2 / 2 + 1 + (4 - q 0) ^ 2 / 2 + (q 0 - 1) * (4 - 2 * q 0) := by
  simp only [protectionForSaleWelfare, protectionForSaleOwners, protectionForSaleWorkers,
    protectionForSaleSurplus, protectionForSaleRevenue, protectionForSaleImports,
    grossmanHelpmanExampleEconomy, Fin.sum_univ_one]
  ring

/-- The organised owners' welfare in the example economy. -/
theorem grossmanHelpmanExample_owners (q : Fin 1 → ℝ) :
    protectionForSaleOwners grossmanHelpmanExampleEconomy 0 q =
      q 0 ^ 2 / 2 + 1 / 2 * (1 + (4 - q 0) ^ 2 / 2) + 1 / 2 * ((q 0 - 1) * (4 - 2 * q 0)) := by
  simp only [protectionForSaleOwners, protectionForSaleSurplus, protectionForSaleRevenue,
    protectionForSaleImports, grossmanHelpmanExampleEconomy, Fin.sum_univ_one]
  ring

/-- Non-vacuity of the chain from the truthful equilibrium to (9.15): in the example
economy with the industry organised and `α = 1`, the truthful schedule and the price `p₀ = 6/5`
form an equilibrium (by `bernheimWhinston_singleLobby`: `p₀` maximises `W_0 + W` and free trade
`p = 1` maximises `W`), and `grossmanHelpman_equation_9_15` applies: with `λ_o = 1/2`, `y = 6/5`,
`m = 8/5` and `m′ = −2`, the tariff is `t/p = 1/6`. -/
theorem grossmanHelpman_instance :
    ∃ B : Fin 1 → ℝ,
      grossmanHelpmanEquilibrium {0} (protectionForSaleOwners grossmanHelpmanExampleEconomy)
        (protectionForSaleWelfare grossmanHelpmanExampleEconomy) 1
        (grossmanHelpmanTruthful (protectionForSaleOwners grossmanHelpmanExampleEconomy) B)
        (fun _ => 6 / 5) ∧
      (6 / 5 - grossmanHelpmanExampleEconomy.pstar 0) / (6 / 5) =
        -((grossmanHelpmanDelta {0} 0 - grossmanHelpmanLambda grossmanHelpmanExampleEconomy {0}) /
          (1 + grossmanHelpmanLambda grossmanHelpmanExampleEconomy {0})) *
          (grossmanHelpmanExampleEconomy.y 0 (6 / 5) /
            protectionForSaleImports grossmanHelpmanExampleEconomy 0 (6 / 5)) *
          ((-1 * grossmanHelpmanExampleEconomy.L - 1) * (6 / 5) /
            protectionForSaleImports grossmanHelpmanExampleEconomy 0 (6 / 5))⁻¹ ∧
      (6 / 5 - grossmanHelpmanExampleEconomy.pstar 0) / (6 / 5) = (1 / 6 : ℝ) := by
  obtain ⟨heq, hB⟩ := bernheimWhinston_singleLobby (P := Fin 1 → ℝ) (0 : Fin 1)
    (Wl := protectionForSaleOwners grossmanHelpmanExampleEconomy)
    (W := protectionForSaleWelfare grossmanHelpmanExampleEconomy) zero_le_one
    (p₀ := fun _ => 6 / 5) (pf := fun _ => 1)
    (fun q => by
      rw [grossmanHelpmanExample_owners, grossmanHelpmanExample_owners,
        grossmanHelpmanExample_welfare, grossmanHelpmanExample_welfare]
      nlinarith [sq_nonneg (q 0 - 6 / 5)])
    (fun q => by
      rw [grossmanHelpmanExample_welfare, grossmanHelpmanExample_welfare]
      nlinarith [sq_nonneg (q 0 - 1)])
  have hE : grossmanHelpmanExampleEconomy.L ≠ 0 := by
    simp [grossmanHelpmanExampleEconomy]
  have hlam : grossmanHelpmanLambda grossmanHelpmanExampleEconomy {0} = 1 / 2 := by
    simp [grossmanHelpmanLambda, grossmanHelpmanExampleEconomy]
  refine ⟨_, heq, grossmanHelpman_equation_9_15 grossmanHelpmanExampleEconomy hE heq hB 0
    (d' := -1) (y' := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · simpa [grossmanHelpmanExampleEconomy] using (hasDerivAt_id' (6 / 5 : ℝ)).const_sub 4
  · have h := ((hasDerivAt_id' (4 - 6 / 5 : ℝ)).const_mul 4).sub
      ((hasDerivAt_pow 2 (4 - 6 / 5 : ℝ)).div_const 2)
    simp only [grossmanHelpmanExampleEconomy]
    exact h.congr_deriv (by norm_num)
  · simpa [grossmanHelpmanExampleEconomy] using hasDerivAt_id' (6 / 5 : ℝ)
  · have h := (hasDerivAt_pow 2 (6 / 5 : ℝ)).div_const 2
    simp only [grossmanHelpmanExampleEconomy]
    exact h.congr_deriv (by norm_num)
  · rw [hlam]; norm_num
  · simp [protectionForSaleImports, grossmanHelpmanExampleEconomy]; norm_num
  · simp [grossmanHelpmanExampleEconomy]; norm_num
  · norm_num
  · simp [grossmanHelpmanExampleEconomy]; norm_num

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Protection for sale without the Bernheim–Whinston hypothesis (Feenstra, Chapter 9, pp. 306–308)

`grossmanHelpman_equation_9_15` takes a truthful equilibrium as given. Here its existence is proved
from the results of `BernheimWhinston`.

* Over all price vectors `p ∈ ℝ^N`: `protectionForSale_equilibrium_iff` says that a truthful
  equilibrium exists exactly when every partial objective `Σ_S W_j + α W`, `S ⊆ J_o`, is bounded
  above and (9.11′) attains its maximum; `grossmanHelpman_equation_9_15_of_max` then gives truthful
  schedules supporting any maximiser `p₀` of (9.11′), and the tariff formula (9.15) there.
* Over a box of prices `a ≤ p ≤ b`: a truthful equilibrium exists whenever the primitives are
  continuous (`protectionForSale_box_exists`); the first-order condition and (9.15) hold in every
  industry whose equilibrium price is interior (`grossmanHelpman_box_foc`,
  `grossmanHelpman_box_equation_9_15`); if (9.14′) is positive at the lower and negative at the
  upper ends of the box, all equilibrium prices are interior, so an equilibrium satisfying (9.15) in
  every industry exists (`grossmanHelpman_equation_9_15_exists`).
* `grossmanHelpmanTwoLobbyEconomy` has two organised industries with opposed interests
  (`grossmanHelpmanTwoLobby_conflict`). Its only truthful equilibrium policy over `ℝ²` is
  `p = (6/5, 6/5)` (`grossmanHelpmanTwoLobby_policy_iff`), with `t/p = 1/6` as (9.15) says
  (`grossmanHelpmanTwoLobby_instance`); it also satisfies the hypotheses of the theorem for a box
  (`grossmanHelpmanTwoLobby_box_instance`).
-/

namespace Feenstra.PoliticalEconomy

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] (E : ProtectionForSaleEconomy ι)

/-- The joint surplus `α W + Σ_S W_j` is the objective (9.11′) with lobbies `S` and `B = 0`. -/
theorem protectionForSale_surplus_eq [DecidableEq ι] (S : Finset ι) (α : ℝ) (p : ι → ℝ) :
    bernheimWhinstonSurplus (protectionForSaleOwners E) (protectionForSaleWelfare E) α S p =
      grossmanHelpmanObjectivePrime E S α (fun _ => 0) p := by
  rw [← grossmanHelpman_objectivePrime_eq]
  simp only [bernheimWhinstonSurplus, sub_zero]
  ring

/-- Feenstra, p. 307, over all price vectors: the protection-for-sale game has a truthful
equilibrium if and only if, for every `S ⊆ J_o`, the objective (9.11′) with lobbies `S` is bounded
above, and (9.11′) with all lobbies `J_o` attains its maximum. -/
theorem protectionForSale_equilibrium_iff [DecidableEq ι] {Jo : Finset ι} {α : ℝ} :
    bernheimWhinstonTruthfulEquilibrium Jo (protectionForSaleOwners E)
        (protectionForSaleWelfare E) α ↔
      (∀ S ⊆ Jo, BddAbove (Set.range (grossmanHelpmanObjectivePrime E S α fun _ => 0))) ∧
        ∃ p₀, ∀ q, grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) q ≤
          grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) p₀ := by
  have h : ∀ S, bernheimWhinstonSurplus (protectionForSaleOwners E)
      (protectionForSaleWelfare E) α S = grossmanHelpmanObjectivePrime E S α fun _ => 0 :=
    fun S => funext (protectionForSale_surplus_eq E S α)
  rw [bernheimWhinston_equilibrium_iff]
  simp only [h]

/-- Feenstra, (9.15), p. 308, without the Bernheim–Whinston hypothesis, over all price vectors: let
the objective (9.11′) be bounded above for every set `S ⊆ J_o` of lobbies and let `p₀` maximise it
for `J_o`. Then there are truthful schedules that form an equilibrium with `p₀`, in the region
`B_j ≤ W_j(p₀)`, and in every industry where demand and supply are differentiable at `p₀` the trade
policy satisfies (9.15). -/
theorem grossmanHelpman_equation_9_15_of_max [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {p₀ : ι → ℝ}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (grossmanHelpmanObjectivePrime E S α fun _ => 0)))
    (hp₀ : ∀ q, grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) q ≤
      grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) p₀)
    (hα : α + grossmanHelpmanLambda E Jo ≠ 0) :
    ∃ B : ι → ℝ,
      grossmanHelpmanEquilibrium Jo (protectionForSaleOwners E) (protectionForSaleWelfare E) α
        (grossmanHelpmanTruthful (protectionForSaleOwners E) B) p₀ ∧
      (∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) ∧
      ∀ (j : ι) (d' y' : ℝ), HasDerivAt (E.d j) d' (p₀ j) →
        HasDerivAt (E.u j) (p₀ j) (E.d j (p₀ j)) → HasDerivAt (E.y j) y' (p₀ j) →
        HasDerivAt (E.profit j) (E.y j (p₀ j)) (p₀ j) →
        protectionForSaleImports E j (p₀ j) ≠ 0 → d' * E.L - y' ≠ 0 → p₀ j ≠ 0 →
        (p₀ j - E.pstar j) / p₀ j =
          -((grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) /
            (α + grossmanHelpmanLambda E Jo)) *
            (E.y j (p₀ j) / protectionForSaleImports E j (p₀ j)) *
            ((d' * E.L - y') * p₀ j / protectionForSaleImports E j (p₀ j))⁻¹ := by
  have h : ∀ S, bernheimWhinstonSurplus (protectionForSaleOwners E)
      (protectionForSaleWelfare E) α S = grossmanHelpmanObjectivePrime E S α fun _ => 0 :=
    fun S => funext (protectionForSale_surplus_eq E S α)
  obtain ⟨B, heq, hB⟩ := bernheimWhinston_exists_of_max (Jo := Jo)
    (Wl := protectionForSaleOwners E) (W := protectionForSaleWelfare E) (α := α) (p₀ := p₀)
    (by simpa only [h] using hb) (by simpa only [h] using hp₀)
  exact ⟨B, heq, hB, fun j d' y' hd hu hy hπ hm hm' hp =>
    grossmanHelpman_equation_9_15 E hL heq hB j hd hu hy hπ hα hm hm' hp⟩

/-- Feenstra, p. 307, with prices restricted to a box `a ≤ p ≤ b`: if demand, supply, the returns to
specific factors and the utilities `u_i(d_i(·))` are continuous there, the protection-for-sale game
has a truthful equilibrium, for any set of lobbies and any `α`. -/
theorem protectionForSale_box_exists [DecidableEq ι] (Jo : Finset ι) (α : ℝ) {a b : ι → ℝ}
    (hab : a ≤ b) (hd : ∀ i, ContinuousOn (E.d i) (Set.Icc (a i) (b i)))
    (hud : ∀ i, ContinuousOn (fun x => E.u i (E.d i x)) (Set.Icc (a i) (b i)))
    (hy : ∀ i, ContinuousOn (E.y i) (Set.Icc (a i) (b i)))
    (hπ : ∀ i, ContinuousOn (E.profit i) (Set.Icc (a i) (b i))) :
    bernheimWhinstonTruthfulEquilibrium Jo
      (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α := by
  have hi : ∀ i, ContinuousOn (fun p : ι → ℝ => p i) (Set.Icc a b) :=
    fun i => (continuous_apply i).continuousOn
  have hm : ∀ i, Set.MapsTo (fun p : ι → ℝ => p i) (Set.Icc a b) (Set.Icc (a i) (b i)) :=
    fun i p hp => ⟨hp.1 i, hp.2 i⟩
  have hS : ContinuousOn (protectionForSaleSurplus E) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ =>
      ((hud i).comp (hi i) (hm i)).sub ((hi i).mul ((hd i).comp (hi i) (hm i)))
  have hT : ContinuousOn (protectionForSaleRevenue E) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ => ((hi i).sub continuousOn_const).mul
      ((((hd i).comp (hi i) (hm i)).mul continuousOn_const).sub ((hy i).comp (hi i) (hm i)))
  have hW : ∀ i, ContinuousOn (protectionForSaleOwners E i) (Set.Icc a b) := fun i =>
    (((hπ i).comp (hi i) (hm i)).add
      (continuousOn_const.mul (continuousOn_const.add hS))).add (continuousOn_const.mul hT)
  have hW0 : ContinuousOn (protectionForSaleWorkers E) (Set.Icc a b) :=
    (continuousOn_const.mul (continuousOn_const.add hS)).add (continuousOn_const.mul hT)
  exact bernheimWhinston_compactOn isCompact_Icc (Set.nonempty_Icc.2 hab) α (fun j _ => hW j)
    ((continuousOn_finsetSum _ fun i _ => hW i).add hW0)

/-- At the left end of an interval where `f` has its maximum, the derivative is nonpositive. -/
theorem protectionForSale_deriv_nonpos {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f f' a) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ f a) : f' ≤ 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono a fun x (hx : x ∈ Set.Ioi a) => ne_of_gt hx)
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax x ⟨hx.1.le, hx.2.le⟩])
    (by linarith [hx.1])

/-- At the right end of an interval where `f` has its maximum, the derivative is nonnegative. -/
theorem protectionForSale_deriv_nonneg {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f f' b) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ f b) : 0 ≤ f' := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono b fun x (hx : x ∈ Set.Iio b) => ne_of_lt hx)
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax x ⟨hx.1.le, hx.2.le⟩]) (by linarith [hx.2])

/-- In a truthful equilibrium of the game with prices in the box `a ≤ p ≤ b`, the price of each
good `j` maximises (9.11′) over `[a_j, b_j]`, the other prices given. -/
theorem grossmanHelpman_box_max [DecidableEq ι] {Jo : Finset ι} {α : ℝ} {a b : ι → ℝ}
    {B : ι → ℝ} {p₀ : Set.Icc a b}
    (heq : grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
      (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι) :
    ∀ x ∈ Set.Icc (a j) (b j),
      grossmanHelpmanObjectivePrime E Jo α B (Function.update (p₀ : ι → ℝ) j x) ≤
        grossmanHelpmanObjectivePrime E Jo α B
          (Function.update (p₀ : ι → ℝ) j ((p₀ : ι → ℝ) j)) := by
  intro x hx
  have hmem : Function.update (p₀ : ι → ℝ) j x ∈ Set.Icc a b := by
    constructor <;> intro i <;> by_cases hij : i = j
    · subst hij
      simpa using hx.1
    · simpa [Function.update_of_ne hij] using p₀.2.1 i
    · subst hij
      simpa using hx.2
    · simpa [Function.update_of_ne hij] using p₀.2.2 i
  rw [Function.update_eq_self, ← grossmanHelpman_objectivePrime_eq,
    ← grossmanHelpman_objectivePrime_eq]
  exact grossmanHelpman_truthful_maximizes heq hB ⟨_, hmem⟩

/-- Feenstra, (9.14′) = 0, p. 308, for prices in the box `a ≤ p ≤ b`: in every truthful equilibrium,
an industry `j` whose price is interior satisfies
`y_j (δ_j − λ_o) + (α + λ_o)(p_j − p_j*) m_j′ = 0`. -/
theorem grossmanHelpman_box_foc [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {a b : ι → ℝ} {B : ι → ℝ} {p₀ : Set.Icc a b}
    (heq : grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
      (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι)
    (hlow : a j < (p₀ : ι → ℝ) j) (hhigh : (p₀ : ι → ℝ) j < b j) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' ((p₀ : ι → ℝ) j))
    (hu : HasDerivAt (E.u j) ((p₀ : ι → ℝ) j) (E.d j ((p₀ : ι → ℝ) j)))
    (hy : HasDerivAt (E.y j) y' ((p₀ : ι → ℝ) j))
    (hπ : HasDerivAt (E.profit j) (E.y j ((p₀ : ι → ℝ) j)) ((p₀ : ι → ℝ) j)) :
    E.y j ((p₀ : ι → ℝ) j) * (grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) +
      (α + grossmanHelpmanLambda E Jo) * ((p₀ : ι → ℝ) j - E.pstar j) * (d' * E.L - y') = 0 := by
  have hmax := grossmanHelpman_box_max E heq hB j
  have hloc : IsLocalMax
      (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update (p₀ : ι → ℝ) j x))
      ((p₀ : ι → ℝ) j) := by
    filter_upwards [Icc_mem_nhds hlow hhigh] with x hx using hmax x hx
  exact hloc.hasDerivAt_eq_zero (equation_9_14_prime E hL Jo α B _ j hd hu hy hπ)

/-- Feenstra, (9.15), p. 308, for prices in the box `a ≤ p ≤ b`: in every truthful equilibrium, an
industry `j` whose price is interior satisfies (9.15). -/
theorem grossmanHelpman_box_equation_9_15 [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {a b : ι → ℝ} {B : ι → ℝ} {p₀ : Set.Icc a b}
    (heq : grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
      (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι)
    (hlow : a j < (p₀ : ι → ℝ) j) (hhigh : (p₀ : ι → ℝ) j < b j) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' ((p₀ : ι → ℝ) j))
    (hu : HasDerivAt (E.u j) ((p₀ : ι → ℝ) j) (E.d j ((p₀ : ι → ℝ) j)))
    (hy : HasDerivAt (E.y j) y' ((p₀ : ι → ℝ) j))
    (hπ : HasDerivAt (E.profit j) (E.y j ((p₀ : ι → ℝ) j)) ((p₀ : ι → ℝ) j))
    (hα : α + grossmanHelpmanLambda E Jo ≠ 0)
    (hm : protectionForSaleImports E j ((p₀ : ι → ℝ) j) ≠ 0)
    (hm' : d' * E.L - y' ≠ 0) (hp : (p₀ : ι → ℝ) j ≠ 0) :
    ((p₀ : ι → ℝ) j - E.pstar j) / (p₀ : ι → ℝ) j =
      -((grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) /
        (α + grossmanHelpmanLambda E Jo)) *
        (E.y j ((p₀ : ι → ℝ) j) / protectionForSaleImports E j ((p₀ : ι → ℝ) j)) *
        ((d' * E.L - y') * (p₀ : ι → ℝ) j /
          protectionForSaleImports E j ((p₀ : ι → ℝ) j))⁻¹ :=
  (equation_9_15 hα hm hm' hp).1
    (grossmanHelpman_box_foc E hL heq hB j hlow hhigh hd hu hy hπ)

/-- Feenstra, (9.15), p. 308, without the Bernheim–Whinston hypothesis. Let prices lie in the box
`0 < a ≤ p ≤ b`, let demand (`u_i′(d_i(p)) = p`), supply and returns (`π_i′ = y_i`) be
differentiable on it with `m_i′ < 0`, and let (9.14′) be positive at the lower end and negative at
the upper end in every industry. For any set of lobbies with `α + λ_o > 0` a truthful equilibrium
exists, in the region `B_j ≤ W_j(p₀)`; every equilibrium price is interior, the trade policy is
`t_i = −(δ_i − λ_o) y_i/((α + λ_o) m_i′)`, and (9.15) holds in every industry with trade. -/
theorem grossmanHelpman_equation_9_15_exists [DecidableEq ι] (hL : E.L ≠ 0) (Jo : Finset ι) {α : ℝ}
    (hα : 0 < α + grossmanHelpmanLambda E Jo) {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i < b i) {d' y' : ι → ℝ → ℝ}
    (hd : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.d i) (d' i x) x)
    (hu : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.u i) x (E.d i x))
    (hy : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.y i) (y' i x) x)
    (hπ : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.profit i) (E.y i x) x)
    (hm' : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), d' i x * E.L - y' i x < 0)
    (hlow : ∀ i, 0 < E.y i (a i) * (grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) +
      (α + grossmanHelpmanLambda E Jo) * (a i - E.pstar i) * (d' i (a i) * E.L - y' i (a i)))
    (hhigh : ∀ i, E.y i (b i) * (grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) +
      (α + grossmanHelpmanLambda E Jo) * (b i - E.pstar i) *
        (d' i (b i) * E.L - y' i (b i)) < 0) :
    ∃ (B : ι → ℝ) (p₀ : Set.Icc a b),
      grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
        (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
        (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B)
        p₀ ∧
      (∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) ∧
      ∀ i, a i < (p₀ : ι → ℝ) i ∧ (p₀ : ι → ℝ) i < b i ∧
        (p₀ : ι → ℝ) i - E.pstar i =
          -(grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) * E.y i ((p₀ : ι → ℝ) i) /
            ((α + grossmanHelpmanLambda E Jo) *
              (d' i ((p₀ : ι → ℝ) i) * E.L - y' i ((p₀ : ι → ℝ) i))) ∧
        (protectionForSaleImports E i ((p₀ : ι → ℝ) i) ≠ 0 →
          ((p₀ : ι → ℝ) i - E.pstar i) / (p₀ : ι → ℝ) i =
            -((grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) /
              (α + grossmanHelpmanLambda E Jo)) *
              (E.y i ((p₀ : ι → ℝ) i) / protectionForSaleImports E i ((p₀ : ι → ℝ) i)) *
              ((d' i ((p₀ : ι → ℝ) i) * E.L - y' i ((p₀ : ι → ℝ) i)) * (p₀ : ι → ℝ) i /
                protectionForSaleImports E i ((p₀ : ι → ℝ) i))⁻¹) := by
  obtain ⟨B, p₀, heq, hB⟩ := protectionForSale_box_exists E Jo α (fun i => (hab i).le)
    (fun i x hx => (hd i x hx).continuousAt.continuousWithinAt)
    (fun i x hx => ((hu i x hx).comp x (hd i x hx)).continuousAt.continuousWithinAt)
    (fun i x hx => (hy i x hx).continuousAt.continuousWithinAt)
    (fun i x hx => (hπ i x hx).continuousAt.continuousWithinAt)
  refine ⟨B, p₀, heq, hB, fun i => ?_⟩
  have hmem : (p₀ : ι → ℝ) i ∈ Set.Icc (a i) (b i) := ⟨p₀.2.1 i, p₀.2.2 i⟩
  have hmax := grossmanHelpman_box_max E heq hB i
  have hder := equation_9_14_prime E hL Jo α B (p₀ : ι → ℝ) i (hd i _ hmem) (hu i _ hmem)
    (hy i _ hmem) (hπ i _ hmem)
  have hl : a i < (p₀ : ι → ℝ) i := by
    refine lt_of_le_of_ne hmem.1 fun h => ?_
    rw [← h] at hder hmax
    exact absurd (protectionForSale_deriv_nonpos (hab i) hder hmax) (not_le.2 (hlow i))
  have hh : (p₀ : ι → ℝ) i < b i := by
    refine lt_of_le_of_ne hmem.2 fun h => ?_
    rw [h] at hder hmax
    exact absurd (protectionForSale_deriv_nonneg (hab i) hder hmax) (not_le.2 (hhigh i))
  have hfoc := grossmanHelpman_box_foc E hL heq hB i hl hh (hd i _ hmem) (hu i _ hmem)
    (hy i _ hmem) (hπ i _ hmem)
  exact ⟨hl, hh, (grossmanHelpman_tariff_eq hα.ne' (hm' i _ hmem).ne).1 hfoc, fun hm =>
    (equation_9_15 hα.ne' hm (hm' i _ hmem).ne ((ha i).trans hl).ne').1 hfoc⟩

/-- A protection-for-sale economy with two identical industries, both to be organised:
`u(c) = 4c − c²/2` (so `d(p) = 4 − p`), `π(p) = p²/2` (so `y(p) = p`), a quarter of the population
`L = 1` owning each specific factor, and world prices `p* = 1`. -/
noncomputable def grossmanHelpmanTwoLobbyEconomy : ProtectionForSaleEconomy (Fin 2) where
  u := fun _ c => 4 * c - c ^ 2 / 2
  d := fun _ x => 4 - x
  y := fun _ x => x
  profit := fun _ x => x ^ 2 / 2
  H := fun _ => 1 / 4
  L := 1
  pstar := fun _ => 1

/-- Total welfare in the two-lobby economy. -/
theorem grossmanHelpmanTwoLobby_welfare (q : Fin 2 → ℝ) :
    protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy q =
      q 0 ^ 2 / 2 + q 1 ^ 2 / 2 + 1 + ((4 - q 0) ^ 2 / 2 + (4 - q 1) ^ 2 / 2) +
        ((q 0 - 1) * (4 - 2 * q 0) + (q 1 - 1) * (4 - 2 * q 1)) := by
  simp only [protectionForSaleWelfare, protectionForSaleOwners, protectionForSaleWorkers,
    protectionForSaleSurplus, protectionForSaleRevenue, protectionForSaleImports,
    grossmanHelpmanTwoLobbyEconomy, Fin.sum_univ_two]
  ring

/-- The welfare of the owners in industry `j` of the two-lobby economy. -/
theorem grossmanHelpmanTwoLobby_owners (j : Fin 2) (q : Fin 2 → ℝ) :
    protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j q =
      q j ^ 2 / 2 + 1 / 4 * (1 + ((4 - q 0) ^ 2 / 2 + (4 - q 1) ^ 2 / 2)) +
        1 / 4 * ((q 0 - 1) * (4 - 2 * q 0) + (q 1 - 1) * (4 - 2 * q 1)) := by
  simp only [protectionForSaleOwners, protectionForSaleSurplus, protectionForSaleRevenue,
    protectionForSaleImports, grossmanHelpmanTwoLobbyEconomy, Fin.sum_univ_two]
  ring

/-- The two lobbies have opposed interests: from the world price up, a higher price for good `j`
raises the welfare of the owners in industry `j` and lowers that of the owners in the other. -/
theorem grossmanHelpmanTwoLobby_conflict {i j : Fin 2} (hij : i ≠ j) (q : Fin 2 → ℝ) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx' : x < x') :
    protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j (Function.update q j x) <
        protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j (Function.update q j x') ∧
      protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy i (Function.update q j x') <
        protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy i (Function.update q j x) := by
  simp only [grossmanHelpmanTwoLobby_owners]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> constructor <;> nlinarith

/-- In the two-lobby economy with `α = 1`, every partial surplus `W + Σ_S W_j` is bounded above
over `ℝ²`. -/
theorem grossmanHelpmanTwoLobby_bddAbove (S : Finset (Fin 2)) :
    BddAbove (Set.range (bernheimWhinstonSurplus
      (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
      (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1 S)) := by
  have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by
    revert S
    decide
  refine ⟨100, ?_⟩
  rintro _ ⟨q, rfl⟩
  rcases hS with rfl | rfl | rfl | rfl <;>
    simp only [bernheimWhinstonSurplus, sum_empty, sum_singleton, Fin.sum_univ_two,
      grossmanHelpmanTwoLobby_welfare, grossmanHelpmanTwoLobby_owners] <;>
    nlinarith [sq_nonneg (q 0 - 1), sq_nonneg (q 1 - 1), sq_nonneg (q 0 - 2),
      sq_nonneg (q 1 - 2)]

/-- In the two-lobby economy with `α = 1`, the joint surplus falls short of its value at
`p = (6/5, 6/5)` by `(5/4) Σ_i (p_i − 6/5)²`. -/
theorem grossmanHelpmanTwoLobby_surplus (q : Fin 2 → ℝ) :
    bernheimWhinstonSurplus (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1 univ q =
      bernheimWhinstonSurplus (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1 univ (fun _ => 6 / 5) -
        5 / 4 * ((q 0 - 6 / 5) ^ 2 + (q 1 - 6 / 5) ^ 2) := by
  simp only [bernheimWhinstonSurplus, Fin.sum_univ_two, grossmanHelpmanTwoLobby_welfare,
    grossmanHelpmanTwoLobby_owners]
  ring

/-- In the two-lobby economy with both industries organised and `α = 1`, over all prices in `ℝ²`,
a truthful equilibrium (in the region `B_j ≤ W_j(p₀)`) exists at `p₀` exactly when
`p₀ = (6/5, 6/5)`. -/
theorem grossmanHelpmanTwoLobby_policy_iff {p₀ : Fin 2 → ℝ} :
    (∃ B : Fin 2 → ℝ,
      grossmanHelpmanEquilibrium univ (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1
        (grossmanHelpmanTruthful (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy) B) p₀ ∧
      ∀ j ∈ univ, B j ≤ protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j p₀) ↔
    p₀ = fun _ => 6 / 5 := by
  rw [bernheimWhinston_policy_iff fun S _ => grossmanHelpmanTwoLobby_bddAbove S]
  constructor
  · intro h
    have h1 := h fun _ => 6 / 5
    rw [grossmanHelpmanTwoLobby_surplus p₀] at h1
    have h0 : p₀ 0 - 6 / 5 = 0 := by nlinarith [sq_nonneg (p₀ 0 - 6 / 5), sq_nonneg (p₀ 1 - 6 / 5)]
    have h2 : p₀ 1 - 6 / 5 = 0 := by nlinarith [sq_nonneg (p₀ 0 - 6 / 5), sq_nonneg (p₀ 1 - 6 / 5)]
    funext i
    fin_cases i
    · exact sub_eq_zero.1 h0
    · exact sub_eq_zero.1 h2
  · rintro rfl q
    rw [grossmanHelpmanTwoLobby_surplus q]
    nlinarith [sq_nonneg (q 0 - 6 / 5), sq_nonneg (q 1 - 6 / 5)]

/-- The derivatives of the primitives of the two-lobby economy: `d′ = −1`, `u′(d(p)) = p`, `y′ = 1`,
`π′ = y`. -/
theorem grossmanHelpmanTwoLobby_hasDerivAt (i : Fin 2) (x : ℝ) :
    HasDerivAt (grossmanHelpmanTwoLobbyEconomy.d i) (-1) x ∧
      HasDerivAt (grossmanHelpmanTwoLobbyEconomy.u i) x (grossmanHelpmanTwoLobbyEconomy.d i x) ∧
      HasDerivAt (grossmanHelpmanTwoLobbyEconomy.y i) 1 x ∧
      HasDerivAt (grossmanHelpmanTwoLobbyEconomy.profit i)
        (grossmanHelpmanTwoLobbyEconomy.y i x) x := by
  simp only [grossmanHelpmanTwoLobbyEconomy]
  refine ⟨(hasDerivAt_id' x).const_sub 4, ?_, hasDerivAt_id' x, ?_⟩
  · have h := ((hasDerivAt_id' (4 - x)).const_mul 4).sub ((hasDerivAt_pow 2 (4 - x)).div_const 2)
    exact h.congr_deriv (by norm_num)
  · have h := (hasDerivAt_pow 2 x).div_const 2
    exact h.congr_deriv (by norm_num)

/-- With both industries organised, `λ_o = 1/2` in the two-lobby economy. -/
theorem grossmanHelpmanTwoLobby_lambda :
    grossmanHelpmanLambda grossmanHelpmanTwoLobbyEconomy univ = 1 / 2 := by
  norm_num [grossmanHelpmanLambda, grossmanHelpmanTwoLobbyEconomy]

/-- Feenstra, (9.15), p. 308, with two lobbies in conflict and no hypothesis: in the two-lobby
economy with `α = 1`, over all prices in `ℝ²`, truthful schedules exist that form an equilibrium at
`p = (6/5, 6/5)`, and in both industries the tariff is as (9.15) says, `t/p = 1/6`. -/
theorem grossmanHelpmanTwoLobby_instance :
    ∃ B : Fin 2 → ℝ,
      grossmanHelpmanEquilibrium univ (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1
        (grossmanHelpmanTruthful (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy) B)
        (fun _ => 6 / 5) ∧
      ∀ j : Fin 2,
        (6 / 5 - grossmanHelpmanTwoLobbyEconomy.pstar j) / (6 / 5) =
          -((grossmanHelpmanDelta univ j -
              grossmanHelpmanLambda grossmanHelpmanTwoLobbyEconomy univ) /
            (1 + grossmanHelpmanLambda grossmanHelpmanTwoLobbyEconomy univ)) *
            (grossmanHelpmanTwoLobbyEconomy.y j (6 / 5) /
              protectionForSaleImports grossmanHelpmanTwoLobbyEconomy j (6 / 5)) *
            ((-1 * grossmanHelpmanTwoLobbyEconomy.L - 1) * (6 / 5) /
              protectionForSaleImports grossmanHelpmanTwoLobbyEconomy j (6 / 5))⁻¹ ∧
        (6 / 5 - grossmanHelpmanTwoLobbyEconomy.pstar j) / (6 / 5) = (1 / 6 : ℝ) := by
  obtain ⟨B, heq, hB⟩ := grossmanHelpmanTwoLobby_policy_iff.2 rfl
  refine ⟨B, heq, fun j => ⟨?_, by norm_num [grossmanHelpmanTwoLobbyEconomy]⟩⟩
  obtain ⟨hd, hu, hy, hπ⟩ := grossmanHelpmanTwoLobby_hasDerivAt j (6 / 5)
  exact grossmanHelpman_equation_9_15 grossmanHelpmanTwoLobbyEconomy
    (by norm_num [grossmanHelpmanTwoLobbyEconomy]) heq hB j hd hu hy hπ
    (by rw [grossmanHelpmanTwoLobby_lambda]; norm_num)
    (by norm_num [protectionForSaleImports, grossmanHelpmanTwoLobbyEconomy])
    (by norm_num [grossmanHelpmanTwoLobbyEconomy]) (by norm_num)

/-- Non-vacuity of `grossmanHelpman_equation_9_15_exists`: the two-lobby economy with `α = 1` and
prices in the box `[1/2, 2]²` satisfies its hypotheses, so a truthful equilibrium with interior
prices exists there. -/
theorem grossmanHelpmanTwoLobby_box_instance :
    ∃ (B : Fin 2 → ℝ) (p₀ : Set.Icc (fun _ : Fin 2 => (1 / 2 : ℝ)) fun _ => 2),
      grossmanHelpmanEquilibrium univ
        (fun j (q : Set.Icc (fun _ : Fin 2 => (1 / 2 : ℝ)) fun _ => 2) =>
          protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j q)
        (fun q => protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy q) 1
        (grossmanHelpmanTruthful
          (fun j (q : Set.Icc (fun _ : Fin 2 => (1 / 2 : ℝ)) fun _ => 2) =>
            protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j q) B) p₀ ∧
      ∀ i, 1 / 2 < (p₀ : Fin 2 → ℝ) i ∧ (p₀ : Fin 2 → ℝ) i < 2 := by
  obtain ⟨B, p₀, heq, -, h⟩ := grossmanHelpman_equation_9_15_exists grossmanHelpmanTwoLobbyEconomy
    (by norm_num [grossmanHelpmanTwoLobbyEconomy]) univ (α := 1)
    (by rw [grossmanHelpmanTwoLobby_lambda]; norm_num)
    (a := fun _ => 1 / 2) (b := fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (d' := fun _ _ => -1) (y' := fun _ _ => 1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).2.1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).2.2.1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).2.2.2)
    (fun _ _ _ => by norm_num [grossmanHelpmanTwoLobbyEconomy])
    (fun _ => by
      rw [grossmanHelpmanTwoLobby_lambda]
      norm_num [grossmanHelpmanTwoLobbyEconomy, grossmanHelpmanDelta])
    (fun _ => by
      rw [grossmanHelpmanTwoLobby_lambda]
      norm_num [grossmanHelpmanTwoLobbyEconomy, grossmanHelpmanDelta])
  exact ⟨B, p₀, heq, fun i => ⟨(h i).1, (h i).2.1⟩⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Endogenous lobbies (Feenstra, Chapter 9, pp. 311–315)

Mitra's (1999) extension of protection for sale with lobby formation.

* under symmetry (`H_j = h` in every industry), `λ_o = λ_k n_o` with `λ_k = H/L` and
  `n_o = N_o/N`, and the organised share of owners is `N_o/N` (`lobby_lambda_symmetric`,
  `lobby_ownerShare_symmetric`);
* (9.17), the tariff formula (9.15) with `λ_o = λ_k n_o` (`equation_9_17`);
* (9.18), `d(t_j/p_j)/d(λ_k n_o) = ((α + δ_j)/(α + λ_k n_o)²)(y_j/m_j)(m_j′ p_j/m_j)⁻¹`
  (`equation_9_18`), negative for imports and exports alike (`equation_9_18_neg`, via
  `lobby_elasticityTerm_neg`);
* (9.19) and (9.20), gross and net benefits of forming a lobby (`lobbyGrossBenefit`,
  `lobbyNetBenefit`), with `ΔW > 0` when protection raises the organised price above the
  unorganised one (`lobbyGrossBenefit_pos`);
* the lobby-formation equilibrium `NB(n_o λ_k) = C(n_o)` with `NB` strictly decreasing (Mitra's
  result, a hypothesis here as in the book): with rising costs `C′ > 0` a fall in `λ_k` raises the
  number of lobbies but lowers `n_o λ_k` (`lobby_mitra_increasingCost`, Figure 9.1); with
  constant costs `n_o λ_k` is unchanged (`lobby_mitra_constantCost`, Figure 9.2); instances
  `lobby_mitra_increasingCost_instance`, `lobby_mitra_constantCost_instance`.
-/

namespace Feenstra.PoliticalEconomy

open Finset

/-- Feenstra, p. 311: with the same number `h` of owners in every industry, the share of the
population owning capital in organised industries is `λ_o = λ_k n_o`, where `λ_k = H/L` and
`n_o = N_o/N`. -/
theorem lobby_lambda_symmetric {ι : Type*} [Fintype ι] [Nonempty ι] (Jo : Finset ι)
    {H : ι → ℝ} {h L : ℝ} (hH : ∀ i, H i = h) :
    ∑ j ∈ Jo, H j / L = (∑ i, H i) / L * (Jo.card / Fintype.card ι) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [hH, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Feenstra, p. 311: under symmetry with `h ≠ 0`, the share of capital owners who are organised
is the share of organised industries: `Σ_{J_o} H_j/H = N_o/N`. -/
theorem lobby_ownerShare_symmetric {ι : Type*} [Fintype ι] [Nonempty ι] (Jo : Finset ι)
    {H : ι → ℝ} {h : ℝ} (hh : h ≠ 0) (hH : ∀ i, H i = h) :
    ∑ j ∈ Jo, H j / ∑ i, H i = Jo.card / Fintype.card ι := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [hH, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Feenstra, (9.17), p. 311: substituting `λ_o = λ_k n_o` into (9.15) (the book cites (9.16)),
the first-order condition is equivalent to
`t_j/p_j = −((δ_j − λ_k n_o)/(α + λ_k n_o)) (y_j/m_j) (m_j′ p_j/m_j)⁻¹`. -/
theorem equation_9_17 {y m m' p t δ lamk no α : ℝ} (hα : α + lamk * no ≠ 0) (hm : m ≠ 0)
    (hm' : m' ≠ 0) (hp : p ≠ 0) :
    y * (δ - lamk * no) + (α + lamk * no) * t * m' = 0 ↔
      t / p = -((δ - lamk * no) / (α + lamk * no)) * (y / m) * (m' * p / m)⁻¹ :=
  equation_9_15 hα hm hm' hp

/-- Feenstra, (9.18), p. 311: holding the output/import ratio and the elasticity fixed, the
derivative of (9.17) in `x = λ_k n_o` is `((α + δ)/(α + x)²) (y/m)(m′p/m)⁻¹`. -/
theorem equation_9_18 {δ α x₀ c : ℝ} (hα : α + x₀ ≠ 0) :
    HasDerivAt (fun x => -((δ - x) / (α + x)) * c) ((α + δ) / (α + x₀) ^ 2 * c) x₀ := by
  have h := ((((hasDerivAt_const x₀ δ).sub (hasDerivAt_id' x₀)).div
    ((hasDerivAt_id' x₀).const_add α) hα).neg).mul_const c
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Feenstra, p. 312: the term `(y/m)(m′p/m)⁻¹` equals `y/(m′p)`, so it is negative whenever
`y > 0`, `p > 0` and `m′ < 0`, for imports (`m > 0`) and exports (`m < 0`) alike. -/
theorem lobby_elasticityTerm_neg {y m m' p : ℝ} (hy : 0 < y) (hm : m ≠ 0) (hm' : m' < 0)
    (hp : 0 < p) : y / m * (m' * p / m)⁻¹ < 0 := by
  have e : y / m * (m' * p / m)⁻¹ = y / (m' * p) := by
    rw [inv_div]
    field_simp
  rw [e]
  exact div_neg_of_pos_of_neg hy (mul_neg_of_neg_of_pos hm' hp)

/-- Feenstra, (9.18), p. 311: with `α + δ > 0`, a rise in `λ_k n_o` lowers `t_j/p_j` in every
industry. -/
theorem equation_9_18_neg {y m m' p δ α x₀ : ℝ} (hy : 0 < y) (hm : m ≠ 0) (hm' : m' < 0)
    (hp : 0 < p) (hαδ : 0 < α + δ) (hα : α + x₀ ≠ 0) :
    (α + δ) / (α + x₀) ^ 2 * (y / m * (m' * p / m)⁻¹) < 0 :=
  mul_neg_of_pos_of_neg (div_pos hαδ (by positivity)) (lobby_elasticityTerm_neg hy hm hm' hp)

/-- Feenstra, (9.19), p. 312: the gross benefit of organising, `ΔW = π(p_o) − π(p_u)`, with world
prices normalised to one, `p_o = 1 + t_o` and `p_u = 1 + t_u` (functions of `x = n_o λ_k`). -/
def lobbyGrossBenefit (π tOrg tu : ℝ → ℝ) (x : ℝ) : ℝ := π (1 + tOrg x) - π (1 + tu x)

/-- Feenstra, (9.20), p. 312: net benefits `NB = ΔW − R_o`, subtracting the contribution `R_o`. -/
def lobbyNetBenefit (π tOrg tu Ro : ℝ → ℝ) (x : ℝ) : ℝ := lobbyGrossBenefit π tOrg tu x - Ro x

/-- Feenstra, p. 313: if the return `π` to the specific factor is strictly increasing and the
organised industry gets the higher policy, `t_u < t_o`, the gross benefit is positive. -/
theorem lobbyGrossBenefit_pos {π tOrg tu : ℝ → ℝ} {x : ℝ} (hπ : StrictMono π)
    (ht : tu x < tOrg x) :
    0 < lobbyGrossBenefit π tOrg tu x := by
  simp only [lobbyGrossBenefit]
  linarith [hπ (show 1 + tu x < 1 + tOrg x by linarith)]

/-- Feenstra, pp. 313–314 and Figure 9.1 (Mitra 1999): lobbies form until net benefits equal the
cost of organising, `NB(n_o λ_k) = C(n_o)`. With `NB` strictly decreasing and `C` strictly
increasing, a fall in `λ_k` (from `λ` to `λ' ≥ 0`, a more unequal distribution) raises the number
of lobbies, `n_o < n_o′`, but less than proportionally: `n_o′ λ' < n_o λ`, so protection (9.17)
rises. -/
theorem lobby_mitra_increasingCost {NB C : ℝ → ℝ} (hNB : StrictAnti NB) (hC : StrictMono C)
    {lam lam' n n' : ℝ} (hlam : lam' < lam) (hlam' : 0 ≤ lam') (hn : 0 < n)
    (heq : NB (n * lam) = C n) (heq' : NB (n' * lam') = C n') :
    n' * lam' < n * lam ∧ n < n' := by
  have h1 : n' * lam' < n * lam := by
    by_contra hc
    rw [not_lt] at hc
    have hNBle : NB (n' * lam') ≤ NB (n * lam) := hNB.antitone hc
    rw [heq, heq'] at hNBle
    have hnn : n' ≤ n := hC.le_iff_le.1 hNBle
    nlinarith
  refine ⟨h1, ?_⟩
  have hgt : NB (n * lam) < NB (n' * lam') := hNB h1
  rw [heq, heq'] at hgt
  exact hC.lt_iff_lt.1 hgt

/-- Feenstra, p. 314 and Figure 9.2 (Mitra 1999): with a constant cost of organising, the
equilibrium `NB(n_o λ_k) = C` pins down `n_o λ_k`; a fall in `λ_k` is exactly offset by entry of
lobbies, leaving `n_o λ_k` and hence protection unchanged. -/
theorem lobby_mitra_constantCost {NB : ℝ → ℝ} (hNB : StrictAnti NB) {c lam lam' n n' : ℝ}
    (heq : NB (n * lam) = c) (heq' : NB (n' * lam') = c) : n' * lam' = n * lam :=
  hNB.injective (heq'.trans heq.symm)

/-- Non-vacuity of `lobby_mitra_increasingCost`: with `NB(x) = 1 − x` and `C(n) = n`, the
equilibrium is `n_o = 1/(1 + λ_k)`; at `λ_k = 1` it is `n_o = 1/2`, and at `λ_k = 1/2` it is
`n_o = 2/3`, with `n_o λ_k` falling from `1/2` to `1/3`. -/
theorem lobby_mitra_increasingCost_instance :
    (2 / 3 : ℝ) * (1 / 2) < 1 / 2 * 1 ∧ (1 / 2 : ℝ) < 2 / 3 :=
  lobby_mitra_increasingCost (NB := fun x => 1 - x) (C := fun n => n)
    (fun a b hab => by simp only; linarith) (fun a b hab => hab) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity of `lobby_mitra_constantCost`: with `NB(x) = 1 − x` and `C = 1/4`, the equilibria
`n_o = 3/4` at `λ_k = 1` and `n_o = 3/2` at `λ_k = 1/2` have the same `n_o λ_k = 3/4`. -/
theorem lobby_mitra_constantCost_instance : (3 / 2 : ℝ) * (1 / 2) = 3 / 4 * 1 :=
  lobby_mitra_constantCost (NB := fun x => 1 - x) (c := 1 / 4)
    (fun a b hab => by simp only; linarith) (by norm_num) (by norm_num)

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The two-country model (Feenstra, Ch. 9, pp. 315–317)

Home imports `m(p)` of the non-numeraire good, foreign exports `x*(p*)`; home applies the ad
valorem tariff `τ` (one plus the rate) so `p = p^w τ`, foreign applies `τ*` on the numeraire so its
relative price of the export good is `p* = p^w/τ*`.

* `twoCountryExcessDemand` (9.21): `m(p^w τ) - x*(p^w/τ*)`; `twoCountry_excessDemand_strictAntiOn`,
  `equation_9_21_unique` (at most one market-clearing world price when `m` falls and `x*` rises)
  and `equation_9_21_exists` (one exists by the intermediate value theorem when excess demand
  changes sign).
* `equation_9_22_tau`: differentiating market clearing in `τ`,
  `∂p^w/∂τ = -m' p^w / (m' τ - x*'/τ*) < 0 < ∂p/∂τ = p^w + τ ∂p^w/∂τ`.
* `equation_9_22_tauStar`: in `τ*`, `∂p^w/∂τ* > 0 > ∂p*/∂τ* = (τ* ∂p^w/∂τ* - p^w)/τ*²`.
* `twoCountry_example_tau`, `twoCountry_example_tauStar`: `m(p) = 2 - p`, `x*(p*) = p*`,
  `p^w = 2τ*/(ττ* + 1)` clears the market and meets every hypothesis.
* `twoCountryTariffRevenue`, `equation_9_23_revenue`: tariff revenue `(τ - 1) p^w m =
  (p - p^w) m`; `twoCountryObjective` (9.23) `G(p^w, τ) = V(p^w τ, I(p^w, τ))`.
* `twoCountry_partial_fst`, `twoCountry_partial_snd`: the partial derivatives of a function on
  `ℝ × ℝ` with Fréchet derivative `L` are `L (1, 0)` and `L (0, 1)`.
* `equation_9_25a`, `equation_9_25b`, `equation_9_26_cross`: chain rule for the reduced forms
  (9.26): `d/dτ G[p^w(τ, τ*), τ] = G_p ∂p^w/∂τ + G_τ`, the foreign analogue, and the cross
  partials `G̃_τ* = G_p ∂p^w/∂τ*`, `G̃*_τ = G*_p ∂p^w/∂τ`.
* `equation_9_29`: along a curve of tariffs keeping `p^w` constant,
  `dτ = -(∂p^w/∂τ*)/(∂p^w/∂τ) dτ*`, and the slope is positive under (9.22).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, (9.21), p. 315: excess demand for the home import good in the two-country model,
home imports `m(p^w τ)` minus foreign exports `x*(p^w/τ*)`. -/
noncomputable def twoCountryExcessDemand (m xs : ℝ → ℝ) (τ τs pw : ℝ) : ℝ :=
  m (pw * τ) - xs (pw / τs)

/-- Feenstra, (9.21), p. 315: with import demand strictly decreasing and export supply strictly
increasing in their own prices, excess demand is strictly decreasing in the world price. -/
theorem twoCountry_excessDemand_strictAntiOn {m xs : ℝ → ℝ} {τ τs : ℝ}
    (hm : StrictAntiOn m (Ioi 0)) (hx : StrictMonoOn xs (Ioi 0)) (hτ : 0 < τ) (hτs : 0 < τs) :
    StrictAntiOn (twoCountryExcessDemand m xs τ τs) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have h1 : m (b * τ) < m (a * τ) :=
    hm (mem_Ioi.2 (mul_pos ha' hτ)) (mem_Ioi.2 (mul_pos hb' hτ))
      (mul_lt_mul_of_pos_right hab hτ)
  have h2 : xs (a / τs) < xs (b / τs) :=
    hx (mem_Ioi.2 (div_pos ha' hτs)) (mem_Ioi.2 (div_pos hb' hτs))
      (div_lt_div_of_pos_right hab hτs)
  unfold twoCountryExcessDemand
  linarith

/-- Feenstra, (9.21), p. 315: market clearing `m(p^w τ) = x*(p^w/τ*)` determines the world price
uniquely (among positive prices). -/
theorem equation_9_21_unique {m xs : ℝ → ℝ} {τ τs p q : ℝ}
    (hm : StrictAntiOn m (Ioi 0)) (hx : StrictMonoOn xs (Ioi 0)) (hτ : 0 < τ) (hτs : 0 < τs)
    (hp : 0 < p) (hq : 0 < q) (hcp : m (p * τ) = xs (p / τs)) (hcq : m (q * τ) = xs (q / τs)) :
    p = q := by
  have hinj := (twoCountry_excessDemand_strictAntiOn hm hx hτ hτs).injOn
  refine hinj (mem_Ioi.2 hp) (mem_Ioi.2 hq) ?_
  simp only [twoCountryExcessDemand, hcp, hcq, sub_self]

/-- Feenstra, (9.21), p. 315: if import demand and export supply are continuous on positive
prices and excess demand is nonnegative at `a` and nonpositive at `b ≥ a > 0`, a
market-clearing world price exists in `[a, b]`. -/
theorem equation_9_21_exists {m xs : ℝ → ℝ} {τ τs a b : ℝ}
    (hm : ContinuousOn m (Ioi 0)) (hx : ContinuousOn xs (Ioi 0)) (hτ : 0 < τ) (hτs : 0 < τs)
    (ha : 0 < a) (hab : a ≤ b) (hEa : 0 ≤ twoCountryExcessDemand m xs τ τs a)
    (hEb : twoCountryExcessDemand m xs τ τs b ≤ 0) :
    ∃ pw ∈ Icc a b, m (pw * τ) = xs (pw / τs) := by
  have hcont : ContinuousOn (twoCountryExcessDemand m xs τ τs) (Icc a b) := by
    have h1 : ContinuousOn (fun pw => m (pw * τ)) (Icc a b) := by
      refine hm.comp (continuousOn_id.mul continuousOn_const) ?_
      intro y hy
      exact mem_Ioi.2 (mul_pos (lt_of_lt_of_le ha hy.1) hτ)
    have h2 : ContinuousOn (fun pw => xs (pw / τs)) (Icc a b) := by
      refine hx.comp (continuousOn_id.div_const τs) ?_
      intro y hy
      exact mem_Ioi.2 (div_pos (lt_of_lt_of_le ha hy.1) hτs)
    exact h1.sub h2
  obtain ⟨pw, hpw, hval⟩ := intermediate_value_Icc' hab hcont ⟨hEb, hEa⟩
  refine ⟨pw, hpw, ?_⟩
  unfold twoCountryExcessDemand at hval
  linarith

/-- Feenstra, (9.22), p. 315 (Problem 9.4): let `P(s) = p^w(s, τ*)` be a differentiable
solution of market clearing `m(P(s) s) = x*(P(s)/τ*)` near `τ`. With `m' < 0 < x*'` and positive
prices and tariffs, `∂p^w/∂τ = -m' p^w/(m' τ - x*'/τ*) < 0`, while the domestic price
`p = p^w τ` rises: `∂p/∂τ = p^w + τ ∂p^w/∂τ > 0`. -/
theorem equation_9_22_tau {m xs P : ℝ → ℝ} {τ τs m' x' a : ℝ}
    (hclear : ∀ᶠ s in 𝓝 τ, m (P s * s) = xs (P s / τs)) (hP : HasDerivAt P a τ)
    (hm : HasDerivAt m m' (P τ * τ)) (hx : HasDerivAt xs x' (P τ / τs))
    (hm' : m' < 0) (hx' : 0 < x') (hpw : 0 < P τ) (hτ : 0 < τ) (hτs : 0 < τs) :
    a = -m' * P τ / (m' * τ - x' / τs) ∧ a < 0 ∧ 0 < P τ + τ * a := by
  have h1 : HasDerivAt (fun s => m (P s * s)) (m' * (a * τ + P τ * 1)) τ :=
    hm.comp (h := fun s => P s * s) τ (hP.fun_mul (hasDerivAt_id' τ))
  have h2 : HasDerivAt (fun s => m (P s * s)) (x' * (a / τs)) τ :=
    (hx.comp τ (hP.div_const τs)).congr_of_eventuallyEq hclear
  have h := h1.unique h2
  have hD : m' * τ - x' / τs < 0 := by
    have : 0 < x' / τs := div_pos hx' hτs
    nlinarith
  have hxa : x' * (a / τs) = (x' / τs) * a := by ring
  rw [hxa] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hD.ne]
    linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have hl : m' * (a * τ + P τ * 1) < 0 := mul_neg_of_neg_of_pos hm' (by nlinarith)
    have hr : 0 ≤ (x' / τs) * a := mul_nonneg (div_pos hx' hτs).le hcon
    linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have ha : a < 0 := by nlinarith
    have hl : 0 ≤ m' * (a * τ + P τ * 1) := mul_nonneg_of_nonpos_of_nonpos hm'.le (by linarith)
    have hr : (x' / τs) * a < 0 := mul_neg_of_pos_of_neg (div_pos hx' hτs) ha
    linarith

/-- Feenstra, (9.22), p. 315 (Problem 9.4): let `Q(s) = p^w(τ, s)` be a differentiable solution
of market clearing `m(Q(s) τ) = x*(Q(s)/s)` near `τ*`. With `m' < 0 < x*'`, the foreign tariff
raises the world price, `∂p^w/∂τ* = -x*' p^w/(τ* (m' τ τ* - x*')) > 0`, and lowers the foreign
price of its export good, `∂p*/∂τ* = (τ* ∂p^w/∂τ* - p^w)/τ*² < 0`. -/
theorem equation_9_22_tauStar {m xs Q : ℝ → ℝ} {τ τs m' x' b : ℝ}
    (hclear : ∀ᶠ s in 𝓝 τs, m (Q s * τ) = xs (Q s / s)) (hQ : HasDerivAt Q b τs)
    (hm : HasDerivAt m m' (Q τs * τ)) (hx : HasDerivAt xs x' (Q τs / τs))
    (hm' : m' < 0) (hx' : 0 < x') (hpw : 0 < Q τs) (hτ : 0 < τ) (hτs : 0 < τs) :
    b = -x' * Q τs / (τs * (m' * τ * τs - x')) ∧ 0 < b ∧ (b * τs - Q τs * 1) / τs ^ 2 < 0 := by
  have h1 : HasDerivAt (fun s => m (Q s * τ)) (m' * (b * τ)) τs :=
    hm.comp τs (hQ.mul_const τ)
  have h2 : HasDerivAt (fun s => m (Q s * τ)) (x' * ((b * τs - Q τs * 1) / τs ^ 2)) τs :=
    (hx.comp (h := fun s => Q s / s) τs
      (hQ.fun_div (hasDerivAt_id' τs) hτs.ne')).congr_of_eventuallyEq hclear
  have h := h1.unique h2
  have hs2 : 0 < τs ^ 2 := by positivity
  have h' : m' * (b * τ) * τs ^ 2 = x' * (b * τs - Q τs) := by
    rw [h]; field_simp
  have hD : m' * τ * τs - x' < 0 := by
    have := mul_pos hτ hτs
    nlinarith
  have hb : 0 < b := by
    by_contra hcon
    rw [not_lt] at hcon
    have hl : 0 ≤ m' * (b * τ) * τs ^ 2 :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm'.le (by nlinarith)) hs2.le
    have hr : x' * (b * τs - Q τs) < 0 := mul_neg_of_pos_of_neg hx' (by nlinarith)
    linarith
  refine ⟨?_, hb, ?_⟩
  · rw [eq_div_iff (mul_neg_of_pos_of_neg hτs hD).ne]
    linarith
  · apply div_neg_of_neg_of_pos _ hs2
    by_contra hcon
    rw [not_lt] at hcon
    have hl : m' * (b * τ) * τs ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm' (mul_pos hb hτ)) hs2
    have hr : 0 ≤ x' * (b * τs - Q τs) := mul_nonneg hx'.le (by linarith)
    linarith

/-- Feenstra, (9.21)–(9.22), pp. 315–316: an explicit two-country economy. With `m(p) = 2 - p`,
`x*(p*) = p*` and `τ* = 1`, the world price `p^w(τ, 1) = 2/(τ + 1)` clears the market near
`τ = 1`, and every hypothesis of `equation_9_22_tau` holds (`∂p^w/∂τ = -1/2`). -/
theorem twoCountry_example_tau :
    (∀ᶠ s in 𝓝 (1 : ℝ), (fun p : ℝ => 2 - p) ((fun s : ℝ => 2 / (s + 1)) s * s) =
      (fun p : ℝ => p) ((fun s : ℝ => 2 / (s + 1)) s / 1)) ∧
    HasDerivAt (fun s : ℝ => 2 / (s + 1)) (-1 / 2) 1 ∧
    HasDerivAt (fun p : ℝ => 2 - p) (-1) ((fun s : ℝ => 2 / (s + 1)) 1 * 1) ∧
    HasDerivAt (fun p : ℝ => p) 1 ((fun s : ℝ => 2 / (s + 1)) 1 / 1) ∧
    (0 : ℝ) < (fun s : ℝ => 2 / (s + 1)) 1 := by
  refine ⟨?_, ?_, ?_, hasDerivAt_id _, by norm_num⟩
  · filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    have : s + 1 ≠ 0 := by linarith
    field_simp
    ring
  · have h := ((hasDerivAt_id' (1 : ℝ)).add_const 1).inv (by norm_num)
    have h2 := h.const_mul 2
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · norm_num
  · simpa using (hasDerivAt_id' _).const_sub (2 : ℝ)

/-- Feenstra, (9.21)–(9.22), pp. 315–316: the same economy in the foreign tariff. With `τ = 1`,
`p^w(1, τ*) = 2τ*/(τ* + 1)` clears the market near `τ* = 1` and `∂p^w/∂τ* = 1/2`. -/
theorem twoCountry_example_tauStar :
    (∀ᶠ s in 𝓝 (1 : ℝ), (fun p : ℝ => 2 - p) ((fun s : ℝ => 2 * s / (s + 1)) s * 1) =
      (fun p : ℝ => p) ((fun s : ℝ => 2 * s / (s + 1)) s / s)) ∧
    HasDerivAt (fun s : ℝ => 2 * s / (s + 1)) (1 / 2) 1 ∧
    (0 : ℝ) < (fun s : ℝ => 2 * s / (s + 1)) 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    have : s + 1 ≠ 0 := by linarith
    have : s ≠ 0 := by linarith
    field_simp
    ring
  · have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).div ((hasDerivAt_id' (1 : ℝ)).add_const 1)
      (by norm_num)
    convert h using 1
    norm_num

/-- Feenstra, p. 316: ad valorem tariff revenue `T = (τ - 1) p^w [d(p) - y(p)]`. -/
def twoCountryTariffRevenue (τ pw m : ℝ) : ℝ := (τ - 1) * pw * m

/-- Feenstra, p. 316: with `p = p^w τ`, ad valorem tariff revenue equals the specific-tariff form
`(p - p^w) m` used in the median voter model. -/
theorem equation_9_23_revenue (τ pw m : ℝ) :
    twoCountryTariffRevenue τ pw m = (pw * τ - pw) * m := by
  unfold twoCountryTariffRevenue
  ring

/-- Feenstra, (9.23), p. 316: the home government's objective as a function of the world price and
its own tariff, `G(p^w, τ) = V[p^w τ, I(p^w, τ)]`. -/
def twoCountryObjective (V I : ℝ → ℝ → ℝ) (pw τ : ℝ) : ℝ := V (pw * τ) (I pw τ)

/-- The partial derivative in the first argument of a Fréchet-differentiable function on `ℝ × ℝ`
is `L (1, 0)`. -/
theorem twoCountry_partial_fst {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hf : HasFDerivAt f L x) : HasDerivAt (fun s => f (s, x.2)) (L (1, 0)) x.1 := by
  have hc : HasDerivAt (fun s : ℝ => (s, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h := hf.comp_hasDerivAt (x := x.1) hc
  exact h

/-- The partial derivative in the second argument of a Fréchet-differentiable function on
`ℝ × ℝ` is `L (0, 1)`. -/
theorem twoCountry_partial_snd {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hf : HasFDerivAt f L x) : HasDerivAt (fun s => f (x.1, s)) (L (0, 1)) x.2 := by
  have hc : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  exact hf.comp_hasDerivAt (x := x.2) hc

/-- The value of a linear map on `ℝ × ℝ` from its values on the unit vectors. -/
theorem twoCountry_linear_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have h : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Feenstra, (9.25a) and (9.26a), pp. 316–317: if `G` has Fréchet derivative `L` at
`(p^w, τ)`, with `G_p = L (1, 0)` and `G_τ = L (0, 1)`, and `s ↦ p^w(s, τ*)` has derivative
`∂p^w/∂τ` at `τ`, the reduced form `G̃(τ, τ*) = G[p^w(τ, τ*), τ]` has
`G̃_τ = G_p ∂p^w/∂τ + G_τ`. -/
theorem equation_9_25a {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ a : ℝ}
    (hG : HasFDerivAt G L (P τ, τ)) (hP : HasDerivAt P a τ) :
    HasDerivAt (fun s => G (P s, s)) (L (1, 0) * a + L (0, 1)) τ := by
  have hc : HasDerivAt (fun s => (P s, s)) (a, (1 : ℝ)) τ := hP.prodMk (hasDerivAt_id' τ)
  have h := hG.comp_hasDerivAt (f := fun s => (P s, s)) τ hc
  rw [twoCountry_linear_apply] at h
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.25b) and (9.26b), p. 317: the foreign analogue,
`G̃*_τ* = G*_p ∂p^w/∂τ* + G*_τ*`. -/
theorem equation_9_25b {Gs : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {Q : ℝ → ℝ} {τs b : ℝ}
    (hG : HasFDerivAt Gs L (Q τs, τs)) (hQ : HasDerivAt Q b τs) :
    HasDerivAt (fun s => Gs (Q s, s)) (L (1, 0) * b + L (0, 1)) τs :=
  equation_9_25a hG hQ

/-- Feenstra, (9.26) and (9.27), pp. 317–318: the cross partial derivatives of the reduced forms.
A tariff abroad moves the home objective only through the world price:
`G̃_τ* = G_p ∂p^w/∂τ*` (and likewise `G̃*_τ = G*_p ∂p^w/∂τ`). -/
theorem equation_9_26_cross {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {Q : ℝ → ℝ} {τ τs b : ℝ}
    (hG : HasFDerivAt G L (Q τs, τ)) (hQ : HasDerivAt Q b τs) :
    HasDerivAt (fun s => G (Q s, τ)) (L (1, 0) * b) τs := by
  have hc : HasDerivAt (fun s => (Q s, τ)) (b, (0 : ℝ)) τs := hQ.prodMk (hasDerivAt_const τs τ)
  have h := hG.comp_hasDerivAt (f := fun s => (Q s, τ)) τs hc
  rw [twoCountry_linear_apply] at h
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.29), p. 319: let `p^w` have Fréchet derivative `L` at the tariff pair, with
partials `∂p^w/∂τ = L (1, 0) ≠ 0` and `∂p^w/∂τ* = L (0, 1)`, and let `c(s) = (τ(s), τ*(s))` be a
curve of tariffs along which the world price is constant. Then
`dτ = -(∂p^w/∂τ*)/(∂p^w/∂τ) dτ*`, and under (9.22) (`∂p^w/∂τ < 0 < ∂p^w/∂τ*`) the slope
`-(∂p^w/∂τ*)/(∂p^w/∂τ)` is positive. -/
theorem equation_9_29 {pw : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {c : ℝ → ℝ × ℝ} {s0 u v : ℝ}
    (hpw : HasFDerivAt pw L (c s0)) (hc : HasDerivAt c (u, v) s0)
    (hconst : ∀ᶠ s in 𝓝 s0, pw (c s) = pw (c s0)) (ha : L (1, 0) < 0) (hb : 0 < L (0, 1)) :
    u = -(L (0, 1) / L (1, 0)) * v ∧ 0 < -(L (0, 1) / L (1, 0)) := by
  have h1 : HasDerivAt (fun s => pw (c s)) (L (u, v)) s0 := hpw.comp_hasDerivAt (x := s0) hc
  have h2 : HasDerivAt (fun s => pw (c s)) 0 s0 :=
    (hasDerivAt_const s0 (pw (c s0))).congr_of_eventuallyEq hconst
  have h := h1.unique h2
  rw [twoCountry_linear_apply] at h
  refine ⟨?_, ?_⟩
  · have hu : u = -(L (0, 1) * v) / L (1, 0) := by
      rw [eq_div_iff ha.ne]
      linarith
    rw [hu]
    ring
  · rw [neg_pos]
    exact div_neg_of_pos_of_neg hb ha

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bagwell–Staiger: Nash versus politically optimal tariffs, reciprocity (Feenstra, Ch. 9,
pp. 316–321)

Tariff pairs are points `x = (τ, τ*) : ℝ × ℝ`; the reduced forms (9.26) are
`G̃(x) = G[p^w(x), τ]` and `G̃*(x) = G*[p^w(x), τ*]`.

* `bagwellStaigerDominates`, `bagwellStaigerEfficient`: Pareto dominance and efficiency of a tariff
  pair for the two governments.
* `bagwellStaiger_reducedForm_fderiv`: the chain rule on `ℝ × ℝ`; the reduced form has partials
  `G̃_τ = G_p ∂p^w/∂τ + G_τ` and `G̃_τ* = G_p ∂p^w/∂τ*`.
* Theorem (a), p. 317: `bagwellStaiger_a` (at a point where `G̃_τ = G̃*_τ* = 0` and the
  terms-of-trade effects `G̃_τ*`, `G̃*_τ` are nonzero, small moves along `(G̃*_τ, G̃_τ*)` raise both
  objectives), `bagwellStaiger_a_belowLeft` (with the book's signs the improving direction lowers
  both tariffs, Figure 9.3), `bagwellStaiger_a_book` (the Nash equilibrium (9.25) is not efficient
  when `G_p`, `G*_p`, `∂p^w/∂τ`, `∂p^w/∂τ*` are nonzero) and `bagwellStaiger_nash_not_tangent`.
* `bagwellStaiger_termsOfTrade_printed_false` (p. 318): the terms-of-trade effect in (9.25) is
  `G_p ∂p^w/∂τ`, not `G̃_τ` as printed (which is zero at the Nash equilibrium).
* `equation_9_27`, `equation_9_27_politicalOptimum`: the tangency condition in the book's form,
  and that it holds when `G_τ = G*_τ* = 0`.
* Theorem (b), p. 317: `bagwellStaiger_b` (the political optimum is efficient when each
  government's tariff maximises its objective at the fixed world price and `G` falls, `G*` rises,
  in `p^w`), `bagwellStaiger_politicalOptimum_isMax` and `bagwellStaiger_b_of_concave` (the first
  order condition (9.24) with concavity in the own tariff suffices), `bagwellStaiger_b_example`;
  `bagwellStaiger_b_foc_printed_false`: the first order conditions (9.24) alone, i.e. the tangency
  (9.27), do not imply efficiency.
* Reciprocity (9.28): `equation_9_28`, `bagwellStaiger_reciprocity` (reciprocal tariff changes ⇔
  unchanged world price) and `bagwellStaiger_reciprocity_gains` (Figure 9.4: tariff cuts from the
  Nash equilibrium that keep `p^w` fixed raise both objectives), with
  `bagwellStaiger_reciprocity_example`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set Feenstra.TariffsDumping

/-- Pareto dominance between tariff pairs, p. 317: `x` gives both governments at least what `y`
gives and one of them strictly more. -/
def bagwellStaigerDominates (U V : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) : Prop :=
  U y ≤ U x ∧ V y ≤ V x ∧ (U y < U x ∨ V y < V x)

/-- Efficiency of a tariff pair (on the efficiency locus EE, p. 317): no tariff pair Pareto
dominates it. -/
def bagwellStaigerEfficient (U V : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : Prop :=
  ∀ x, ¬ bagwellStaigerDominates U V x y

/-- Feenstra, (9.26), p. 317: if `G` has Fréchet derivative `LG` at `(p^w(x), x.1)` and the world
price `p^w` has Fréchet derivative `LP` at `x`, the reduced form `G̃(x) = G[p^w(x), τ]` is
differentiable with partials `G̃_τ = G_p ∂p^w/∂τ + G_τ` and `G̃_τ* = G_p ∂p^w/∂τ*`. -/
theorem bagwellStaiger_reducedForm_fderiv {G : ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ}
    {LG LP : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hG : HasFDerivAt G LG (P x, x.1)) (hP : HasFDerivAt P LP x) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => G (P y, y.1)) L x ∧
      L (1, 0) = LG (1, 0) * LP (1, 0) + LG (0, 1) ∧ L (0, 1) = LG (1, 0) * LP (0, 1) := by
  have hinner : HasFDerivAt (fun y : ℝ × ℝ => (P y, y.1))
      (LP.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) x := hP.prodMk (hasFDerivAt_fst)
  refine ⟨LG.comp (LP.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)), hG.comp x hinner, ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    rw [twoCountry_linear_apply]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    rw [twoCountry_linear_apply]
    ring

/-- Feenstra, (9.26b), p. 317: the foreign reduced form `G̃*(x) = G*[p^w(x), τ*]` has partials
`G̃*_τ = G*_p ∂p^w/∂τ` and `G̃*_τ* = G*_p ∂p^w/∂τ* + G*_τ*`. -/
theorem bagwellStaiger_reducedForm_fderiv_foreign {Gs : ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ}
    {LG LP : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hG : HasFDerivAt Gs LG (P x, x.2)) (hP : HasFDerivAt P LP x) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => Gs (P y, y.2)) L x ∧
      L (1, 0) = LG (1, 0) * LP (1, 0) ∧ L (0, 1) = LG (1, 0) * LP (0, 1) + LG (0, 1) := by
  have hinner : HasFDerivAt (fun y : ℝ × ℝ => (P y, y.2))
      (LP.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := hP.prodMk (hasFDerivAt_snd)
  refine ⟨LG.comp (LP.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)), hG.comp x hinner, ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd']
    rw [twoCountry_linear_apply]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd']
    rw [twoCountry_linear_apply]
    ring

/-- Along the ray `s ↦ x + s • v`, a function with Fréchet derivative `L` at `x` has derivative
`L v` at `s = 0`. -/
theorem bagwellStaiger_ray_deriv {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x v : ℝ × ℝ}
    (hf : HasFDerivAt f L x) : HasDerivAt (fun s : ℝ => f (x + s • v)) (L v) 0 := by
  have hc : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f L ((fun s : ℝ => x + s • v) 0) := by simpa using hf
  exact hf'.comp_hasDerivAt (f := fun s : ℝ => x + s • v) 0 hc

/-- Feenstra, Theorem (a) (Bagwell and Staiger 1999; Grossman and Helpman 1995a), p. 317. Let the
reduced forms `G̃`, `G̃*` have Fréchet derivatives `L`, `Ls` at the Nash equilibrium `N`, where
`G̃_τ = L (1, 0) = 0` and `G̃*_τ* = Ls (0, 1) = 0` (9.25), and suppose the terms-of-trade effects
`G̃_τ* = L (0, 1)` and `G̃*_τ = Ls (1, 0)` are nonzero. Then moving a little in the direction
`(G̃*_τ, G̃_τ*)` strictly raises both objectives. -/
theorem bagwellStaiger_a {Gt Gts : ℝ × ℝ → ℝ} {L Ls : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ}
    (hG : HasFDerivAt Gt L N) (hGs : HasFDerivAt Gts Ls N) (hnash : L (1, 0) = 0)
    (hnashs : Ls (0, 1) = 0) (htot : L (0, 1) ≠ 0) (htots : Ls (1, 0) ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (0 : ℝ) δ, Gt N < Gt (N + s • (Ls (1, 0), L (0, 1))) ∧
      Gts N < Gts (N + s • (Ls (1, 0), L (0, 1))) := by
  set v : ℝ × ℝ := (Ls (1, 0), L (0, 1)) with hv
  have h1 := bagwellStaiger_ray_deriv (v := v) hG
  have h2 := bagwellStaiger_ray_deriv (v := v) hGs
  have hLv : L v = L (0, 1) ^ 2 := by
    rw [hv, twoCountry_linear_apply, hnash]; ring
  have hLsv : Ls v = Ls (1, 0) ^ 2 := by
    rw [hv, twoCountry_linear_apply, hnashs]; ring
  rw [hLv] at h1
  rw [hLsv] at h2
  obtain ⟨δ1, hδ1, hW1⟩ := tariff_small_gain_of_deriv_pos h1 (by positivity)
  obtain ⟨δ2, hδ2, hW2⟩ := tariff_small_gain_of_deriv_pos h2 (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
  have hs1 : s ∈ Ioo 0 δ1 := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hs2 : s ∈ Ioo 0 δ2 := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  have e1 := hW1 s hs1
  have e2 := hW2 s hs2
  simp only [zero_smul, add_zero] at e1 e2
  exact ⟨e1, e2⟩

/-- Feenstra, Theorem (a), p. 317 and Figure 9.3: with the book's signs (`G̃_τ* < 0`: a foreign
tariff raises `p^w` and hurts home; `G̃*_τ < 0`), the improving direction of `bagwellStaiger_a`
lowers both tariffs, so the Pareto-improving region lies below and to the left of `N`; in
particular `N` is not efficient. -/
theorem bagwellStaiger_a_belowLeft {Gt Gts : ℝ × ℝ → ℝ} {L Ls : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ}
    (hG : HasFDerivAt Gt L N) (hGs : HasFDerivAt Gts Ls N) (hnash : L (1, 0) = 0)
    (hnashs : Ls (0, 1) = 0) (htot : L (0, 1) < 0) (htots : Ls (1, 0) < 0) :
    (∃ δ > (0 : ℝ), ∀ s ∈ Ioo (0 : ℝ) δ, (N + s • (Ls (1, 0), L (0, 1))).1 < N.1 ∧
      (N + s • (Ls (1, 0), L (0, 1))).2 < N.2 ∧ Gt N < Gt (N + s • (Ls (1, 0), L (0, 1))) ∧
      Gts N < Gts (N + s • (Ls (1, 0), L (0, 1)))) ∧ ¬ bagwellStaigerEfficient Gt Gts N := by
  obtain ⟨δ, hδ, h⟩ := bagwellStaiger_a hG hGs hnash hnashs htot.ne htots.ne
  have hmain : ∀ s ∈ Ioo 0 δ, (N + s • (Ls (1, 0), L (0, 1))).1 < N.1 ∧
      (N + s • (Ls (1, 0), L (0, 1))).2 < N.2 ∧ Gt N < Gt (N + s • (Ls (1, 0), L (0, 1))) ∧
      Gts N < Gts (N + s • (Ls (1, 0), L (0, 1))) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    refine ⟨?_, ?_, (h s hs).1, (h s hs).2⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith
  refine ⟨⟨δ, hδ, hmain⟩, fun hE => ?_⟩
  have hs : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨-, -, h1, h2⟩ := hmain (δ / 2) hs
  exact hE _ ⟨h1.le, h2.le, Or.inl h1⟩

/-- Feenstra, Theorem (a), p. 317: under the hypotheses of `bagwellStaiger_a` the Nash
equilibrium is not efficient. -/
theorem bagwellStaiger_a_not_efficient {Gt Gts : ℝ × ℝ → ℝ} {L Ls : ℝ × ℝ →L[ℝ] ℝ}
    {N : ℝ × ℝ} (hG : HasFDerivAt Gt L N) (hGs : HasFDerivAt Gts Ls N) (hnash : L (1, 0) = 0)
    (hnashs : Ls (0, 1) = 0) (htot : L (0, 1) ≠ 0) (htots : Ls (1, 0) ≠ 0) :
    ¬ bagwellStaigerEfficient Gt Gts N := by
  obtain ⟨δ, hδ, h⟩ := bagwellStaiger_a hG hGs hnash hnashs htot htots
  intro hE
  have hs : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := h (δ / 2) hs
  exact hE _ ⟨h1.le, h2.le, Or.inl h1⟩

/-- Feenstra, Theorem (a), p. 317, in terms of the underlying objectives. Let `G`, `G*` have
Fréchet derivatives `LG`, `LGs` at `(p^w(N), τ_N)`, `(p^w(N), τ*_N)` and `p^w` have Fréchet
derivative `LP` at `N`. If the Nash conditions (9.25) hold,
`G_p ∂p^w/∂τ + G_τ = 0` and `G*_p ∂p^w/∂τ* + G*_τ* = 0`, and terms of trade matter
(`G_p, G*_p, ∂p^w/∂τ, ∂p^w/∂τ*` nonzero), the Nash equilibrium is not efficient. -/
theorem bagwellStaiger_a_book {G Gs P : ℝ × ℝ → ℝ} {LG LGs LP : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ}
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hP : HasFDerivAt P LP N) (hnash : LG (1, 0) * LP (1, 0) + LG (0, 1) = 0)
    (hnashs : LGs (1, 0) * LP (0, 1) + LGs (0, 1) = 0) (hGp : LG (1, 0) ≠ 0)
    (hGsp : LGs (1, 0) ≠ 0) (ha : LP (1, 0) ≠ 0) (hb : LP (0, 1) ≠ 0) :
    ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) N := by
  obtain ⟨L, hL, hL1, hL2⟩ := bagwellStaiger_reducedForm_fderiv hG hP
  obtain ⟨Ls, hLs, hLs1, hLs2⟩ := bagwellStaiger_reducedForm_fderiv_foreign hGs hP
  refine bagwellStaiger_a_not_efficient hL hLs (by rw [hL1, hnash]) (by rw [hLs2, hnashs]) ?_ ?_
  · rw [hL2]; exact mul_ne_zero hGp hb
  · rw [hLs1]; exact mul_ne_zero hGsp ha

/-- Feenstra, p. 317: at the Nash equilibrium the iso-curves of `G̃` and `G̃*` are not tangent:
the cross-multiplied tangency condition `G̃_τ G̃*_τ* = G̃_τ* G̃*_τ` fails (`G̃_τ = 0` while
both terms-of-trade effects are nonzero). -/
theorem bagwellStaiger_nash_not_tangent {Gtτ Gtτs Gtsτ Gtsτs : ℝ} (hnash : Gtτ = 0)
    (htot : Gtτs ≠ 0) (htots : Gtsτ ≠ 0) :
    Gtτ * Gtsτs ≠ Gtτs * Gtsτ := by
  rw [hnash, zero_mul]
  exact (mul_ne_zero htot htots).symm

/-- Feenstra, p. 318, printed: "the terms of trade effect ... is included in (9.25) by the terms
`G̃_τ` and `G̃*_τ*`". False: at the Nash equilibrium `G̃_τ = G_p ∂p^w/∂τ + G_τ = 0`, whereas the
terms-of-trade term `G_p ∂p^w/∂τ` is nonzero when the world price responds to the tariff. The
terms of trade enter (9.25) through `G_p ∂p^w/∂τ` and `G*_p ∂p^w/∂τ*`; consequently Nash tariffs
violate the political first order condition, `G_τ ≠ 0`. -/
theorem bagwellStaiger_termsOfTrade_printed_false {Gp Gτ a : ℝ} (hnash : Gp * a + Gτ = 0)
    (hGp : Gp ≠ 0) (ha : a ≠ 0) : Gp * a + Gτ ≠ Gp * a ∧ Gτ ≠ 0 := by
  have h : Gp * a ≠ 0 := mul_ne_zero hGp ha
  refine ⟨by rw [hnash]; exact h.symm, fun h0 => h (by linarith)⟩

/-- Feenstra, (9.27), p. 318: substituting the reduced-form partials of (9.26)
(`G̃_τ = G_τ + G_p ∂p^w/∂τ`, `G̃_τ* = G_p ∂p^w/∂τ*`, `G̃*_τ = G*_p ∂p^w/∂τ`,
`G̃*_τ* = G*_τ* + G*_p ∂p^w/∂τ*`) into the tangency condition `G̃_τ/G̃_τ* = G̃*_τ/G̃*_τ*`
gives (9.27). -/
theorem equation_9_27 {Gtτ Gtτs Gtsτ Gtsτs Gp Gτ Gsp Gsτs a b : ℝ}
    (h1 : Gtτ = Gτ + Gp * a) (h2 : Gtτs = Gp * b) (h3 : Gtsτ = Gsp * a)
    (h4 : Gtsτs = Gsτs + Gsp * b) :
    Gtτ / Gtτs = Gtsτ / Gtsτs ↔ (Gτ + Gp * a) / (Gp * b) = (Gsp * a) / (Gsτs + Gsp * b) := by
  rw [h1, h2, h3, h4]

/-- Feenstra, (9.27), p. 318: at the politically optimal tariffs, `G_τ = G*_τ* = 0` (9.24), both
sides of (9.27) equal `(∂p^w/∂τ)/(∂p^w/∂τ*)`, so the tangency condition holds (given
`G_p, G*_p ≠ 0`). -/
theorem equation_9_27_politicalOptimum {Gp Gsp a b : ℝ} (hGp : Gp ≠ 0) (hGsp : Gsp ≠ 0) :
    (0 + Gp * a) / (Gp * b) = a / b ∧ (Gsp * a) / (0 + Gsp * b) = a / b := by
  constructor
  · rw [zero_add, mul_div_mul_left _ _ hGp]
  · rw [zero_add, mul_div_mul_left _ _ hGsp]

/-- Feenstra, Theorem (b) (Bagwell and Staiger 1999), p. 317: the political optimum is efficient.
Hypotheses (the substance of "politically optimal", (9.24)): at the world price `p^w_A` the home
tariff `τ_A` maximises `G(p^w_A, ·)` and the foreign tariff `τ*_A` maximises `G*(p^w_A, ·)`; and
the home objective falls, the foreign objective rises, in the world price of the home import.
Then no tariff pair Pareto dominates `A` for the reduced forms (9.26). The book's proof shows only
the tangency (9.27); see `bagwellStaiger_b_foc_printed_false`. -/
theorem bagwellStaiger_b {G Gs : ℝ → ℝ → ℝ} {P : ℝ × ℝ → ℝ} {A : ℝ × ℝ}
    (hH : ∀ τ, G (P A) τ ≤ G (P A) A.1) (hF : ∀ τs, Gs (P A) τs ≤ Gs (P A) A.2)
    (hGp : ∀ τ, StrictAnti fun p => G p τ) (hGsp : ∀ τs, StrictMono fun p => Gs p τs) :
    bagwellStaigerEfficient (fun x => G (P x) x.1) (fun x => Gs (P x) x.2) A := by
  rintro x ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  rcases lt_trichotomy (P x) (P A) with hlt | heq | hgt
  · have := hGsp x.2 hlt
    have := hF x.2
    simp only at *
    linarith
  · rw [heq] at h1 h2 h3
    have := hH x.1
    have := hF x.2
    rcases h3 with h3 | h3 <;> linarith
  · have := hGp x.1 hgt
    have := hH x.1
    simp only at *
    linarith

/-- Feenstra, (9.24), p. 316: if the objective is concave in the own tariff, the first order
condition `G_τ = 0` at `τ_A` gives a global maximum over tariffs. -/
theorem bagwellStaiger_politicalOptimum_isMax {f : ℝ → ℝ} {τA : ℝ}
    (hconc : ConcaveOn ℝ univ f) (hfoc : HasDerivAt f 0 τA) : ∀ τ, f τ ≤ f τA := by
  intro τ
  rcases lt_trichotomy τ τA with hlt | heq | hgt
  · have h := hconc.le_slope_of_hasDerivAt (mem_univ τ) (mem_univ τA) hlt hfoc
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith
  · rw [heq]
  · have h := hconc.slope_le_of_hasDerivAt (mem_univ τA) (mem_univ τ) hgt hfoc
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith

/-- Feenstra, Theorem (b), p. 317, from the first order conditions (9.24): if `G(p^w_A, ·)` and
`G*(p^w_A, ·)` are concave with `G_τ = 0` at `τ_A` and `G*_τ* = 0` at `τ*_A`, and `G` falls, `G*`
rises, in the world price, the political optimum is efficient. -/
theorem bagwellStaiger_b_of_concave {G Gs : ℝ → ℝ → ℝ} {P : ℝ × ℝ → ℝ} {A : ℝ × ℝ}
    (hconc : ConcaveOn ℝ univ (G (P A))) (hconcs : ConcaveOn ℝ univ (Gs (P A)))
    (hfoc : HasDerivAt (G (P A)) 0 A.1) (hfocs : HasDerivAt (Gs (P A)) 0 A.2)
    (hGp : ∀ τ, StrictAnti fun p => G p τ) (hGsp : ∀ τs, StrictMono fun p => Gs p τs) :
    bagwellStaigerEfficient (fun x => G (P x) x.1) (fun x => Gs (P x) x.2) A :=
  bagwellStaiger_b (bagwellStaiger_politicalOptimum_isMax hconc hfoc)
    (bagwellStaiger_politicalOptimum_isMax hconcs hfocs) hGp hGsp

/-- Feenstra, Theorem (b), p. 317: an instance. `G(p, τ) = -p - (τ - 1)²`,
`G*(p, τ*) = p - (τ* - 1)²` and `p^w(τ, τ*) = τ*/τ`; the political optimum `(1, 1)` is
efficient. -/
theorem bagwellStaiger_b_example :
    bagwellStaigerEfficient (fun x : ℝ × ℝ => -(x.2 / x.1) - (x.1 - 1) ^ 2)
      (fun x : ℝ × ℝ => x.2 / x.1 - (x.2 - 1) ^ 2) (1, 1) := by
  have h := bagwellStaiger_b (G := fun p τ => -p - (τ - 1) ^ 2)
    (Gs := fun p τs => p - (τs - 1) ^ 2) (P := fun x => x.2 / x.1) (A := (1, 1))
    (fun τ => by simp only; nlinarith [sq_nonneg (τ - 1)])
    (fun τs => by simp only; nlinarith [sq_nonneg (τs - 1)])
    (fun τ a b hab => by simp only; linarith) (fun τs a b hab => by simp only; linarith)
  exact h

/-- Feenstra, Theorem (b), p. 318, as proved in the book: the first order conditions (9.24) give
the tangency (9.27) but not efficiency. Counterexample with all the book's signs:
`G(p, τ) = -p + (τ - 1)²` and `G*(p, τ*) = p + (τ* - 1)²` (so `G_p < 0 < G*_p`),
`p^w(τ, τ*) = τ*/τ` (falling in `τ`, rising in `τ*`, as in (9.22)); at `A = (1, 1)`,
`G_τ = G*_τ* = 0`, yet `(2, 2)` raises both objectives. -/
theorem bagwellStaiger_b_foc_printed_false :
    ¬ (∀ (G Gs : ℝ → ℝ → ℝ) (P : ℝ × ℝ → ℝ) (A : ℝ × ℝ),
      HasDerivAt (G (P A)) 0 A.1 → HasDerivAt (Gs (P A)) 0 A.2 →
      (∀ τ, StrictAnti fun p => G p τ) → (∀ τs, StrictMono fun p => Gs p τs) →
      (∀ τs > 0, StrictAntiOn (fun τ => P (τ, τs)) (Ioi 0)) →
      (∀ τ > 0, StrictMonoOn (fun τs => P (τ, τs)) (Ioi 0)) →
      bagwellStaigerEfficient (fun x => G (P x) x.1) (fun x => Gs (P x) x.2) A) := by
  intro h
  have hd : HasDerivAt (fun τ : ℝ => (τ - 1) ^ 2) 0 1 := by
    have := ((hasDerivAt_id' (1 : ℝ)).sub_const 1).pow 2
    convert this using 1
    norm_num
  have hE := h (fun p τ => -p + (τ - 1) ^ 2) (fun p τs => p + (τs - 1) ^ 2)
    (fun x => x.2 / x.1) (1, 1) (by simpa using hd.const_add (-(1 / 1 : ℝ)))
    (by simpa using hd.const_add (1 / 1 : ℝ))
    (fun τ a b hab => by simp only; linarith) (fun τs a b hab => by simp only; linarith)
    (fun τs hτs a ha b hb hab => by
      simp only
      exact div_lt_div_of_pos_left hτs (mem_Ioi.1 ha) hab)
    (fun τ hτ a _ b _ hab => by
      simp only
      exact div_lt_div_of_pos_right hab hτ)
  apply hE (2, 2)
  refine ⟨?_, ?_, Or.inl ?_⟩ <;> norm_num

/-- Feenstra, (9.28), p. 319: with `m¹ ≠ 0`,
`p^{w0}(m¹ - m⁰) = p^{w1} m¹ - p^{w0} m⁰` if and only if `p^{w1} = p^{w0}`. -/
theorem equation_9_28 {pw0 pw1 m0 m1 : ℝ} (hm1 : m1 ≠ 0) :
    pw0 * (m1 - m0) = pw1 * m1 - pw0 * m0 ↔ pw1 = pw0 := by
  constructor
  · intro h
    have h' : (pw1 - pw0) * m1 = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd h0 hm1
  · intro h
    rw [h]
    ring

/-- Feenstra, (9.28), p. 319: Bagwell and Staiger's reciprocity, `p^{w0} Δm = Δm*`. With trade
balance abroad (`m*ⁱ = p^{wi} x*ⁱ`) and market clearing (`x*ⁱ = mⁱ`), tariff changes are
reciprocal if and only if they leave the world price unchanged (given `m¹ ≠ 0`). -/
theorem bagwellStaiger_reciprocity {pw0 pw1 m0 m1 xs0 xs1 ms0 ms1 : ℝ}
    (hTB0 : ms0 = pw0 * xs0) (hTB1 : ms1 = pw1 * xs1) (hx0 : xs0 = m0) (hx1 : xs1 = m1)
    (hm1 : m1 ≠ 0) : pw0 * (m1 - m0) = ms1 - ms0 ↔ pw1 = pw0 := by
  rw [hTB0, hTB1, hx0, hx1]
  exact equation_9_28 hm1

/-- Feenstra, p. 320 and Figure 9.4: reciprocal tariff cuts from the Nash equilibrium raise both
objectives. At `N`, the Nash conditions (9.25) `G_p ∂p^w/∂τ + G_τ = 0` with `G_p < 0`,
`∂p^w/∂τ < 0` force `G_τ < 0` (and likewise `G*_τ* < 0`), so with the world price held at its
Nash level (the locus PP), slightly lower tariffs raise both objectives. -/
theorem bagwellStaiger_reciprocity_gains {G Gs : ℝ → ℝ → ℝ} {P : ℝ × ℝ → ℝ} {N : ℝ × ℝ}
    {Gp Gτ Gsp Gsτs a b : ℝ} (hGτ : HasDerivAt (G (P N)) Gτ N.1)
    (hGsτs : HasDerivAt (Gs (P N)) Gsτs N.2) (hnash : Gp * a + Gτ = 0)
    (hnashs : Gsp * b + Gsτs = 0) (hGp : Gp < 0) (ha : a < 0) (hGsp : 0 < Gsp) (hb : 0 < b) :
    ∃ δ > 0, ∀ x : ℝ × ℝ, P x = P N → x.1 ∈ Ioo (N.1 - δ) N.1 → x.2 ∈ Ioo (N.2 - δ) N.2 →
      G (P N) N.1 < G (P x) x.1 ∧ Gs (P N) N.2 < Gs (P x) x.2 := by
  have hneg : Gτ < 0 := by nlinarith
  have hnegs : Gsτs < 0 := by nlinarith
  have h1 : HasDerivAt (fun s => G (P N) (N.1 - s)) (-Gτ) 0 :=
    HasDerivAt.comp_const_sub N.1 0 (by simpa using hGτ)
  have h2 : HasDerivAt (fun s => Gs (P N) (N.2 - s)) (-Gsτs) 0 :=
    HasDerivAt.comp_const_sub N.2 0 (by simpa using hGsτs)
  obtain ⟨δ1, hδ1, hW1⟩ := tariff_small_gain_of_deriv_pos h1 (by linarith)
  obtain ⟨δ2, hδ2, hW2⟩ := tariff_small_gain_of_deriv_pos h2 (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hx1 hx2 => ?_⟩
  have hs1 : N.1 - x.1 ∈ Ioo 0 δ1 :=
    ⟨by linarith [hx1.2], by linarith [hx1.1, min_le_left δ1 δ2]⟩
  have hs2 : N.2 - x.2 ∈ Ioo 0 δ2 :=
    ⟨by linarith [hx2.2], by linarith [hx2.1, min_le_right δ1 δ2]⟩
  have e1 := hW1 _ hs1
  have e2 := hW2 _ hs2
  simp only [sub_zero, sub_sub_cancel] at e1 e2
  rw [hx]
  exact ⟨e1, e2⟩

/-- Feenstra, p. 320: an instance of `bagwellStaiger_reciprocity_gains`. With
`p^w(τ, τ*) = τ*/τ`, `G(p, τ) = -p - (τ - 1)²/4` and `G*(p, τ*) = p - (τ* - 1)²/4`, the point
`N = (2, 2)` satisfies (9.25): `∂p^w/∂τ = -1/2`, `∂p^w/∂τ* = 1/2`, `G_τ = G*_τ* = -1/2`. -/
theorem bagwellStaiger_reciprocity_example :
    HasDerivAt ((fun p τ : ℝ => -p - (τ - 1) ^ 2 / 4) ((fun x : ℝ × ℝ => x.2 / x.1) (2, 2)))
      (-1 / 2) (2, 2).1 ∧
    HasDerivAt ((fun p τs : ℝ => p - (τs - 1) ^ 2 / 4) ((fun x : ℝ × ℝ => x.2 / x.1) (2, 2)))
      (-1 / 2) (2, 2).2 ∧
    HasDerivAt (fun τ : ℝ => 2 / τ) (-1 / 2) 2 ∧ HasDerivAt (fun τs : ℝ => τs / 2) (1 / 2) 2 ∧
    (-1 : ℝ) * (-1 / 2) + (-1 / 2) = 0 ∧ (1 : ℝ) * (1 / 2) + (-1 / 2) = 0 := by
  have hsq : HasDerivAt (fun τ : ℝ => (τ - 1) ^ 2 / 4) (1 / 2) 2 := by
    have := (((hasDerivAt_id' (2 : ℝ)).sub_const 1).pow 2).div_const 4
    convert this using 1; norm_num
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · convert (hsq.const_sub (-(2 / 2 : ℝ))) using 1
    norm_num
  · convert (hsq.const_sub (2 / 2 : ℝ)) using 1
    norm_num
  · have := (hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2
    convert this using 1
    · funext τ; simp [div_eq_mul_inv]
    · norm_num
  · convert (hasDerivAt_id' (2 : ℝ)).div_const 2 using 1

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Regional trade agreements: Levy (1997) (Feenstra, Ch. 9, pp. 321–327)

Two countries vote by median voter, first on a bilateral free-trade agreement and then on a
multilateral one, over which each bilateral partner has a veto. Country `i`'s median voter has
payoffs `uAᵢ` (autarky), `uBᵢ` (bilateral free trade) and `uMᵢ` (multilateral free trade).

* Voting paths (p. 322): `levyRejectValue` (rejecting the bilateral leads to the multilateral
  vote from autarky), `levyApproved`, `levyAfterBilateral`, `levyAccepts`, `levyPath3`, `levyPath4`;
  `levy_rejectValue_eq` (with `uAᵢ < uMᵢ` rejection yields multilateral free trade, path (1)),
  `levy_path4_excluded` (path (4) never occurs), `levy_bilateral_blocks_iff_path3` (the
  multilateral deal fails after a bilateral one only if both median voters weakly prefer the
  bilateral outcome).
* Median voter utility (pp. 322–325): `levyBudget`; `levy_revenue_convex` (a revenue function of
  the voter's own endowments is convex in the price); `levy_budget_subset_union` and
  `levy_medianVoterUtility_quasiconvex` (utility as a function of the price is quasi-convex);
  `levy_utility_quasiconvex_of_antitone` (composed with the integrated-equilibrium price `p(k_w)`,
  decreasing, it is quasi-convex in `k_w`); `levy_medianVoter_example`.
* Rejection sets (p. 325): `levyRejectionSet`, `levy_rejectionSet_convex`,
  `levy_rejectionSet_not_mem`, `levy_k12_between` (`k_a1 < k12 < k_a2`), `levy_rejectionSets_sides`
  and `levy_rejectionSets_disjoint` (bilateral gains for both ⇒ the rejection sets lie on opposite
  sides of `k12`).
* Theorem (Levy 1997) (a), p. 326: `levy_a_weak` (quasi-convex utilities: at least one median
  voter weakly gains from multilateral over bilateral free trade), `levyStrictQuasiconvex`,
  `levy_a` (strictly quasi-convex: for `k_w ≠ k12` at least one strictly gains),
  `levy_a_needs_strict` (with only quasi-convexity one voter can be indifferent while the other
  vetoes, so the bilateral blocks), `levy_a_no_stumblingBlock` (paths combined: under strict
  quasi-convexity the multilateral agreement is reached).
* Theorem (b), pp. 326–327: `levy_b_productVariety` (reduced-form variety gain plus a price loss
  gives path (3)) and `levy_b` (an instance).
-/

namespace Feenstra.PoliticalEconomy

open Set

/-- Feenstra, p. 322: the payoff of rejecting the bilateral agreement. Next period the two
countries vote from autarky on multilateral free trade, adopted if both median voters weakly
prefer it. -/
noncomputable def levyRejectValue (uA uM uA1 uM1 uA2 uM2 : ℝ) : ℝ :=
  if uA1 ≤ uM1 ∧ uA2 ≤ uM2 then uM else uA

/-- Feenstra, p. 322: after a bilateral agreement, the multilateral agreement is approved unless
one partner vetoes it (strictly prefers bilateral free trade). -/
abbrev levyApproved (uB1 uM1 uB2 uM2 : ℝ) : Prop := uB1 ≤ uM1 ∧ uB2 ≤ uM2

/-- Feenstra, p. 322: a median voter's payoff once the bilateral agreement is in place
(the bilateral phase is short, so only the final regime counts). -/
noncomputable def levyAfterBilateral (uB uM uB1 uM1 uB2 uM2 : ℝ) : ℝ :=
  if levyApproved uB1 uM1 uB2 uM2 then uM else uB

/-- Feenstra, p. 322: a median voter accepts the bilateral agreement if, anticipating the second
vote, it does at least as well as by rejecting. -/
def levyAccepts (uA uB uM uA1 uB1 uM1 uA2 uB2 uM2 : ℝ) : Prop :=
  levyRejectValue uA uM uA1 uM1 uA2 uM2 ≤ levyAfterBilateral uB uM uB1 uM1 uB2 uM2

/-- Feenstra, path (3), p. 322: both accept the bilateral agreement and both reject the
multilateral one. -/
def levyPath3 (uA1 uB1 uM1 uA2 uB2 uM2 : ℝ) : Prop :=
  levyAccepts uA1 uB1 uM1 uA1 uB1 uM1 uA2 uB2 uM2 ∧
    levyAccepts uA2 uB2 uM2 uA1 uB1 uM1 uA2 uB2 uM2 ∧ uM1 < uB1 ∧ uM2 < uB2

/-- Feenstra, path (4), p. 322: both accept the bilateral agreement, then one vetoes the
multilateral deal while the other strictly prefers it. -/
def levyPath4 (uA1 uB1 uM1 uA2 uB2 uM2 : ℝ) : Prop :=
  levyAccepts uA1 uB1 uM1 uA1 uB1 uM1 uA2 uB2 uM2 ∧
    levyAccepts uA2 uB2 uM2 uA1 uB1 uM1 uA2 uB2 uM2 ∧
    ((uM1 < uB1 ∧ uB2 < uM2) ∨ (uM2 < uB2 ∧ uB1 < uM1))

/-- Feenstra, p. 321: by assumption multilateral free trade beats autarky for both median voters,
so rejecting the bilateral agreement leads to multilateral free trade (path (1)). -/
theorem levy_rejectValue_eq {uA uM uA1 uM1 uA2 uM2 : ℝ} (h1 : uA1 < uM1) (h2 : uA2 < uM2) :
    levyRejectValue uA uM uA1 uM1 uA2 uM2 = uM := by
  unfold levyRejectValue
  rw [ite_eq_left ⟨h1.le, h2.le⟩]

/-- Feenstra, p. 322: path (4) never occurs. The median voter who would approve the multilateral
deal foresees the partner's veto and does better by rejecting the bilateral agreement
(multilateral free trade then follows, path (1)). -/
theorem levy_path4_excluded {uA1 uB1 uM1 uA2 uB2 uM2 : ℝ} (h1 : uA1 < uM1) (h2 : uA2 < uM2) :
    ¬ levyPath4 uA1 uB1 uM1 uA2 uB2 uM2 := by
  rintro ⟨hacc1, hacc2, hcase⟩
  unfold levyAccepts at hacc1 hacc2
  rw [levy_rejectValue_eq h1 h2] at hacc1 hacc2
  unfold levyAfterBilateral at hacc1 hacc2
  rcases hcase with ⟨hv, hp⟩ | ⟨hv, hp⟩
  · have hna : ¬ levyApproved uB1 uM1 uB2 uM2 := fun h => absurd h.1 (not_le.2 hv)
    rw [ite_eq_right hna] at hacc2
    linarith
  · have hna : ¬ levyApproved uB1 uM1 uB2 uM2 := fun h => absurd h.2 (not_le.2 hv)
    rw [ite_eq_right hna] at hacc1
    linarith

/-- Feenstra, p. 322: if both median voters accept the bilateral agreement and the multilateral
deal is then not approved, both weakly prefer bilateral to multilateral free trade (path (3), up
to ties). -/
theorem levy_bilateral_blocks_iff_path3 {uA1 uB1 uM1 uA2 uB2 uM2 : ℝ} (h1 : uA1 < uM1)
    (h2 : uA2 < uM2) (hacc1 : levyAccepts uA1 uB1 uM1 uA1 uB1 uM1 uA2 uB2 uM2)
    (hacc2 : levyAccepts uA2 uB2 uM2 uA1 uB1 uM1 uA2 uB2 uM2)
    (hna : ¬ levyApproved uB1 uM1 uB2 uM2) : uM1 ≤ uB1 ∧ uM2 ≤ uB2 := by
  unfold levyAccepts at hacc1 hacc2
  rw [levy_rejectValue_eq h1 h2] at hacc1 hacc2
  unfold levyAfterBilateral at hacc1 hacc2
  rw [ite_eq_right hna] at hacc1 hacc2
  exact ⟨hacc1, hacc2⟩

/-- Feenstra, p. 322 and Figure 9.5: the median voter's budget set at the relative price `p` of
good 1, consumption `c = (c₀, c₁) ≥ 0` with `c₀ + p c₁ ≤ g(p)`, where `g(p)` is the income
from the voter's own endowments. -/
def levyBudget (g : ℝ → ℝ) (p : ℝ) : Set (ℝ × ℝ) :=
  {c | 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.1 + p * c.2 ≤ g p}

/-- Feenstra, Figure 9.5, p. 323: the revenue `g(p) = max {y₀ + p y₁ : y ∈ Y}` from the median
voter's own production set `Y` (the "median voter PPF") is convex in the price. -/
theorem levy_revenue_convex {Y : Set (ℝ × ℝ)} {g : ℝ → ℝ}
    (hg : ∀ p, IsGreatest ((fun y : ℝ × ℝ => y.1 + p * y.2) '' Y) (g p)) :
    ConvexOn ℝ univ g := by
  refine ⟨convex_univ, fun p1 _ p2 _ a b ha hb hab => ?_⟩
  obtain ⟨y, hy, hyg⟩ := (hg (a • p1 + b • p2)).1
  have h1 := (hg p1).2 ⟨y, hy, rfl⟩
  have h2 := (hg p2).2 ⟨y, hy, rfl⟩
  simp only [smul_eq_mul] at hyg h1 h2 ⊢
  rw [← hyg]
  have e : y.1 + (a * p1 + b * p2) * y.2 = a * (y.1 + p1 * y.2) + b * (y.1 + p2 * y.2) := by
    have : y.1 = (a + b) * y.1 := by rw [hab, one_mul]
    linear_combination this
  rw [e]
  nlinarith

/-- Feenstra, pp. 322–323: with convex income `g`, every bundle affordable at a convex combination
of two prices is affordable at one of them. -/
theorem levy_budget_subset_union {g : ℝ → ℝ} {s : Set ℝ} (hg : ConvexOn ℝ s g) {p1 p2 a b : ℝ}
    (hp1 : p1 ∈ s) (hp2 : p2 ∈ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    levyBudget g (a * p1 + b * p2) ⊆ levyBudget g p1 ∪ levyBudget g p2 := by
  rintro c ⟨hc1, hc2, hc⟩
  have hconv := hg.2 hp1 hp2 ha hb hab
  simp only [smul_eq_mul] at hconv
  by_contra hcon
  simp only [mem_union, levyBudget, Set.mem_ofPred_eq, not_or, not_and, not_le] at hcon
  have e1 := hcon.1 hc1 hc2
  have e2 := hcon.2 hc1 hc2
  have e : c.1 + (a * p1 + b * p2) * c.2 = a * (c.1 + p1 * c.2) + b * (c.1 + p2 * c.2) := by
    have : c.1 = (a + b) * c.1 := by rw [hab, one_mul]
    linear_combination this
  have : a * g p1 + b * g p2 < a * (c.1 + p1 * c.2) + b * (c.1 + p2 * c.2) := by
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
  linarith

/-- Feenstra, p. 325: the median voter's utility as a function of the price, `U(p)`, the best
utility in the budget set, is quasi-convex when income is convex in the price. -/
theorem levy_medianVoterUtility_quasiconvex {u : ℝ × ℝ → ℝ} {g U : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hU : ∀ p ∈ s, IsGreatest (u '' levyBudget g p) (U p)) : QuasiconvexOn ℝ s U := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hs, fun p1 hp1 p2 hp2 a b ha hb hab => ?_⟩
  have hp : a • p1 + b • p2 ∈ s := hs hp1 hp2 ha hb hab
  obtain ⟨c, hc, hcU⟩ := (hU _ hp).1
  simp only [smul_eq_mul] at hc hcU ⊢
  rw [← hcU]
  rcases levy_budget_subset_union hg hp1 hp2 ha hb hab hc with h | h
  · exact le_max_of_le_left ((hU p1 hp1).2 ⟨c, h, rfl⟩)
  · exact le_max_of_le_right ((hU p2 hp2).2 ⟨c, h, rfl⟩)

/-- Feenstra, p. 325: if `U` is quasi-convex in the price and the integrated-equilibrium price
`p(k_w)` is decreasing in the world capital/labour ratio (good 1 labour-intensive, p. 323), the
median voter's utility `U(p(k_w))` is quasi-convex in `k_w`. -/
theorem levy_utility_quasiconvex_of_antitone {U pk : ℝ → ℝ} {S K : Set ℝ}
    (hU : QuasiconvexOn ℝ S U) (hK : Convex ℝ K) (hpk : AntitoneOn pk K)
    (hmaps : MapsTo pk K S) : QuasiconvexOn ℝ K (fun k => U (pk k)) := by
  rw [quasiconvexOn_iff_le_max] at hU ⊢
  refine ⟨hK, fun k1 hk1 k2 hk2 a b ha hb hab => ?_⟩
  have hk : a • k1 + b • k2 ∈ K := hK hk1 hk2 ha hb hab
  have hseg : a • k1 + b • k2 ∈ uIcc k1 k2 := by
    rw [← segment_eq_uIcc]
    exact ⟨a, b, ha, hb, hab, rfl⟩
  have hpseg : pk (a • k1 + b • k2) ∈ segment ℝ (pk k1) (pk k2) := by
    rw [segment_eq_uIcc]
    rcases le_total k1 k2 with h12 | h12
    · rw [uIcc_of_le h12] at hseg
      rw [uIcc_of_ge (hpk hk1 hk2 h12)]
      exact ⟨hpk hk hk2 hseg.2, hpk hk1 hk hseg.1⟩
    · rw [uIcc_of_ge h12] at hseg
      rw [uIcc_of_le (hpk hk2 hk1 h12)]
      exact ⟨hpk hk hk1 hseg.2, hpk hk2 hk hseg.1⟩
  obtain ⟨a', b', ha', hb', hab', he⟩ := hpseg
  have := hU.2 (hmaps hk1) (hmaps hk2) ha' hb' hab'
  rw [he] at this
  exact this

/-- Feenstra, p. 325: a non-vacuity instance. The median voter can produce one unit of either
good (`Y = {(1, 0), (0, 1)}`), so income is `g(p) = max(1, p)`; with utility from the numeraire
only, `U(p) = g(p)`, and `U` is quasi-convex in the price. -/
theorem levy_medianVoter_example :
    (∀ p, IsGreatest ((fun y : ℝ × ℝ => y.1 + p * y.2) '' {((1 : ℝ), (0 : ℝ)), (0, 1)})
      (max 1 p)) ∧
    (∀ p ∈ Ioi (0 : ℝ), IsGreatest ((fun c : ℝ × ℝ => c.1) '' levyBudget (fun q => max 1 q) p)
      (max 1 p)) ∧
    QuasiconvexOn ℝ (Ioi (0 : ℝ)) (fun p : ℝ => max 1 p) := by
  have hY : ∀ p, IsGreatest ((fun y : ℝ × ℝ => y.1 + p * y.2) '' {((1 : ℝ), (0 : ℝ)), (0, 1)})
      (max 1 p) := by
    intro p
    refine ⟨?_, ?_⟩
    · rcases le_total 1 p with h | h
      · exact ⟨(0, 1), by simp, by simp [max_eq_right h]⟩
      · exact ⟨(1, 0), by simp, by simp [max_eq_left h]⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl
      · simp
      · simp
  have hg : ConvexOn ℝ univ (fun q : ℝ => max 1 q) := levy_revenue_convex hY
  have hB : ∀ p ∈ Ioi (0 : ℝ),
      IsGreatest ((fun c : ℝ × ℝ => c.1) '' levyBudget (fun q => max 1 q) p) (max 1 p) := by
    intro p hp
    have hp' : (0 : ℝ) < p := hp
    refine ⟨⟨(max 1 p, 0), ⟨le_max_of_le_left zero_le_one, le_refl _, by simp⟩, rfl⟩, ?_⟩
    rintro _ ⟨c, ⟨hc1, hc2, hc⟩, rfl⟩
    simp only at hc ⊢
    nlinarith
  refine ⟨hY, hB, levy_medianVoterUtility_quasiconvex (u := fun c => c.1) (convex_Ioi 0)
    (hg.subset (subset_univ _) (convex_Ioi 0)) hB⟩

/-- Feenstra, p. 325: the median voter's rejection set, the integrated capital/labour ratios at
which free trade would leave the voter worse off than in autarky (endowment ratio `ka`). -/
def levyRejectionSet (K : Set ℝ) (U : ℝ → ℝ) (ka : ℝ) : Set ℝ := {k ∈ K | U k < U ka}

/-- Feenstra, p. 325: the rejection set of a quasi-convex utility is convex (an interval). -/
theorem levy_rejectionSet_convex {K : Set ℝ} {U : ℝ → ℝ} (hU : QuasiconvexOn ℝ K U) (ka : ℝ) :
    Convex ℝ (levyRejectionSet K U ka) :=
  hU.convex_lt (U ka)

/-- Feenstra, p. 325: the country's own endowment ratio is not in its rejection set. -/
theorem levy_rejectionSet_not_mem (K : Set ℝ) (U : ℝ → ℝ) (ka : ℝ) :
    ka ∉ levyRejectionSet K U ka := fun h => lt_irrefl _ h.2

/-- Feenstra, p. 325: the bilateral capital/labour ratio `k12 = (K₁ + K₂)/(L₁ + L₂)` lies strictly
between the two countries' ratios when `K₁/L₁ < K₂/L₂`. -/
theorem levy_k12_between {K1 K2 L1 L2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (h : K1 / L1 < K2 / L2) :
    K1 / L1 < (K1 + K2) / (L1 + L2) ∧ (K1 + K2) / (L1 + L2) < K2 / L2 := by
  rw [div_lt_div_iff₀ hL1 hL2] at h
  constructor
  · rw [div_lt_div_iff₀ hL1 (by linarith)]
    nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hL2]
    nlinarith

/-- A quasi-convex function on a convex subset of `ℝ` lies below the larger of its values at the
endpoints of any interval. -/
theorem levy_quasiconvexOn_between {K : Set ℝ} {U : ℝ → ℝ} (hU : QuasiconvexOn ℝ K U) {x y z : ℝ}
    (hx : x ∈ K) (hz : z ∈ K) (hxy : x ≤ y) (hyz : y ≤ z) : U y ≤ max (U x) (U z) := by
  have hc := hU (max (U x) (U z))
  have hoc := hc.ordConnected
  exact (hoc.out ⟨hx, le_max_left _ _⟩ ⟨hz, le_max_right _ _⟩ ⟨hxy, hyz⟩).2

/-- Feenstra, p. 325 and Figure 9.7: if both median voters strictly gain from bilateral free trade
(`U₁(k_a1) < U₁(k12)`, `U₂(k_a2) < U₂(k12)`) with `k_a1 < k12 < k_a2`, country 1's rejection set
lies below `k12` and country 2's above it. -/
theorem levy_rejectionSets_sides {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 : ℝ}
    (hU1 : QuasiconvexOn ℝ K U1) (hU2 : QuasiconvexOn ℝ K U2) (hka1 : ka1 ∈ K) (hka2 : ka2 ∈ K)
    (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 < U1 k12) (hb2 : U2 ka2 < U2 k12) :
    levyRejectionSet K U1 ka1 ⊆ Iio k12 ∧ levyRejectionSet K U2 ka2 ⊆ Ioi k12 := by
  constructor
  · rintro r ⟨hr, hrU⟩
    by_contra hcon
    have hcon : k12 ≤ r := not_lt.1 hcon
    have := levy_quasiconvexOn_between hU1 hka1 hr h1.le hcon
    rw [max_eq_left hrU.le] at this
    linarith
  · rintro r ⟨hr, hrU⟩
    by_contra hcon
    have hcon : r ≤ k12 := not_lt.1 hcon
    have := levy_quasiconvexOn_between hU2 hr hka2 hcon h2.le
    rw [max_eq_right hrU.le] at this
    linarith

/-- Feenstra, p. 325: bilateral free trade can benefit both median voters only if their rejection
sets are disjoint (with `k12` outside both). -/
theorem levy_rejectionSets_disjoint {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 : ℝ}
    (hU1 : QuasiconvexOn ℝ K U1) (hU2 : QuasiconvexOn ℝ K U2) (hka1 : ka1 ∈ K) (hka2 : ka2 ∈ K)
    (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 < U1 k12) (hb2 : U2 ka2 < U2 k12) :
    Disjoint (levyRejectionSet K U1 ka1) (levyRejectionSet K U2 ka2) ∧
      k12 ∉ levyRejectionSet K U1 ka1 ∪ levyRejectionSet K U2 ka2 := by
  obtain ⟨hs1, hs2⟩ := levy_rejectionSets_sides hU1 hU2 hka1 hka2 h1 h2 hb1 hb2
  refine ⟨Set.disjoint_left.2 fun r hr1 hr2 => ?_, ?_⟩
  · have a := hs1 hr1
    have b := hs2 hr2
    simp only [mem_Iio, mem_Ioi] at a b
    linarith
  · rintro (h | h)
    · exact lt_irrefl _ (mem_Iio.1 (hs1 h))
    · exact lt_irrefl _ (mem_Ioi.1 (hs2 h))

/-- Feenstra, Theorem (Levy 1997) (a), p. 326, with quasi-convex utilities: if both median voters
strictly gain from bilateral free trade, at least one weakly gains in moving on to multilateral
free trade, whatever the world ratio `k_w`. -/
theorem levy_a_weak {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 kw : ℝ}
    (hU1 : QuasiconvexOn ℝ K U1) (hU2 : QuasiconvexOn ℝ K U2) (hka1 : ka1 ∈ K) (hka2 : ka2 ∈ K)
    (hkw : kw ∈ K) (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 < U1 k12)
    (hb2 : U2 ka2 < U2 k12) : U1 k12 ≤ U1 kw ∨ U2 k12 ≤ U2 kw := by
  rcases le_total k12 kw with h | h
  · left
    rcases le_max_iff.1 (levy_quasiconvexOn_between hU1 hka1 hkw h1.le h) with h' | h'
    · exact absurd h' (not_le.2 hb1)
    · exact h'
  · right
    rcases le_max_iff.1 (levy_quasiconvexOn_between hU2 hkw hka2 h h2.le) with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hb2)

/-- Strict quasi-convexity on a subset of `ℝ`: strictly below the larger endpoint value inside any
interval. -/
def levyStrictQuasiconvex (K : Set ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x ∈ K, ∀ z ∈ K, ∀ y, x < y → y < z → U y < max (U x) (U z)

/-- Feenstra, Theorem (Levy 1997) (a), p. 326: with strictly quasi-convex median-voter utilities
`U₁(k_w)`, `U₂(k_w)`, if both median voters (weakly) gain from bilateral free trade, with
`k_a1 < k12 < k_a2`, then for every multilateral world ratio `k_w ≠ k12` at least one median
voter strictly gains in moving from bilateral to multilateral free trade (country 1 if
`k_w > k12`, country 2 if `k_w < k12`). -/
theorem levy_a {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 kw : ℝ}
    (hU1 : levyStrictQuasiconvex K U1) (hU2 : levyStrictQuasiconvex K U2) (hka1 : ka1 ∈ K)
    (hka2 : ka2 ∈ K) (hkw : kw ∈ K) (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 ≤ U1 k12)
    (hb2 : U2 ka2 ≤ U2 k12) (hne : kw ≠ k12) : U1 k12 < U1 kw ∨ U2 k12 < U2 kw := by
  rcases lt_or_gt_of_ne hne with h | h
  · right
    rcases lt_max_iff.1 (hU2 kw hkw ka2 hka2 k12 h h2) with h' | h'
    · exact h'
    · exact absurd h' (not_lt.2 hb2)
  · left
    rcases lt_max_iff.1 (hU1 ka1 hka1 kw hkw k12 h1 h) with h' | h'
    · exact absurd h' (not_lt.2 hb1)
    · exact h'

/-- Feenstra, Theorem (a), p. 326: strictness matters. With only quasi-convex utilities
(`U₁(k) = min(k, 1)`, `U₂(k) = -k`, `k_a1 = 0`, `k12 = 1`, `k_w = 2`, `k_a2 = 3`) both median
voters prefer multilateral free trade to autarky and accept the bilateral agreement, but
median voter 1 is indifferent between bilateral and multilateral free trade while median
voter 2 vetoes: the bilateral agreement blocks multilateral free trade. -/
theorem levy_a_needs_strict :
    QuasiconvexOn ℝ univ (fun k : ℝ => min k 1) ∧ QuasiconvexOn ℝ univ (fun k : ℝ => -k) ∧
    min (0 : ℝ) 1 < min 1 1 ∧ -(3 : ℝ) < -1 ∧ min (0 : ℝ) 1 < min 2 1 ∧ -(3 : ℝ) < -2 ∧
    levyAccepts (min 0 1) (min 1 1) (min 2 1) (min 0 1) (min 1 1) (min 2 1) (-3) (-1) (-2) ∧
    levyAccepts (-3) (-1) (-2) (min 0 1) (min 1 1) (min 2 1) (-3) (-1) (-2) ∧
    ¬ levyApproved (min 1 1) (min 2 1) (-1) (-2) := by
  have hna : ¬ levyApproved (min (1 : ℝ) 1) (min 2 1) (-1) (-2) := fun h => by
    have := h.2; norm_num at this
  have hr : levyRejectValue (min (0 : ℝ) 1) (min 2 1) (min 0 1) (min 2 1) (-3) (-2) =
      min 2 1 := levy_rejectValue_eq (by norm_num) (by norm_num)
  have hr2 : levyRejectValue (-3 : ℝ) (-2) (min 0 1) (min 2 1) (-3) (-2) = -2 :=
    levy_rejectValue_eq (by norm_num) (by norm_num)
  refine ⟨MonotoneOn.quasiconvexOn (fun _ _ _ _ h => min_le_min_right 1 h) convex_univ,
    AntitoneOn.quasiconvexOn (fun _ _ _ _ h => neg_le_neg h) convex_univ, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, hna⟩
  · unfold levyAccepts levyAfterBilateral
    rw [hr, ite_eq_right hna]
    norm_num
  · unfold levyAccepts levyAfterBilateral
    rw [hr2, ite_eq_right hna]
    norm_num

/-- Feenstra, Theorem (Levy 1997) (a) and p. 326: under a Heckscher–Ohlin structure where the
median voters' utilities `Uᵢ(k_w)` are strictly quasi-convex, a bilateral agreement is never a
stumbling block. If multilateral free trade beats autarky for both (`Uᵢ(k_ai) < Uᵢ(k_w)`) and
both accept the bilateral agreement, the multilateral agreement is then approved. -/
theorem levy_a_no_stumblingBlock {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 kw : ℝ}
    (hU1 : levyStrictQuasiconvex K U1) (hU2 : levyStrictQuasiconvex K U2) (hka1 : ka1 ∈ K)
    (hka2 : ka2 ∈ K) (hkw : kw ∈ K) (h1 : ka1 < k12) (h2 : k12 < ka2)
    (hM1 : U1 ka1 < U1 kw) (hM2 : U2 ka2 < U2 kw)
    (hacc1 : levyAccepts (U1 ka1) (U1 k12) (U1 kw) (U1 ka1) (U1 k12) (U1 kw) (U2 ka2) (U2 k12)
      (U2 kw))
    (hacc2 : levyAccepts (U2 ka2) (U2 k12) (U2 kw) (U1 ka1) (U1 k12) (U1 kw) (U2 ka2) (U2 k12)
      (U2 kw)) :
    levyApproved (U1 k12) (U1 kw) (U2 k12) (U2 kw) := by
  by_contra hna
  obtain ⟨e1, e2⟩ := levy_bilateral_blocks_iff_path3 hM1 hM2 hacc1 hacc2 hna
  by_cases hk : kw = k12
  · subst hk
    exact hna ⟨le_refl _, le_refl _⟩
  · rcases levy_a hU1 hU2 hka1 hka2 hkw h1 h2 (by linarith) (by linarith) hk with h | h
    · linarith
    · linarith

/-- Feenstra, Theorem (b), pp. 326–327, in reduced form. Countries 1 and 2 are identical, so the
bilateral agreement doubles product variety (`φ(n) → φ(2n)`) at an unchanged price; adding the
labour-abundant country 3 brings no new varieties but lowers the relative price of the
labour-intensive good, a loss `h(k) - h(k_w) > 0` for each median voter, smaller than the variety
gain (so the variety gain is positive). Then both median voters gain from bilateral and from
multilateral free trade relative to autarky, but lose going from bilateral to multilateral:
path (3) occurs and the multilateral deal is not approved. -/
theorem levy_b_productVariety {φn φ2n hk hkw : ℝ} (hloss : hkw < hk)
    (hsmall : hk - hkw < φ2n - φn) :
    φn + hk < φ2n + hk ∧ φn + hk < φ2n + hkw ∧ φ2n + hkw < φ2n + hk ∧
    levyPath3 (φn + hk) (φ2n + hk) (φ2n + hkw) (φn + hk) (φ2n + hk) (φ2n + hkw) ∧
    ¬ levyApproved (φ2n + hk) (φ2n + hkw) (φ2n + hk) (φ2n + hkw) := by
  have hAM : φn + hk < φ2n + hkw := by linarith
  have hMB : φ2n + hkw < φ2n + hk := by linarith
  have hna : ¬ levyApproved (φ2n + hk) (φ2n + hkw) (φ2n + hk) (φ2n + hkw) :=
    fun h => absurd h.1 (not_le.2 hMB)
  have hacc : levyAccepts (φn + hk) (φ2n + hk) (φ2n + hkw) (φn + hk) (φ2n + hk) (φ2n + hkw)
      (φn + hk) (φ2n + hk) (φ2n + hkw) := by
    unfold levyAccepts levyAfterBilateral
    rw [levy_rejectValue_eq hAM hAM, ite_eq_right hna]
    exact hMB.le
  exact ⟨by linarith, hAM, hMB, ⟨hacc, hacc, hMB, hMB⟩, hna⟩

/-- Feenstra, Theorem (Levy 1997) (b), p. 326: it is possible that both median voters gain from
bilateral and from multilateral free trade relative to autarky but lose from multilateral relative
to bilateral free trade (variety gain `1`, price loss `1/2`). -/
theorem levy_b :
    ∃ uA uB uM : ℝ, uA < uB ∧ uA < uM ∧ uM < uB ∧ levyPath3 uA uB uM uA uB uM ∧
      ¬ levyApproved uB uM uB uM := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := levy_b_productVariety (φn := 1) (φ2n := 2) (hk := 0)
    (hkw := -1 / 2) (by norm_num) (by norm_num)
  exact ⟨_, _, _, h1, h2, h3, h4, h5⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Political economy of foreign investment in China (Feenstra, Ch. 9, pp. 327–334)

Branstetter–Feenstra (2002): utility (9.30) `U = d₀ + γ/(γ - 1) D^{(γ-1)/γ}` over a CES aggregate
`D` of `N_h` home (state-owned) varieties, `N_f - M` imported varieties and `M` varieties made by
multinationals in China; elasticities `σ > 1` (varieties) and `γ` (aggregate), with `σ > γ`.

* `chinaPriceIndex`, `china_priceIndex_rpow`: the CES price index `P = Q^{1/(1-σ)}` with
  `Q = Σ nⱼ pⱼ^{1-σ}`, so `P^{1-σ} = Q`.
* `equation_9_30_demand`: with `dⱼ = pⱼ^{-σ} P^{σ-γ}` the marginal utility of a variety equals its
  price, `D^{-1/γ} · D^{1/σ} dⱼ^{-1/σ} = pⱼ` at `D = P^{-γ}`; `equation_9_30_aggregate`: these
  demands give `D = P^{-γ}`.
* `china_markupProfit`: price `σ c/(σ - 1)` gives profit `(p - c) d = p d/σ`; `china_pm_lt_pf`
  (`p_m < p_f ⇔ c_m < c_f + t`); `china_revenue_rpow` (`p · p^{-σ} X = p^{1-σ} X`).
* `chinaEntryGap`, `equation_9_31`: entry iff `(1 - τ) p_m d_m/σ - F ≥ p_f d_f/σ`, written with the
  price index.
* `china_dM_dtau`: when (9.31) holds with equality along `M(τ)`, `dM/dτ < 0`;
  `china_importPrice_deriv`, `china_dM_dt`: along `M(t)`, `dM/dt > 0` (asserted on p. 330; proved
  here for `σ > 1`, `σ > γ`, `F > 0`, `p_m < p_f`, `M ≤ N_f`); instances `china_entry_example_tau`,
  `china_entry_example_t`.
* `chinaObjective` (9.32); `equation_9_33_separable` (the sum (9.33) over provinces moves only
  through province `i` when `τᵢ` changes); `china_foc` (the first order condition
  `∂G/∂M = -M π_m/(∂M/∂τ)`, p. 331).
* `china_eta_sign` (`η = α(σ - 1)(γ - 1)/(σ - γ)` has the sign of `γ - 1`) and
  `china_table_9_2_alpha` (the recovery `α = (α(σ - 1))/σ - 1` reproduces `α̂ ≈ 0.24`, `0.34`,
  `β̂ - α̂ = 1.42` and the "one-seventh" ratio).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, (9.30b), p. 328: the CES price index `P = Q^{1/(1-σ)}` with
`Q = N_h p_h^{1-σ} + (N_f - M) p_f^{1-σ} + M p_m^{1-σ}`. -/
noncomputable def chinaPriceIndex (σ Q : ℝ) : ℝ := Q ^ (1 / (1 - σ))

/-- Feenstra, (9.30b), p. 328: `P^{1-σ} = Q`. -/
theorem china_priceIndex_rpow {σ Q : ℝ} (hσ : 1 < σ) (hQ : 0 < Q) :
    chinaPriceIndex σ Q ^ (1 - σ) = Q := by
  unfold chinaPriceIndex
  rw [← Real.rpow_mul hQ.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]

/-- Feenstra, (9.30), p. 328: CES demand. With `dⱼ = pⱼ^{-σ} P^{σ-γ}` and `D = P^{-γ}`, the
marginal utility of a variety, `dU/dD · ∂D/∂dⱼ = D^{-1/γ} · D^{1/σ} dⱼ^{-1/σ}`, equals its
price. -/
theorem equation_9_30_demand {σ γ P p : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hP : 0 < P) (hp : 0 < p) :
    (P ^ (-γ)) ^ (-1 / γ) * (P ^ (-γ)) ^ (1 / σ) * (p ^ (-σ) * P ^ (σ - γ)) ^ (-1 / σ) = p := by
  rw [← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hP.le]
  have e1 : -σ * (-1 / σ) = 1 := by field_simp
  have e2 : -γ * (-1 / γ) + -γ * (1 / σ) + (σ - γ) * (-1 / σ) = 0 := by field_simp; ring
  calc P ^ (-γ * (-1 / γ)) * P ^ (-γ * (1 / σ)) * (p ^ (-σ * (-1 / σ)) * P ^ ((σ - γ) * (-1 / σ)))
      = p ^ (-σ * (-1 / σ)) * P ^ (-γ * (-1 / γ) + -γ * (1 / σ) + (σ - γ) * (-1 / σ)) := by
        rw [Real.rpow_add hP, Real.rpow_add hP]; ring
    _ = p := by rw [e1, e2, Real.rpow_one, Real.rpow_zero, mul_one]

/-- Feenstra, (9.30b), p. 328: a single variety's term in the aggregate. With
`dⱼ = pⱼ^{-σ} P^{σ-γ}`, `dⱼ^{(σ-1)/σ} = pⱼ^{1-σ} P^{(σ-γ)(σ-1)/σ}`. -/
theorem china_variety_term {σ γ P p : ℝ} (hσ : 0 < σ) (hP : 0 < P) (hp : 0 < p) :
    (p ^ (-σ) * P ^ (σ - γ)) ^ ((σ - 1) / σ) = p ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp.le,
    ← Real.rpow_mul hP.le]
  congr 2
  · field_simp
    ring
  · ring

/-- Feenstra, (9.30b), p. 328: the CES demands `dⱼ = pⱼ^{-σ} P^{σ-γ}` aggregate to
`D = [N_h d_h^{(σ-1)/σ} + (N_f - M) d_f^{(σ-1)/σ} + M d_m^{(σ-1)/σ}]^{σ/(σ-1)} = P^{-γ}`, where
`P` is the price index. -/
theorem equation_9_30_aggregate {σ γ Nh Nf M ph pf pm : ℝ} (hσ : 1 < σ) (hph : 0 < ph)
    (hpf : 0 < pf) (hpm : 0 < pm)
    (hQ : 0 < Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) + M * pm ^ (1 - σ)) :
    (Nh * (ph ^ (-σ) * chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) +
        M * pm ^ (1 - σ)) ^ (σ - γ)) ^ ((σ - 1) / σ) +
      (Nf - M) * (pf ^ (-σ) * chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) +
        M * pm ^ (1 - σ)) ^ (σ - γ)) ^ ((σ - 1) / σ) +
      M * (pm ^ (-σ) * chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) +
        M * pm ^ (1 - σ)) ^ (σ - γ)) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)) =
    chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) + M * pm ^ (1 - σ)) ^ (-γ) := by
  set Q := Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) + M * pm ^ (1 - σ) with hQdef
  set P := chinaPriceIndex σ Q with hPdef
  have hσ0 : 0 < σ := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hQ _
  rw [china_variety_term hσ0 hP hph, china_variety_term hσ0 hP hpf, china_variety_term hσ0 hP hpm]
  have hsum : Nh * (ph ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ)) +
      (Nf - M) * (pf ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ)) +
      M * (pm ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ)) =
      P ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ) := by
    rw [hPdef, china_priceIndex_rpow hσ hQ, hQdef]
    ring
  rw [hsum, ← Real.rpow_add hP, ← Real.rpow_mul hP.le]
  congr 1
  have : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, p. 329: markup pricing. With price `p = σ c/(σ - 1)` and `σ > 1`, profit per variety
is `(p - c) d = p d/σ`. -/
theorem china_markupProfit {σ c d : ℝ} (hσ : 1 < σ) :
    (σ * c / (σ - 1) - c) * d = (σ * c / (σ - 1)) * d / σ := by
  have h1 : σ - 1 ≠ 0 := by linarith
  have h2 : σ ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, p. 329: with markup pricing over `c_m` and `c_f + t`, multinationals undercut
imports, `p_m < p_f`, if and only if `c_m < c_f + t`. -/
theorem china_pm_lt_pf {σ cm cf t : ℝ} (hσ : 1 < σ) :
    σ * cm / (σ - 1) < σ * (cf + t) / (σ - 1) ↔ cm < cf + t := by
  have h : 0 < σ - 1 := by linarith
  rw [div_lt_div_iff_of_pos_right h]
  constructor
  · intro hlt; nlinarith
  · intro hlt; nlinarith

/-- Revenue per variety with CES demand: `p · (p^{-σ} X) = p^{1-σ} X`. -/
theorem china_revenue_rpow {σ p X : ℝ} (hp : 0 < p) : p * (p ^ (-σ) * X) = p ^ (1 - σ) * X := by
  rw [← mul_assoc, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]

/-- Feenstra, (9.31), p. 330: the gain from entering as a multinational rather than exporting,
`(1 - τ) p_m d_m/σ - F - p_f d_f/σ`. -/
noncomputable def chinaEntryGap (σ τ F pm dm pf df : ℝ) : ℝ :=
  (1 - τ) * (pm * dm) / σ - F - pf * df / σ

/-- Feenstra, (9.31), p. 330: a foreign firm enters iff `(1 - τ)π_m - F ≥ π_f` with
`π_j = p_j d_j/σ`. With CES demands `dⱼ = pⱼ^{-σ} P^{σ-γ}`, the entry gap is
`((1 - τ) p_m^{1-σ} - p_f^{1-σ}) P^{σ-γ}/σ - F`. -/
theorem equation_9_31 {σ γ τ F pm pf P : ℝ} (hpm : 0 < pm) (hpf : 0 < pf) :
    ((1 - τ) * (pm * (pm ^ (-σ) * P ^ (σ - γ))) / σ - F ≥ pf * (pf ^ (-σ) * P ^ (σ - γ)) / σ ↔
      0 ≤ chinaEntryGap σ τ F pm (pm ^ (-σ) * P ^ (σ - γ)) pf (pf ^ (-σ) * P ^ (σ - γ))) ∧
    chinaEntryGap σ τ F pm (pm ^ (-σ) * P ^ (σ - γ)) pf (pf ^ (-σ) * P ^ (σ - γ)) =
      ((1 - τ) * pm ^ (1 - σ) - pf ^ (1 - σ)) * P ^ (σ - γ) / σ - F := by
  refine ⟨?_, ?_⟩
  · unfold chinaEntryGap
    constructor <;> intro h <;> linarith
  · unfold chinaEntryGap
    rw [china_revenue_rpow hpm, china_revenue_rpow hpf]
    ring

/-- Feenstra, p. 330: `P^{σ-γ} = Q^{-(σ-γ)/(σ-1)}` for the price index `P = Q^{1/(1-σ)}`. -/
theorem china_priceIndex_pow {σ γ Q : ℝ} (hσ : 1 < σ) (hQ : 0 < Q) :
    chinaPriceIndex σ Q ^ (σ - γ) = Q ^ (-((σ - γ) / (σ - 1))) := by
  unfold chinaPriceIndex
  rw [← Real.rpow_mul hQ.le]
  congr 1
  have : 1 - σ ≠ 0 := by linarith
  have : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, p. 330: entry falls with the profit tax. Write `a_j = p_j^{1-σ}`, `e = (σ-γ)/(σ-1)`
and `Q(M) = N_h a_h + N_f a_f + M (a_m - a_f)` (so `P^{σ-γ} = Q^{-e}`). Suppose the zero-profit
entry condition (9.31) holds with equality along a differentiable `M(τ)`:
`((1 - τ) a_m - a_f) Q(M(τ))^{-e}/σ - F = 0`. With `σ > 1`, `σ > γ`, `F > 0`, `a_m > a_f > 0`
(i.e. `p_m < p_f`) and `Q > 0`, `dM/dτ = -a_m Q/(e A (a_m - a_f)) < 0`, where
`A = (1 - τ) a_m - a_f > 0`. -/
theorem china_dM_dtau {M : ℝ → ℝ} {τ0 Mτ σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ) (hσγ : γ < σ)
    (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : 0 < Nh * ah + Nf * af + M τ0 * (am - af))
    (hzero : ∀ᶠ τ in 𝓝 τ0, ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0)
    (hM : HasDerivAt M Mτ τ0) :
    0 < (1 - τ0) * am - af ∧
    Mτ = -am * (Nh * ah + Nf * af + M τ0 * (am - af)) /
      ((σ - γ) / (σ - 1) * ((1 - τ0) * am - af) * (am - af)) ∧ Mτ < 0 := by
  set e := (σ - γ) / (σ - 1) with he
  set Q := Nh * ah + Nf * af + M τ0 * (am - af) with hQdef
  set A := (1 - τ0) * am - af with hA
  have hσ0 : 0 < σ := by linarith
  have he0 : 0 < e := div_pos (by linarith) (by linarith)
  have hR : 0 < Q ^ (-e) := Real.rpow_pos_of_pos hQ _
  have hA0 : 0 < A := by
    have h0 := hzero.self_of_nhds
    have : A * Q ^ (-e) / σ = F := by rw [hA, hQdef]; linarith
    have hpos : 0 < A * Q ^ (-e) / σ := by rw [this]; exact hF
    have := (div_pos_iff_of_pos_right hσ0).1 hpos
    exact (pos_iff_pos_of_mul_pos this).2 hR
  -- differentiate the zero-profit condition
  have h1 : HasDerivAt (fun τ => (1 - τ) * am - af) (-am) τ0 := by
    have := (((hasDerivAt_id' τ0).const_sub 1).mul_const am).sub_const af
    simpa using this
  have h2 : HasDerivAt (fun τ => Nh * ah + Nf * af + M τ * (am - af)) (Mτ * (am - af)) τ0 :=
    (hM.mul_const (am - af)).const_add _
  have h3 : HasDerivAt (fun τ => (Nh * ah + Nf * af + M τ * (am - af)) ^ (-e))
      (-e * Q ^ (-e - 1) * (Mτ * (am - af))) τ0 :=
    have hr : HasDerivAt (fun q : ℝ => q ^ (-e)) (-e * Q ^ (-e - 1)) Q :=
      Real.hasDerivAt_rpow_const (Or.inl hQ.ne')
    hr.comp (h₂ := fun q : ℝ => q ^ (-e)) τ0 h2
  have h4 := ((h1.mul h3).div_const σ).sub_const F
  have h5 : HasDerivAt (fun τ => ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-e) / σ - F) 0 τ0 :=
    (hasDerivAt_const τ0 (0 : ℝ)).congr_of_eventuallyEq hzero
  have h := h4.unique h5
  rw [Real.rpow_sub_one hQ.ne'] at h
  have hkey : -am * Q + A * (-e) * (Mτ * (am - af)) = 0 := by
    have hσne : σ ≠ 0 := hσ0.ne'
    have hRne : Q ^ (-e) ≠ 0 := hR.ne'
    field_simp at h
    have : Q ^ (-e) * (-am * Q + A * (-e) * (Mτ * (am - af))) = 0 := by
      rw [hA]; linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · exact h0
  have hden : 0 < e * A * (am - af) := by
    have := sub_pos.2 hamf
    positivity
  have hformula : Mτ = -am * Q / (e * A * (am - af)) := by
    rw [eq_div_iff hden.ne']
    linarith
  refine ⟨hA0, hformula, ?_⟩
  rw [hformula]
  exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- Feenstra, p. 329: the CES import price term `a_f(t) = (μ(c_f + t))^{1-σ}` (markup `μ`) falls
with the specific tariff: its derivative is `(1 - σ)(μ(c_f + t))^{-σ} μ < 0` for `σ > 1`. -/
theorem china_importPrice_deriv {σ μ cf t : ℝ} (hσ : 1 < σ) (hμ : 0 < μ) (hc : 0 < cf + t) :
    HasDerivAt (fun s => (μ * (cf + s)) ^ (1 - σ)) ((1 - σ) * (μ * (cf + t)) ^ (1 - σ - 1) * μ) t ∧
      (1 - σ) * (μ * (cf + t)) ^ (1 - σ - 1) * μ < 0 := by
  have hp : 0 < μ * (cf + t) := mul_pos hμ hc
  refine ⟨?_, ?_⟩
  · have hin : HasDerivAt (fun s => μ * (cf + s)) μ t := by
      simpa using ((hasDerivAt_id' t).const_add cf).const_mul μ
    exact (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).comp t hin
  · have : 0 < (μ * (cf + t)) ^ (1 - σ - 1) := Real.rpow_pos_of_pos hp _
    have h1 : 1 - σ < 0 := by linarith
    have := mul_neg_of_neg_of_pos h1 this
    exact mul_neg_of_neg_of_pos this hμ

/-- Feenstra, p. 330: entry rises with the tariff. With the import term `a_f(t)` decreasing
(`a_f' < 0`, `china_importPrice_deriv`) and `Q(M, t) = N_h a_h + (N_f - M) a_f(t) + M a_m`,
suppose (9.31) holds with equality along a differentiable `M(t)`:
`((1 - τ) a_m - a_f(t)) Q(M(t), t)^{-e}/σ - F = 0`. With `σ > 1`, `σ > γ`, `F > 0`,
`a_m > a_f`, `Q > 0` and `M ≤ N_f`, `dM/dt > 0`. -/
theorem china_dM_dt {M af : ℝ → ℝ} {t0 Mt af' σ γ τ F Nh ah Nf am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hamf : af t0 < am) (haf' : af' < 0)
    (hMN : M t0 ≤ Nf) (hQ : 0 < Nh * ah + (Nf - M t0) * af t0 + M t0 * am)
    (hzero : ∀ᶠ t in 𝓝 t0, ((1 - τ) * am - af t) *
      (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0)
    (hM : HasDerivAt M Mt t0) (hafd : HasDerivAt af af' t0) : 0 < Mt := by
  set e := (σ - γ) / (σ - 1) with he
  set Q := Nh * ah + (Nf - M t0) * af t0 + M t0 * am with hQdef
  set A := (1 - τ) * am - af t0 with hA
  have hσ0 : 0 < σ := by linarith
  have he0 : 0 < e := div_pos (by linarith) (by linarith)
  have hR : 0 < Q ^ (-e) := Real.rpow_pos_of_pos hQ _
  have hA0 : 0 < A := by
    have h0 := hzero.self_of_nhds
    have : A * Q ^ (-e) / σ = F := by rw [hA, hQdef]; linarith
    have hpos : 0 < A * Q ^ (-e) / σ := by rw [this]; exact hF
    have := (div_pos_iff_of_pos_right hσ0).1 hpos
    exact (pos_iff_pos_of_mul_pos this).2 hR
  have h1 : HasDerivAt (fun t => (1 - τ) * am - af t) (-af') t0 := by
    simpa using hafd.const_sub ((1 - τ) * am)
  have h2 : HasDerivAt (fun t => Nh * ah + (Nf - M t) * af t + M t * am)
      ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am) t0 := by
    have := ((hM.const_sub Nf).mul hafd).const_add (Nh * ah) |>.add (hM.mul_const am)
    convert this using 1
  have h3 : HasDerivAt (fun t => (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-e))
      (-e * Q ^ (-e - 1) * ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am)) t0 :=
    have hr : HasDerivAt (fun q : ℝ => q ^ (-e)) (-e * Q ^ (-e - 1)) Q :=
      Real.hasDerivAt_rpow_const (Or.inl hQ.ne')
    hr.comp (h₂ := fun q : ℝ => q ^ (-e)) t0 h2
  have h4 := ((h1.mul h3).div_const σ).sub_const F
  have h5 : HasDerivAt (fun t => ((1 - τ) * am - af t) *
      (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-e) / σ - F) 0 t0 :=
    (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hzero
  have h := h4.unique h5
  rw [Real.rpow_sub_one hQ.ne'] at h
  have hkey : -af' * Q + A * (-e) * ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am) = 0 := by
    have hσne : σ ≠ 0 := hσ0.ne'
    have hRne : Q ^ (-e) ≠ 0 := hR.ne'
    field_simp at h
    have : Q ^ (-e) * (-af' * Q + A * (-e) * ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am)) =
        0 := by
      rw [hA]; linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · exact h0
  -- `e A (a_m - a_f) M' = -a_f' Q - e A (N_f - M) a_f'`, and both terms on the right are positive
  have hlin : e * A * (am - af t0) * Mt = -af' * Q - e * A * ((Nf - M t0) * af') := by
    linear_combination (-1 : ℝ) * hkey
  have hrhs : 0 < -af' * Q - e * A * ((Nf - M t0) * af') := by
    have h1 : 0 < -af' * Q := mul_pos (by linarith) hQ
    have h2 : (Nf - M t0) * af' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) haf'.le
    have h3 : 0 ≤ e * A := (mul_pos he0 hA0).le
    nlinarith
  have hc : 0 < e * A * (am - af t0) := by
    have := sub_pos.2 hamf
    positivity
  by_contra hcon
  have hcon : Mt ≤ 0 := not_lt.1 hcon
  nlinarith

/-- Feenstra, p. 330: non-vacuity of `china_dM_dtau`. With `σ = 2`, `γ = 1` (so `e = 1`),
`F = 1/8`, `N_h = 0`, `N_f = 1`, `a_f = 1`, `a_m = 2`, the entry condition holds with equality
along `M(τ) = 3 - 8τ`, and the formula gives `dM/dτ = -8`. -/
theorem china_entry_example_tau :
    (∀ᶠ τ in 𝓝 (0 : ℝ), ((1 - τ) * 2 - 1) * (0 * 0 + 1 * 1 + (3 - 8 * τ) * (2 - 1)) ^
      (-(((2 : ℝ) - 1) / (2 - 1))) / 2 - 1 / 8 = 0) ∧
    HasDerivAt (fun τ : ℝ => 3 - 8 * τ) (-8) 0 ∧
    (-8 : ℝ) = -2 * (0 * 0 + 1 * 1 + (3 - 8 * 0) * (2 - 1)) /
      ((2 - 1) / (2 - 1) * ((1 - 0) * 2 - 1) * (2 - 1)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with τ hτ
    have h : (4 : ℝ) - 8 * τ ≠ 0 := by linarith
    have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
    have hb : (0 : ℝ) * 0 + 1 * 1 + (3 - 8 * τ) * (2 - 1) = 4 - 8 * τ := by ring
    rw [e, Real.rpow_neg_one, hb, show (1 - τ) * 2 - 1 = (4 - 8 * τ) / 4 by ring,
      div_mul_eq_mul_div, mul_inv_cancel₀ h]
    norm_num
  · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 8).const_sub 3

/-- Feenstra, p. 330: non-vacuity of `china_dM_dt`. With `σ = 2`, `γ = 1`, `τ = 0`, `F = 1/6`,
`N_h = 0`, `N_f = 2`, `a_m = 2` and the import term `a_f(t) = 1/(1 + t)`, the entry condition
holds with equality along `M(t) = 3 - 2/(1 + 2t)` (`M(0) = 1 ≤ N_f`), and `dM/dt = 4 > 0`. -/
theorem china_entry_example_t :
    (∀ᶠ t in 𝓝 (0 : ℝ), ((1 - 0) * 2 - 1 / (1 + t)) *
      (0 * 0 + (2 - (3 - 2 / (1 + 2 * t))) * (1 / (1 + t)) + (3 - 2 / (1 + 2 * t)) * 2) ^
      (-(((2 : ℝ) - 1) / (2 - 1))) / 2 - 1 / 6 = 0) ∧
    HasDerivAt (fun t : ℝ => 3 - 2 / (1 + 2 * t)) 4 0 ∧
    HasDerivAt (fun t : ℝ => 1 / (1 + t)) (-1) 0 ∧ (0 : ℝ) < 4 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · filter_upwards [eventually_gt_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)] with t ht
    have hu : (1 : ℝ) + t ≠ 0 := by linarith
    have hv : (1 : ℝ) + 2 * t ≠ 0 := by linarith
    have hQ : 0 * 0 + (2 - (3 - 2 / (1 + 2 * t))) * (1 / (1 + t)) + (3 - 2 / (1 + 2 * t)) * 2 =
        3 * (1 + 2 * t) / (1 + t) := by
      field_simp
      ring
    have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
    have hA : (1 - 0) * 2 - 1 / (1 + t) = (1 + 2 * t) / (1 + t) := by field_simp; ring
    rw [hQ, e, Real.rpow_neg_one, hA, inv_div, div_mul_div_comm,
      show (1 + 2 * t) * (1 + t) = 3⁻¹ * (3 * (1 + 2 * t) * (1 + t)) by ring,
      show (1 + t) * (3 * (1 + 2 * t)) = 3 * (1 + 2 * t) * (1 + t) by ring,
      mul_div_assoc, div_self (mul_ne_zero (mul_ne_zero three_ne_zero hv) hu)]
    norm_num
  · have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).inv (by norm_num)
    convert (h.const_mul 2).const_sub 3 using 1
    · funext t; simp [div_eq_mul_inv]
    · norm_num
  · have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).inv (by norm_num)
    convert h using 1
    · funext t; simp
    · norm_num

/-- Feenstra, (9.32), p. 330: a province's objective, consumer welfare with weight `α`, profits of
state-owned firms with weight `β`, rents `M τ π_m` from multinationals and tariff revenue
`(N_f - M) t d_f`. -/
def chinaObjective (α β U Nh πh M τ πm Nf t df : ℝ) : ℝ :=
  α * U + β * (Nh * πh) + M * τ * πm + (Nf - M) * t * df

/-- Feenstra, (9.33), p. 330: the joint objective `Σᵢ Gᵢ[Mᵢ(τᵢ, t), τᵢ, t]` is additively separable
across provinces (no trade between provinces), so changing province `i`'s tax `τᵢ` moves only
`Gᵢ`: the derivative of the sum in `τᵢ` is that of `Gᵢ`. -/
theorem equation_9_33_separable {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (G : ι → ℝ → ℝ) (τv : ι → ℝ) {g' : ℝ} (h : HasDerivAt (G i) g' (τv i)) :
    HasDerivAt (fun x => ∑ j ∈ s, G j (Function.update τv i x j)) g' (τv i) := by
  have hfun : (fun x => ∑ j ∈ s, G j (Function.update τv i x j)) =
      fun x => G i x + ∑ j ∈ s.erase i, G j (τv j) := by
    funext x
    rw [← Finset.add_sum_erase s _ hi, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]
  exact h.add_const _

/-- Feenstra, p. 331: the first order condition for the profit tax. Write the provincial objective
as `G(M, τ) = H(M) + τ R(M)`, where `R(M) = M π_m` is the multinationals' profit base (τ enters
(9.32) only through the rent `M τ π_m`), so `∂G/∂M = H'(M) + τ R'(M)`. If `τ₀` is a critical
point of `τ ↦ G(M(τ), τ)` and `∂M/∂τ ≠ 0`, then `∂G/∂M = -M π_m/(∂M/∂τ)`. -/
theorem china_foc {H R M : ℝ → ℝ} {τ0 H' R' M' : ℝ} (hH : HasDerivAt H H' (M τ0))
    (hR : HasDerivAt R R' (M τ0)) (hM : HasDerivAt M M' τ0) (hM' : M' ≠ 0)
    (hfoc : HasDerivAt (fun τ => H (M τ) + τ * R (M τ)) 0 τ0) :
    H' + τ0 * R' = -R (M τ0) / M' := by
  have h1 : HasDerivAt (fun τ => H (M τ) + τ * R (M τ))
      (H' * M' + (1 * R (M τ0) + τ0 * (R' * M'))) τ0 :=
    (hH.comp τ0 hM).add ((hasDerivAt_id' τ0).mul (hR.comp τ0 hM))
  have h := h1.unique hfoc
  rw [eq_div_iff hM']
  linarith

/-- Feenstra, p. 331: with `α > 0`, `σ > 1` and `σ > γ > 0`, the coefficient
`η = α(σ - 1)(γ - 1)/(σ - γ)` on the wage premium in (9.34) is positive if `γ > 1` and negative
if `γ < 1` ("of ambiguous sign"); the coefficient `α(σ - 1)` is positive. -/
theorem china_eta_sign {α σ γ : ℝ} (hα : 0 < α) (hσ : 1 < σ) (hσγ : γ < σ) :
    (1 < γ → 0 < α * (σ - 1) * (γ - 1) / (σ - γ)) ∧
    (γ < 1 → α * (σ - 1) * (γ - 1) / (σ - γ) < 0) ∧ 0 < α * (σ - 1) := by
  have h1 : 0 < σ - 1 := by linarith
  have h2 : 0 < σ - γ := by linarith
  refine ⟨fun hγ => div_pos (mul_pos (mul_pos hα h1) (by linarith)) h2,
    fun hγ => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hα h1) (by linarith)) h2,
    mul_pos hα h1⟩

/-- Feenstra, pp. 333–334 and Table 9.2: recovering `α` from the Table 9.1 coefficients
`α(σ - 1)` and `σ`. Weighted TSLS: `3.62/(15.9 - 1) ≈ 0.243` (reported `0.24`); TSLS:
`2.19/(7.4 - 1) ≈ 0.342` (reported `0.34`); `β̂ - α̂ = 1.66 - 0.24 = 1.42`; and
`α̂/β̂ = 0.24/1.66 ≈ 0.145`, about one-seventh (`0.143`). -/
theorem china_table_9_2_alpha :
    (0.24 : ℝ) < 3.62 / (15.9 - 1) ∧ 3.62 / (15.9 - 1) < (0.245 : ℝ) ∧
    (0.34 : ℝ) < 2.19 / (7.4 - 1) ∧ 2.19 / (7.4 - 1) < (0.345 : ℝ) ∧
    (1.66 : ℝ) - 0.24 = 1.42 ∧ |(0.24 : ℝ) / 1.66 - 1 / 7| < 0.003 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [abs_lt]
  constructor <;> norm_num

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problem 9.4 and Empirical Exercise 9.2 (Feenstra, Ch. 9, pp. 336–337)

* `problem_9_4`: from `m(p^w τ) = x*(p^w/τ*)` with `m' < 0 < x*'`, the four inequalities (9.22):
  `∂p^w/∂τ < 0 < ∂p/∂τ` and `∂p^w/∂τ* > 0 > ∂p*/∂τ*` (from `equation_9_22_tau` and
  `equation_9_22_tauStar`).
* Empirical Exercise 9.2 (the analytic part of the hint): `empiricalExercise_9_2_taylor` (for the
  quadratic `f(α, β) = [(α - β) - (ᾱ - β̄)]²` the second-order Taylor expansion about the means is
  exact, with `f_αα = f_ββ = 2`, `f_αβ = -2`); `empiricalExercise_9_2_variance`
  (`var(α - β) = σ_α² + σ_β² - 2 cov(α, β)`, from Mathlib's `variance_sub`);
  `empiricalExercise_9_2_alpha_gradient` (for `α = a/(σ - 1)`, recovered from the coefficients
  `a = α(σ - 1)` and `σ`, the partial derivatives used in the delta-method variance).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology MeasureTheory ProbabilityTheory

/-- Feenstra, Problem 9.4, p. 336: the world price `p^w(τ, τ*)` defined by
`m(p^w τ) = x*(p^w/τ*)`, with `m' < 0` and `x*' > 0`, satisfies the inequalities (9.22):
`∂p^w/∂τ < 0`, `∂p/∂τ = p^w + τ ∂p^w/∂τ > 0`, `∂p^w/∂τ* > 0` and
`∂p*/∂τ* = (τ* ∂p^w/∂τ* - p^w)/τ*² < 0`. -/
theorem problem_9_4 {m xs : ℝ → ℝ} {pw : ℝ → ℝ → ℝ} {τ τs m' x' a b : ℝ}
    (hclear1 : ∀ᶠ s in 𝓝 τ, m (pw s τs * s) = xs (pw s τs / τs))
    (hclear2 : ∀ᶠ s in 𝓝 τs, m (pw τ s * τ) = xs (pw τ s / s))
    (ha : HasDerivAt (fun s => pw s τs) a τ) (hb : HasDerivAt (fun s => pw τ s) b τs)
    (hm : HasDerivAt m m' (pw τ τs * τ)) (hx : HasDerivAt xs x' (pw τ τs / τs))
    (hm' : m' < 0) (hx' : 0 < x') (hpw : 0 < pw τ τs) (hτ : 0 < τ) (hτs : 0 < τs) :
    a < 0 ∧ 0 < pw τ τs + τ * a ∧ 0 < b ∧ (b * τs - pw τ τs * 1) / τs ^ 2 < 0 := by
  obtain ⟨-, h1, h2⟩ :=
    equation_9_22_tau (P := fun s => pw s τs) hclear1 ha hm hx hm' hx' hpw hτ hτs
  obtain ⟨-, h3, h4⟩ :=
    equation_9_22_tauStar (Q := fun s => pw τ s) hclear2 hb hm hx hm' hx' hpw hτ hτs
  exact ⟨h1, h2, h3, h4⟩

/-- Feenstra, Empirical Exercise 9.2 (hint), p. 337: for `f(α, β) = [(α - β) - (ᾱ - β̄)]²` the
second-order Taylor expansion about `(ᾱ, β̄)` is exact: `f(ᾱ, β̄) = f_α = f_β = 0` there and
`f = ½ f_αα (α - ᾱ)² + ½ f_ββ (β - β̄)² + f_αβ (α - ᾱ)(β - β̄)` with `f_αα = f_ββ = 2`,
`f_αβ = -2`. -/
theorem empiricalExercise_9_2_taylor (α β αbar βbar : ℝ) :
    ((α - β) - (αbar - βbar)) ^ 2 =
      1 / 2 * 2 * (α - αbar) ^ 2 + 1 / 2 * 2 * (β - βbar) ^ 2 + (-2) * (α - αbar) * (β - βbar) := by
  ring

/-- Feenstra, Empirical Exercise 9.2 (hint), p. 337: `var(α - β) = σ_α² + σ_β² - 2 cov(α, β)` for
square-integrable estimators (Mathlib's `variance_sub`). -/
theorem empiricalExercise_9_2_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ] = Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by
  rw [variance_sub hX hY]
  ring

/-- Feenstra, Empirical Exercise 9.2, p. 337: `α` is recovered from the Table 9.1 coefficients
`a = α(σ - 1)` and `σ` as `α = a/(σ - 1)`. Its partial derivatives are `∂α/∂a = 1/(σ - 1)` and
`∂α/∂σ = -a/(σ - 1)²`, so the delta-method variance is
`σ_a²/(σ - 1)² + a² σ_σ²/(σ - 1)⁴ - 2 a cov(a, σ)/(σ - 1)³`. -/
theorem empiricalExercise_9_2_alpha_gradient {a σ va vs c : ℝ} (hσ : σ ≠ 1) :
    HasDerivAt (fun x => x / (σ - 1)) (1 / (σ - 1)) a ∧
    HasDerivAt (fun s => a / (s - 1)) (-a / (σ - 1) ^ 2) σ ∧
    (1 / (σ - 1)) ^ 2 * va + (-a / (σ - 1) ^ 2) ^ 2 * vs +
        2 * (1 / (σ - 1)) * (-a / (σ - 1) ^ 2) * c =
      va / (σ - 1) ^ 2 + a ^ 2 * vs / (σ - 1) ^ 4 - 2 * a * c / (σ - 1) ^ 3 := by
  have h1 : σ - 1 ≠ 0 := sub_ne_zero.2 hσ
  refine ⟨?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using (hasDerivAt_id' a).div_const (σ - 1)
  · have h := ((hasDerivAt_id' σ).sub_const 1).inv h1
    have h2 := h.const_mul a
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp
  · field_simp
    ring

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The median voter's tariff from primitives (Feenstra, Chapter 9, pp. 301–303)

The module `MedianVoter` takes factor prices, import supply, demand and GDP as differentiable
functions of the import price, with the envelope property `G′(p) = y(p)`, and the tariff `τ(s)` of
(9.5) as differentiable. Here these are derived from the equilibrium conditions.

* Factor prices from zero profits: `medianVoter_rental_falls_of_laborIntensive_import_solved`,
  `medianVoter_rental_rises_of_capitalIntensive_import_solved`,
  `medianVoter_tariff_pos_of_laborIntensive_import_solved`,
  `medianVoter_tariff_neg_of_capitalIntensive_import_solved`.
* Production side: `MedianVoterProduction` (zero profits and full employment at given product
  prices). `medianVoterProduction_gdp` (`p·y = wL + rK`), `medianVoterProduction_supply_mono` (the
  law of supply), `medianVoterProduction_hasDerivAt` (factor prices and outputs are differentiable,
  and GDP satisfies the envelope property), `medianVoterProduction_exists`.
* Demand side: `MedianVoterDemand` (`U″ < 0`), `medianVoterDemand_hasDerivAt` (`d′ = 1/U″ < 0`).
* (9.3): `equation_9_3_solved`, `equation_9_3_solved_capital`, with `m′(p) < 0` derived.
* (9.4): `medianVoter_optimalTariff_pos_solved` (labour-intensive import: the median voter's tariff
  is positive), `medianVoter_optimalTariff_neg_solved` (capital-intensive import: negative);
  instance `medianVoter_optimalTariff_example` (Cobb–Douglas technologies, quadratic utility).
* (9.5): `equation_9_5_solved`, `equation_9_5_exists`, instance `equation_9_5_exists_instance`.
-/

namespace Feenstra.PoliticalEconomy

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Feenstra.TwoSectorModels
open Filter Topology Set

variable {M : TwoByTwo}

/-- Feenstra, p. 303, factor prices solved from zero profits: if the import is the labour-intensive
good `0` (price `s`) and good `1` is the numeraire, then along any positive factor prices that break
even near `p` the rental is differentiable and `dr/dp < 0`. Neither differentiability nor continuity
of `w`, `r` is assumed. -/
theorem medianVoter_rental_falls_of_laborIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = s)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = 1) :
    ∃ w' r' : ℝ, HasDerivAt w w' p ∧ HasDerivAt r r' p ∧ r' < 0 := by
  obtain ⟨hw, hr⟩ := hpos.self_of_nhds
  obtain ⟨cw, cr⟩ := zeroProfit_path_continuousAt hM hFI hpos hzp0 hzp1 continuousAt_id
    continuousAt_const
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hw hr (zeroProfitDet_pos hM hFI hw hr).ne'
    cw cr hzp0 hzp1 (hasDerivAt_id' p) (hasDerivAt_const p 1)
  exact ⟨_, _, h1, h2, medianVoter_rental_falls_of_laborIntensive_import hM hFI hp hw hr h1 h2
    hzp0 hzp1⟩

/-- Feenstra, p. 303, factor prices solved from zero profits: if the import is the
capital-intensive good `1` (price `s`) and good `0` is the numeraire, the rental is differentiable
and `dr/dp > 0`. -/
theorem medianVoter_rental_rises_of_capitalIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = 1)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = s) :
    ∃ w' r' : ℝ, HasDerivAt w w' p ∧ HasDerivAt r r' p ∧ 0 < r' := by
  obtain ⟨hw, hr⟩ := hpos.self_of_nhds
  obtain ⟨cw, cr⟩ := zeroProfit_path_continuousAt hM hFI hpos hzp0 hzp1 continuousAt_const
    continuousAt_id
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hw hr (zeroProfitDet_pos hM hFI hw hr).ne'
    cw cr hzp0 hzp1 (hasDerivAt_const p 1) (hasDerivAt_id' p)
  exact ⟨_, _, h1, h2, medianVoter_rental_rises_of_capitalIntensive_import hM hFI hp hw hr h1 h2
    hzp0 hzp1⟩

/-- Feenstra, p. 303, factor prices solved: with a labour-intensive import, `ρᵐ < 1` and `m′ < 0`,
the derivative `r′` exists and the tariff (9.4) is positive. The version that also derives `m′ < 0`
is `medianVoter_optimalTariff_pos_solved`. -/
theorem medianVoter_tariff_pos_of_laborIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p ρ K m' : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = s)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = 1) (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) :
    ∃ r' : ℝ, HasDerivAt r r' p ∧ 0 < (1 - ρ) * r' * K / m' := by
  obtain ⟨-, r', -, h1, h2⟩ :=
    medianVoter_rental_falls_of_laborIntensive_import_solved hM hFI hp hpos hzp0 hzp1
  exact ⟨r', h1, ((equation_9_4_sign hρ hK hm).1).2 h2⟩

/-- Feenstra, p. 303, factor prices solved: with a capital-intensive import, `ρᵐ < 1` and
`m′ < 0`, the derivative `r′` exists and the tariff (9.4) is negative. -/
theorem medianVoter_tariff_neg_of_capitalIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p ρ K m' : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = 1)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = s) (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) :
    ∃ r' : ℝ, HasDerivAt r r' p ∧ (1 - ρ) * r' * K / m' < 0 := by
  obtain ⟨-, r', -, h1, h2⟩ :=
    medianVoter_rental_rises_of_capitalIntensive_import_solved hM hFI hp hpos hzp0 hzp1
  exact ⟨r', h1, ((equation_9_4_sign hρ hK hm).2).2 h2⟩

/-- Competitive production at product prices `(p₀, p₁)` in the 2 × 2 model with endowments `L`, `K`
(Feenstra, p. 302 and Chapter 1): positive factor prices `(w, r)`, nonnegative outputs `(y₀, y₁)`,
zero profits in both goods and full employment of both factors. -/
structure MedianVoterProduction (M : TwoByTwo) (K L p₀ p₁ w r y₀ y₁ : ℝ) : Prop where
  wage_pos : 0 < w
  rental_pos : 0 < r
  output_zero : 0 ≤ y₀
  output_one : 0 ≤ y₁
  profit_zero : M.c 0 ![w, r] = p₀
  profit_one : M.c 1 ![w, r] = p₁
  labour : M.a 0 ![w, r] 0 * y₀ + M.a 1 ![w, r] 0 * y₁ = L
  capital : M.a 0 ![w, r] 1 * y₀ + M.a 1 ![w, r] 1 * y₁ = K

/-- The unit cost is positive. -/
theorem medianVoter_unitCost_pos (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : 0 < M.c j ![w, r] := by
  have h0 := hM.a_pos j ![w, r] 0 (jonesFactorPrices_pos hw hr)
  have h1 := hM.a_pos j ![w, r] 1 (jonesFactorPrices_pos hw hr)
  rw [TwoByTwo.c, TwoByTwo.dot_two]
  exact add_pos (mul_pos hw h0) (mul_pos hr h1)

/-- Feenstra, p. 302: GDP equals factor income, `p₀ y₀ + p₁ y₁ = w L + r K`. -/
theorem medianVoterProduction_gdp {K L p₀ p₁ w r y₀ y₁ : ℝ}
    (h : MedianVoterProduction M K L p₀ p₁ w r y₀ y₁) :
    p₀ * y₀ + p₁ * y₁ = w * L + r * K := by
  have e0 := h.profit_zero
  have e1 := h.profit_one
  rw [TwoByTwo.c, TwoByTwo.dot_two] at e0 e1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  rw [← e0, ← e1, ← h.labour, ← h.capital]
  ring

/-- Competitive outputs maximise the value of production: outputs produced from the same endowments
at other prices are worth at most `w L + r K` at the current prices. -/
theorem medianVoterProduction_revenue_le (hM : M.IsModel)
    {K L p₀ p₁ w r y₀ y₁ q₀ q₁ w' r' z₀ z₁ : ℝ}
    (h : MedianVoterProduction M K L p₀ p₁ w r y₀ y₁)
    (h' : MedianVoterProduction M K L q₀ q₁ w' r' z₀ z₁) :
    p₀ * z₀ + p₁ * z₁ ≤ p₀ * y₀ + p₁ * y₁ := by
  have hs := jonesFactorPrices_pos h.wage_pos h.rental_pos
  have hs' := jonesFactorPrices_pos h'.wage_pos h'.rental_pos
  have hc : ∀ j, M.c j ![w, r] ≤ w * M.a j ![w', r'] 0 + r * M.a j ![w', r'] 1 := fun j => by
    have := hM.a_min j ![w, r] hs _ (hM.a_mem j ![w', r'] hs').1 (hM.a_mem j ![w', r'] hs').2.ge
    rwa [TwoByTwo.dot_two ![w, r] (M.a j ![w', r'])] at this
  have e0 := mul_le_mul_of_nonneg_right (h.profit_zero ▸ hc 0) h'.output_zero
  have e1 := mul_le_mul_of_nonneg_right (h.profit_one ▸ hc 1) h'.output_one
  rw [medianVoterProduction_gdp h, ← h'.labour, ← h'.capital]
  linarith

/-- The law of supply: outputs move with product prices,
`(q₀ - p₀)(z₀ - y₀) + (q₁ - p₁)(z₁ - y₁) ≥ 0`. -/
theorem medianVoterProduction_supply_mono (hM : M.IsModel)
    {K L p₀ p₁ w r y₀ y₁ q₀ q₁ w' r' z₀ z₁ : ℝ}
    (h : MedianVoterProduction M K L p₀ p₁ w r y₀ y₁)
    (h' : MedianVoterProduction M K L q₀ q₁ w' r' z₀ z₁) :
    0 ≤ (q₀ - p₀) * (z₀ - y₀) + (q₁ - p₁) * (z₁ - y₁) := by
  have h1 := medianVoterProduction_revenue_le hM h h'
  have h2 := medianVoterProduction_revenue_le hM h' h
  linarith

/-- If `(y s - y p)(s - p) ≥ 0` near `p`, the derivative of `y` at `p` is nonnegative. -/
theorem medianVoter_deriv_nonneg {y : ℝ → ℝ} {y' p : ℝ} (hy : HasDerivAt y y' p)
    (h : ∀ᶠ s in 𝓝 p, 0 ≤ (s - p) * (y s - y p)) : 0 ≤ y' := by
  refine ge_of_tendsto hy.tendsto_slope ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_field]
  have e : (y s - y p) / (s - p) = (s - p) * (y s - y p) / (s - p) ^ 2 := by
    rcases eq_or_ne (s - p) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [e]
  positivity

/-- Unit input requirements along a differentiable path of factor prices, when they are
differentiable in the relative factor price `ω = w/r`. -/
theorem medianVoter_input_differentiableAt (hM : M.IsModel) {w r : ℝ → ℝ} {w' r' p : ℝ}
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hw : HasDerivAt w w' p) (hr : HasDerivAt r r' p)
    {j l : Fin 2} (ha : DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w p / r p)) :
    DifferentiableAt ℝ (fun s => M.a j ![w s, r s] l) p := by
  have h : DifferentiableAt ℝ (fun s => M.a j ![w s / r s, 1] l) p :=
    DifferentiableAt.comp (g := fun ω => M.a j ![ω, 1] l) (f := fun s => w s / r s) p ha
      (hw.differentiableAt.fun_div hr.differentiableAt hpos.self_of_nhds.2.ne')
  refine h.congr_of_eventuallyEq (hpos.mono fun s hs => ?_)
  simp only [twoSector_a_eq_rel hM j hs.1 hs.2]

/-- Feenstra, p. 302 (the envelope theorem used in (9.3)) and Chapter 1: along competitive
production at differentiable product prices, with good `0` labour intensive and unit inputs
differentiable in `w/r`, factor prices and outputs are differentiable, and GDP
`G = w L + r K` satisfies `G′ = y₀ p₀′ + y₁ p₁′`. The paths are not assumed continuous. -/
theorem medianVoterProduction_hasDerivAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r y₀ y₁ p₀ p₁ : ℝ → ℝ} {K L p p₀' p₁' : ℝ}
    (hprod : ∀ᶠ s in 𝓝 p, MedianVoterProduction M K L (p₀ s) (p₁ s) (w s) (r s) (y₀ s) (y₁ s))
    (hp₀ : HasDerivAt p₀ p₀' p) (hp₁ : HasDerivAt p₁ p₁' p)
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w p / r p)) :
    DifferentiableAt ℝ w p ∧ DifferentiableAt ℝ r p ∧ DifferentiableAt ℝ y₀ p ∧
      DifferentiableAt ℝ y₁ p ∧
      HasDerivAt (fun s => w s * L + r s * K) (y₀ p * p₀' + y₁ p * p₁') p := by
  have h0 := hprod.self_of_nhds
  have hw := h0.wage_pos
  have hr := h0.rental_pos
  have hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s :=
    hprod.mono fun s h => ⟨h.wage_pos, h.rental_pos⟩
  have hz0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = p₀ s := hprod.mono fun s h => h.profit_zero
  have hz1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = p₁ s := hprod.mono fun s h => h.profit_one
  have hD := (zeroProfitDet_pos hM hFI hw hr).ne'
  obtain ⟨cw, cr⟩ := zeroProfit_path_continuousAt hM hFI hpos hz0 hz1 hp₀.continuousAt
    hp₁.continuousAt
  obtain ⟨dw, dr⟩ := zeroProfit_path_hasDerivAt hM hw hr hD cw cr hz0 hz1 hp₀ hp₁
  have da := fun j l => (medianVoter_input_differentiableAt hM hpos dw dr (ha j l)).hasDerivAt
  have hD' : M.a 0 ![w p, r p] 0 * M.a 1 ![w p, r p] 1 -
      M.a 1 ![w p, r p] 0 * M.a 0 ![w p, r p] 1 ≠ 0 := hD
  obtain ⟨d0, d1⟩ := linearPair_hasDerivAt (da 0 0) (da 1 0) (da 0 1) (da 1 1)
    (hasDerivAt_const p L) (hasDerivAt_const p K) hD'
    (hprod.mono fun s h => ⟨h.labour, h.capital⟩)
  refine ⟨dw.differentiableAt, dr.differentiableAt, d0.differentiableAt, d1.differentiableAt,
    ((dw.mul_const L).fun_add (dr.mul_const K)).congr_deriv ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, ← h0.labour,
    ← h0.capital, zeroProfitDet]
  ring

/-- Existence of the production side near an equilibrium with both goods produced: if
`(w₀, r₀, z₀, z₁)` is a competitive equilibrium of production at the prices `(p₀(p), p₁(p))` with
`z₀, z₁ > 0`, then such an equilibrium exists at all nearby prices `(p₀(s), p₁(s))`. -/
theorem medianVoterProduction_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p₀ p₁ : ℝ → ℝ} {K L p p₀' p₁' w₀ r₀ z₀ z₁ : ℝ}
    (h : MedianVoterProduction M K L (p₀ p) (p₁ p) w₀ r₀ z₀ z₁) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁)
    (hp₀ : HasDerivAt p₀ p₀' p) (hp₁ : HasDerivAt p₁ p₁' p)
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w₀ / r₀)) :
    ∃ w r y₀ y₁ : ℝ → ℝ, w p = w₀ ∧ r p = r₀ ∧ y₀ p = z₀ ∧ y₁ p = z₁ ∧
      ∀ᶠ s in 𝓝 p, MedianVoterProduction M K L (p₀ s) (p₁ s) (w s) (r s) (y₀ s) (y₁ s) := by
  have hD := (zeroProfitDet_pos hM hFI h.wage_pos h.rental_pos).ne'
  obtain ⟨w, r, hw0, hr0, hpos, hc0, hc1, dw, dr⟩ := zeroProfit_path_exists hM h.wage_pos
    h.rental_pos hD h.profit_zero h.profit_one hp₀ hp₁
  subst hw0 hr0
  have da := fun j l => (medianVoter_input_differentiableAt hM hpos dw dr (ha j l)).hasDerivAt
  have hD' : M.a 0 ![w p, r p] 0 * M.a 1 ![w p, r p] 1 -
      M.a 1 ![w p, r p] 0 * M.a 0 ![w p, r p] 1 ≠ 0 := hD
  obtain ⟨y₀, y₁, hy⟩ := linearPair_exists (u := fun _ => L) (v := fun _ => K)
    (da 0 0).continuousAt (da 1 0).continuousAt (da 0 1).continuousAt (da 1 1).continuousAt hD'
  obtain ⟨d0, d1⟩ := linearPair_hasDerivAt (da 0 0) (da 1 0) (da 0 1) (da 1 1)
    (hasDerivAt_const p L) (hasDerivAt_const p K) hD' hy
  have e1 := (linearPair_iff hD').1 hy.self_of_nhds
  have e2 := (linearPair_iff hD').1 ⟨h.labour, h.capital⟩
  have hy0 : y₀ p = z₀ := e1.1.trans e2.1.symm
  have hy1 : y₁ p = z₁ := e1.2.trans e2.2.symm
  refine ⟨w, r, y₀, y₁, rfl, rfl, hy0, hy1, ?_⟩
  filter_upwards [hpos, hc0, hc1, hy, d0.continuousAt.eventually (Ioi_mem_nhds (hy0 ▸ hz₀)),
    d1.continuousAt.eventually (Ioi_mem_nhds (hy1 ▸ hz₁))] with s k1 k2 k3 k4 k5 k6
  exact ⟨k1.1, k1.2, le_of_lt k5, le_of_lt k6, k2, k3, k4.1, k4.2⟩

/-- Preferences over the import good (Feenstra, (9.1), pp. 301–302): on an open interval `C` of
consumption levels `U` has derivative `dU`, which has derivative `d2U < 0`. -/
structure MedianVoterDemand (U dU d2U : ℝ → ℝ) (C : Set ℝ) : Prop where
  isOpen : IsOpen C
  convex : Convex ℝ C
  utility : ∀ c ∈ C, HasDerivAt U (dU c) c
  marginal : ∀ c ∈ C, HasDerivAt dU (d2U c) c
  concave : ∀ c ∈ C, d2U c < 0

/-- Feenstra, p. 302: the demand `d(p)` defined by `U′(d(p)) = p` is differentiable with
`d′ = 1/U″ < 0`. No regularity of `d` is assumed. -/
theorem medianVoterDemand_hasDerivAt {U dU d2U d : ℝ → ℝ} {C : Set ℝ}
    (hU : MedianVoterDemand U dU d2U C) {p : ℝ} (hd : ∀ᶠ q in 𝓝 p, d q ∈ C ∧ dU (d q) = q) :
    HasDerivAt d (1 / d2U (d p)) p ∧ 1 / d2U (d p) < 0 := by
  have h0 := hd.self_of_nhds.1
  exact ⟨separablePath_hasDerivAt_of_strictAntiOn (s := fun q => q) (hU.isOpen.mem_nhds h0)
    (TariffsDumping.strictAntiOn_of_hasDerivAt_neg hU.convex hU.marginal hU.concave)
    (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2) (hU.marginal _ h0) (hasDerivAt_id' p)
    (hU.concave _ h0).ne, one_div_neg.2 (hU.concave _ h0)⟩

/-- Feenstra, (9.3), p. 302, from primitives, labour-intensive import: demand solves `U′(d) = p`,
factor prices and outputs are the competitive ones at the domestic price `p = p* + t` of good `0`
(the import, labour intensive) with good `1` the numeraire, GDP is `G = wL + rK`, and tariff revenue
is redistributed. Then `r′ < 0`, `y′ ≥ 0` and `m′ = d′L − y′ < 0` exist, and
`dVʰ/dt = (ρʰ − 1) r′ K/L + t m′/L`. -/
theorem equation_9_3_solved (hM : M.IsModel) (hFI : M.FactorIntensity) {U dU d2U d : ℝ → ℝ}
    {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ} {pstar K L ρ t : ℝ}
    (hL : 0 < L) (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L q 1 (w q) (r q) (y q) (yn q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t))) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧ r' < 0 ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ m' < 0 ∧
      HasDerivAt (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ)
        ((ρ - 1) * r' * K / L + t * m' / L) t := by
  have h0 := hprod.self_of_nhds
  have hp : 0 < pstar + t :=
    h0.profit_zero ▸ medianVoter_unitCost_pos hM 0 h0.wage_pos h0.rental_pos
  obtain ⟨-, dr, dy, -, dG⟩ := medianVoterProduction_hasDerivAt hM hFI hprod
    (hasDerivAt_id' (pstar + t)) (hasDerivAt_const (pstar + t) 1) ha
  obtain ⟨-, r', -, hr1, hr2⟩ := medianVoter_rental_falls_of_laborIntensive_import_solved hM hFI hp
    (hprod.mono fun s h => ⟨h.wage_pos, h.rental_pos⟩) (hprod.mono fun s h => h.profit_zero)
    (hprod.mono fun s h => h.profit_one)
  obtain ⟨hd1, hd2⟩ := medianVoterDemand_hasDerivAt hU hd
  have hy' : 0 ≤ deriv y (pstar + t) := medianVoter_deriv_nonneg dy.hasDerivAt
    (hprod.mono fun s h => by simpa using medianVoterProduction_supply_mono hM h0 h)
  have hU0 : HasDerivAt U (pstar + t) (d (pstar + t)) := by
    have h := hU.utility _ hd.self_of_nhds.1
    rwa [hd.self_of_nhds.2] at h
  refine ⟨r', _, hr1, hr2, (hd1.mul_const L).sub dy.hasDerivAt, ?_,
    equation_9_3 hL.ne' hd1 hU0 dy.hasDerivAt (dG.congr_deriv (by ring)) hr1⟩
  linarith [mul_neg_of_neg_of_pos hd2 hL]

/-- Feenstra, (9.3), p. 302, from primitives, capital-intensive import: as `equation_9_3_solved`,
with the import the capital-intensive good `1` and good `0` the numeraire; now `r′ > 0`. -/
theorem equation_9_3_solved_capital (hM : M.IsModel) (hFI : M.FactorIntensity)
    {U dU d2U d : ℝ → ℝ} {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ}
    {pstar K L ρ t : ℝ} (hL : 0 < L) (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L 1 q (w q) (r q) (yn q) (y q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t))) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧ 0 < r' ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ m' < 0 ∧
      HasDerivAt (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ)
        ((ρ - 1) * r' * K / L + t * m' / L) t := by
  have h0 := hprod.self_of_nhds
  have hp : 0 < pstar + t :=
    h0.profit_one ▸ medianVoter_unitCost_pos hM 1 h0.wage_pos h0.rental_pos
  obtain ⟨-, dr, -, dy, dG⟩ := medianVoterProduction_hasDerivAt hM hFI hprod
    (hasDerivAt_const (pstar + t) 1) (hasDerivAt_id' (pstar + t)) ha
  obtain ⟨-, r', -, hr1, hr2⟩ := medianVoter_rental_rises_of_capitalIntensive_import_solved hM hFI
    hp (hprod.mono fun s h => ⟨h.wage_pos, h.rental_pos⟩) (hprod.mono fun s h => h.profit_zero)
    (hprod.mono fun s h => h.profit_one)
  obtain ⟨hd1, hd2⟩ := medianVoterDemand_hasDerivAt hU hd
  have hy' : 0 ≤ deriv y (pstar + t) := medianVoter_deriv_nonneg dy.hasDerivAt
    (hprod.mono fun s h => by simpa using medianVoterProduction_supply_mono hM h0 h)
  have hU0 : HasDerivAt U (pstar + t) (d (pstar + t)) := by
    have h := hU.utility _ hd.self_of_nhds.1
    rwa [hd.self_of_nhds.2] at h
  refine ⟨r', _, hr1, hr2, (hd1.mul_const L).sub dy.hasDerivAt, ?_,
    equation_9_3 hL.ne' hd1 hU0 dy.hasDerivAt (dG.congr_deriv (by ring)) hr1⟩
  linarith [mul_neg_of_neg_of_pos hd2 hL]

/-- Feenstra, (9.4), p. 303, from primitives: let the tariff `t` satisfy the median voter's
first-order condition `dVᵐ/dt = 0` (true at any interior optimum, `IsLocalMax.deriv_eq_zero`), let
the median voter own less capital than average, `ρᵐ < 1`, and let the import be labour intensive.
Then `t = (1 − ρᵐ) r′ K/m′ > 0`: an import tariff. Hypotheses: technology (`IsModel`,
`FactorIntensity`, unit inputs differentiable), preferences (`U″ < 0`), and the equilibrium
conditions near the domestic price. -/
theorem medianVoter_optimalTariff_pos_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {U dU d2U d : ℝ → ℝ} {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ}
    {pstar K L ρ t : ℝ} (hL : 0 < L) (hK : 0 < K) (hρ : ρ < 1)
    (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L q 1 (w q) (r q) (y q) (yn q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t)))
    (hfoc : deriv (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ) t
      = 0) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ t = (1 - ρ) * r' * K / m' ∧ 0 < t := by
  obtain ⟨r', m', h1, h2, h3, h4, h5⟩ :=
    equation_9_3_solved (ρ := ρ) hM hFI hU hL hd hprod ha
  have h := (equation_9_4 hL.ne' h4.ne).1 (h5.deriv.symm.trans hfoc)
  exact ⟨r', m', h1, h3, h, h ▸ ((equation_9_4_sign hρ hK h4).1).2 h2⟩

/-- Feenstra, (9.4), p. 303, from primitives: as `medianVoter_optimalTariff_pos_solved`, but with a
capital-intensive import. Then the median voter's tariff is negative: an import subsidy. -/
theorem medianVoter_optimalTariff_neg_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {U dU d2U d : ℝ → ℝ} {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ}
    {pstar K L ρ t : ℝ} (hL : 0 < L) (hK : 0 < K) (hρ : ρ < 1)
    (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L 1 q (w q) (r q) (yn q) (y q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t)))
    (hfoc : deriv (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ) t
      = 0) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ t = (1 - ρ) * r' * K / m' ∧ t < 0 := by
  obtain ⟨r', m', h1, h2, h3, h4, h5⟩ :=
    equation_9_3_solved_capital (ρ := ρ) hM hFI hU hL hd hprod ha
  have h := (equation_9_4 hL.ne' h4.ne).1 (h5.deriv.symm.trans hfoc)
  exact ⟨r', m', h1, h3, h, h ▸ ((equation_9_4_sign hρ hK h4).2).2 h2⟩

/-- Unit costs of the Cobb–Douglas model at equal factor prices: `c(v, v) = v c(1, 1)`. -/
theorem medianVoter_cdUnitCost_diag {α v : ℝ} (h0 : 0 < α) (h1 : α < 1) (hv : 0 < v) :
    cdUnitCost α v v = v * cdUnitCost α 1 1 := by
  have hp := cdUnitCost_pos h0 h1 one_pos one_pos
  refine Real.log_injOn_pos (cdUnitCost_pos h0 h1 hv hv) (mul_pos hv hp) ?_
  rw [Real.log_mul hv.ne' hp.ne', log_cdUnitCost h0 h1 hv hv, log_cdUnitCost h0 h1 one_pos one_pos,
    Real.log_one]
  ring

/-- The unit inputs of the Cobb–Douglas model are differentiable in the relative factor price. -/
theorem medianVoter_cd_input_differentiableAt {α : Fin 2 → ℝ} (h0 : ∀ j, 0 < α j) {ω : ℝ}
    (hω : 0 < ω) (j l : Fin 2) :
    DifferentiableAt ℝ (fun v => (cdTwoByTwo α).a j ![v, 1] l) ω := by
  have hc : DifferentiableAt ℝ (fun v => cdUnitCost (α j) v 1) ω :=
    ((differentiableAt_id.div_const (α j)).rpow_const
      (Or.inl (div_pos hω (h0 j)).ne')).mul_const _
  fin_cases l
  · exact (hc.const_mul (α j)).fun_div differentiableAt_id hω.ne'
  · exact (hc.const_mul (1 - α j)).div_const 1

/-- Non-vacuity of `medianVoter_optimalTariff_pos_solved`: Cobb–Douglas technologies with labour
shares `2/3` (import) and `1/3` (numeraire), `K = L = 1`, `U(c) = 2c − c²/2` (demand
`d(p) = 2 − p`), world price `9/10` and tariff `1/10`. There are competitive factor prices and
outputs near the domestic price 1, and a capital ratio `ρ < 1` of the median voter, for which every
hypothesis holds, including the first-order condition. -/
theorem medianVoter_optimalTariff_example :
    ∃ (w r y yn : ℝ → ℝ) (ρ : ℝ), ρ < 1 ∧
      MedianVoterDemand (fun c => 2 * c - c ^ 2 / 2) (fun c => 2 - c) (fun _ => -1) univ ∧
      (∀ᶠ q in 𝓝 (9 / 10 + 1 / 10 : ℝ),
        MedianVoterProduction (cdTwoByTwo ![2 / 3, 1 / 3]) 1 1 q 1 (w q) (r q) (y q) (yn q)) ∧
      (∀ j l, DifferentiableAt ℝ (fun ω => (cdTwoByTwo ![2 / 3, 1 / 3]).a j ![ω, 1] l)
        (w (9 / 10 + 1 / 10) / r (9 / 10 + 1 / 10))) ∧
      deriv (medianVoterUtilityOfTariff (fun p => 2 - p) (fun c => 2 * c - c ^ 2 / 2) y
        (fun q => w q * 1 + r q * 1) r (9 / 10) 1 1 ρ) (1 / 10) = 0 := by
  have h0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have h1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := fun j => by fin_cases j <;> norm_num
  have hM := cdTwoByTwo_isModel h0 h1
  have hFI := cdTwoByTwo_factorIntensity h0 h1 (by norm_num)
  set M := cdTwoByTwo ![2 / 3, 1 / 3] with hMdef
  set c := cdUnitCost (2 / 3) 1 1 with hc
  have hc0 : 0 < c := cdUnitCost_pos (by norm_num) (by norm_num) one_pos one_pos
  have hc' : cdUnitCost (1 / 3) 1 1 = c := by
    rw [hc, cdUnitCost, cdUnitCost, mul_comm]
    norm_num
  have hv : 0 < c⁻¹ := inv_pos.2 hc0
  have hs := jonesFactorPrices_pos hv hv
  have k0 : cdUnitCost (2 / 3) c⁻¹ c⁻¹ = 1 := by
    rw [medianVoter_cdUnitCost_diag (by norm_num) (by norm_num) hv, ← hc, inv_mul_cancel₀ hc0.ne']
  have k1 : cdUnitCost (1 / 3) c⁻¹ c⁻¹ = 1 := by
    rw [medianVoter_cdUnitCost_diag (by norm_num) (by norm_num) hv, hc', inv_mul_cancel₀ hc0.ne']
  have a00 : M.a 0 ![c⁻¹, c⁻¹] 0 = 2 / 3 * c := by
    change 2 / 3 * cdUnitCost (2 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k0]; field_simp
  have a01 : M.a 0 ![c⁻¹, c⁻¹] 1 = 1 / 3 * c := by
    change (1 - 2 / 3) * cdUnitCost (2 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k0]; field_simp; norm_num
  have a10 : M.a 1 ![c⁻¹, c⁻¹] 0 = 1 / 3 * c := by
    change 1 / 3 * cdUnitCost (1 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k1]; field_simp
  have a11 : M.a 1 ![c⁻¹, c⁻¹] 1 = 2 / 3 * c := by
    change (1 - 1 / 3) * cdUnitCost (1 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k1]; field_simp; norm_num
  have hpt : MedianVoterProduction M 1 1 (9 / 10 + 1 / 10) 1 c⁻¹ c⁻¹ c⁻¹ c⁻¹ :=
    { wage_pos := hv
      rental_pos := hv
      output_zero := hv.le
      output_one := hv.le
      profit_zero := by
        rw [hMdef, cdTwoByTwo_c _ _ hs]
        exact k0.trans (by norm_num)
      profit_one := by
        rw [hMdef, cdTwoByTwo_c _ _ hs]
        exact k1
      labour := by rw [a00, a10]; field_simp; norm_num
      capital := by rw [a01, a11]; field_simp; norm_num }
  have hin : ∀ {ω : ℝ}, 0 < ω → ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) ω :=
    fun hω j l => medianVoter_cd_input_differentiableAt h0 hω j l
  obtain ⟨w, r, y, yn, hw0, hr0, -, -, hprod⟩ := medianVoterProduction_exists hM hFI
    (p₀ := fun q => q) (p₁ := fun _ => 1) hpt hv hv (hasDerivAt_id' _) (hasDerivAt_const _ _)
    (hin (div_pos hv hv))
  have ha := hin (ω := w (9 / 10 + 1 / 10) / r (9 / 10 + 1 / 10))
    (by rw [hw0, hr0]; exact div_pos hv hv)
  have hU : MedianVoterDemand (fun c => 2 * c - c ^ 2 / 2) (fun c => 2 - c) (fun _ => -1) univ :=
    { isOpen := isOpen_univ
      convex := convex_univ
      utility := fun x _ => (((hasDerivAt_id' x).const_mul 2).fun_sub
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)
      marginal := fun x _ => (hasDerivAt_id' x).const_sub 2
      concave := fun _ _ => by norm_num }
  have hd : ∀ᶠ q in 𝓝 (9 / 10 + 1 / 10 : ℝ), (2 - q) ∈ (univ : Set ℝ) ∧ 2 - (2 - q) = q :=
    Eventually.of_forall fun q => ⟨mem_univ _, by ring⟩
  obtain ⟨r', m', e1, e2, e3, e4, -⟩ := equation_9_3_solved (ρ := 0) (d := fun q => 2 - q) hM hFI hU
    one_pos hd hprod ha
  refine ⟨w, r, y, yn, 1 - 1 / 10 * m' / r', ?_, hU, hprod, ha, ?_⟩
  · have : 0 < 1 / 10 * m' / r' := div_pos_of_neg_of_neg (by linarith) e2
    linarith
  · obtain ⟨r₁, m₁, f1, -, f3, -, f5⟩ := equation_9_3_solved (ρ := 1 - 1 / 10 * m' / r')
      (d := fun q => 2 - q) hM hFI hU one_pos hd hprod ha
    rw [f5.deriv, f1.unique e1, f3.unique e3]
    have := e2.ne
    field_simp
    ring

/-- Feenstra, (9.5), p. 303, tariff solved: let `R = r′(p* + ·)` and `M = m′(p* + ·)` be
differentiable on an open interval `T` of tariffs, and let the median voter's second-order condition
`d²Vᵐ/dt² = −s R′ K/L + (M + t M′)/L < 0` hold on `T` for `s` near `s₀`. Then any tariffs `τ(s)` in
`T` that satisfy the first-order condition near `s₀` are differentiable, with
`dτ/ds = (R K/L)/(d²Vᵐ/dt²)`, `s = 1 − ρᵐ`; the tariff rises with inequality if `r′ < 0` and falls
if `r′ > 0`. -/
theorem equation_9_5_solved {R Rd N Nd τ : ℝ → ℝ} {T : Set ℝ} {s₀ K L : ℝ} (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hR : ∀ t ∈ T, HasDerivAt R (Rd t) t) (hN : ∀ t ∈ T, HasDerivAt N (Nd t) t)
    (hsoc : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ T, -s * Rd t * K / L + (N t + t * Nd t) / L < 0)
    (hfoc : ∀ᶠ s in 𝓝 s₀, τ s ∈ T ∧ -s * R (τ s) * K / L + τ s * N (τ s) / L = 0) :
    HasDerivAt τ ((R (τ s₀) * K / L) /
        (-s₀ * Rd (τ s₀) * K / L + (N (τ s₀) + τ s₀ * Nd (τ s₀)) / L)) s₀ ∧
      (0 < K → 0 < L → (R (τ s₀) < 0 → 0 < (R (τ s₀) * K / L) /
          (-s₀ * Rd (τ s₀) * K / L + (N (τ s₀) + τ s₀ * Nd (τ s₀)) / L)) ∧
        (0 < R (τ s₀) → (R (τ s₀) * K / L) /
          (-s₀ * Rd (τ s₀) * K / L + (N (τ s₀) + τ s₀ * Nd (τ s₀)) / L) < 0)) := by
  have hT0 := hfoc.self_of_nhds.1
  have hV2 := hsoc.self_of_nhds _ hT0
  refine ⟨?_, fun hK hL => equation_9_5_sign hK hL hV2⟩
  have hR2 : DifferentiableAt ℝ (fun v : ℝ × ℝ => R v.2) (s₀, τ s₀) :=
    DifferentiableAt.comp (g := R) (f := Prod.snd) (s₀, τ s₀) (hR _ hT0).differentiableAt
      differentiableAt_snd
  have hN2 : DifferentiableAt ℝ (fun v : ℝ × ℝ => N v.2) (s₀, τ s₀) :=
    DifferentiableAt.comp (g := N) (f := Prod.snd) (s₀, τ s₀) (hN _ hT0).differentiableAt
      differentiableAt_snd
  have hN3 : DifferentiableAt ℝ (fun v : ℝ × ℝ => v.2 * N v.2) (s₀, τ s₀) :=
    differentiableAt_snd.fun_mul hN2
  have hR3 : DifferentiableAt ℝ (fun v : ℝ × ℝ => -v.1 * R v.2) (s₀, τ s₀) :=
    differentiableAt_fst.fun_neg.fun_mul hR2
  have hF : DifferentiableAt ℝ
      (fun v : ℝ × ℝ => -v.1 * R v.2 * K / L + v.2 * N v.2 / L) (s₀, τ s₀) := by
    simp only [div_eq_mul_inv]
    exact ((hR3.mul_const K).mul_const L⁻¹).fun_add (hN3.mul_const L⁻¹)
  have h := scalarPath_hasDerivAt_of_strictAntiOn (p := τ)
    (F := fun v : ℝ × ℝ => -v.1 * R v.2 * K / L + v.2 * N v.2 / L) (hTo.mem_nhds hT0)
    (hsoc.mono fun s hs => TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
      (fun t ht => medianVoter_secondDerivative (hR t ht) (hN t ht)) hs)
    (fun q _ => (((continuousAt_id.neg.mul continuousAt_const).mul continuousAt_const).div_const
      L).add continuousAt_const) (hfoc.mono fun _ h => h.1) (hfoc.mono fun _ h => h.2) hF
    ((((hasDerivAt_id' s₀).fun_neg.mul_const (R (τ s₀))).mul_const K).div_const L |>.add_const
      (τ s₀ * N (τ s₀) / L)) (medianVoter_secondDerivative (hR _ hT0) (hN _ hT0)) hV2.ne
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.5), p. 303, existence form: if `τ₀ ∈ T` satisfies the median voter's first-order
condition at `s₀` and the second-order condition holds on `T` for `s` near `s₀`, a tariff function
`τ(s)` through `τ₀` satisfying the first-order condition exists near `s₀`, is the only one with
values in `T`, and has the derivative (9.5). -/
theorem equation_9_5_exists {R Rd N Nd : ℝ → ℝ} {T : Set ℝ} {s₀ τ₀ K L : ℝ} (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hR : ∀ t ∈ T, HasDerivAt R (Rd t) t) (hN : ∀ t ∈ T, HasDerivAt N (Nd t) t)
    (hsoc : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ T, -s * Rd t * K / L + (N t + t * Nd t) / L < 0) (hT0 : τ₀ ∈ T)
    (h0 : -s₀ * R τ₀ * K / L + τ₀ * N τ₀ / L = 0) :
    ∃ τ : ℝ → ℝ, τ s₀ = τ₀ ∧
      (∀ᶠ s in 𝓝 s₀, τ s ∈ T ∧ -s * R (τ s) * K / L + τ s * N (τ s) / L = 0) ∧
      (∀ᶠ s in 𝓝 s₀, ∀ q ∈ T, -s * R q * K / L + q * N q / L = 0 → q = τ s) ∧
      HasDerivAt τ ((R τ₀ * K / L) / (-s₀ * Rd τ₀ * K / L + (N τ₀ + τ₀ * Nd τ₀) / L)) s₀ := by
  obtain ⟨τ, h1, h2, -, h4⟩ := TariffsDumping.antitonePath_exists
    (F := fun s q => -s * R q * K / L + q * N q / L) (D := fun _ => T) (t₀ := s₀) (p₀ := τ₀)
    (hsoc.mono fun s hs => TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
      (fun t ht => medianVoter_secondDerivative (hR t ht) (hN t ht)) hs)
    (continuousAt_snd.eventually (hTo.mem_nhds hT0))
    (Eventually.of_forall fun s t ht =>
      (medianVoter_secondDerivative (hR t ht) (hN t ht)).continuousAt.continuousWithinAt)
    (Eventually.of_forall fun q => (((continuousAt_id.neg.mul continuousAt_const).mul
      continuousAt_const).div_const L).add continuousAt_const) h0
  have h := (equation_9_5_solved hTo hTc hR hN hsoc h2).1
  rw [h1] at h
  exact ⟨τ, h1, h2, h4, h⟩

/-- Non-vacuity of `equation_9_5_exists`: `r′ = −1`, `m′ = −1`, `K = L = 1` and inequality
`s₀ = 1/2`: the tariff is `1/2` and rises one for one with inequality. -/
theorem equation_9_5_exists_instance :
    ∃ τ : ℝ → ℝ, τ (1 / 2) = 1 / 2 ∧ HasDerivAt τ 1 (1 / 2) := by
  obtain ⟨τ, h1, -, -, h⟩ := equation_9_5_exists (R := fun _ => -1) (Rd := fun _ => 0)
    (N := fun _ => -1) (Nd := fun _ => 0) (T := univ) (s₀ := 1 / 2) (τ₀ := 1 / 2) (K := 1)
    (L := 1) isOpen_univ convex_univ (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (Eventually.of_forall fun s t _ => by norm_num) (mem_univ _)
    (by norm_num)
  exact ⟨τ, h1, h.congr_deriv (by norm_num)⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The world price as a differentiable function of the two tariffs (Feenstra, Ch. 9, pp. 315–319)

The modules `TwoCountry` and `ProblemsP2` take the world price `p^w(τ, τ*)` as differentiable. Here
that is proved from market clearing (9.21), `m(p^w τ) = x*(p^w/τ*)`, with `m' < 0 < x*'` on open
intervals of prices. Neither continuity nor differentiability of the price is assumed, and `m`, `x*`
need only be differentiable, not `C¹`.

* `TwoCountryMarket` (the primitives), `twoCountryClears` (equilibrium at given tariffs), instance
  `twoCountryMarket_linear` (`m(p) = 2 - p`, `x*(p*) = p*`), `twoCountryClears_linear`.
* `twoCountryClears_unique`; `twoCountryPrice_exists`: near one equilibrium the price
  `p^w(τ, τ*)` exists, is the only one, and has the total derivative `twoCountryPriceDeriv`, with
  the signs (9.22) (`twoCountryPriceDeriv_signs`).
* `twoCountryPrice_hasFDerivAt`: every market-clearing `p^w(τ, τ*)` is differentiable;
  `twoCountryPrice_hasDerivAt_curve`: also along any differentiable curve of tariffs.
* (9.22): `equation_9_22_tau_solved`, `equation_9_22_tauStar_solved`, `problem_9_4_solved`,
  `problem_9_4_exists`.
* (9.25), (9.26): `equation_9_25a_solved`, `equation_9_25b_solved`, `equation_9_26_cross_solved`.
* (9.29): `equation_9_29_solved` (the locus of constant `p^w` is a differentiable curve with
  positive slope), `equation_9_29_exists`, instance `equation_9_29_exists_example`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Primitives of the two-country model (Feenstra, p. 315): on an open interval `Q` of positive
home prices import demand `m` has derivative `m' < 0`; on an open interval `E` of positive foreign
prices export supply `x*` has derivative `x*' > 0`. -/
structure TwoCountryMarket (m m' xs xs' : ℝ → ℝ) (Q E : Set ℝ) : Prop where
  isOpen_home : IsOpen Q
  convex_home : Convex ℝ Q
  home_pos : ∀ q ∈ Q, 0 < q
  isOpen_foreign : IsOpen E
  convex_foreign : Convex ℝ E
  imports : ∀ q ∈ Q, HasDerivAt m (m' q) q
  imports_neg : ∀ q ∈ Q, m' q < 0
  exports : ∀ q ∈ E, HasDerivAt xs (xs' q) q
  exports_pos : ∀ q ∈ E, 0 < xs' q

/-- Feenstra, (9.21), p. 315: the world price `q` clears the market at the tariff pair
`x = (τ, τ*)`: `m(q τ) = x*(q/τ*)`, with the home price `q τ` in `Q` and the foreign price `q/τ*`
in `E`. -/
def twoCountryClears (m xs : ℝ → ℝ) (Q E : Set ℝ) (x : ℝ × ℝ) (q : ℝ) : Prop :=
  q * x.1 ∈ Q ∧ q / x.2 ∈ E ∧ m (q * x.1) = xs (q / x.2)

variable {m m' xs xs' : ℝ → ℝ} {Q E : Set ℝ}

/-- A market-clearing world price is positive (home tariff factor `τ > 0`). -/
theorem twoCountryClears_pos (H : TwoCountryMarket m m' xs xs' Q E) {x : ℝ × ℝ} {q : ℝ}
    (h1 : 0 < x.1) (h : twoCountryClears m xs Q E x q) : 0 < q :=
  (pos_iff_pos_of_mul_pos (H.home_pos _ h.1)).2 h1

/-- Excess demand is strictly decreasing in the world price, on prices in the domain. -/
theorem twoCountryMarket_excess_lt (H : TwoCountryMarket m m' xs xs' Q E) {x : ℝ × ℝ} {p q : ℝ}
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hpQ : p * x.1 ∈ Q) (hpE : p / x.2 ∈ E) (hqQ : q * x.1 ∈ Q)
    (hqE : q / x.2 ∈ E) (hpq : p < q) :
    m (q * x.1) - xs (q / x.2) < m (p * x.1) - xs (p / x.2) := by
  have hm := TariffsDumping.strictAntiOn_of_hasDerivAt_neg H.convex_home H.imports H.imports_neg
    hpQ hqQ (mul_lt_mul_of_pos_right hpq h1)
  have hx := TariffsDumping.strictMonoOn_of_hasDerivAt_pos H.convex_foreign H.exports H.exports_pos
    hpE hqE (div_lt_div_of_pos_right hpq h2)
  linarith

/-- Feenstra, (9.21), p. 315: at given tariffs at most one world price clears the market. -/
theorem twoCountryClears_unique (H : TwoCountryMarket m m' xs xs' Q E) {x : ℝ × ℝ} {p q : ℝ}
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hp : twoCountryClears m xs Q E x p)
    (hq : twoCountryClears m xs Q E x q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · have := twoCountryMarket_excess_lt H h1 h2 hp.1 hp.2.1 hq.1 hq.2.1 h
    linarith [hp.2.2, hq.2.2]
  · exact h
  · have := twoCountryMarket_excess_lt H h1 h2 hq.1 hq.2.1 hp.1 hp.2.1 h
    linarith [hp.2.2, hq.2.2]

/-- The total derivative of the world price in `(τ, τ*)` given by implicit differentiation of
(9.21) at the price `q`, with `m' = μ` and `x*' = ξ`:
`dp^w = -μ q/(μ τ - ξ/τ*) dτ - ξ q/(τ* (μ τ τ* - ξ)) dτ*`. -/
noncomputable def twoCountryPriceDeriv (μ ξ : ℝ) (x : ℝ × ℝ) (q : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-μ * q / (μ * x.1 - ξ / x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-ξ * q / (x.2 * (μ * x.1 * x.2 - ξ))) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The partial derivatives in `twoCountryPriceDeriv`. -/
theorem twoCountryPriceDeriv_partials (μ ξ : ℝ) (x : ℝ × ℝ) (q : ℝ) :
    twoCountryPriceDeriv μ ξ x q (1, 0) = -μ * q / (μ * x.1 - ξ / x.2) ∧
      twoCountryPriceDeriv μ ξ x q (0, 1) = -ξ * q / (x.2 * (μ * x.1 * x.2 - ξ)) := by
  constructor <;> simp [twoCountryPriceDeriv]

/-- Feenstra, (9.22), p. 315: the signs `∂p^w/∂τ < 0 < ∂p^w/∂τ*`. -/
theorem twoCountryPriceDeriv_signs {μ ξ : ℝ} {x : ℝ × ℝ} {q : ℝ} (hμ : μ < 0) (hξ : 0 < ξ)
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hq : 0 < q) :
    twoCountryPriceDeriv μ ξ x q (1, 0) < 0 ∧ 0 < twoCountryPriceDeriv μ ξ x q (0, 1) := by
  rw [(twoCountryPriceDeriv_partials μ ξ x q).1, (twoCountryPriceDeriv_partials μ ξ x q).2]
  have h3 : μ * x.1 < 0 := mul_neg_of_neg_of_pos hμ h1
  refine ⟨div_neg_of_pos_of_neg (by nlinarith) (by linarith [div_pos hξ h2]), ?_⟩
  exact div_pos_of_neg_of_neg (by nlinarith)
    (mul_neg_of_pos_of_neg h2 (by linarith [mul_neg_of_neg_of_pos h3 h2]))

/-- Near an equilibrium `(N, p₀)` there is, for tariffs close to `N`, a clearing price within any
given distance of `p₀` (intermediate value theorem). -/
theorem twoCountryPrice_near (H : TwoCountryMarket m m' xs xs' Q E) {N : ℝ × ℝ} {p₀ ε : ℝ}
    (h1 : 0 < N.1) (h2 : 0 < N.2) (h0 : twoCountryClears m xs Q E N p₀) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 N, ∃ q ∈ Ioo (p₀ - ε) (p₀ + ε), twoCountryClears m xs Q E x q := by
  have hdom : ∀ᶠ q in 𝓝 p₀, (q * N.1 ∈ Q ∧ q / N.2 ∈ E) ∧ q ∈ Ioo (p₀ - ε) (p₀ + ε) :=
    (((continuousAt_id.mul continuousAt_const).eventually (H.isOpen_home.mem_nhds h0.1)).and
      ((continuousAt_id.div_const N.2).eventually (H.isOpen_foreign.mem_nhds h0.2.1))).and
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨l, ⟨⟨hlQ, hlE⟩, hlε⟩, hl⟩ :=
    ((hdom.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio p₀))).exists
  obtain ⟨u, ⟨⟨huQ, huE⟩, huε⟩, hu⟩ :=
    ((hdom.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi p₀))).exists
  have hl : l < p₀ := hl
  have hu : p₀ < u := hu
  have hcQ : ∀ q : ℝ, ContinuousAt (fun x : ℝ × ℝ => q * x.1) N := fun q =>
    continuousAt_const.mul continuousAt_fst
  have hcE : ∀ q : ℝ, ContinuousAt (fun x : ℝ × ℝ => q / x.2) N := fun q =>
    continuousAt_const.div continuousAt_snd h2.ne'
  have hcF : ∀ q : ℝ, q * N.1 ∈ Q → q / N.2 ∈ E →
      ContinuousAt (fun x : ℝ × ℝ => m (q * x.1) - xs (q / x.2)) N := fun q ha hb =>
    (ContinuousAt.comp (f := fun x : ℝ × ℝ => q * x.1) (H.imports _ ha).continuousAt (hcQ q)).sub
      (ContinuousAt.comp (f := fun x : ℝ × ℝ => q / x.2) (H.exports _ hb).continuousAt (hcE q))
  have hFl : 0 < m (l * N.1) - xs (l / N.2) := by
    have := twoCountryMarket_excess_lt H h1 h2 hlQ hlE h0.1 h0.2.1 hl
    linarith [h0.2.2]
  have hFu : m (u * N.1) - xs (u / N.2) < 0 := by
    have := twoCountryMarket_excess_lt H h1 h2 h0.1 h0.2.1 huQ huE hu
    linarith [h0.2.2]
  filter_upwards [(hcQ l).eventually (H.isOpen_home.mem_nhds hlQ),
    (hcQ u).eventually (H.isOpen_home.mem_nhds huQ),
    (hcE l).eventually (H.isOpen_foreign.mem_nhds hlE),
    (hcE u).eventually (H.isOpen_foreign.mem_nhds huE),
    (hcF l hlQ hlE).eventually (Ioi_mem_nhds hFl), (hcF u huQ huE).eventually (Iio_mem_nhds hFu),
    continuousAt_fst.eventually (Ioi_mem_nhds h1), continuousAt_snd.eventually (Ioi_mem_nhds h2)]
    with x k1 k2 k3 k4 k5 k6 k7 k8
  have hx1 : (0 : ℝ) < x.1 := k7
  have hx2 : (0 : ℝ) < x.2 := k8
  have hQ : ∀ q ∈ Icc l u, q * x.1 ∈ Q := fun q hq => H.convex_home.ordConnected.out k1 k2
    ⟨mul_le_mul_of_nonneg_right hq.1 hx1.le, mul_le_mul_of_nonneg_right hq.2 hx1.le⟩
  have hE : ∀ q ∈ Icc l u, q / x.2 ∈ E := fun q hq => H.convex_foreign.ordConnected.out k3 k4
    ⟨div_le_div_of_nonneg_right hq.1 hx2.le, div_le_div_of_nonneg_right hq.2 hx2.le⟩
  have hc : ContinuousOn (fun q => m (q * x.1) - xs (q / x.2)) (Icc l u) := fun q hq =>
    ((ContinuousAt.comp (f := fun q => q * x.1) (H.imports _ (hQ q hq)).continuousAt
      (continuousAt_id.mul continuousAt_const)).sub
      (ContinuousAt.comp (f := fun q => q / x.2) (H.exports _ (hE q hq)).continuousAt
        (continuousAt_id.div_const x.2))).continuousWithinAt
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' (hl.trans hu).le hc
    ⟨le_of_lt k6, le_of_lt k5⟩
  exact ⟨q, ⟨hlε.1.trans_le hq.1, hq.2.trans_lt huε.2⟩, hQ q hq, hE q hq, sub_eq_zero.1 hq0⟩

/-- Every market-clearing price function is continuous. -/
theorem twoCountryPrice_continuousAt (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ × ℝ → ℝ}
    {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) : ContinuousAt P N := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [twoCountryPrice_near H h1 h2 hclear.self_of_nhds hε, hclear,
    continuousAt_fst.eventually (Ioi_mem_nhds h1), continuousAt_snd.eventually (Ioi_mem_nhds h2)]
    with x ⟨q, hq, hqc⟩ hx k1 k2
  rw [twoCountryClears_unique H k1 k2 hx hqc, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- Feenstra, (9.21)–(9.22), p. 315: every market-clearing world price `p^w(τ, τ*)` is
differentiable in the two tariffs jointly, with the derivative `twoCountryPriceDeriv`. Hypotheses:
the primitives, positive tariff factors, and market clearing near `N`. -/
theorem twoCountryPrice_hasFDerivAt (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ × ℝ → ℝ}
    {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) :
    HasFDerivAt P (twoCountryPriceDeriv (m' (P N * N.1)) (xs' (P N / N.2)) N (P N)) N := by
  obtain ⟨hQ0, hE0, -⟩ := hclear.self_of_nhds
  set μ := m' (P N * N.1) with hμ
  set ξ := xs' (P N / N.2) with hξ
  have hμ0 : μ < 0 := H.imports_neg _ hQ0
  have hξ0 : 0 < ξ := H.exports_pos _ hE0
  have hq : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => v.2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    (N, P N) := hasFDerivAt_snd
  have hτ : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => v.1.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (N, P N) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have hτs : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => v.1.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (N, P N) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have hinv := (hasDerivAt_inv h2.ne').comp_hasFDerivAt (N, P N) hτs
  have hA := (H.imports _ hQ0).comp_hasFDerivAt (N, P N) (hq.mul hτ)
  have hB := (show HasDerivAt xs ξ (P N * (N.2)⁻¹) from H.exports _ hE0).comp_hasFDerivAt (N, P N)
    (hq.mul hinv)
  have hF := hA.sub hB
  have hD : μ * N.1 - ξ / N.2 < 0 := by
    linarith [mul_neg_of_neg_of_pos hμ0 h1, div_pos hξ0 h2]
  have hD' : μ * N.1 * N.2 - ξ ≠ 0 := by
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ0 h1) h2
    exact (by linarith : μ * N.1 * N.2 - ξ < 0).ne
  have h := TwoSectorModels.scalarPath_hasFDerivAt (p := P) (t₀ := N) hF ?_
    (twoCountryPrice_continuousAt H h1 h2 hclear) (hclear.mono fun x hx => ?_)
  · refine h.congr_fderiv ?_
    ext
    · simp [twoCountryPriceDeriv, ← hμ]
      field_simp
    · simp [twoCountryPriceDeriv, ← hμ]
      field_simp
  · simp only [smul_add, neg_smul, smul_neg, Function.comp_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero, smul_eq_mul,
      mul_zero, ContinuousLinearMap.coe_snd', mul_one, zero_add, neg_apply, Prod.snd_zero, neg_zero,
      ne_eq, ← hμ]
    rw [← div_eq_mul_inv]
    linarith
  · simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply]
    rw [sub_eq_zero, ← div_eq_mul_inv]
    exact hx.2.2

/-- Feenstra, (9.21)–(9.22), p. 315, existence form: from one equilibrium `p₀` at the tariffs `N`,
the world price is, near `N`, a function `p^w(τ, τ*)` of the tariffs. It clears the market, is the
only clearing price, and is differentiable at `N` with `∂p^w/∂τ < 0 < ∂p^w/∂τ*`. -/
theorem twoCountryPrice_exists (H : TwoCountryMarket m m' xs xs' Q E) {N : ℝ × ℝ} {p₀ : ℝ}
    (h1 : 0 < N.1) (h2 : 0 < N.2) (h0 : twoCountryClears m xs Q E N p₀) :
    ∃ P : ℝ × ℝ → ℝ, P N = p₀ ∧ (∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) ∧
      (∀ᶠ x in 𝓝 N, ∀ q, twoCountryClears m xs Q E x q → q = P x) ∧
      HasFDerivAt P (twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀) N ∧
      twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (1, 0) < 0 ∧
      0 < twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (0, 1) := by
  have hex : ∀ᶠ x in 𝓝 N, ∃ q, twoCountryClears m xs Q E x q :=
    (twoCountryPrice_near H h1 h2 h0 one_pos).mono fun x ⟨q, _, hq⟩ => ⟨q, hq⟩
  obtain ⟨P, hP⟩ := hex.choice
  have hPN : P N = p₀ := twoCountryClears_unique H h1 h2 hP.self_of_nhds h0
  have hd := twoCountryPrice_hasFDerivAt H h1 h2 hP
  rw [hPN] at hd
  refine ⟨P, hPN, hP, ?_, hd, twoCountryPriceDeriv_signs (H.imports_neg _ h0.1)
    (H.exports_pos _ h0.2.1) h1 h2 (twoCountryClears_pos H h1 h0)⟩
  filter_upwards [hP, continuousAt_fst.eventually (Ioi_mem_nhds h1),
    continuousAt_snd.eventually (Ioi_mem_nhds h2)] with x hx k1 k2 q hq
  exact twoCountryClears_unique H k1 k2 hq hx

/-- The world price along a differentiable curve `c(s)` of tariff pairs: any market-clearing price
path is differentiable, with the derivative given by the chain rule. -/
theorem twoCountryPrice_hasDerivAt_curve (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ → ℝ}
    {c : ℝ → ℝ × ℝ} {s₀ : ℝ} {c' : ℝ × ℝ} (h1 : 0 < (c s₀).1) (h2 : 0 < (c s₀).2)
    (hc : HasDerivAt c c' s₀) (hclear : ∀ᶠ s in 𝓝 s₀, twoCountryClears m xs Q E (c s) (P s)) :
    HasDerivAt P (twoCountryPriceDeriv (m' (P s₀ * (c s₀).1)) (xs' (P s₀ / (c s₀).2)) (c s₀)
      (P s₀) c') s₀ := by
  obtain ⟨R, -, -, huniq, hd, -, -⟩ := twoCountryPrice_exists H h1 h2 hclear.self_of_nhds
  refine (hd.comp_hasDerivAt (x := s₀) hc).congr_of_eventuallyEq ?_
  filter_upwards [hclear, hc.continuousAt.eventually huniq] with s hs hu using hu _ hs

/-- Feenstra, (9.22), p. 315 (Problem 9.4), world price solved from (9.21): let `P(s) = p^w(s, τ*)`
clear the market near `τ`. Then `P` is differentiable, `∂p^w/∂τ = -m' p^w/(m' τ - x*'/τ*) < 0`,
and the domestic price rises, `∂p/∂τ = p^w + τ ∂p^w/∂τ > 0`. -/
theorem equation_9_22_tau_solved (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ → ℝ} {τ τs : ℝ}
    (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τ, twoCountryClears m xs Q E (s, τs) (P s)) :
    ∃ a : ℝ, HasDerivAt P a τ ∧ HasDerivAt (fun s => P s * s) (P τ + τ * a) τ ∧
      a = -m' (P τ * τ) * P τ / (m' (P τ * τ) * τ - xs' (P τ / τs) / τs) ∧ a < 0 ∧
      0 < P τ + τ * a := by
  have h := twoCountryPrice_hasDerivAt_curve H (c := fun s => (s, τs)) (c' := (1, 0)) hτ hτs
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ τs)) hclear
  obtain ⟨hQ0, hE0, -⟩ := hclear.self_of_nhds
  refine ⟨_, h, ((h.fun_mul (hasDerivAt_id' τ)).congr_deriv (by ring)), ?_⟩
  exact equation_9_22_tau (hclear.mono fun s hs => hs.2.2) h (H.imports _ hQ0) (H.exports _ hE0)
    (H.imports_neg _ hQ0) (H.exports_pos _ hE0)
    (twoCountryClears_pos H hτ hclear.self_of_nhds) hτ hτs

/-- Feenstra, (9.22), p. 315 (Problem 9.4), world price solved from (9.21): let `P(s) = p^w(τ, s)`
clear the market near `τ*`. Then `P` is differentiable,
`∂p^w/∂τ* = -x*' p^w/(τ* (m' τ τ* - x*')) > 0`, and the foreign price `p* = p^w/τ*` falls. -/
theorem equation_9_22_tauStar_solved (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ → ℝ}
    {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (τ, s) (P s)) :
    ∃ b : ℝ, HasDerivAt P b τs ∧
      HasDerivAt (fun s => P s / s) ((b * τs - P τs * 1) / τs ^ 2) τs ∧
      b = -xs' (P τs / τs) * P τs / (τs * (m' (P τs * τ) * τ * τs - xs' (P τs / τs))) ∧ 0 < b ∧
      (b * τs - P τs * 1) / τs ^ 2 < 0 := by
  have h := twoCountryPrice_hasDerivAt_curve H (c := fun s => (τ, s)) (c' := (0, 1)) hτ hτs
    ((hasDerivAt_const τs τ).prodMk (hasDerivAt_id' τs)) hclear
  obtain ⟨hQ0, hE0, -⟩ := hclear.self_of_nhds
  refine ⟨_, h, h.fun_div (hasDerivAt_id' τs) hτs.ne', ?_⟩
  exact equation_9_22_tauStar (hclear.mono fun s hs => hs.2.2) h (H.imports _ hQ0)
    (H.exports _ hE0) (H.imports_neg _ hQ0) (H.exports_pos _ hE0)
    (twoCountryClears_pos H hτ hclear.self_of_nhds) hτ hτs

/-- Feenstra, Problem 9.4, p. 336, world price solved from (9.21): if `p^w(τ, τ*)` clears the market
near the tariff pair `(τ, τ*)`, its partial derivatives exist and satisfy the four inequalities
(9.22), as do those of `p = p^w τ` and `p* = p^w/τ*`. -/
theorem problem_9_4_solved (H : TwoCountryMarket m m' xs xs' Q E) {pw : ℝ → ℝ → ℝ} {τ τs : ℝ}
    (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ x : ℝ × ℝ in 𝓝 (τ, τs), twoCountryClears m xs Q E x (pw x.1 x.2)) :
    ∃ a b : ℝ, HasDerivAt (fun s => pw s τs) a τ ∧ HasDerivAt (fun s => pw τ s) b τs ∧
      HasDerivAt (fun s => pw s τs * s) (pw τ τs + τ * a) τ ∧
      HasDerivAt (fun s => pw τ s / s) ((b * τs - pw τ τs * 1) / τs ^ 2) τs ∧
      a < 0 ∧ 0 < pw τ τs + τ * a ∧ 0 < b ∧ (b * τs - pw τ τs * 1) / τs ^ 2 < 0 := by
  have c1 : ContinuousAt (fun s : ℝ => (s, τs)) τ := continuousAt_id.prodMk continuousAt_const
  have c2 : ContinuousAt (fun s : ℝ => (τ, s)) τs := continuousAt_const.prodMk continuousAt_id
  obtain ⟨a, ha, ha', -, ha1, ha2⟩ :=
    equation_9_22_tau_solved H (P := fun s => pw s τs) hτ hτs (c1.eventually hclear)
  obtain ⟨b, hb, hb', -, hb1, hb2⟩ :=
    equation_9_22_tauStar_solved H (P := fun s => pw τ s) hτ hτs (c2.eventually hclear)
  exact ⟨a, b, ha, hb, ha', hb', ha1, ha2, hb1, hb2⟩

/-- Feenstra, Problem 9.4, p. 336, existence form: from one equilibrium `p₀` at `(τ, τ*)`, a
market-clearing `p^w(τ, τ*)` exists nearby and satisfies the inequalities (9.22). -/
theorem problem_9_4_exists (H : TwoCountryMarket m m' xs xs' Q E) {τ τs p₀ : ℝ}
    (hτ : 0 < τ) (hτs : 0 < τs) (h0 : twoCountryClears m xs Q E (τ, τs) p₀) :
    ∃ (pw : ℝ → ℝ → ℝ) (a b : ℝ), pw τ τs = p₀ ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 (τ, τs), twoCountryClears m xs Q E x (pw x.1 x.2)) ∧
      HasDerivAt (fun s => pw s τs) a τ ∧ HasDerivAt (fun s => pw τ s) b τs ∧
      a < 0 ∧ 0 < p₀ + τ * a ∧ 0 < b ∧ (b * τs - p₀ * 1) / τs ^ 2 < 0 := by
  obtain ⟨P, hP0, hP, -⟩ := twoCountryPrice_exists H (N := (τ, τs)) hτ hτs h0
  obtain ⟨a, b, ha, hb, -, -, h⟩ :=
    problem_9_4_solved H (pw := fun x y => P (x, y)) hτ hτs hP
  simp only [hP0] at h
  exact ⟨fun x y => P (x, y), a, b, hP0, hP, ha, hb, h⟩

/-- Feenstra, (9.25a) and (9.26a), pp. 316–317, world price solved from (9.21): along the
market-clearing `P(s) = p^w(s, τ*)`, the reduced form `G[p^w(τ, τ*), τ]` has derivative
`G_p ∂p^w/∂τ + G_τ`, where `∂p^w/∂τ < 0` exists. -/
theorem equation_9_25a_solved (H : TwoCountryMarket m m' xs xs' Q E) {G : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τ, twoCountryClears m xs Q E (s, τs) (P s))
    (hG : HasFDerivAt G L (P τ, τ)) :
    ∃ a : ℝ, HasDerivAt P a τ ∧ a < 0 ∧
      HasDerivAt (fun s => G (P s, s)) (L (1, 0) * a + L (0, 1)) τ := by
  obtain ⟨a, ha, -, -, ha0, -⟩ := equation_9_22_tau_solved H hτ hτs hclear
  exact ⟨a, ha, ha0, equation_9_25a hG ha⟩

/-- Feenstra, (9.25b) and (9.26b), p. 317, world price solved from (9.21): along the
market-clearing `P(s) = p^w(τ, s)`, the foreign reduced form has derivative
`G*_p ∂p^w/∂τ* + G*_τ*`, where `∂p^w/∂τ* > 0` exists. -/
theorem equation_9_25b_solved (H : TwoCountryMarket m m' xs xs' Q E) {Gs : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (τ, s) (P s))
    (hG : HasFDerivAt Gs L (P τs, τs)) :
    ∃ b : ℝ, HasDerivAt P b τs ∧ 0 < b ∧
      HasDerivAt (fun s => Gs (P s, s)) (L (1, 0) * b + L (0, 1)) τs := by
  obtain ⟨b, hb, -, -, hb0, -⟩ := equation_9_22_tauStar_solved H hτ hτs hclear
  exact ⟨b, hb, hb0, equation_9_25b hG hb⟩

/-- Feenstra, (9.26) and (9.27), pp. 317–318, world price solved from (9.21): the foreign tariff
moves the home objective only through the world price, `G̃_τ* = G_p ∂p^w/∂τ*` with
`∂p^w/∂τ* > 0`, so a foreign tariff hurts home when `G_p < 0`. -/
theorem equation_9_26_cross_solved (H : TwoCountryMarket m m' xs xs' Q E) {G : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (τ, s) (P s))
    (hG : HasFDerivAt G L (P τs, τ)) :
    ∃ b : ℝ, HasDerivAt P b τs ∧ 0 < b ∧ HasDerivAt (fun s => G (P s, τ)) (L (1, 0) * b) τs ∧
      (L (1, 0) < 0 → L (1, 0) * b < 0) := by
  obtain ⟨b, hb, -, -, hb0, -⟩ := equation_9_22_tauStar_solved H hτ hτs hclear
  exact ⟨b, hb, hb0, equation_9_26_cross hG hb, fun h => mul_neg_of_neg_of_pos h hb0⟩

/-- Feenstra, (9.29), p. 319, solved: let the world price stay at `π` along the tariff pairs
`(T(s), s)`, that is, `π` clears the market at each of them for `s` near `τ*`. Then the locus `T` is
differentiable with slope `dτ/dτ* = -(∂p^w/∂τ*)/(∂p^w/∂τ) > 0`. The locus is not assumed
differentiable or continuous. -/
theorem equation_9_29_solved (H : TwoCountryMarket m m' xs xs' Q E) {T : ℝ → ℝ} {π τs : ℝ}
    (hT : 0 < T τs) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (T s, s) π) :
    HasDerivAt T (-(twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (0, 1) /
        twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (1, 0))) τs ∧
      0 < -(twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (0, 1) /
        twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (1, 0)) := by
  have h0 := hclear.self_of_nhds
  have hπ : 0 < π := twoCountryClears_pos H hT h0
  have hμ := H.imports_neg _ h0.1
  have hξ := H.exports_pos _ h0.2.1
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (x := (T τs, τs)) hμ hξ hT hτs hπ
  refine ⟨?_, neg_pos.2 (div_neg_of_pos_of_neg hs2 hs1)⟩
  have hdiv : HasDerivAt (fun s : ℝ => π / s) (-π / τs ^ 2) τs :=
    ((hasDerivAt_const τs π).fun_div (hasDerivAt_id' τs) hτs.ne').congr_deriv (by ring)
  have hz : HasDerivAt (fun s => π * T s) (xs' (π / τs) * (-π / τs ^ 2) / m' (π * T τs)) τs :=
    TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (x := fun s => π * T s)
      (s := fun s => xs (π / s)) (H.isOpen_home.mem_nhds h0.1)
      (TariffsDumping.strictAntiOn_of_hasDerivAt_neg H.convex_home H.imports H.imports_neg)
      (hclear.mono fun s hs => hs.1) (hclear.mono fun s hs => hs.2.2) (H.imports _ h0.1)
      ((H.exports _ h0.2.1).comp τs hdiv) hμ.ne
  have hT' := hz.const_mul π⁻¹
  simp only [inv_mul_cancel_left₀ hπ.ne'] at hT'
  refine hT'.congr_deriv ?_
  rw [(twoCountryPriceDeriv_partials _ _ _ _).1, (twoCountryPriceDeriv_partials _ _ _ _).2]
  set μ := m' (π * T τs)
  set ξ := xs' (π / τs)
  have hD : μ * T τs * τs - ξ ≠ 0 := by
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ hT) hτs
    exact (by linarith : μ * T τs * τs - ξ < 0).ne
  have hμ' := hμ.ne
  have e : μ * T τs - ξ / τs = (μ * T τs * τs - ξ) / τs := by field_simp
  have hD' : τs * μ * T τs - ξ ≠ 0 := by
    have e' : τs * μ * T τs - ξ = μ * T τs * τs - ξ := by ring
    rwa [e']
  simp only [e]
  field_simp

/-- Feenstra, (9.29), p. 319, existence form: through every equilibrium `(τ₀, τ*₀, π)` there passes
a locus `τ = T(τ*)` of tariffs that keep the world price at `π`, with a positive slope. -/
theorem equation_9_29_exists (H : TwoCountryMarket m m' xs xs' Q E) {τ₀ τs π : ℝ}
    (hτ : 0 < τ₀) (hτs : 0 < τs) (h0 : twoCountryClears m xs Q E (τ₀, τs) π) :
    ∃ (T : ℝ → ℝ) (T' : ℝ), T τs = τ₀ ∧
      (∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (T s, s) π) ∧ HasDerivAt T T' τs ∧ 0 < T' := by
  have hπ : 0 < π := twoCountryClears_pos H hτ h0
  have hdiv : HasDerivAt (fun s : ℝ => π / s) (-π / τs ^ 2) τs :=
    ((hasDerivAt_const τs π).fun_div (hasDerivAt_id' τs) hτs.ne').congr_deriv (by ring)
  obtain ⟨z, hz0, hz, -, -⟩ := TariffsDumping.separableAntitonePath_exists
    (s := fun s => xs (π / s)) H.isOpen_home
    (TariffsDumping.strictAntiOn_of_hasDerivAt_neg H.convex_home H.imports H.imports_neg)
    (fun q hq => (H.imports q hq).continuousAt.continuousWithinAt) h0.1 h0.2.2
    (H.imports _ h0.1) (H.imports_neg _ h0.1).ne ((H.exports _ h0.2.1).comp τs hdiv)
  have hT0 : z τs / π = τ₀ := by rw [hz0]; field_simp
  have hc : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (z s / π, s) π := by
    filter_upwards [hz, hdiv.continuousAt.eventually (H.isOpen_foreign.mem_nhds h0.2.1)]
      with s hs hE
    have e : π * (z s / π) = z s := by field_simp
    exact ⟨by simpa only [e] using hs.1, hE, by simpa only [e] using hs.2⟩
  obtain ⟨h1, h2⟩ := equation_9_29_solved H (T := fun s => z s / π) (by simpa only [hT0]) hτs hc
  exact ⟨fun s => z s / π, _, hT0, hc, h1, h2⟩

/-- An instance of `TwoCountryMarket`: `m(p) = 2 - p` and `x*(p*) = p*` on all positive prices. -/
theorem twoCountryMarket_linear :
    TwoCountryMarket (fun p => 2 - p) (fun _ => -1) (fun p => p) (fun _ => 1) (Ioi 0) (Ioi 0) where
  isOpen_home := isOpen_Ioi
  convex_home := convex_Ioi 0
  home_pos := fun _ hq => hq
  isOpen_foreign := isOpen_Ioi
  convex_foreign := convex_Ioi 0
  imports := fun q _ => (hasDerivAt_id' q).const_sub 2
  imports_neg := fun _ _ => by norm_num
  exports := fun q _ => hasDerivAt_id' q
  exports_pos := fun _ _ => one_pos

/-- In the linear economy `p^w(τ, τ*) = 2τ*/(τ τ* + 1)` clears the market at all positive
tariffs. -/
theorem twoCountryClears_linear {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    twoCountryClears (fun p => 2 - p) (fun p => p) (Ioi 0) (Ioi 0) x
      (2 * x.2 / (x.1 * x.2 + 1)) := by
  have hD : 0 < x.1 * x.2 + 1 := by positivity
  have hP : 0 < 2 * x.2 / (x.1 * x.2 + 1) := by positivity
  refine ⟨mul_pos hP h1, div_pos hP h2, ?_⟩
  simp only
  field_simp
  ring

/-- Non-vacuity of the solved theorems: in the linear economy at free trade (`τ = τ* = 1`,
`p^w = 1`) there are a differentiable world price near `(1, 1)` with the signs (9.22), and a
differentiable locus of tariffs with the world price fixed at 1, with positive slope. -/
theorem equation_9_29_exists_example :
    (∃ (pw : ℝ → ℝ → ℝ) (a b : ℝ), pw 1 1 = 1 ∧ HasDerivAt (fun s => pw s 1) a 1 ∧
      HasDerivAt (fun s => pw 1 s) b 1 ∧ a < 0 ∧ 0 < b) ∧
    ∃ (T : ℝ → ℝ) (T' : ℝ), T 1 = 1 ∧ (∀ᶠ s in 𝓝 (1 : ℝ),
      twoCountryClears (fun p => 2 - p) (fun p => p) (Ioi 0) (Ioi 0) (T s, s) 1) ∧
      HasDerivAt T T' 1 ∧ 0 < T' := by
  have h0 := twoCountryClears_linear (x := (1, 1)) one_pos one_pos
  norm_num at h0
  obtain ⟨pw, a, b, h1, -, h2, h3, h4, -, h5, -⟩ :=
    problem_9_4_exists twoCountryMarket_linear one_pos one_pos h0
  exact ⟨⟨pw, a, b, h1, h2, h3, h4, h5⟩,
    equation_9_29_exists twoCountryMarket_linear one_pos one_pos h0⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bagwell–Staiger with the world price solved from market clearing (Feenstra, Ch. 9, pp. 316–321)

The theorems of `BagwellStaiger` on Nash tariffs and reciprocity take the world price `p^w(τ, τ*)`
as differentiable with nonzero partial derivatives. Here `p^w` is any function that clears the
market (9.21) near the Nash equilibrium, with primitives `TwoCountryMarket` (`m' < 0 < x*'`); its
derivative and the signs (9.22) come from `twoCountryPrice_hasFDerivAt`.

* (9.26): `bagwellStaiger_reducedForm_fderiv_solved`,
  `bagwellStaiger_reducedForm_fderiv_foreign_solved`.
* `bagwellStaigerNash`: each tariff is a (local) best response; `bagwellStaigerNash_foc`: this
  implies the first-order conditions (9.25).
* Theorem (a), p. 317: `bagwellStaiger_a_book_solved` (the Nash equilibrium is not efficient),
  `bagwellStaiger_a_belowLeft_solved` (with `G_p < 0 < G*_p` lowering both tariffs a little benefits
  both countries, Figure 9.3), `bagwellStaiger_a_exists` (from a single equilibrium price).
* Reciprocity, p. 320: `bagwellStaiger_reciprocity_gains_solved`: along the locus of tariffs that
  keep the world price at its Nash level, small tariff cuts benefit both countries (Figure 9.4).
* `bagwellStaiger_tariffWar_example`: a tariff war between two welfare-maximising governments with
  linear demand and supply, Nash tariffs `(2, 3/2)`, meets every hypothesis.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

variable {m m' xs xs' : ℝ → ℝ} {Q E : Set ℝ}

/-- Feenstra, (9.26a), p. 317, world price solved from (9.21): the home reduced form
`G̃(x) = G[p^w(x), τ]` is differentiable with partials `G̃_τ = G_p ∂p^w/∂τ + G_τ` and
`G̃_τ* = G_p ∂p^w/∂τ*`, where `∂p^w/∂τ`, `∂p^w/∂τ*` are those of `twoCountryPriceDeriv`. -/
theorem bagwellStaiger_reducedForm_fderiv_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G P : ℝ × ℝ → ℝ} {LG : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2)
    (hclear : ∀ᶠ y in 𝓝 x, twoCountryClears m xs Q E y (P y))
    (hG : HasFDerivAt G LG (P x, x.1)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => G (P y, y.1)) L x ∧
      L (1, 0) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (1, 0) + LG (0, 1) ∧
      L (0, 1) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (0, 1) :=
  bagwellStaiger_reducedForm_fderiv hG (twoCountryPrice_hasFDerivAt H h1 h2 hclear)

/-- Feenstra, (9.26b), p. 317, world price solved from (9.21): the foreign reduced form
`G̃*(x) = G*[p^w(x), τ*]` is differentiable with partials `G̃*_τ = G*_p ∂p^w/∂τ` and
`G̃*_τ* = G*_p ∂p^w/∂τ* + G*_τ*`. -/
theorem bagwellStaiger_reducedForm_fderiv_foreign_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {Gs P : ℝ × ℝ → ℝ} {LG : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2)
    (hclear : ∀ᶠ y in 𝓝 x, twoCountryClears m xs Q E y (P y))
    (hG : HasFDerivAt Gs LG (P x, x.2)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => Gs (P y, y.2)) L x ∧
      L (1, 0) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (1, 0) ∧
      L (0, 1) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (0, 1) + LG (0, 1) :=
  bagwellStaiger_reducedForm_fderiv_foreign hG (twoCountryPrice_hasFDerivAt H h1 h2 hclear)

/-- Nash equilibrium in tariffs, p. 317: each country's tariff maximises its own reduced form
(9.26), given the tariff of the other. Only a local maximum is required, which every (interior) Nash
equilibrium satisfies. -/
def bagwellStaigerNash (G Gs P : ℝ × ℝ → ℝ) (N : ℝ × ℝ) : Prop :=
  IsLocalMax (fun s => G (P (s, N.2), s)) N.1 ∧ IsLocalMax (fun s => Gs (P (N.1, s), s)) N.2

/-- Feenstra, (9.25a) and (9.25b), pp. 316–317: a Nash equilibrium in tariffs satisfies the
first-order conditions `G_p ∂p^w/∂τ + G_τ = 0` and `G*_p ∂p^w/∂τ* + G*_τ* = 0`, with the world
price solved from (9.21). -/
theorem bagwellStaigerNash_foc (H : TwoCountryMarket m m' xs xs' Q E) {G Gs P : ℝ × ℝ → ℝ}
    {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) :
    LG (1, 0) * twoCountryPriceDeriv (m' (P N * N.1)) (xs' (P N / N.2)) N (P N) (1, 0) +
        LG (0, 1) = 0 ∧
      LGs (1, 0) * twoCountryPriceDeriv (m' (P N * N.1)) (xs' (P N / N.2)) N (P N) (0, 1) +
        LGs (0, 1) = 0 := by
  obtain ⟨L, hL, hL1, -⟩ := bagwellStaiger_reducedForm_fderiv_solved H h1 h2 hclear hG
  obtain ⟨Ls, hLs, -, hLs2⟩ :=
    bagwellStaiger_reducedForm_fderiv_foreign_solved H h1 h2 hclear hGs
  rw [← hL1, ← hLs2]
  exact ⟨hN.1.hasDerivAt_eq_zero (twoCountry_partial_fst hL),
    hN.2.hasDerivAt_eq_zero (twoCountry_partial_snd hLs)⟩

/-- Feenstra, Theorem (a) (Bagwell and Staiger 1999; Grossman and Helpman 1995a), p. 317, from
primitives: let `p^w(τ, τ*)` clear the market (9.21) near the Nash equilibrium `N` in tariffs, with
`m' < 0 < x*'`. If both governments care about the terms of trade at `N` (`G_p ≠ 0`, `G*_p ≠ 0`),
then `N` is not efficient. The differentiability of `p^w`, its nonzero partial derivatives and the
conditions (9.25) are all derived. -/
theorem bagwellStaiger_a_book_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G Gs P : ℝ × ℝ → ℝ} {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) (hGp : LG (1, 0) ≠ 0) (hGsp : LGs (1, 0) ≠ 0) :
    ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) N := by
  have h0 := hclear.self_of_nhds
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (H.imports_neg _ h0.1) (H.exports_pos _ h0.2.1)
    h1 h2 (twoCountryClears_pos H h1 h0)
  obtain ⟨f1, f2⟩ := bagwellStaigerNash_foc H h1 h2 hclear hG hGs hN
  exact bagwellStaiger_a_book hG hGs (twoCountryPrice_hasFDerivAt H h1 h2 hclear) f1 f2 hGp hGsp
    hs1.ne hs2.ne'

/-- Feenstra, Theorem (a), p. 317 and Figure 9.3, from primitives: with the hypotheses of
`bagwellStaiger_a_book_solved` and the book's signs (a higher world price hurts home, `G_p < 0`, and
benefits the foreign country, `G*_p > 0`), there is a direction `v` that lowers both tariffs such
that every small move from the Nash equilibrium along `v` leads to a market equilibrium with both
objectives strictly higher. -/
theorem bagwellStaiger_a_belowLeft_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G Gs P : ℝ × ℝ → ℝ} {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) (hGp : LG (1, 0) < 0) (hGsp : 0 < LGs (1, 0)) :
    ∃ v : ℝ × ℝ, v.1 < 0 ∧ v.2 < 0 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      twoCountryClears m xs Q E (N + s • v) (P (N + s • v)) ∧
      G (P N, N.1) < G (P (N + s • v), (N + s • v).1) ∧
      Gs (P N, N.2) < Gs (P (N + s • v), (N + s • v).2) := by
  have h0 := hclear.self_of_nhds
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (H.imports_neg _ h0.1) (H.exports_pos _ h0.2.1)
    h1 h2 (twoCountryClears_pos H h1 h0)
  obtain ⟨f1, f2⟩ := bagwellStaigerNash_foc H h1 h2 hclear hG hGs hN
  obtain ⟨L, hL, hL1, hL2⟩ := bagwellStaiger_reducedForm_fderiv_solved H h1 h2 hclear hG
  obtain ⟨Ls, hLs, hLs1, hLs2⟩ :=
    bagwellStaiger_reducedForm_fderiv_foreign_solved H h1 h2 hclear hGs
  have k1 : L (0, 1) < 0 := by rw [hL2]; exact mul_neg_of_neg_of_pos hGp hs2
  have k2 : Ls (1, 0) < 0 := by rw [hLs1]; exact mul_neg_of_pos_of_neg hGsp hs1
  obtain ⟨δ, hδ, h⟩ := bagwellStaiger_a hL hLs (hL1.trans f1) (hLs2.trans f2) k1.ne k2.ne
  refine ⟨(Ls (1, 0), L (0, 1)), k2, k1, ?_⟩
  have hc : ContinuousAt (fun s : ℝ => N + s • (Ls (1, 0), L (0, 1))) 0 := by fun_prop
  have hc' : ∀ᶠ s in 𝓝[>] (0 : ℝ), twoCountryClears m xs Q E (N + s • (Ls (1, 0), L (0, 1)))
      (P (N + s • (Ls (1, 0), L (0, 1)))) :=
    (hc.eventually (by simpa using hclear)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc', Ioo_mem_nhdsGT hδ] with s hs hsδ using ⟨hs, h s hsδ⟩

/-- Feenstra, Theorem (a), p. 317, existence form: let `p₀` clear the market at the tariffs `N`
and let the Nash first-order conditions (9.25) hold there, with the partial derivatives of `p^w`
written in terms of the primitives (`twoCountryPriceDeriv`). Then near `N` there is a unique
market-clearing world price `p^w(τ, τ*)`, and with `G_p, G*_p ≠ 0` the tariffs `N` are not
efficient. -/
theorem bagwellStaiger_a_exists (H : TwoCountryMarket m m' xs xs' Q E) {G Gs : ℝ × ℝ → ℝ}
    {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} {p₀ : ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (h0 : twoCountryClears m xs Q E N p₀) (hG : HasFDerivAt G LG (p₀, N.1))
    (hGs : HasFDerivAt Gs LGs (p₀, N.2))
    (hnash : LG (1, 0) * twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (1, 0) +
      LG (0, 1) = 0)
    (hnashs : LGs (1, 0) * twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (0, 1) +
      LGs (0, 1) = 0) (hGp : LG (1, 0) ≠ 0) (hGsp : LGs (1, 0) ≠ 0) :
    ∃ P : ℝ × ℝ → ℝ, P N = p₀ ∧ (∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) ∧
      (∀ᶠ x in 𝓝 N, ∀ q, twoCountryClears m xs Q E x q → q = P x) ∧
      ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) N := by
  obtain ⟨P, hPN, hP, hu, hd, hs1, hs2⟩ := twoCountryPrice_exists H h1 h2 h0
  exact ⟨P, hPN, hP, hu, bagwellStaiger_a_book (by rwa [hPN]) (by rwa [hPN]) hd hnash hnashs hGp
    hGsp hs1.ne hs2.ne'⟩

/-- A function with a negative derivative at `a` is higher just to the left of `a`. -/
theorem bagwellStaiger_left_gain {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) (hneg : f' < 0) :
    ∀ᶠ s in 𝓝[<] a, f a < f s := by
  have h : ∀ᶠ s in 𝓝[≠] a, slope f a s < 0 := hf.tendsto_slope.eventually (Iio_mem_nhds hneg)
  filter_upwards [h.filter_mono (nhdsWithin_mono a fun s (hs : s < a) => hs.ne),
    self_mem_nhdsWithin] with s hs hsa
  have hsa : s < a := hsa
  rw [slope_def_field, div_neg_iff] at hs
  rcases hs with h | h
  · linarith [h.1]
  · linarith [h.2]

/-- Feenstra, p. 320 and Figure 9.4 (reciprocity), from primitives: at a Nash equilibrium `N` with
`G_p < 0 < G*_p`, there is a differentiable, increasing locus `τ = T(τ*)` of tariffs through `N`
at which the market still clears at the Nash world price, and small reciprocal tariff cuts along it
raise both objectives. -/
theorem bagwellStaiger_reciprocity_gains_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G Gs P : ℝ × ℝ → ℝ} {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) (hGp : LG (1, 0) < 0) (hGsp : 0 < LGs (1, 0)) :
    ∃ (T : ℝ → ℝ) (T' : ℝ), T N.2 = N.1 ∧ HasDerivAt T T' N.2 ∧ 0 < T' ∧
      (∀ᶠ s in 𝓝 N.2, twoCountryClears m xs Q E (T s, s) (P N)) ∧
      ∀ᶠ s in 𝓝[<] N.2, T s < N.1 ∧ s < N.2 ∧ G (P N, N.1) < G (P N, T s) ∧
        Gs (P N, N.2) < Gs (P N, s) := by
  have h0 := hclear.self_of_nhds
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (H.imports_neg _ h0.1) (H.exports_pos _ h0.2.1)
    h1 h2 (twoCountryClears_pos H h1 h0)
  obtain ⟨f1, f2⟩ := bagwellStaigerNash_foc H h1 h2 hclear hG hGs hN
  have hGτ : LG (0, 1) < 0 := by linarith [mul_pos_of_neg_of_neg hGp hs1]
  have hGsτ : LGs (0, 1) < 0 := by linarith [mul_pos hGsp hs2]
  obtain ⟨T, T', hT0, hTc, hTd, hT'⟩ := equation_9_29_exists H h1 h2 h0
  refine ⟨T, T', hT0, hTd, hT', hTc, ?_⟩
  have d1 : HasDerivAt (fun s => G (P N, T s)) (LG (0, 1) * T') N.2 := by
    have h := twoCountry_partial_snd hG
    simp only at h
    rw [← hT0] at h
    exact h.comp N.2 hTd
  have d2 : HasDerivAt (fun s => Gs (P N, s)) (LGs (0, 1)) N.2 := twoCountry_partial_snd hGs
  have d3 : HasDerivAt (fun s => -T s) (-T') N.2 := hTd.fun_neg
  filter_upwards [bagwellStaiger_left_gain d1 (mul_neg_of_neg_of_pos hGτ hT'),
    bagwellStaiger_left_gain d2 hGsτ, bagwellStaiger_left_gain d3 (neg_lt_zero.2 hT'),
    self_mem_nhdsWithin] with s e1 e2 e3 e4
  simp only [hT0] at e1 e3
  exact ⟨by linarith, e4, e1, e2⟩

/-- Non-vacuity of the solved Bagwell–Staiger theorems: a tariff war with linear demand and supply,
`m(p) = 2 - p` and `x*(p*) = p*`, so `p^w = 2τ*/(τ τ* + 1)`. The home objective is consumer surplus
`(2 - p)²/2` plus tariff revenue, the foreign objective is export revenue at world prices
`p^w x*` less the cost `x*²/2`. The Nash equilibrium is `(τ, τ*) = (2, 3/2)`, with `G_p = -2` and
`G*_p = 2/3`; it is not efficient, and small reciprocal tariff cuts benefit both countries. -/
theorem bagwellStaiger_tariffWar_example :
    ∃ G Gs P : ℝ × ℝ → ℝ,
      (G = fun v => (2 - v.1 * v.2) ^ 2 / 2 + (v.2 - 1) * v.1 * (2 - v.1 * v.2)) ∧
      (Gs = fun v => v.1 * (v.1 / v.2) - (v.1 / v.2) ^ 2 / 2) ∧
      (P = fun x => 2 * x.2 / (x.1 * x.2 + 1)) ∧ bagwellStaigerNash G Gs P (2, 3 / 2) ∧
      ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) (2, 3 / 2) ∧
      ∃ (T : ℝ → ℝ) (T' : ℝ), T (3 / 2) = 2 ∧ HasDerivAt T T' (3 / 2) ∧ 0 < T' ∧
        ∀ᶠ s in 𝓝[<] (3 / 2 : ℝ), T s < 2 ∧ G (3 / 4, 2) < G (3 / 4, T s) ∧
          Gs (3 / 4, 3 / 2) < Gs (3 / 4, s) := by
  set G : ℝ × ℝ → ℝ := fun v => (2 - v.1 * v.2) ^ 2 / 2 + (v.2 - 1) * v.1 * (2 - v.1 * v.2)
    with hGdef
  set Gs : ℝ × ℝ → ℝ := fun v => v.1 * (v.1 / v.2) - (v.1 / v.2) ^ 2 / 2 with hGsdef
  set P : ℝ × ℝ → ℝ := fun x => 2 * x.2 / (x.1 * x.2 + 1) with hPdef
  have hPN : P (2, 3 / 2) = 3 / 4 := by simp only [hPdef]; norm_num
  have hclear : ∀ᶠ x in 𝓝 ((2, 3 / 2) : ℝ × ℝ),
      twoCountryClears (fun p => 2 - p) (fun p => p) (Ioi 0) (Ioi 0) x (P x) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      continuousAt_snd.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2))] with x k1 k2
    exact twoCountryClears_linear k1 k2
  have dG : DifferentiableAt ℝ G (P (2, 3 / 2), 2) := by simp only [hGdef]; fun_prop
  have dGs : DifferentiableAt ℝ Gs (P (2, 3 / 2), 3 / 2) := by
    have h2 : ((P (2, 3 / 2), 3 / 2) : ℝ × ℝ).2 ≠ 0 := by norm_num
    have h : DifferentiableAt ℝ (fun v : ℝ × ℝ => v.1 / v.2) (P (2, 3 / 2), 3 / 2) := by
      simp only [div_eq_mul_inv]
      exact differentiableAt_fst.mul (differentiableAt_snd.fun_inv h2)
    have h' : DifferentiableAt ℝ (fun v : ℝ × ℝ => (v.1 / v.2) ^ 2) (P (2, 3 / 2), 3 / 2) := h.pow 2
    simp only [hGsdef, div_eq_mul_inv _ (2 : ℝ)]
    exact (differentiableAt_fst.fun_mul h).fun_sub (h'.mul_const _)
  have g1 : fderiv ℝ G (P (2, 3 / 2), 2) (1, 0) = -2 := by
    refine (twoCountry_partial_fst dG.hasFDerivAt).unique ?_
    rw [hPN]
    have a1 := ((hasDerivAt_id' (3 / 4 : ℝ)).mul_const 2).const_sub 2
    have a2 := (hasDerivAt_id' (3 / 4 : ℝ)).const_mul (2 - 1)
    exact (((a1.fun_pow 2).div_const 2).fun_add (a2.fun_mul a1)).congr_deriv (by norm_num)
  have g2 : fderiv ℝ Gs (P (2, 3 / 2), 3 / 2) (1, 0) = 2 / 3 := by
    refine (twoCountry_partial_fst dGs.hasFDerivAt).unique ?_
    rw [hPN]
    have a1 := (hasDerivAt_id' (3 / 4 : ℝ)).div_const (3 / 2)
    exact (((hasDerivAt_id' (3 / 4 : ℝ)).fun_mul a1).fun_sub
      ((a1.fun_pow 2).div_const 2)).congr_deriv (by norm_num)
  have hN : bagwellStaigerNash G Gs P (2, 3 / 2) := by
    constructor
    · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with s hs
      have hs : (0 : ℝ) < s := hs
      have hD : 0 < s * (3 / 2) + 1 := by positivity
      have e : G (P (s, 3 / 2), s) = (2 + 6 * (s - 1)) / (s * (3 / 2) + 1) ^ 2 := by
        simp only [hGdef, hPdef]
        field_simp
        ring
      have e0 : G (P (2, 3 / 2), 2) = 1 / 2 := by rw [hPN]; simp only [hGdef]; norm_num
      simp only [e, e0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - 2)]
    · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)] with s hs
      have hs : (0 : ℝ) < s := hs
      have hD : 0 < 2 * s + 1 := by positivity
      have e : Gs (P (2, s), s) = (4 * s - 2) / (2 * s + 1) ^ 2 := by
        simp only [hGsdef, hPdef]
        field_simp
        ring
      have e0 : Gs (P (2, 3 / 2), 3 / 2) = 1 / 4 := by rw [hPN]; simp only [hGsdef]; norm_num
      simp only [e, e0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - 3 / 2)]
  refine ⟨G, Gs, P, rfl, rfl, rfl, hN, ?_, ?_⟩
  · exact bagwellStaiger_a_book_solved twoCountryMarket_linear (N := (2, 3 / 2)) (by norm_num)
      (by norm_num) hclear dG.hasFDerivAt dGs.hasFDerivAt hN (by rw [g1]; norm_num)
      (by rw [g2]; norm_num)
  · obtain ⟨T, T', k1, k2, k3, -, k4⟩ := bagwellStaiger_reciprocity_gains_solved
      twoCountryMarket_linear (N := (2, 3 / 2)) (by norm_num) (by norm_num) hclear
      dG.hasFDerivAt dGs.hasFDerivAt hN (by rw [g1]; norm_num) (by rw [g2]; norm_num)
    simp only [hPN] at k4
    exact ⟨T, T', k1, k2, k3, k4.mono fun s hs => ⟨hs.1, hs.2.2.1, hs.2.2.2⟩⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 9.1–9.3 with the solution paths solved (Feenstra, Chapter 9, pp. 335–336)

`problem_9_1` takes labour demand as differentiable, and `problem_9_2`, `problem_9_3` take the
tariffs `t_o(λ)`, `t_u(λ)` of organised and unorganised industries as differentiable. Here this is
proved from the equations that define them.

* Problem 9.1: `problem_9_1_solved` (no hypothesis on `L(p)` beyond `p f′(L(p)) = 1`),
  `problem_9_1_exists` (labour demand constructed), instance `problem_9_1_exists_instance`.
* `lobbyTariffOrganised_differentiableAt`: `t_o(λ)` is differentiable under the government's
  second-order condition `(1 − λ) y′ + (α + λ) m′ < 0` on an open interval of tariffs;
  `lobbyTariffUnorganised_differentiableAt`: `t_u(λ)` is differentiable with no such condition.
* Problems 9.2 and 9.3: `problem_9_2_solved`, `problem_9_3_solved`, `problems_9_2_9_3_exists` (from
  one pair of tariffs), instance `problems_9_2_9_3_exists_instance`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, Problem 9.1, p. 336, labour demand solved: if `p f′(L(p)) = 1` on an open convex set
of positive prices and `f″ < 0`, then labour demand is differentiable, `L′(p) = −f′(L)/(p f″(L)) >
0`, output has `y′(p) = −f′(L)²/(p f″(L)) > 0`, and the return `π(p)` is convex. No regularity of
`L` is assumed. -/
theorem problem_9_1_solved {f f' f'' Lsel : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hDpos : ∀ p ∈ D, 0 < p) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hneg : ∀ x, f'' x < 0)
    (hfoc : ∀ p ∈ D, p * f' (Lsel p) = 1) :
    (∀ p ∈ D, HasDerivAt Lsel (-f' (Lsel p) / (p * f'' (Lsel p))) p ∧
      0 < -f' (Lsel p) / (p * f'' (Lsel p))) ∧
    (∀ p ∈ D, HasDerivAt (fun q => f (Lsel q)) (-f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) p ∧
      0 < -f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) ∧
      ConvexOn ℝ D (fun q => q * f (Lsel q) - Lsel q) := by
  have hanti : StrictAntiOn f' univ :=
    TariffsDumping.strictAntiOn_of_hasDerivAt_neg convex_univ (fun x _ => hf' x) fun x _ => hneg x
  have hval : ∀ p ∈ D, f' (Lsel p) = p⁻¹ := fun p hp =>
    eq_inv_of_mul_eq_one_right (hfoc p hp)
  have hL : ∀ p ∈ D, HasDerivAt Lsel (-f' (Lsel p) / (p * f'' (Lsel p))) p := by
    intro p hp
    have hp0 := (hDpos p hp).ne'
    have hn := (hneg (Lsel p)).ne
    have h := TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (x := Lsel)
      (s := fun q => q⁻¹) univ_mem hanti (Eventually.of_forall fun _ => mem_univ _)
      ((hDo.eventually_mem hp).mono hval) (hf' (Lsel p)) (hasDerivAt_inv hp0) hn
    refine h.congr_deriv ?_
    rw [hval p hp]
    field_simp
  refine ⟨fun p hp => ⟨hL p hp, ?_⟩, problem_9_1 hD hDo hDpos hf hf' hneg
    (fun p hp => (hL p hp).differentiableAt) hfoc⟩
  rw [hval p hp]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.2 (hDpos p hp)))
    (mul_neg_of_pos_of_neg (hDpos p hp) (hneg _))

/-- Feenstra, Problem 9.1, p. 336, existence form: if at each price in `D` some labour input
satisfies `p f′(L) = 1`, there is exactly one labour demand function on `D`, and it has all the
properties of `problem_9_1_solved`. -/
theorem problem_9_1_exists {f f' f'' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hDpos : ∀ p ∈ D, 0 < p) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hneg : ∀ x, f'' x < 0)
    (hex : ∀ p ∈ D, ∃ x, p * f' x = 1) :
    ∃ Lsel : ℝ → ℝ, (∀ p ∈ D, ∀ x, p * f' x = 1 ↔ x = Lsel p) ∧
      (∀ p ∈ D, DifferentiableAt ℝ Lsel p) ∧
      (∀ p ∈ D, HasDerivAt (fun q => f (Lsel q)) (-f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) p ∧
        0 < -f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) ∧
      ConvexOn ℝ D (fun q => q * f (Lsel q) - Lsel q) := by
  choose! Lsel hLsel using hex
  have hanti : StrictAntiOn f' univ :=
    TariffsDumping.strictAntiOn_of_hasDerivAt_neg convex_univ (fun x _ => hf' x) fun x _ => hneg x
  obtain ⟨h1, h2, h3⟩ := problem_9_1_solved hD hDo hDpos hf hf' hneg hLsel
  refine ⟨Lsel, fun p hp x => ⟨fun hx => ?_, fun hx => hx ▸ hLsel p hp⟩,
    fun p hp => (h1 p hp).1.differentiableAt, h2, h3⟩
  exact hanti.injOn (mem_univ _) (mem_univ _)
    (mul_left_cancel₀ (hDpos p hp).ne' (hx.trans (hLsel p hp).symm))

/-- Non-vacuity of `problem_9_1_exists`: `f(L) = L − L²/2` on prices `p > 1`. -/
theorem problem_9_1_exists_instance :
    ∃ Lsel : ℝ → ℝ, (∀ p ∈ Ioi (1 : ℝ), ∀ x, p * (1 - x) = 1 ↔ x = Lsel p) ∧
      (∀ p ∈ Ioi (1 : ℝ), DifferentiableAt ℝ Lsel p) ∧
      ConvexOn ℝ (Ioi 1) (fun q => q * (Lsel q - Lsel q ^ 2 / 2) - Lsel q) := by
  obtain ⟨Lsel, h1, h2, -, h3⟩ := problem_9_1_exists (f := fun x => x - x ^ 2 / 2)
    (f' := fun x => 1 - x) (f'' := fun _ => -1) (convex_Ioi 1) isOpen_Ioi
    (fun p hp => lt_trans one_pos hp)
    (fun x => ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num))
    (fun x => (hasDerivAt_id' x).const_sub 1) (fun _ => by norm_num)
    (fun p hp => ⟨1 - p⁻¹, by
      have hp0 : p ≠ 0 := (lt_trans one_pos hp).ne'
      field_simp
      ring⟩)
  exact ⟨Lsel, h1, h2, h3⟩

/-- The tariff equation `t = −((δ − λ)/(α + λ)) y(1 + t)/m′` of Problem 9.2, cleared of
denominators: `(α + λ) m′ t + (δ − λ) y(1 + t) = 0`. -/
theorem lobbyTariff_iff {δ α μ m₁ t Y : ℝ} (hA : α + μ ≠ 0) (hm : m₁ ≠ 0) :
    t = -((δ - μ) / (α + μ)) * Y / m₁ ↔ (α + μ) * m₁ * t + (δ - μ) * Y = 0 := by
  rw [eq_div_iff hm, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hA]
  constructor <;> intro h <;> linarith

/-- The derivative of the cleared tariff equation in the tariff. -/
theorem lobbyTariff_partial {y : ℝ → ℝ} {y' δ α μ m₁ t : ℝ} (hy : HasDerivAt y y' (1 + t)) :
    HasDerivAt (fun q => (α + μ) * m₁ * q + (δ - μ) * y (1 + q))
      ((α + μ) * m₁ + (δ - μ) * y') t :=
  (((hasDerivAt_id' t).const_mul ((α + μ) * m₁)).fun_add
    ((hy.comp_const_add 1 t).const_mul (δ - μ))).congr_deriv (by ring)

/-- A path of tariffs solving the equation of Problem 9.2 is differentiable where the cleared
equation is strictly decreasing in the tariff on a neighbourhood `T`. -/
theorem lobbyTariff_differentiableAt {y tP : ℝ → ℝ} {T : Set ℝ} {δ α m₁ lam₀ y' : ℝ}
    (hA : 0 < α + lam₀) (hm : m₁ < 0) (hT : T ∈ 𝓝 (tP lam₀)) (hmem : ∀ᶠ μ in 𝓝 lam₀, tP μ ∈ T)
    (hanti : ∀ᶠ μ in 𝓝 lam₀, StrictAntiOn (fun q => (α + μ) * m₁ * q + (δ - μ) * y (1 + q)) T)
    (hy : HasDerivAt y y' (1 + tP lam₀)) (hD : (α + lam₀) * m₁ + (δ - lam₀) * y' ≠ 0)
    (hsol : ∀ᶠ μ in 𝓝 lam₀, tP μ = -((δ - μ) / (α + μ)) * y (1 + tP μ) / m₁) :
    DifferentiableAt ℝ tP lam₀ := by
  have hpos : ∀ᶠ μ in 𝓝 lam₀, 0 < α + μ :=
    (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hA)
  have hy2 : DifferentiableAt ℝ (fun v : ℝ × ℝ => y (1 + v.2)) (lam₀, tP lam₀) :=
    DifferentiableAt.comp (g := y) (f := fun v : ℝ × ℝ => 1 + v.2) (lam₀, tP lam₀)
      hy.differentiableAt (differentiableAt_snd.const_add 1)
  have hF : DifferentiableAt ℝ
      (fun v : ℝ × ℝ => (α + v.1) * m₁ * v.2 + (δ - v.1) * y (1 + v.2)) (lam₀, tP lam₀) :=
    (((differentiableAt_fst.const_add α).mul_const m₁).fun_mul differentiableAt_snd).fun_add
      ((differentiableAt_fst.const_sub δ).fun_mul hy2)
  have ha : HasDerivAt (fun μ => (α + μ) * m₁ * tP lam₀ + (δ - μ) * y (1 + tP lam₀))
      (m₁ * tP lam₀ - y (1 + tP lam₀)) lam₀ :=
    (((((hasDerivAt_id' lam₀).const_add α).mul_const m₁).mul_const (tP lam₀)).fun_add
      (((hasDerivAt_id' lam₀).const_sub δ).mul_const (y (1 + tP lam₀)))).congr_deriv (by ring)
  refine (TwoSectorModels.scalarPath_hasDerivAt_of_strictAntiOn
    (F := fun v : ℝ × ℝ => (α + v.1) * m₁ * v.2 + (δ - v.1) * y (1 + v.2)) hT hanti
    (fun q _ => ?_) hmem ?_ hF ha (lobbyTariff_partial hy) hD).differentiableAt
  · exact (((continuousAt_const.add continuousAt_id).mul continuousAt_const).mul
      continuousAt_const).add ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
  · filter_upwards [hsol, hpos] with μ h1 h2
    exact (lobbyTariff_iff h2.ne' hm.ne).1 h1

/-- Feenstra, Problem 9.2, p. 336: the tariff `t_o(λ)` of organised industries, solving
`t = −((1 − λ)/(α + λ)) y(1 + t)/m′`, is differentiable if the government's second-order condition
`(1 − λ) y′(1 + t) + (α + λ) m′ < 0` holds for tariffs in an open interval `T` that contains the
path and for `λ` near `λ₀`. -/
theorem lobbyTariffOrganised_differentiableAt {y yd tO : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ : ℝ}
    (hm : m₁ < 0) (hA : 0 < α + lam₀) (hTo : IsOpen T) (hTc : Convex ℝ T)
    (hyd : ∀ t ∈ T, HasDerivAt y (yd (1 + t)) (1 + t))
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁) :
    DifferentiableAt ℝ tO lam₀ := by
  have hT0 := hO.self_of_nhds.1
  refine lobbyTariff_differentiableAt hA hm (hTo.mem_nhds hT0) (hO.mono fun _ h => h.1) ?_
    (hyd _ hT0) (by linarith [hsoc.self_of_nhds _ hT0]) (hO.mono fun _ h => h.2)
  filter_upwards [hsoc] with μ hμ
  exact TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
    (fun t ht => lobbyTariff_partial (hyd t ht)) fun t ht => by linarith [hμ t ht]

/-- The cleared tariff equation of an unorganised industry is strictly decreasing in the tariff
whenever output is nondecreasing in the price. -/
theorem lobbyTariffUnorganised_strictAnti {y : ℝ → ℝ} {m₁ α μ : ℝ} (hm : m₁ < 0)
    (hA : 0 < α + μ) (hμ : 0 < μ) (hy : Monotone y) :
    StrictAntiOn (fun q => (α + μ) * m₁ * q + (0 - μ) * y (1 + q)) univ := by
  intro a _ b _ hab
  have h1 : y (1 + a) ≤ y (1 + b) := hy (by linarith)
  have h2 : (α + μ) * m₁ * b < (α + μ) * m₁ * a :=
    mul_lt_mul_of_neg_left hab (mul_neg_of_pos_of_neg hA hm)
  have h3 := mul_le_mul_of_nonneg_left h1 hμ.le
  simp only
  linarith

/-- Feenstra, Problem 9.2, p. 336: the tariff `t_u(λ)` of unorganised industries, solving
`t = −((0 − λ)/(α + λ)) y(1 + t)/m′`, is differentiable; monotone output makes the second-order
condition automatic. -/
theorem lobbyTariffUnorganised_differentiableAt {y tU : ℝ → ℝ} {m₁ α lam₀ yu' : ℝ} (hm : m₁ < 0)
    (hA : 0 < α + lam₀) (hl0 : 0 < lam₀) (hy : Monotone y)
    (hyu : HasDerivAt y yu' (1 + tU lam₀))
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁) :
    DifferentiableAt ℝ tU lam₀ := by
  have hyu' : 0 ≤ yu' := hyu.deriv ▸ hy.deriv_nonneg
  refine lobbyTariff_differentiableAt hA hm univ_mem (Eventually.of_forall fun _ => mem_univ _) ?_
    hyu ?_ hU
  · filter_upwards [Ioi_mem_nhds hl0,
      (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hA)] with μ h1 h2
    exact lobbyTariffUnorganised_strictAnti hm h2 h1 hy
  · have h1 := mul_neg_of_pos_of_neg hA hm
    have h2 := mul_nonneg hl0.le hyu'
    exact (by linarith : (α + lam₀) * m₁ + (0 - lam₀) * yu' < 0).ne

/-- Feenstra, Problem 9.2, p. 336, tariffs solved: with `m′ = m₁ < 0` fixed, output nondecreasing
in the price and positive, `α ≥ 0`, `0 < λ₀ < 1`, and the second-order condition of the organised
industry on an open interval of tariffs, any solutions `t_o(λ)`, `t_u(λ)` of the tariff equations
are differentiable, with the closed forms of `problem_9_2` and `dt_o/dλ < dt_u/dλ`, `dt_o/dλ < 0`.
-/
theorem problem_9_2_solved {y yd tO tU : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ yu' : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y) (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hyd : ∀ t ∈ T, HasDerivAt y (yd (1 + t)) (1 + t))
    (hyu : HasDerivAt y yu' (1 + tU lam₀)) (hpo : 0 < y (1 + tO lam₀))
    (hpu : 0 < y (1 + tU lam₀))
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁) :
    ∃ to' tu' : ℝ, HasDerivAt tO to' lam₀ ∧ HasDerivAt tU tu' lam₀ ∧
      to' = (α + 1) * y (1 + tO lam₀) /
        ((α + lam₀) * ((α + lam₀) * m₁ + (1 - lam₀) * yd (1 + tO lam₀))) ∧
      tu' = α * y (1 + tU lam₀) / ((α + lam₀) * ((α + lam₀) * m₁ - lam₀ * yu')) ∧
      to' < tu' ∧ to' < 0 ∧ y (1 + tU lam₀) ≤ y (1 + tO lam₀) := by
  have hA : 0 < α + lam₀ := by linarith
  have hT0 := hO.self_of_nhds.1
  have hto := (lobbyTariffOrganised_differentiableAt hm hA hTo hTc hyd hsoc hO).hasDerivAt
  have htu := (lobbyTariffUnorganised_differentiableAt hm hA hl0 hy hyu hU).hasDerivAt
  exact ⟨_, _, hto, htu, problem_9_2 hm hα hl0 hl1 hy (hyd _ hT0) hyu
    ((hyd _ hT0).deriv ▸ hy.deriv_nonneg) (hyu.deriv ▸ hy.deriv_nonneg) hpo hpu hto htu
    (hO.mono fun _ h => h.2) hU (hsoc.self_of_nhds _ hT0)⟩

/-- Feenstra, Problem 9.3, p. 336, tariffs solved: under the hypotheses of `problem_9_2_solved` and
Hotelling's lemma `π′ = y` at the two prices, the gross benefit of organising
`ΔW(λ) = π(1 + t_o(λ)) − π(1 + t_u(λ))` is differentiable and strictly falls in `λ`. -/
theorem problem_9_3_solved {y yd tO tU π : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ yu' : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y) (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hyd : ∀ t ∈ T, HasDerivAt y (yd (1 + t)) (1 + t))
    (hyu : HasDerivAt y yu' (1 + tU lam₀)) (hpo : 0 < y (1 + tO lam₀))
    (hpu : 0 < y (1 + tU lam₀))
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁)
    (hπo : HasDerivAt π (y (1 + tO lam₀)) (1 + tO lam₀))
    (hπu : HasDerivAt π (y (1 + tU lam₀)) (1 + tU lam₀)) :
    ∃ to' tu' : ℝ, HasDerivAt tO to' lam₀ ∧ HasDerivAt tU tu' lam₀ ∧
      HasDerivAt (lobbyGrossBenefit π tO tU)
        (y (1 + tO lam₀) * to' - y (1 + tU lam₀) * tu') lam₀ ∧
      y (1 + tO lam₀) * to' - y (1 + tU lam₀) * tu' < 0 := by
  obtain ⟨to', tu', hto, htu, -, -, -⟩ :=
    problem_9_2_solved hm hα hl0 hl1 hy hTo hTc hyd hyu hpo hpu hsoc hO hU
  have hT0 := hO.self_of_nhds.1
  exact ⟨to', tu', hto, htu, problem_9_3 hm hα hl0 hl1 hy (hyd _ hT0) hyu
    ((hyd _ hT0).deriv ▸ hy.deriv_nonneg) (hyu.deriv ▸ hy.deriv_nonneg) hpo hpu hto htu
    (hO.mono fun _ h => h.2) hU (hsoc.self_of_nhds _ hT0) hπo hπu⟩

/-- Feenstra, Problems 9.2 and 9.3, p. 336, existence form: let `τ_o`, `τ_u` solve the two tariff
equations at `λ₀`, with output differentiable, nondecreasing and positive at the two prices, and the
second-order condition of the organised industry on an open interval `T` containing `τ_o`. Then
tariff functions `t_o(λ)`, `t_u(λ)` solving the equations exist near `λ₀`, are differentiable with
`dt_o/dλ < dt_u/dλ` and `dt_o/dλ < 0`, and the gross benefit of organising falls in `λ`. -/
theorem problems_9_2_9_3_exists {y yd π : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ τo τu : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y) (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hyd : ∀ q, HasDerivAt y (yd q) q) (hpo : 0 < y (1 + τo))
    (hpu : 0 < y (1 + τu)) (hTm : τo ∈ T)
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : τo = -((1 - lam₀) / (α + lam₀)) * y (1 + τo) / m₁)
    (hU : τu = -((0 - lam₀) / (α + lam₀)) * y (1 + τu) / m₁)
    (hπ : ∀ q, HasDerivAt π (y q) q) :
    ∃ (tO tU : ℝ → ℝ) (to' tu' W' : ℝ), tO lam₀ = τo ∧ tU lam₀ = τu ∧
      (∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁) ∧
      (∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁) ∧
      HasDerivAt tO to' lam₀ ∧ HasDerivAt tU tu' lam₀ ∧ to' < tu' ∧ to' < 0 ∧
      HasDerivAt (lobbyGrossBenefit π tO tU) W' lam₀ ∧ W' < 0 := by
  have hA : 0 < α + lam₀ := by linarith
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun q => (hyd q).continuousAt
  have hpos : ∀ᶠ μ in 𝓝 lam₀, 0 < α + μ :=
    (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hA)
  obtain ⟨tO, hO0, hO1, -, -⟩ := TariffsDumping.antitonePath_exists
    (F := fun μ q => (α + μ) * m₁ * q + (1 - μ) * y (1 + q)) (D := fun _ => T) (t₀ := lam₀)
    (p₀ := τo)
    (hsoc.mono fun μ hμ => TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
      (fun t _ => lobbyTariff_partial (hyd (1 + t))) fun t ht => by linarith [hμ t ht])
    (continuousAt_snd.eventually (hTo.mem_nhds hTm))
    (Eventually.of_forall fun μ => by fun_prop) (Eventually.of_forall fun q => by fun_prop)
    ((lobbyTariff_iff hA.ne' hm.ne).1 hO)
  obtain ⟨tU, hU0, hU1, -, -⟩ := TariffsDumping.antitonePath_exists
    (F := fun μ q => (α + μ) * m₁ * q + (0 - μ) * y (1 + q)) (D := fun _ => univ) (t₀ := lam₀)
    (p₀ := τu)
    (by
      filter_upwards [Ioi_mem_nhds hl0, hpos] with μ h1 h2
      exact lobbyTariffUnorganised_strictAnti hm h2 h1 hy)
    (Eventually.of_forall fun _ => mem_univ _)
    (Eventually.of_forall fun μ => by fun_prop) (Eventually.of_forall fun q => by fun_prop)
    ((lobbyTariff_iff hA.ne' hm.ne).1 hU)
  have hO2 : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁ := by
    filter_upwards [hO1, hpos] with μ h1 h2
    exact ⟨h1.1, (lobbyTariff_iff h2.ne' hm.ne).2 h1.2⟩
  have hU2 : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁ := by
    filter_upwards [hU1, hpos] with μ h1 h2
    exact (lobbyTariff_iff h2.ne' hm.ne).2 h1.2
  obtain ⟨to', tu', h1, h2, -, -, h3, h4, -⟩ := problem_9_2_solved hm hα hl0 hl1 hy hTo hTc
    (fun t _ => hyd (1 + t)) (hyd (1 + tU lam₀)) (by rwa [hO0]) (by rwa [hU0]) hsoc hO2 hU2
  obtain ⟨a, b, -, -, h5, h6⟩ := problem_9_3_solved hm hα hl0 hl1 hy hTo hTc
    (fun t _ => hyd (1 + t)) (hyd (1 + tU lam₀)) (by rwa [hO0]) (by rwa [hU0]) hsoc hO2 hU2
    (hπ _) (hπ _)
  exact ⟨tO, tU, to', tu', _, hO0, hU0, hO2, hU2, h1, h2, h3, h4, h5, h6⟩

/-- Non-vacuity of `problems_9_2_9_3_exists`: `y(p) = p`, `π(p) = p²/2`, `m′ = −2`, `α = 1`,
`λ₀ = 1/2`, where `t_o = 1/5` and `t_u = −1/7`; the second-order condition holds at every tariff. -/
theorem problems_9_2_9_3_exists_instance :
    ∃ (tO tU : ℝ → ℝ) (to' tu' W' : ℝ), tO (1 / 2) = 1 / 5 ∧ tU (1 / 2) = -1 / 7 ∧
      HasDerivAt tO to' (1 / 2) ∧ HasDerivAt tU tu' (1 / 2) ∧ to' < tu' ∧ to' < 0 ∧
      HasDerivAt (lobbyGrossBenefit (fun p => p ^ 2 / 2) tO tU) W' (1 / 2) ∧ W' < 0 := by
  obtain ⟨tO, tU, a, b, c, h1, h2, -, -, h⟩ := problems_9_2_9_3_exists (y := fun p => p)
    (yd := fun _ => 1) (π := fun p => p ^ 2 / 2) (T := univ) (m₁ := -2) (α := 1) (lam₀ := 1 / 2)
    (τo := 1 / 5) (τu := -1 / 7) (by norm_num) zero_le_one (by norm_num) (by norm_num) monotone_id
    isOpen_univ convex_univ (fun q => hasDerivAt_id' q) (by norm_num) (by norm_num) (mem_univ _)
    (by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with μ hμ t _
      have hμ : (0 : ℝ) < μ := hμ
      linarith)
    (by norm_num) (by norm_num)
    (fun q => ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by norm_num))
  exact ⟨tO, tU, a, b, c, h1, h2, h⟩

end Feenstra.PoliticalEconomy

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Entry of multinationals with the entry condition solved (Feenstra, Ch. 9, pp. 330–331)

`china_dM_dtau`, `china_dM_dt` and `china_foc` take the number of multinationals `M` as a
differentiable function of the profit tax `τ` or the tariff `t`. Here this is proved from the
zero-profit entry condition (9.31), which can be solved for the aggregate `Q = P^{1-σ}`:
`Q = (A/(σF))^{1/e}` with `A = (1 - τ) a_m - a_f` and `e = (σ - γ)/(σ - 1)`
(`chinaEntry_solve`). No regularity beyond `Q > 0` along the path is needed.

* `china_dM_dtau_solved`, `china_dM_dtau_exists`: `dM/dτ < 0`.
* `china_dM_dt_solved`, `china_dM_dt_exists`: `dM/dt > 0`; `china_dM_dt_prices_solved`: in terms of
  the prices `p_f = μ (c_f + t)` and `p_m`.
* `china_foc_solved`: at an optimal profit tax `∂G/∂M = -M π_m/(∂M/∂τ)`, with `∂M/∂τ < 0`.
* Instances: `china_dM_dtau_exists_example`, `china_dM_dt_exists_example`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- The entry condition (9.31) with equality, `A Q^{-e}/σ = F`, solved for the aggregate `Q`: it
holds if and only if `A > 0` and `Q = (A/(σF))^{1/e}`. -/
theorem chinaEntry_solve {A Qv e σ F : ℝ} (he : 0 < e) (hσ : 0 < σ) (hF : 0 < F) (hQ : 0 < Qv) :
    A * Qv ^ (-e) / σ - F = 0 ↔ 0 < A ∧ Qv = (A / (σ * F)) ^ (1 / e) := by
  have hR : 0 < Qv ^ e := Real.rpow_pos_of_pos hQ _
  have h1 : A * Qv ^ (-e) / σ - F = 0 ↔ A = Qv ^ e * (σ * F) := by
    rw [Real.rpow_neg hQ.le, sub_eq_zero, div_eq_iff hσ.ne', mul_inv_eq_iff_eq_mul₀ hR.ne']
    constructor <;> intro h <;> linarith
  rw [h1]
  constructor
  · intro h
    refine ⟨by rw [h]; positivity, ?_⟩
    rw [h, mul_div_cancel_right₀ _ (by positivity), ← Real.rpow_mul hQ.le, mul_one_div,
      div_self he.ne', Real.rpow_one]
  · rintro ⟨hA, h⟩
    rw [h, ← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one]
    field_simp

/-- Feenstra, p. 330, entry solved: if (9.31) holds with equality along `M(τ)` near `τ₀`, with a
positive aggregate `Q`, then the number of multinationals is differentiable in the profit tax and
`dM/dτ = -a_m Q/(e A (a_m - a_f)) < 0`. Notation and parameter conditions as in `china_dM_dtau`;
neither continuity nor differentiability of `M` is assumed. -/
theorem china_dM_dtau_solved {M : ℝ → ℝ} {τ0 σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ) (hσγ : γ < σ)
    (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : ∀ᶠ τ in 𝓝 τ0, 0 < Nh * ah + Nf * af + M τ * (am - af))
    (hzero : ∀ᶠ τ in 𝓝 τ0, ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ Mτ : ℝ, HasDerivAt M Mτ τ0 ∧ 0 < (1 - τ0) * am - af ∧
      Mτ = -am * (Nh * ah + Nf * af + M τ0 * (am - af)) /
        ((σ - γ) / (σ - 1) * ((1 - τ0) * am - af) * (am - af)) ∧ Mτ < 0 := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hd : am - af ≠ 0 := (sub_pos.2 hamf).ne'
  have hsol : M =ᶠ[𝓝 τ0] fun τ => ((((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) -
      (Nh * ah + Nf * af)) / (am - af) := by
    filter_upwards [hQ, hzero] with τ h1 h2
    rw [← ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2]
    field_simp
    ring
  have hA0 := ((chinaEntry_solve he0 hσ0 hF hQ.self_of_nhds).1 hzero.self_of_nhds).1
  have hbase : DifferentiableAt ℝ (fun τ => ((1 - τ) * am - af) / (σ * F)) τ0 := by fun_prop
  have hM : DifferentiableAt ℝ M τ0 :=
    (((hbase.rpow_const (Or.inl (div_pos hA0 (by positivity)).ne')).sub_const _).div_const
      _).congr_of_eventuallyEq hsol
  exact ⟨_, hM.hasDerivAt,
    china_dM_dtau hσ hσγ hF haf hamf hQ.self_of_nhds hzero hM.hasDerivAt⟩

/-- Feenstra, p. 330, existence form: if `M₀` multinationals satisfy the entry condition with
equality at the tax `τ₀` (with `Q > 0`), then near `τ₀` there is exactly one number of
multinationals `M(τ)` that does so, and `dM/dτ < 0`. -/
theorem china_dM_dtau_exists {M₀ τ0 σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ) (hσγ : γ < σ)
    (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : 0 < Nh * ah + Nf * af + M₀ * (am - af))
    (hzero : ((1 - τ0) * am - af) *
      (Nh * ah + Nf * af + M₀ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ (M : ℝ → ℝ) (Mτ : ℝ), M τ0 = M₀ ∧ HasDerivAt M Mτ τ0 ∧ Mτ < 0 ∧
      ∀ᶠ τ in 𝓝 τ0, ∀ q, (0 < Nh * ah + Nf * af + q * (am - af) ∧ ((1 - τ) * am - af) *
        (Nh * ah + Nf * af + q * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M τ := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hd : am - af ≠ 0 := (sub_pos.2 hamf).ne'
  obtain ⟨hA0, hQ0⟩ := (chinaEntry_solve he0 hσ0 hF hQ).1 hzero
  have hA : ∀ᶠ τ in 𝓝 τ0, 0 < (1 - τ) * am - af :=
    (show ContinuousAt (fun τ => (1 - τ) * am - af) τ0 by fun_prop).eventually (Ioi_mem_nhds hA0)
  set M : ℝ → ℝ := fun τ => ((((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) -
    (Nh * ah + Nf * af)) / (am - af) with hMdef
  have hMQ : ∀ τ, Nh * ah + Nf * af + M τ * (am - af) =
      (((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) := fun τ => by
    rw [hMdef]
    field_simp
    ring
  have hiff : ∀ᶠ τ in 𝓝 τ0, ∀ q, (0 < Nh * ah + Nf * af + q * (am - af) ∧ ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + q * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M τ := by
    filter_upwards [hA] with τ hτ q
    have hpos : 0 < (((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) :=
      Real.rpow_pos_of_pos (by positivity) _
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2
      rw [← hMQ τ] at h3
      exact mul_right_cancel₀ hd (by linarith)
    · rintro rfl
      have h1 : 0 < Nh * ah + Nf * af + M τ * (am - af) := by rw [hMQ]; exact hpos
      exact ⟨h1, (chinaEntry_solve he0 hσ0 hF h1).2 ⟨hτ, hMQ τ⟩⟩
  obtain ⟨Mτ, h1, -, -, h2⟩ := china_dM_dtau_solved (M := M) hσ hσγ hF haf hamf
    (hiff.mono fun τ h => ((h (M τ)).2 rfl).1) (hiff.mono fun τ h => ((h (M τ)).2 rfl).2)
  exact ⟨M, Mτ, ((hiff.self_of_nhds M₀).1 ⟨hQ, hzero⟩).symm, h1, h2, hiff⟩

/-- Feenstra, p. 330, entry solved: if (9.31) holds with equality along `M(t)` near `t₀`, with a
positive aggregate `Q`, then the number of multinationals is differentiable in the tariff and
`dM/dt > 0`. Notation and parameter conditions as in `china_dM_dt`; `a_f(t) = p_f(t)^{1-σ}` is an
exogenous differentiable function with `a_f' < 0`. No regularity of `M` is assumed. -/
theorem china_dM_dt_solved {M af : ℝ → ℝ} {t0 af' σ γ τ F Nh ah Nf am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hamf : af t0 < am) (haf' : af' < 0) (hafd : HasDerivAt af af' t0)
    (hMN : M t0 ≤ Nf) (hQ : ∀ᶠ t in 𝓝 t0, 0 < Nh * ah + (Nf - M t) * af t + M t * am)
    (hzero : ∀ᶠ t in 𝓝 t0, ((1 - τ) * am - af t) *
      (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ Mt : ℝ, HasDerivAt M Mt t0 ∧ 0 < Mt := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hd : am - af t0 ≠ 0 := (sub_pos.2 hamf).ne'
  have hsol : M =ᶠ[𝓝 t0] fun t => ((((1 - τ) * am - af t) / (σ * F)) ^
      (1 / ((σ - γ) / (σ - 1))) - (Nh * ah + Nf * af t)) / (am - af t) := by
    filter_upwards [hQ, hzero, hafd.continuousAt.eventually (Iio_mem_nhds hamf)] with t h1 h2 h3
    have h3 : am - af t ≠ 0 := (sub_pos.2 h3).ne'
    rw [← ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2]
    field_simp
    ring
  have hA0 := ((chinaEntry_solve he0 hσ0 hF hQ.self_of_nhds).1 hzero.self_of_nhds).1
  have ha := hafd.differentiableAt
  have hbase : DifferentiableAt ℝ (fun t => ((1 - τ) * am - af t) / (σ * F)) t0 := by fun_prop
  have hM : DifferentiableAt ℝ M t0 :=
    (((hbase.rpow_const (Or.inl (div_pos hA0 (by positivity)).ne')).fun_sub
      ((ha.const_mul Nf).const_add (Nh * ah))).fun_div (ha.const_sub am)
      hd).congr_of_eventuallyEq hsol
  exact ⟨_, hM.hasDerivAt,
    china_dM_dt hσ hσγ hF hamf haf' hMN hQ.self_of_nhds hzero hM.hasDerivAt hafd⟩

/-- Feenstra, pp. 329–330, in terms of prices: imports are priced at `p_f(t) = μ (c_f + t)` (markup
`μ`) and multinationals undercut them, `p_m < p_f(t₀)`. If the entry condition (9.31) holds with
equality for `t` near `t₀`, a higher tariff raises the number of multinationals. -/
theorem china_dM_dt_prices_solved {M : ℝ → ℝ} {t0 σ γ τ F Nh ah Nf μ cf pm : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hμ : 0 < μ) (hpm : 0 < pm) (hpmf : pm < μ * (cf + t0))
    (hMN : M t0 ≤ Nf)
    (hQ : ∀ᶠ t in 𝓝 t0, 0 < Nh * ah + (Nf - M t) * (μ * (cf + t)) ^ (1 - σ) +
      M t * pm ^ (1 - σ))
    (hzero : ∀ᶠ t in 𝓝 t0, ((1 - τ) * pm ^ (1 - σ) - (μ * (cf + t)) ^ (1 - σ)) *
      (Nh * ah + (Nf - M t) * (μ * (cf + t)) ^ (1 - σ) + M t * pm ^ (1 - σ)) ^
        (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ Mt : ℝ, HasDerivAt M Mt t0 ∧ 0 < Mt := by
  have hc : 0 < cf + t0 := (pos_iff_pos_of_mul_pos (hpm.trans hpmf)).1 hμ
  obtain ⟨h1, h2⟩ := china_importPrice_deriv hσ hμ hc
  exact china_dM_dt_solved (af := fun s => (μ * (cf + s)) ^ (1 - σ)) hσ hσγ hF
    (Real.rpow_lt_rpow_of_neg hpm hpmf (by linarith)) h2 h1 hMN hQ hzero

/-- Feenstra, p. 330, existence form: if `M₀ ≤ N_f` multinationals satisfy the entry condition with
equality at the tariff `t₀` (with `Q > 0`), then near `t₀` there is exactly one number of
multinationals `M(t)` that does so, and `dM/dt > 0`. -/
theorem china_dM_dt_exists {af : ℝ → ℝ} {M₀ t0 af' σ γ τ F Nh ah Nf am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hamf : af t0 < am) (haf' : af' < 0) (hafd : HasDerivAt af af' t0)
    (hMN : M₀ ≤ Nf) (hQ : 0 < Nh * ah + (Nf - M₀) * af t0 + M₀ * am)
    (hzero : ((1 - τ) * am - af t0) *
      (Nh * ah + (Nf - M₀) * af t0 + M₀ * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ (M : ℝ → ℝ) (Mt : ℝ), M t0 = M₀ ∧ HasDerivAt M Mt t0 ∧ 0 < Mt ∧
      ∀ᶠ t in 𝓝 t0, ∀ q, (0 < Nh * ah + (Nf - q) * af t + q * am ∧ ((1 - τ) * am - af t) *
        (Nh * ah + (Nf - q) * af t + q * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M t := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hA0, hQ0⟩ := (chinaEntry_solve he0 hσ0 hF hQ).1 hzero
  have hA : ∀ᶠ t in 𝓝 t0, 0 < (1 - τ) * am - af t :=
    (continuousAt_const.sub hafd.continuousAt).eventually (Ioi_mem_nhds hA0)
  set M : ℝ → ℝ := fun t => ((((1 - τ) * am - af t) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) -
    (Nh * ah + Nf * af t)) / (am - af t) with hMdef
  have hiff : ∀ᶠ t in 𝓝 t0, ∀ q, (0 < Nh * ah + (Nf - q) * af t + q * am ∧
      ((1 - τ) * am - af t) * (Nh * ah + (Nf - q) * af t + q * am) ^
        (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M t := by
    filter_upwards [hA, hafd.continuousAt.eventually (Iio_mem_nhds hamf)] with t ht h3 q
    have hd : am - af t ≠ 0 := (sub_pos.2 h3).ne'
    have hpos : 0 < (((1 - τ) * am - af t) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hMQ : Nh * ah + (Nf - M t) * af t + M t * am =
        (((1 - τ) * am - af t) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) := by
      rw [hMdef]
      field_simp
      ring
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2
      rw [← hMQ] at h3
      exact mul_right_cancel₀ hd (by linarith)
    · rintro rfl
      have h1 : 0 < Nh * ah + (Nf - M t) * af t + M t * am := by rw [hMQ]; exact hpos
      exact ⟨h1, (chinaEntry_solve he0 hσ0 hF h1).2 ⟨ht, hMQ⟩⟩
  have hM0 : M t0 = M₀ := ((hiff.self_of_nhds M₀).1 ⟨hQ, hzero⟩).symm
  obtain ⟨Mt, h1, h2⟩ := china_dM_dt_solved (M := M) hσ hσγ hF hamf haf' hafd (by rwa [hM0])
    (hiff.mono fun t h => ((h (M t)).2 rfl).1) (hiff.mono fun t h => ((h (M t)).2 rfl).2)
  exact ⟨M, Mt, hM0, h1, h2, hiff⟩

/-- Feenstra, p. 331, entry solved: write the provincial objective as `G(M, τ) = H(M) + τ R(M)`,
`R(M) = M π_m`, and let `M(τ)` satisfy the entry condition (9.31) with equality near `τ₀`. If `τ₀`
is a (local) maximiser of `τ ↦ G(M(τ), τ)`, then `∂G/∂M = -M π_m/(∂M/∂τ)`, where `∂M/∂τ < 0`
exists; so `∂G/∂M > 0` when `π_m > 0`. -/
theorem china_foc_solved {H R M : ℝ → ℝ} {τ0 H' R' σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : ∀ᶠ τ in 𝓝 τ0, 0 < Nh * ah + Nf * af + M τ * (am - af))
    (hzero : ∀ᶠ τ in 𝓝 τ0, ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0)
    (hH : HasDerivAt H H' (M τ0)) (hR : HasDerivAt R R' (M τ0))
    (hmax : IsLocalMax (fun τ => H (M τ) + τ * R (M τ)) τ0) :
    ∃ M' : ℝ, HasDerivAt M M' τ0 ∧ M' < 0 ∧ H' + τ0 * R' = -R (M τ0) / M' ∧
      (0 < R (M τ0) → 0 < H' + τ0 * R') := by
  obtain ⟨M', hM, -, -, hneg⟩ := china_dM_dtau_solved hσ hσγ hF haf hamf hQ hzero
  have hd := (hH.comp τ0 hM).fun_add ((hasDerivAt_id' τ0).fun_mul (hR.comp τ0 hM))
  have h := china_foc hH hR hM hneg.ne (hd.congr_deriv (hmax.hasDerivAt_eq_zero hd))
  exact ⟨M', hM, hneg, h, fun hp => h ▸ div_pos_of_neg_of_neg (neg_lt_zero.2 hp) hneg⟩

/-- Non-vacuity of `china_dM_dtau_exists`: `σ = 2`, `γ = 1`, `F = 1/8`, `N_h = 0`, `N_f = 3`,
`a_f = 1`, `a_m = 2`, and one multinational at `τ = 0`. -/
theorem china_dM_dtau_exists_example :
    ∃ (M : ℝ → ℝ) (Mτ : ℝ), M 0 = 1 ∧ HasDerivAt M Mτ 0 ∧ Mτ < 0 := by
  obtain ⟨M, Mτ, h1, h2, h3, -⟩ := china_dM_dtau_exists (M₀ := 1) (τ0 := 0) (σ := 2) (γ := 1)
    (F := 1 / 8) (Nh := 0) (ah := 0) (Nf := 3) (af := 1) (am := 2) (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num)
    (by
      have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
      rw [e, Real.rpow_neg_one]
      norm_num)
  exact ⟨M, Mτ, h1, h2, h3⟩

/-- Non-vacuity of `china_dM_dt_exists`: `σ = 2`, `γ = 1`, `τ = 0`, `F = 1/6`, `N_h = 0`,
`N_f = 2`, `a_m = 2`, `a_f(t) = 1/(1 + t)`, and one multinational at `t = 0`. -/
theorem china_dM_dt_exists_example :
    ∃ (M : ℝ → ℝ) (Mt : ℝ), M 0 = 1 ∧ HasDerivAt M Mt 0 ∧ 0 < Mt := by
  obtain ⟨M, Mt, h1, h2, h3, -⟩ := china_dM_dt_exists (af := fun t => 1 / (1 + t)) (M₀ := 1)
    (t0 := 0) (af' := -1) (σ := 2) (γ := 1) (τ := 0) (F := 1 / 6) (Nh := 0) (ah := 0) (Nf := 2)
    (am := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    china_entry_example_t.2.2.1 (by norm_num) (by norm_num)
    (by
      have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
      rw [e, Real.rpow_neg_one]
      norm_num)
  exact ⟨M, Mt, h1, h2, h3⟩

end Feenstra.PoliticalEconomy

set_option linter.style.longLine false
#print axioms Feenstra.PoliticalEconomy.medianVoterIndirectUtility
#print axioms Feenstra.PoliticalEconomy.medianVoter_roy
#print axioms Feenstra.PoliticalEconomy.equation_9_1
#print axioms Feenstra.PoliticalEconomy.medianVoterRho
#print axioms Feenstra.PoliticalEconomy.equation_9_2
#print axioms Feenstra.PoliticalEconomy.equation_9_2_prime
#print axioms Feenstra.PoliticalEconomy.medianVoterImports
#print axioms Feenstra.PoliticalEconomy.medianVoterUtilityOfTariff
#print axioms Feenstra.PoliticalEconomy.equation_9_3
#print axioms Feenstra.PoliticalEconomy.equation_9_4
#print axioms Feenstra.PoliticalEconomy.equation_9_4_sign
#print axioms Feenstra.PoliticalEconomy.medianVoter_rental_falls_of_laborIntensive_import
#print axioms Feenstra.PoliticalEconomy.medianVoter_rental_rises_of_capitalIntensive_import
#print axioms Feenstra.PoliticalEconomy.medianVoter_tariff_pos_of_laborIntensive_import
#print axioms Feenstra.PoliticalEconomy.medianVoter_tariff_neg_of_capitalIntensive_import
#print axioms Feenstra.PoliticalEconomy.medianVoter_secondDerivative
#print axioms Feenstra.PoliticalEconomy.equation_9_5
#print axioms Feenstra.PoliticalEconomy.equation_9_5_sign
#print axioms Feenstra.PoliticalEconomy.equation_9_5_instance
#print axioms Feenstra.PoliticalEconomy.equation_9_6_prime
#print axioms Feenstra.PoliticalEconomy.medianVoterPref
#print axioms Feenstra.PoliticalEconomy.medianVoter_isPeak
#print axioms Feenstra.PoliticalEconomy.medianVoter_condorcet
#print axioms Feenstra.PoliticalEconomy.medianVoter_isMedianAgent_monotone
#print axioms Feenstra.PoliticalEconomy.medianVoter_isMedianAgent_antitone
#print axioms Feenstra.PoliticalEconomy.medianVoterQuadraticUtility
#print axioms Feenstra.PoliticalEconomy.medianVoterQuadraticUtility_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.medianVoterQuadraticUtility_peak
#print axioms Feenstra.PoliticalEconomy.medianVoter_tariff_condorcet
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanGovBest
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanObjective
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTruthful
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanEquilibrium
#print axioms Feenstra.PoliticalEconomy.bernheimWhinstonTruthfulEquilibrium
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTruthful_nonneg
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_footnote_3
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_objective_truthful_eq
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_objective_truthful_ge
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_truthful_maximizes
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_singleLobby
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_instance
#print axioms Feenstra.PoliticalEconomy.bernheimWhinstonSurplus
#print axioms Feenstra.PoliticalEconomy.bernheimWhinstonValue
#print axioms Feenstra.PoliticalEconomy.bernheimWhinstonFeasible
#print axioms Feenstra.PoliticalEconomy.bernheimWhinstonTight
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_sum_update
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_raise
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_exists_tight
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_objective_ge
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_objective_eq
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_le_value
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_value_eq
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_objective_le
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_region
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_govBest
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_objective_update
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_equilibrium_of_tight
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_truthful_iff
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_tight_iff_maximal
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_exists_of_max
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_policy_iff
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_equilibrium_iff
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_compact
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_compactOn
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_finite
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_truthful_bestResponse
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_unbounded_false
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_region_needed
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_twoLobby_iff
#print axioms Feenstra.PoliticalEconomy.bernheimWhinston_twoLobby_instance
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.mk
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.u
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.d
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.y
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.profit
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.H
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.L
#print axioms Feenstra.PoliticalEconomy.ProtectionForSaleEconomy.pstar
#print axioms Feenstra.PoliticalEconomy.protectionForSaleSurplus
#print axioms Feenstra.PoliticalEconomy.protectionForSaleImports
#print axioms Feenstra.PoliticalEconomy.protectionForSaleRevenue
#print axioms Feenstra.PoliticalEconomy.protectionForSaleOwners
#print axioms Feenstra.PoliticalEconomy.protectionForSaleWorkers
#print axioms Feenstra.PoliticalEconomy.protectionForSaleWelfare
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanLambda
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanDelta
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanObjectivePrime
#print axioms Feenstra.PoliticalEconomy.equation_9_10
#print axioms Feenstra.PoliticalEconomy.equation_9_11_prime
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_objectivePrime_eq
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_objective_closedForm
#print axioms Feenstra.PoliticalEconomy.protectionForSale_hasDerivAt_sum_update
#print axioms Feenstra.PoliticalEconomy.equation_9_7_prime
#print axioms Feenstra.PoliticalEconomy.protectionForSale_revenue_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.protectionForSale_owners_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.equation_9_13a
#print axioms Feenstra.PoliticalEconomy.equation_9_13b
#print axioms Feenstra.PoliticalEconomy.equation_9_13c
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_objectivePrime_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.equation_9_14
#print axioms Feenstra.PoliticalEconomy.equation_9_14_unorganized
#print axioms Feenstra.PoliticalEconomy.equation_9_14_prime
#print axioms Feenstra.PoliticalEconomy.equation_9_15
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_tariff_eq
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_tariff_sign
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_freeTrade
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_freeTrade_printed_false
#print axioms Feenstra.PoliticalEconomy.equation_9_16
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_beta_inversion
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_beta_signs
#print axioms Feenstra.PoliticalEconomy.goldbergMaggi_recovery
#print axioms Feenstra.PoliticalEconomy.gawandeBandyopadhyay_recovery
#print axioms Feenstra.PoliticalEconomy.equation_9_8
#print axioms Feenstra.PoliticalEconomy.equation_9_8_max
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_equation_9_15
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanExampleEconomy
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanExample_welfare
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanExample_owners
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_instance
#print axioms Feenstra.PoliticalEconomy.protectionForSale_surplus_eq
#print axioms Feenstra.PoliticalEconomy.protectionForSale_equilibrium_iff
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_equation_9_15_of_max
#print axioms Feenstra.PoliticalEconomy.protectionForSale_box_exists
#print axioms Feenstra.PoliticalEconomy.protectionForSale_deriv_nonpos
#print axioms Feenstra.PoliticalEconomy.protectionForSale_deriv_nonneg
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_box_max
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_box_foc
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_box_equation_9_15
#print axioms Feenstra.PoliticalEconomy.grossmanHelpman_equation_9_15_exists
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobbyEconomy
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_welfare
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_owners
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_conflict
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_bddAbove
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_surplus
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_policy_iff
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_lambda
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_instance
#print axioms Feenstra.PoliticalEconomy.grossmanHelpmanTwoLobby_box_instance
#print axioms Feenstra.PoliticalEconomy.lobby_lambda_symmetric
#print axioms Feenstra.PoliticalEconomy.lobby_ownerShare_symmetric
#print axioms Feenstra.PoliticalEconomy.equation_9_17
#print axioms Feenstra.PoliticalEconomy.equation_9_18
#print axioms Feenstra.PoliticalEconomy.lobby_elasticityTerm_neg
#print axioms Feenstra.PoliticalEconomy.equation_9_18_neg
#print axioms Feenstra.PoliticalEconomy.lobbyGrossBenefit
#print axioms Feenstra.PoliticalEconomy.lobbyNetBenefit
#print axioms Feenstra.PoliticalEconomy.lobbyGrossBenefit_pos
#print axioms Feenstra.PoliticalEconomy.lobby_mitra_increasingCost
#print axioms Feenstra.PoliticalEconomy.lobby_mitra_constantCost
#print axioms Feenstra.PoliticalEconomy.lobby_mitra_increasingCost_instance
#print axioms Feenstra.PoliticalEconomy.lobby_mitra_constantCost_instance
#print axioms Feenstra.PoliticalEconomy.problem_9_1
#print axioms Feenstra.PoliticalEconomy.problem_9_1_instance
#print axioms Feenstra.PoliticalEconomy.problem_9_2
#print axioms Feenstra.PoliticalEconomy.problem_9_3
#print axioms Feenstra.PoliticalEconomy.problems_9_2_9_3_instance
#print axioms Feenstra.PoliticalEconomy.twoCountryExcessDemand
#print axioms Feenstra.PoliticalEconomy.twoCountry_excessDemand_strictAntiOn
#print axioms Feenstra.PoliticalEconomy.equation_9_21_unique
#print axioms Feenstra.PoliticalEconomy.equation_9_21_exists
#print axioms Feenstra.PoliticalEconomy.equation_9_22_tau
#print axioms Feenstra.PoliticalEconomy.equation_9_22_tauStar
#print axioms Feenstra.PoliticalEconomy.twoCountry_example_tau
#print axioms Feenstra.PoliticalEconomy.twoCountry_example_tauStar
#print axioms Feenstra.PoliticalEconomy.twoCountryTariffRevenue
#print axioms Feenstra.PoliticalEconomy.equation_9_23_revenue
#print axioms Feenstra.PoliticalEconomy.twoCountryObjective
#print axioms Feenstra.PoliticalEconomy.twoCountry_partial_fst
#print axioms Feenstra.PoliticalEconomy.twoCountry_partial_snd
#print axioms Feenstra.PoliticalEconomy.twoCountry_linear_apply
#print axioms Feenstra.PoliticalEconomy.equation_9_25a
#print axioms Feenstra.PoliticalEconomy.equation_9_25b
#print axioms Feenstra.PoliticalEconomy.equation_9_26_cross
#print axioms Feenstra.PoliticalEconomy.equation_9_29
#print axioms Feenstra.PoliticalEconomy.bagwellStaigerDominates
#print axioms Feenstra.PoliticalEconomy.bagwellStaigerEfficient
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reducedForm_fderiv
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reducedForm_fderiv_foreign
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_ray_deriv
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a_belowLeft
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a_not_efficient
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a_book
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_nash_not_tangent
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_termsOfTrade_printed_false
#print axioms Feenstra.PoliticalEconomy.equation_9_27
#print axioms Feenstra.PoliticalEconomy.equation_9_27_politicalOptimum
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_b
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_politicalOptimum_isMax
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_b_of_concave
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_b_example
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_b_foc_printed_false
#print axioms Feenstra.PoliticalEconomy.equation_9_28
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reciprocity
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reciprocity_gains
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reciprocity_example
#print axioms Feenstra.PoliticalEconomy.levyRejectValue
#print axioms Feenstra.PoliticalEconomy.levyApproved
#print axioms Feenstra.PoliticalEconomy.levyAfterBilateral
#print axioms Feenstra.PoliticalEconomy.levyAccepts
#print axioms Feenstra.PoliticalEconomy.levyPath3
#print axioms Feenstra.PoliticalEconomy.levyPath4
#print axioms Feenstra.PoliticalEconomy.levy_rejectValue_eq
#print axioms Feenstra.PoliticalEconomy.levy_path4_excluded
#print axioms Feenstra.PoliticalEconomy.levy_bilateral_blocks_iff_path3
#print axioms Feenstra.PoliticalEconomy.levyBudget
#print axioms Feenstra.PoliticalEconomy.levy_revenue_convex
#print axioms Feenstra.PoliticalEconomy.levy_budget_subset_union
#print axioms Feenstra.PoliticalEconomy.levy_medianVoterUtility_quasiconvex
#print axioms Feenstra.PoliticalEconomy.levy_utility_quasiconvex_of_antitone
#print axioms Feenstra.PoliticalEconomy.levy_medianVoter_example
#print axioms Feenstra.PoliticalEconomy.levyRejectionSet
#print axioms Feenstra.PoliticalEconomy.levy_rejectionSet_convex
#print axioms Feenstra.PoliticalEconomy.levy_rejectionSet_not_mem
#print axioms Feenstra.PoliticalEconomy.levy_k12_between
#print axioms Feenstra.PoliticalEconomy.levy_quasiconvexOn_between
#print axioms Feenstra.PoliticalEconomy.levy_rejectionSets_sides
#print axioms Feenstra.PoliticalEconomy.levy_rejectionSets_disjoint
#print axioms Feenstra.PoliticalEconomy.levy_a_weak
#print axioms Feenstra.PoliticalEconomy.levyStrictQuasiconvex
#print axioms Feenstra.PoliticalEconomy.levy_a
#print axioms Feenstra.PoliticalEconomy.levy_a_needs_strict
#print axioms Feenstra.PoliticalEconomy.levy_a_no_stumblingBlock
#print axioms Feenstra.PoliticalEconomy.levy_b_productVariety
#print axioms Feenstra.PoliticalEconomy.levy_b
#print axioms Feenstra.PoliticalEconomy.chinaPriceIndex
#print axioms Feenstra.PoliticalEconomy.china_priceIndex_rpow
#print axioms Feenstra.PoliticalEconomy.equation_9_30_demand
#print axioms Feenstra.PoliticalEconomy.china_variety_term
#print axioms Feenstra.PoliticalEconomy.equation_9_30_aggregate
#print axioms Feenstra.PoliticalEconomy.china_markupProfit
#print axioms Feenstra.PoliticalEconomy.china_pm_lt_pf
#print axioms Feenstra.PoliticalEconomy.china_revenue_rpow
#print axioms Feenstra.PoliticalEconomy.chinaEntryGap
#print axioms Feenstra.PoliticalEconomy.equation_9_31
#print axioms Feenstra.PoliticalEconomy.china_priceIndex_pow
#print axioms Feenstra.PoliticalEconomy.china_dM_dtau
#print axioms Feenstra.PoliticalEconomy.china_importPrice_deriv
#print axioms Feenstra.PoliticalEconomy.china_dM_dt
#print axioms Feenstra.PoliticalEconomy.china_entry_example_tau
#print axioms Feenstra.PoliticalEconomy.china_entry_example_t
#print axioms Feenstra.PoliticalEconomy.chinaObjective
#print axioms Feenstra.PoliticalEconomy.equation_9_33_separable
#print axioms Feenstra.PoliticalEconomy.china_foc
#print axioms Feenstra.PoliticalEconomy.china_eta_sign
#print axioms Feenstra.PoliticalEconomy.china_table_9_2_alpha
#print axioms Feenstra.PoliticalEconomy.problem_9_4
#print axioms Feenstra.PoliticalEconomy.empiricalExercise_9_2_taylor
#print axioms Feenstra.PoliticalEconomy.empiricalExercise_9_2_variance
#print axioms Feenstra.PoliticalEconomy.empiricalExercise_9_2_alpha_gradient
#print axioms Feenstra.PoliticalEconomy.medianVoter_rental_falls_of_laborIntensive_import_solved
#print axioms Feenstra.PoliticalEconomy.medianVoter_rental_rises_of_capitalIntensive_import_solved
#print axioms Feenstra.PoliticalEconomy.medianVoter_tariff_pos_of_laborIntensive_import_solved
#print axioms Feenstra.PoliticalEconomy.medianVoter_tariff_neg_of_capitalIntensive_import_solved
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.mk
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.wage_pos
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.rental_pos
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.output_zero
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.output_one
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.profit_zero
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.profit_one
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.labour
#print axioms Feenstra.PoliticalEconomy.MedianVoterProduction.capital
#print axioms Feenstra.PoliticalEconomy.medianVoter_unitCost_pos
#print axioms Feenstra.PoliticalEconomy.medianVoterProduction_gdp
#print axioms Feenstra.PoliticalEconomy.medianVoterProduction_revenue_le
#print axioms Feenstra.PoliticalEconomy.medianVoterProduction_supply_mono
#print axioms Feenstra.PoliticalEconomy.medianVoter_deriv_nonneg
#print axioms Feenstra.PoliticalEconomy.medianVoter_input_differentiableAt
#print axioms Feenstra.PoliticalEconomy.medianVoterProduction_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.medianVoterProduction_exists
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand.mk
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand.isOpen
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand.convex
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand.utility
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand.marginal
#print axioms Feenstra.PoliticalEconomy.MedianVoterDemand.concave
#print axioms Feenstra.PoliticalEconomy.medianVoterDemand_hasDerivAt
#print axioms Feenstra.PoliticalEconomy.equation_9_3_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_3_solved_capital
#print axioms Feenstra.PoliticalEconomy.medianVoter_optimalTariff_pos_solved
#print axioms Feenstra.PoliticalEconomy.medianVoter_optimalTariff_neg_solved
#print axioms Feenstra.PoliticalEconomy.medianVoter_cdUnitCost_diag
#print axioms Feenstra.PoliticalEconomy.medianVoter_cd_input_differentiableAt
#print axioms Feenstra.PoliticalEconomy.medianVoter_optimalTariff_example
#print axioms Feenstra.PoliticalEconomy.equation_9_5_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_5_exists
#print axioms Feenstra.PoliticalEconomy.equation_9_5_exists_instance
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.mk
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.isOpen_home
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.convex_home
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.home_pos
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.isOpen_foreign
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.convex_foreign
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.imports
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.imports_neg
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.exports
#print axioms Feenstra.PoliticalEconomy.TwoCountryMarket.exports_pos
#print axioms Feenstra.PoliticalEconomy.twoCountryClears
#print axioms Feenstra.PoliticalEconomy.twoCountryClears_pos
#print axioms Feenstra.PoliticalEconomy.twoCountryMarket_excess_lt
#print axioms Feenstra.PoliticalEconomy.twoCountryClears_unique
#print axioms Feenstra.PoliticalEconomy.twoCountryPriceDeriv
#print axioms Feenstra.PoliticalEconomy.twoCountryPriceDeriv_partials
#print axioms Feenstra.PoliticalEconomy.twoCountryPriceDeriv_signs
#print axioms Feenstra.PoliticalEconomy.twoCountryPrice_near
#print axioms Feenstra.PoliticalEconomy.twoCountryPrice_continuousAt
#print axioms Feenstra.PoliticalEconomy.twoCountryPrice_hasFDerivAt
#print axioms Feenstra.PoliticalEconomy.twoCountryPrice_exists
#print axioms Feenstra.PoliticalEconomy.twoCountryPrice_hasDerivAt_curve
#print axioms Feenstra.PoliticalEconomy.equation_9_22_tau_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_22_tauStar_solved
#print axioms Feenstra.PoliticalEconomy.problem_9_4_solved
#print axioms Feenstra.PoliticalEconomy.problem_9_4_exists
#print axioms Feenstra.PoliticalEconomy.equation_9_25a_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_25b_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_26_cross_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_29_solved
#print axioms Feenstra.PoliticalEconomy.equation_9_29_exists
#print axioms Feenstra.PoliticalEconomy.twoCountryMarket_linear
#print axioms Feenstra.PoliticalEconomy.twoCountryClears_linear
#print axioms Feenstra.PoliticalEconomy.equation_9_29_exists_example
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reducedForm_fderiv_solved
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reducedForm_fderiv_foreign_solved
#print axioms Feenstra.PoliticalEconomy.bagwellStaigerNash
#print axioms Feenstra.PoliticalEconomy.bagwellStaigerNash_foc
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a_book_solved
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a_belowLeft_solved
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_a_exists
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_left_gain
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_reciprocity_gains_solved
#print axioms Feenstra.PoliticalEconomy.bagwellStaiger_tariffWar_example
#print axioms Feenstra.PoliticalEconomy.problem_9_1_solved
#print axioms Feenstra.PoliticalEconomy.problem_9_1_exists
#print axioms Feenstra.PoliticalEconomy.problem_9_1_exists_instance
#print axioms Feenstra.PoliticalEconomy.lobbyTariff_iff
#print axioms Feenstra.PoliticalEconomy.lobbyTariff_partial
#print axioms Feenstra.PoliticalEconomy.lobbyTariff_differentiableAt
#print axioms Feenstra.PoliticalEconomy.lobbyTariffOrganised_differentiableAt
#print axioms Feenstra.PoliticalEconomy.lobbyTariffUnorganised_strictAnti
#print axioms Feenstra.PoliticalEconomy.lobbyTariffUnorganised_differentiableAt
#print axioms Feenstra.PoliticalEconomy.problem_9_2_solved
#print axioms Feenstra.PoliticalEconomy.problem_9_3_solved
#print axioms Feenstra.PoliticalEconomy.problems_9_2_9_3_exists
#print axioms Feenstra.PoliticalEconomy.problems_9_2_9_3_exists_instance
#print axioms Feenstra.PoliticalEconomy.chinaEntry_solve
#print axioms Feenstra.PoliticalEconomy.china_dM_dtau_solved
#print axioms Feenstra.PoliticalEconomy.china_dM_dtau_exists
#print axioms Feenstra.PoliticalEconomy.china_dM_dt_solved
#print axioms Feenstra.PoliticalEconomy.china_dM_dt_prices_solved
#print axioms Feenstra.PoliticalEconomy.china_dM_dt_exists
#print axioms Feenstra.PoliticalEconomy.china_foc_solved
#print axioms Feenstra.PoliticalEconomy.china_dM_dtau_exists_example
#print axioms Feenstra.PoliticalEconomy.china_dM_dt_exists_example
