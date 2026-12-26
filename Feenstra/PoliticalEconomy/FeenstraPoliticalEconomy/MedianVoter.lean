/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MWGSocialChoice.SinglePeaked
import FeenstraTwoSectorModels.StolperSamuelson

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
