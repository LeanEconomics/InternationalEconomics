/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.Rybczynski
import FeenstraTwoSectorModels.UnitCost
import FeenstraTwoSectorModels.GDPFunction
import FeenstraTwoSectorModels.Problems
import FeenstraTwoSectorModels.SolutionPaths
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chapter 1 comparative statics without assuming differentiable solutions

The differential results of Chapter 1 in the modules `StolperSamuelson`, `UnitCost`, `Rybczynski`,
`GDPFunction` and `Problems` take the path of factor prices, outputs or inputs as differentiable.
Here differentiability is proved from the equations that define the path, with the general lemmas of
`SolutionPaths`; the versions carry the suffix `_solved`.

* **Unit costs are `C¹`** at all `w, r > 0`, from `IsModel` alone: `unitCost_hasFDerivAt` (Shephard,
  total derivative), `unitCost_input_continuousOn`, `unitCost_contDiffAt`.
* **Zero profits (1.7)**, Jacobian `zeroProfitDet` (`|A|`, positive under factor intensity,
  `zeroProfitDet_pos`): factor prices as `C¹` functions of product prices, locally unique
  (`zeroProfit_exists`); along a price path, `zeroProfit_path_exists`; every continuous path of
  solutions is differentiable (`zeroProfit_path_hasDerivAt`); under factor intensity continuity is
  automatic (`zeroProfit_path_continuousAt`).
* (1.9), (1.9′): `equation_1_9_solved`, `equation_1_9_prime_solved`,
  `equation_1_9_prime_prices_solved`.
* Stolper–Samuelson: `stolperSamuelson_magnification_solved`,
  `stolperSamuelson_magnification_solved_exists`, `stolperSamuelson_differential_solved`; worked
  Cobb–Douglas instances `stolperSamuelson_solved_instance`,
  `stolperSamuelson_solved_exists_instance` (model `cdTwoByTwo`, `cdTwoByTwo_isModel`).
* Footnote 7: `footnote_7_solved`, `footnote_7_solved_exists`.
* Rybczynski: `equation_1_14_prime_solved`, `rybczynski_differential_solved`,
  `rybczynski_differential_solved_exists`, `equation_1_17_differential_solved`,
  `equation_1_18_solved`, instance `rybczynski_solved_instance`; `|A| ≠ 0` is needed
  (`rybczynski_solved_needs_det`).
* Optimisers, from the first-order conditions near the point and the second-order condition at it:
  `equation_1_4_envelope_one_solved`, `equation_1_4_envelope_two_solved`,
  `equation_1_6_envelope_solved` (with `isoquant_minimiser_foc`,
  `equation_1_6_envelope_solved_exists`), `problem_1_3_b_solved`, each with an instance.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

variable {M : TwoByTwo}

/-- Feenstra, (1.6), p. 8 (Shephard's lemma, total derivative): the unit cost `c_j(w, r)` is
differentiable as a function of two variables at `w, r > 0`, with gradient `(a_jL, a_jK)`. -/
theorem unitCost_hasFDerivAt (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    HasFDerivAt (fun v : ℝ × ℝ => M.c j ![v.1, v.2])
      (M.a j ![w, r] 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        M.a j ![w, r] 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (w, r) := by
  have hq : HasFDerivAt (fun v : ℝ × ℝ => v.1 * v.2⁻¹)
      (w • (-(r ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (w, r) :=
    HasFDerivAt.mul (hasFDerivAt_fst (p := (w, r)))
      ((hasDerivAt_inv hr.ne').comp_hasFDerivAt (w, r) (hasFDerivAt_snd (p := (w, r))))
  have hg : HasDerivAt (M.g j) (M.a j ![w * r⁻¹, 1] 0) (w * r⁻¹) :=
    TwoByTwo.unitCost_hasDerivAt hM j (by positivity)
  have hprod := (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, r))).mul (hg.comp_hasFDerivAt (w, r) hq)
  have hpos : ∀ᶠ v : ℝ × ℝ in 𝓝 (w, r), 0 < v.1 ∧ 0 < v.2 :=
    (continuousAt_fst.eventually (Ioi_mem_nhds hw)).and
      (continuousAt_snd.eventually (Ioi_mem_nhds hr))
  have ha : M.a j ![w, r] = M.a j ![w * r⁻¹, 1] := by
    rw [← div_eq_mul_inv]; exact twoSector_a_eq_rel hM j hw hr
  refine (hprod.congr_of_eventuallyEq (hpos.mono fun v hv => ?_)).congr_fderiv ?_
  · have := jonesUnitCost_eq_rel hM j hv.1 hv.2
    rw [div_eq_mul_inv] at this
    exact this
  · rw [ha]
    ext
    · simp
      field_simp
    · simp only [Function.comp_apply, TwoByTwo.g_eq]
      simp
      field_simp
      ring

/-- The unit requirements `a_jl(w, r)` are continuous in both factor prices on `w, r > 0`. -/
theorem unitCost_input_continuousOn (hM : M.IsModel) (j l : Fin 2) :
    ContinuousOn (fun v : ℝ × ℝ => M.a j ![v.1, v.2] l) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have h : ContinuousOn (fun v : ℝ × ℝ => M.a j ![v.1 / v.2, 1] l) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (hM.a_cont j l).comp
      (continuousOn_fst.div continuousOn_snd fun v hv => (Set.mem_Ioi.1 hv.2).ne')
      (fun v hv => div_pos (Set.mem_Ioi.1 hv.1) (Set.mem_Ioi.1 hv.2))
  exact h.congr fun v hv => by
    simp only [twoSector_a_eq_rel hM j (Set.mem_Ioi.1 hv.1) (Set.mem_Ioi.1 hv.2)]

/-- Feenstra, p. 8: in the two-by-two model the unit cost `c_j(w, r)` is continuously
differentiable at every `w, r > 0`. This follows from `IsModel` alone. -/
theorem unitCost_contDiffAt (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun v : ℝ × ℝ => M.c j ![v.1, v.2]) (w, r) := by
  refine contDiffAt_one_iff.2 ⟨fun v => M.a j ![v.1, v.2] 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    M.a j ![v.1, v.2] 1 • ContinuousLinearMap.snd ℝ ℝ ℝ, Set.Ioi 0 ×ˢ Set.Ioi 0,
    prod_mem_nhds (Ioi_mem_nhds hw) (Ioi_mem_nhds hr), ?_, fun v hv => ?_⟩
  · exact ((unitCost_input_continuousOn hM j 0).smul continuousOn_const).add
      ((unitCost_input_continuousOn hM j 1).smul continuousOn_const)
  · exact unitCost_hasFDerivAt hM j hv.1 hv.2

/-- The determinant `|A| = a1L a2K - a2L a1K` of the unit requirements at `(w, r)`; it is the
Jacobian of the zero-profit conditions (1.7) in `(w, r)`. -/
def zeroProfitDet (M : TwoByTwo) (w r : ℝ) : ℝ :=
  M.a 0 ![w, r] 0 * M.a 1 ![w, r] 1 - M.a 1 ![w, r] 0 * M.a 0 ![w, r] 1

/-- If good 1 is labour intensive then `|A| > 0` at all positive factor prices. -/
theorem zeroProfitDet_pos (hM : M.IsModel) (hFI : M.FactorIntensity) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : 0 < zeroProfitDet M w r :=
  hFI.det_pos hM (jonesFactorPrices_pos hw hr)

/-- Feenstra, (1.7), p. 9, and p. 10: the zero-profit conditions `c_1(w, r) = p_1`,
`c_2(w, r) = p_2` define the factor prices as functions of the product prices. If they hold at
`w₀, r₀ > 0` and `|A| ≠ 0` there, then near `p₀` there are `C¹` functions `W(p), R(p) > 0` that
solve them, with `∂W/∂p1 = a2K/|A|`, `∂W/∂p2 = -a1K/|A|`, `∂R/∂p1 = -a2L/|A|`,
`∂R/∂p2 = a1L/|A|`, and near `(p₀, w₀, r₀)` there is no other solution. -/
theorem zeroProfit_exists (hM : M.IsModel) {w₀ r₀ : ℝ} (hw : 0 < w₀) (hr : 0 < r₀)
    (hD : zeroProfitDet M w₀ r₀ ≠ 0) {p₀ : ℝ × ℝ} (h₁ : M.c 0 ![w₀, r₀] = p₀.1)
    (h₂ : M.c 1 ![w₀, r₀] = p₀.2) :
    ∃ W R : ℝ × ℝ → ℝ, W p₀ = w₀ ∧ R p₀ = r₀ ∧ ContDiffAt ℝ 1 W p₀ ∧ ContDiffAt ℝ 1 R p₀ ∧
      HasFDerivAt W ((zeroProfitDet M w₀ r₀)⁻¹ •
        (M.a 1 ![w₀, r₀] 1 • ContinuousLinearMap.fst ℝ ℝ ℝ -
          M.a 0 ![w₀, r₀] 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀ ∧
      HasFDerivAt R ((zeroProfitDet M w₀ r₀)⁻¹ •
        (M.a 0 ![w₀, r₀] 0 • ContinuousLinearMap.snd ℝ ℝ ℝ -
          M.a 1 ![w₀, r₀] 0 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p₀ ∧
      (∀ᶠ p in 𝓝 p₀, 0 < W p ∧ 0 < R p ∧ M.c 0 ![W p, R p] = p.1 ∧ M.c 1 ![W p, R p] = p.2) ∧
      ∀ᶠ v in 𝓝 (p₀, w₀, r₀), (M.c 0 ![v.2.1, v.2.2] = v.1.1 ∧ M.c 1 ![v.2.1, v.2.2] = v.1.2) ↔
        v.2 = (W v.1, R v.1) := by
  have e : M.a 0 ![w₀, r₀] 0 * M.a 1 ![w₀, r₀] 1 - M.a 0 ![w₀, r₀] 1 * M.a 1 ![w₀, r₀] 0 =
      zeroProfitDet M w₀ r₀ := by rw [zeroProfitDet]; ring
  obtain ⟨W, R, hW0, hR0, hWC, hRC, hW, hR, hsol, hiff⟩ := separablePair_exists one_ne_zero
    (unitCost_contDiffAt hM 0 hw hr) (unitCost_contDiffAt hM 1 hw hr)
    (unitCost_hasFDerivAt hM 0 hw hr) (unitCost_hasFDerivAt hM 1 hw hr) h₁ h₂ (by rwa [e])
  rw [e] at hW hR
  refine ⟨W, R, hW0, hR0, hWC, hRC, hW, hR, ?_, hiff⟩
  filter_upwards [hsol, hWC.continuousAt.eventually (Ioi_mem_nhds (hW0 ▸ hw)),
    hRC.continuousAt.eventually (Ioi_mem_nhds (hR0 ▸ hr))] with p h1 h2 h3
  exact ⟨h2, h3, h1.1, h1.2⟩

/-- Feenstra, (1.9), p. 13, solved for the factor prices: let `(w(s), r(s))` satisfy the
zero-profit conditions (1.7) near `t` at product prices differentiable at `t`, be continuous at `t`
with `w(t), r(t) > 0`, and let `|A| ≠ 0` at `(w(t), r(t))`. Then `w` and `r` are differentiable at
`t` with `w' = (a2K p1' - a1K p2')/|A|` and `r' = (a1L p2' - a2L p1')/|A|`. -/
theorem zeroProfit_path_hasDerivAt (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    HasDerivAt w ((M.a 1 ![w t, r t] 1 * p1' - M.a 0 ![w t, r t] 1 * p2') /
        zeroProfitDet M (w t) (r t)) t ∧
      HasDerivAt r ((M.a 0 ![w t, r t] 0 * p2' - M.a 1 ![w t, r t] 0 * p1') /
        zeroProfitDet M (w t) (r t)) t := by
  have e : M.a 0 ![w t, r t] 0 * M.a 1 ![w t, r t] 1 - M.a 0 ![w t, r t] 1 * M.a 1 ![w t, r t] 0 =
      zeroProfitDet M (w t) (r t) := by rw [zeroProfitDet]; ring
  rw [← e] at hD ⊢
  exact separablePair_hasDerivAt (unitCost_hasFDerivAt hM 0 hwt hrt)
    (unitCost_hasFDerivAt hM 1 hwt hrt) hdp1 hdp2 hD hw hr hzp1 hzp2

/-- Under factor intensity every positive path of solutions of the zero-profit conditions is
continuous where the product prices are: the solution is globally unique (factor price
insensitivity), so it coincides with the one of `zeroProfit_exists`. -/
theorem zeroProfit_path_continuousAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r p1 p2 : ℝ → ℝ} {t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hp1 : ContinuousAt p1 t) (hp2 : ContinuousAt p2 t) :
    ContinuousAt w t ∧ ContinuousAt r t := by
  obtain ⟨hwt, hrt⟩ := hpos.self_of_nhds
  obtain ⟨W, R, -, -, hWC, hRC, -, -, hsol, -⟩ := zeroProfit_exists hM hwt hrt
    (zeroProfitDet_pos hM hFI hwt hrt).ne' (p₀ := (p1 t, p2 t)) hzp1.self_of_nhds
    hzp2.self_of_nhds
  have hp : ContinuousAt (fun s => (p1 s, p2 s)) t := hp1.prodMk hp2
  have heq : ∀ᶠ s in 𝓝 t, w s = W (p1 s, p2 s) ∧ r s = R (p1 s, p2 s) := by
    filter_upwards [hpos, hzp1, hzp2, hp.eventually hsol] with s h1 h2 h3 h4
    have h := TwoByTwo.factor_price_equalization hM hFI (p := ![p1 s, p2 s])
      (jonesFactorPrices_pos h1.1 h1.2) (jonesFactorPrices_pos h4.1 h4.2.1)
      (fun j => by fin_cases j; exacts [h2, h3])
      (fun j => by fin_cases j; exacts [h4.2.2.1, h4.2.2.2])
    exact ⟨congrFun h 0, congrFun h 1⟩
  exact ⟨(ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hWC.continuousAt hp).congr
      (heq.mono fun s h => h.1.symm),
    (ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hRC.continuousAt hp).congr
      (heq.mono fun s h => h.2.symm)⟩

/-- Existence of a zero-profit path: if `(w₀, r₀)`, positive, breaks even at the prices
`(p1(t), p2(t))`, the prices are differentiable at `t` and `|A| ≠ 0` at `(w₀, r₀)`, then there is a
positive path `(w(s), r(s))` through `(w₀, r₀)` satisfying (1.7) near `t`, differentiable at `t`
with the derivatives of `zeroProfit_path_hasDerivAt`. -/
theorem zeroProfit_path_exists (hM : M.IsModel) {w₀ r₀ : ℝ} (hw : 0 < w₀) (hr : 0 < r₀)
    (hD : zeroProfitDet M w₀ r₀ ≠ 0) {p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (h₁ : M.c 0 ![w₀, r₀] = p1 t) (h₂ : M.c 1 ![w₀, r₀] = p2 t) (hdp1 : HasDerivAt p1 p1' t)
    (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w r : ℝ → ℝ, w t = w₀ ∧ r t = r₀ ∧ (∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s) ∧
      (∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) ∧ (∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s) ∧
      HasDerivAt w ((M.a 1 ![w₀, r₀] 1 * p1' - M.a 0 ![w₀, r₀] 1 * p2') /
        zeroProfitDet M w₀ r₀) t ∧
      HasDerivAt r ((M.a 0 ![w₀, r₀] 0 * p2' - M.a 1 ![w₀, r₀] 0 * p1') /
        zeroProfitDet M w₀ r₀) t := by
  obtain ⟨W, R, hW0, hR0, hWC, hRC, -, -, hsol, -⟩ := zeroProfit_exists hM hw hr hD
    (p₀ := (p1 t, p2 t)) h₁ h₂
  have hp : ContinuousAt (fun s => (p1 s, p2 s)) t := hdp1.continuousAt.prodMk hdp2.continuousAt
  have hs := hp.eventually hsol
  subst hW0 hR0
  have h := zeroProfit_path_hasDerivAt hM (w := fun s => W (p1 s, p2 s))
    (r := fun s => R (p1 s, p2 s)) hw hr hD
    (ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hWC.continuousAt hp)
    (ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hRC.continuousAt hp)
    (hs.mono fun s h => h.2.2.1) (hs.mono fun s h => h.2.2.2) hdp1 hdp2
  exact ⟨fun s => W (p1 s, p2 s), fun s => R (p1 s, p2 s), rfl, rfl,
    hs.mono fun s h => ⟨h.1, h.2.1⟩, hs.mono fun s h => h.2.2.1, hs.mono fun s h => h.2.2.2,
    h.1, h.2⟩

/-- Feenstra, (1.9), p. 13, with the factor prices solved from zero profits: along a continuous
path of solutions of (1.7) with `|A| ≠ 0` at `t`, and product prices differentiable at `t`, the
factor prices are differentiable and `p_j' = a_jL w' + a_jK r'` for both goods. (Under factor
intensity continuity is automatic: `zeroProfit_path_continuousAt`.) -/
theorem equation_1_9_solved (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      (∀ j, HasDerivAt (fun s => M.c j ![w s, r s])
        (M.a j ![w t, r t] 0 * w' + M.a j ![w t, r t] 1 * r') t) ∧
      p1' = M.a 0 ![w t, r t] 0 * w' + M.a 0 ![w t, r t] 1 * r' ∧
      p2' = M.a 1 ![w t, r t] 0 * w' + M.a 1 ![w t, r t] 1 * r' := by
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt hD hw hr hzp1 hzp2 hdp1 hdp2
  have h := fun j => equation_1_9 hM j hwt hrt h1 h2
  exact ⟨_, _, h1, h2, h, hdp1.unique ((h 0).congr_of_eventuallyEq (hzp1.mono fun _ e => e.symm)),
    hdp2.unique ((h 1).congr_of_eventuallyEq (hzp2.mono fun _ e => e.symm))⟩

/-- Feenstra, (1.9′), p. 14, with the factor prices solved from zero profits: under the hypotheses
of `equation_1_9_solved` the logarithmic derivative of each unit cost is `θ_jL ŵ + θ_jK r̂`, where
`ŵ = w'/w` and `r̂ = r'/r` exist. -/
theorem equation_1_9_prime_solved (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      ∀ j, HasDerivAt (fun s => Real.log (M.c j ![w s, r s]))
        (jonesThetaL M j (w t) (r t) * (w' / w t) +
          jonesThetaK M j (w t) (r t) * (r' / r t)) t := by
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt hD hw hr hzp1 hzp2 hdp1 hdp2
  exact ⟨_, _, h1, h2, fun j => equation_1_9_prime hM j hwt hrt h1 h2⟩

/-- Feenstra, (1.9′) with zero profits (1.7), p. 14, factor prices solved: under the hypotheses of
`equation_1_9_solved`, `ŵ` and `r̂` exist and `p̂_j = θ_jL ŵ + θ_jK r̂` for both goods. -/
theorem equation_1_9_prime_prices_solved (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      p1' / p1 t = jonesThetaL M 0 (w t) (r t) * (w' / w t) +
        jonesThetaK M 0 (w t) (r t) * (r' / r t) ∧
      p2' / p2 t = jonesThetaL M 1 (w t) (r t) * (w' / w t) +
        jonesThetaK M 1 (w t) (r t) * (r' / r t) := by
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt hD hw hr hzp1 hzp2 hdp1 hdp2
  exact ⟨_, _, h1, h2, equation_1_9_prime_prices hM 0 hwt hrt h1 h2 hzp1 hdp1,
    equation_1_9_prime_prices hM 1 hwt hrt h1 h2 hzp2 hdp2⟩

/-- Feenstra, (1.13), p. 15 (the magnification effect), for every zero-profit path: let good 1 be
labour intensive and let positive factor prices `(w(s), r(s))` satisfy (1.7) near `t` at product
prices differentiable at `t` with `p̂1 > p̂2`. Then `w` and `r` are differentiable at `t` and
`ŵ > p̂1 > p̂2 > r̂`. Neither differentiability nor continuity of the path is assumed. -/
theorem stolperSamuelson_magnification_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      p1' / p1 t < w' / w t ∧ p2' / p2 t < p1' / p1 t ∧ r' / r t < p2' / p2 t := by
  obtain ⟨hwt, hrt⟩ := hpos.self_of_nhds
  obtain ⟨hw, hr⟩ := zeroProfit_path_continuousAt hM hFI hpos hzp1 hzp2 hdp1.continuousAt
    hdp2.continuousAt
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt (zeroProfitDet_pos hM hFI hwt hrt).ne'
    hw hr hzp1 hzp2 hdp1 hdp2
  exact ⟨_, _, h1, h2,
    stolperSamuelson_magnification hM hFI hwt hrt h1 h2 hzp1 hzp2 hdp1 hdp2 hp⟩

/-- Feenstra, (1.13), p. 15, existence form: if `(w₀, r₀)`, positive, breaks even at
`(p1(t), p2(t))`, good 1 is labour intensive and `p̂1 > p̂2`, then there is a zero-profit path of
factor prices through `(w₀, r₀)`, differentiable at `t`, with `ŵ > p̂1 > p̂2 > r̂`. -/
theorem stolperSamuelson_magnification_solved_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w₀ r₀ : ℝ} (hw : 0 < w₀) (hr : 0 < r₀) {p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (h₁ : M.c 0 ![w₀, r₀] = p1 t) (h₂ : M.c 1 ![w₀, r₀] = p2 t) (hdp1 : HasDerivAt p1 p1' t)
    (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    ∃ (w r : ℝ → ℝ) (w' r' : ℝ), w t = w₀ ∧ r t = r₀ ∧ (∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s) ∧
      (∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) ∧ (∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s) ∧
      HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      p1' / p1 t < w' / w₀ ∧ p2' / p2 t < p1' / p1 t ∧ r' / r₀ < p2' / p2 t := by
  obtain ⟨w, r, hw0, hr0, hpos, hz1, hz2, -, -⟩ := zeroProfit_path_exists hM hw hr
    (zeroProfitDet_pos hM hFI hw hr).ne' h₁ h₂ hdp1 hdp2
  obtain ⟨w', r', hw', hr', h⟩ :=
    stolperSamuelson_magnification_solved hM hFI hpos hz1 hz2 hdp1 hdp2 hp
  rw [hw0, hr0] at h
  exact ⟨w, r, w', r', hw0, hr0, hpos, hz1, hz2, hw', hr', h⟩

/-- Feenstra, Stolper–Samuelson theorem, p. 15, differential form for every zero-profit path (no
differentiability or continuity of the factor prices assumed): if good 1 is labour intensive and
`p̂1 > p̂2`, the real wage rises and the real rental falls in terms of both goods. -/
theorem stolperSamuelson_differential_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      (HasDerivAt (fun s => Real.log (w s / p1 s)) (w' / w t - p1' / p1 t) t ∧
        0 < w' / w t - p1' / p1 t) ∧
      (HasDerivAt (fun s => Real.log (w s / p2 s)) (w' / w t - p2' / p2 t) t ∧
        0 < w' / w t - p2' / p2 t) ∧
      (HasDerivAt (fun s => Real.log (r s / p1 s)) (r' / r t - p1' / p1 t) t ∧
        r' / r t - p1' / p1 t < 0) ∧
      (HasDerivAt (fun s => Real.log (r s / p2 s)) (r' / r t - p2' / p2 t) t ∧
        r' / r t - p2' / p2 t < 0) := by
  obtain ⟨w', r', hw', hr', -⟩ :=
    stolperSamuelson_magnification_solved hM hFI hpos hzp1 hzp2 hdp1 hdp2 hp
  obtain ⟨hwt, hrt⟩ := hpos.self_of_nhds
  exact ⟨w', r', hw', hr',
    stolperSamuelson_differential hM hFI hwt hrt hw' hr' hzp1 hzp2 hdp1 hdp2 hp⟩

/-- The unit cost is strictly increasing in the rental. -/
theorem unitCost_strictMonoOn_rental (hM : M.IsModel) (i : Fin 2) {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (fun q => twoSectorUnitCost M i w q) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun q hq => (equation_1_6_capital hM i hw hq).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioi] at hq
  rw [(equation_1_6_capital hM i hw hq).deriv]
  exact hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hq)

/-- Feenstra, footnote 7, p. 11, for every positive iso-cost curve: if `ρ(w') > 0` and
`c_i(w', ρ(w')) = p` for `w'` near `w > 0`, then `ρ` is differentiable at `w` with slope
`dr/dw = -a_iL/a_iK`, and the gradient `(a_iL, a_iK)` is orthogonal to the tangent. Neither
differentiability nor continuity of `ρ` is assumed. -/
theorem footnote_7_solved (hM : M.IsModel) (i : Fin 2) {ρ : ℝ → ℝ} {w p : ℝ} (hw : 0 < w)
    (hρ : ∀ᶠ w' in 𝓝 w, 0 < ρ w')
    (hiso : ∀ᶠ w' in 𝓝 w, twoSectorUnitCost M i w' (ρ w') = p) :
    HasDerivAt ρ (-(twoSectorLabourReq M i w (ρ w) / twoSectorCapitalReq M i w (ρ w))) w ∧
      twoSectorLabourReq M i w (ρ w) * 1 + twoSectorCapitalReq M i w (ρ w) *
        -(twoSectorLabourReq M i w (ρ w) / twoSectorCapitalReq M i w (ρ w)) = 0 := by
  have hρw := hρ.self_of_nhds
  have hK : twoSectorCapitalReq M i w (ρ w) ≠ 0 :=
    (hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hρw)).ne'
  have h := scalarPath_hasDerivAt_of_strictMonoOn (p := ρ) (t₀ := w)
    (F := fun v : ℝ × ℝ => twoSectorUnitCost M i v.1 v.2 - p) (Ioi_mem_nhds hρw)
    (by
      filter_upwards [Ioi_mem_nhds hw] with w' hw' a ha b hb hab
      exact sub_lt_sub_right (unitCost_strictMonoOn_rental hM i hw' ha hb hab) _)
    (fun q hq => (equation_1_6_labour hM i hw hq).continuousAt.sub continuousAt_const) hρ
    (hiso.mono fun w' h => by simp only [h, sub_self])
    ((unitCost_hasFDerivAt hM i hw hρw).differentiableAt.sub_const p)
    ((equation_1_6_labour hM i hw hρw).sub_const p)
    ((equation_1_6_capital hM i hw hρw).sub_const p) hK
  exact ⟨h, (footnote_7 hM i hw hρw h hiso).1⟩

/-- Feenstra, footnote 7, p. 11, existence: through every `(w₀, r₀)` with `w₀, r₀ > 0` there passes
an iso-cost curve `r = ρ(w)`, positive near `w₀` and `C¹` at `w₀`. -/
theorem footnote_7_solved_exists (hM : M.IsModel) (i : Fin 2) {w₀ r₀ : ℝ} (hw : 0 < w₀)
    (hr : 0 < r₀) :
    ∃ ρ : ℝ → ℝ, ρ w₀ = r₀ ∧ ContDiffAt ℝ 1 ρ w₀ ∧ (∀ᶠ w in 𝓝 w₀, 0 < ρ w) ∧
      (∀ᶠ w in 𝓝 w₀, twoSectorUnitCost M i w (ρ w) = twoSectorUnitCost M i w₀ r₀) ∧
      HasDerivAt ρ (-(twoSectorLabourReq M i w₀ r₀ / twoSectorCapitalReq M i w₀ r₀)) w₀ := by
  obtain ⟨ρ, h0, hC, hd, hsol, -⟩ := scalarPath_exists_real (t₀ := w₀) (p₀ := r₀) one_ne_zero
    (F := fun v : ℝ × ℝ => twoSectorUnitCost M i v.1 v.2 - twoSectorUnitCost M i w₀ r₀)
    ((unitCost_contDiffAt hM i hw hr).sub contDiffAt_const) (sub_self _)
    ((equation_1_6_labour hM i hw hr).sub_const _) ((equation_1_6_capital hM i hw hr).sub_const _)
    (hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hr)).ne'
  exact ⟨ρ, h0, hC, hC.continuousAt.eventually (Ioi_mem_nhds (h0 ▸ hr)),
    hsol.mono fun w h => sub_eq_zero.1 h, hd⟩

/-- Feenstra, (1.14′), p. 17, with the outputs solved from full employment: if the outputs satisfy
(1.8) near `t` at fixed unit requirements with `|A| ≠ 0`, and the endowments are differentiable at
`t`, then the outputs are differentiable at `t` and their hats solve (1.14′). -/
theorem equation_1_14_prime_solved {a1L a1K a2L a2K : ℝ} (hdet : a1L * a2K - a2L * a1K ≠ 0)
    {L K y1 y2 : ℝ → ℝ} {L' K' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t)
    (hLt : 0 < L t) (hKt : 0 < K t) :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      rybczynskiShare (y1 t) a1L (L t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2L (L t) * (y2' / y2 t) = L' / L t ∧
      rybczynskiShare (y1 t) a1K (K t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2K (K t) * (y2' / y2 t) = K' / K t := by
  obtain ⟨h1, h2, -, -⟩ := equation_1_14 hdet hfe hL hK
  exact ⟨_, _, h1, h2, equation_1_14_prime hfe hL hK h1 h2 hy1t hy2t hLt hKt⟩

/-- Feenstra, (1.14′)–(1.17), p. 17, Rybczynski magnification for every full-employment path: with
good 1 labour intensive, endowments differentiable at `t` and `L̂ > K̂`, the outputs that satisfy
(1.8) near `t` are differentiable at `t` and `ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem rybczynski_differential_solved {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L K y1 y2 : ℝ → ℝ}
    {L' K' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t)
    (hLt : 0 < L t) (hKt : 0 < K t) (hLK : K' / K t < L' / L t) :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      L' / L t < y1' / y1 t ∧ K' / K t < L' / L t ∧ y2' / y2 t < K' / K t := by
  have hdet : a1L * a2K - a2L * a1K ≠ 0 := by
    rw [div_lt_div_iff₀ h2K h1K] at hFI
    exact (sub_pos.2 hFI).ne'
  obtain ⟨h1, h2, -, -⟩ := equation_1_14 hdet hfe hL hK
  exact ⟨_, _, h1, h2,
    rybczynski_differential h1L h1K h2L h2K hFI hfe hL hK h1 h2 hy1t hy2t hLt hKt hLK⟩

/-- Feenstra, Rybczynski, pp. 17–20, existence form: if good 1 is labour intensive, the endowments
are differentiable at `t`, lie in the cone of diversification there and `L̂ > K̂`, then there are
outputs satisfying full employment (1.8) at every `s`, positive near `t`, differentiable at `t`,
with `ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem rybczynski_differential_solved_exists {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L)
    (h1K : 0 < a1K) (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L K : ℝ → ℝ}
    {L' K' t : ℝ} (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hKt : 0 < K t)
    (hcone : a2L / a2K < L t / K t ∧ L t / K t < a1L / a1K) (hLK : K' / K t < L' / L t) :
    ∃ (y1 y2 : ℝ → ℝ) (y1' y2' : ℝ),
      (∀ s, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s) ∧
      (∀ᶠ s in 𝓝 t, 0 < y1 s ∧ 0 < y2 s) ∧ HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      L' / L t < y1' / y1 t ∧ K' / K t < L' / L t ∧ y2' / y2 t < K' / K t := by
  have hdet : a1L * a2K - a2L * a1K ≠ 0 := by
    have h := hFI
    rw [div_lt_div_iff₀ h2K h1K] at h
    exact (sub_pos.2 h).ne'
  have hLt : 0 < L t := by
    have h := (div_pos h2L h2K).trans hcone.1
    rwa [div_pos_iff_of_pos_right hKt] at h
  set y1 : ℝ → ℝ := fun s => (a2K * L s - a2L * K s) / (a1L * a2K - a2L * a1K) with hy1
  set y2 : ℝ → ℝ := fun s => (a1L * K s - a1K * L s) / (a1L * a2K - a2L * a1K) with hy2
  have hfe : ∀ s, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s := fun s =>
    (linearPair_iff hdet).2 ⟨rfl, rfl⟩
  obtain ⟨z1, z2, hz1, hz2, e1, e2⟩ := (equation_1_8_prime h1K h2K hFI hKt).2 hcone
  obtain ⟨f1, f2⟩ := (linearPair_iff hdet).1 ⟨e1, e2⟩
  have hy1t : 0 < y1 t := by rw [hy1]; simp only; rw [← f1]; exact hz1
  have hy2t : 0 < y2 t := by rw [hy2]; simp only; rw [← f2]; exact hz2
  obtain ⟨y1', y2', h1, h2, h⟩ := rybczynski_differential_solved h1L h1K h2L h2K hFI
    (Eventually.of_forall hfe) hL hK hy1t hy2t hLt hKt hLK
  exact ⟨y1, y2, y1', y2', hfe, (h1.continuousAt.eventually (Ioi_mem_nhds hy1t)).and
    (h2.continuousAt.eventually (Ioi_mem_nhds hy2t)), h1, h2, h⟩

/-- Feenstra, (1.17), p. 17, for every full-employment path: if labour grows and capital is fixed
(`L̂ > 0 = K̂`), the outputs are differentiable at `t` and `ŷ1 > L̂ > 0 > ŷ2`. -/
theorem equation_1_17_differential_solved {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L y1 y2 : ℝ → ℝ} {K : ℝ}
    {L' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hL : HasDerivAt L L' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t) (hKt : 0 < K)
    (hL' : 0 < L') :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      L' / L t < y1' / y1 t ∧ 0 < L' / L t ∧ y2' / y2 t < 0 := by
  have h := rybczynski_differential_solved (K := fun _ => K) (K' := 0) h1L h1K h2L h2K hFI hfe hL
    (hasDerivAt_const t K) hy1t hy2t hLt hKt (by simp only [zero_div]; positivity)
  simpa only [zero_div] using h

/-- Feenstra, (1.18), p. 21, for every full-employment path: with `|A| ≠ 0`, capital fixed and the
labour endowment differentiable at `t`, the outputs are differentiable and the Rybczynski line for
`ΔL` has slope `dy2/dy1 = -a1K/a2K`. -/
theorem equation_1_18_solved {a1L a1K a2L a2K : ℝ} (h2K : 0 < a2K)
    (hdet : a1L * a2K - a2L * a1K ≠ 0) {L y1 y2 : ℝ → ℝ} {K L' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hL : HasDerivAt L L' t) :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      a1K * y1' + a2K * y2' = 0 ∧ y2' = -(a1K / a2K) * y1' := by
  obtain ⟨h1, h2, -, -⟩ := equation_1_14 (K := fun _ => K) hdet hfe hL (hasDerivAt_const t K)
  exact ⟨_, _, h1, h2, equation_1_18 h2K hfe h1 h2⟩

/-- The condition `|A| ≠ 0` cannot be dropped from `equation_1_14_prime_solved` and
`equation_1_18_solved`: with identical unit requirements `a_ij = 1` and constant endowments
`L = K = 2`, the positive outputs `y1(s) = 1 + |s|`, `y2(s) = 1 - |s|` (for `|s| < 1`) satisfy full
employment but are not differentiable at `s = 0`. -/
theorem rybczynski_solved_needs_det :
    ∃ y1 y2 : ℝ → ℝ, (∀ s, (1 : ℝ) * y1 s + 1 * y2 s = 2) ∧ 0 < y1 0 ∧ 0 < y2 0 ∧
      ¬ DifferentiableAt ℝ y1 0 := by
  refine ⟨fun s => 1 + |s|, fun s => 1 - |s|, fun s => by ring, by simp, by simp, fun h => ?_⟩
  refine not_differentiableAt_abs_zero ((h.sub_const 1).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun s => by ring

/-- Feenstra, (1.4), p. 7, `i = 1`, with the output choice solved from the second-order condition.
Let the frontier `h` have marginal cost `h₁ = h'` strictly decreasing on a neighbourhood `D` of
`Y₁(t)` (strict concavity), with `h'' = h₂ ≠ 0` at `Y₁(t)`, and let `Y₁(s) ∈ D` maximise
`s y + p₂ h(y)` (locally) for `p₁ = s` near `t`. Then `Y₁` is differentiable at `t` with
`Y₁' = -1/(p₂ h₂)`, the bracket `p₁dy₁ + p₂dy₂` vanishes and `∂(p₁y₁ + p₂y₂)/∂p₁ = y₁`. -/
theorem equation_1_4_envelope_one_solved {Y₁ Y₂ h h₁ : ℝ → ℝ} {D : Set ℝ} {h₂ t p₂ : ℝ}
    (hp₂ : 0 < p₂) (hD : D ∈ 𝓝 (Y₁ t)) (hh : ∀ y ∈ D, HasDerivAt h (h₁ y) y)
    (hconc : StrictAntiOn h₁ D) (hh₂ : HasDerivAt h₁ h₂ (Y₁ t)) (hsoc : h₂ ≠ 0)
    (hmem : ∀ᶠ s in 𝓝 t, Y₁ s ∈ D)
    (hmax : ∀ᶠ s in 𝓝 t, IsLocalMax (fun y => s * y + p₂ * h y) (Y₁ s))
    (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) :
    HasDerivAt Y₁ (-(1 / (p₂ * h₂))) t ∧
      t * -(1 / (p₂ * h₂)) + p₂ * (h₁ (Y₁ t) * -(1 / (p₂ * h₂))) = 0 ∧
      HasDerivAt (fun s => s * Y₁ s + p₂ * Y₂ s) (Y₁ t) t := by
  have hfoc : ∀ᶠ s in 𝓝 t, s + p₂ * h₁ (Y₁ s) = 0 := by
    filter_upwards [hmem, hmax] with s h1 h2
    have := h2.hasDerivAt_eq_zero (((hasDerivAt_id _).const_mul s).add ((hh _ h1).const_mul p₂))
    simpa using this
  have hY : HasDerivAt Y₁ (-(1 / (p₂ * h₂))) t :=
    scalarPath_hasDerivAt_of_strictAntiOn (F := fun v : ℝ × ℝ => v.1 + p₂ * h₁ v.2) hD
      (Eventually.of_forall fun s a ha b hb hab =>
        add_lt_add_right (mul_lt_mul_of_pos_left (hconc ha hb hab) hp₂) _)
      (fun q _ => (continuousAt_id (x := t)).add continuousAt_const) hmem hfoc
      (differentiableAt_fst.add
        ((DifferentiableAt.comp (t, Y₁ t) hh₂.differentiableAt differentiableAt_snd).const_mul p₂))
      ((hasDerivAt_id' t).add_const (p₂ * h₁ (Y₁ t))) ((hh₂.const_mul p₂).const_add t)
      (mul_ne_zero hp₂.ne' hsoc)
  exact ⟨hY, equation_1_4_envelope_one hY hY₂ (hh _ hmem.self_of_nhds) hfoc.self_of_nhds⟩

/-- Feenstra, (1.4), p. 7, `i = 2`, with the output choice solved from the second-order condition:
as `equation_1_4_envelope_one_solved`, but `Y₁(s)` maximises `p₁ y + s h(y)` for `p₂ = s` near
`t > 0`. Then `Y₁' = -h'(Y₁)/(t h₂)`, the bracket vanishes and `∂(p₁y₁ + p₂y₂)/∂p₂ = y₂`. -/
theorem equation_1_4_envelope_two_solved {Y₁ Y₂ h h₁ : ℝ → ℝ} {D : Set ℝ} {h₂ t p₁ : ℝ}
    (ht : 0 < t) (hD : D ∈ 𝓝 (Y₁ t)) (hh : ∀ y ∈ D, HasDerivAt h (h₁ y) y)
    (hconc : StrictAntiOn h₁ D) (hh₂ : HasDerivAt h₁ h₂ (Y₁ t)) (hsoc : h₂ ≠ 0)
    (hmem : ∀ᶠ s in 𝓝 t, Y₁ s ∈ D)
    (hmax : ∀ᶠ s in 𝓝 t, IsLocalMax (fun y => p₁ * y + s * h y) (Y₁ s))
    (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) :
    HasDerivAt Y₁ (-(h₁ (Y₁ t) / (t * h₂))) t ∧
      p₁ * -(h₁ (Y₁ t) / (t * h₂)) + t * (h₁ (Y₁ t) * -(h₁ (Y₁ t) / (t * h₂))) = 0 ∧
      HasDerivAt (fun s => p₁ * Y₁ s + s * Y₂ s) (Y₂ t) t := by
  have hfoc : ∀ᶠ s in 𝓝 t, p₁ + s * h₁ (Y₁ s) = 0 := by
    filter_upwards [hmem, hmax] with s h1 h2
    have := h2.hasDerivAt_eq_zero (((hasDerivAt_id _).const_mul p₁).add ((hh _ h1).const_mul s))
    simpa using this
  have hY : HasDerivAt Y₁ (-(h₁ (Y₁ t) / (t * h₂))) t :=
    scalarPath_hasDerivAt_of_strictAntiOn (F := fun v : ℝ × ℝ => p₁ + v.1 * h₁ v.2) hD
      (by
        filter_upwards [Ioi_mem_nhds ht] with s hs a ha b hb hab
        exact add_lt_add_right (mul_lt_mul_of_pos_left (hconc ha hb hab) hs) _)
      (fun q _ => continuousAt_const.add ((continuousAt_id (x := t)).mul continuousAt_const))
      hmem hfoc
      ((differentiableAt_fst.mul
        (DifferentiableAt.comp (t, Y₁ t) hh₂.differentiableAt differentiableAt_snd)).const_add p₁)
      (((hasDerivAt_mul_const (h₁ (Y₁ t))).const_add p₁)) ((hh₂.const_mul t).const_add p₁)
      (mul_ne_zero ht.ne' hsoc)
  exact ⟨hY, equation_1_4_envelope_two hY hY₂ (hh _ hmem.self_of_nhds) hfoc.self_of_nhds⟩

/-- Non-vacuity of `equation_1_4_envelope_one_solved` and `equation_1_4_envelope_two_solved`, by
applying them to the frontier `h(y) = 1 - y²/2` at `p₁ = p₂ = 1/2`: the maximisers are
`Y₁ = p₁/p₂`, so `∂Y₁/∂p₁ = 2` and `∂Y₁/∂p₂ = -2`. -/
theorem equation_1_4_envelope_solved_instance :
    HasDerivAt (fun s : ℝ => s / (1 / 2)) (-(1 / (1 / 2 * -1))) (1 / 2) ∧
      HasDerivAt (fun s : ℝ => 1 / 2 / s) (-(-(1 / 2 / (1 / 2)) / (1 / 2 * -1))) (1 / 2) := by
  have hh : ∀ y ∈ Set.univ, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-y) y := fun y _ => by
    have := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
    refine this.congr_deriv ?_
    norm_num
  have hanti : StrictAntiOn (fun y : ℝ => -y) Set.univ := fun a _ b _ hab => neg_lt_neg hab
  constructor
  · refine (equation_1_4_envelope_one_solved (Y₁ := fun s : ℝ => s / (1 / 2)) (Y₂ := _)
      (h₁ := fun y => -y) (h₂ := -1) (t := 1 / 2) (p₂ := 1 / 2) (by norm_num) univ_mem hh hanti
      (hasDerivAt_neg _) (by norm_num) (Eventually.of_forall fun _ => Set.mem_univ _)
      (Eventually.of_forall fun s => Eventually.of_forall fun y => ?_) (fun _ => rfl)).1
    simp only
    nlinarith [sq_nonneg (y - s / (1 / 2))]
  · refine (equation_1_4_envelope_two_solved (Y₁ := fun s : ℝ => 1 / 2 / s) (Y₂ := _)
      (h₁ := fun y => -y) (h₂ := -1) (t := 1 / 2) (p₁ := 1 / 2) (by norm_num) univ_mem hh hanti
      (hasDerivAt_neg _) (by norm_num) (Eventually.of_forall fun _ => Set.mem_univ _)
      ?_ (fun _ => rfl)).1
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    refine Eventually.of_forall fun y => ?_
    have hs' : (0 : ℝ) < s := hs
    obtain ⟨z, hz⟩ : ∃ z, z = 1 / 2 / s := ⟨_, rfl⟩
    have hz' : (1 : ℝ) / 2 = s * z := by rw [hz]; field_simp
    simp only
    rw [← hz, hz']
    nlinarith [mul_nonneg hs'.le (sq_nonneg (y - z))]

/-- Feenstra, p. 8, first-order conditions of cost minimisation: if `x₀` minimises (locally) the
cost `w L + r K` on the isoquant `f = f(x₀)`, `f` is strictly differentiable at `x₀` with a nonzero
gradient `(fL, fK)`, then `p fL = w` and `p fK = r` for some `p` (the marginal cost). This supplies
the hypothesis `hfoc` of `equation_1_6_envelope_solved`. -/
theorem isoquant_minimiser_foc {f : ℝ × ℝ → ℝ} {fL fK w r : ℝ} {x₀ : ℝ × ℝ}
    (hf : HasStrictFDerivAt f (fL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀) (hne : fL ≠ 0 ∨ fK ≠ 0)
    (hmin : IsLocalMinOn (fun x : ℝ × ℝ => w * x.1 + r * x.2) {x | f x = f x₀} x₀) :
    ∃ p : ℝ, p * fL = w ∧ p * fK = r := by
  have hc : HasStrictFDerivAt (fun x : ℝ × ℝ => w * x.1 + r * x.2)
      (w • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ :=
    (hasStrictFDerivAt_fst.const_mul w).add (hasStrictFDerivAt_snd.const_mul r)
  obtain ⟨a, b, hab, hsum⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl hmin) hf hc
  have h1 : a * fL + b * w = 0 := by simpa using congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F (1, 0)) hsum
  have h2 : a * fK + b * r = 0 := by simpa using congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F (0, 1)) hsum
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul, add_zero, mul_eq_zero] at h1 h2
    have ha : a = 0 := by
      rcases hne with h | h
      · exact h1.resolve_right h
      · exact h2.resolve_right h
    exact hab (by rw [ha, hb0]; rfl)
  refine ⟨-(a / b), ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith

/-- The function `w f_K(x) - r f_L(x)`, whose vanishing is the tangency of the isoquant and the
iso-cost line, is differentiable jointly in `(w, x)`. -/
theorem isoquant_tangency_hasFDerivAt {fL fK : ℝ × ℝ → ℝ} {fLL fLK fKL fKK w r : ℝ} {x₀ : ℝ × ℝ}
    (hfL : HasFDerivAt fL (fLL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fLK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hfK : HasFDerivAt fK (fKL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fKK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀) :
    HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1 * fK v.2 - r * fL v.2)
      (fK x₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        ((w * fKL - r * fLL) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (w * fKK - r * fLK) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
            ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (w, x₀) := by
  have h1 := HasFDerivAt.comp (w, x₀) hfK (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, x₀)))
  have h2 := HasFDerivAt.comp (w, x₀) hfL (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, x₀)))
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := (w, x₀))).mul h1).sub (h2.const_mul r)).congr_fderiv ?_
  ext
  · simp
  · simp
  · simp

/-- Feenstra, (1.6), p. 8, the envelope argument with the input choice solved from the second-order
condition. Let `(a_L(w'), a_K(w'))` be continuous at `w ≠ 0` and, for `w'` near `w`, lie on the
isoquant `f = 1` and satisfy `p f_L = w'`, `p f_K = r` for some `p` (necessary for cost
minimisation: `isoquant_minimiser_foc`). If `f_L, f_K` are differentiable at the point, with
second derivatives `f_LL, f_LK, f_KL, f_KK`, and the bordered Hessian condition
`f_L² f_KK - f_L f_K (f_LK + f_KL) + f_K² f_LL ≠ 0` holds, then `a_L`, `a_K` are differentiable at
`w`, the bracket in (1.6) vanishes and the cost has derivative `a_L`. -/
theorem equation_1_6_envelope_solved {f fL fK : ℝ × ℝ → ℝ} {fLL fLK fKL fKK w r : ℝ}
    {aL aK : ℝ → ℝ} (hw : w ≠ 0) (haL : ContinuousAt aL w) (haK : ContinuousAt aK w)
    (hf : HasFDerivAt f (fL (aL w, aK w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fK (aL w, aK w) • ContinuousLinearMap.snd ℝ ℝ ℝ) (aL w, aK w))
    (hfL : HasFDerivAt fL (fLL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fLK • ContinuousLinearMap.snd ℝ ℝ ℝ) (aL w, aK w))
    (hfK : HasFDerivAt fK (fKL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fKK • ContinuousLinearMap.snd ℝ ℝ ℝ) (aL w, aK w))
    (hiso : ∀ᶠ w' in 𝓝 w, f (aL w', aK w') = 1)
    (hfoc : ∀ᶠ w' in 𝓝 w, ∃ p, p * fL (aL w', aK w') = w' ∧ p * fK (aL w', aK w') = r)
    (hsoc : fL (aL w, aK w) ^ 2 * fKK - fL (aL w, aK w) * fK (aL w, aK w) * (fLK + fKL) +
      fK (aL w, aK w) ^ 2 * fLL ≠ 0) :
    ∃ aL' aK' : ℝ, HasDerivAt aL aL' w ∧ HasDerivAt aK aK' w ∧ w * aL' + r * aK' = 0 ∧
      HasDerivAt (fun w' => w' * aL w' + r * aK w') (aL w) w := by
  obtain ⟨p, hpL, hpK⟩ := hfoc.self_of_nhds
  have hp : p ≠ 0 := fun h => hw (by rw [← hpL, h, zero_mul])
  have hF₁ : HasFDerivAt (fun v : ℝ × ℝ × ℝ => f v.2 - 1)
      ((fL (aL w, aK w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fK (aL w, aK w) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
          ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (w, aL w, aK w) :=
    (HasFDerivAt.comp (w, aL w, aK w) hf hasFDerivAt_snd).sub_const 1
  obtain ⟨h1, h2⟩ := pairPath_hasFDerivAt hF₁
    (isoquant_tangency_hasFDerivAt (w := w) (r := r) hfL hfK) (by
      have e : fL (aL w, aK w) * (w * fKK - r * fLK) - fK (aL w, aK w) * (w * fKL - r * fLL) =
          p * (fL (aL w, aK w) ^ 2 * fKK - fL (aL w, aK w) * fK (aL w, aK w) * (fLK + fKL) +
            fK (aL w, aK w) ^ 2 * fLL) := by
        linear_combination (-(fL (aL w, aK w) * fKK) + fK (aL w, aK w) * fKL) * hpL +
          (fL (aL w, aK w) * fLK - fK (aL w, aK w) * fLL) * hpK
      simpa [e] using mul_ne_zero hp hsoc) haL haK
    (hiso.mono fun w' h => by simp only [h, sub_self])
    (hfoc.mono fun w' h => by
      obtain ⟨q, h1, h2⟩ := h
      linear_combination (-(fK (aL w', aK w'))) * h1 + fL (aL w', aK w') * h2)
  exact ⟨_, _, h1.hasDerivAt, h2.hasDerivAt, equation_1_6_envelope h1.hasDerivAt h2.hasDerivAt hf
    hiso (p := p) (by simpa using hpL) (by simpa using hpK)⟩

/-- Feenstra, (1.6), p. 8, existence of the input choice: if `f, f_L, f_K` are `C¹` at `x₀`,
`f(x₀) = 1`, the tangency `w₀ f_K = r f_L` holds with `p f_L = w₀`, `p f_K = r`, `w₀ ≠ 0`, and the
bordered Hessian condition of `equation_1_6_envelope_solved` holds, then there are inputs
`a_L(w)`, `a_K(w)`, `C¹` at `w₀`, that lie on the isoquant and satisfy the tangency near `w₀`. -/
theorem equation_1_6_envelope_solved_exists {f fL fK : ℝ × ℝ → ℝ}
    {fLL fLK fKL fKK w₀ r p : ℝ} {x₀ : ℝ × ℝ} (hw : w₀ ≠ 0) (hC : ContDiffAt ℝ 1 f x₀)
    (hCL : ContDiffAt ℝ 1 fL x₀) (hCK : ContDiffAt ℝ 1 fK x₀)
    (hf : HasFDerivAt f (fL x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fK x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hfL : HasFDerivAt fL (fLL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fLK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hfK : HasFDerivAt fK (fKL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fKK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hiso : f x₀ = 1) (hpL : p * fL x₀ = w₀) (hpK : p * fK x₀ = r)
    (hsoc : fL x₀ ^ 2 * fKK - fL x₀ * fK x₀ * (fLK + fKL) + fK x₀ ^ 2 * fLL ≠ 0) :
    ∃ aL aK : ℝ → ℝ, aL w₀ = x₀.1 ∧ aK w₀ = x₀.2 ∧ ContDiffAt ℝ 1 aL w₀ ∧ ContDiffAt ℝ 1 aK w₀ ∧
      ∀ᶠ w in 𝓝 w₀, f (aL w, aK w) = 1 ∧ w * fK (aL w, aK w) = r * fL (aL w, aK w) := by
  have hp : p ≠ 0 := fun h => hw (by rw [← hpL, h, zero_mul])
  have hs : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.2) (w₀, x₀) := contDiffAt_snd
  obtain ⟨aL, aK, h1, h2, h3, h4, -, -, h5, -⟩ := pairPath_exists (n := 1) one_ne_zero
    (t₀ := w₀) (x₀ := x₀.1) (y₀ := x₀.2) (F₁ := fun v : ℝ × ℝ × ℝ => f v.2 - 1)
    ((ContDiffAt.comp (w₀, x₀) hC hs).sub contDiffAt_const)
    ((contDiffAt_fst.mul (ContDiffAt.comp (w₀, x₀) hCK hs)).sub
      (contDiffAt_const.mul (ContDiffAt.comp (w₀, x₀) hCL hs)))
    ((HasFDerivAt.comp (w₀, x₀) hf hasFDerivAt_snd).sub_const 1)
    (isoquant_tangency_hasFDerivAt (w := w₀) (r := r) hfL hfK) (sub_eq_zero.2 hiso)
    (by change w₀ * fK x₀ - r * fL x₀ = 0; rw [← hpL, ← hpK]; ring) (by
      have e : fL x₀ * (w₀ * fKK - r * fLK) - fK x₀ * (w₀ * fKL - r * fLL) =
          p * (fL x₀ ^ 2 * fKK - fL x₀ * fK x₀ * (fLK + fKL) + fK x₀ ^ 2 * fLL) := by
        linear_combination (-(fL x₀ * fKK) + fK x₀ * fKL) * hpL + (fL x₀ * fLK - fK x₀ * fLL) * hpK
      simpa [e] using mul_ne_zero hp hsoc)
  exact ⟨aL, aK, h1, h2, h3, h4, h5.mono fun w h => ⟨sub_eq_zero.1 h.1, sub_eq_zero.1 h.2⟩⟩

/-- Non-vacuity of `equation_1_6_envelope_solved`, by applying it to `f(L, K) = L K`, `r = 1`, at
`w = 1`: the cost-minimising inputs on `L K = 1` are `a_L = 1/√w`, `a_K = √w`, and the bordered
Hessian expression is `-2`. -/
theorem equation_1_6_envelope_solved_instance :
    ∃ aL' aK' : ℝ, HasDerivAt (fun w => (√w)⁻¹) aL' 1 ∧ HasDerivAt (fun w => √w) aK' 1 ∧
      1 * aL' + 1 * aK' = 0 ∧
      HasDerivAt (fun w' => w' * (√w')⁻¹ + 1 * √w') (√(1 : ℝ))⁻¹ 1 := by
  have hs : ContinuousAt (fun w : ℝ => √w) 1 := Real.continuous_sqrt.continuousAt
  have hpos : ∀ᶠ w : ℝ in 𝓝 1, 0 < w := Ioi_mem_nhds one_pos
  refine equation_1_6_envelope_solved (f := fun x => x.1 * x.2) (fL := fun x => x.2)
    (fK := fun x => x.1) (fLL := 0) (fLK := 1) (fKL := 1) (fKK := 0) one_ne_zero
    (hs.inv₀ (by simp)) hs ?_ ?_ ?_ ?_ ?_ (by simp)
  · refine (hasFDerivAt_fst.mul hasFDerivAt_snd).congr_fderiv ?_
    ext <;> simp
  · exact hasFDerivAt_snd.congr_fderiv (by ext <;> simp)
  · exact hasFDerivAt_fst.congr_fderiv (by ext <;> simp)
  · filter_upwards [hpos] with w hw
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 hw).ne'
  · filter_upwards [hpos] with w hw
    exact ⟨√w, Real.mul_self_sqrt hw.le, mul_inv_cancel₀ (Real.sqrt_pos.2 hw).ne'⟩

/-- Feenstra, Problem 1.3(b), p. 29, with the efficient allocation solved from the second-order
condition. Let `X(s) = (L₁, K₁)` be continuous at `y₂` and, for `s` near `y₂`, satisfy
`f₂(V - X(s)) = s` and the first-order conditions `f₁L = μ f₂L`, `f₁K = μ f₂K` for some multiplier
(necessary for efficiency: `problem_1_3_a`), with multiplier `μ` at `y₂` and `f₂L, f₂K ≠ 0` there.
If the marginal products are differentiable at the allocation and
`(f₁LL + μ f₂LL) f₂K² - (f₁LK + f₁KL + μ (f₂LK + f₂KL)) f₂L f₂K + (f₁KK + μ f₂KK) f₂L² ≠ 0`, then
`X` is differentiable at `y₂` and `dy₁/dy₂ = -μ = -f₁L/f₂L = -f₁K/f₂K`. -/
theorem problem_1_3_b_solved {f₁ f₂ f₁L f₁K f₂L f₂K : ℝ × ℝ → ℝ} {V : ℝ × ℝ} {X : ℝ → ℝ × ℝ}
    {y₂ μ f₁LL f₁LK f₁KL f₁KK f₂LL f₂LK f₂KL f₂KK : ℝ} (hX : ContinuousAt X y₂)
    (hcon : ∀ᶠ s in 𝓝 y₂, f₂ (V - X s) = s)
    (hfoc : ∀ᶠ s in 𝓝 y₂, ∃ m, f₁L (X s) = m * f₂L (V - X s) ∧ f₁K (X s) = m * f₂K (V - X s))
    (hf₁ : HasFDerivAt f₁ (f₁L (X y₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₁K (X y₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂))
    (hf₂ : HasFDerivAt f₂ (f₂L (V - X y₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂K (V - X y₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (V - X y₂))
    (hf₁L : HasFDerivAt f₁L (f₁LL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₁LK • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂))
    (hf₁K : HasFDerivAt f₁K (f₁KL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₁KK • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂))
    (hf₂L : HasFDerivAt f₂L (f₂LL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂LK • ContinuousLinearMap.snd ℝ ℝ ℝ) (V - X y₂))
    (hf₂K : HasFDerivAt f₂K (f₂KL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂KK • ContinuousLinearMap.snd ℝ ℝ ℝ) (V - X y₂))
    (hL : f₁L (X y₂) = μ * f₂L (V - X y₂)) (hK : f₁K (X y₂) = μ * f₂K (V - X y₂))
    (hL0 : f₂L (V - X y₂) ≠ 0) (hK0 : f₂K (V - X y₂) ≠ 0)
    (hsoc : (f₁LL + μ * f₂LL) * f₂K (V - X y₂) ^ 2 -
      (f₁LK + f₁KL + μ * (f₂LK + f₂KL)) * f₂L (V - X y₂) * f₂K (V - X y₂) +
      (f₁KK + μ * f₂KK) * f₂L (V - X y₂) ^ 2 ≠ 0) :
    DifferentiableAt ℝ X y₂ ∧ HasDerivAt (fun s => f₁ (X s)) (-μ) y₂ ∧
      -μ = -(f₁L (X y₂) / f₂L (V - X y₂)) ∧ -μ = -(f₁K (X y₂) / f₂K (V - X y₂)) := by
  have hsub : HasFDerivAt (fun x : ℝ × ℝ => V - x) (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) (X y₂) :=
    (hasFDerivAt_id (X y₂)).const_sub V
  have g₂ := HasFDerivAt.comp (X y₂) hf₂ hsub
  have g₂L := HasFDerivAt.comp (X y₂) hf₂L hsub
  have g₂K := HasFDerivAt.comp (X y₂) hf₂K hsub
  -- the constraint and the elimination of the multiplier: a separable system in `(L₁, K₁)`
  have hφ₁ : HasFDerivAt (fun x : ℝ × ℝ => f₂ (V - x))
      ((-f₂L (V - X y₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-f₂K (V - X y₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂) :=
    g₂.congr_fderiv (by ext <;> simp)
  have hφ₂ : HasFDerivAt (fun x : ℝ × ℝ => f₁L x * f₂K (V - x) - f₁K x * f₂L (V - x))
      ((f₁LL * f₂K (V - X y₂) - f₁L (X y₂) * f₂KL - f₁KL * f₂L (V - X y₂) +
          f₁K (X y₂) * f₂LL) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f₁LK * f₂K (V - X y₂) - f₁L (X y₂) * f₂KK - f₁KK * f₂L (V - X y₂) +
          f₁K (X y₂) * f₂LK) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂) := by
    refine ((hf₁L.mul g₂K).sub (hf₁K.mul g₂L)).congr_fderiv ?_
    ext
    · simp
      ring
    · simp
      ring
  have hXd : ∃ x' y' : ℝ, HasDerivAt (fun s => (X s).1) x' y₂ ∧
      HasDerivAt (fun s => (X s).2) y' y₂ := by
    obtain ⟨h1, h2⟩ := separablePair_hasDerivAt (x := fun s => (X s).1) (y := fun s => (X s).2)
      (s₁ := fun s => s) (s₂ := fun _ => 0) hφ₁ hφ₂ (hasDerivAt_id y₂) (hasDerivAt_const y₂ 0)
      (by
        rw [hL, hK]
        convert hsoc using 1
        ring)
      (continuousAt_fst.comp hX) (continuousAt_snd.comp hX) hcon
      (hfoc.mono fun s h => by
        obtain ⟨m, h1, h2⟩ := h
        simp only [Prod.mk.eta]
        rw [h1, h2]
        ring)
    exact ⟨_, _, h1, h2⟩
  obtain ⟨x', y', hx', hy'⟩ := hXd
  have hXD : HasDerivAt X (x', y') y₂ := hx'.prodMk hy'
  refine ⟨hXD.differentiableAt, ?_⟩
  simpa using problem_1_3_b hXD hcon hf₁ hf₂ (μ := μ) (by simpa using hL) (by simpa using hK)
    (by simpa using hL0) (by simpa using hK0)

/-- Non-vacuity of `problem_1_3_b_solved`, by applying it to `f₁ = f₂ = L K` with endowment
`V = (2, 2)` at `y₂ = 1`: the efficient allocation is `X(s) = (2 - √s, 2 - √s)`, the multiplier at
`y₂ = 1` is `μ = 1`, the second-order expression is `-4`, and `dy₁/dy₂ = -1`. -/
theorem problem_1_3_b_solved_instance :
    HasDerivAt (fun s : ℝ => (2 - √s) * (2 - √s)) (-1) 1 := by
  have hpos : ∀ᶠ w : ℝ in 𝓝 1, 0 < w := Ioi_mem_nhds one_pos
  have hc : ContinuousAt (fun s : ℝ => 2 - √s) 1 :=
    continuousAt_const.sub Real.continuous_sqrt.continuousAt
  have e : ∀ s : ℝ, ((2, 2) : ℝ × ℝ) - (2 - √s, 2 - √s) = (√s, √s) := fun s => by
    ext <;> simp
  have hfst : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.1)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    fun x => hasFDerivAt_fst.congr_fderiv (by ext <;> simp)
  have hsnd : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    fun x => hasFDerivAt_snd.congr_fderiv (by ext <;> simp)
  have hmul : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.1 * x.2)
      (x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    fun x => (hasFDerivAt_fst.mul hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
  refine (problem_1_3_b_solved (f₁ := fun x => x.1 * x.2) (f₂ := fun x => x.1 * x.2)
    (f₁L := fun x => x.2) (f₁K := fun x => x.1) (f₂L := fun x => x.2) (f₂K := fun x => x.1)
    (V := (2, 2)) (X := fun s => (2 - √s, 2 - √s)) (μ := 1) (hc.prodMk hc) ?_ ?_ (hmul _)
    (hmul _) (hsnd _) (hfst _) (hsnd _) (hfst _) ?_ ?_ ?_ ?_ ?_).2.1
  · filter_upwards [hpos] with s hs
    rw [e]
    exact Real.mul_self_sqrt hs.le
  · filter_upwards [hpos] with s hs
    have h0 := (Real.sqrt_pos.2 hs).ne'
    refine ⟨(2 - √s) / √s, ?_, ?_⟩ <;> rw [e] <;> field_simp
  all_goals norm_num

/-- The Cobb–Douglas unit cost `(w/α)^α (r/(1-α))^(1-α)`, used for the worked instance. -/
noncomputable def cdUnitCost (α w r : ℝ) : ℝ := (w / α) ^ α * (r / (1 - α)) ^ (1 - α)

/-- The Cobb–Douglas unit cost is positive. -/
theorem cdUnitCost_pos {α w r : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : 0 < w) (hr : 0 < r) :
    0 < cdUnitCost α w r :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hw h0) _)
    (Real.rpow_pos_of_pos (div_pos hr (sub_pos.2 h1)) _)

/-- The logarithm of the Cobb–Douglas unit cost. -/
theorem log_cdUnitCost {α w r : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : 0 < w) (hr : 0 < r) :
    Real.log (cdUnitCost α w r) =
      α * (Real.log w - Real.log α) + (1 - α) * (Real.log r - Real.log (1 - α)) := by
  have h2 := sub_pos.2 h1
  rw [cdUnitCost, Real.log_mul (Real.rpow_pos_of_pos (div_pos hw h0) _).ne'
    (Real.rpow_pos_of_pos (div_pos hr h2) _).ne', Real.log_rpow (div_pos hw h0),
    Real.log_rpow (div_pos hr h2), Real.log_div hw.ne' h0.ne', Real.log_div hr.ne' h2.ne']

/-- Cobb–Douglas cost minimisation: every bundle producing at least one unit costs at least
`cdUnitCost α w r`, with equality only at `(α C/w, (1-α) C/r)`. -/
theorem cdUnitCost_le {α w r z₀ z₁ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : 0 < w) (hr : 0 < r)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz : 1 ≤ z₀ ^ α * z₁ ^ (1 - α)) :
    cdUnitCost α w r ≤ w * z₀ + r * z₁ ∧ (w * z₀ + r * z₁ ≤ cdUnitCost α w r →
      z₀ = α * cdUnitCost α w r / w ∧ z₁ = (1 - α) * cdUnitCost α w r / r) := by
  have h2 := sub_pos.2 h1
  have hC := cdUnitCost_pos h0 h1 hw hr
  have hlC := log_cdUnitCost h0 h1 hw hr
  set C := cdUnitCost α w r with hCdef
  have hz₀' : 0 < z₀ := by
    refine lt_of_le_of_ne hz₀ fun h => ?_
    rw [← h, Real.zero_rpow h0.ne', zero_mul] at hz
    linarith
  have hz₁' : 0 < z₁ := by
    refine lt_of_le_of_ne hz₁ fun h => ?_
    rw [← h, Real.zero_rpow h2.ne', mul_zero] at hz
    linarith
  have hlz : 0 ≤ α * Real.log z₀ + (1 - α) * Real.log z₁ := by
    have h := Real.log_nonneg hz
    rwa [Real.log_mul (Real.rpow_pos_of_pos hz₀' _).ne' (Real.rpow_pos_of_pos hz₁' _).ne',
      Real.log_rpow hz₀', Real.log_rpow hz₁'] at h
  -- normalised quantities
  obtain ⟨x, hx⟩ : ∃ x, x = w * z₀ / (α * C) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r * z₁ / ((1 - α) * C) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have hlx : Real.log x = Real.log w + Real.log z₀ - (Real.log α + Real.log C) := by
    rw [hx, Real.log_div (by positivity) (by positivity), Real.log_mul hw.ne' hz₀'.ne',
      Real.log_mul h0.ne' hC.ne']
  have hly : Real.log y = Real.log r + Real.log z₁ - (Real.log (1 - α) + Real.log C) := by
    rw [hy, Real.log_div (by positivity) (by positivity), Real.log_mul hr.ne' hz₁'.ne',
      Real.log_mul h2.ne' hC.ne']
  have hsum : 0 ≤ α * Real.log x + (1 - α) * Real.log y := by
    have : α * Real.log x + (1 - α) * Real.log y =
        α * Real.log z₀ + (1 - α) * Real.log z₁ := by
      rw [hlx, hly]; linear_combination -hlC
    rwa [this]
  have hcost : w * z₀ + r * z₁ = C * (α * x + (1 - α) * y) := by
    rw [hx, hy]; field_simp
  have ex := Real.log_le_sub_one_of_pos hx0
  have ey := Real.log_le_sub_one_of_pos hy0
  have ex' := mul_le_mul_of_nonneg_left ex h0.le
  have ey' := mul_le_mul_of_nonneg_left ey h2.le
  refine ⟨?_, fun hle => ?_⟩
  · rw [hcost]
    exact le_mul_of_one_le_right hC.le (by linarith)
  · rw [hcost] at hle
    have hle' : α * x + (1 - α) * y ≤ 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.1 h) hC
      linarith
    have hx1 : x = 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx0 h) h0
      linarith
    have hy1 : y = 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy0 h) h2
      linarith
    rw [hx1, eq_div_iff (by positivity)] at hx
    rw [hy1, eq_div_iff (by positivity)] at hy
    constructor
    · rw [eq_div_iff hw.ne']; linarith
    · rw [eq_div_iff hr.ne']; linarith

/-- The Cobb–Douglas two-by-two model `f_j(L, K) = L^{α_j} K^{1-α_j}`, with its cost-minimising
unit requirements `a_jL = α_j c_j/w`, `a_jK = (1-α_j) c_j/r`. -/
noncomputable def cdTwoByTwo (α : Fin 2 → ℝ) : TwoByTwo where
  f := fun j z => z 0 ^ α j * z 1 ^ (1 - α j)
  a := fun j w => ![α j * cdUnitCost (α j) (w 0) (w 1) / w 0,
    (1 - α j) * cdUnitCost (α j) (w 0) (w 1) / w 1]

/-- The unit cost of the Cobb–Douglas model is `cdUnitCost`. -/
theorem cdTwoByTwo_c (α : Fin 2 → ℝ) (j : Fin 2) {w : Fin 2 → ℝ} (hw : StrictlyPositive w) :
    (cdTwoByTwo α).c j w = cdUnitCost (α j) (w 0) (w 1) := by
  have h0 := (hw 0).ne'
  have h1 := (hw 1).ne'
  rw [TwoByTwo.c, TwoByTwo.dot_two]
  simp only [cdTwoByTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The Cobb–Douglas model with exponents in `(0, 1)` satisfies the standing assumptions of the
two-by-two model. -/
theorem cdTwoByTwo_isModel {α : Fin 2 → ℝ} (h0 : ∀ j, 0 < α j) (h1 : ∀ j, α j < 1) :
    (cdTwoByTwo α).IsModel := by
  have h2 : ∀ j, 0 < 1 - α j := fun j => sub_pos.2 (h1 j)
  have hpos : ∀ j w l, StrictlyPositive w → 0 < (cdTwoByTwo α).a j w l := by
    intro j w l hw
    have hC := cdUnitCost_pos (h0 j) (h1 j) (hw 0) (hw 1)
    fin_cases l
    · exact div_pos (mul_pos (h0 j) hC) (hw 0)
    · exact div_pos (mul_pos (h2 j) hC) (hw 1)
  have hdot : ∀ j w, StrictlyPositive w →
      w ⬝ᵥ (cdTwoByTwo α).a j w = cdUnitCost (α j) (w 0) (w 1) := fun j w hw =>
    cdTwoByTwo_c α j hw
  refine ⟨?_, ?_, ?_, ?_, ?_, hpos, ?_⟩
  · exact fun j z hz => mul_nonneg (Real.rpow_nonneg (hz 0) _) (Real.rpow_nonneg (hz 1) _)
  · intro j z hz t ht
    change (t * z 0) ^ α j * (t * z 1) ^ (1 - α j) = t * (z 0 ^ α j * z 1 ^ (1 - α j))
    rw [Real.mul_rpow ht (hz 0), Real.mul_rpow ht (hz 1)]
    have e : t ^ α j * t ^ (1 - α j) = t := by
      rw [← Real.rpow_add_of_nonneg ht (h0 j).le (h2 j).le, add_sub_cancel, Real.rpow_one]
    linear_combination (z 0 ^ α j * z 1 ^ (1 - α j)) * e
  · intro j w hw
    refine ⟨fun l => (hpos j w l hw).le, ?_⟩
    have hC := cdUnitCost_pos (h0 j) (h1 j) (hw 0) (hw 1)
    have p0 := hpos j w 0 hw
    have p1 := hpos j w 1 hw
    have hw0 := hw 0
    have hw1 := hw 1
    change (cdTwoByTwo α).a j w 0 ^ α j * (cdTwoByTwo α).a j w 1 ^ (1 - α j) = 1
    refine Real.eq_one_of_pos_of_log_eq_zero
      (mul_pos (Real.rpow_pos_of_pos p0 _) (Real.rpow_pos_of_pos p1 _)) ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos p0 _).ne' (Real.rpow_pos_of_pos p1 _).ne',
      Real.log_rpow p0, Real.log_rpow p1]
    change α j * Real.log (α j * cdUnitCost (α j) (w 0) (w 1) / w 0) +
      (1 - α j) * Real.log ((1 - α j) * cdUnitCost (α j) (w 0) (w 1) / w 1) = 0
    rw [Real.log_div (mul_pos (h0 j) hC).ne' hw0.ne', Real.log_div (mul_pos (h2 j) hC).ne' hw1.ne',
      Real.log_mul (h0 j).ne' hC.ne', Real.log_mul (h2 j).ne' hC.ne']
    linear_combination log_cdUnitCost (h0 j) (h1 j) hw0 hw1
  · intro j w hw z hz hf
    rw [hdot j w hw, TwoByTwo.dot_two]
    exact (cdUnitCost_le (h0 j) (h1 j) (hw 0) (hw 1) (hz 0) (hz 1) hf).1
  · intro j w hw z hz hf hle
    rw [hdot j w hw, TwoByTwo.dot_two] at hle
    obtain ⟨e0, e1⟩ := (cdUnitCost_le (h0 j) (h1 j) (hw 0) (hw 1) (hz 0) (hz 1) hf).2 hle
    funext l
    fin_cases l
    · exact e0
    · exact e1
  · intro j l
    have hC : ContinuousOn (fun t : ℝ => cdUnitCost (α j) t 1) (Set.Ioi 0) :=
      ((continuousOn_id.div_const _).rpow_const fun t _ => Or.inr (h0 j).le).mul continuousOn_const
    fin_cases l
    · exact (hC.const_mul (α j)).div continuousOn_id fun t ht => (Set.mem_Ioi.1 ht).ne'
    · exact (hC.const_mul (1 - α j)).div continuousOn_const fun t _ => one_ne_zero

/-- In the Cobb–Douglas model good 1 is labour intensive when its labour exponent is larger. -/
theorem cdTwoByTwo_factorIntensity {α : Fin 2 → ℝ} (h0 : ∀ j, 0 < α j) (h1 : ∀ j, α j < 1)
    (h : α 1 < α 0) : (cdTwoByTwo α).FactorIntensity := by
  intro w hw
  have hw0 := hw 0
  have hw1 := hw 1
  have e : ∀ j, (cdTwoByTwo α).a j w 0 / (cdTwoByTwo α).a j w 1 =
      α j / (1 - α j) * (w 1 / w 0) := by
    intro j
    have hC := (cdUnitCost_pos (h0 j) (h1 j) hw0 hw1).ne'
    have h2 := (sub_pos.2 (h1 j)).ne'
    simp only [cdTwoByTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  rw [e, e]
  refine mul_lt_mul_of_pos_right ?_ (div_pos hw1 hw0)
  rw [div_lt_div_iff₀ (sub_pos.2 (h1 1)) (sub_pos.2 (h1 0))]
  nlinarith

/-- The Cobb–Douglas unit cost along `w = e^{as}`, `r = e^{bs}` grows at rate `α a + (1-α) b`. -/
theorem cdUnitCost_exp {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a b s : ℝ) :
    cdUnitCost α (Real.exp (a * s)) (Real.exp (b * s)) =
      cdUnitCost α 1 1 * Real.exp ((α * a + (1 - α) * b) * s) := by
  have hp := cdUnitCost_pos h0 h1 one_pos one_pos
  refine Real.log_injOn_pos (cdUnitCost_pos h0 h1 (Real.exp_pos _) (Real.exp_pos _))
    (mul_pos hp (Real.exp_pos _)) ?_
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', log_cdUnitCost h0 h1 one_pos one_pos,
    log_cdUnitCost h0 h1 (Real.exp_pos _) (Real.exp_pos _), Real.log_exp, Real.log_exp,
    Real.log_exp, Real.log_one]
  ring

/-- Non-vacuity of the solved Stolper–Samuelson theorems, every-path form, by applying
`stolperSamuelson_magnification_solved` in the Cobb–Douglas model with `α = (2/3, 1/3)` (good 1
labour intensive) to the prices `p1(s) = p1(0) eˢ`, `p2(s) = p2(0)`, so `p̂1 = 1 > p̂2 = 0`. The
factor prices `w = e^{2s}`, `r = e^{-s}` break even at every `s`, and the theorem yields their
differentiability at `0` with `ŵ > 1 > 0 > r̂` (in fact `ŵ = 2`, `r̂ = -1`). -/
theorem stolperSamuelson_solved_instance :
    (∀ s : ℝ, (cdTwoByTwo ![2 / 3, 1 / 3]).c 0 ![Real.exp (2 * s), Real.exp (-1 * s)] =
        cdUnitCost (2 / 3) 1 1 * Real.exp s ∧
      (cdTwoByTwo ![2 / 3, 1 / 3]).c 1 ![Real.exp (2 * s), Real.exp (-1 * s)] =
        cdUnitCost (1 / 3) 1 1) ∧
    ∃ w' r' : ℝ, HasDerivAt (fun s : ℝ => Real.exp (2 * s)) w' 0 ∧
      HasDerivAt (fun s : ℝ => Real.exp (-1 * s)) r' 0 ∧ 1 < w' ∧ r' < 0 := by
  have h0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have h1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := fun j => by fin_cases j <;> norm_num
  have hc0 : ∀ s : ℝ, (cdTwoByTwo ![2 / 3, 1 / 3]).c 0 ![Real.exp (2 * s), Real.exp (-1 * s)] =
      cdUnitCost (2 / 3) 1 1 * Real.exp s := fun s => by
    rw [cdTwoByTwo_c _ _ (jonesFactorPrices_pos (Real.exp_pos _) (Real.exp_pos _))]
    refine (cdUnitCost_exp (α := 2 / 3) (by norm_num) (by norm_num) 2 (-1) s).trans ?_
    congr 2
    ring
  have hc1 : ∀ s : ℝ, (cdTwoByTwo ![2 / 3, 1 / 3]).c 1 ![Real.exp (2 * s), Real.exp (-1 * s)] =
      cdUnitCost (1 / 3) 1 1 := fun s => by
    rw [cdTwoByTwo_c _ _ (jonesFactorPrices_pos (Real.exp_pos _) (Real.exp_pos _))]
    refine (cdUnitCost_exp (α := 1 / 3) (by norm_num) (by norm_num) 2 (-1) s).trans ?_
    rw [show ((1 : ℝ) / 3 * 2 + (1 - 1 / 3) * -1) * s = 0 by ring, Real.exp_zero, mul_one]
  have hC := cdUnitCost_pos (α := 2 / 3) (by norm_num) (by norm_num) one_pos one_pos
  refine ⟨fun s => ⟨hc0 s, hc1 s⟩, ?_⟩
  obtain ⟨w', r', hw, hr, h3, -, h4⟩ := stolperSamuelson_magnification_solved
    (cdTwoByTwo_isModel h0 h1) (cdTwoByTwo_factorIntensity h0 h1 (by norm_num))
    (w := fun s => Real.exp (2 * s)) (r := fun s => Real.exp (-1 * s))
    (p1 := fun s => cdUnitCost (2 / 3) 1 1 * Real.exp s) (p2 := fun _ => cdUnitCost (1 / 3) 1 1)
    (t := 0) (Eventually.of_forall fun s => ⟨Real.exp_pos _, Real.exp_pos _⟩)
    (Eventually.of_forall hc0) (Eventually.of_forall hc1)
    ((Real.hasDerivAt_exp 0).const_mul _) (hasDerivAt_const 0 _)
    (by rw [zero_div]; exact div_pos (by positivity) (by positivity))
  refine ⟨w', r', hw, hr, ?_, ?_⟩
  · simpa [hC.ne'] using h3
  · simpa using h4

/-- Non-vacuity of the existence form, by applying `stolperSamuelson_magnification_solved_exists`
to the same Cobb–Douglas economy at `(w₀, r₀) = (1, 1)`: nothing about the path is supplied. -/
theorem stolperSamuelson_solved_exists_instance :
    ∃ (w r : ℝ → ℝ) (w' r' : ℝ), w 0 = 1 ∧ r 0 = 1 ∧ (∀ᶠ s in 𝓝 0, 0 < w s ∧ 0 < r s) ∧
      (∀ᶠ s in 𝓝 0, (cdTwoByTwo ![2 / 3, 1 / 3]).c 0 ![w s, r s] =
        cdUnitCost (2 / 3) 1 1 * Real.exp s) ∧
      (∀ᶠ s in 𝓝 0, (cdTwoByTwo ![2 / 3, 1 / 3]).c 1 ![w s, r s] = cdUnitCost (1 / 3) 1 1) ∧
      HasDerivAt w w' 0 ∧ HasDerivAt r r' 0 ∧ 1 < w' ∧ r' < 0 := by
  have h0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have h1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := fun j => by fin_cases j <;> norm_num
  have hC := cdUnitCost_pos (α := 2 / 3) (by norm_num) (by norm_num) one_pos one_pos
  obtain ⟨w, r, w', r', a1, a2, a3, a4, a5, a6, a7, a8, -, a9⟩ :=
    stolperSamuelson_magnification_solved_exists (cdTwoByTwo_isModel h0 h1)
      (cdTwoByTwo_factorIntensity h0 h1 (by norm_num)) one_pos one_pos
      (p1 := fun s => cdUnitCost (2 / 3) 1 1 * Real.exp s) (p2 := fun _ => cdUnitCost (1 / 3) 1 1)
      (t := 0) (by
        rw [cdTwoByTwo_c _ _ (jonesFactorPrices_pos one_pos one_pos), Real.exp_zero, mul_one]
        rfl)
      (cdTwoByTwo_c _ _ (jonesFactorPrices_pos one_pos one_pos))
      ((Real.hasDerivAt_exp 0).const_mul _) (hasDerivAt_const 0 _)
      (by rw [zero_div]; exact div_pos (by positivity) (by positivity))
  refine ⟨w, r, w', r', a1, a2, a3, a4, a5, a6, a7, ?_, ?_⟩
  · simpa [hC.ne'] using a8
  · simpa using a9

/-- Non-vacuity of the solved Rybczynski theorems, by applying
`rybczynski_differential_solved_exists` with `a1 = (2, 1)`, `a2 = (1, 2)`, `L(s) = 3 + s`, `K = 3`
at `s = 0` (`L/K = 1` lies in the cone `(1/2, 2)`): outputs exist and `ŷ1 > 1/3 > 0 > ŷ2`. -/
theorem rybczynski_solved_instance :
    ∃ (y1 y2 : ℝ → ℝ) (y1' y2' : ℝ), (∀ s, 2 * y1 s + 1 * y2 s = 3 + s ∧ 1 * y1 s + 2 * y2 s = 3) ∧
      (∀ᶠ s in 𝓝 0, 0 < y1 s ∧ 0 < y2 s) ∧ HasDerivAt y1 y1' 0 ∧ HasDerivAt y2 y2' 0 ∧
      1 / 3 < y1' / y1 0 ∧ y2' / y2 0 < 0 := by
  obtain ⟨y1, y2, y1', y2', h1, h2, h3, h4, h5, -, h6⟩ := rybczynski_differential_solved_exists
    (a1L := 2) (a1K := 1) (a2L := 1) (a2K := 2) (L := fun s => 3 + s) (K := fun _ => 3) (t := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((hasDerivAt_id' (0 : ℝ)).const_add 3) (hasDerivAt_const 0 3) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨y1, y2, y1', y2', h1, h2, h3, h4, ?_, ?_⟩
  · simpa using h5
  · simpa using h6

end Feenstra.TwoSectorModels
