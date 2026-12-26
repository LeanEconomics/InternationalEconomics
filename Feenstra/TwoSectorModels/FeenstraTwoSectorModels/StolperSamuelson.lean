/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.JonesAlgebra
import MWGGeneralEquilibriumExamples.TwoByTwo

/-!
# Changes in product prices: Stolper–Samuelson (Feenstra, Chapter 1, pp. 13–16)

The 2 × 2 model is MWG's `TwoByTwo` (Section 15.D): good `0` is Feenstra's good 1, good `1` his
good 2, factor `0` is labour (price `w`) and factor `1` capital (price `r`); `M.a j w` is the
cost-minimising unit input vector `(a_jL, a_jK)` and `M.c j w` the unit cost. MWG's factor
intensity condition `TwoByTwo.FactorIntensity` says that good 1 is labour intensive.

The hat equations are proved as exact derivatives along a differentiable path
`s ↦ (w(s), r(s))` of factor prices, with the hats the logarithmic derivatives `ŵ = w'/w`:

* (1.9): `dpᵢ = a_iL dw + a_iK dr` along the zero-profit path (`equation_1_9`, Shephard's lemma
  from MWG's `unitCost_hasDerivAt`);
* (1.9′): `p̂ᵢ = θ_iL ŵ + θ_iK r̂` with the cost shares `jonesThetaL`, `jonesThetaK`
  (`equation_1_9_prime`), which sum to one (`jonesTheta_add`);
* footnote 9 in the model: factor intensity gives `θ1L > θ2L` (`jonesThetaL_lt`);
* (1.13), the magnification effect `ŵ > p̂1 > p̂2 > r̂` (`stolperSamuelson_magnification`), and
  the Stolper–Samuelson theorem in real terms along the path: `w/p1`, `w/p2` rise and `r/p1`,
  `r/p2` fall (`stolperSamuelson_differential`);
* the Stolper–Samuelson theorem in its global form for any rise in the relative price of good 1
  (`stolperSamuelson`, from MWG's `proposition_15_D_1` and `exercise_15_D_3` by homogeneity), and
  the ray argument of Figure 1.7 (`figure_1_7_ray`);
* instances in MWG's Leontief model (`stolperSamuelson_differential_instance`,
  `stolperSamuelson_instance`).
-/

namespace Feenstra.TwoSectorModels

open MWG.ConsumerChoice MWG.CompetitiveMarkets MWG.GeneralEquilibriumExamples Filter Topology

/-- Feenstra, p. 14: the labour cost share `θ_jL = w a_jL / c_j(w, r)` of industry `j`. -/
noncomputable def jonesThetaL (M : TwoByTwo) (j : Fin 2) (w r : ℝ) : ℝ :=
  w * M.a j ![w, r] 0 / M.c j ![w, r]

/-- Feenstra, p. 14: the capital cost share `θ_jK = r a_jK / c_j(w, r)` of industry `j`. -/
noncomputable def jonesThetaK (M : TwoByTwo) (j : Fin 2) (w r : ℝ) : ℝ :=
  r * M.a j ![w, r] 1 / M.c j ![w, r]

/-- The factor price vector `(w, r)` is strictly positive. -/
theorem jonesFactorPrices_pos {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    StrictlyPositive ![w, r] := fun l => by
  fin_cases l
  · exact hw
  · exact hr

/-- The unit cost `c_j(w, r) = w a_jL + r a_jK`. -/
theorem jonesUnitCost_eq_sum (M : TwoByTwo) (j : Fin 2) (w r : ℝ) :
    M.c j ![w, r] = w * M.a j ![w, r] 0 + r * M.a j ![w, r] 1 := by
  rw [TwoByTwo.c, TwoByTwo.dot_two]
  rfl

/-- The cost shares of the model are those of `jonesCostShare`. -/
theorem jonesThetaL_eq (M : TwoByTwo) (j : Fin 2) (w r : ℝ) :
    jonesThetaL M j w r = jonesCostShare w (M.a j ![w, r] 0) r (M.a j ![w, r] 1) := by
  rw [jonesThetaL, jonesCostShare, jonesUnitCost_eq_sum]

/-- Feenstra, p. 14: `θ_jL + θ_jK = 1`. -/
theorem jonesTheta_add {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : jonesThetaL M j w r + jonesThetaK M j w r = 1 := by
  have hc := TwoByTwo.c_pos hM j (jonesFactorPrices_pos hw hr)
  rw [jonesThetaL, jonesThetaK, ← add_div, ← jonesUnitCost_eq_sum, div_self hc.ne']

/-- The cost shares are strictly positive. -/
theorem jonesTheta_pos {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : 0 < jonesThetaL M j w r ∧ 0 < jonesThetaK M j w r := by
  have hp := jonesFactorPrices_pos hw hr
  have hc := TwoByTwo.c_pos hM j hp
  have h0 := hM.a_pos j _ 0 hp
  have h1 := hM.a_pos j _ 1 hp
  exact ⟨div_pos (mul_pos hw h0) hc, div_pos (mul_pos hr h1) hc⟩

/-- Feenstra, footnote 9, p. 14, in the model: if good 1 is labour intensive (MWG's factor
intensity condition) then its labour cost share is larger, `θ2L < θ1L`. -/
theorem jonesThetaL_lt {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity) {w r : ℝ}
    (hw : 0 < w) (hr : 0 < r) : jonesThetaL M 1 w r < jonesThetaL M 0 w r := by
  have hp := jonesFactorPrices_pos hw hr
  rw [jonesThetaL_eq, jonesThetaL_eq]
  refine (footnote_9 hw hr (hM.a_pos 0 _ 0 hp) (hM.a_pos 0 _ 1 hp) (hM.a_pos 1 _ 0 hp)
    (hM.a_pos 1 _ 1 hp) one_pos one_pos).1 ?_
  simpa only [one_mul] using hFI _ hp

/-- The unit cost along relative factor prices: `c_j(w, r) = r g_j(w/r)`. -/
theorem jonesUnitCost_eq_rel {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : M.c j ![w, r] = r * M.g j (w / r) := by
  simpa using TwoByTwo.c_eq_g hM j (jonesFactorPrices_pos hw hr)

/-- Feenstra, (1.9), p. 13: along a differentiable path of positive factor prices
`s ↦ (w(s), r(s))`, the unit cost `c_j(w(s), r(s))` (equal to `p_j` by zero profits (1.7)) has
derivative `a_jL w' + a_jK r'` (Shephard's lemma, `∂c_j/∂w = a_jL`, `∂c_j/∂r = a_jK`). -/
theorem equation_1_9 {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2) {w r : ℝ → ℝ} {w' r' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hdw : HasDerivAt w w' t) (hdr : HasDerivAt r r' t) :
    HasDerivAt (fun s => M.c j ![w s, r s])
      (M.a j ![w t, r t] 0 * w' + M.a j ![w t, r t] 1 * r') t := by
  have hev : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s :=
    (hdw.continuousAt.eventually (Ioi_mem_nhds hwt)).and
      (hdr.continuousAt.eventually (Ioi_mem_nhds hrt))
  have hω : 0 < w t / r t := div_pos hwt hrt
  have hq : HasDerivAt (fun s => w s / r s) ((w' * r t - w t * r') / r t ^ 2) t :=
    hdw.div hdr hrt.ne'
  have hg := (TwoByTwo.unitCost_hasDerivAt hM j hω).comp t hq
  have hprod := hdr.mul hg
  have ha : M.a j ![w t, r t] = M.a j ![w t / r t, 1] := by
    simpa using TwoByTwo.a_eq_rel hM j (jonesFactorPrices_pos hwt hrt)
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (hev.mono fun s hs => jonesUnitCost_eq_rel hM j hs.1 hs.2)
  refine hprod.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [ha, TwoByTwo.g_eq]
  field_simp
  ring

/-- Feenstra, p. 14: the hat of a positive differentiable variable is its logarithmic derivative,
`d ln w = dw/w = ŵ`. -/
theorem jonesHat_hasDerivAt {w : ℝ → ℝ} {w' t : ℝ} (hwt : 0 < w t) (hdw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Real.log (w s)) (w' / w t) t :=
  hdw.log hwt.ne'

/-- Feenstra, (1.9′), p. 14 (Jones' algebra): along a differentiable path of positive factor
prices, `p̂_j = θ_jL ŵ + θ_jK r̂` exactly, where `p̂_j` is the logarithmic derivative of the unit
cost `c_j(w(s), r(s))` and `ŵ = w'/w`, `r̂ = r'/r`. -/
theorem equation_1_9_prime {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2) {w r : ℝ → ℝ}
    {w' r' t : ℝ} (hwt : 0 < w t) (hrt : 0 < r t) (hdw : HasDerivAt w w' t)
    (hdr : HasDerivAt r r' t) :
    HasDerivAt (fun s => Real.log (M.c j ![w s, r s]))
      (jonesThetaL M j (w t) (r t) * (w' / w t) + jonesThetaK M j (w t) (r t) * (r' / r t)) t := by
  have hc := TwoByTwo.c_pos hM j (jonesFactorPrices_pos hwt hrt)
  convert (equation_1_9 hM j hwt hrt hdw hdr).log hc.ne' using 1
  rw [jonesThetaL, jonesThetaK]
  field_simp

/-- Feenstra, (1.9′) with zero profits (1.7) along the path: if `p_j(s) = c_j(w(s), r(s))` near
`t` and `p_j` is differentiable, then `p̂_j = p_j'/p_j = θ_jL ŵ + θ_jK r̂`. -/
theorem equation_1_9_prime_prices {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2)
    {w r p : ℝ → ℝ} {w' r' p' t : ℝ} (hwt : 0 < w t) (hrt : 0 < r t) (hdw : HasDerivAt w w' t)
    (hdr : HasDerivAt r r' t) (hzp : ∀ᶠ s in 𝓝 t, M.c j ![w s, r s] = p s)
    (hdp : HasDerivAt p p' t) :
    p' / p t = jonesThetaL M j (w t) (r t) * (w' / w t) +
      jonesThetaK M j (w t) (r t) * (r' / r t) := by
  have hc := TwoByTwo.c_pos hM j (jonesFactorPrices_pos hwt hrt)
  have hpt : p t = M.c j ![w t, r t] := hzp.self_of_nhds.symm
  have h1 := equation_1_9_prime hM j hwt hrt hdw hdr
  have h2 : HasDerivAt (fun s => Real.log (M.c j ![w s, r s])) (p' / p t) t := by
    refine HasDerivAt.congr_of_eventuallyEq (hdp.log (by rw [hpt]; exact hc.ne')) ?_
    exact hzp.mono fun s hs => by simp only [hs]
  exact h2.unique h1

/-- Feenstra, (1.13), p. 15 (the magnification effect), along a zero-profit path: if good 1 is
labour intensive and its relative price rises, `p̂1 > p̂2`, then `ŵ > p̂1 > p̂2 > r̂`. -/
theorem stolperSamuelson_magnification {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r p1 p2 : ℝ → ℝ} {w' r' p1' p2' t : ℝ} (hwt : 0 < w t)
    (hrt : 0 < r t) (hdw : HasDerivAt w w' t) (hdr : HasDerivAt r r' t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    p1' / p1 t < w' / w t ∧ p2' / p2 t < p1' / p1 t ∧ r' / r t < p2' / p2 t :=
  equation_1_13 (jonesTheta_add hM 0 hwt hrt) (jonesTheta_add hM 1 hwt hrt)
    (jonesThetaL_lt hM hFI hwt hrt) (jonesTheta_pos hM 0 hwt hrt).2
    (jonesTheta_pos hM 1 hwt hrt).1
    (equation_1_9_prime_prices hM 0 hwt hrt hdw hdr hzp1 hdp1)
    (equation_1_9_prime_prices hM 1 hwt hrt hdw hdr hzp2 hdp2) hp

/-- Feenstra, Stolper–Samuelson theorem, p. 15, differential form: along a zero-profit path
with `p̂1 > p̂2` (good 1 labour intensive), the real wage rises in terms of both goods and the
real rental falls in terms of both goods: `d ln(w/p1) > 0`, `d ln(w/p2) > 0`,
`d ln(r/p1) < 0`, `d ln(r/p2) < 0`, the derivatives being `ŵ − p̂1` and so on. -/
theorem stolperSamuelson_differential {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r p1 p2 : ℝ → ℝ} {w' r' p1' p2' t : ℝ} (hwt : 0 < w t)
    (hrt : 0 < r t) (hdw : HasDerivAt w w' t) (hdr : HasDerivAt r r' t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    (HasDerivAt (fun s => Real.log (w s / p1 s)) (w' / w t - p1' / p1 t) t ∧
        0 < w' / w t - p1' / p1 t) ∧
      (HasDerivAt (fun s => Real.log (w s / p2 s)) (w' / w t - p2' / p2 t) t ∧
        0 < w' / w t - p2' / p2 t) ∧
      (HasDerivAt (fun s => Real.log (r s / p1 s)) (r' / r t - p1' / p1 t) t ∧
        r' / r t - p1' / p1 t < 0) ∧
      (HasDerivAt (fun s => Real.log (r s / p2 s)) (r' / r t - p2' / p2 t) t ∧
        r' / r t - p2' / p2 t < 0) := by
  have hm := stolperSamuelson_magnification hM hFI hwt hrt hdw hdr hzp1 hzp2 hdp1 hdp2 hp
  have hp1t : 0 < p1 t := by
    rw [← hzp1.self_of_nhds]; exact TwoByTwo.c_pos hM 0 (jonesFactorPrices_pos hwt hrt)
  have hp2t : 0 < p2 t := by
    rw [← hzp2.self_of_nhds]; exact TwoByTwo.c_pos hM 1 (jonesFactorPrices_pos hwt hrt)
  have hlog : ∀ {x y : ℝ → ℝ} {x' y' : ℝ}, 0 < x t → 0 < y t → HasDerivAt x x' t →
      HasDerivAt y y' t →
      HasDerivAt (fun s => Real.log (x s / y s)) (x' / x t - y' / y t) t := by
    intro x y x' y' hx hy hdx hdy
    have hd := (hdx.div hdy hy.ne').log (div_pos hx hy).ne'
    convert hd using 1
    simp only [Pi.div_apply]
    field_simp
  refine ⟨⟨hlog hwt hp1t hdw hdp1, by linarith⟩, ⟨hlog hwt hp2t hdw hdp2, by linarith⟩,
    ⟨hlog hrt hp1t hdr hdp1, by linarith⟩, ⟨hlog hrt hp2t hdr hdp2, by linarith⟩⟩

/-- Feenstra, Figure 1.7, p. 16: unit costs are homogeneous of degree one, so moving along a ray
from the origin scales the product prices and the factor prices in the same proportion. -/
theorem figure_1_7_ray {M : TwoByTwo} (hM : M.IsModel) (j : Fin 2) {w : Fin 2 → ℝ}
    (hw : StrictlyPositive w) {s : ℝ} (hs : 0 < s) : M.c j (s • w) = s * M.c j w :=
  TwoByTwo.c_smul hM j hw hs

/-- Feenstra, Stolper–Samuelson (1941) theorem, p. 15, global form: let `w` and `w'` (labour
first) be the factor prices at which both goods break even at product prices `p` and `p'`. If
the relative price of good 1 (labour intensive) rises, `p'₂/p₂ < p'₁/p₁`, then the real wage
rises and the real rental falls in terms of both goods. -/
theorem stolperSamuelson {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p p' w w' : Fin 2 → ℝ} (hw : StrictlyPositive w) (hw' : StrictlyPositive w')
    (h : ∀ j, M.c j w = p j) (h' : ∀ j, M.c j w' = p' j) (hp : p' 1 / p 1 < p' 0 / p 0) :
    w 0 / p 0 < w' 0 / p' 0 ∧ w 0 / p 1 < w' 0 / p' 1 ∧ w' 1 / p' 0 < w 1 / p 0 ∧
      w' 1 / p' 1 < w 1 / p 1 := by
  have hp0 : 0 < p 0 := by rw [← h 0]; exact TwoByTwo.c_pos hM 0 hw
  have hp1 : 0 < p 1 := by rw [← h 1]; exact TwoByTwo.c_pos hM 1 hw
  have hp0' : 0 < p' 0 := by rw [← h' 0]; exact TwoByTwo.c_pos hM 0 hw'
  have hp1' : 0 < p' 1 := by rw [← h' 1]; exact TwoByTwo.c_pos hM 1 hw'
  -- rescale the new situation so that the price of good 2 is unchanged
  set s : ℝ := p 1 / p' 1 with hs_def
  have hs : 0 < s := div_pos hp1 hp1'
  have hsw : StrictlyPositive (s • w') := fun l => by simpa using mul_pos hs (hw' l)
  have hsc : ∀ j, M.c j (s • w') = (s • p') j := fun j => by
    rw [TwoByTwo.c_smul hM j hw' hs, h' j, Pi.smul_apply, smul_eq_mul]
  have hsp1 : (s • p') 1 = p 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, hs_def]; field_simp
  have hsp0 : p 0 < (s • p') 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, hs_def]
    rw [div_lt_div_iff₀ hp1 hp0] at hp
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp1']
    linarith
  obtain ⟨hw0, hw1⟩ := TwoByTwo.proposition_15_D_1 hM hFI hw hsw h hsc hsp0 hsp1
  have hmag := TwoByTwo.exercise_15_D_3 hM hFI hw hsw h hsc hsp0 hsp1
  simp only [Pi.smul_apply, smul_eq_mul] at hw0 hw1 hmag hsp0 hsp1
  have hw00 := hw 0
  have hw10 := hw' 1
  have e0 : s * w' 0 / (s * p' 0) = w' 0 / p' 0 := mul_div_mul_left _ _ hs.ne'
  have e1 : s * w' 1 / (s * p' 0) = w' 1 / p' 0 := mul_div_mul_left _ _ hs.ne'
  have e2 : s * w' 0 / (s * p' 1) = w' 0 / p' 1 := mul_div_mul_left _ _ hs.ne'
  have e3 : s * w' 1 / (s * p' 1) = w' 1 / p' 1 := mul_div_mul_left _ _ hs.ne'
  rw [hsp1] at e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e0, div_lt_div_iff₀ hp0 (by linarith)]
    rw [div_lt_div_iff₀ hp0 hw00] at hmag
    linarith
  · rw [← e2]; exact div_lt_div_of_pos_right hw0 hp1
  · rw [← e1]
    calc s * w' 1 / (s * p' 0) < w 1 / (s * p' 0) :=
          div_lt_div_of_pos_right hw1 (by linarith)
      _ < w 1 / p 0 := div_lt_div_of_pos_left (hw 1) hp0 hsp0
  · rw [← e3]; exact div_lt_div_of_pos_right hw1 hp1

/-- Non-vacuity of the differential Stolper–Samuelson results, by applying the magnification
theorem in MWG's Leontief model (`a₁ = (2, 1)`, `a₂ = (1, 2)`, good 1 labour intensive) to the
path `w(s) = eˢ`, `r(s) = 1`, with zero-profit prices `p1(s) = 2eˢ + 1`, `p2(s) = eˢ + 2`: at
`t = 0`, `ŵ = 1 > p̂1 = 2/3 > p̂2 = 1/3 > r̂ = 0`. -/
theorem stolperSamuelson_differential_instance :
    2 * Real.exp 0 / (2 * Real.exp 0 + 1) < Real.exp 0 / Real.exp 0 ∧
      Real.exp 0 / (Real.exp 0 + 2) < 2 * Real.exp 0 / (2 * Real.exp 0 + 1) ∧
      (0 : ℝ) / 1 < Real.exp 0 / (Real.exp 0 + 2) :=
  stolperSamuelson_magnification (M := leontiefModel) leontiefModel_isModel
    leontiefModel_factorIntensity (w := Real.exp) (r := fun _ => 1)
    (p1 := fun s => 2 * Real.exp s + 1) (p2 := fun s => Real.exp s + 2) (t := 0)
    (Real.exp_pos 0) one_pos (Real.hasDerivAt_exp 0) (hasDerivAt_const 0 1)
    (Eventually.of_forall fun s => by simp [TwoByTwo.c, leontiefModel]; ring)
    (Eventually.of_forall fun s => by simp [TwoByTwo.c, leontiefModel])
    (by simpa using ((Real.hasDerivAt_exp 0).const_mul 2).add_const 1)
    (by simpa using (Real.hasDerivAt_exp 0).add_const 2) (by norm_num)

/-- Non-vacuity of the global Stolper–Samuelson theorem, by applying it in MWG's Leontief model:
`w = (1, 1)` breaks even at `p = (3, 3)` and `w' = (5/3, 2/3)` at `p' = (4, 3)`, a rise in the
relative price of good 1; real wages rise from `1/3` to `5/12` and `5/9`, and real rentals fall
from `1/3` to `1/6` and `2/9`. -/
theorem stolperSamuelson_instance :
    (![1, 1] : Fin 2 → ℝ) 0 / (![3, 3] : Fin 2 → ℝ) 0 <
        (![5 / 3, 2 / 3] : Fin 2 → ℝ) 0 / (![4, 3] : Fin 2 → ℝ) 0 ∧
      (![1, 1] : Fin 2 → ℝ) 0 / (![3, 3] : Fin 2 → ℝ) 1 <
        (![5 / 3, 2 / 3] : Fin 2 → ℝ) 0 / (![4, 3] : Fin 2 → ℝ) 1 ∧
      (![5 / 3, 2 / 3] : Fin 2 → ℝ) 1 / (![4, 3] : Fin 2 → ℝ) 0 <
        (![1, 1] : Fin 2 → ℝ) 1 / (![3, 3] : Fin 2 → ℝ) 0 ∧
      (![5 / 3, 2 / 3] : Fin 2 → ℝ) 1 / (![4, 3] : Fin 2 → ℝ) 1 <
        (![1, 1] : Fin 2 → ℝ) 1 / (![3, 3] : Fin 2 → ℝ) 1 :=
  stolperSamuelson leontiefModel_isModel leontiefModel_factorIntensity
    (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num)
    leontief_instances.1 leontief_instances.2.1 (by norm_num)

end Feenstra.TwoSectorModels
