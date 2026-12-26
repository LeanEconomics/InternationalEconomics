/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RealExchangeRate.DFSStatic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A continuum of inputs: costs, single crossing and specialisation (Feenstra, Ch. 4, pp. 111–114)

The Feenstra–Hanson model: activities `z ∈ [0,1]` with unskilled and skilled labour requirements
`a_L(z)`, `a_H(z)`, ordered by `k(z) = a_H(z)/a_L(z)`; wages `w` (unskilled), `q` (skilled),
rental `r`; foreign variables starred (`ws`, `qs`, `rs` in Lean).

* (4.8)→(4.9): the minimum cost of one unit of `A min(L/a_L, H/a_H)^θ K^{1−θ}` is
  `B (w a_L + q a_H)^θ r^{1−θ}` with `B = A⁻¹ θ^{−θ}(1−θ)^{−(1−θ)}` (`equation_4_9`).
* Shephard's lemma for (4.9): the unit factor demands (`fhUnitCost_hasDerivAt_w`, `_q`, `_r`)
  and the cost shares `w c_w + q c_q = θ c`, `r c_r = (1−θ) c` (`fhUnitCost_labourShare`,
  `fhUnitCost_capitalShare`).
* Single crossing, p. 113: under (4.11) `q/w < q*/w*`, `c/c*` is strictly decreasing in `z` when
  `k` is strictly increasing (`fh_relCost_strictAntiOn`), so the cost curves cross at most once
  (`fh_singleCrossing`). The book orders activities so that `k` is only *nondecreasing*; with that
  hypothesis the claim is false (`fh_singleCrossing_printed_false`: `k` constant and the curves
  coincide).
* Specialisation, p. 114: at a crossing `z*`, Foreign is cheaper on `[0, z*)` and Home on
  `(z*, 1]` (`fh_specialisation`), and Foreign is weakly cheaper exactly on `[0, z*]` (via
  Obstfeld–Rogoff's `DFSStatic.home_produces_iff`, `fh_foreign_weakly_cheaper_iff`).
* (4.13) `rK = (1−θ)(wL + qH)/θ` from Shephard's lemma and factor-market clearing over Home's
  range of activities (`equation_4_13`), and its first-round consequence: at fixed wages a
  capital outflow raises the rental (`equation_4_13_rental_rises`).
-/

namespace Feenstra.IntermediateInputs

open Set

/-- Feenstra, (4.8), p. 111: output of input `z` from unskilled labour `L`, skilled labour `H`
and capital `K`, `A min(L/a_L, H/a_H)^θ K^{1−θ}` (Leontief in the two kinds of labour inside a
Cobb–Douglas in labour and capital). -/
noncomputable def fhOutput (A θ aL aH L H K : ℝ) : ℝ :=
  A * min (L / aL) (H / aH) ^ θ * K ^ (1 - θ)

/-- Feenstra, p. 112: the constant of the unit-cost function (4.9),
`B = A⁻¹ θ^{−θ} (1−θ)^{−(1−θ)}`. -/
noncomputable def fhB (A θ : ℝ) : ℝ := A⁻¹ * θ ^ (-θ) * (1 - θ) ^ (-(1 - θ))

/-- Feenstra, (4.9), p. 112: the unit cost `c(w, q, r, z) = B [w a_L(z) + q a_H(z)]^θ r^{1−θ}`,
written for given requirements `a_L = a_L(z)`, `a_H = a_H(z)`. -/
noncomputable def fhUnitCost (B θ w q r aL aH : ℝ) : ℝ :=
  B * (w * aL + q * aH) ^ θ * r ^ (1 - θ)

/-- The constant `B` of (4.9) times the factor-price terms, rewritten with the Cobb–Douglas
weights: `B s^θ r^{1−θ} = A⁻¹ (s/θ)^θ (r/(1−θ))^{1−θ}`. -/
theorem fhB_mul {A θ s r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : 0 < s) (hr : 0 < r) :
    fhB A θ * s ^ θ * r ^ (1 - θ) = A⁻¹ * ((s / θ) ^ θ * (r / (1 - θ)) ^ (1 - θ)) := by
  have h1 : 0 < 1 - θ := by linarith
  unfold fhB
  rw [Real.div_rpow hs.le hθ0.le, Real.div_rpow hr.le h1.le, Real.rpow_neg hθ0.le,
    Real.rpow_neg h1.le]
  have : 0 < θ ^ θ := Real.rpow_pos_of_pos hθ0 θ
  have : 0 < (1 - θ) ^ (1 - θ) := Real.rpow_pos_of_pos h1 _
  field_simp

/-- Feenstra, (4.8)→(4.9), p. 112: cost duality for the Feenstra–Hanson technology. With
`A > 0`, `0 < θ < 1` and positive prices and requirements, the least cost `wL + qH + rK` of
producing one unit of (4.8) is `B (w a_L + q a_H)^θ r^{1−θ}` with `B = A⁻¹θ^{−θ}(1−θ)^{−(1−θ)}`. -/
theorem equation_4_9 {A θ w q r aL aH : ℝ} (hA : 0 < A) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) :
    IsLeast {C | ∃ L H K : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ 0 ≤ K ∧ 1 ≤ fhOutput A θ aL aH L H K ∧
      C = w * L + q * H + r * K} (fhUnitCost (fhB A θ) θ w q r aL aH) := by
  have h1 : 0 < 1 - θ := by linarith
  set s := w * aL + q * aH with hs_def
  have hs : 0 < s := by positivity
  set X := (s / θ) ^ θ * (r / (1 - θ)) ^ (1 - θ) with hX
  have hP1 : 0 < (s / θ) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have hP2 : 0 < (r / (1 - θ)) ^ (1 - θ) := Real.rpow_pos_of_pos (by positivity) _
  have hXpos : 0 < X := mul_pos hP1 hP2
  have hc : fhUnitCost (fhB A θ) θ w q r aL aH = A⁻¹ * X := by
    unfold fhUnitCost
    exact fhB_mul hθ0 hθ1 hs hr
  rw [hc]
  constructor
  · -- attainment
    set C0 := A⁻¹ * X with hC0
    have hC0pos : 0 < C0 := by positivity
    set m0 := θ * C0 / s with hm0
    have hm0pos : 0 < m0 := by positivity
    set K0 := (1 - θ) * C0 / r with hK0
    have hK0pos : 0 < K0 := by positivity
    refine ⟨aL * m0, aH * m0, K0, by positivity, by positivity, hK0pos.le, ?_, ?_⟩
    · unfold fhOutput
      rw [mul_div_cancel_left₀ _ haL.ne', mul_div_cancel_left₀ _ haH.ne', min_self]
      have em : m0 = (s / θ)⁻¹ * C0 := by rw [hm0, inv_div]; ring
      have eK : K0 = (r / (1 - θ))⁻¹ * C0 := by rw [hK0, inv_div]; ring
      rw [em, eK, Real.mul_rpow (by positivity) hC0pos.le,
        Real.mul_rpow (by positivity) hC0pos.le, Real.inv_rpow (by positivity),
        Real.inv_rpow (by positivity)]
      have eC : C0 ^ θ * C0 ^ (1 - θ) = C0 := by
        rw [← Real.rpow_add hC0pos]; simp
      have : A * (((s / θ) ^ θ)⁻¹ * C0 ^ θ) * (((r / (1 - θ)) ^ (1 - θ))⁻¹ * C0 ^ (1 - θ))
          = 1 := by
        calc _ = A * (((s / θ) ^ θ)⁻¹ * ((r / (1 - θ)) ^ (1 - θ))⁻¹) *
              (C0 ^ θ * C0 ^ (1 - θ)) := by ring
          _ = 1 := by rw [eC, hC0, hX]; field_simp
      rw [this]
    · rw [hm0, hK0]
      field_simp
      ring
  · -- lower bound
    rintro C ⟨L, H, K, hL, hH, hK, hout, rfl⟩
    unfold fhOutput at hout
    set m := min (L / aL) (H / aH) with hm
    have hm0 : 0 ≤ m := le_min (div_nonneg hL haL.le) (div_nonneg hH haH.le)
    have hLm : aL * m ≤ L := by
      have := min_le_left (L / aL) (H / aH)
      rw [le_div_iff₀ haL] at this
      linarith
    have hHm : aH * m ≤ H := by
      have := min_le_right (L / aL) (H / aH)
      rw [le_div_iff₀ haH] at this
      linarith
    have hcost : s * m + r * K ≤ w * L + q * H + r * K := by
      rw [hs_def]
      nlinarith [mul_le_mul_of_nonneg_left hLm hw.le, mul_le_mul_of_nonneg_left hHm hq.le]
    have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ) (w₂ := 1 - θ)
      (p₁ := s / θ * m) (p₂ := r / (1 - θ) * K) hθ0.le h1.le (by positivity) (by positivity)
      (by ring)
    rw [Real.mul_rpow (by positivity) hm0, Real.mul_rpow (by positivity) hK] at amgm
    have hrhs : θ * (s / θ * m) + (1 - θ) * (r / (1 - θ) * K) = s * m + r * K := by
      field_simp
    rw [hrhs] at amgm
    have hmK : A⁻¹ ≤ m ^ θ * K ^ (1 - θ) := by
      rw [inv_le_iff_one_le_mul₀' hA]
      linarith [show A * m ^ θ * K ^ (1 - θ) = A * (m ^ θ * K ^ (1 - θ)) by ring]
    have : A⁻¹ * X ≤ X * (m ^ θ * K ^ (1 - θ)) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hmK hXpos.le
    calc A⁻¹ * X ≤ X * (m ^ θ * K ^ (1 - θ)) := this
      _ = (s / θ) ^ θ * m ^ θ * ((r / (1 - θ)) ^ (1 - θ) * K ^ (1 - θ)) := by rw [hX]; ring
      _ ≤ s * m + r * K := amgm
      _ ≤ _ := hcost

/-- Shephard's lemma for (4.9): the unit demand for unskilled labour, `∂c/∂w`. -/
noncomputable def fhCostW (B θ w q r aL aH : ℝ) : ℝ :=
  θ * B * (w * aL + q * aH) ^ (θ - 1) * aL * r ^ (1 - θ)

/-- Shephard's lemma for (4.9): the unit demand for skilled labour, `∂c/∂q`. -/
noncomputable def fhCostQ (B θ w q r aL aH : ℝ) : ℝ :=
  θ * B * (w * aL + q * aH) ^ (θ - 1) * aH * r ^ (1 - θ)

/-- Shephard's lemma for (4.9): the unit demand for capital, `∂c/∂r`. -/
noncomputable def fhCostR (B θ w q r aL aH : ℝ) : ℝ :=
  (1 - θ) * B * (w * aL + q * aH) ^ θ * r ^ (-θ)

/-- Feenstra, p. 114 (used in (4.12)): the partial derivative of the unit cost (4.9) in the
unskilled wage is `fhCostW`. -/
theorem fhUnitCost_hasDerivAt_w {B θ w q r aL aH : ℝ} (hs : 0 < w * aL + q * aH) :
    HasDerivAt (fun w' => fhUnitCost B θ w' q r aL aH) (fhCostW B θ w q r aL aH) w := by
  unfold fhUnitCost fhCostW
  have h : HasDerivAt (fun w' : ℝ => w' * aL + q * aH) aL w := by
    simpa using ((hasDerivAt_id w).mul_const aL).add_const (q * aH)
  have := ((h.rpow_const (p := θ) (Or.inl hs.ne')).const_mul B).mul_const (r ^ (1 - θ))
  convert this using 1
  ring

/-- Feenstra, p. 114 (used in (4.12)): the partial derivative of the unit cost (4.9) in the
skilled wage is `fhCostQ`. -/
theorem fhUnitCost_hasDerivAt_q {B θ w q r aL aH : ℝ} (hs : 0 < w * aL + q * aH) :
    HasDerivAt (fun q' => fhUnitCost B θ w q' r aL aH) (fhCostQ B θ w q r aL aH) q := by
  unfold fhUnitCost fhCostQ
  have h : HasDerivAt (fun q' : ℝ => w * aL + q' * aH) aH q := by
    simpa using ((hasDerivAt_id q).mul_const aH).const_add (w * aL)
  have := ((h.rpow_const (p := θ) (Or.inl hs.ne')).const_mul B).mul_const (r ^ (1 - θ))
  convert this using 1
  ring

/-- Feenstra, p. 114 (used in (4.13)): the partial derivative of the unit cost (4.9) in the
rental is `fhCostR`. -/
theorem fhUnitCost_hasDerivAt_r {B θ w q r aL aH : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r' => fhUnitCost B θ w q r' aL aH) (fhCostR B θ w q r aL aH) r := by
  unfold fhUnitCost fhCostR
  have := ((hasDerivAt_id' r).rpow_const (p := 1 - θ) (Or.inl hr.ne')).const_mul
    (B * (w * aL + q * aH) ^ θ)
  convert this using 1
  rw [show (1 - θ) - 1 = -θ by ring]
  ring

/-- Feenstra, p. 114: in (4.9) labour's cost share is `θ`: `w c_w + q c_q = θ c`. -/
theorem fhUnitCost_labourShare {B θ w q r aL aH : ℝ} (hs : 0 < w * aL + q * aH) :
    w * fhCostW B θ w q r aL aH + q * fhCostQ B θ w q r aL aH =
      θ * fhUnitCost B θ w q r aL aH := by
  unfold fhCostW fhCostQ fhUnitCost
  rw [Real.rpow_sub_one hs.ne']
  field_simp

/-- Feenstra, p. 114: in (4.9) capital's cost share is `1 − θ`: `r c_r = (1 − θ) c`. -/
theorem fhUnitCost_capitalShare {B θ w q r aL aH : ℝ} (hr : 0 < r) :
    r * fhCostR B θ w q r aL aH = (1 - θ) * fhUnitCost B θ w q r aL aH := by
  unfold fhCostR fhUnitCost
  rw [show (1 - θ) = 1 + -θ by ring, Real.rpow_add hr, Real.rpow_one]
  ring

/-- Feenstra, p. 113: the ratio of Home's to Foreign's unit cost (4.9) of activity `z`,
`c(w, q, r, z)/c*(w*, q*, r*, z)`; Foreign's cost has its own constant `B*` (from `A*`). -/
noncomputable def fhRelCost (B Bs θ w q r ws qs rs : ℝ) (aL aH : ℝ → ℝ) (z : ℝ) : ℝ :=
  fhUnitCost B θ w q r (aL z) (aH z) / fhUnitCost Bs θ ws qs rs (aL z) (aH z)

/-- Feenstra, p. 113: the relative cost depends on the activity only through
`k = a_H/a_L`: `c/c* = (B r^{1−θ})/(B* r*^{1−θ}) · ((w + qk)/(w* + q*k))^θ`. -/
theorem fh_relCost_eq {B Bs θ w q r ws qs rs aL aH : ℝ} (hBs : 0 < Bs) (hw : 0 < w)
    (hq : 0 < q) (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs) (haL : 0 < aL) (haH : 0 < aH) :
    fhUnitCost B θ w q r aL aH / fhUnitCost Bs θ ws qs rs aL aH =
      B * r ^ (1 - θ) / (Bs * rs ^ (1 - θ)) *
        ((w + q * (aH / aL)) / (ws + qs * (aH / aL))) ^ θ := by
  have e : (w + q * (aH / aL)) / (ws + qs * (aH / aL)) =
      (w * aL + q * aH) / (ws * aL + qs * aH) := by
    field_simp
  rw [e, Real.div_rpow (by positivity) (by positivity)]
  unfold fhUnitCost
  have : 0 < (ws * aL + qs * aH) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
  field_simp

/-- Feenstra, p. 113: under (4.11) `q/w < q*/w*`, the ratio of Home's to Foreign's labour cost
per unit of the Leontief labour bundle, `(w + qk)/(w* + q*k)`, is strictly decreasing in the
skill intensity `k ≥ 0`. -/
theorem fh_labourCostRatio_lt {w q ws qs k1 k2 : ℝ} (hw : 0 < w) (hws : 0 < ws)
    (hqs : 0 < qs) (h411 : q / w < qs / ws) (hk1 : 0 ≤ k1) (hk : k1 < k2) :
    (w + q * k2) / (ws + qs * k2) < (w + q * k1) / (ws + qs * k1) := by
  rw [div_lt_div_iff₀ hw hws] at h411
  have hk2 : 0 ≤ k2 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 h411)]

/-- Feenstra, p. 113 (Feenstra and Hanson 1996), with the hypothesis made strict: under (4.11)
`q/w < q*/w*` and with `k = a_H/a_L` *strictly* increasing on `[0,1]`, the relative cost
`c/c*` is strictly decreasing in `z`. -/
theorem fh_relCost_strictAntiOn {B Bs θ w q r ws qs rs : ℝ} {aL aH : ℝ → ℝ} (hB : 0 < B)
    (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws)
    (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) :
    StrictAntiOn (fhRelCost B Bs θ w q r ws qs rs aL aH) (Icc 0 1) := by
  intro z1 hz1 z2 hz2 h12
  unfold fhRelCost
  rw [fh_relCost_eq hBs hw hq hws hqs hrs (haL z1 hz1) (haH z1 hz1),
    fh_relCost_eq hBs hw hq hws hqs hrs (haL z2 hz2) (haH z2 hz2)]
  have hk12 := hk hz1 hz2 h12
  have hk1 : 0 ≤ aH z1 / aL z1 := (div_pos (haH z1 hz1) (haL z1 hz1)).le
  have hlt := fh_labourCostRatio_lt hw hws hqs h411 hk1 hk12
  have hpos : 0 ≤ (w + q * (aH z2 / aL z2)) / (ws + qs * (aH z2 / aL z2)) := by
    have := (div_pos (haH z2 hz2) (haL z2 hz2)).le
    positivity
  have hc : 0 < B * r ^ (1 - θ) / (Bs * rs ^ (1 - θ)) := by
    have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
    have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    positivity
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hpos hlt hθ) hc

/-- Feenstra, p. 113 (Figure 4.5): under (4.11) and `k` strictly increasing, the cost loci `CC`
and `C*C*` intersect at most once on `[0,1]`. -/
theorem fh_singleCrossing {B Bs θ w q r ws qs rs : ℝ} {aL aH : ℝ → ℝ} (hB : 0 < B)
    (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws)
    (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) :
    Set.Subsingleton {z ∈ Icc (0 : ℝ) 1 |
      fhUnitCost B θ w q r (aL z) (aH z) = fhUnitCost Bs θ ws qs rs (aL z) (aH z)} := by
  rintro z1 ⟨hz1, e1⟩ z2 ⟨hz2, e2⟩
  have hA := fh_relCost_strictAntiOn hB hBs hθ hw hq hr hws hqs hrs h411 haL haH hk
  refine hA.injOn hz1 hz2 ?_
  have p1 : 0 < fhUnitCost Bs θ ws qs rs (aL z1) (aH z1) := by
    unfold fhUnitCost
    have := haL z1 hz1
    have := haH z1 hz1
    have : 0 < (ws * aL z1 + qs * aH z1) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
    have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    positivity
  have p2 : 0 < fhUnitCost Bs θ ws qs rs (aL z2) (aH z2) := by
    unfold fhUnitCost
    have := haL z2 hz2
    have := haH z2 hz2
    have : 0 < (ws * aL z2 + qs * aH z2) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
    have : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    positivity
  unfold fhRelCost
  rw [e1, e2, div_self p1.ne', div_self p2.ne']

/-- Feenstra, p. 111/113, the single-crossing claim with the book's hypothesis is false: the
book orders activities so that `a_H/a_L` is only *nondecreasing*, and then the loci can coincide
on an interval. With `θ = 1/2`, `(w, q, r) = (1, 1, 1)`, `(w*, q*, r*) = (1, 2, 2)` (so (4.11)
holds), `a_L = a_H = 1` (so `k` is constant, hence nondecreasing) and `B` chosen to match
`B* = 1`, every activity is a crossing. -/
theorem fh_singleCrossing_printed_false :
    ¬ ∀ (B Bs θ w q r ws qs rs : ℝ) (aL aH : ℝ → ℝ), 0 < B → 0 < Bs → 0 < θ → θ < 1 →
      0 < w → 0 < q → 0 < r → 0 < ws → 0 < qs → 0 < rs → q / w < qs / ws → r < rs →
      (∀ z, 0 < aL z) → (∀ z, 0 < aH z) → MonotoneOn (fun z => aH z / aL z) (Icc 0 1) →
      Set.Subsingleton {z ∈ Icc (0 : ℝ) 1 |
        fhUnitCost B θ w q r (aL z) (aH z) = fhUnitCost Bs θ ws qs rs (aL z) (aH z)} := by
  intro h
  set u := fhUnitCost 1 (1 / 2) 1 1 1 1 1 with hu
  set v := fhUnitCost 1 (1 / 2) 1 2 2 1 1 with hv
  have hupos : 0 < u := by
    rw [hu]; unfold fhUnitCost
    have : 0 < ((1 : ℝ) * 1 + 1 * 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hvpos : 0 < v := by
    rw [hv]; unfold fhUnitCost
    have : 0 < ((1 : ℝ) * 1 + 2 * 1) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have : 0 < (2 : ℝ) ^ (1 - (1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hcross : fhUnitCost (v / u) (1 / 2) 1 1 1 1 1 = fhUnitCost 1 (1 / 2) 1 2 2 1 1 := by
    have e : fhUnitCost (v / u) (1 / 2) 1 1 1 1 1 = v / u * u := by
      rw [hu]; unfold fhUnitCost; ring
    rw [e, div_mul_cancel₀ v hupos.ne']
  have hsub := h (v / u) 1 (1 / 2) 1 1 1 1 2 2 (fun _ => 1) (fun _ => 1) (by positivity)
    one_pos (by norm_num) (by norm_num) one_pos one_pos one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => one_pos) (fun _ => one_pos)
    (by simpa using monotoneOn_const)
  have := @hsub 0 ⟨⟨le_rfl, zero_le_one⟩, hcross⟩ 1 ⟨⟨zero_le_one, le_rfl⟩, hcross⟩
  norm_num at this

/-- Positivity of the unit cost (4.9) at positive prices and requirements. -/
theorem fhUnitCost_pos {B θ w q r aL aH : ℝ} (hB : 0 < B) (hw : 0 < w) (hq : 0 < q)
    (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) : 0 < fhUnitCost B θ w q r aL aH := by
  unfold fhUnitCost
  have : 0 < (w * aL + q * aH) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  positivity

/-- Feenstra, p. 114 (Figure 4.5): given the unique crossing `z*` (`c(z*) = c*(z*)`), Foreign
has the lower unit cost on `[0, z*)` and Home on `(z*, 1]`, so Foreign specialises in
`[0, z*)` and Home in `(z*, 1]`. -/
theorem fh_specialisation {B Bs θ w q r ws qs rs zs : ℝ} {aL aH : ℝ → ℝ} (hB : 0 < B)
    (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws)
    (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (z < zs → fhUnitCost Bs θ ws qs rs (aL z) (aH z) < fhUnitCost B θ w q r (aL z) (aH z)) ∧
      (zs < z → fhUnitCost B θ w q r (aL z) (aH z) < fhUnitCost Bs θ ws qs rs (aL z) (aH z)) := by
  have hA := fh_relCost_strictAntiOn hB hBs hθ hw hq hr hws hqs hrs h411 haL haH hk
  have hps := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL z hz) (haH z hz)
  have hpz := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hpz.ne']
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have := hA hz hzs hlt
    rw [h1] at this
    unfold fhRelCost at this
    exact (one_lt_div hps).1 this
  · have := hA hzs hz hlt
    rw [h1] at this
    unfold fhRelCost at this
    exact (div_lt_one hps).1 this

/-- Feenstra, p. 114, in the form of Obstfeld–Rogoff's DFS lemma `home_produces_iff`: Foreign's
unit cost is weakly below Home's exactly on `[0, z*]`. -/
theorem fh_foreign_weakly_cheaper_iff {B Bs θ w q r ws qs rs zs : ℝ} {aL aH : ℝ → ℝ}
    (hB : 0 < B) (hBs : 0 < Bs) (hθ : 0 < θ) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r)
    (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs) (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    fhUnitCost Bs θ ws qs rs (aL z) (aH z) ≤ fhUnitCost B θ w q r (aL z) (aH z) ↔ z ≤ zs := by
  have hA := fh_relCost_strictAntiOn hB hBs hθ hw hq hr hws hqs hrs h411 haL haH hk
  have hps := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL z hz) (haH z hz)
  have hpz := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hpz.ne']
  have := ObstfeldRogoff.RealExchangeRate.DFSStatic.home_produces_iff hA hz hzs
  rw [h1] at this
  unfold fhRelCost at this
  rw [← this, one_le_div hps]

/-- Continuity of the unit cost (4.9) and its Shephard derivatives along the activities, for
continuous positive requirements. -/
theorem fhUnitCost_continuousOn {B θ w q r : ℝ} {aL aH : ℝ → ℝ} {s : Set ℝ} (hw : 0 < w)
    (hq : 0 < q) (haLc : ContinuousOn aL s) (haHc : ContinuousOn aH s)
    (haL : ∀ z ∈ s, 0 < aL z) (haH : ∀ z ∈ s, 0 < aH z) :
    ContinuousOn (fun z => fhUnitCost B θ w q r (aL z) (aH z)) s ∧
      ContinuousOn (fun z => fhCostW B θ w q r (aL z) (aH z)) s ∧
      ContinuousOn (fun z => fhCostQ B θ w q r (aL z) (aH z)) s ∧
      ContinuousOn (fun z => fhCostR B θ w q r (aL z) (aH z)) s := by
  have hlin : ContinuousOn (fun z => w * aL z + q * aH z) s :=
    (continuousOn_const.mul haLc).add (continuousOn_const.mul haHc)
  have hne : ∀ z ∈ s, w * aL z + q * aH z ≠ 0 := fun z hz => by
    have := haL z hz; have := haH z hz; positivity
  have hp1 := hlin.rpow_const (p := θ) fun z hz => Or.inl (hne z hz)
  have hp2 := hlin.rpow_const (p := θ - 1) fun z hz => Or.inl (hne z hz)
  unfold fhUnitCost fhCostW fhCostQ fhCostR
  refine ⟨(continuousOn_const.mul hp1).mul continuousOn_const,
    (((continuousOn_const.mul continuousOn_const).mul hp2).mul haLc).mul continuousOn_const,
    (((continuousOn_const.mul continuousOn_const).mul hp2).mul haHc).mul continuousOn_const,
    ((continuousOn_const.mul continuousOn_const).mul hp1).mul continuousOn_const⟩

/-- Feenstra, (4.13), p. 114: with Home producing the activities `[z*, 1]` in quantities `x(z)`,
factor-market clearing (`L = ∫ c_w x`, `H = ∫ c_q x`, `K = ∫ c_r x`, Shephard's lemma) and GDP
`Y = ∫ c x`, labour earns the share `θ` and capital `1 − θ`: `wL + qH = θY`, `rK = (1−θ)Y`,
hence `(wL + qH)(1 − θ)/θ = rK`. -/
theorem equation_4_13 {B θ w q r zs L H K Y : ℝ} {aL aH x : ℝ → ℝ} (hθ : 0 < θ) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (hzs : zs ≤ 1) (haLc : ContinuousOn aL (Icc zs 1))
    (haHc : ContinuousOn aH (Icc zs 1)) (hxc : ContinuousOn x (Icc zs 1))
    (haL : ∀ z ∈ Icc zs 1, 0 < aL z) (haH : ∀ z ∈ Icc zs 1, 0 < aH z)
    (hL : L = ∫ z in zs..1, fhCostW B θ w q r (aL z) (aH z) * x z)
    (hH : H = ∫ z in zs..1, fhCostQ B θ w q r (aL z) (aH z) * x z)
    (hK : K = ∫ z in zs..1, fhCostR B θ w q r (aL z) (aH z) * x z)
    (hY : Y = ∫ z in zs..1, fhUnitCost B θ w q r (aL z) (aH z) * x z) :
    w * L + q * H = θ * Y ∧ r * K = (1 - θ) * Y ∧ (w * L + q * H) / θ * (1 - θ) = r * K := by
  obtain ⟨hc, hcw, hcq, hcr⟩ := fhUnitCost_continuousOn (B := B) (θ := θ) (r := r) hw hq haLc
    haHc haL haH
  have iW : IntervalIntegrable (fun z => w * (fhCostW B θ w q r (aL z) (aH z) * x z))
      MeasureTheory.volume zs 1 := ((hcw.mul hxc).intervalIntegrable_of_Icc hzs).const_mul w
  have iQ : IntervalIntegrable (fun z => q * (fhCostQ B θ w q r (aL z) (aH z) * x z))
      MeasureTheory.volume zs 1 := ((hcq.mul hxc).intervalIntegrable_of_Icc hzs).const_mul q
  have hlab : w * L + q * H = θ * Y := by
    rw [hL, hH, hY, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add iW iQ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hzs] at hz
    have hs : 0 < w * aL z + q * aH z := by
      have := haL z hz; have := haH z hz; positivity
    have := fhUnitCost_labourShare (B := B) (θ := θ) (r := r) hs
    linear_combination (x z) * this
  have hcap : r * K = (1 - θ) * Y := by
    rw [hK, hY, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [← mul_assoc, fhUnitCost_capitalShare hr, mul_assoc]
  refine ⟨hlab, hcap, ?_⟩
  rw [hlab, hcap]
  field_simp

/-- Feenstra, p. 115: by (4.13), at fixed wages and labour endowments the rental is
`r = (1 − θ)(wL + qH)/(θK)`, so a capital outflow `K' < K` raises it (`r < r'`); applied
abroad with `K* < K*'`, the inflow lowers `r*`. -/
theorem equation_4_13_rental_rises {θ w q L H r r' K K' : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hwage : 0 < w * L + q * H) (hK' : 0 < K') (hKK : K' < K)
    (e : (w * L + q * H) / θ * (1 - θ) = r * K) (e' : (w * L + q * H) / θ * (1 - θ) = r' * K') :
    r < r' := by
  have hpos : 0 < (w * L + q * H) / θ * (1 - θ) := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hr' : 0 < r' := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

end Feenstra.IntermediateInputs
