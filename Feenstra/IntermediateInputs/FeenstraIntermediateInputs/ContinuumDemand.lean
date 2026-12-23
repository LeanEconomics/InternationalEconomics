/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIntermediateInputs.ContinuumInputs

/-!
# A continuum of inputs: relative labour demand and a capital flow (Feenstra, Ch. 4, pp. 114–117)

With the Cobb–Douglas final good (4.10), spending on input `z` is `α(z)E`, so `x(z) = α(z)E/c(z)`.
Write `k = a_H/a_L` and `ρ = q/w`. Then Home's relative demand (4.12) over its range `[z*, 1]` is

  `D(z*) = ∫_{z*}^1 α k/(1 + ρk) / ∫_{z*}^1 α/(1 + ρk)` (`fhRelDemand α k ρ z* 1`),

and Foreign's is the same over `[0, z*]` (`fhRelDemand α k ρ* 0 z*`); `E`, `θ`, `B` and `r` cancel,
so input prices (footnote 12) do not move the relative demand.

* (4.12) from Shephard's lemma (`equation_4_12`).
* `D` is strictly decreasing in the relative wage `q/w` (`equation_4_12_strictAnti_relWage`), by
  reweighting: the new weights are the old ones times an increasing function of `k`.
* `D` rises when Home's range contracts from below (`equation_4_12_strictMono_cutoff`), and `D*`
  rises when Foreign's range expands at the top (`equation_4_12_foreign_strictMono_cutoff`).
* p. 115, a capital flow at fixed wages: `r` up, `r*` down raises the cutoff
  (`fhCapitalFlow_cutoff_rises`), and both relative demands shift out (`fhCapitalFlow_firstRound`).
  p. 117: any rise in the activity-independent factor of `c/c*` does the same (`fh_cutoff_rises`),
  e.g. faster technical progress abroad (`fhForeignProgress_cutoff_rises`).
* p. 116, the final equilibrium: the book asserts that `q/w` rises in both countries. What follows
  from market clearing with fixed labour endowments: `q/w` rises at Home iff the cutoff rises, and
  likewise abroad (`fhCapitalFlow_relWages_move_together`). So relative wages always move together
  in the two countries. Whether the cutoff rises in the final equilibrium is not derived in the
  book (cited to Feenstra and Hanson 1996) and is not proved here.
* `fhRelDemand_hyps_instance`: `α = 1`, `k(z) = 1 + z` satisfy the regularity hypotheses.
-/

namespace Feenstra.IntermediateInputs

open Set

/-- Feenstra, (4.12), p. 114, in the reduced form: the relative demand for skilled labour over
the activities `[a, b]`, `∫ α k/(1 + ρk) / ∫ α/(1 + ρk)`, with `ρ = q/w` and `k = a_H/a_L`. -/
noncomputable def fhRelDemand (α k : ℝ → ℝ) (ρ a b : ℝ) : ℝ :=
  (∫ z in a..b, α z * k z / (1 + ρ * k z)) / ∫ z in a..b, α z / (1 + ρ * k z)

/-- Continuity of the two integrands of (4.12). -/
theorem fhWeight_continuousOn {α k : ℝ → ℝ} {ρ : ℝ} {s : Set ℝ} (hα : ContinuousOn α s)
    (hk : ContinuousOn k s) (hk0 : ∀ z ∈ s, 0 ≤ k z) (hρ : 0 ≤ ρ) :
    ContinuousOn (fun z => α z * k z / (1 + ρ * k z)) s ∧
      ContinuousOn (fun z => α z / (1 + ρ * k z)) s := by
  have hd : ContinuousOn (fun z => 1 + ρ * k z) s :=
    continuousOn_const.add (continuousOn_const.mul hk)
  have hne : ∀ z ∈ s, 1 + ρ * k z ≠ 0 := fun z hz => by
    have := hk0 z hz; positivity
  exact ⟨(hα.mul hk).div hd hne, hα.div hd hne⟩

/-- The pointwise form of (4.12): with `x = αE/c`, the skilled-labour demand of activity `z` is
`c_q x = (θE/w) · α k/(1 + ρk)`. -/
theorem fh_costQ_mul_demand {B θ w q r aL aH α E : ℝ} (hB : 0 < B) (hw : 0 < w) (hq : 0 < q)
    (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) :
    fhCostQ B θ w q r aL aH * (α * E / fhUnitCost B θ w q r aL aH) =
      θ * E / w * (α * (aH / aL) / (1 + q / w * (aH / aL))) := by
  have hs : 0 < w * aL + q * aH := by positivity
  unfold fhCostQ fhUnitCost
  rw [Real.rpow_sub_one hs.ne']
  have : 0 < (w * aL + q * aH) ^ θ := Real.rpow_pos_of_pos hs θ
  have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  field_simp

/-- The pointwise form of (4.12): with `x = αE/c`, the unskilled-labour demand of activity `z`
is `c_w x = (θE/w) · α/(1 + ρk)`. -/
theorem fh_costW_mul_demand {B θ w q r aL aH α E : ℝ} (hB : 0 < B) (hw : 0 < w) (hq : 0 < q)
    (hr : 0 < r) (haL : 0 < aL) (haH : 0 < aH) :
    fhCostW B θ w q r aL aH * (α * E / fhUnitCost B θ w q r aL aH) =
      θ * E / w * (α / (1 + q / w * (aH / aL))) := by
  have hs : 0 < w * aL + q * aH := by positivity
  unfold fhCostW fhUnitCost
  rw [Real.rpow_sub_one hs.ne']
  have : 0 < (w * aL + q * aH) ^ θ := Real.rpow_pos_of_pos hs θ
  have : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  field_simp

/-- Feenstra, (4.12), p. 114: with Cobb–Douglas spending `x(z) = α(z)E/c(z)` (4.10), Home's
relative demand `∫_{z*}^1 (∂c/∂q) x / ∫_{z*}^1 (∂c/∂w) x` equals `fhRelDemand α k (q/w) z* 1`
with `k = a_H/a_L`; it depends on factor prices only through `q/w`. -/
theorem equation_4_12 {B θ w q r E zs : ℝ} {α aL aH : ℝ → ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (hE : 0 < E) (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hzs : zs ≤ 1)
    (haL : ∀ z ∈ Icc zs 1, 0 < aL z) (haH : ∀ z ∈ Icc zs 1, 0 < aH z) :
    (∫ z in zs..1, fhCostQ B θ w q r (aL z) (aH z) *
        (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) /
      (∫ z in zs..1, fhCostW B θ w q r (aL z) (aH z) *
        (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) =
      fhRelDemand α (fun z => aH z / aL z) (q / w) zs 1 := by
  have e1 : (∫ z in zs..1, fhCostQ B θ w q r (aL z) (aH z) *
      (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) =
      ∫ z in zs..1, θ * E / w * (α z * (aH z / aL z) / (1 + q / w * (aH z / aL z))) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hzs] at hz
    exact fh_costQ_mul_demand hB hw hq hr (haL z hz) (haH z hz)
  have e2 : (∫ z in zs..1, fhCostW B θ w q r (aL z) (aH z) *
      (α z * E / fhUnitCost B θ w q r (aL z) (aH z))) =
      ∫ z in zs..1, θ * E / w * (α z / (1 + q / w * (aH z / aL z))) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hzs] at hz
    exact fh_costW_mul_demand hB hw hq hr (haL z hz) (haH z hz)
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Positivity of the denominator of (4.12) on a nondegenerate interval. -/
theorem fhRelDemand_denom_pos {α k : ℝ → ℝ} {ρ a b : ℝ} (hab : a < b)
    (hα : ContinuousOn α (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hαpos : ∀ z ∈ Icc a b, 0 < α z) (hk0 : ∀ z ∈ Icc a b, 0 ≤ k z) (hρ : 0 ≤ ρ) :
    0 < ∫ z in a..b, α z / (1 + ρ * k z) := by
  refine intervalIntegral.integral_pos hab (fhWeight_continuousOn hα hk hk0 hρ).2
    (fun z hz => ?_) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
  · have := hαpos z (Ioc_subset_Icc_self hz); have := hk0 z (Ioc_subset_Icc_self hz)
    positivity
  · have := hαpos a ⟨le_rfl, hab.le⟩; have := hk0 a ⟨le_rfl, hab.le⟩
    positivity

/-- Feenstra, p. 114 (Figure 4.6): the relative demand (4.12) is strictly decreasing in the
relative wage `ρ = q/w`, for any positive continuous weights `α` and any continuous `k ≥ 0` that
is not constant on the range of activities. -/
theorem equation_4_12_strictAnti_relWage {α k : ℝ → ℝ} {ρ1 ρ2 a b : ℝ} (hab : a < b)
    (hα : ContinuousOn α (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hαpos : ∀ z ∈ Icc a b, 0 < α z) (hk0 : ∀ z ∈ Icc a b, 0 ≤ k z) (hρ1 : 0 ≤ ρ1)
    (hρ : ρ1 < ρ2) (hnc : ∃ z1 ∈ Icc a b, ∃ z2 ∈ Icc a b, k z1 ≠ k z2) :
    fhRelDemand α k ρ2 a b < fhRelDemand α k ρ1 a b := by
  have hρ2 : 0 ≤ ρ2 := by linarith
  obtain ⟨cf1, cg1⟩ := fhWeight_continuousOn hα hk hk0 hρ1
  obtain ⟨cf2, cg2⟩ := fhWeight_continuousOn hα hk hk0 hρ2
  have hM1 := fhRelDemand_denom_pos hab hα hk hαpos hk0 hρ1
  have hM2 := fhRelDemand_denom_pos hab hα hk hαpos hk0 hρ2
  set N1 := ∫ z in a..b, α z * k z / (1 + ρ1 * k z)
  set M1 := ∫ z in a..b, α z / (1 + ρ1 * k z)
  set N2 := ∫ z in a..b, α z * k z / (1 + ρ2 * k z)
  set M2 := ∫ z in a..b, α z / (1 + ρ2 * k z)
  set m := N2 / M2 with hm
  have hN2 : 0 ≤ N2 := intervalIntegral.integral_nonneg hab.le fun z hz => by
    have := hαpos z hz; have := hk0 z hz; positivity
  have hm0 : 0 ≤ m := div_nonneg hN2 hM2.le
  set h := (1 + ρ2 * m) / (1 + ρ1 * m)
  set G := fun z => α z * (ρ2 - ρ1) * (k z - m) ^ 2 /
    ((1 + ρ1 * k z) * (1 + ρ2 * k z) * (1 + ρ1 * m))
  have hG : ∀ z ∈ Icc a b, G z = (α z * k z / (1 + ρ1 * k z) - m * (α z / (1 + ρ1 * k z))) -
      h * (α z * k z / (1 + ρ2 * k z) - m * (α z / (1 + ρ2 * k z))) := by
    intro z hz
    have := hk0 z hz
    have : 0 < 1 + ρ1 * k z := by positivity
    have : 0 < 1 + ρ2 * k z := by positivity
    have : 0 < 1 + ρ1 * m := by positivity
    simp only [G, h]
    field_simp
    ring
  have iab := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) =>
    hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have hint : ∫ z in a..b, G z = (N1 - m * M1) - h * (N2 - m * M2) := by
    rw [intervalIntegral.integral_congr (g := fun z => (α z * k z / (1 + ρ1 * k z) -
      m * (α z / (1 + ρ1 * k z))) - h * (α z * k z / (1 + ρ2 * k z) -
      m * (α z / (1 + ρ2 * k z)))) (fun z hz => by rw [Set.uIcc_of_le hab.le] at hz; exact hG z hz)]
    rw [intervalIntegral.integral_sub ((iab cf1).sub ((iab cg1).const_mul m))
        (((iab cf2).sub ((iab cg2).const_mul m)).const_mul h),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (iab cf1)
        ((iab cg1).const_mul m), intervalIntegral.integral_sub (iab cf2) ((iab cg2).const_mul m),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hGpos : 0 < ∫ z in a..b, G z := by
    have hGc : ContinuousOn G (Icc a b) := by
      have hd1 : ContinuousOn (fun z => 1 + ρ1 * k z) (Icc a b) :=
        continuousOn_const.add (continuousOn_const.mul hk)
      have hd2 : ContinuousOn (fun z => 1 + ρ2 * k z) (Icc a b) :=
        continuousOn_const.add (continuousOn_const.mul hk)
      refine ((hα.mul continuousOn_const).mul ((hk.sub continuousOn_const).pow 2)).div
        ((hd1.mul hd2).mul continuousOn_const) fun z hz => ?_
      have := hk0 z hz
      have : 0 < 1 + ρ1 * m := by positivity
      positivity
    have hGnn : ∀ z ∈ Icc a b, 0 ≤ G z := fun z hz => by
      have := hαpos z hz; have := hk0 z hz
      have : 0 ≤ ρ2 - ρ1 := by linarith
      have : 0 < 1 + ρ1 * m := by positivity
      simp only [G]
      positivity
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := hnc
    have hex : ∃ c ∈ Icc a b, k c ≠ m := by
      by_cases h1 : k z1 = m
      · exact ⟨z2, hz2, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨z1, hz1, h1⟩
    obtain ⟨c, hc, hkc⟩ := hex
    refine intervalIntegral.integral_pos hab hGc (fun z hz => hGnn z (Ioc_subset_Icc_self hz))
      ⟨c, hc, ?_⟩
    have := hαpos c hc; have := hk0 c hc
    have : 0 < ρ2 - ρ1 := by linarith
    have : 0 < 1 + ρ1 * m := by positivity
    have : 0 < (k c - m) ^ 2 := by positivity
    simp only [G]
    positivity
  have hz : N2 - m * M2 = 0 := by rw [hm, div_mul_cancel₀ N2 hM2.ne']; ring
  rw [hz, mul_zero, sub_zero] at hint
  have key : m < N1 / M1 := by
    rw [lt_div_iff₀ hM1]
    linarith
  exact key

/-- Feenstra, p. 116 (Figure 4.8): Home's relative demand (4.12) rises when its range of
activities contracts from `[z₁, b]` to `[z₂, b]` (`z₁ < z₂`), if `k` is strictly increasing: the
activities given up are less skill intensive than all those kept. -/
theorem equation_4_12_strictMono_cutoff {α k : ℝ → ℝ} {ρ z1 z2 b : ℝ} (h12 : z1 < z2)
    (h2b : z2 < b) (hα : ContinuousOn α (Icc z1 b)) (hk : ContinuousOn k (Icc z1 b))
    (hαpos : ∀ z ∈ Icc z1 b, 0 < α z) (hk0 : ∀ z ∈ Icc z1 b, 0 ≤ k z) (hρ : 0 ≤ ρ)
    (hkm : StrictMonoOn k (Icc z1 b)) :
    fhRelDemand α k ρ z1 b < fhRelDemand α k ρ z2 b := by
  have sA : Icc z1 z2 ⊆ Icc z1 b := Icc_subset_Icc le_rfl h2b.le
  have sB : Icc z2 b ⊆ Icc z1 b := Icc_subset_Icc h12.le le_rfl
  obtain ⟨cf, cg⟩ := fhWeight_continuousOn hα hk hk0 hρ
  have iA := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc z1 b)) =>
    (hf.mono sA).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h12.le
  have iB := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc z1 b)) =>
    (hf.mono sB).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h2b.le
  have hMB := fhRelDemand_denom_pos h2b (hα.mono sB) (hk.mono sB) (fun z hz => hαpos z (sB hz))
    (fun z hz => hk0 z (sB hz)) hρ
  have hMA := fhRelDemand_denom_pos h12 (hα.mono sA) (hk.mono sA) (fun z hz => hαpos z (sA hz))
    (fun z hz => hk0 z (sA hz)) hρ
  set NA := ∫ z in z1..z2, α z * k z / (1 + ρ * k z)
  set MA := ∫ z in z1..z2, α z / (1 + ρ * k z)
  set NB := ∫ z in z2..b, α z * k z / (1 + ρ * k z)
  set MB := ∫ z in z2..b, α z / (1 + ρ * k z)
  set m := NB / MB with hm
  have hz2b : z2 ∈ Icc z1 b := ⟨h12.le, h2b.le⟩
  -- the mean over the kept range is at least `k z₂`
  have hmk : k z2 ≤ m := by
    have h0 : 0 ≤ ∫ z in z2..b, (α z * k z / (1 + ρ * k z) - k z2 * (α z / (1 + ρ * k z))) := by
      refine intervalIntegral.integral_nonneg h2b.le fun z hz => ?_
      have hzI := sB hz
      have := hαpos z hzI; have := hk0 z hzI
      have hkz : k z2 ≤ k z := hkm.monotoneOn hz2b hzI hz.1
      have : 0 < 1 + ρ * k z := by positivity
      rw [show α z * k z / (1 + ρ * k z) - k z2 * (α z / (1 + ρ * k z)) =
        α z / (1 + ρ * k z) * (k z - k z2) by ring]
      exact mul_nonneg (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub (iB cf) ((iB cg).const_mul _),
      intervalIntegral.integral_const_mul] at h0
    rw [hm, le_div_iff₀ hMB]
    linarith
  -- the activities given up have below-mean skill intensity
  have hA : NA < m * MA := by
    have h0 : 0 < ∫ z in z1..z2, (m * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z)) := by
      have hcont : ContinuousOn (fun z => m * (α z / (1 + ρ * k z)) -
          α z * k z / (1 + ρ * k z)) (Icc z1 z2) :=
        ((continuousOn_const.mul cg).sub cf).mono sA
      refine intervalIntegral.integral_pos h12 hcont (fun z hz => ?_) ⟨z1, ⟨le_rfl, h12.le⟩, ?_⟩
      · have hzI := sA (Ioc_subset_Icc_self hz)
        have := hαpos z hzI; have := hk0 z hzI
        have hkz : k z ≤ k z2 := hkm.monotoneOn hzI hz2b hz.2
        have : 0 < 1 + ρ * k z := by positivity
        rw [show m * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z) =
          α z / (1 + ρ * k z) * (m - k z) by ring]
        exact mul_nonneg (by positivity) (by linarith)
      · have hz1I : z1 ∈ Icc z1 b := ⟨le_rfl, (h12.trans h2b).le⟩
        have := hαpos z1 hz1I; have := hk0 z1 hz1I
        have hkz : k z1 < k z2 := hkm hz1I hz2b h12
        have : 0 < 1 + ρ * k z1 := by positivity
        rw [show m * (α z1 / (1 + ρ * k z1)) - α z1 * k z1 / (1 + ρ * k z1) =
          α z1 / (1 + ρ * k z1) * (m - k z1) by ring]
        exact mul_pos (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub ((iA cg).const_mul _) (iA cf),
      intervalIntegral.integral_const_mul] at h0
    linarith
  have eN : (∫ z in z1..b, α z * k z / (1 + ρ * k z)) = NA + NB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cf) (iB cf)).symm
  have eM : (∫ z in z1..b, α z / (1 + ρ * k z)) = MA + MB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cg) (iB cg)).symm
  unfold fhRelDemand
  rw [eN, eM, div_lt_iff₀ (by linarith)]
  have : NB = m * MB := by rw [hm, div_mul_cancel₀ NB hMB.ne']
  change NA + NB < m * (MA + MB)
  rw [this]
  linarith

/-- Feenstra, p. 116 (Figure 4.8): Foreign's relative demand rises when its range of
activities expands from `[a, z₁]` to `[a, z₂]` (`z₁ < z₂`), if `k` is strictly increasing: the
added activities are more skill intensive than all those already done there. -/
theorem equation_4_12_foreign_strictMono_cutoff {α k : ℝ → ℝ} {ρ a z1 z2 : ℝ} (ha1 : a < z1)
    (h12 : z1 < z2) (hα : ContinuousOn α (Icc a z2)) (hk : ContinuousOn k (Icc a z2))
    (hαpos : ∀ z ∈ Icc a z2, 0 < α z) (hk0 : ∀ z ∈ Icc a z2, 0 ≤ k z) (hρ : 0 ≤ ρ)
    (hkm : StrictMonoOn k (Icc a z2)) :
    fhRelDemand α k ρ a z1 < fhRelDemand α k ρ a z2 := by
  have sA : Icc a z1 ⊆ Icc a z2 := Icc_subset_Icc le_rfl h12.le
  have sB : Icc z1 z2 ⊆ Icc a z2 := Icc_subset_Icc ha1.le le_rfl
  obtain ⟨cf, cg⟩ := fhWeight_continuousOn hα hk hk0 hρ
  have iA := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a z2)) =>
    (hf.mono sA).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ha1.le
  have iB := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a z2)) =>
    (hf.mono sB).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h12.le
  have hMA := fhRelDemand_denom_pos ha1 (hα.mono sA) (hk.mono sA) (fun z hz => hαpos z (sA hz))
    (fun z hz => hk0 z (sA hz)) hρ
  have hMB := fhRelDemand_denom_pos h12 (hα.mono sB) (hk.mono sB) (fun z hz => hαpos z (sB hz))
    (fun z hz => hk0 z (sB hz)) hρ
  set NA := ∫ z in a..z1, α z * k z / (1 + ρ * k z)
  set MA := ∫ z in a..z1, α z / (1 + ρ * k z)
  set NB := ∫ z in z1..z2, α z * k z / (1 + ρ * k z)
  set MB := ∫ z in z1..z2, α z / (1 + ρ * k z)
  set m := NA / MA with hm
  have hz1I : z1 ∈ Icc a z2 := ⟨ha1.le, h12.le⟩
  -- the mean over the old range is at most `k z₁`
  have hmk : m ≤ k z1 := by
    have h0 : 0 ≤ ∫ z in a..z1, (k z1 * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z)) := by
      refine intervalIntegral.integral_nonneg ha1.le fun z hz => ?_
      have hzI := sA hz
      have := hαpos z hzI; have := hk0 z hzI
      have hkz : k z ≤ k z1 := hkm.monotoneOn hzI hz1I hz.2
      have : 0 < 1 + ρ * k z := by positivity
      rw [show k z1 * (α z / (1 + ρ * k z)) - α z * k z / (1 + ρ * k z) =
        α z / (1 + ρ * k z) * (k z1 - k z) by ring]
      exact mul_nonneg (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub ((iA cg).const_mul _) (iA cf),
      intervalIntegral.integral_const_mul] at h0
    rw [hm, div_le_iff₀ hMA]
    linarith
  -- the added activities have above-mean skill intensity
  have hB : m * MB < NB := by
    have h0 : 0 < ∫ z in z1..z2, (α z * k z / (1 + ρ * k z) - m * (α z / (1 + ρ * k z))) := by
      have hcont : ContinuousOn (fun z => α z * k z / (1 + ρ * k z) -
          m * (α z / (1 + ρ * k z))) (Icc z1 z2) :=
        (cf.sub (continuousOn_const.mul cg)).mono sB
      refine intervalIntegral.integral_pos h12 hcont (fun z hz => ?_) ⟨z2, ⟨h12.le, le_rfl⟩, ?_⟩
      · have hzI := sB (Ioc_subset_Icc_self hz)
        have := hαpos z hzI; have := hk0 z hzI
        have hkz : k z1 < k z := hkm hz1I hzI hz.1
        have : 0 < 1 + ρ * k z := by positivity
        rw [show α z * k z / (1 + ρ * k z) - m * (α z / (1 + ρ * k z)) =
          α z / (1 + ρ * k z) * (k z - m) by ring]
        exact mul_nonneg (by positivity) (by linarith)
      · have hz2I : z2 ∈ Icc a z2 := ⟨(ha1.trans h12).le, le_rfl⟩
        have := hαpos z2 hz2I; have := hk0 z2 hz2I
        have hkz : k z1 < k z2 := hkm hz1I hz2I h12
        have : 0 < 1 + ρ * k z2 := by positivity
        rw [show α z2 * k z2 / (1 + ρ * k z2) - m * (α z2 / (1 + ρ * k z2)) =
          α z2 / (1 + ρ * k z2) * (k z2 - m) by ring]
        exact mul_pos (by positivity) (by linarith)
    rw [intervalIntegral.integral_sub (iB cf) ((iB cg).const_mul _),
      intervalIntegral.integral_const_mul] at h0
    linarith
  have eN : (∫ z in a..z2, α z * k z / (1 + ρ * k z)) = NA + NB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cf) (iB cf)).symm
  have eM : (∫ z in a..z2, α z / (1 + ρ * k z)) = MA + MB :=
    (intervalIntegral.integral_add_adjacent_intervals (iA cg) (iB cg)).symm
  unfold fhRelDemand
  rw [eN, eM, lt_div_iff₀ (by linarith)]
  have : NA = m * MA := by rw [hm, div_mul_cancel₀ NA hMA.ne']
  change NA / MA * (MA + MB) < NA + NB
  rw [← hm, this]
  linarith

/-- Feenstra, pp. 115 and 117: any change that raises the activity-independent factor
`B r^{1−θ}/(B* r*^{1−θ})` of `c/c*` at unchanged wages raises the cutoff, `z* < z'`. This covers a
capital flow, faster capital growth abroad, or faster technical progress abroad (a fall in
`B*`, i.e. a rise in `A*`), which the book says have the same comparative statics. -/
theorem fh_cutoff_rises {B Bs B' Bs' θ w q r ws qs rs r' rs' zs zs' : ℝ}
    {aL aH : ℝ → ℝ} (hB : 0 < B) (hBs : 0 < Bs) (hBs' : 0 < Bs') (hθ0 : 0 < θ)
    (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs)
    (hrs' : 0 < rs') (h411 : q / w < qs / ws)
    (hup : B * r ^ (1 - θ) / (Bs * rs ^ (1 - θ)) < B' * r' ^ (1 - θ) / (Bs' * rs' ^ (1 - θ)))
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hzs' : zs' ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B' θ w q r' (aL zs') (aH zs') =
      fhUnitCost Bs' θ ws qs rs' (aL zs') (aH zs')) :
    zs < zs' := by
  have hA := fh_relCost_strictAntiOn hB hBs hθ0 hw hq hr hws hqs hrs h411 haL haH hk
  have hp := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have hp' := fhUnitCost_pos (θ := θ) hBs' hws hqs hrs' (haL zs' hzs') (haH zs' hzs')
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hp.ne']
  have h1' : fhRelCost B' Bs' θ w q r' ws qs rs' aL aH zs' = 1 := by
    unfold fhRelCost; rw [hcross', div_self hp'.ne']
  have hlt : fhRelCost B Bs θ w q r ws qs rs aL aH zs' <
      fhRelCost B' Bs' θ w q r' ws qs rs' aL aH zs' := by
    unfold fhRelCost
    rw [fh_relCost_eq hBs hw hq hws hqs hrs (haL zs' hzs') (haH zs' hzs'),
      fh_relCost_eq hBs' hw hq hws hqs hrs' (haL zs' hzs') (haH zs' hzs')]
    have hg : 0 < ((w + q * (aH zs' / aL zs')) / (ws + qs * (aH zs' / aL zs'))) ^ θ := by
      have := div_pos (haH zs' hzs') (haL zs' hzs')
      exact Real.rpow_pos_of_pos (by positivity) θ
    exact mul_lt_mul_of_pos_right hup hg
  rw [h1', ← h1] at hlt
  exact (hA.lt_iff_gt hzs' hzs).1 hlt

/-- Feenstra, p. 117: faster technical progress abroad (Hicks-neutral, `A*` rises so `B*` falls
to `B*' < B*`) at unchanged factor prices raises the cutoff, as a capital flow does. -/
theorem fhForeignProgress_cutoff_rises {B Bs Bs' θ w q r ws qs rs zs zs' : ℝ}
    {aL aH : ℝ → ℝ} (hB : 0 < B) (hBs' : 0 < Bs') (hBB : Bs' < Bs) (hθ0 : 0 < θ)
    (hw : 0 < w) (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs : 0 < rs)
    (h411 : q / w < qs / ws)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hzs' : zs' ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B θ w q r (aL zs') (aH zs') =
      fhUnitCost Bs' θ ws qs rs (aL zs') (aH zs')) :
    zs < zs' := by
  have p1 : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
  have p2 : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
  have hBs : 0 < Bs := hBs'.trans hBB
  refine fh_cutoff_rises hB hBs hBs' hθ0 hw hq hr hws hqs hrs hrs h411 ?_
    haL haH hk hzs hzs' hcross hcross'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : B * r ^ (1 - θ) * rs ^ (1 - θ) * Bs' < B * r ^ (1 - θ) * rs ^ (1 - θ) * Bs :=
    mul_lt_mul_of_pos_left hBB (by positivity)
  linarith

/-- Feenstra, p. 115 (Figure 4.7): at unchanged wages, a capital flow from Home to Foreign that
raises `r` to `r'` and lowers `r*` to `r*'` raises `c/c*` for every activity, so the crossing moves
up: the new cutoff `z'` exceeds `z*` (with (4.11) and `k` strictly increasing). -/
theorem fhCapitalFlow_cutoff_rises {B Bs θ w q r r' ws qs rs rs' zs zs' : ℝ}
    {aL aH : ℝ → ℝ} (hB : 0 < B) (hBs : 0 < Bs) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs' : 0 < rs')
    (h411 : q / w < qs / ws) (hrr : r < r') (hrsrs : rs' < rs)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1)) (hzs : zs ∈ Icc (0 : ℝ) 1)
    (hzs' : zs' ∈ Icc (0 : ℝ) 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B θ w q r' (aL zs') (aH zs') =
      fhUnitCost Bs θ ws qs rs' (aL zs') (aH zs')) :
    zs < zs' := by
  have hrs : 0 < rs := hrs'.trans hrsrs
  have h1θ : 0 < 1 - θ := by linarith
  have hA := fh_relCost_strictAntiOn hB hBs hθ0 hw hq hr hws hqs hrs h411 haL haH hk
  have hp := fhUnitCost_pos (θ := θ) hBs hws hqs hrs (haL zs hzs) (haH zs hzs)
  have hp' := fhUnitCost_pos (θ := θ) hBs hws hqs hrs' (haL zs' hzs') (haH zs' hzs')
  have h1 : fhRelCost B Bs θ w q r ws qs rs aL aH zs = 1 := by
    unfold fhRelCost; rw [hcross, div_self hp.ne']
  have h1' : fhRelCost B Bs θ w q r' ws qs rs' aL aH zs' = 1 := by
    unfold fhRelCost; rw [hcross', div_self hp'.ne']
  have hlt : fhRelCost B Bs θ w q r ws qs rs aL aH zs' <
      fhRelCost B Bs θ w q r' ws qs rs' aL aH zs' := by
    unfold fhRelCost
    rw [fh_relCost_eq hBs hw hq hws hqs hrs (haL zs' hzs') (haH zs' hzs'),
      fh_relCost_eq hBs hw hq hws hqs hrs' (haL zs' hzs') (haH zs' hzs')]
    have hg : 0 < ((w + q * (aH zs' / aL zs')) / (ws + qs * (aH zs' / aL zs'))) ^ θ := by
      have := div_pos (haH zs' hzs') (haL zs' hzs')
      exact Real.rpow_pos_of_pos (by positivity) θ
    refine mul_lt_mul_of_pos_right ?_ hg
    have e1 : r ^ (1 - θ) < r' ^ (1 - θ) := Real.rpow_lt_rpow hr.le hrr h1θ
    have e2 : rs' ^ (1 - θ) < rs ^ (1 - θ) := Real.rpow_lt_rpow hrs'.le hrsrs h1θ
    have p1 : 0 < r ^ (1 - θ) := Real.rpow_pos_of_pos hr _
    have p2 : 0 < rs' ^ (1 - θ) := Real.rpow_pos_of_pos hrs' _
    have p3 : 0 < rs ^ (1 - θ) := Real.rpow_pos_of_pos hrs _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul e1 e2.le p2 (Real.rpow_pos_of_pos (hr.trans hrr) _).le
    nlinarith [mul_pos hB hBs]
  rw [h1'] at hlt
  rw [← h1] at hlt
  exact (hA.lt_iff_gt hzs' hzs).1 hlt

/-- Feenstra, pp. 115–116 (Figures 4.7–4.8), the first round of the capital flow at unchanged
wages: the cutoff rises from `z*` to `z'`, and at unchanged relative wages both Home's relative
demand (range `(z', 1]` instead of `(z*, 1]`) and Foreign's (range `[0, z')` instead of
`[0, z*)`) for skilled labour shift out. -/
theorem fhCapitalFlow_firstRound {B Bs θ w q r r' ws qs rs rs' zs zs' : ℝ}
    {aL aH α : ℝ → ℝ} (hB : 0 < B) (hBs : 0 < Bs) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : 0 < w)
    (hq : 0 < q) (hr : 0 < r) (hws : 0 < ws) (hqs : 0 < qs) (hrs' : 0 < rs')
    (h411 : q / w < qs / ws) (hrr : r < r') (hrsrs : rs' < rs)
    (haL : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aL z) (haH : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aH z)
    (hk : StrictMonoOn (fun z => aH z / aL z) (Icc 0 1))
    (hkc : ContinuousOn (fun z => aH z / aL z) (Icc 0 1)) (hα : ContinuousOn α (Icc 0 1))
    (hαpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < α z) (hzsI : zs ∈ Icc (0 : ℝ) 1)
    (hzsI' : zs' ∈ Icc (0 : ℝ) 1) (hzs : 0 < zs) (hzs' : zs' < 1)
    (hcross : fhUnitCost B θ w q r (aL zs) (aH zs) = fhUnitCost Bs θ ws qs rs (aL zs) (aH zs))
    (hcross' : fhUnitCost B θ w q r' (aL zs') (aH zs') =
      fhUnitCost Bs θ ws qs rs' (aL zs') (aH zs')) :
    zs < zs' ∧
      fhRelDemand α (fun z => aH z / aL z) (q / w) zs 1 <
        fhRelDemand α (fun z => aH z / aL z) (q / w) zs' 1 ∧
      fhRelDemand α (fun z => aH z / aL z) (qs / ws) 0 zs <
        fhRelDemand α (fun z => aH z / aL z) (qs / ws) 0 zs' := by
  have hlt : zs < zs' := fhCapitalFlow_cutoff_rises hB hBs hθ0 hθ1 hw hq hr hws hqs hrs' h411
    hrr hrsrs haL haH hk hzsI hzsI' hcross hcross'
  have hk0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ aH z / aL z := fun z hz =>
    (div_pos (haH z hz) (haL z hz)).le
  have hρ : 0 ≤ q / w := by positivity
  have hρs : 0 ≤ qs / ws := by positivity
  refine ⟨hlt, ?_, ?_⟩
  · have sb : Icc zs 1 ⊆ Icc 0 1 := Icc_subset_Icc hzs.le le_rfl
    exact equation_4_12_strictMono_cutoff hlt hzs' (hα.mono sb) (hkc.mono sb)
      (fun z hz => hαpos z (sb hz)) (fun z hz => hk0 z (sb hz)) hρ (hk.mono sb)
  · have sb : Icc 0 zs' ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hzs'.le
    exact equation_4_12_foreign_strictMono_cutoff hzs hlt (hα.mono sb) (hkc.mono sb)
      (fun z hz => hαpos z (sb hz)) (fun z hz => hk0 z (sb hz)) hρs (hk.mono sb)

/-- Feenstra, p. 116, the final equilibrium after the capital flow, stated with what market
clearing gives. With fixed labour endowments, Home's relative demand equals `H/L` before
(cutoff `z₀`, relative wage `ρ₀ = q/w`) and after (`z₁`, `ρ₁`), and Foreign's equals `H*/L*`
(relative wages `σ₀`, `σ₁`). Then the relative wage of skilled labour rises at Home iff the
cutoff rises, and the same holds abroad. So relative wages move in the same direction in both
countries, and both rise exactly when more activities are outsourced. The book asserts (citing
Feenstra and Hanson 1996) that the cutoff does rise in the final equilibrium; that step is not
derived here. -/
theorem fhCapitalFlow_relWages_move_together {α k : ℝ → ℝ} {z0 z1 ρ0 ρ1 σ0 σ1 HL HLs : ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hk : ContinuousOn k (Icc 0 1))
    (hαpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < α z) (hk0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ k z)
    (hkm : StrictMonoOn k (Icc 0 1)) (hz0 : z0 ∈ Ioo (0 : ℝ) 1) (hz1 : z1 ∈ Ioo (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ0) (hρ1 : 0 ≤ ρ1) (hσ0 : 0 ≤ σ0) (hσ1 : 0 ≤ σ1)
    (eH0 : fhRelDemand α k ρ0 z0 1 = HL) (eH1 : fhRelDemand α k ρ1 z1 1 = HL)
    (eF0 : fhRelDemand α k σ0 0 z0 = HLs) (eF1 : fhRelDemand α k σ1 0 z1 = HLs) :
    (z0 < z1 ↔ ρ0 < ρ1) ∧ (z0 < z1 ↔ σ0 < σ1) := by
  have homeAnti : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ρa ρb : ℝ, 0 ≤ ρa → ρa < ρb →
      fhRelDemand α k ρb z 1 < fhRelDemand α k ρa z 1 := by
    intro z hz ρa ρb ha hab
    have sb : Icc z 1 ⊆ Icc 0 1 := Icc_subset_Icc hz.1.le le_rfl
    refine equation_4_12_strictAnti_relWage hz.2 (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) ha hab
      ⟨z, ⟨le_rfl, hz.2.le⟩, 1, ⟨hz.2.le, le_rfl⟩, ?_⟩
    exact (hkm (sb ⟨le_rfl, hz.2.le⟩) (sb ⟨hz.2.le, le_rfl⟩) hz.2).ne
  have homeMono : ∀ za ∈ Ioo (0 : ℝ) 1, ∀ zb ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 ≤ ρ → za < zb →
      fhRelDemand α k ρ za 1 < fhRelDemand α k ρ zb 1 := by
    intro za ha zb hb ρ hρ hab
    have sb : Icc za 1 ⊆ Icc 0 1 := Icc_subset_Icc ha.1.le le_rfl
    exact equation_4_12_strictMono_cutoff hab hb.2 (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) hρ (hkm.mono sb)
  have forAnti : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ρa ρb : ℝ, 0 ≤ ρa → ρa < ρb →
      fhRelDemand α k ρb 0 z < fhRelDemand α k ρa 0 z := by
    intro z hz ρa ρb ha hab
    have sb : Icc 0 z ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hz.2.le
    refine equation_4_12_strictAnti_relWage hz.1 (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) ha hab
      ⟨0, ⟨le_rfl, hz.1.le⟩, z, ⟨hz.1.le, le_rfl⟩, ?_⟩
    exact (hkm (sb ⟨le_rfl, hz.1.le⟩) (sb ⟨hz.1.le, le_rfl⟩) hz.1).ne
  have forMono : ∀ za ∈ Ioo (0 : ℝ) 1, ∀ zb ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 ≤ ρ → za < zb →
      fhRelDemand α k ρ 0 za < fhRelDemand α k ρ 0 zb := by
    intro za ha zb hb ρ hρ hab
    have sb : Icc 0 zb ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hb.2.le
    exact equation_4_12_foreign_strictMono_cutoff ha.1 hab (hα.mono sb) (hk.mono sb)
      (fun y hy => hαpos y (sb hy)) (fun y hy => hk0 y (sb hy)) hρ (hkm.mono sb)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    push Not at hc
    have a1 := homeMono z0 hz0 z1 hz1 ρ0 hρ0 h
    have a2 : fhRelDemand α k ρ0 z1 1 ≤ fhRelDemand α k ρ1 z1 1 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (homeAnti z1 hz1 ρ1 ρ0 hρ1 hlt).le
      · rw [heq]
    linarith
  · by_contra hc
    push Not at hc
    have a1 := homeAnti z1 hz1 ρ0 ρ1 hρ0 h
    have a2 : fhRelDemand α k ρ0 z1 1 ≤ fhRelDemand α k ρ0 z0 1 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (homeMono z1 hz1 z0 hz0 ρ0 hρ0 hlt).le
      · rw [heq]
    linarith
  · by_contra hc
    push Not at hc
    have a1 := forMono z0 hz0 z1 hz1 σ0 hσ0 h
    have a2 : fhRelDemand α k σ0 0 z1 ≤ fhRelDemand α k σ1 0 z1 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (forAnti z1 hz1 σ1 σ0 hσ1 hlt).le
      · rw [heq]
    linarith
  · by_contra hc
    push Not at hc
    have a1 := forAnti z1 hz1 σ0 σ1 hσ0 h
    have a2 : fhRelDemand α k σ0 0 z1 ≤ fhRelDemand α k σ0 0 z0 := by
      rcases hc.lt_or_eq with hlt | heq
      · exact (forMono z1 hz1 z0 hz0 σ0 hσ0 hlt).le
      · rw [heq]
    linarith

/-- Non-vacuity of the regularity hypotheses of this module: `α = 1` (equal Cobb–Douglas
weights, `∫ α = 1`) and `k(z) = 1 + z` are continuous and positive on `[0,1]`, `k` strictly
increasing. -/
theorem fhRelDemand_hyps_instance :
    ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) ∧ ContinuousOn (fun z : ℝ => 1 + z) (Icc 0 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, (0 : ℝ) < 1) ∧ (∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + z) ∧
      StrictMonoOn (fun z : ℝ => 1 + z) (Icc 0 1) ∧ (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
  refine ⟨continuousOn_const, (continuous_const.add continuous_id).continuousOn,
    fun _ _ => one_pos, fun z hz => by linarith [hz.1], fun a _ b _ hab => by simpa using hab,
    by simp⟩

end Feenstra.IntermediateInputs
