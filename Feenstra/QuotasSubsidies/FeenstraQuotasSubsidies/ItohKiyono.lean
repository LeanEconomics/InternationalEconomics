/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RealExchangeRate.DFSStatic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Itoh–Kiyono: export subsidies in the Ricardian continuum

Feenstra, Chapter 8, "Many Goods", pp. 284–285, (8.23) and footnote 25, in the
Dornbusch–Fischer–Samuelson continuum (reused from Obstfeld–Rogoff `DFSStatic`: the schedule
`A(z) = a*(z)/a(z)` is `relProductivity a aS`, decreasing in `z`, Home exporting `[0, z̄)`).

* `equation_8_23`: the subsidised border condition `w a(z₁) - s = w* a*(z₁)` is equivalent to
  `w/w* - s/(w* a(z₁)) = a*(z₁)/a(z₁)`; `itohKiyono_direct_effect`: with `s > 0` the relative wage
  exceeds `A(z₁)`.
* `itohKiyono_afterTax_relWage`: the left side of (8.23) is the after-tax relative wage
  `(w - s/a(z₁))/w*`; `itohKiyono_afterTax_strictAnti`: it is strictly decreasing in `z₁`;
  `itohKiyono_uniform_lowers_afterTax`: a uniform subsidy that extends exports from `[0, z̄)` to
  `[0, z₁)`, `z₁ > z̄`, lowers the after-tax relative wage below its free-trade value `A(z̄)`.
* Targeted subsidy, with the minimal per-unit subsidy `itohKiyonoMinSubsidy` that keeps good `z`
  exported at Home's (raised) wage: `itohKiyono_noSubsidy_below` (no subsidy is needed on
  `[0, z₀]`, where `A(z₀) = w/w*`); `itohKiyono_gap` (footnote 25: goods with `A(z) < w/w*`,
  including those just below `z̄`, need a subsidy); `itohKiyono_targeted_price_gain` (unsubsidised
  exports gain `(w - w₀) a(z)` per unit, first order in the wage rise); and
  `itohKiyono_targeted_cost_secondOrder`: if `A` has slopes in `[-M, -m]`, `m > 0`, and the
  band `[z₀, z₁]` is chosen with `z₁ - z̄ ≤ (w - w₀)/w*`, the revenue cost
  `∫_{z₀}^{z₁} s(z) q(z) dz` is at most a constant times `(w - w₀)²`;
  `itohKiyono_linear_instance`: the slope hypotheses hold for `a = 1`, `a* = 2 - z`.

What is derived is the cost/benefit order of the targeted policy for a given rise in Home's
wage. That the general equilibrium wage indeed rises, and the welfare comparison itself (Itoh and
Kiyono 1987), are not derived in the book and are not formalised.
-/

namespace Feenstra.QuotasSubsidies

open Set MeasureTheory intervalIntegral ObstfeldRogoff.RealExchangeRate.DFSStatic

/-- Feenstra (8.23), p. 285: with `a(z₁) > 0` and `w* > 0`, the subsidised border condition
`[w a(z₁) - s] = w* a*(z₁)` is equivalent to `w/w* - s/(w* a(z₁)) = a*(z₁)/a(z₁)`. -/
theorem equation_8_23 {a1 aS1 w wS s : ℝ} (ha : 0 < a1) (hwS : 0 < wS) :
    w * a1 - s = wS * aS1 ↔ w / wS - s / (wS * a1) = aS1 / a1 := by
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- Feenstra p. 285: "the direct effect of an export subsidy is to raise the relative home
wage": under (8.23) with `s > 0`, `w/w* > a*(z₁)/a(z₁)`. -/
theorem itohKiyono_direct_effect {a1 aS1 w wS s : ℝ} (ha : 0 < a1) (hwS : 0 < wS) (hs : 0 < s)
    (h : w * a1 - s = wS * aS1) : aS1 / a1 < w / wS := by
  rw [(equation_8_23 ha hwS).1 h |>.symm]
  have : 0 < s / (wS * a1) := by positivity
  linarith

/-- Feenstra p. 285: the left side of (8.23) is the after-tax relative wage: with the subsidy
financed by a tax on labour, Home labour earns `w - s/a(z₁)`, and
`(w - s/a(z₁))/w* = a*(z₁)/a(z₁)`. -/
theorem itohKiyono_afterTax_relWage {a1 aS1 w wS s : ℝ} (ha : 0 < a1) (hwS : 0 < wS)
    (h : w * a1 - s = wS * aS1) : (w - s / a1) / wS = aS1 / a1 := by
  rw [← (equation_8_23 ha hwS).1 h]
  field_simp

/-- Feenstra p. 285: since the right side of (8.23) is decreasing in `z₁`, so is the after-tax
relative wage: as a function of the new border good, it is the schedule `A(z₁)`. -/
theorem itohKiyono_afterTax_strictAnti {a aS : ℝ → ℝ} (ha : StrictMonoOn a (Icc 0 1))
    (haS : StrictAntiOn aS (Icc 0 1)) (hapos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < a z)
    (haSpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aS z) :
    StrictAntiOn (relProductivity a aS) (Icc 0 1) :=
  relProductivity_strictAntiOn ha haS hapos haSpos

/-- Feenstra p. 285, the uniform subsidy: in free trade the border good `z̄` has
`w₀ a(z̄) = w₀* a*(z̄)`; a uniform subsidy `s` moves the border to `z₁ > z̄` with
`w₁ a(z₁) - s = w₁* a*(z₁)`. If `A = a*/a` is strictly decreasing, the after-tax relative wage
falls: `(w₁ - s/a(z₁))/w₁* < w₀/w₀*`. -/
theorem itohKiyono_uniform_lowers_afterTax {a aS : ℝ → ℝ} {zbar z1 w0 wS0 w1 wS1 s : ℝ}
    (hA : StrictAntiOn (relProductivity a aS) (Icc 0 1)) (hzbar : zbar ∈ Icc (0 : ℝ) 1)
    (hz1 : z1 ∈ Icc (0 : ℝ) 1) (hlt : zbar < z1) (ha0 : 0 < a zbar) (ha1 : 0 < a z1)
    (hwS0 : 0 < wS0) (hwS1 : 0 < wS1) (h0 : w0 * a zbar = wS0 * aS zbar)
    (h1 : w1 * a z1 - s = wS1 * aS z1) : (w1 - s / a z1) / wS1 < w0 / wS0 := by
  rw [itohKiyono_afterTax_relWage ha1 hwS1 h1]
  have h0' : w0 / wS0 = aS zbar / a zbar := by
    rw [div_eq_div_iff hwS0.ne' ha0.ne']
    linarith
  rw [h0']
  exact hA hzbar hz1 hlt

/-- The minimal per-unit export subsidy that lets good `z` be exported at Home wage `w` against
the foreign cost `w* a*(z)`: `max 0 (w a(z) - w* a*(z))`. -/
noncomputable def itohKiyonoMinSubsidy (a aS : ℝ → ℝ) (w wS z : ℝ) : ℝ :=
  max 0 (w * a z - wS * aS z)

/-- Feenstra p. 285, targeted subsidy: after Home's wage rises to `w`, goods with
`A(z) ≥ w/w*` (all of `[0, z₀]` when `A(z₀) = w/w*` and `A` is decreasing) are still exported
without any subsidy. -/
theorem itohKiyono_noSubsidy_below {a aS : ℝ → ℝ} {w wS z z0 : ℝ}
    (hA : AntitoneOn (relProductivity a aS) (Icc 0 1)) (hz : z ∈ Icc (0 : ℝ) 1)
    (hz0 : z0 ∈ Icc (0 : ℝ) 1) (hle : z ≤ z0) (ha : 0 < a z) (hwS : 0 < wS)
    (hA0 : relProductivity a aS z0 = w / wS) : itohKiyonoMinSubsidy a aS w wS z = 0 := by
  have h1 : w / wS ≤ aS z / a z := by
    have := hA hz hz0 hle
    unfold relProductivity at this hA0
    rw [← hA0]
    exact this
  have h2 : w * a z ≤ wS * aS z := by
    rw [div_le_div_iff₀ hwS ha] at h1
    linarith
  unfold itohKiyonoMinSubsidy
  exact max_eq_left (by linarith)

/-- Feenstra footnote 25, p. 285: goods with `A(z) < w/w*` (with the wage rise, the goods just
below the old border `z̄`) would no longer be exported without a subsidy: their minimal subsidy is
positive, so the targeted band must start below `z̄` to avoid "gaps". -/
theorem itohKiyono_gap {a aS : ℝ → ℝ} {w wS z : ℝ} (ha : 0 < a z) (hwS : 0 < wS)
    (hlt : relProductivity a aS z < w / wS) :
    wS * aS z < w * a z ∧ 0 < itohKiyonoMinSubsidy a aS w wS z := by
  unfold relProductivity at hlt
  rw [div_lt_div_iff₀ ha hwS] at hlt
  have h : wS * aS z < w * a z := by linarith
  refine ⟨h, ?_⟩
  unfold itohKiyonoMinSubsidy
  exact lt_max_of_lt_right (by linarith)

/-- Feenstra p. 285: the terms-of-trade gain on an unsubsidised export `z` is first order in the
wage rise: its price rises from `w₀ a(z)` to `w a(z)`, by `(w - w₀) a(z)`, which is at least
`(w - w₀) a_min` if `a(z) ≥ a_min`. -/
theorem itohKiyono_targeted_price_gain {az amin w w0 : ℝ} (hw : w0 ≤ w) (ha : amin ≤ az) :
    w * az - w0 * az = (w - w0) * az ∧ (w - w0) * amin ≤ w * az - w0 * az := by
  refine ⟨by ring, ?_⟩
  have : 0 ≤ w - w0 := by linarith
  nlinarith

/-- Feenstra p. 285, "the revenue cost of the subsidy is of the second order of smalls": suppose
`A = a*/a` has slopes between `-M` and `-m` (`m > 0`, `M ≥ 0`) on `[0,1]`, the free-trade wage is
`w₀ = w* A(z̄)`, Home's wage rises to `w ≥ w₀`, the subsidy band `[z₀, z₁] ∋ z̄` has
`A(z₀) = w/w*` and `z₁ - z̄ ≤ (w - w₀)/w*`, `a ≤ ā` and the quantities exported satisfy
`0 ≤ q ≤ Q` on the band. Then the revenue cost of the minimal subsidies,
`∫_{z₀}^{z₁} s(z) q(z) dz`, is at most `Q ā (1 + M)(1/m + 1)/w* · (w - w₀)²`. -/
theorem itohKiyono_targeted_cost_secondOrder {a aS q : ℝ → ℝ}
    {m M w wS w0 zbar z0 z1 abar Q : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hapos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < a z)
    (hA : ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, z ≤ z' →
      m * (z' - z) ≤ relProductivity a aS z - relProductivity a aS z' ∧
        relProductivity a aS z - relProductivity a aS z' ≤ M * (z' - z))
    (hwS : 0 < wS) (hw0 : w0 = wS * relProductivity a aS zbar) (hw : w0 ≤ w)
    (hz0 : z0 ∈ Icc (0 : ℝ) 1) (hz1 : z1 ∈ Icc (0 : ℝ) 1) (h0b : z0 ≤ zbar) (hb1 : zbar ≤ z1)
    (hA0 : relProductivity a aS z0 = w / wS) (hz1w : z1 - zbar ≤ (w - w0) / wS)
    (habar : ∀ z ∈ Icc z0 z1, a z ≤ abar) (hq : ∀ z ∈ Icc z0 z1, 0 ≤ q z ∧ q z ≤ Q)
    (hint : IntervalIntegrable (fun z => itohKiyonoMinSubsidy a aS w wS z * q z) volume z0 z1) :
    (∫ z in z0..z1, itohKiyonoMinSubsidy a aS w wS z * q z) ≤
      Q * abar * (1 + M) * (1 / m + 1) / wS * (w - w0) ^ 2 := by
  set δ := w - w0 with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hzbar : zbar ∈ Icc (0 : ℝ) 1 := ⟨le_trans hz0.1 h0b, le_trans hb1 hz1.2⟩
  have hsub : ∀ z ∈ Icc z0 z1, z ∈ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨le_trans hz0.1 hz.1, le_trans hz.2 hz1.2⟩
  -- the band is short: `z̄ - z₀ ≤ δ/(m w*)`
  have hlen0 : zbar - z0 ≤ δ / (m * wS) := by
    have h := (hA z0 hz0 zbar hzbar h0b).1
    rw [hA0] at h
    have hwz : w0 / wS = relProductivity a aS zbar := by
      rw [hw0]
      field_simp
    have h' : m * (zbar - z0) ≤ δ / wS := by
      rw [hδ, sub_div, hwz]
      linarith
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hwS] at h'
    linarith
  have hlen : z1 - z0 ≤ (1 / m + 1) / wS * δ := by
    have e1 : δ / (m * wS) = 1 / m / wS * δ := by field_simp
    have e2 : (1 / m + 1) / wS * δ = 1 / m / wS * δ + δ / wS := by field_simp
    rw [e2]
    rw [e1] at hlen0
    linarith
  -- pointwise bound on the minimal subsidy
  have hpt : ∀ z ∈ Icc z0 z1, itohKiyonoMinSubsidy a aS w wS z ≤ abar * (1 + M) * δ := by
    intro z hz
    have hz01 := hsub z hz
    have haz := hapos z hz01
    have hrel : wS * aS z = a z * (wS * relProductivity a aS z) := by
      unfold relProductivity
      field_simp
    have hgap : w - wS * relProductivity a aS z ≤ (1 + M) * δ := by
      rcases le_total z zbar with hzz | hzz
      · have h := (hA z hz01 zbar hzbar hzz).1
        have : 0 ≤ m * (zbar - z) := mul_nonneg hm.le (by linarith)
        have h2 : wS * relProductivity a aS zbar ≤ wS * relProductivity a aS z := by
          nlinarith
        nlinarith
      · have h := (hA zbar hzbar z hz01 hzz).2
        have hzb : z - zbar ≤ δ / wS := le_trans (by linarith [hz.2]) hz1w
        have h3 : M * (z - zbar) ≤ M * (δ / wS) := mul_le_mul_of_nonneg_left hzb hM
        have h4 : wS * (M * (δ / wS)) = M * δ := by field_simp
        have h5 : wS * (relProductivity a aS zbar - relProductivity a aS z) ≤ M * δ := by
          rw [← h4]
          exact mul_le_mul_of_nonneg_left (le_trans h h3) hwS.le
        nlinarith
    have hbound : w * a z - wS * aS z ≤ abar * (1 + M) * δ := by
      rw [hrel]
      have e : w * a z - a z * (wS * relProductivity a aS z) =
          a z * (w - wS * relProductivity a aS z) := by ring
      rw [e]
      have h1 : a z * (w - wS * relProductivity a aS z) ≤ a z * ((1 + M) * δ) :=
        mul_le_mul_of_nonneg_left hgap haz.le
      have h2 : a z * ((1 + M) * δ) ≤ abar * ((1 + M) * δ) :=
        mul_le_mul_of_nonneg_right (habar z hz) (by positivity)
      nlinarith
    have hnn : 0 ≤ abar * (1 + M) * δ := by
      have := habar z hz
      have : 0 ≤ abar := le_trans haz.le this
      positivity
    unfold itohKiyonoMinSubsidy
    exact max_le hnn hbound
  have hpt2 : ∀ z ∈ Icc z0 z1, itohKiyonoMinSubsidy a aS w wS z * q z ≤
      abar * (1 + M) * δ * Q := by
    intro z hz
    have hs0 : 0 ≤ itohKiyonoMinSubsidy a aS w wS z := le_max_left _ _
    obtain ⟨hq0, hqQ⟩ := hq z hz
    have hnn : 0 ≤ abar * (1 + M) * δ := le_trans hs0 (hpt z hz)
    calc itohKiyonoMinSubsidy a aS w wS z * q z ≤ abar * (1 + M) * δ * q z :=
          mul_le_mul_of_nonneg_right (hpt z hz) hq0
      _ ≤ abar * (1 + M) * δ * Q := mul_le_mul_of_nonneg_left hqQ hnn
  have h01 : z0 ≤ z1 := le_trans h0b hb1
  have hI := integral_mono_on h01 hint intervalIntegrable_const hpt2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have hQ : 0 ≤ Q := le_trans (hq z0 ⟨le_rfl, h01⟩).1 (hq z0 ⟨le_rfl, h01⟩).2
  have habar0 : 0 ≤ abar := le_trans (hapos z0 hz0).le (habar z0 ⟨le_rfl, h01⟩)
  have hK : 0 ≤ abar * (1 + M) * δ * Q := by positivity
  have hfin : (z1 - z0) * (abar * (1 + M) * δ * Q) ≤
      (1 / m + 1) / wS * δ * (abar * (1 + M) * δ * Q) :=
    mul_le_mul_of_nonneg_right hlen hK
  calc (∫ z in z0..z1, itohKiyonoMinSubsidy a aS w wS z * q z)
      ≤ (z1 - z0) * (abar * (1 + M) * δ * Q) := hI
    _ ≤ (1 / m + 1) / wS * δ * (abar * (1 + M) * δ * Q) := hfin
    _ = Q * abar * (1 + M) * (1 / m + 1) / wS * δ ^ 2 := by ring

/-- An instance of the slope hypotheses of `itohKiyono_targeted_cost_secondOrder`: with
`a(z) = 1` and `a*(z) = 2 - z`, `A(z) = 2 - z` has slope exactly `-1` (so `m = M = 1`), is
positive, and is strictly decreasing. -/
theorem itohKiyono_linear_instance :
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, z ≤ z' →
        1 * (z' - z) ≤ relProductivity (fun _ => 1) (fun x => 2 - x) z -
            relProductivity (fun _ => 1) (fun x => 2 - x) z' ∧
          relProductivity (fun _ => 1) (fun x => 2 - x) z -
            relProductivity (fun _ => 1) (fun x => 2 - x) z' ≤ 1 * (z' - z)) ∧
      StrictAntiOn (relProductivity (fun _ => 1) (fun x => 2 - x)) (Icc 0 1) := by
  refine ⟨fun _ _ => one_pos, fun z _ z' _ _ => ?_, fun x _ y _ hxy => ?_⟩
  · unfold relProductivity
    constructor <;> linarith
  · unfold relProductivity
    simp only [div_one]
    linarith

end Feenstra.QuotasSubsidies
