/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Export subsidies under perfect competition

Feenstra, Chapter 8, "Export Subsidies: Perfect Competition" and "Many Goods", pp. 281–284,
Figures 8.6–8.7.

Home has demand `D` and supply `S` for the export good; exports are `X = S - D`. A specific
export subsidy `s` raises the domestic price from the world price `p*` to `p₁` (`= p* + s` for a
small country, `= p' + s` for a large country whose world price falls to `p'`). The areas of
Figure 8.6 are written as integrals of `D` and `S` over the price band `[p*, p₁]`:
`a = (p₁ - p*) c₁`, `b = ∫ D - (p₁ - p*) c₁`, `c = ∫ (S - D)`, `d = (p₁ - p*) y₁ - ∫ S`,
and the terms-of-trade rectangle of Figure 8.7 is `e = (p* - p') x₁`.

* `exportSubsidy_areas`: consumer-surplus loss `= a + b`, producer-surplus gain `= a + b + c`,
  cost of a subsidy `p₁ - p*` per unit `= b + c + d`.
* `exportSubsidy_small_welfare`: small country, `-(a + b) + (a + b + c) - (b + c + d) = -(b + d)`;
  `exportSubsidy_small_loss`: with `D` decreasing and `S` increasing, `b, d ≥ 0`, so welfare falls;
  `exportSubsidy_deadweight_triangle`: `b + d` is the area between the line `x₁` and the export
  supply curve `X` (panel (b)).
* `exportSubsidy_large_price`: with `X` strictly increasing and foreign demand `D*` strictly
  decreasing, the world price falls, `p' < p* < p' + s`.
* `exportSubsidy_large_welfare`, `exportSubsidy_large_loss`: large country,
  welfare change `= -(b + d) - e ≤ 0`.
* `exportSubsidy_linear_areas`: linear demand and supply, `b = βσ²/2`, `d = δσ²/2`.
* `exportSubsidy_feenstra1986`: the many-goods terms-of-trade accounting behind Feenstra (1986):
  the first-order terms-of-trade effect `Σ xᵢ Δpᵢ` is positive when the price rise of a
  complementary export outweighs the fall in the subsidised good's price, with an instance
  `exportSubsidy_feenstra1986_instance`. The three-good general-equilibrium model itself is
  asserted, not derived, in the book and is not formalised.
-/

namespace Feenstra.QuotasSubsidies

open MeasureTheory intervalIntegral Set

/-- Area `a` of Figure 8.6, p. 282: the rectangle `(p₁ - p*) c₁` with `c₁ = D(p₁)`. -/
noncomputable def exportSubsidyAreaA (D : ℝ → ℝ) (p0 p1 : ℝ) : ℝ := (p1 - p0) * D p1

/-- Area `b` of Figure 8.6: the triangle between `c₁` and the demand curve,
`∫_{p*}^{p₁} D - (p₁ - p*) c₁`. -/
noncomputable def exportSubsidyAreaB (D : ℝ → ℝ) (p0 p1 : ℝ) : ℝ :=
  (∫ p in p0..p1, D p) - (p1 - p0) * D p1

/-- Area `c` of Figure 8.6: the region between the demand and supply curves in the price band,
`∫_{p*}^{p₁} (S - D)`. -/
noncomputable def exportSubsidyAreaC (D S : ℝ → ℝ) (p0 p1 : ℝ) : ℝ :=
  ∫ p in p0..p1, (S p - D p)

/-- Area `d` of Figure 8.6: the triangle between the supply curve and `y₁ = S(p₁)`,
`(p₁ - p*) y₁ - ∫_{p*}^{p₁} S`. -/
noncomputable def exportSubsidyAreaD (S : ℝ → ℝ) (p0 p1 : ℝ) : ℝ :=
  (p1 - p0) * S p1 - ∫ p in p0..p1, S p

/-- The terms-of-trade rectangle `e` of Figure 8.7, p. 283: `(p* - p') x₁`. -/
def exportSubsidyAreaE (pstar pprime x1 : ℝ) : ℝ := (pstar - pprime) * x1

/-- The welfare change from an export subsidy (Feenstra pp. 282–283): consumer-surplus change
`-∫_{p*}^{p₁} D`, producer-surplus change `∫_{p*}^{p₁} S`, minus the subsidy `s` on exports
`x₁ = S(p₁) - D(p₁)`. -/
noncomputable def exportSubsidyWelfareChange (D S : ℝ → ℝ) (pstar p1 s : ℝ) : ℝ :=
  -(∫ p in pstar..p1, D p) + (∫ p in pstar..p1, S p) - s * (S p1 - D p1)

/-- Feenstra p. 283, the three surplus areas: the consumer-surplus loss is `a + b`, the
producer-surplus gain is `a + b + c`, and a subsidy of `p₁ - p*` per unit exported costs
`b + c + d`. -/
theorem exportSubsidy_areas {D S : ℝ → ℝ} {p0 p1 : ℝ} (hD : IntervalIntegrable D volume p0 p1)
    (hS : IntervalIntegrable S volume p0 p1) :
    (∫ p in p0..p1, D p) = exportSubsidyAreaA D p0 p1 + exportSubsidyAreaB D p0 p1 ∧
      (∫ p in p0..p1, S p) = exportSubsidyAreaA D p0 p1 + exportSubsidyAreaB D p0 p1 +
        exportSubsidyAreaC D S p0 p1 ∧
      (p1 - p0) * (S p1 - D p1) = exportSubsidyAreaB D p0 p1 + exportSubsidyAreaC D S p0 p1 +
        exportSubsidyAreaD S p0 p1 := by
  have hc : exportSubsidyAreaC D S p0 p1 = (∫ p in p0..p1, S p) - ∫ p in p0..p1, D p :=
    integral_sub hS hD
  unfold exportSubsidyAreaA exportSubsidyAreaB exportSubsidyAreaD
  rw [hc]
  refine ⟨by ring, by ring, by ring⟩

/-- Feenstra p. 283, small country (Figure 8.6): with the domestic price `p* + s`, the welfare
change is `-(a + b) + (a + b + c) - (b + c + d) = -(b + d)`. -/
theorem exportSubsidy_small_welfare {D S : ℝ → ℝ} {pstar s : ℝ}
    (hD : IntervalIntegrable D volume pstar (pstar + s))
    (hS : IntervalIntegrable S volume pstar (pstar + s)) :
    exportSubsidyWelfareChange D S pstar (pstar + s) s =
        -(exportSubsidyAreaA D pstar (pstar + s) + exportSubsidyAreaB D pstar (pstar + s)) +
          (exportSubsidyAreaA D pstar (pstar + s) + exportSubsidyAreaB D pstar (pstar + s) +
            exportSubsidyAreaC D S pstar (pstar + s)) -
          (exportSubsidyAreaB D pstar (pstar + s) + exportSubsidyAreaC D S pstar (pstar + s) +
            exportSubsidyAreaD S pstar (pstar + s)) ∧
      exportSubsidyWelfareChange D S pstar (pstar + s) s =
        -(exportSubsidyAreaB D pstar (pstar + s) + exportSubsidyAreaD S pstar (pstar + s)) := by
  obtain ⟨h1, h2, h3⟩ := exportSubsidy_areas hD hS
  have hs : pstar + s - pstar = s := by ring
  rw [hs] at h3
  unfold exportSubsidyWelfareChange
  rw [h1, h2, h3]
  exact ⟨by ring, by ring⟩

/-- The triangle `b` is nonnegative when demand is decreasing on the price band. -/
theorem exportSubsidy_areaB_nonneg {D : ℝ → ℝ} {p0 p1 : ℝ} (h01 : p0 ≤ p1)
    (hD : AntitoneOn D (Icc p0 p1)) : 0 ≤ exportSubsidyAreaB D p0 p1 := by
  have hint : IntervalIntegrable D volume p0 p1 :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  have hmono : (∫ _ in p0..p1, D p1) ≤ ∫ p in p0..p1, D p :=
    integral_mono_on h01 intervalIntegrable_const hint
      (fun x hx => hD hx (right_mem_Icc.2 h01) hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold exportSubsidyAreaB
  linarith

/-- The triangle `d` is nonnegative when supply is increasing on the price band. -/
theorem exportSubsidy_areaD_nonneg {S : ℝ → ℝ} {p0 p1 : ℝ} (h01 : p0 ≤ p1)
    (hS : MonotoneOn S (Icc p0 p1)) : 0 ≤ exportSubsidyAreaD S p0 p1 := by
  have hint : IntervalIntegrable S volume p0 p1 :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  have hmono : (∫ p in p0..p1, S p) ≤ ∫ _ in p0..p1, S p1 :=
    integral_mono_on h01 hint intervalIntegrable_const
      (fun x hx => hS hx (right_mem_Icc.2 h01) hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold exportSubsidyAreaD
  linarith

/-- Feenstra p. 283: "the small country also loses due to an export subsidy". With demand
decreasing and supply increasing and `s ≥ 0`, the deadweight loss `b + d` is nonnegative and the
welfare change `-(b + d)` is nonpositive. -/
theorem exportSubsidy_small_loss {D S : ℝ → ℝ} {pstar s : ℝ} (hs : 0 ≤ s)
    (hD : AntitoneOn D (Icc pstar (pstar + s))) (hS : MonotoneOn S (Icc pstar (pstar + s))) :
    0 ≤ exportSubsidyAreaB D pstar (pstar + s) + exportSubsidyAreaD S pstar (pstar + s) ∧
      exportSubsidyWelfareChange D S pstar (pstar + s) s ≤ 0 := by
  have h01 : pstar ≤ pstar + s := by linarith
  have hb := exportSubsidy_areaB_nonneg h01 hD
  have hd := exportSubsidy_areaD_nonneg h01 hS
  have hDi : IntervalIntegrable D volume pstar (pstar + s) :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  have hSi : IntervalIntegrable S volume pstar (pstar + s) :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  rw [(exportSubsidy_small_welfare hDi hSi).2]
  exact ⟨by linarith, by linarith⟩

/-- Feenstra p. 283, panel (b) of Figure 8.6: the deadweight loss `b + d` is the area between
the line at exports `x₁ = X(p₁)` and the export supply curve `X = S - D`:
`b + d = (p₁ - p*) X(p₁) - ∫_{p*}^{p₁} X`. -/
theorem exportSubsidy_deadweight_triangle {D S : ℝ → ℝ} {p0 p1 : ℝ}
    (hD : IntervalIntegrable D volume p0 p1) (hS : IntervalIntegrable S volume p0 p1) :
    exportSubsidyAreaB D p0 p1 + exportSubsidyAreaD S p0 p1 =
      (p1 - p0) * (S p1 - D p1) - ∫ p in p0..p1, (S p - D p) := by
  rw [integral_sub hS hD]
  unfold exportSubsidyAreaB exportSubsidyAreaD
  ring

/-- Feenstra p. 283, large country: if the export supply `X` is strictly increasing, foreign
import demand `D*` strictly decreasing, `X(p*) = D*(p*)` in free trade and `X(p' + s) = D*(p')`
with the subsidy `s > 0`, then the world price falls and the domestic price rises:
`p' < p* < p' + s`. -/
theorem exportSubsidy_large_price {X Dstar : ℝ → ℝ} {pstar pprime s : ℝ} (hs : 0 < s)
    (hX : StrictMono X) (hDs : StrictAnti Dstar) (h0 : X pstar = Dstar pstar)
    (h1 : X (pprime + s) = Dstar pprime) : pprime < pstar ∧ pstar < pprime + s := by
  constructor
  · by_contra h
    push Not at h
    have h2 : Dstar pprime ≤ Dstar pstar := hDs.antitone h
    have h3 : X pstar < X (pprime + s) := hX (by linarith)
    linarith
  · by_contra h
    push Not at h
    have h4 : pprime < pstar := by linarith
    have h2 : Dstar pstar < Dstar pprime := hDs h4
    have h3 : X (pprime + s) ≤ X pstar := hX.monotone h
    linarith

/-- Feenstra p. 283, large country (Figure 8.7): with the world price falling to `p'` and the
domestic price `p₁ = p' + s`, the welfare change is the deadweight loss plus the terms-of-trade
loss, `-(b + d) - e`, where `a, b, c, d` are measured over the band `[p*, p₁]` and
`e = (p* - p') x₁`. -/
theorem exportSubsidy_large_welfare {D S : ℝ → ℝ} {pstar pprime s : ℝ}
    (hD : IntervalIntegrable D volume pstar (pprime + s))
    (hS : IntervalIntegrable S volume pstar (pprime + s)) :
    exportSubsidyWelfareChange D S pstar (pprime + s) s =
      -(exportSubsidyAreaB D pstar (pprime + s) + exportSubsidyAreaD S pstar (pprime + s)) -
        exportSubsidyAreaE pstar pprime (S (pprime + s) - D (pprime + s)) := by
  obtain ⟨h1, h2, h3⟩ := exportSubsidy_areas hD hS
  unfold exportSubsidyWelfareChange exportSubsidyAreaE
  have hsplit : s * (S (pprime + s) - D (pprime + s)) =
      (pprime + s - pstar) * (S (pprime + s) - D (pprime + s)) +
        (pstar - pprime) * (S (pprime + s) - D (pprime + s)) := by ring
  rw [hsplit, h1, h2, h3]
  ring

/-- Feenstra p. 283: "the export subsidy leads to an unambiguous welfare loss" for a large
country. With `D` decreasing, `S` increasing, `p' ≤ p* ≤ p' + s` and nonnegative exports `x₁`,
the welfare change `-(b + d) - e` is nonpositive. -/
theorem exportSubsidy_large_loss {D S : ℝ → ℝ} {pstar pprime s : ℝ} (hp : pprime ≤ pstar)
    (hp1 : pstar ≤ pprime + s) (hD : AntitoneOn D (Icc pstar (pprime + s)))
    (hS : MonotoneOn S (Icc pstar (pprime + s))) (hx : 0 ≤ S (pprime + s) - D (pprime + s)) :
    0 ≤ exportSubsidyAreaE pstar pprime (S (pprime + s) - D (pprime + s)) ∧
      exportSubsidyWelfareChange D S pstar (pprime + s) s ≤ 0 := by
  have hb := exportSubsidy_areaB_nonneg hp1 hD
  have hd := exportSubsidy_areaD_nonneg hp1 hS
  have hDi : IntervalIntegrable D volume pstar (pprime + s) :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hp1])
  have hSi : IntervalIntegrable S volume pstar (pprime + s) :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hp1])
  have he : 0 ≤ exportSubsidyAreaE pstar pprime (S (pprime + s) - D (pprime + s)) :=
    mul_nonneg (by linarith) hx
  rw [exportSubsidy_large_welfare hDi hSi]
  exact ⟨he, by linarith⟩

/-- Linear demand `D(p) = α - βp` and supply `S(p) = γ + δp`: over a price band of width
`σ = p₁ - p₀` the deadweight triangles of Figure 8.6 are `b = βσ²/2` and `d = δσ²/2`. -/
theorem exportSubsidy_linear_areas (α β γ δ p0 p1 : ℝ) :
    exportSubsidyAreaB (fun p => α - β * p) p0 p1 = β * (p1 - p0) ^ 2 / 2 ∧
      exportSubsidyAreaD (fun p => γ + δ * p) p0 p1 = δ * (p1 - p0) ^ 2 / 2 := by
  unfold exportSubsidyAreaB exportSubsidyAreaD
  have hD : (∫ p in p0..p1, (α - β * p)) = (p1 - p0) * α - β * ((p1 ^ 2 - p0 ^ 2) / 2) := by
    rw [integral_sub intervalIntegrable_const (intervalIntegrable_id.const_mul β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
      smul_eq_mul]
  have hS : (∫ p in p0..p1, (γ + δ * p)) = (p1 - p0) * γ + δ * ((p1 ^ 2 - p0 ^ 2) / 2) := by
    rw [integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul δ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
      smul_eq_mul]
  rw [hD, hS]
  exact ⟨by ring, by ring⟩

/-- Feenstra p. 284, many goods (Feenstra 1986): to first order the terms-of-trade effect of a
policy on a country exporting `xᵢ` of goods `i` is `Σᵢ xᵢ Δpᵢ`. Even though the subsidised good's
price falls (`Δp₀ < 0`), this effect is positive when the other exports' price gains outweigh it,
`x₀(-Δp₀) < Σ_{i ≠ 0} xᵢ Δpᵢ` (the "sufficiently strong complements" case). -/
theorem exportSubsidy_feenstra1986 {n : ℕ} (x dp : Fin (n + 1) → ℝ)
    (h : x 0 * (-dp 0) < ∑ i : Fin n, x i.succ * dp i.succ) :
    0 < ∑ i, x i * dp i := by
  rw [Fin.sum_univ_succ]
  linarith

/-- An instance of the Feenstra (1986) case: a subsidised good whose price falls by 1 on exports
of 1, and a complementary export of 2 whose price rises by 1, give a positive terms-of-trade
effect `1·(-1) + 2·1 = 1`. -/
theorem exportSubsidy_feenstra1986_instance :
    ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (![-1, 1] : Fin 2 → ℝ) i = 1 ∧
      (![-1, 1] : Fin 2 → ℝ) 0 < 0 := by
  simp [Fin.sum_univ_two]
  norm_num

end Feenstra.QuotasSubsidies
