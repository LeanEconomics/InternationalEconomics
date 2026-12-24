/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.SatoVartia

/-!
# New goods: Feenstra (1994) and variety-driven productivity

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 364–365, (10.45)–(10.48).

* `varietyLambda` is `λ_τ(I) = Σ_{i∈I} pᵢ_τ xᵢ_τ / Σ_{i∈I_τ} pᵢ_τ xᵢ_τ` (10.46);
  `varietyLambda_eq_one_sub` is its second form, one minus the expenditure share of the goods
  outside `I`; `varietyLambda_pos`, `varietyLambda_le_one`: `0 < λ ≤ 1`.
* `varietyLambda_of_scaled`: at cost-minimising purchases
  `λ_τ(I) = Σ_I bᵢ pᵢ^{1−σ} / Σ_{I_τ} bᵢ pᵢ^{1−σ} = (c(p_τ, I)/c(p_τ, I_τ))^{1−σ}`, and
  `varietyUnitCost_eq_mul_lambda`: `c(p_τ, I_τ) = c(p_τ, I) λ_τ(I)^{1/(σ−1)}`.
* `feenstra1994`: **Feenstra (1994) theorem** (10.45): with `I = I_{t−1} ∩ I_t ≠ ∅` and
  cost-minimising purchases, `c(pₜ, Iₜ)/c(pₜ₋₁, Iₜ₋₁) = (λₜ(I)/λₜ₋₁(I))^{1/(σ−1)} P_SV`, the
  Sato–Vartia index over the common goods. `feenstra1994_fixed`: with no change in the set the
  correction is `1` (back to Sato–Vartia).
* `feenstra1994_correction_lowerSigma`: the correction is larger when `σ` is lower (p. 365).
* `varietyTFP` is the dual TFP (10.47); `equation_10_48`: `TFP = (σ−1)⁻¹ ln(λₜ₋₁(I)/λₜ(I))`;
  `varietyTFP_nonneg`: `TFP ≥ 0` when `λₜ(I) ≤ λₜ₋₁(I)` (growing variety), `σ > 1`.
* `feenstra1994_instance`: one good in period `t−1`, a second (equally priced) good appears in
  period `t`; `λₜ = 1/2`, `λₜ₋₁ = 1` and `TFP = ln 2/(σ−1) > 0` (here `σ = 2`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Finset

variable {ι : Type*}

/-- Feenstra, (10.46), p. 365: `λ_τ(I) = Σ_{i∈I} p_{iτ}x_{iτ} / Σ_{i∈I_τ} p_{iτ}x_{iτ}`, the
period-`τ` expenditure on the goods in `I` relative to total period-`τ` expenditure. -/
noncomputable def varietyLambda (p x : ι → ℝ) (I Iτ : Finset ι) : ℝ :=
  (∑ i ∈ I, p i * x i) / ∑ i ∈ Iτ, p i * x i

/-- Feenstra, (10.47), p. 365: "dual" total factor productivity, the log of the Sato–Vartia
input-price index over the common goods minus the log of the unit-cost ratio. -/
noncomputable def varietyTFP [DecidableEq ι] (b p₀ p₁ x₀ x₁ : ι → ℝ) (σ : ℝ)
    (I₀ I₁ : Finset ι) : ℝ :=
  Real.log (satoVartiaIndex p₀ p₁ x₀ x₁ (I₀ ∩ I₁)) -
    Real.log (varietyUnitCost b p₁ σ I₁ / varietyUnitCost b p₀ σ I₀)

/-- Feenstra, (10.46), p. 365, second form: for `I ⊆ I_τ`, `λ_τ(I)` is one minus the share of
period-`τ` expenditure on the goods outside `I` ("new" goods). -/
theorem varietyLambda_eq_one_sub [DecidableEq ι] {p x : ι → ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (h : ∑ i ∈ Iτ, p i * x i ≠ 0) :
    varietyLambda p x I Iτ = 1 - (∑ i ∈ Iτ \ I, p i * x i) / ∑ i ∈ Iτ, p i * x i := by
  unfold varietyLambda
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, sum_sdiff hI, div_self h]

/-- At purchases proportional to `bᵢ pᵢ^{−σ}` on `I_τ`, and `I ⊆ I_τ`,
`λ_τ(I) = Σ_I bᵢ pᵢ^{1−σ} / Σ_{I_τ} bᵢ pᵢ^{1−σ}`. -/
theorem varietyLambda_of_scaled {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (hk : 0 < k) (hp : ∀ i ∈ Iτ, 0 < p i) (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) :
    varietyLambda p x I Iτ = (∑ i ∈ I, b i * p i ^ (1 - σ)) / ∑ i ∈ Iτ, b i * p i ^ (1 - σ) := by
  have e : ∀ j ∈ Iτ, p j * x j = k * (b j * p j ^ (1 - σ)) := by
    intro j hj
    rw [hx j hj, ← satoVartia_mul_rpow_neg (hp j hj)]
    ring
  unfold varietyLambda
  rw [sum_congr rfl e, sum_congr rfl fun j hj => e j (hI hj), ← mul_sum, ← mul_sum,
    mul_div_mul_left _ _ hk.ne']

/-- `λ_τ(I) > 0` at cost-minimising purchases on a nonempty common set. -/
theorem varietyLambda_pos {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (hIne : I.Nonempty) (hk : 0 < k) (hb : ∀ i ∈ Iτ, 0 < b i) (hp : ∀ i ∈ Iτ, 0 < p i)
    (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) : 0 < varietyLambda p x I Iτ := by
  rw [varietyLambda_of_scaled hI hk hp hx]
  exact div_pos (varietyCostSum_pos hIne (fun i hi => hb i (hI hi)) (fun i hi => hp i (hI hi)))
    (varietyCostSum_pos (hIne.mono hI) hb hp)

/-- `λ_τ(I) ≤ 1` at cost-minimising purchases. -/
theorem varietyLambda_le_one {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (hIne : I.Nonempty) (hk : 0 < k) (hb : ∀ i ∈ Iτ, 0 < b i) (hp : ∀ i ∈ Iτ, 0 < p i)
    (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) : varietyLambda p x I Iτ ≤ 1 := by
  rw [varietyLambda_of_scaled hI hk hp hx,
    div_le_one (varietyCostSum_pos (hIne.mono hI) hb hp)]
  exact sum_le_sum_of_subset_of_nonneg hI fun i hi _ =>
    (mul_pos (hb i hi) (rpow_pos_of_pos (hp i hi) _)).le

/-- Feenstra, p. 365: `c(p_τ, I_τ) = c(p_τ, I) λ_τ(I)^{1/(σ−1)}`, at cost-minimising purchases,
`I ⊆ I_τ` nonempty, `σ ≠ 1`. -/
theorem varietyUnitCost_eq_mul_lambda {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι}
    (hI : I ⊆ Iτ) (hIne : I.Nonempty) (hk : 0 < k) (hb : ∀ i ∈ Iτ, 0 < b i)
    (hp : ∀ i ∈ Iτ, 0 < p i) (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) (hσ : σ ≠ 1) :
    varietyUnitCost b p σ Iτ =
      varietyUnitCost b p σ I * varietyLambda p x I Iτ ^ (1 / (σ - 1)) := by
  have hSI := varietyCostSum_pos (σ := σ) hIne (fun i hi => hb i (hI hi))
    (fun i hi => hp i (hI hi))
  have hSτ := varietyCostSum_pos (σ := σ) (hIne.mono hI) hb hp
  have h1 : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ
  have h2 : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [varietyLambda_of_scaled hI hk hp hx, div_rpow hSI.le hSτ.le, varietyUnitCost,
    varietyUnitCost, mul_div_assoc', ← rpow_add hSI,
    show 1 / (1 - σ) + 1 / (σ - 1) = 0 by field_simp; ring, rpow_zero]
  rw [one_div ((∑ i ∈ Iτ, b i * p i ^ (1 - σ)) ^ (1 / (σ - 1))), ← rpow_neg hSτ.le]
  congr 1
  field_simp
  ring

/-- Feenstra, **Feenstra (1994) theorem**, (10.45)–(10.46), pp. 364–365: let
`I = I_{t−1} ∩ I_t` be nonempty and purchases be cost minimising in both periods,
`x_{iτ} = y_τ bᵢ (p_{iτ}/c(p_τ, I_τ))^{−σ}` for `i ∈ I_τ`. Then for `σ > 1`
`c(pₜ, Iₜ)/c(pₜ₋₁, Iₜ₋₁) = (λₜ(I)/λₜ₋₁(I))^{1/(σ−1)} Π_{i∈I} (pᵢₜ/pᵢₜ₋₁)^{wᵢ(I)}`. -/
theorem feenstra1994 [DecidableEq ι] {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I₀ I₁ : Finset ι}
    (hI : (I₀ ∩ I₁).Nonempty) (hb : ∀ i, 0 < b i) (hp₀ : ∀ i ∈ I₀, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I₁, 0 < p₁ i) (hσ : 1 < σ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I₀, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I₀) ^ (-σ)))
    (hx₁ : ∀ i ∈ I₁, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I₁) ^ (-σ))) :
    varietyUnitCost b p₁ σ I₁ / varietyUnitCost b p₀ σ I₀ =
      (varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁ / varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀) ^ (1 / (σ - 1)) *
        satoVartiaIndex p₀ p₁ x₀ x₁ (I₀ ∩ I₁) := by
  have hσ1 : σ ≠ 1 := hσ.ne'
  have hb₀ : ∀ i ∈ I₀, 0 < b i := fun i _ => hb i
  have hb₁ : ∀ i ∈ I₁, 0 < b i := fun i _ => hb i
  have hI₀ : I₀.Nonempty := hI.mono inter_subset_left
  have hI₁ : I₁.Nonempty := hI.mono inter_subset_right
  set k₀ := y₀ * varietyUnitCost b p₀ σ I₀ ^ σ with hk₀
  set k₁ := y₁ * varietyUnitCost b p₁ σ I₁ ^ σ with hk₁
  have hk₀pos : 0 < k₀ := mul_pos hy₀ (rpow_pos_of_pos (varietyUnitCost_pos hI₀ hb₀ hp₀) _)
  have hk₁pos : 0 < k₁ := mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI₁ hb₁ hp₁) _)
  have hx₀' : ∀ i ∈ I₀, x₀ i = k₀ * b i * p₀ i ^ (-σ) :=
    fun i hi => (hx₀ i hi).trans (varietyDemand_scaled hI₀ hb₀ hp₀ hi)
  have hx₁' : ∀ i ∈ I₁, x₁ i = k₁ * b i * p₁ i ^ (-σ) :=
    fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI₁ hb₁ hp₁ hi)
  have hl₀ := varietyLambda_pos inter_subset_left hI hk₀pos hb₀ hp₀ hx₀'
  have hl₁ := varietyLambda_pos inter_subset_right hI hk₁pos hb₁ hp₁ hx₁'
  have hsv := satoVartia_of_scaled hI (fun i _ => hb i)
    (fun i hi => hp₀ i (mem_of_mem_inter_left hi)) (fun i hi => hp₁ i (mem_of_mem_inter_right hi))
    hσ1 hk₀pos hk₁pos (fun i hi => hx₀' i (mem_of_mem_inter_left hi))
    (fun i hi => hx₁' i (mem_of_mem_inter_right hi))
  have hcI₀ := varietyUnitCost_pos (σ := σ) hI (fun i _ => hb i)
    (fun i hi => hp₀ i (mem_of_mem_inter_left hi))
  rw [varietyUnitCost_eq_mul_lambda inter_subset_left hI hk₀pos hb₀ hp₀ hx₀' hσ1,
    varietyUnitCost_eq_mul_lambda inter_subset_right hI hk₁pos hb₁ hp₁ hx₁' hσ1, ← hsv,
    div_rpow hl₁.le hl₀.le]
  have := (rpow_pos_of_pos hl₀ (1 / (σ - 1))).ne'
  field_simp

/-- Feenstra, p. 364: with an unchanged set of goods `I_{t−1} = I_t` the new-goods correction in
(10.45) is `1`, and (10.45) reduces to the Sato–Vartia theorem. -/
theorem feenstra1994_fixed [DecidableEq ι] {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι}
    (h₀ : ∑ i ∈ I, p₀ i * x₀ i ≠ 0) (h₁ : ∑ i ∈ I, p₁ i * x₁ i ≠ 0) :
    varietyLambda p₀ x₀ (I ∩ I) I = 1 ∧ varietyLambda p₁ x₁ (I ∩ I) I = 1 := by
  simp only [inter_self, varietyLambda]
  exact ⟨div_self h₀, div_self h₁⟩

/-- Feenstra, (10.48), p. 365: under the hypotheses of the Feenstra (1994) theorem the dual TFP
(10.47) is `TFP = (σ−1)⁻¹ ln(λₜ₋₁(I)/λₜ(I))`. -/
theorem equation_10_48 [DecidableEq ι] {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I₀ I₁ : Finset ι}
    (hI : (I₀ ∩ I₁).Nonempty) (hb : ∀ i, 0 < b i) (hp₀ : ∀ i ∈ I₀, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I₁, 0 < p₁ i) (hσ : 1 < σ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I₀, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I₀) ^ (-σ)))
    (hx₁ : ∀ i ∈ I₁, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I₁) ^ (-σ))) :
    varietyTFP b p₀ p₁ x₀ x₁ σ I₀ I₁ = (1 / (σ - 1)) *
      Real.log (varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀ / varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁) := by
  have hb₀ : ∀ i ∈ I₀, 0 < b i := fun i _ => hb i
  have hb₁ : ∀ i ∈ I₁, 0 < b i := fun i _ => hb i
  have hI₀ : I₀.Nonempty := hI.mono inter_subset_left
  have hI₁ : I₁.Nonempty := hI.mono inter_subset_right
  have hk₀pos : 0 < y₀ * varietyUnitCost b p₀ σ I₀ ^ σ :=
    mul_pos hy₀ (rpow_pos_of_pos (varietyUnitCost_pos hI₀ hb₀ hp₀) _)
  have hk₁pos : 0 < y₁ * varietyUnitCost b p₁ σ I₁ ^ σ :=
    mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI₁ hb₁ hp₁) _)
  have hl₀ := varietyLambda_pos inter_subset_left hI hk₀pos hb₀ hp₀
    (fun i hi => (hx₀ i hi).trans (varietyDemand_scaled hI₀ hb₀ hp₀ hi))
  have hl₁ := varietyLambda_pos inter_subset_right hI hk₁pos hb₁ hp₁
    (fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI₁ hb₁ hp₁ hi))
  have hsv : 0 < satoVartiaIndex p₀ p₁ x₀ x₁ (I₀ ∩ I₁) :=
    prod_pos fun i hi => rpow_pos_of_pos
      (div_pos (hp₁ i (mem_of_mem_inter_right hi)) (hp₀ i (mem_of_mem_inter_left hi))) _
  have hq : 0 < (varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁ / varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀) ^
      (1 / (σ - 1)) := rpow_pos_of_pos (div_pos hl₁ hl₀) _
  unfold varietyTFP
  rw [feenstra1994 hI hb hp₀ hp₁ hσ hy₀ hy₁ hx₀ hx₁, Real.log_mul hq.ne' hsv.ne',
    Real.log_rpow (div_pos hl₁ hl₀), Real.log_div hl₁.ne' hl₀.ne',
    Real.log_div hl₀.ne' hl₁.ne']
  ring

/-- Feenstra, p. 365: growing variety, `λₜ(I) ≤ λₜ₋₁(I)`, gives nonnegative TFP (10.48) when
`σ > 1`. -/
theorem varietyTFP_nonneg [DecidableEq ι] {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I₀ I₁ : Finset ι}
    (hI : (I₀ ∩ I₁).Nonempty) (hb : ∀ i, 0 < b i) (hp₀ : ∀ i ∈ I₀, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I₁, 0 < p₁ i) (hσ : 1 < σ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I₀, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I₀) ^ (-σ)))
    (hx₁ : ∀ i ∈ I₁, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I₁) ^ (-σ)))
    (hgrow : varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁ ≤ varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀) :
    0 ≤ varietyTFP b p₀ p₁ x₀ x₁ σ I₀ I₁ := by
  have hb₁ : ∀ i ∈ I₁, 0 < b i := fun i _ => hb i
  have hI₁ : I₁.Nonempty := hI.mono inter_subset_right
  have hk₁pos : 0 < y₁ * varietyUnitCost b p₁ σ I₁ ^ σ :=
    mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI₁ hb₁ hp₁) _)
  have hl₁ := varietyLambda_pos inter_subset_right hI hk₁pos hb₁ hp₁
    (fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI₁ hb₁ hp₁ hi))
  rw [equation_10_48 hI hb hp₀ hp₁ hσ hy₀ hy₁ hx₀ hx₁]
  refine mul_nonneg (div_nonneg zero_le_one (by linarith)) (Real.log_nonneg ?_)
  rw [le_div_iff₀ hl₁, one_mul]
  exact hgrow

/-- Feenstra, p. 365: with new goods, `λₜ(I)/λₜ₋₁(I) < 1`, the correction factor
`(λₜ/λₜ₋₁)^{1/(σ−1)}` in (10.45) is smaller (unit costs fall by more) when the elasticity of
substitution is lower: for `1 < σ₁ < σ₂`, `r^{1/(σ₁−1)} < r^{1/(σ₂−1)}` for `0 < r < 1`. -/
theorem feenstra1994_correction_lowerSigma {r σ₁ σ₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hσ₁ : 1 < σ₁) (hσ : σ₁ < σ₂) : r ^ (1 / (σ₁ - 1)) < r ^ (1 / (σ₂ - 1)) :=
  Real.rpow_lt_rpow_of_exponent_gt hr0 hr1
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- The unit vector of weights or prices on two inputs, used in `feenstra1994_instance`. -/
def newGoodsOnes : Fin 2 → ℝ := fun _ => 1

/-- Cost-minimising purchases at unit output, unit weights and unit prices, `σ = 2`, when the
available set is `I`. -/
noncomputable def newGoodsDemand (I : Finset (Fin 2)) : Fin 2 → ℝ :=
  fun i => 1 * (newGoodsOnes i * (newGoodsOnes i / varietyUnitCost newGoodsOnes newGoodsOnes 2 I) ^
    (-(2 : ℝ)))

/-- Non-vacuity of the Feenstra (1994) theorem and (10.48): one input in period `t−1`
(`Iₜ₋₁ = {0}`), a second equally priced input appears in period `t` (`Iₜ = {0, 1}`), with
`bᵢ = 1`, unit prices, `σ = 2` and cost-minimising purchases at unit output. Then
`λₜ₋₁ = 1`, `λₜ = 1/2`, and TFP `= ln 2 > 0`. -/
theorem feenstra1994_instance :
    varietyLambda newGoodsOnes (newGoodsDemand {0}) ({0} ∩ univ) {0} = 1 ∧
    varietyLambda newGoodsOnes (newGoodsDemand univ) ({0} ∩ univ) univ = 1 / 2 ∧
    varietyTFP newGoodsOnes newGoodsOnes newGoodsOnes (newGoodsDemand {0}) (newGoodsDemand univ)
      2 {0} univ = Real.log 2 ∧ 0 < Real.log 2 := by
  have hb : ∀ i, 0 < newGoodsOnes i := fun _ => one_pos
  have hp₀ : ∀ i ∈ ({0} : Finset (Fin 2)), 0 < newGoodsOnes i := fun _ _ => one_pos
  have hp₁ : ∀ i ∈ (univ : Finset (Fin 2)), 0 < newGoodsOnes i := fun _ _ => one_pos
  have hI : (({0} : Finset (Fin 2)) ∩ univ).Nonempty := by simp
  have hl₀ : varietyLambda newGoodsOnes (newGoodsDemand {0}) ({0} ∩ univ) {0} = 1 := by
    rw [varietyLambda_of_scaled (x := newGoodsDemand {0}) inter_subset_left (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos (singleton_nonempty 0) (fun i _ => hb i) hp₀) _))
      hp₀ (fun i hi => varietyDemand_scaled (singleton_nonempty 0) (fun i _ => hb i) hp₀ hi)]
    simp [newGoodsOnes]
  have hl₁ : varietyLambda newGoodsOnes (newGoodsDemand univ) ({0} ∩ univ) univ = 1 / 2 := by
    rw [varietyLambda_of_scaled (x := newGoodsDemand univ) inter_subset_right (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos univ_nonempty (fun i _ => hb i) hp₁) _))
      hp₁ (fun i hi => varietyDemand_scaled univ_nonempty (fun i _ => hb i) hp₁ hi)]
    simp only [newGoodsOnes, inter_univ, sum_singleton, Fin.sum_univ_two, one_rpow, mul_one]
    norm_num
  refine ⟨hl₀, hl₁, ?_, Real.log_pos one_lt_two⟩
  rw [equation_10_48 (x₀ := newGoodsDemand {0}) (x₁ := newGoodsDemand univ) hI hb hp₀ hp₁
    one_lt_two one_pos one_pos (fun _ _ => rfl) (fun _ _ => rfl), hl₀, hl₁]
  norm_num

end Feenstra.TradeEndogenousGrowth
