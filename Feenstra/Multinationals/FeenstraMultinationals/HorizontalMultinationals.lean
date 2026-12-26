/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.BorderEffects
import FeenstraGravityIncreasingReturns.CESMonopolisticCompetition
import FeenstraGravityIncreasingReturns.Dispersion

/-!
# Horizontal multinationals: Markusen–Venables (Feenstra, Chapter 11, pp. 386–390)

A firm in country `i` already sells at home and chooses between exporting to `j` (iceberg cost
`Tⁱʲ ≥ 1`, f.o.b. price `pⁱ`, c.i.f. price `pⁱʲ = Tⁱʲpⁱ`) and opening a second plant in `j`
(plant fixed cost `αʲ` paid at the wage `wʲ`). Labour is the only factor, marginal labour `β`.

* (11.2)–(11.3): CES demand `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` with price index
  `Pʲ = (Σᵢ Nⁱ(pⁱʲ)^{1−σ})^{1/(1−σ)}`: Chapter 5's (5.24)–(5.25) (`borderDemand`,
  `borderPriceIndex`) at the c.i.f. prices; the demands maximise utility, exhaust the budget and
  `Pʲ` is the utility price index (`equation_11_2`, `equation_11_3`).
* (11.4): export profit `pⁱyⁱ − wⁱβyⁱ = (pⁱ − wⁱβ)Tⁱʲcⁱʲ` (`equation_11_4`); it is the monopoly
  profit for the demand `k p^{−σ}`, `k = (Tⁱʲ)^{1−σ}(Pʲ)^{σ−1}Yʲ`
  (`horizontalExportProfit_eq_priceProfit`), so the optimal price is `pⁱ(1 − 1/σ) = βwⁱ`, the
  unique maximiser (`horizontal_optimal_price`, from Chapter 5's `equation_5_10_markup`).
* (11.5): the maximised export profit is `pⁱyⁱ/σ = (1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ` (`equation_11_5`).
* (11.2′), (11.5′): plant profit `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ` (`equation_11_5_prime`). The
  printed (11.5′) has `wⁱαʲ`: false whenever `wⁱ ≠ wʲ` and `αʲ ≠ 0`
  (`equation_11_5_prime_printed_false`).
* (11.6), (11.6′): plant beats export (`horizontalPlantBeatsExport`), equivalent to comparing the
  profits (11.5′) and (11.5) (`equation_11_6`).
* (11.7): (11.6) and (11.6′) imply the product condition (`equation_11_7`); it is necessary but
  not sufficient (`equation_11_7_not_sufficient`).
* **Markusen–Venables theorem**, with prices, price indexes and wages held fixed (the text's own
  reading, footnotes 12–13): (a) higher transport costs preserve (11.6), (11.6′) and (11.7)
  (`markusenVenables_a`), and footnote 12's monotonicity of the two sides of (11.7) in `T`
  (`footnote_11_12_transport`); (b) lower plant fixed costs preserve them
  (`markusenVenables_b`, `footnote_11_12_fixedCost`); (c) scaling both GDPs up (shares fixed)
  preserves (11.6), (11.6′) and (11.7) (`markusenVenables_c_size`), and with symmetric cost
  terms more similar GDPs (sum fixed) preserve (11.7) (`markusenVenables_c_similar_symmetric`).
  As stated without the symmetry, "more similar GDPs" is false: with fixed costs differing
  across countries, equalising GDPs at a fixed total destroys both (11.6) and (11.6′)
  (`markusenVenables_c_similarity_printed_false`) and also (11.7)
  (`markusenVenables_c_similarity_11_7_printed_false`).
* (11.8): `YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ = (Yⁱ + Yʲ)²[1 − (sⁱ)² − (sʲ)²]/2`, and the dispersion index is
  at most `1/2`, with equality iff the shares are equal (Chapter 5's `helpmanDispersion`)
  (`equation_11_8`, `markusenVenables_dispersion_le`, `markusenVenables_dispersion_eq_half_iff`);
  (11.7′) is (11.7) divided by `Yⁱ + Yʲ` (`equation_11_7_prime`).
-/

namespace Feenstra.Multinationals

open Real Finset Feenstra.GravityIncreasingReturns TIO.Monopoly

/-- Feenstra, (11.2), p. 387: with the c.i.f. prices `pⁱʲ = Tⁱʲpⁱ`, `σ > 1`, positive varieties
and prices, the CES demands `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` maximise `Σᵢ Nⁱ cᵢ^{(σ−1)/σ}` over
bundles within the budget `Yʲ`, and they exhaust it (Chapter 5's (5.24)). -/
theorem equation_11_2 {ι : Type*} [Fintype ι] [Nonempty ι] {N p T : ι → ℝ} {σ Y : ℝ}
    (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hT : ∀ i, 0 < T i) (hσ : 1 < σ) (hY : 0 < Y) :
    (∀ c' : ι → ℝ, (∀ i, 0 ≤ c' i) → ∑ i, N i * (T i * p i) * c' i ≤ Y →
      ∑ i, N i * c' i ^ ((σ - 1) / σ) ≤
        ∑ i, N i * borderDemand N (fun i => T i * p i) σ Y i ^ ((σ - 1) / σ)) ∧
      ∑ i, N i * (T i * p i) * borderDemand N (fun i => T i * p i) σ Y i = Y := by
  have hc : ∀ i, 0 < T i * p i := fun i => mul_pos (hT i) (hp i)
  exact ⟨fun c' hc' hbud => equation_5_24 hN hc hσ hY c' hc' hbud,
    border_demand_budget Y hN hc (by linarith)⟩

/-- Feenstra, (11.3), p. 387: `(Pʲ)^{1−σ} = Σᵢ Nⁱ(pⁱʲ)^{1−σ}`, and `Pʲ` is the utility price
index: at the demands (11.2) utility is `(Yʲ/Pʲ)^{(σ−1)/σ}` (Chapter 5's (5.25)). -/
theorem equation_11_3 {ι : Type*} [Fintype ι] [Nonempty ι] {N p : ι → ℝ} {σ Y : ℝ}
    (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hY : 0 < Y) :
    borderPriceIndex N p σ ^ (1 - σ) = ∑ i, N i * p i ^ (1 - σ) ∧
      ∑ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) =
        (Y / borderPriceIndex N p σ) ^ ((σ - 1) / σ) :=
  ⟨borderPriceIndex_rpow hN hp (by linarith),
    equation_5_25 hN hp (by linarith) (by linarith) hY⟩

/-- Feenstra, (11.4), p. 387: the export profit at the f.o.b. price `pⁱ`,
`(pⁱ − wⁱβ)Tⁱʲcⁱʲ` with `cⁱʲ = (Tⁱʲpⁱ/Pʲ)^{−σ}(Yʲ/Pʲ)`. -/
noncomputable def horizontalExportProfit (σ β wi Tij Pj Yj pi : ℝ) : ℝ :=
  (pi - wi * β) * Tij * ((Tij * pi / Pj) ^ (-σ) * (Yj / Pj))

/-- Feenstra, (11.5′), p. 388: the profit of a plant in `j` selling locally at `pʲ`,
`pʲyʲ − wʲ(βyʲ + αʲ)` with `yʲ = cʲ = (pʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` (11.2′). -/
noncomputable def horizontalPlantProfit (σ β wj αj Pj Yj pj : ℝ) : ℝ :=
  pj * ((pj / Pj) ^ (-σ) * (Yj / Pj)) - wj * (β * ((pj / Pj) ^ (-σ) * (Yj / Pj)) + αj)

/-- Feenstra, (11.6), p. 388: a second plant in `j` is at least as profitable as exporting
from `i`: `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ ≥ (1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ`. With the roles of `i` and `j`
exchanged this is (11.6′). -/
def horizontalPlantBeatsExport (σ wj αj pj Pj Yj pi Tij : ℝ) : Prop :=
  (1 / σ) * (pi * Tij / Pj) ^ (1 - σ) * Yj ≤ (1 / σ) * (pj / Pj) ^ (1 - σ) * Yj - wj * αj

/-- Feenstra, (11.7), p. 389: the product condition
`[1 − (TⁱʲTʲⁱ)^{1−σ}]YⁱYʲ(pⁱpʲ/PⁱPʲ)^{1−σ} ≥ σwⁱαⁱYʲ(pⁱTⁱʲ/Pʲ)^{1−σ} +
σwʲαʲYⁱ(pʲTʲⁱ/Pⁱ)^{1−σ} + σ²wⁱαⁱwʲαʲ`. -/
def horizontalProductCondition (σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj : ℝ) : Prop :=
  σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) + σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ) +
      σ ^ 2 * wi * αi * wj * αj ≤
    (1 - (Tij * Tji) ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ)

/-- Feenstra, (11.4), p. 387: with output `yⁱ = cⁱʲTⁱʲ` (iceberg costs), revenue less variable
cost is `pⁱyⁱ − wⁱβyⁱ = (pⁱ − wⁱβ)Tⁱʲcⁱʲ`. -/
theorem equation_11_4 (pi wi β Tij c : ℝ) :
    pi * (c * Tij) - wi * β * (c * Tij) = (pi - wi * β) * Tij * c := by ring

/-- The export profit is Tirole's monopoly profit for the demand `k p^{−σ}` in the f.o.b. price,
`k = (Tⁱʲ)^{1−σ}(Pʲ)^{σ−1}Yʲ`, with linear cost `βwⁱ q`. -/
theorem horizontalExportProfit_eq_priceProfit {σ β wi Tij Pj Yj pi : ℝ} (hT : 0 < Tij)
    (hP : 0 < Pj) (hp : 0 < pi) :
    horizontalExportProfit σ β wi Tij Pj Yj pi =
      priceProfit (fun x => Tij ^ (1 - σ) * Pj ^ (σ - 1) * Yj * x ^ (-σ))
        (fun q => β * wi * q) pi := by
  have e1 : (Tij * pi / Pj) ^ (-σ) = Tij ^ (-σ) * pi ^ (-σ) / Pj ^ (-σ) := by
    rw [div_rpow (mul_pos hT hp).le hP.le, mul_rpow hT.le hp.le]
  have e2 : Tij ^ (1 - σ) = Tij * Tij ^ (-σ) := by
    rw [sub_eq_add_neg, rpow_add hT, rpow_one]
  have e3 : Pj ^ (σ - 1) = Pj ^ σ / Pj := rpow_sub_one hP.ne' σ
  have e4 : Pj ^ (-σ) = (Pj ^ σ)⁻¹ := rpow_neg hP.le σ
  have h5 : 0 < Pj ^ σ := rpow_pos_of_pos hP σ
  rw [horizontalExportProfit, priceProfit, e1, e2, e3, e4]
  field_simp

/-- Feenstra, p. 388: for `σ > 1` and `βwⁱ > 0`, the export profit (11.4) is maximised over
`pⁱ > 0` by `pⁱ = σβwⁱ/(σ − 1)`, i.e. `pⁱ(1 − 1/σ) = βwⁱ`, and by no other price (Chapter 5's
`equation_5_10_markup`). -/
theorem horizontal_optimal_price {σ β wi Tij Pj Yj : ℝ} (hσ : 1 < σ) (hβw : 0 < β * wi)
    (hT : 0 < Tij) (hP : 0 < Pj) (hY : 0 < Yj) :
    (0 < σ * (β * wi) / (σ - 1) ∧ ∀ p, 0 < p →
      horizontalExportProfit σ β wi Tij Pj Yj p ≤
        horizontalExportProfit σ β wi Tij Pj Yj (σ * (β * wi) / (σ - 1))) ∧
      (∀ pm, 0 < pm → (∀ p, 0 < p → horizontalExportProfit σ β wi Tij Pj Yj p ≤
        horizontalExportProfit σ β wi Tij Pj Yj pm) → pm = σ * (β * wi) / (σ - 1)) ∧
      σ * (β * wi) / (σ - 1) * (1 - 1 / σ) = β * wi := by
  have hk : 0 < Tij ^ (1 - σ) * Pj ^ (σ - 1) * Yj :=
    mul_pos (mul_pos (rpow_pos_of_pos hT _) (rpow_pos_of_pos hP _)) hY
  obtain ⟨⟨hpos, hmax⟩, huniq⟩ := equation_5_10_markup hk hβw hσ
  refine ⟨⟨hpos, fun p hp => ?_⟩, fun pm hpm hmaxm => ?_, ?_⟩
  · rw [horizontalExportProfit_eq_priceProfit hT hP hp,
      horizontalExportProfit_eq_priceProfit hT hP hpos]
    exact hmax p hp
  · refine huniq pm ⟨hpm, fun p hp => ?_⟩
    have := hmaxm p hp
    rwa [horizontalExportProfit_eq_priceProfit hT hP hp,
      horizontalExportProfit_eq_priceProfit hT hP hpm] at this
  · have : σ - 1 ≠ 0 := by linarith
    have : σ ≠ 0 := by linarith
    field_simp

/-- Feenstra, (11.5), p. 388: at the optimal price `pⁱ(1 − 1/σ) = βwⁱ` the export profit is
`pⁱyⁱ/σ = (pⁱTⁱʲ/σ)(pⁱTⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ) = (1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ`. -/
theorem equation_11_5 {σ β wi Tij Pj Yj pi : ℝ} (hT : 0 < Tij) (hP : 0 < Pj)
    (hp : 0 < pi) (hopt : pi * (1 - 1 / σ) = β * wi) :
    horizontalExportProfit σ β wi Tij Pj Yj pi =
        pi * (Tij * ((pi * Tij / Pj) ^ (-σ) * (Yj / Pj))) / σ ∧
      pi * (Tij * ((pi * Tij / Pj) ^ (-σ) * (Yj / Pj))) / σ =
        pi * Tij / σ * (pi * Tij / Pj) ^ (-σ) * (Yj / Pj) ∧
      pi * Tij / σ * (pi * Tij / Pj) ^ (-σ) * (Yj / Pj) =
        1 / σ * (pi * Tij / Pj) ^ (1 - σ) * Yj := by
  have hm : pi - wi * β = pi / σ := by
    have : pi - pi / σ = β * wi := by rw [← hopt]; ring
    linarith
  have hv := border_value_identity (σ := σ) (Y := Yj) (mul_pos hp hT) hP
  refine ⟨?_, by ring, ?_⟩
  · rw [horizontalExportProfit, hm, mul_comm Tij pi]; ring
  · have : pi * Tij / σ * (pi * Tij / Pj) ^ (-σ) * (Yj / Pj) =
        1 / σ * (pi * Tij * ((pi * Tij / Pj) ^ (-σ) * (Yj / Pj))) := by ring
    rw [this, hv]; ring

/-- Feenstra, (11.5′), p. 388, corrected: at the optimal price `pʲ(1 − 1/σ) = βwʲ` the plant
profit is `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ` (the fixed cost is paid at country `j`'s wage). -/
theorem equation_11_5_prime {σ β wj αj Pj Yj pj : ℝ} (hP : 0 < Pj) (hp : 0 < pj)
    (hopt : pj * (1 - 1 / σ) = β * wj) :
    horizontalPlantProfit σ β wj αj Pj Yj pj = 1 / σ * (pj / Pj) ^ (1 - σ) * Yj - wj * αj := by
  have hm : pj - wj * β = pj / σ := by
    have : pj - pj / σ = β * wj := by rw [← hopt]; ring
    linarith
  have hv := border_value_identity (σ := σ) (Y := Yj) hp hP
  have : horizontalPlantProfit σ β wj αj Pj Yj pj =
      1 / σ * (pj * ((pj / Pj) ^ (-σ) * (Yj / Pj))) - wj * αj := by
    rw [horizontalPlantProfit]
    have : pj * ((pj / Pj) ^ (-σ) * (Yj / Pj)) -
        wj * (β * ((pj / Pj) ^ (-σ) * (Yj / Pj)) + αj) =
        (pj - wj * β) * ((pj / Pj) ^ (-σ) * (Yj / Pj)) - wj * αj := by ring
    rw [this, hm]; ring
  rw [this, hv]; ring

/-- Feenstra, (11.5′), p. 388, as printed with `wⁱαʲ` in place of `wʲαʲ`, is false: `σ = 2`,
`β = 1`, `wʲ = 1`, `pʲ = 2` (optimal), `Pʲ = 2`, `Yʲ = 2`, `αʲ = 1` give plant profit `0`, while
the printed right side with `wⁱ = 2` is `−1`. -/
theorem equation_11_5_prime_printed_false :
    ¬ ∀ σ β wi wj αj Pj Yj pj : ℝ, 1 < σ → 0 < Pj → 0 < pj → pj * (1 - 1 / σ) = β * wj →
      horizontalPlantProfit σ β wj αj Pj Yj pj = 1 / σ * (pj / Pj) ^ (1 - σ) * Yj - wi * αj := by
  intro h
  have h1 := h 2 1 2 1 1 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := equation_11_5_prime (σ := 2) (β := 1) (wj := 1) (αj := 1) (Pj := 2) (Yj := 2)
    (pj := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [h2] at h1
  norm_num at h1

/-- Feenstra, (11.6), p. 388: at optimal prices, the plant profit (11.5′) is at least the export
profit (11.5) iff the condition (11.6) holds. -/
theorem equation_11_6 {σ β wi wj αj Tij Pj Yj pi pj : ℝ} (hT : 0 < Tij)
    (hP : 0 < Pj) (hpi : 0 < pi) (hpj : 0 < pj) (hopti : pi * (1 - 1 / σ) = β * wi)
    (hoptj : pj * (1 - 1 / σ) = β * wj) :
    horizontalExportProfit σ β wi Tij Pj Yj pi ≤ horizontalPlantProfit σ β wj αj Pj Yj pj ↔
      horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij := by
  obtain ⟨e1, e2, e3⟩ := equation_11_5 (Yj := Yj) hT hP hpi hopti
  rw [e1, e2, e3, equation_11_5_prime hP hpj hoptj, horizontalPlantBeatsExport]

/-- Feenstra, (11.7), p. 389: (11.6) and (11.6′) together imply the product condition (11.7)
(move the fixed costs right, multiply by `σ`, multiply the two inequalities). -/
theorem equation_11_7 {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj : ℝ} (hσ : 0 < σ)
    (hTij : 0 < Tij) (hTji : 0 < Tji) (hYi : 0 < Yi) (hYj : 0 < Yj) (hpi : 0 < pi)
    (hpj : 0 < pj) (hPi : 0 < Pi) (hPj : 0 < Pj) (hwαi : 0 ≤ wi * αi) (hwαj : 0 ≤ wj * αj)
    (h6 : horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij)
    (h6' : horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji) :
    horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj := by
  unfold horizontalPlantBeatsExport at h6 h6'
  unfold horizontalProductCondition
  have e : ∀ x : ℝ, σ * (1 / σ * x) = x := fun x => by field_simp
  have hj : (pi * Tij / Pj) ^ (1 - σ) * Yj + σ * (wj * αj) ≤ (pj / Pj) ^ (1 - σ) * Yj := by
    have := mul_le_mul_of_nonneg_left h6 hσ.le
    rw [mul_sub, mul_assoc (1 / σ), mul_assoc (1 / σ), e, e] at this
    linarith
  have hi : (pj * Tji / Pi) ^ (1 - σ) * Yi + σ * (wi * αi) ≤ (pi / Pi) ^ (1 - σ) * Yi := by
    have := mul_le_mul_of_nonneg_left h6' hσ.le
    rw [mul_sub, mul_assoc (1 / σ), mul_assoc (1 / σ), e, e] at this
    linarith
  have hBj : 0 ≤ (pi * Tij / Pj) ^ (1 - σ) * Yj := mul_nonneg (rpow_nonneg (by positivity) _) hYj.le
  have hBi : 0 ≤ (pj * Tji / Pi) ^ (1 - σ) * Yi := mul_nonneg (rpow_nonneg (by positivity) _) hYi.le
  have hprod := mul_le_mul hi hj (by positivity) (le_trans (by positivity) hi)
  have k0 : (pi / Pi) ^ (1 - σ) * (pj / Pj) ^ (1 - σ) = (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
    rw [← mul_rpow (div_pos hpi hPi).le (div_pos hpj hPj).le]
    congr 1; field_simp
  have key : pj * Tji / Pi * (pi * Tij / Pj) = Tij * Tji * (pi * pj / (Pi * Pj)) := by
    field_simp
  have k1 : (pj * Tji / Pi) ^ (1 - σ) * (pi * Tij / Pj) ^ (1 - σ) =
      (Tij * Tji) ^ (1 - σ) * (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
    rw [← mul_rpow (by positivity : (0 : ℝ) ≤ pj * Tji / Pi)
        (by positivity : (0 : ℝ) ≤ pi * Tij / Pj),
      ← mul_rpow (mul_pos hTij hTji).le (by positivity : (0 : ℝ) ≤ pi * pj / (Pi * Pj)), key]
  have eA : (pi / Pi) ^ (1 - σ) * Yi * ((pj / Pj) ^ (1 - σ) * Yj) =
      (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
    rw [← k0]; ring
  have eB : (pj * Tji / Pi) ^ (1 - σ) * Yi * ((pi * Tij / Pj) ^ (1 - σ) * Yj) =
      (Tij * Tji) ^ (1 - σ) * ((Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ)) := by
    have : (pj * Tji / Pi) ^ (1 - σ) * Yi * ((pi * Tij / Pj) ^ (1 - σ) * Yj) =
        ((pj * Tji / Pi) ^ (1 - σ) * (pi * Tij / Pj) ^ (1 - σ)) * (Yi * Yj) := by ring
    rw [this, k1]; ring
  nlinarith [hprod, eA, eB]

/-- Feenstra, p. 389: (11.7) is only a necessary condition. With `σ = 2`, `Tⁱʲ = Tʲⁱ = 2`, all
prices, price indexes and wages one, `αⁱ = 1`, `αʲ = 0`, `Yⁱ = 2`, `Yʲ = 1`, (11.7) holds
(`3/2 ≥ 1`) but (11.6′) fails (`0 < 1/2`). -/
theorem equation_11_7_not_sufficient :
    horizontalProductCondition 2 2 2 2 1 1 1 1 1 1 1 1 0 ∧
      ¬ horizontalPlantBeatsExport 2 1 1 1 1 2 1 2 := by
  unfold horizontalProductCondition horizontalPlantBeatsExport
  norm_num [rpow_neg_one]

/-- Feenstra, footnote 12, p. 389, transport costs: for `σ > 1`, with prices and price indexes
fixed, raising `Tⁱʲ` and `Tʲⁱ` raises the left side of (11.7) and lowers its right side. -/
theorem footnote_11_12_transport {σ Tij Tji Tij' Tji' Yi Yj pi pj Pi Pj wi wj αi αj : ℝ}
    (hσ : 1 < σ) (hTij : 0 < Tij) (hTji : 0 < Tji) (hij : Tij ≤ Tij') (hji : Tji ≤ Tji')
    (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi) (hPj : 0 < Pj)
    (hwαi : 0 ≤ wi * αi) (hwαj : 0 ≤ wj * αj) :
    (1 - (Tij * Tji) ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) ≤
        (1 - (Tij' * Tji') ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) ∧
      σ * wi * αi * Yj * (pi * Tij' / Pj) ^ (1 - σ) +
          σ * wj * αj * Yi * (pj * Tji' / Pi) ^ (1 - σ) ≤
        σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) +
          σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ) := by
  have hz : 1 - σ ≤ 0 := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hT : (Tij' * Tji') ^ (1 - σ) ≤ (Tij * Tji) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (mul_pos hTij hTji) (mul_le_mul hij hji hTji.le (by linarith)) hz
  have h1 : (pi * Tij' / Pj) ^ (1 - σ) ≤ (pi * Tij / Pj) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij hpi.le) hPj.le) hz
  have h2 : (pj * Tji' / Pi) ^ (1 - σ) ≤ (pj * Tji / Pi) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hji hpj.le) hPi.le) hz
  have hX : 0 ≤ (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ) :=
    mul_nonneg (mul_nonneg hYi hYj) (rpow_nonneg (by positivity) _)
  have ci : 0 ≤ σ * (wi * αi) * Yj := mul_nonneg (mul_nonneg hσ0 hwαi) hYj
  have cj : 0 ≤ σ * (wj * αj) * Yi := mul_nonneg (mul_nonneg hσ0 hwαj) hYi
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hT hX]
  · nlinarith [mul_le_mul_of_nonneg_left h1 ci, mul_le_mul_of_nonneg_left h2 cj]

/-- Feenstra, footnote 12, p. 389, fixed costs: the right side of (11.7) is increasing in the
plant fixed costs `αⁱ`, `αʲ` (given nonnegative wages, GDPs and fixed costs). -/
theorem footnote_11_12_fixedCost {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj αi' αj' : ℝ}
    (hσ : 0 ≤ σ) (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hαi : 0 ≤ αi')
    (hαj : 0 ≤ αj') (hi : αi' ≤ αi) (hj : αj' ≤ αj) (hpi : 0 < pi) (hpj : 0 < pj)
    (hPi : 0 < Pi) (hPj : 0 < Pj) (hTij : 0 < Tij) (hTji : 0 < Tji) :
    σ * wi * αi' * Yj * (pi * Tij / Pj) ^ (1 - σ) + σ * wj * αj' * Yi * (pj * Tji / Pi) ^ (1 - σ) +
        σ ^ 2 * wi * αi' * wj * αj' ≤
      σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) + σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ) +
        σ ^ 2 * wi * αi * wj * αj := by
  have h1 : 0 ≤ σ * wi * Yj * (pi * Tij / Pj) ^ (1 - σ) := by positivity
  have h2 : 0 ≤ σ * wj * Yi * (pj * Tji / Pi) ^ (1 - σ) := by positivity
  have h3 : 0 ≤ σ ^ 2 * wi * wj := by positivity
  have h4 : αi' * αj' ≤ αi * αj := mul_le_mul hi hj hαj (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hi h1, mul_le_mul_of_nonneg_left hj h2,
    mul_le_mul_of_nonneg_left h4 h3]

/-- **Markusen–Venables theorem (a)**, p. 389 (Markusen and Venables 1998, 2000; Markusen 2002),
with prices, price indexes and wages held fixed: for `σ > 1`, if horizontal multinationals pay
(both (11.6) and (11.6′) hold) at transport costs `(Tⁱʲ, Tʲⁱ)`, they still pay at higher
transport costs; and the necessary condition (11.7) is preserved too. -/
theorem markusenVenables_a {σ Tij Tji Tij' Tji' Yi Yj pi pj Pi Pj wi wj αi αj : ℝ}
    (hσ : 1 < σ) (hTij : 0 < Tij) (hTji : 0 < Tji) (hij : Tij ≤ Tij') (hji : Tji ≤ Tji')
    (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi) (hPj : 0 < Pj)
    (hwαi : 0 ≤ wi * αi) (hwαj : 0 ≤ wj * αj) :
    (horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij →
        horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij') ∧
      (horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji →
        horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji') ∧
      (horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj →
        horizontalProductCondition σ Tij' Tji' Yi Yj pi pj Pi Pj wi wj αi αj) := by
  have hz : 1 - σ ≤ 0 := by linarith
  have hσ0 : 0 < 1 / σ := by positivity
  have h1 : (pi * Tij' / Pj) ^ (1 - σ) ≤ (pi * Tij / Pj) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij hpi.le) hPj.le) hz
  have h2 : (pj * Tji' / Pi) ^ (1 - σ) ≤ (pj * Tji / Pi) ^ (1 - σ) :=
    rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hji hpj.le) hPi.le) hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hσ0.le, mul_nonneg hσ0.le hYj]
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ0.le, mul_nonneg hσ0.le hYi]
  · unfold horizontalProductCondition at h ⊢
    obtain ⟨hl, hr⟩ := footnote_11_12_transport (αi := αi) (αj := αj) (wi := wi) (wj := wj) hσ
      hTij hTji hij hji hYi hYj hpi hpj hPi hPj hwαi hwαj
    linarith

/-- **Markusen–Venables theorem (b)**, p. 389, with prices, price indexes and wages fixed: lower
plant fixed costs preserve (11.6), (11.6′) and (11.7). -/
theorem markusenVenables_b {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj αi' αj' : ℝ}
    (hσ : 0 ≤ σ) (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hαi : 0 ≤ αi')
    (hαj : 0 ≤ αj') (hi : αi' ≤ αi) (hj : αj' ≤ αj) (hpi : 0 < pi) (hpj : 0 < pj)
    (hPi : 0 < Pi) (hPj : 0 < Pj) (hTij : 0 < Tij) (hTji : 0 < Tji) :
    (horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij →
        horizontalPlantBeatsExport σ wj αj' pj Pj Yj pi Tij) ∧
      (horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji →
        horizontalPlantBeatsExport σ wi αi' pi Pi Yi pj Tji) ∧
      (horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj →
        horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi' αj') := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hj hwj]
  · unfold horizontalPlantBeatsExport at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hi hwi]
  · unfold horizontalProductCondition at h ⊢
    have := footnote_11_12_fixedCost hσ hwi hwj hYi hYj hαi hαj hi hj hpi hpj hPi hPj hTij hTji
      (Tij := Tij) (Tji := Tji)
    linarith

/-- **Markusen–Venables theorem (c)**, higher GDPs, p. 390, with prices, price indexes and wages
fixed: scaling both GDPs up by `k ≥ 1` (shares fixed) preserves (11.6), (11.6′) and (11.7). -/
theorem markusenVenables_c_size {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj k : ℝ} (hσ : 0 < σ)
    (hk : 1 ≤ k) (hYi : 0 ≤ Yi) (hYj : 0 ≤ Yj) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi)
    (hPj : 0 < Pj) (hTij : 0 < Tij) (hTji : 0 < Tji) (hwαi : 0 ≤ wi * αi)
    (hwαj : 0 ≤ wj * αj) :
    (horizontalPlantBeatsExport σ wj αj pj Pj Yj pi Tij →
        horizontalPlantBeatsExport σ wj αj pj Pj (k * Yj) pi Tij) ∧
      (horizontalPlantBeatsExport σ wi αi pi Pi Yi pj Tji →
        horizontalPlantBeatsExport σ wi αi pi Pi (k * Yi) pj Tji) ∧
      (horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj →
        horizontalProductCondition σ Tij Tji (k * Yi) (k * Yj) pi pj Pi Pj wi wj αi αj) := by
  have hk0 : 0 ≤ k - 1 := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold horizontalPlantBeatsExport at h ⊢
    -- the gap `(1/σ)(A − B)Yʲ − wʲαʲ` is affine in `Yʲ` with nonnegative slope
    have hg : 0 ≤ 1 / σ * (pj / Pj) ^ (1 - σ) * Yj - 1 / σ * (pi * Tij / Pj) ^ (1 - σ) * Yj := by
      linarith
    nlinarith [mul_nonneg hk0 hg]
  · unfold horizontalPlantBeatsExport at h ⊢
    have hg : 0 ≤ 1 / σ * (pi / Pi) ^ (1 - σ) * Yi - 1 / σ * (pj * Tji / Pi) ^ (1 - σ) * Yi := by
      linarith
    nlinarith [mul_nonneg hk0 hg]
  · unfold horizontalProductCondition at h ⊢
    set L := (1 - (Tij * Tji) ^ (1 - σ)) * (Yi * Yj) * (pi * pj / (Pi * Pj)) ^ (1 - σ)
    set R1 := σ * wi * αi * Yj * (pi * Tij / Pj) ^ (1 - σ) +
      σ * wj * αj * Yi * (pj * Tji / Pi) ^ (1 - σ)
    set K := σ ^ 2 * wi * αi * wj * αj
    have hR1 : 0 ≤ R1 := by
      have : 0 ≤ σ * (wi * αi) * Yj * (pi * Tij / Pj) ^ (1 - σ) := by positivity
      have : 0 ≤ σ * (wj * αj) * Yi * (pj * Tji / Pi) ^ (1 - σ) := by positivity
      simp only [R1]; nlinarith
    have hK : 0 ≤ K := by
      have : K = σ ^ 2 * (wi * αi) * (wj * αj) := by simp only [K]; ring
      rw [this]; positivity
    have eL : (1 - (Tij * Tji) ^ (1 - σ)) * (k * Yi * (k * Yj)) * (pi * pj / (Pi * Pj)) ^ (1 - σ)
        = k ^ 2 * L := by simp only [L]; ring
    have eR : σ * wi * αi * (k * Yj) * (pi * Tij / Pj) ^ (1 - σ) +
        σ * wj * αj * (k * Yi) * (pj * Tji / Pi) ^ (1 - σ) = k * R1 := by simp only [R1]; ring
    rw [eL, eR]
    have hk1 : k ≤ k ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hk1 hR1, mul_le_mul_of_nonneg_left h
      (by positivity : (0 : ℝ) ≤ k ^ 2), mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ k ^ 2) hK]

/-- **Markusen–Venables theorem (c)**, more similar GDPs, p. 390, under symmetric cost terms
(`σwⁱαⁱ(pⁱTⁱʲ/Pʲ)^{1−σ} = σwʲαʲ(pʲTʲⁱ/Pⁱ)^{1−σ} = a`, so the right side of (11.7) is
`a(Yⁱ + Yʲ) + σ²wⁱαⁱwʲαʲ`) and `(TⁱʲTʲⁱ)^{1−σ} ≤ 1`: moving to GDPs with the same sum and a
larger product (more similar sizes) preserves (11.7). -/
theorem markusenVenables_c_similar_symmetric
    {σ Tij Tji Yi Yj Yi' Yj' pi pj Pi Pj wi wj αi αj : ℝ}
    (hsym : σ * wi * αi * (pi * Tij / Pj) ^ (1 - σ) = σ * wj * αj * (pj * Tji / Pi) ^ (1 - σ))
    (hT : (Tij * Tji) ^ (1 - σ) ≤ 1) (hpi : 0 < pi) (hpj : 0 < pj) (hPi : 0 < Pi)
    (hPj : 0 < Pj) (hsum : Yi' + Yj' = Yi + Yj) (hprod : Yi * Yj ≤ Yi' * Yj')
    (h : horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj) :
    horizontalProductCondition σ Tij Tji Yi' Yj' pi pj Pi Pj wi wj αi αj := by
  unfold horizontalProductCondition at h ⊢
  have hX : 0 ≤ (1 - (Tij * Tji) ^ (1 - σ)) * (pi * pj / (Pi * Pj)) ^ (1 - σ) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have e : ∀ a b : ℝ, σ * wi * αi * b * (pi * Tij / Pj) ^ (1 - σ) +
      σ * wj * αj * a * (pj * Tji / Pi) ^ (1 - σ) =
      σ * wi * αi * (pi * Tij / Pj) ^ (1 - σ) * (a + b) := by
    intro a b
    have : σ * wj * αj * a * (pj * Tji / Pi) ^ (1 - σ) =
        σ * wj * αj * (pj * Tji / Pi) ^ (1 - σ) * a := by ring
    rw [this, ← hsym]; ring
  rw [e] at h ⊢
  rw [hsum]
  nlinarith [mul_le_mul_of_nonneg_left hprod hX]

/-- Feenstra, p. 389, **Markusen–Venables theorem (c)** read literally ("GDPs more similar"),
is false without symmetry of costs across countries (footnote 13 concedes that share changes
move the right side). With `σ = 2`, `Tⁱʲ = Tʲⁱ = 2`, prices, price indexes and wages one, and
fixed costs `αⁱ = 13/100`, `αʲ = 1/100`, GDPs `(Yⁱ, Yʲ) = (3/5, 2/5)` support a horizontal
multinational ((11.6) and (11.6′) hold), but the more similar `(1/2, 1/2)`, with the same total,
does not ((11.6′) fails). -/
theorem markusenVenables_c_similarity_printed_false :
    (horizontalPlantBeatsExport 2 1 (1 / 100) 1 1 (2 / 5) 1 2 ∧
        horizontalPlantBeatsExport 2 1 (13 / 100) 1 1 (3 / 5) 1 2) ∧
      ¬ (horizontalPlantBeatsExport 2 1 (1 / 100) 1 1 (1 / 2) 1 2 ∧
        horizontalPlantBeatsExport 2 1 (13 / 100) 1 1 (1 / 2) 1 2) ∧
      (3 / 5 : ℝ) + 2 / 5 = 1 / 2 + 1 / 2 ∧ |(1 / 2 : ℝ) - 1 / 2| < |(3 / 5 : ℝ) - 2 / 5| := by
  unfold horizontalPlantBeatsExport
  norm_num [rpow_neg_one, abs_of_pos]

/-- The same failure for the necessary condition (11.7): with `σ = 2`, `Tⁱʲ = 2`, `Tʲⁱ = 1`,
prices, price indexes and wages one, `αⁱ = 1/5`, `αʲ = 7/500`, (11.7) holds at
`(Yⁱ, Yʲ) = (4/5, 1/5)` but fails at the more similar `(1/2, 1/2)`. -/
theorem markusenVenables_c_similarity_11_7_printed_false :
    horizontalProductCondition 2 2 1 (4 / 5) (1 / 5) 1 1 1 1 1 1 (1 / 5) (7 / 500) ∧
      ¬ horizontalProductCondition 2 2 1 (1 / 2) (1 / 2) 1 1 1 1 1 1 (1 / 5) (7 / 500) := by
  unfold horizontalProductCondition
  norm_num [rpow_neg_one]

/-- Feenstra, (11.8), p. 389: with `sⁱ = Yⁱ/(Yⁱ + Yʲ)`, `sʲ = Yʲ/(Yⁱ + Yʲ)`,
`YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ = (Yⁱ + Yʲ)²[1 − (sⁱ)² − (sʲ)²]/2`, the bracket being Chapter 5's size
dispersion index. -/
theorem equation_11_8 {Yi Yj : ℝ} (h : 0 < Yi + Yj) :
    Yi * Yj = (Yi + Yj) ^ 2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) ∧
      (Yi + Yj) ^ 2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) =
        (Yi + Yj) ^ 2 * helpmanDispersion ![Yi / (Yi + Yj), Yj / (Yi + Yj)] / 2 := by
  have hne := h.ne'
  refine ⟨by field_simp, ?_⟩
  simp only [helpmanDispersion, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Feenstra, p. 389: for two countries the dispersion index `1 − (sⁱ)² − (sʲ)²` is at most `1/2`
(Chapter 5's `helpmanDispersion_le`). -/
theorem markusenVenables_dispersion_le {si sj : ℝ} (hs : si + sj = 1) :
    helpmanDispersion ![si, sj] ≤ 1 / 2 := by
  have := helpmanDispersion_le ![si, sj] (by simpa [Fin.sum_univ_two] using hs)
  norm_num at this ⊢
  linarith

/-- Feenstra, p. 389: the dispersion index takes its highest value `1/2` exactly when the
countries are the same size (Chapter 5's `helpmanDispersion_eq_max_iff`). -/
theorem markusenVenables_dispersion_eq_half_iff {si sj : ℝ} (hs : si + sj = 1) :
    helpmanDispersion ![si, sj] = 1 / 2 ↔ si = sj := by
  have h := helpmanDispersion_eq_max_iff ![si, sj] (by simpa [Fin.sum_univ_two] using hs)
  norm_num [Fin.forall_fin_two] at h
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
  · intro e; constructor <;> linarith

/-- Feenstra, (11.7′), p. 390: dividing (11.7) by `Yⁱ + Yʲ > 0`: (11.7) holds iff
`[1 − (TⁱʲTʲⁱ)^{1−σ}](Yⁱ + Yʲ)(Dⁱʲ/2)(pⁱpʲ/PⁱPʲ)^{1−σ} ≥ σwⁱαⁱsʲ(pⁱTⁱʲ/Pʲ)^{1−σ} +
σwʲαʲsⁱ(pʲTʲⁱ/Pⁱ)^{1−σ} + σ²wⁱαⁱwʲαʲ/(Yⁱ + Yʲ)`, with `Dⁱʲ` the dispersion index. -/
theorem equation_11_7_prime {σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj : ℝ} (h : 0 < Yi + Yj) :
    horizontalProductCondition σ Tij Tji Yi Yj pi pj Pi Pj wi wj αi αj ↔
      σ * wi * αi * (Yj / (Yi + Yj)) * (pi * Tij / Pj) ^ (1 - σ) +
          σ * wj * αj * (Yi / (Yi + Yj)) * (pj * Tji / Pi) ^ (1 - σ) +
          σ ^ 2 * wi * αi * wj * αj / (Yi + Yj) ≤
        (1 - (Tij * Tji) ^ (1 - σ)) * (Yi + Yj) *
          (helpmanDispersion ![Yi / (Yi + Yj), Yj / (Yi + Yj)] / 2) *
          (pi * pj / (Pi * Pj)) ^ (1 - σ) := by
  obtain ⟨e1, e2⟩ := equation_11_8 h
  have eprod : Yi * Yj =
      (Yi + Yj) * ((Yi + Yj) * helpmanDispersion ![Yi / (Yi + Yj), Yj / (Yi + Yj)] / 2) := by
    rw [e1, e2]; ring
  unfold horizontalProductCondition
  rw [← div_le_div_iff_of_pos_right h]
  have hne := h.ne'
  rw [eprod]
  constructor <;> intro hh <;>
    · convert hh using 1 <;> field_simp

end Feenstra.Multinationals
