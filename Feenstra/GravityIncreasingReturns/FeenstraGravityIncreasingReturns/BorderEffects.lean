/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RealExchangeRate.CESIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Border effects in the gravity model

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 151–153: the Canada–U.S.
numerical example (p. 151) and the CES gravity model with iceberg costs, (5.21)–(5.26).

* The 10:1 example as exact rational arithmetic (`border_example_canada`, `border_example_us`).
  The figures used (Canada sells 10% at home, the U.S. exports 10%) are exactly those of a U.S.
  economy **nine** times Canada's, not ten: with frictionless gravity the home share is the
  country's world share, and balanced trade then forces the 9:1 ratio
  (`border_example_sizes`, `border_example_ten_printed_false`). The exact 10:1 figures give
  ratios `12` and `21/10` (`border_example_ten_exact`), so the conclusion stands.
* (5.21)–(5.22): with equal consumption of every product of a source country, utility is
  `Σᵢ Nⁱ (cⁱʲ)^{(σ−1)/σ}` (`border_equation_5_22`); iceberg prices `pⁱʲ = Tⁱʲpⁱ`
  (`border_iceberg`).
* (5.24)–(5.25), for any finite set of source countries (generalising the two-good
  `ObstfeldRogoff.RealExchangeRate.CESIndex`): the demands `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` with
  `Pʲ = (Σᵢ Nⁱ(pⁱʲ)^{1−σ})^{1/(1−σ)}` exhaust the budget (5.23) (`border_demand_budget`),
  maximise (5.22) subject to it (`equation_5_24`, by the tangent-line bound
  `ces_rpow_le_tangent`), and give utility `(Yʲ/Pʲ)^{(σ−1)/σ}` (`equation_5_25`).
* (5.26): `Xⁱʲ = Nⁱpⁱʲcⁱʲ = NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}` (`equation_5_26`); imports sum to expenditure
  (`border_imports_sum`); a higher iceberg cost lowers exports at given `Pʲ`
  (`border_exports_strictAnti_cost`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset ObstfeldRogoff.RealExchangeRate.CESIndex

/-! ### The Canada–U.S. example (p. 151) -/

/-- Feenstra, p. 151, Canada: internal sales rise from 10% to 55% of GDP (by `11/2`), exports to
the U.S. fall from 90% to 45% (by `1/2`), so internal trade rises 11 times relative to
cross-border trade. -/
theorem border_example_canada :
    (55 / 100 : ℚ) / (10 / 100) = 11 / 2 ∧ (45 / 100 : ℚ) / (90 / 100) = 1 / 2 ∧
      (55 / 100 : ℚ) / (10 / 100) / ((45 / 100) / (90 / 100)) = 11 := by
  norm_num

/-- Feenstra, p. 151, United States: internal sales rise from 90% to 95% of output, exports to
Canada fall from 10% to 5%, so cross-state trade rises `19/9` times relative to cross-border
trade, "slightly more than 2". -/
theorem border_example_us :
    (95 / 100 : ℚ) / (90 / 100) / ((5 / 100) / (10 / 100)) = 19 / 9 ∧
      (2 : ℚ) < 19 / 9 ∧ (19 / 9 : ℚ) < 11 / 5 := by
  norm_num

/-- Feenstra, p. 151: in a two-country frictionless gravity model (5.14) a country's sales at
home over its GDP equal its world share `Y/(Y + Y*)`. With the example's figures (Canada sells
`1/10` at home; the U.S. exports `1/10` of its output; Canadian exports `9/10·Y_CA` equal U.S.
exports `1/10·Y_US`, i.e. balanced trade) the U.S. economy is exactly nine times Canada's; the
same balance holds after the border with `45/100·Y_CA = 5/100·Y_US`. -/
theorem border_example_sizes {YC YU : ℝ} (hC : 0 < YC) (hU : 0 < YU) :
    ((YC * YC / (YC + YU)) / YC = 1 / 10 ↔ YU = 9 * YC) ∧
      (9 / 10 * YC = 1 / 10 * YU ↔ YU = 9 * YC) ∧
      (45 / 100 * YC = 5 / 100 * YU ↔ YU = 9 * YC) := by
  have hs : YC + YU ≠ 0 := by linarith
  refine ⟨?_, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩
  rw [show YC * YC / (YC + YU) / YC = YC / (YC + YU) by field_simp, div_eq_div_iff hs (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 151, printed figures inconsistent: "the United States is 10 times bigger" and
"Canada sells 10% internally" with frictionless trade cannot both hold: with `Y_US = 10 Y_CA`
frictionless gravity gives Canada a home share of `1/11`. -/
theorem border_example_ten_printed_false {YC : ℝ} (hC : 0 < YC) :
    (YC * YC / (YC + 10 * YC)) / YC = 1 / 11 ∧ (YC * YC / (YC + 10 * YC)) / YC ≠ 1 / 10 := by
  have e : (YC * YC / (YC + 10 * YC)) / YC = 1 / 11 := by field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  norm_num

/-- Feenstra, p. 151, the example redone with exact 10:1 sizes: Canada's home share goes from
`1/11` to `6/11` when its exports are halved from `10/11` to `5/11` (internal trade rises 12 times
relative to cross-border); the U.S. home share goes from `10/11` to `21/22` while exports halve
from `1/11` to `1/22` (a relative rise of `21/10`); trade stays balanced
(`5/11·Y = 1/22·10Y`). -/
theorem border_example_ten_exact :
    (6 / 11 : ℚ) / (1 / 11) / ((5 / 11) / (10 / 11)) = 12 ∧
      (21 / 22 : ℚ) / (10 / 11) / ((1 / 22) / (1 / 11)) = 21 / 10 ∧
      (5 / 11 : ℚ) = 1 / 22 * 10 := by
  norm_num

/-! ### The CES gravity model with iceberg costs (pp. 152–153) -/

/-- Feenstra, (5.21)–(5.22), p. 153: when country `j` consumes the same amount `cⁱʲ` of each of
the `Nⁱ` products of country `i`, the utility `Σᵢ Σₖ (cₖⁱʲ)^ρ` of (5.21) is `Σᵢ Nⁱ(cⁱʲ)^ρ`. -/
theorem border_equation_5_22 {C : ℕ} (N : Fin C → ℕ) (c : Fin C → ℝ) (ρ : ℝ) :
    ∑ i, ∑ _k : Fin (N i), c i ^ ρ = ∑ i, (N i : ℝ) * c i ^ ρ := by
  simp

/-- Feenstra, p. 152: iceberg costs `pⁱʲ = Tⁱʲpⁱ`. With `Tⁱⁱ = 1` the home price is the f.o.b.
price, and with `Tⁱʲ ≥ 1`, `pⁱ ≥ 0` the c.i.f. price is at least the f.o.b. price; shipping
`Tⁱʲ` units delivers one, `Tⁱʲ − 1` melting on the way. -/
theorem border_iceberg {ι : Type*} (T : ι → ι → ℝ) (p : ι → ℝ) (hT : ∀ i, T i i = 1)
    (hT1 : ∀ i j, 1 ≤ T i j) (hp : ∀ i, 0 ≤ p i) :
    (∀ i, T i i * p i = p i) ∧ (∀ i j, p i ≤ T i j * p i) ∧
      ∀ i j, T i j - (T i j - 1) = 1 := by
  refine ⟨fun i => by rw [hT, one_mul], fun i j => ?_, fun _ _ => by ring⟩
  nlinarith [hT1 i j, hp i]

variable {ι : Type*} [Fintype ι]

/-- The CES price index (5.25), p. 153: `P = (Σᵢ Nⁱ pᵢ^{1−σ})^{1/(1−σ)}`. -/
noncomputable def borderPriceIndex (N p : ι → ℝ) (σ : ℝ) : ℝ :=
  (∑ i, N i * p i ^ (1 - σ)) ^ (1 / (1 - σ))

/-- The CES demand (5.24), p. 153: `cᵢ = (pᵢ/P)^{−σ}(Y/P)`. -/
noncomputable def borderDemand (N p : ι → ℝ) (σ Y : ℝ) (i : ι) : ℝ :=
  (p i / borderPriceIndex N p σ) ^ (-σ) * (Y / borderPriceIndex N p σ)

/-- The price index (5.25) is positive when all `Nⁱ, pⁱ > 0`. -/
theorem borderPriceIndex_pos [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) : 0 < borderPriceIndex N p σ := by
  have : 0 < ∑ i, N i * p i ^ (1 - σ) :=
    sum_pos (fun i _ => mul_pos (hN i) (rpow_pos_of_pos (hp i) _)) univ_nonempty
  exact rpow_pos_of_pos this _

/-- `P^{1−σ} = Σᵢ Nⁱ pᵢ^{1−σ}` (5.25), for `σ ≠ 1`. -/
theorem borderPriceIndex_rpow [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    borderPriceIndex N p σ ^ (1 - σ) = ∑ i, N i * p i ^ (1 - σ) := by
  have hpos : 0 < ∑ i, N i * p i ^ (1 - σ) :=
    sum_pos (fun i _ => mul_pos (hN i) (rpow_pos_of_pos (hp i) _)) univ_nonempty
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [borderPriceIndex, ← rpow_mul hpos.le, one_div, inv_mul_cancel₀ h1, rpow_one]

/-- The weights `Σᵢ Nⁱ (pᵢ/P)^{1−σ}` sum to one. -/
theorem border_weights_sum [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    ∑ i, N i * (p i / borderPriceIndex N p σ) ^ (1 - σ) = 1 := by
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have hPσ : 0 < borderPriceIndex N p σ ^ (1 - σ) := rpow_pos_of_pos hP _
  have e : ∑ i, N i * (p i / borderPriceIndex N p σ) ^ (1 - σ) =
      (∑ i, N i * p i ^ (1 - σ)) / borderPriceIndex N p σ ^ (1 - σ) := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [div_rpow (hp i).le hP.le]; ring
  rw [e, ← borderPriceIndex_rpow hN hp hσ]
  exact div_self hPσ.ne'

/-- The value identity behind (5.26): `p (p/P)^{−σ}(Y/P) = Y (p/P)^{1−σ}`. -/
theorem border_value_identity {p P σ Y : ℝ} (hp : 0 < p) (hP : 0 < P) :
    p * ((p / P) ^ (-σ) * (Y / P)) = Y * (p / P) ^ (1 - σ) := by
  have hq : 0 < p / P := div_pos hp hP
  rw [sub_eq_add_neg, rpow_add hq, rpow_one]
  field_simp

/-- Feenstra, (5.23)–(5.24), p. 153: the CES demands exhaust the budget,
`Σᵢ Nⁱ pᵢ cᵢ = Y`. -/
theorem border_demand_budget [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (Y : ℝ) (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    ∑ i, N i * p i * borderDemand N p σ Y i = Y := by
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have e : ∀ i, N i * p i * borderDemand N p σ Y i =
      Y * (N i * (p i / borderPriceIndex N p σ) ^ (1 - σ)) := by
    intro i
    rw [mul_assoc, borderDemand, border_value_identity (hp i) hP]
    ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, border_weights_sum hN hp hσ, mul_one]

/-- Feenstra, (5.24), p. 153: for `σ > 1`, `Nⁱ > 0`, `pⁱʲ > 0`, `Y > 0`, the demands
`cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` maximise the utility (5.22), `Σᵢ Nⁱ cᵢ^{(σ−1)/σ}`, over all
nonnegative bundles satisfying the budget (5.23), `Σᵢ Nⁱpᵢcᵢ ≤ Y`. -/
theorem equation_5_24 [Nonempty ι] {N p : ι → ℝ} {σ Y : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hY : 0 < Y) (c' : ι → ℝ) (hc' : ∀ i, 0 ≤ c' i)
    (hbud : ∑ i, N i * p i * c' i ≤ Y) :
    ∑ i, N i * c' i ^ ((σ - 1) / σ) ≤
      ∑ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) := by
  have hσ0 : 0 < σ := by linarith
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  set P := borderPriceIndex N p σ with hPdef
  set ρ := (σ - 1) / σ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hσ0.le
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hσ0]; linarith
  set μ := (Y / P) ^ (-(1 / σ)) / P with hμ
  have hμpos : 0 < μ := div_pos (rpow_pos_of_pos (div_pos hY hP) _) hP
  have hc : ∀ i, 0 < borderDemand N p σ Y i := fun i =>
    mul_pos (rpow_pos_of_pos (div_pos (hp i) hP) _) (div_pos hY hP)
  -- marginal utility is proportional to price: `c^{ρ−1} = μ p`
  have hmu : ∀ i, borderDemand N p σ Y i ^ (ρ - 1) = μ * p i := by
    intro i
    have hq : 0 < p i / P := div_pos (hp i) hP
    have e1 : ρ - 1 = -(1 / σ) := by rw [hρ]; field_simp; ring
    rw [e1, borderDemand, ← hPdef, mul_rpow (rpow_pos_of_pos hq _).le (div_pos hY hP).le,
      ← rpow_mul hq.le, show -σ * -(1 / σ) = 1 by field_simp, rpow_one, hμ]
    field_simp
  have htan : ∀ i, N i * c' i ^ ρ ≤ N i * borderDemand N p σ Y i ^ ρ +
      ρ * μ * (N i * p i * c' i - N i * p i * borderDemand N p σ Y i) := by
    intro i
    have := ces_rpow_le_tangent hρ0 hρ1 (hc' i) (hc i)
    rw [hmu i] at this
    have h2 := mul_le_mul_of_nonneg_left this (hN i).le
    nlinarith [h2]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => htan i
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,
    border_demand_budget Y hN hp (by linarith)] at hsum
  have : ρ * μ * (∑ i, N i * p i * c' i - Y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ0 hμpos.le) (by linarith)
  linarith

/-- Feenstra, (5.25), p. 153: `Pʲ` is the price index of the CES utility: at the demands (5.24),
utility is `Σᵢ Nⁱ cᵢ^{(σ−1)/σ} = (Yʲ/Pʲ)^{(σ−1)/σ}` (any `σ ≠ 0, 1`), a function of real
income deflated by `Pʲ`. -/
theorem equation_5_25 [Nonempty ι] {N p : ι → ℝ} {σ Y : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ0 : σ ≠ 0) (hσ : σ ≠ 1) (hY : 0 < Y) :
    ∑ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) =
      (Y / borderPriceIndex N p σ) ^ ((σ - 1) / σ) := by
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have e : ∀ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) =
      (Y / borderPriceIndex N p σ) ^ ((σ - 1) / σ) *
        (N i * (p i / borderPriceIndex N p σ) ^ (1 - σ)) := by
    intro i
    have hq : 0 < p i / borderPriceIndex N p σ := div_pos (hp i) hP
    rw [borderDemand, mul_rpow (rpow_pos_of_pos hq _).le (div_pos hY hP).le, ← rpow_mul hq.le,
      show -σ * ((σ - 1) / σ) = 1 - σ by field_simp; ring]
    ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, border_weights_sum hN hp hσ, mul_one]

/-- Feenstra, (5.26), p. 153: the value of exports from `i` to `j`,
`Xⁱʲ = Nⁱpⁱʲcⁱʲ`, equals `NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}`. -/
theorem equation_5_26 [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (Y : ℝ) (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (i : ι) :
    N i * p i * borderDemand N p σ Y i =
      N i * Y * (p i / borderPriceIndex N p σ) ^ (1 - σ) := by
  rw [mul_assoc, borderDemand, border_value_identity (hp i) (borderPriceIndex_pos hN hp)]
  ring

/-- Feenstra, p. 153: country `j`'s imports from all sources (its own sales included) add up to
its expenditure, `Σᵢ Xⁱʲ = Yʲ`. -/
theorem border_imports_sum [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (Y : ℝ) (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    ∑ i, N i * Y * (p i / borderPriceIndex N p σ) ^ (1 - σ) = Y := by
  rw [← sum_congr rfl fun i _ => equation_5_26 (σ := σ) Y hN hp i]
  exact border_demand_budget Y hN hp hσ

/-- Feenstra, pp. 152–153: with iceberg pricing `pⁱʲ = Tⁱʲpⁱ` and `σ > 1`, exports
`NⁱYʲ(Tpⁱ/Pʲ)^{1−σ}` are strictly decreasing in the trade cost `T > 0` at a given price index. -/
theorem border_exports_strictAnti_cost {Ni Y pi P σ : ℝ} (hN : 0 < Ni) (hY : 0 < Y)
    (hpi : 0 < pi) (hP : 0 < P) (hσ : 1 < σ) :
    StrictAntiOn (fun T => Ni * Y * (T * pi / P) ^ (1 - σ)) (Set.Ioi 0) := by
  intro T hT T' _ hTT
  simp only [Set.mem_Ioi] at hT
  have h1 : 0 < T * pi / P := div_pos (mul_pos hT hpi) hP
  have h2 : T * pi / P < T' * pi / P :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hTT hpi) hP
  have := rpow_lt_rpow_of_neg h1 h2 (by linarith : 1 - σ < 0)
  exact mul_lt_mul_of_pos_left this (mul_pos hN hY)

end Feenstra.GravityIncreasingReturns
