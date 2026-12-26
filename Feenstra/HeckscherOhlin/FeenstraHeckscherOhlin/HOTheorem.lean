/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.StolperSamuelson
import FeenstraTwoSectorModels.Rybczynski
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Heckscher–Ohlin–Samuelson model (Feenstra, Chapter 2, pp. 31–35)

Two countries (home, endowment `V = (L, K)`; foreign, `V' = (L*, K*)`), two goods and two factors,
with the technology of the 2 × 2 model of Chapter 1 (MWG's `TwoByTwo`, no factor-intensity
reversals: good 1 is labour intensive at all factor prices) common to both countries.

**Demand.** Tastes are identical and homothetic, so the ratio of consumption of good 1 to good 2
depends on the relative price `p = p₁/p₂` only and not on income. The model's primitive is this
common relative demand `d(p)`: positive, strictly decreasing and continuous on `p > 0`
(`hoRelDemand`). Cobb–Douglas tastes give `d(p) = α/((1 - α)p)` (`hoCobbDouglas_relDemand`,
`hoCobbDouglas_consumption`). The consumption point is the point on the ray of slope `1/d(p)`
on the country's budget line through its production point (`hoConsumption1`, `hoConsumption2`,
`hoConsumption_unique`), and excess demand for good 1 is
`z = (d(p) y₂ - y₁)/(p d(p) + 1)` (`hoExcessDemand`, `hoExcessDemand_eq`).

**Supply.** Equilibria where both goods are produced are parametrised by the relative factor price
`ω = w/r`: zero profits give the relative goods price `p(ω) = c₁(ω, 1)/c₂(ω, 1)` (`hoPrice`,
strictly increasing by Stolper–Samuelson's footnote 14 of MWG, `hoPrice_strictMonoOn`) and full
employment gives the outputs by Cramer's rule (`hoOutput`). These are exactly the interior
competitive equilibria of Chapter 1 (`hoOutput_isFactorEqm`, `hoOutput_eq_of_isFactorEqm`).
Outputs and excess demand are continuous in `ω` (`hoModelExcessDemand_continuousOn`), and the
supply of good 1 rises and that of good 2 falls with `ω` (`hoOutput_mono`, revealed GDP
maximisation from cost minimisation).

**Results.**
* p. 33, Fig. 2.1 (Rybczynski + homotheticity): with `L = L*`, `K* > K`, foreign has excess demand
  for good 1 at the home autarky price, `z*(pᵃ) > 0` (`heckscherOhlin_foreign_excessDemand_pos`,
  from Chapter 1's `rybczynski_capital`); fn 2, p. 32: the same for any `L/K > L*/K*` by
  constant-returns and homothetic scaling (`ho_footnote_2`).
* p. 33: above a country's autarky price it supplies good 1 on net, below it demands it
  (`hoExcessDemand_neg_of_autarky_lt`, `hoExcessDemand_pos_of_lt_autarky`); hence the autarky
  equilibrium is unique (`heckscherOhlin_autarky_unique`) and `pᵃ < pᵃ*`
  (`heckscherOhlin_autarkyPrice_lt`), and `z(pᵃ*) < 0` (`heckscherOhlin_home_excessDemand_neg`).
* p. 34 (intermediate value theorem): a free-trade equilibrium exists with
  `pᵃ < p < pᵃ*` (`heckscherOhlin_freeTrade_exists`); it is unique
  (`heckscherOhlin_freeTrade_unique`).
* **Heckscher–Ohlin theorem**, p. 32: in every free-trade equilibrium home exports the
  labour-intensive good 1 and imports good 2, foreign the reverse (`heckscherOhlin`).
* p. 35 and fn 3: the trade triangles are equal and trade is balanced
  (`heckscherOhlin_tradeTriangles`, `ho_footnote_3`).
* p. 35 (HO + Stolper–Samuelson): the abundant factor gains and the scarce factor loses, in both
  countries (`heckscherOhlin_stolperSamuelson`); in autarky labour earns less at home than abroad
  in terms of both goods (`heckscherOhlin_autarky_realReturns`).
* Non-vacuity: Leontief technology with Cobb–Douglas tastes `d(p) = 1/p`, `V = (3, 3)`,
  `V' = (3, 7/2)`: autarky at `ω = 1` and `ω = 11/2`, free trade at `ω = 17/8`
  (`heckscherOhlin_instance`).

The parametrisation by `ω` covers equilibria where both goods are produced. The free-trade
equilibrium is found inside this region under the book's assumption that both countries stay in
the cone of diversification: home is diversified at the foreign autarky factor price and foreign
at the home one (then both are diversified at every factor price in between,
`hoOutput_zero_pos_of_le`, `hoOutput_one_pos_of_le`).
-/

namespace Feenstra.HeckscherOhlin

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Set

/-! ### Homothetic demand -/

/-- Feenstra, p. 33: identical homothetic tastes, as a common relative demand `d(p) = c₁/c₂`,
positive, strictly decreasing and continuous in the relative price `p = p₁/p₂ > 0`. -/
def hoRelDemand (d : ℝ → ℝ) : Prop :=
  (∀ p, 0 < p → 0 < d p) ∧ StrictAntiOn d (Ioi 0) ∧ ContinuousOn d (Ioi 0)

/-- Feenstra, p. 33: consumption of good 2 for a country producing `(y₁, y₂)` at relative price
`p`: the point of the ray `c₁ = d(p) c₂` on the budget line `p c₁ + c₂ = p y₁ + y₂`. -/
noncomputable def hoConsumption2 (d : ℝ → ℝ) (p y₁ y₂ : ℝ) : ℝ := (p * y₁ + y₂) / (p * d p + 1)

/-- Feenstra, p. 33: consumption of good 1, `c₁ = d(p) c₂`. -/
noncomputable def hoConsumption1 (d : ℝ → ℝ) (p y₁ y₂ : ℝ) : ℝ := d p * hoConsumption2 d p y₁ y₂

/-- Feenstra, p. 33: excess demand for good 1, `z(p) = (d(p) y₂ - y₁)/(p d(p) + 1)`. -/
noncomputable def hoExcessDemand (d : ℝ → ℝ) (p y₁ y₂ : ℝ) : ℝ := (d p * y₂ - y₁) / (p * d p + 1)

theorem hoDemand_denom_pos {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) :
    0 < p * d p + 1 := by positivity

/-- Feenstra, p. 33: the consumption point lies on the budget line through the production point. -/
theorem hoConsumption_budget {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) (y₁ y₂ : ℝ) :
    p * hoConsumption1 d p y₁ y₂ + hoConsumption2 d p y₁ y₂ = p * y₁ + y₂ := by
  have := (hoDemand_denom_pos hp hd).ne'
  unfold hoConsumption1 hoConsumption2
  field_simp

/-- Feenstra, p. 33 (homothetic tastes): the consumption point is the only point on the ray
`c₁ = d(p) c₂` and on the budget line. -/
theorem hoConsumption_unique {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) {y₁ y₂ c₁ c₂ : ℝ}
    (hray : c₁ = d p * c₂) (hbudget : p * c₁ + c₂ = p * y₁ + y₂) :
    c₁ = hoConsumption1 d p y₁ y₂ ∧ c₂ = hoConsumption2 d p y₁ y₂ := by
  have hden := (hoDemand_denom_pos hp hd).ne'
  have h2 : c₂ = hoConsumption2 d p y₁ y₂ := by
    unfold hoConsumption2
    rw [eq_div_iff hden, ← hbudget, hray]
    ring
  exact ⟨by rw [hray, h2]; rfl, h2⟩

/-- Feenstra, p. 33: excess demand for good 1 is consumption minus production. -/
theorem hoExcessDemand_eq {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) (y₁ y₂ : ℝ) :
    hoExcessDemand d p y₁ y₂ = hoConsumption1 d p y₁ y₂ - y₁ := by
  have := (hoDemand_denom_pos hp hd).ne'
  unfold hoExcessDemand hoConsumption1 hoConsumption2
  field_simp
  ring

/-- Feenstra, fn 3, p. 35: trade is balanced, `p · (exports of good 1) = imports of good 2`. -/
theorem ho_footnote_3 {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) (y₁ y₂ : ℝ) :
    p * (y₁ - hoConsumption1 d p y₁ y₂) = hoConsumption2 d p y₁ y₂ - y₂ := by
  have := hoConsumption_budget hp hd y₁ y₂
  linarith

theorem hoExcessDemand_pos_iff {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) (y₁ y₂ : ℝ) :
    0 < hoExcessDemand d p y₁ y₂ ↔ y₁ < d p * y₂ := by
  unfold hoExcessDemand
  rw [lt_div_iff₀ (hoDemand_denom_pos hp hd), zero_mul, sub_pos]

theorem hoExcessDemand_neg_iff {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) (y₁ y₂ : ℝ) :
    hoExcessDemand d p y₁ y₂ < 0 ↔ d p * y₂ < y₁ := by
  unfold hoExcessDemand
  rw [div_lt_iff₀ (hoDemand_denom_pos hp hd), zero_mul, sub_neg]

theorem hoExcessDemand_eq_zero_iff {d : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hd : 0 < d p) (y₁ y₂ : ℝ) :
    hoExcessDemand d p y₁ y₂ = 0 ↔ y₁ = d p * y₂ := by
  unfold hoExcessDemand
  rw [div_eq_zero_iff, or_iff_left (hoDemand_denom_pos hp hd).ne', sub_eq_zero, eq_comm]

/-- Cobb–Douglas tastes `u = c₁^α c₂^(1-α)`: relative demand `d(p) = α/((1 - α)p)`. -/
noncomputable def hoCobbDouglas (α : ℝ) (p : ℝ) : ℝ := α / ((1 - α) * p)

/-- Cobb–Douglas relative demand satisfies the demand primitive of the model. -/
theorem hoCobbDouglas_relDemand {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    hoRelDemand (hoCobbDouglas α) := by
  have h1' : 0 < 1 - α := by linarith
  refine ⟨fun p hp => div_pos h0 (mul_pos h1' hp), fun p hp q hq hpq => ?_, ?_⟩
  · unfold hoCobbDouglas
    exact div_lt_div_of_pos_left h0 (mul_pos h1' hp) (mul_lt_mul_of_pos_left hpq h1')
  · unfold hoCobbDouglas
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun p hp => (mul_pos h1' hp).ne'

/-- With Cobb–Douglas tastes the consumption point spends the shares `α` and `1 - α` of income
`I = p y₁ + y₂` on the two goods: `c₁ = αI/p`, `c₂ = (1 - α)I`. -/
theorem hoCobbDouglas_consumption {α p : ℝ} (h0 : 0 < α) (h1 : α < 1) (hp : 0 < p) (y₁ y₂ : ℝ) :
    hoConsumption1 (hoCobbDouglas α) p y₁ y₂ = α * (p * y₁ + y₂) / p ∧
      hoConsumption2 (hoCobbDouglas α) p y₁ y₂ = (1 - α) * (p * y₁ + y₂) := by
  have h1' : (1 - α) ≠ 0 := by linarith
  have hp' := hp.ne'
  have hden : p * hoCobbDouglas α p + 1 = 1 / (1 - α) := by
    unfold hoCobbDouglas
    field_simp
    ring
  have h2 : hoConsumption2 (hoCobbDouglas α) p y₁ y₂ = (1 - α) * (p * y₁ + y₂) := by
    unfold hoConsumption2
    rw [hden]
    field_simp
  refine ⟨?_, h2⟩
  unfold hoConsumption1
  rw [h2]
  unfold hoCobbDouglas
  field_simp

/-! ### Supply: interior equilibria parametrised by the relative factor price -/

/-- Feenstra, p. 32 (zero profits): the relative price `p = p₁/p₂ = c₁(ω, 1)/c₂(ω, 1)` at which
both goods break even at relative factor price `ω = w/r`. -/
noncomputable def hoPrice (M : TwoByTwo) (ω : ℝ) : ℝ := M.g 0 ω / M.g 1 ω

/-- The determinant `a₁L a₂K - a₂L a₁K` of the factor requirements at relative factor price `ω`. -/
noncomputable def hoDet (M : TwoByTwo) (ω : ℝ) : ℝ :=
  M.a 0 ![ω, 1] 0 * M.a 1 ![ω, 1] 1 - M.a 1 ![ω, 1] 0 * M.a 0 ![ω, 1] 1

/-- Feenstra, (1.8′) (full employment, solved by Cramer's rule): outputs `(y₁, y₂)` employing the
endowment `V = (L, K)` at relative factor price `ω`. -/
noncomputable def hoOutput (M : TwoByTwo) (ω : ℝ) (V : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(M.a 1 ![ω, 1] 1 * V 0 - M.a 1 ![ω, 1] 0 * V 1) / hoDet M ω,
    (M.a 0 ![ω, 1] 0 * V 1 - M.a 0 ![ω, 1] 1 * V 0) / hoDet M ω]

/-- Both goods are produced at relative factor price `ω` (the endowment is in the cone of
diversification). -/
def hoIsDiversified (M : TwoByTwo) (ω : ℝ) (V : Fin 2 → ℝ) : Prop := ∀ j, 0 < hoOutput M ω V j

/-- Feenstra, p. 33: a country's excess demand for good 1 at relative factor price `ω`. -/
noncomputable def hoModelExcessDemand (M : TwoByTwo) (d : ℝ → ℝ) (V : Fin 2 → ℝ) (ω : ℝ) : ℝ :=
  hoExcessDemand d (hoPrice M ω) (hoOutput M ω V 0) (hoOutput M ω V 1)

/-- Feenstra, p. 33: a country's consumption `(c₁, c₂)` at relative factor price `ω`. -/
noncomputable def hoModelConsumption (M : TwoByTwo) (d : ℝ → ℝ) (V : Fin 2 → ℝ) (ω : ℝ) :
    Fin 2 → ℝ :=
  ![hoConsumption1 d (hoPrice M ω) (hoOutput M ω V 0) (hoOutput M ω V 1),
    hoConsumption2 d (hoPrice M ω) (hoOutput M ω V 0) (hoOutput M ω V 1)]

/-- Feenstra, p. 32: an autarky equilibrium with both goods produced, at relative factor price
`ω` (autarky price `pᵃ = hoPrice M ω`): excess demand for good 1 is zero. -/
def hoIsAutarky (M : TwoByTwo) (d : ℝ → ℝ) (V : Fin 2 → ℝ) (ω : ℝ) : Prop :=
  0 < ω ∧ hoIsDiversified M ω V ∧ hoModelExcessDemand M d V ω = 0

/-- Feenstra, p. 33: a free-trade equilibrium with factor price equalisation at relative factor
price `ω`: both countries produce both goods and world excess demand `z(p) + z*(p)` is zero. -/
def hoIsFreeTrade (M : TwoByTwo) (d : ℝ → ℝ) (V V' : Fin 2 → ℝ) (ω : ℝ) : Prop :=
  0 < ω ∧ hoIsDiversified M ω V ∧ hoIsDiversified M ω V' ∧
    hoModelExcessDemand M d V ω + hoModelExcessDemand M d V' ω = 0

/-- Feenstra, p. 32: home (`V`) is labour abundant relative to foreign (`V'`): `L/K > L*/K*`,
written `L* K < L K*`. -/
def hoLabourAbundant (V V' : Fin 2 → ℝ) : Prop := V' 0 * V 1 < V 0 * V' 1

variable {M : TwoByTwo}

theorem hoDet_pos (hM : M.IsModel) (hFI : M.FactorIntensity) {ω : ℝ} (hω : 0 < ω) :
    0 < hoDet M ω :=
  hFI.det_pos hM (TwoByTwo.relPrice_pos hω)

theorem hoUnitCost_pos (hM : M.IsModel) (j : Fin 2) {ω : ℝ} (hω : 0 < ω) : 0 < M.g j ω :=
  TwoByTwo.c_pos hM j (TwoByTwo.relPrice_pos hω)

theorem hoPrice_pos (hM : M.IsModel) {ω : ℝ} (hω : 0 < ω) : 0 < hoPrice M ω :=
  div_pos (hoUnitCost_pos hM 0 hω) (hoUnitCost_pos hM 1 hω)

/-- Feenstra, p. 14 (Stolper–Samuelson, no factor-intensity reversals): the relative goods price
is strictly increasing in the relative factor price (MWG's footnote 14). -/
theorem hoPrice_strictMonoOn (hM : M.IsModel) (hFI : M.FactorIntensity) :
    StrictMonoOn (hoPrice M) (Ioi 0) :=
  TwoByTwo.unitCost_ratio_strictMono hM hFI

/-- Full employment: `y₁ a₁(ω) + y₂ a₂(ω) = V`. -/
theorem hoOutput_sum (hM : M.IsModel) (hFI : M.FactorIntensity) {ω : ℝ} (hω : 0 < ω)
    (V : Fin 2 → ℝ) : ∑ j, hoOutput M ω V j • M.a j ![ω, 1] = V := by
  have hD := (hoDet_pos hM hFI hω).ne'
  funext l
  fin_cases l <;>
  · simp only [hoOutput, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    unfold hoDet
    ring

/-- The Cramer outputs, when positive, are a competitive equilibrium of Chapter 1 (MWG's
`IsFactorEqm`) at goods prices `(c₁(ω, 1), c₂(ω, 1))` and factor prices `(ω, 1)`. -/
theorem hoOutput_isFactorEqm (hM : M.IsModel) (hFI : M.FactorIntensity) {ω : ℝ} (hω : 0 < ω)
    {V : Fin 2 → ℝ} (hdiv : hoIsDiversified M ω V) :
    IsFactorEqm M.f ![M.g 0 ω, M.g 1 ω] V ![ω, 1]
      (fun j => hoOutput M ω V j • M.a j ![ω, 1]) :=
  (TwoByTwo.interior_eqm_iff hM (TwoByTwo.relPrice_pos hω) hdiv).2
    ⟨fun j => by fin_cases j <;> rfl, hoOutput_sum hM hFI hω V⟩

/-- Conversely every interior competitive equilibrium of Chapter 1 is of this form: the outputs are
`hoOutput M ω V` and the relative goods price is `hoPrice M ω`, with `ω = w/r`. -/
theorem hoOutput_eq_of_isFactorEqm (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w q : Fin 2 → ℝ} (hw : StrictlyPositive w) (hq : ∀ j, 0 < q j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w)) :
    q = hoOutput M (w 0 / w 1) V ∧ hoPrice M (w 0 / w 1) = p 0 / p 1 := by
  obtain ⟨hpc, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  have hω : 0 < w 0 / w 1 := div_pos (hw 0) (hw 1)
  have ha : ∀ j, M.a j w = M.a j ![w 0 / w 1, 1] := fun j => TwoByTwo.a_eq_rel hM j hw
  have hD := (hoDet_pos hM hFI hω).ne'
  simp only [ha] at hsum
  obtain ⟨c0, c1⟩ := TwoByTwo.outputs_cramer (a := fun j => M.a j ![w 0 / w 1, 1]) hD hsum
  refine ⟨?_, ?_⟩
  · funext j
    fin_cases j
    · exact c0
    · exact c1
  · have e0 := TwoByTwo.c_eq_g hM 0 hw
    have e1 := TwoByTwo.c_eq_g hM 1 hw
    rw [hpc 0, hpc 1, e0, e1, mul_div_mul_left _ _ (hw 1).ne']
    rfl

/-- Constant returns: outputs scale with the endowment, `y(ω, tV) = t y(ω, V)`. -/
theorem hoOutput_smul (ω t : ℝ) (V : Fin 2 → ℝ) : hoOutput M ω (t • V) = t • hoOutput M ω V := by
  funext j
  fin_cases j <;>
  · simp only [hoOutput, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
    ring

/-- Constant returns and homothetic tastes: excess demand scales with the endowment. -/
theorem hoModelExcessDemand_smul (d : ℝ → ℝ) (ω t : ℝ) (V : Fin 2 → ℝ) :
    hoModelExcessDemand M d (t • V) ω = t * hoModelExcessDemand M d V ω := by
  unfold hoModelExcessDemand hoExcessDemand
  rw [hoOutput_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Positive outputs need a positive endowment. -/
theorem hoEndowment_pos (hM : M.IsModel) (hFI : M.FactorIntensity) {ω : ℝ} (hω : 0 < ω)
    {V : Fin 2 → ℝ} (hdiv : hoIsDiversified M ω V) : ∀ l, 0 < V l := by
  have hsum := hoOutput_sum hM hFI hω V
  have hw := TwoByTwo.relPrice_pos hω
  intro l
  rw [← hsum]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := hM.a_pos 0 ![ω, 1] l hw
  have := hM.a_pos 1 ![ω, 1] l hw
  have := hdiv 0
  have := hdiv 1
  positivity

/-! ### Continuity -/

theorem hoDet_continuousOn (hM : M.IsModel) : ContinuousOn (hoDet M) (Ioi 0) := by
  unfold hoDet
  exact ((hM.a_cont 0 0).mul (hM.a_cont 1 1)).sub ((hM.a_cont 1 0).mul (hM.a_cont 0 1))

theorem hoOutput_continuousOn (hM : M.IsModel) (hFI : M.FactorIntensity) (V : Fin 2 → ℝ)
    (j : Fin 2) : ContinuousOn (fun ω => hoOutput M ω V j) (Ioi 0) := by
  have hD : ∀ ω ∈ Ioi (0 : ℝ), hoDet M ω ≠ 0 := fun ω hω => (hoDet_pos hM hFI hω).ne'
  fin_cases j
  · simp only [hoOutput, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
    exact ((((hM.a_cont 1 1).mul continuousOn_const).sub
      ((hM.a_cont 1 0).mul continuousOn_const))).div (hoDet_continuousOn hM) hD
  · simp only [hoOutput, Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
    exact ((((hM.a_cont 0 0).mul continuousOn_const).sub
      ((hM.a_cont 0 1).mul continuousOn_const))).div (hoDet_continuousOn hM) hD

theorem hoPrice_continuousOn (hM : M.IsModel) : ContinuousOn (hoPrice M) (Ioi 0) :=
  (TwoByTwo.g_continuousOn hM 0).div (TwoByTwo.g_continuousOn hM 1)
    fun _ hω => (hoUnitCost_pos hM 1 hω).ne'

/-- Feenstra, p. 34 ("by continuity of the excess demand functions"): a country's excess demand
for good 1 is continuous in the relative factor price. -/
theorem hoModelExcessDemand_continuousOn (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) (V : Fin 2 → ℝ) :
    ContinuousOn (hoModelExcessDemand M d V) (Ioi 0) := by
  have hdp : ContinuousOn (fun ω => d (hoPrice M ω)) (Ioi 0) :=
    hd.2.2.comp (hoPrice_continuousOn hM) fun _ hω => hoPrice_pos hM hω
  unfold hoModelExcessDemand hoExcessDemand
  exact ((hdp.mul (hoOutput_continuousOn hM hFI V 1)).sub
    (hoOutput_continuousOn hM hFI V 0)).div ((hoPrice_continuousOn hM).mul hdp |>.add
      continuousOn_const) fun ω hω =>
    (hoDemand_denom_pos (hoPrice_pos hM hω) (hd.1 _ (hoPrice_pos hM hω))).ne'

/-! ### Supply responses -/

/-- Revealed GDP maximisation (from cost minimisation, MWG's `c_le`): at goods prices
`(c₁(ω, 1), c₂(ω, 1))` the outputs at `ω` are worth at least as much as any nonnegative outputs
`y(ω', V)` employing the same endowment. -/
theorem hoRevealed (hM : M.IsModel) (hFI : M.FactorIntensity) {ω ω' : ℝ} (hω : 0 < ω)
    (hω' : 0 < ω') {V : Fin 2 → ℝ} (hY : ∀ j, 0 ≤ hoOutput M ω' V j) :
    M.g 0 ω * hoOutput M ω' V 0 + M.g 1 ω * hoOutput M ω' V 1 ≤
      M.g 0 ω * hoOutput M ω V 0 + M.g 1 ω * hoOutput M ω V 1 := by
  have hs := hoOutput_sum hM hFI hω V
  have hs' := hoOutput_sum hM hFI hω' V
  have s0 := congrFun hs 0
  have s1 := congrFun hs 1
  have s0' := congrFun hs' 0
  have s1' := congrFun hs' 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at s0 s1 s0' s1'
  have c0 := TwoByTwo.c_le hM 0 (TwoByTwo.relPrice_pos hω') (TwoByTwo.relPrice_pos hω)
  have c1 := TwoByTwo.c_le hM 1 (TwoByTwo.relPrice_pos hω') (TwoByTwo.relPrice_pos hω)
  simp only [TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at c0 c1
  have c0' : M.g 0 ω ≤ ω * M.a 0 ![ω', 1] 0 + M.a 0 ![ω', 1] 1 := c0
  have c1' : M.g 1 ω ≤ ω * M.a 1 ![ω', 1] 0 + M.a 1 ![ω', 1] 1 := c1
  have h0 := mul_le_mul_of_nonneg_left c0' (hY 0)
  have h1 := mul_le_mul_of_nonneg_left c1' (hY 1)
  have e1 : M.g 0 ω * hoOutput M ω V 0 + M.g 1 ω * hoOutput M ω V 1 = ω * V 0 + V 1 := by
    rw [TwoByTwo.g_eq, TwoByTwo.g_eq, ← s0, ← s1]
    ring
  have e2 : hoOutput M ω' V 0 * (ω * M.a 0 ![ω', 1] 0 + M.a 0 ![ω', 1] 1) +
      hoOutput M ω' V 1 * (ω * M.a 1 ![ω', 1] 0 + M.a 1 ![ω', 1] 1) = ω * V 0 + V 1 := by
    rw [← s0', ← s1']
    ring
  linarith

/-- Feenstra, p. 34 (the price line moves along the PPF): when the relative factor price, hence the
relative goods price, rises, the output of good 1 rises and that of good 2 falls. -/
theorem hoOutput_mono (hM : M.IsModel) (hFI : M.FactorIntensity) {ω ω' : ℝ} (hω : 0 < ω)
    (hωω' : ω ≤ ω') {V : Fin 2 → ℝ} (hY : ∀ j, 0 ≤ hoOutput M ω V j)
    (hY' : ∀ j, 0 ≤ hoOutput M ω' V j) :
    hoOutput M ω V 0 ≤ hoOutput M ω' V 0 ∧ hoOutput M ω' V 1 ≤ hoOutput M ω V 1 := by
  have hω' : 0 < ω' := lt_of_lt_of_le hω hωω'
  have r1 := hoRevealed hM hFI hω hω' hY'
  have r2 := hoRevealed hM hFI hω' hω hY
  have g0 := hoUnitCost_pos hM 0 hω
  have g1 := hoUnitCost_pos hM 1 hω
  have g0' := hoUnitCost_pos hM 0 hω'
  have g1' := hoUnitCost_pos hM 1 hω'
  rcases eq_or_lt_of_le hωω' with he | hlt
  · subst he; exact ⟨le_rfl, le_rfl⟩
  have hp := hoPrice_strictMonoOn hM hFI hω hω' hlt
  unfold hoPrice at hp
  rw [div_lt_div_iff₀ g1 g1'] at hp
  set x := hoOutput M ω' V 0 - hoOutput M ω V 0
  set u := hoOutput M ω V 1 - hoOutput M ω' V 1
  have e1 : M.g 0 ω * x ≤ M.g 1 ω * u := by simp only [x, u]; linarith
  have e2 : M.g 1 ω' * u ≤ M.g 0 ω' * x := by simp only [x, u]; linarith
  have hx : 0 ≤ x := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_le_mul_of_nonneg_left e1 g1'.le
    have := mul_le_mul_of_nonneg_left e2 g1.le
    nlinarith
  have hu : 0 ≤ u := by nlinarith
  exact ⟨by simp only [x] at hx; linarith, by simp only [u] at hu; linarith⟩

/-- The output of good 1 stays positive as `ω` rises (the lower edge of the cone of diversification
`a₂L/a₂K` falls with `ω`, MWG's `intensity_antitone`). -/
theorem hoOutput_zero_pos_of_le (hM : M.IsModel) (hFI : M.FactorIntensity) {ω ω' : ℝ}
    (hω : 0 < ω) (hωω' : ω ≤ ω') {V : Fin 2 → ℝ} (hV : 0 ≤ V 1)
    (h : 0 < hoOutput M ω V 0) : 0 < hoOutput M ω' V 0 := by
  have hω' : 0 < ω' := lt_of_lt_of_le hω hωω'
  have hD := hoDet_pos hM hFI hω
  have hD' := hoDet_pos hM hFI hω'
  simp only [hoOutput, Matrix.cons_val_zero] at h ⊢
  rw [lt_div_iff₀ hD, zero_mul] at h
  rw [lt_div_iff₀ hD', zero_mul]
  have hanti := TwoByTwo.intensity_antitone hM 1 hω hωω'
  have a11 := hM.a_pos 1 ![ω, 1] 1 (TwoByTwo.relPrice_pos hω)
  have a11' := hM.a_pos 1 ![ω', 1] 1 (TwoByTwo.relPrice_pos hω')
  rw [div_le_div_iff₀ a11' a11] at hanti
  nlinarith [mul_le_mul_of_nonneg_right hanti hV, mul_lt_mul_of_pos_left h a11']

/-- The output of good 2 stays positive as `ω` falls (the upper edge `a₁L/a₁K` of the cone rises
as `ω` falls). -/
theorem hoOutput_one_pos_of_le (hM : M.IsModel) (hFI : M.FactorIntensity) {ω ω' : ℝ}
    (hω : 0 < ω) (hωω' : ω ≤ ω') {V : Fin 2 → ℝ} (hV : 0 ≤ V 1)
    (h : 0 < hoOutput M ω' V 1) : 0 < hoOutput M ω V 1 := by
  have hω' : 0 < ω' := lt_of_lt_of_le hω hωω'
  have hD := hoDet_pos hM hFI hω
  have hD' := hoDet_pos hM hFI hω'
  simp only [hoOutput, Matrix.cons_val_one, Matrix.cons_val_zero] at h ⊢
  rw [lt_div_iff₀ hD', zero_mul] at h
  rw [lt_div_iff₀ hD, zero_mul]
  have hanti := TwoByTwo.intensity_antitone hM 0 hω hωω'
  have a01 := hM.a_pos 0 ![ω, 1] 1 (TwoByTwo.relPrice_pos hω)
  have a01' := hM.a_pos 0 ![ω', 1] 1 (TwoByTwo.relPrice_pos hω')
  rw [div_le_div_iff₀ a01' a01] at hanti
  nlinarith [mul_le_mul_of_nonneg_right hanti hV, mul_lt_mul_of_pos_left h a01]

/-! ### One country: autarky -/

/-- Feenstra, p. 33: below its autarky price a country has excess demand for good 1. -/
theorem hoExcessDemand_pos_of_lt_autarky (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V : Fin 2 → ℝ} {ωa ω : ℝ} (hA : hoIsAutarky M d V ωa)
    (hω : 0 < ω) (hlt : ω < ωa) (hdiv : hoIsDiversified M ω V) :
    0 < hoModelExcessDemand M d V ω := by
  obtain ⟨hωa, hdiva, hz⟩ := hA
  have hpa := hoPrice_pos hM hωa
  have hp := hoPrice_pos hM hω
  have hdpa := hd.1 _ hpa
  have hdp := hd.1 _ hp
  obtain ⟨m0, m1⟩ := hoOutput_mono hM hFI hω hlt.le (fun j => (hdiv j).le) fun j => (hdiva j).le
  have hplt := hoPrice_strictMonoOn hM hFI hω hωa hlt
  have hdlt := hd.2.1 hp hpa hplt
  unfold hoModelExcessDemand at hz ⊢
  rw [hoExcessDemand_eq_zero_iff hpa hdpa] at hz
  rw [hoExcessDemand_pos_iff hp hdp]
  have := hdiv 1
  nlinarith [mul_le_mul_of_nonneg_left m1 hdpa.le]

/-- Feenstra, p. 34: above its autarky price a country has excess supply of good 1. -/
theorem hoExcessDemand_neg_of_autarky_lt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V : Fin 2 → ℝ} {ωa ω : ℝ} (hA : hoIsAutarky M d V ωa)
    (hlt : ωa < ω) (hdiv : hoIsDiversified M ω V) :
    hoModelExcessDemand M d V ω < 0 := by
  obtain ⟨hωa, hdiva, hz⟩ := hA
  have hω : 0 < ω := hωa.trans hlt
  have hpa := hoPrice_pos hM hωa
  have hp := hoPrice_pos hM hω
  have hdpa := hd.1 _ hpa
  have hdp := hd.1 _ hp
  obtain ⟨m0, m1⟩ := hoOutput_mono hM hFI hωa hlt.le (fun j => (hdiva j).le) fun j => (hdiv j).le
  have hplt := hoPrice_strictMonoOn hM hFI hωa hω hlt
  have hdlt := hd.2.1 hpa hp hplt
  unfold hoModelExcessDemand at hz ⊢
  rw [hoExcessDemand_eq_zero_iff hpa hdpa] at hz
  rw [hoExcessDemand_neg_iff hp hdp]
  have := hdiv 1
  nlinarith [mul_le_mul_of_nonneg_left m1 hdpa.le]

/-- Feenstra, p. 33 (the uniqueness of the autarky equilibrium that the argument uses): a
country has at most one autarky equilibrium with both goods produced. -/
theorem heckscherOhlin_autarky_unique (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V : Fin 2 → ℝ} {ω ω' : ℝ} (hA : hoIsAutarky M d V ω)
    (hA' : hoIsAutarky M d V ω') : ω = ω' := by
  rcases lt_trichotomy ω ω' with h | h | h
  · have := hoExcessDemand_neg_of_autarky_lt hM hFI hd hA h hA'.2.1
    rw [hA'.2.2] at this
    exact absurd this (lt_irrefl 0)
  · exact h
  · have := hoExcessDemand_neg_of_autarky_lt hM hFI hd hA' h hA.2.1
    rw [hA.2.2] at this
    exact absurd this (lt_irrefl 0)

/-! ### Two countries: the autarky price ranking -/

/-- Feenstra, p. 33, Fig. 2.1 (Rybczynski + homothetic tastes), the book's case `L* = L`,
`K* = K + δ > K`: at the home autarky price the foreign country, producing at point B (more
good 2, less good 1, by Chapter 1's `rybczynski_capital`) and consuming on the home ray (point C),
has excess demand for good 1: `z*(pᵃ) > 0`. -/
theorem heckscherOhlin_foreign_excessDemand_pos (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : ∀ p, 0 < p → 0 < d p) {V : Fin 2 → ℝ} {ωa δ : ℝ}
    (hA : hoIsAutarky M d V ωa) (hδ : 0 < δ) (hdiv' : hoIsDiversified M ωa (V + ![0, δ])) :
    0 < hoModelExcessDemand M d (V + ![0, δ]) ωa := by
  obtain ⟨hωa, hdiva, hz⟩ := hA
  have hw := TwoByTwo.relPrice_pos hωa
  obtain ⟨r0, r1⟩ := Feenstra.TwoSectorModels.rybczynski_capital hM hFI hδ hw hw hdiva hdiv'
    (hoOutput_isFactorEqm hM hFI hωa hdiva) (hoOutput_isFactorEqm hM hFI hωa hdiv')
  have hpa := hoPrice_pos hM hωa
  have hdpa := hd _ hpa
  unfold hoModelExcessDemand at hz ⊢
  rw [hoExcessDemand_eq_zero_iff hpa hdpa] at hz
  rw [hoExcessDemand_pos_iff hpa hdpa]
  nlinarith [mul_lt_mul_of_pos_left r1 hdpa]

/-- Feenstra, fn 2, p. 32 (constant returns and homothetic tastes): the same conclusion for any
relative factor abundance `L/K > L*/K*`, by scaling the foreign endowment to `L* = L`. -/
theorem ho_footnote_2 (hM : M.IsModel) (hFI : M.FactorIntensity) {d : ℝ → ℝ}
    (hd : ∀ p, 0 < p → 0 < d p) {V V' : Fin 2 → ℝ} {ωa : ℝ} (hA : hoIsAutarky M d V ωa)
    (hdiv' : hoIsDiversified M ωa V') (hab : hoLabourAbundant V V') :
    0 < hoModelExcessDemand M d V' ωa := by
  have hV := hoEndowment_pos hM hFI hA.1 hA.2.1
  have hV' := hoEndowment_pos hM hFI hA.1 hdiv'
  set t := V 0 / V' 0 with ht_def
  have ht : 0 < t := div_pos (hV 0) (hV' 0)
  set δ := t * V' 1 - V 1 with hδ_def
  have hδ : 0 < δ := by
    rw [hδ_def, ht_def, div_mul_eq_mul_div, sub_pos, lt_div_iff₀ (hV' 0)]
    unfold hoLabourAbundant at hab
    linarith
  have e : V + ![0, δ] = t • V' := by
    funext l
    fin_cases l
    · have := (hV' 0).ne'
      simp [ht_def]
      field_simp
    · simp [hδ_def]
  have hdivt : hoIsDiversified M ωa (V + ![0, δ]) := by
    intro j
    rw [e, hoOutput_smul]
    simpa using mul_pos ht (hdiv' j)
  have := heckscherOhlin_foreign_excessDemand_pos hM hFI hd hA hδ hdivt
  rw [e, hoModelExcessDemand_smul] at this
  exact pos_of_mul_pos_right this ht.le

/-- Feenstra, p. 33: the autarky relative price of the labour-intensive good is lower in the
labour-abundant country, `pᵃ < pᵃ*` (and so is the autarky relative wage, `ωᵃ < ωᵃ*`). -/
theorem heckscherOhlin_autarkyPrice_lt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ωa ωb : ℝ}
    (hA : hoIsAutarky M d V ωa) (hB : hoIsAutarky M d V' ωb) (hdiv' : hoIsDiversified M ωa V')
    (hab : hoLabourAbundant V V') : ωa < ωb ∧ hoPrice M ωa < hoPrice M ωb := by
  have hz := ho_footnote_2 hM hFI hd.1 hA hdiv' hab
  have hlt : ωa < ωb := by
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with he | hlt
    · rw [← he, hB.2.2] at hz
      exact absurd hz (lt_irrefl 0)
    · have := hoExcessDemand_neg_of_autarky_lt hM hFI hd hB hlt hdiv'
      linarith
  exact ⟨hlt, hoPrice_strictMonoOn hM hFI hA.1 hB.1 hlt⟩

/-- Feenstra, p. 34 ("reversing the argument"): at the foreign autarky price home has excess supply
of good 1, `z(pᵃ*) < 0`. -/
theorem heckscherOhlin_home_excessDemand_neg (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ωa ωb : ℝ}
    (hA : hoIsAutarky M d V ωa) (hB : hoIsAutarky M d V' ωb) (hdiv' : hoIsDiversified M ωa V')
    (hdiv : hoIsDiversified M ωb V) (hab : hoLabourAbundant V V') :
    hoModelExcessDemand M d V ωb < 0 :=
  hoExcessDemand_neg_of_autarky_lt hM hFI hd hA
    (heckscherOhlin_autarkyPrice_lt hM hFI hd hA hB hdiv' hab).1 hdiv

/-! ### Free trade -/

/-- Feenstra, p. 34 (intermediate value theorem): if home is diversified at the foreign autarky
factor price and foreign at the home one (the book's assumption that both stay in the cone of
diversification), there is a free-trade equilibrium with `pᵃ < p < pᵃ*`. -/
theorem heckscherOhlin_freeTrade_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ωa ωb : ℝ}
    (hA : hoIsAutarky M d V ωa) (hB : hoIsAutarky M d V' ωb) (hdiv' : hoIsDiversified M ωa V')
    (hdiv : hoIsDiversified M ωb V) (hab : hoLabourAbundant V V') :
    ∃ ω, ωa < ω ∧ ω < ωb ∧ hoPrice M ωa < hoPrice M ω ∧ hoPrice M ω < hoPrice M ωb ∧
      hoIsFreeTrade M d V V' ω := by
  have hlt := (heckscherOhlin_autarkyPrice_lt hM hFI hd hA hB hdiv' hab).1
  have hωa := hA.1
  have hV := hoEndowment_pos hM hFI hωa hA.2.1
  have hV' := hoEndowment_pos hM hFI hωa hdiv'
  set f := fun ω => hoModelExcessDemand M d V ω + hoModelExcessDemand M d V' ω with hf
  have hcont : ContinuousOn f (Icc ωa ωb) :=
    ((hoModelExcessDemand_continuousOn hM hFI hd V).add
      (hoModelExcessDemand_continuousOn hM hFI hd V')).mono
      fun ω hω => lt_of_lt_of_le hωa hω.1
  have hfa : 0 < f ωa := by
    simp only [hf, hA.2.2, zero_add]
    exact ho_footnote_2 hM hFI hd.1 hA hdiv' hab
  have hfb : f ωb < 0 := by
    simp only [hf, hB.2.2, add_zero]
    exact heckscherOhlin_home_excessDemand_neg hM hFI hd hA hB hdiv' hdiv hab
  obtain ⟨ω, ⟨h1, h2⟩, hfω⟩ := intermediate_value_Ioo' hlt.le hcont ⟨hfb, hfa⟩
  have hω : 0 < ω := hωa.trans h1
  refine ⟨ω, h1, h2, hoPrice_strictMonoOn hM hFI hωa hω h1,
    hoPrice_strictMonoOn hM hFI hω hB.1 h2, hω, ?_, ?_, hfω⟩
  · intro j
    fin_cases j
    · exact hoOutput_zero_pos_of_le hM hFI hωa h1.le (hV 1).le (hA.2.1 0)
    · exact hoOutput_one_pos_of_le hM hFI hω h2.le (hV 1).le (hdiv 1)
  · intro j
    fin_cases j
    · exact hoOutput_zero_pos_of_le hM hFI hωa h1.le (hV' 1).le (hdiv' 0)
    · exact hoOutput_one_pos_of_le hM hFI hω h2.le (hV' 1).le (hB.2.1 1)

/-- **Heckscher–Ohlin theorem**, Feenstra, pp. 32–34: home labour abundant (`L/K > L*/K*`), good 1
labour intensive, identical technologies and homothetic tastes. In every free-trade equilibrium
the price lies strictly between the autarky prices, `pᵃ < p < pᵃ*`, and home exports good 1 and
imports good 2 (`c₁ < y₁`, `y₂ < c₂`) while foreign imports good 1 and exports good 2. -/
theorem heckscherOhlin (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ωa ωb ω : ℝ}
    (hA : hoIsAutarky M d V ωa) (hB : hoIsAutarky M d V' ωb) (hdiv' : hoIsDiversified M ωa V')
    (hab : hoLabourAbundant V V') (hF : hoIsFreeTrade M d V V' ω) :
    ωa < ω ∧ ω < ωb ∧ hoPrice M ωa < hoPrice M ω ∧ hoPrice M ω < hoPrice M ωb ∧
      hoModelConsumption M d V ω 0 < hoOutput M ω V 0 ∧
      hoOutput M ω V 1 < hoModelConsumption M d V ω 1 ∧
      hoOutput M ω V' 0 < hoModelConsumption M d V' ω 0 ∧
      hoModelConsumption M d V' ω 1 < hoOutput M ω V' 1 := by
  obtain ⟨hω, hdivF, hdivF', hsum⟩ := hF
  have hab' := (heckscherOhlin_autarkyPrice_lt hM hFI hd hA hB hdiv' hab).1
  have h1 : ωa < ω := by
    by_contra hle
    rw [not_lt] at hle
    have hz' := hoExcessDemand_pos_of_lt_autarky hM hFI hd hB hω (lt_of_le_of_lt hle hab') hdivF'
    have hz : 0 ≤ hoModelExcessDemand M d V ω := by
      rcases eq_or_lt_of_le hle with he | hlt
      · rw [he, hA.2.2]
      · exact (hoExcessDemand_pos_of_lt_autarky hM hFI hd hA hω hlt hdivF).le
    linarith
  have hz := hoExcessDemand_neg_of_autarky_lt hM hFI hd hA h1 hdivF
  have h2 : ω < ωb := by
    by_contra hle
    rw [not_lt] at hle
    have hz' : hoModelExcessDemand M d V' ω ≤ 0 := by
      rcases eq_or_lt_of_le hle with he | hlt
      · rw [← he, hB.2.2]
      · exact (hoExcessDemand_neg_of_autarky_lt hM hFI hd hB hlt hdivF').le
    linarith
  have hz' := hoExcessDemand_pos_of_lt_autarky hM hFI hd hB hω h2 hdivF'
  have hp := hoPrice_pos hM hω
  have hdp := hd.1 _ hp
  have f3 := ho_footnote_3 hp hdp (hoOutput M ω V 0) (hoOutput M ω V 1)
  have f3' := ho_footnote_3 hp hdp (hoOutput M ω V' 0) (hoOutput M ω V' 1)
  unfold hoModelExcessDemand at hz hz'
  rw [hoExcessDemand_eq hp hdp] at hz hz'
  simp only [hoModelConsumption, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨h1, h2, hoPrice_strictMonoOn hM hFI hA.1 hω h1, hoPrice_strictMonoOn hM hFI hω hB.1 h2,
    by linarith, by nlinarith, by linarith, by nlinarith⟩

/-- Feenstra, p. 35 and fn 3: in a free-trade equilibrium the trade triangles are identical: home
exports of good 1 are foreign imports, home imports of good 2 are foreign exports, and trade is
balanced, `p · (exports of good 1) = imports of good 2`. -/
theorem heckscherOhlin_tradeTriangles (hM : M.IsModel) {d : ℝ → ℝ} (hd : hoRelDemand d)
    {V V' : Fin 2 → ℝ} {ω : ℝ} (hF : hoIsFreeTrade M d V V' ω) :
    hoOutput M ω V 0 - hoModelConsumption M d V ω 0 =
        hoModelConsumption M d V' ω 0 - hoOutput M ω V' 0 ∧
      hoModelConsumption M d V ω 1 - hoOutput M ω V 1 =
        hoOutput M ω V' 1 - hoModelConsumption M d V' ω 1 ∧
      hoPrice M ω * (hoOutput M ω V 0 - hoModelConsumption M d V ω 0) =
        hoModelConsumption M d V ω 1 - hoOutput M ω V 1 := by
  obtain ⟨hω, -, -, hsum⟩ := hF
  have hp := hoPrice_pos hM hω
  have hdp := hd.1 _ hp
  have f3 := ho_footnote_3 hp hdp (hoOutput M ω V 0) (hoOutput M ω V 1)
  have f3' := ho_footnote_3 hp hdp (hoOutput M ω V' 0) (hoOutput M ω V' 1)
  unfold hoModelExcessDemand at hsum
  rw [hoExcessDemand_eq hp hdp, hoExcessDemand_eq hp hdp] at hsum
  simp only [hoModelConsumption, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : hoOutput M ω V 0 - hoConsumption1 d (hoPrice M ω) (hoOutput M ω V 0)
      (hoOutput M ω V 1) = hoConsumption1 d (hoPrice M ω) (hoOutput M ω V' 0)
      (hoOutput M ω V' 1) - hoOutput M ω V' 0 := by linarith
  refine ⟨e1, ?_, f3⟩
  rw [← f3, e1, ← neg_sub, mul_neg, f3']
  ring

/-- Feenstra, p. 34: the free-trade equilibrium is unique (world relative supply rises with `p`,
relative demand falls). -/
theorem heckscherOhlin_freeTrade_unique (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ω ω' : ℝ}
    (hF : hoIsFreeTrade M d V V' ω) (hF' : hoIsFreeTrade M d V V' ω') : ω = ω' := by
  have key : ∀ {x y : ℝ}, hoIsFreeTrade M d V V' x → hoIsFreeTrade M d V V' y → x < y → False := by
    intro x y hx hy hxy
    obtain ⟨hx0, hdx, hdx', hsx⟩ := hx
    obtain ⟨hy0, hdy, hdy', hsy⟩ := hy
    have hpx := hoPrice_pos hM hx0
    have hpy := hoPrice_pos hM hy0
    have hdpx := hd.1 _ hpx
    have hdpy := hd.1 _ hpy
    have hdlt := hd.2.1 hpx hpy (hoPrice_strictMonoOn hM hFI hx0 hy0 hxy)
    obtain ⟨m0, m1⟩ := hoOutput_mono hM hFI hx0 hxy.le (fun j => (hdx j).le) fun j => (hdy j).le
    obtain ⟨m0', m1'⟩ := hoOutput_mono hM hFI hx0 hxy.le (fun j => (hdx' j).le)
      fun j => (hdy' j).le
    unfold hoModelExcessDemand hoExcessDemand at hsx hsy
    rw [← add_div, div_eq_zero_iff,
      or_iff_left (hoDemand_denom_pos hpx hdpx).ne'] at hsx
    rw [← add_div, div_eq_zero_iff,
      or_iff_left (hoDemand_denom_pos hpy hdpy).ne'] at hsy
    have := hdy 1
    have := hdy' 1
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add m1 m1') hdpx.le]
  rcases lt_trichotomy ω ω' with h | h | h
  · exact (key hF hF' h).elim
  · exact h
  · exact (key hF' hF h).elim

/-- Feenstra, p. 35 (HO + Stolper–Samuelson, via Chapter 1's `stolperSamuelson`): opening to trade
raises the real wage of home's abundant factor, labour, in terms of both goods and lowers the real
rental of its scarce factor, capital; abroad, capital (abundant) gains and labour (scarce) loses.
Real returns at relative factor price `ω` are `w/pⱼ = ω/cⱼ(ω, 1)` and `r/pⱼ = 1/cⱼ(ω, 1)`. -/
theorem heckscherOhlin_stolperSamuelson (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ωa ωb ω : ℝ}
    (hA : hoIsAutarky M d V ωa) (hB : hoIsAutarky M d V' ωb) (hdiv' : hoIsDiversified M ωa V')
    (hab : hoLabourAbundant V V') (hF : hoIsFreeTrade M d V V' ω) :
    (ωa / M.g 0 ωa < ω / M.g 0 ω ∧ ωa / M.g 1 ωa < ω / M.g 1 ω ∧
      1 / M.g 0 ω < 1 / M.g 0 ωa ∧ 1 / M.g 1 ω < 1 / M.g 1 ωa) ∧
    (ω / M.g 0 ω < ωb / M.g 0 ωb ∧ ω / M.g 1 ω < ωb / M.g 1 ωb ∧
      1 / M.g 0 ωb < 1 / M.g 0 ω ∧ 1 / M.g 1 ωb < 1 / M.g 1 ω) := by
  obtain ⟨-, -, hpa, hpb, -⟩ := heckscherOhlin hM hFI hd hA hB hdiv' hab hF
  have hss : ∀ {x y : ℝ}, 0 < x → 0 < y → hoPrice M x < hoPrice M y →
      x / M.g 0 x < y / M.g 0 y ∧ x / M.g 1 x < y / M.g 1 y ∧
        1 / M.g 0 y < 1 / M.g 0 x ∧ 1 / M.g 1 y < 1 / M.g 1 x := by
    intro x y hx hy hxy
    have gx0 := hoUnitCost_pos hM 0 hx
    have gx1 := hoUnitCost_pos hM 1 hx
    have gy1 := hoUnitCost_pos hM 1 hy
    unfold hoPrice at hxy
    have hp : M.g 1 y / M.g 1 x < M.g 0 y / M.g 0 x := by
      rw [div_lt_div_iff₀ gx1 gx0]
      rw [div_lt_div_iff₀ gx1 gy1] at hxy
      linarith
    have := Feenstra.TwoSectorModels.stolperSamuelson hM hFI (p := ![M.g 0 x, M.g 1 x])
      (p' := ![M.g 0 y, M.g 1 y]) (TwoByTwo.relPrice_pos hx) (TwoByTwo.relPrice_pos hy)
      (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl) (by simpa using hp)
    simpa using this
  exact ⟨hss hA.1 hF.1 hpa, hss hF.1 hB.1 hpb⟩

/-- Feenstra, p. 35: in autarky labour (abundant at home) earns less at home than abroad in terms
of both goods, and capital earns more. -/
theorem heckscherOhlin_autarky_realReturns (hM : M.IsModel) (hFI : M.FactorIntensity)
    {d : ℝ → ℝ} (hd : hoRelDemand d) {V V' : Fin 2 → ℝ} {ωa ωb : ℝ}
    (hA : hoIsAutarky M d V ωa) (hB : hoIsAutarky M d V' ωb) (hdiv' : hoIsDiversified M ωa V')
    (hab : hoLabourAbundant V V') :
    ωa / M.g 0 ωa < ωb / M.g 0 ωb ∧ ωa / M.g 1 ωa < ωb / M.g 1 ωb ∧
      1 / M.g 0 ωb < 1 / M.g 0 ωa ∧ 1 / M.g 1 ωb < 1 / M.g 1 ωa := by
  have hpab := (heckscherOhlin_autarkyPrice_lt hM hFI hd hA hB hdiv' hab).2
  have gx0 := hoUnitCost_pos hM 0 hA.1
  have gx1 := hoUnitCost_pos hM 1 hA.1
  have gy1 := hoUnitCost_pos hM 1 hB.1
  unfold hoPrice at hpab
  have hp : M.g 1 ωb / M.g 1 ωa < M.g 0 ωb / M.g 0 ωa := by
    rw [div_lt_div_iff₀ gx1 gx0]
    rw [div_lt_div_iff₀ gx1 gy1] at hpab
    linarith
  have := Feenstra.TwoSectorModels.stolperSamuelson hM hFI (p := ![M.g 0 ωa, M.g 1 ωa])
    (p' := ![M.g 0 ωb, M.g 1 ωb]) (TwoByTwo.relPrice_pos hA.1) (TwoByTwo.relPrice_pos hB.1)
    (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl) (by simpa using hp)
  simpa using this

/-! ### Non-vacuity -/

theorem hoOutput_leontief (ω : ℝ) (V : Fin 2 → ℝ) :
    hoOutput leontiefModel ω V = ![(2 * V 0 - V 1) / 3, (2 * V 1 - V 0) / 3] := by
  funext j
  fin_cases j <;>
  · simp [hoOutput, hoDet, leontiefModel]
    norm_num

theorem hoPrice_leontief (ω : ℝ) : hoPrice leontiefModel ω = (2 * ω + 1) / (ω + 2) := by
  simp [hoPrice, TwoByTwo.g, TwoByTwo.c, leontiefModel]
  ring_nf

/-- Non-vacuity of the Heckscher–Ohlin results: MWG's Leontief technology (good 1 uses `(2, 1)`,
good 2 `(1, 2)` units of labour and capital), Cobb–Douglas tastes with equal shares,
`d(p) = 1/p`, home `V = (3, 3)`, foreign `V' = (3, 7/2)` (the book's case `L* = L`, `K* > K`).
Home autarky is at `ω = 1` (`pᵃ = 1`), foreign autarky at `ω = 11/2` (`pᵃ* = 8/5`), each country
is diversified at the other's autarky factor price, and free trade is at `ω = 17/8`
(`p = 14/11`). -/
theorem heckscherOhlin_instance :
    hoRelDemand (hoCobbDouglas (1 / 2)) ∧
      hoIsAutarky leontiefModel (hoCobbDouglas (1 / 2)) ![3, 3] 1 ∧
      hoIsAutarky leontiefModel (hoCobbDouglas (1 / 2)) ![3, 7 / 2] (11 / 2) ∧
      hoIsDiversified leontiefModel 1 ![3, 7 / 2] ∧
      hoIsDiversified leontiefModel (11 / 2) ![3, 3] ∧
      hoLabourAbundant ![3, 3] ![3, 7 / 2] ∧
      ![3, 7 / 2] = ![3, 3] + ![0, (1 / 2 : ℝ)] ∧
      hoIsFreeTrade leontiefModel (hoCobbDouglas (1 / 2)) ![3, 3] ![3, 7 / 2] (17 / 8) := by
  have hdiv : ∀ ω, hoIsDiversified leontiefModel ω ![3, 3] := fun ω j => by
    rw [hoOutput_leontief]; fin_cases j <;> norm_num
  have hdiv' : ∀ ω, hoIsDiversified leontiefModel ω ![3, 7 / 2] := fun ω j => by
    rw [hoOutput_leontief]; fin_cases j <;> norm_num
  refine ⟨hoCobbDouglas_relDemand (by norm_num) (by norm_num), ⟨by norm_num, hdiv 1, ?_⟩,
    ⟨by norm_num, hdiv' _, ?_⟩, hdiv' 1, hdiv _, by norm_num [hoLabourAbundant], ?_,
    by norm_num, hdiv _, hdiv' _, ?_⟩
  · simp only [hoModelExcessDemand, hoExcessDemand, hoOutput_leontief, hoPrice_leontief,
      hoCobbDouglas]
    norm_num
  · simp only [hoModelExcessDemand, hoExcessDemand, hoOutput_leontief, hoPrice_leontief,
      hoCobbDouglas]
    norm_num
  · funext l
    fin_cases l <;> norm_num
  · simp only [hoModelExcessDemand, hoExcessDemand, hoOutput_leontief, hoPrice_leontief,
      hoCobbDouglas]
    norm_num

/-- The Heckscher–Ohlin theorem in the instance of `heckscherOhlin_instance`: home exports good 1
and imports good 2 at the free-trade price `p = 14/11`, between `pᵃ = 1` and `pᵃ* = 8/5`. -/
theorem heckscherOhlin_instance_tradePattern :
    hoModelConsumption leontiefModel (hoCobbDouglas (1 / 2)) ![3, 3] (17 / 8) 0 <
        hoOutput leontiefModel (17 / 8) ![3, 3] 0 ∧
      hoOutput leontiefModel (17 / 8) ![3, 3] 1 <
        hoModelConsumption leontiefModel (hoCobbDouglas (1 / 2)) ![3, 3] (17 / 8) 1 := by
  obtain ⟨hd, hA, hB, hdiv', -, hab, -, hF⟩ := heckscherOhlin_instance
  obtain ⟨-, -, -, -, h1, h2, -⟩ :=
    heckscherOhlin leontiefModel_isModel leontiefModel_factorIntensity hd hA hB hdiv' hab hF
  exact ⟨h1, h2⟩

end Feenstra.HeckscherOhlin
