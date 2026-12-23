import FeenstraTwoSectorModels.StolperSamuelson
import FeenstraTwoSectorModels.Rybczynski
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import MWGGeneralEquilibriumExamples.FactorMarkets
import Mathlib.Analysis.MeanInequalities
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Heckscher–Ohlin–Vanek model (Feenstra, Chapter 2, pp. 37–39, 48)

Countries `i : ι`, industries (goods) `j : γ` and primary factors `k : κ`, all finite. The total
factor requirements matrix is `A : Matrix κ γ ℝ` (rows factors, columns industries), the same in
every country; `Y i`, `D i` are country `i`'s output and consumption vectors, `T i = Y i - D i` its
net exports and `F i = A T i` the factor content of its trade.

* fn 4, p. 37: the total requirements `A = Ã(I - B)⁻¹` (`hovTotalRequirements`) give the direct
  factor use of the gross output needed for final output `Y` (`hov_footnote_4`), and satisfy
  `A = Ã + A B` (direct plus indirect requirements, `hov_footnote_4_recursion`).
* p. 38: identical homothetic tastes at common prices make consumption proportional to world
  consumption, `D i = s i • D w` with `s i` the income share (`hov_consumption_proportional`).
* **HOV theorem (2.1)**, p. 38: `A T i = V i - s i V w` (`hov_equation_2_1`); with the components
  (2.2a,b), p. 39 (`equation_2_2a`, `equation_2_2b`).
* p. 38–39: country `i` is abundant in factor `k` when `V i k / V w k > s i`, and then exports its
  services, `F i k > 0`; scarce factors are imported (`hov_abundant_iff_export`,
  `hov_scarce_iff_import`).
* fn 5–6, p. 38: `s i = p·D i / p·D w`, and with balanced trade `s i = GDP i / GDP w`
  (`hov_footnote_5`, `hov_footnote_6`); fn 13, p. 48: in general
  `s i = (GDP i - p·T i) / GDP w` (`hov_footnote_13`).
* p. 50: the factor contents of trade sum to zero over the world (`hov_world_factor_content`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

variable {ι γ κ : Type*}

/-- Feenstra, fn 4, p. 37: the total (direct plus indirect) factor requirements
`A = Ã(I - B)⁻¹`, from the direct requirements `Ã` (factors × industries) and the input–output
matrix `B` (industries × industries). -/
noncomputable def hovTotalRequirements [Fintype γ] [DecidableEq γ] (Atil : Matrix κ γ ℝ)
    (B : Matrix γ γ ℝ) :
    Matrix κ γ ℝ :=
  Atil * (1 - B)⁻¹

/-- Feenstra, fn 4, p. 37: if `I - B` is invertible and the gross outputs `X` deliver final
outputs `Y` (`X = B X + Y`), then the direct factor use `Ã X` equals `A Y` with
`A = Ã(I - B)⁻¹`: the total requirements matrix measures all the primary factors used, directly
and through intermediate inputs, to produce final output `Y`. -/
theorem hov_footnote_4 [Fintype γ] [DecidableEq γ] (Atil : Matrix κ γ ℝ) (B : Matrix γ γ ℝ)
    (hB : IsUnit (1 - B).det) (X Y : γ → ℝ) (hX : X = B *ᵥ X + Y) :
    Atil *ᵥ X = hovTotalRequirements Atil B *ᵥ Y := by
  have hY : Y = (1 - B) *ᵥ X := by
    rw [sub_mulVec, one_mulVec]
    exact eq_sub_of_add_eq' hX.symm
  have hX' : X = (1 - B)⁻¹ *ᵥ Y := by
    rw [hY, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  rw [hovTotalRequirements, ← mulVec_mulVec, ← hX']

/-- Feenstra, fn 4, p. 37: the total requirements are the direct requirements plus the factors
used indirectly through intermediate inputs, `A = Ã + A B`. -/
theorem hov_footnote_4_recursion [Fintype γ] [DecidableEq γ] (Atil : Matrix κ γ ℝ)
    (B : Matrix γ γ ℝ)
    (hB : IsUnit (1 - B).det) :
    hovTotalRequirements Atil B = Atil + hovTotalRequirements Atil B * B := by
  have h : hovTotalRequirements Atil B * (1 - B) = Atil := by
    rw [hovTotalRequirements, Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  exact eq_add_of_sub_eq h

/-- Feenstra, p. 38: identical and homothetic tastes. If every country faces the same prices and
the common demand function `d` is linear in income (`d I = I • d 1`), then each country's
consumption is proportional to world consumption, `D i = s i • D w`, with `s i` its share of
world income. -/
theorem hov_consumption_proportional [Fintype ι] (d : ℝ → γ → ℝ) (hhom : ∀ I, d I = I • d 1)
    (I : ι → ℝ) (hI : ∑ j, I j ≠ 0) (i : ι) :
    d (I i) = (I i / ∑ j, I j) • ∑ j, d (I j) := by
  have hsum : ∑ j, d (I j) = (∑ j, I j) • d 1 := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hhom (I j)
  rw [hsum, smul_smul, div_mul_cancel₀ _ hI, hhom]

/-- Feenstra, **HOV theorem (2.1)**, p. 38. With full employment `A Y i = V i` in every country,
consumption proportional to world consumption `D i = s i • D w`, and world consumption equal to
world output `D w = ∑ j Y j`, the factor content of country `i`'s trade is
`F i = A T i = V i - s i V w`, where `V w = ∑ j V j`. -/
theorem hov_equation_2_1 [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ) (Y D : ι → γ → ℝ)
    (V : ι → κ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) :
    A *ᵥ (Y i - D i) = V i - s i • ∑ j, V j := by
  rw [mulVec_sub, hfull, hD, mulVec_smul, hDw, mulVec_sum]
  simp only [hfull]

/-- Feenstra, (2.2a), p. 39: the capital component of the HOV equation, `F_K = K - s K w`. -/
theorem equation_2_2a [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ) (Y D : ι → γ → ℝ) (V : ι → κ → ℝ)
    (s : ι → ℝ)
    (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) (capital : κ) :
    (A *ᵥ (Y i - D i)) capital = V i capital - s i * ∑ j, V j capital := by
  rw [hov_equation_2_1 A Y D V s Dw hfull hD hDw i]
  simp [Finset.sum_apply]

/-- Feenstra, (2.2b), p. 39: the labour component of the HOV equation, `F_L = L - s L w`. -/
theorem equation_2_2b [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ) (Y D : ι → γ → ℝ) (V : ι → κ → ℝ)
    (s : ι → ℝ)
    (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) (labour : κ) :
    (A *ᵥ (Y i - D i)) labour = V i labour - s i * ∑ j, V j labour :=
  equation_2_2a A Y D V s Dw hfull hD hDw i labour

/-- Feenstra, p. 38–39: country `i` is **abundant** in factor `k` when its share of the world
endowment of `k` exceeds its consumption share, `V i k / V w k > s i`. -/
def hovAbundant (Vik Vwk si : ℝ) : Prop :=
  si < Vik / Vwk

/-- Feenstra, p. 38–39: under the HOV equation `F = V - s V w` (component `k`) with `V w k > 0`,
country `i` exports the services of factor `k` (`F > 0`) exactly when it is abundant in `k`. -/
theorem hov_abundant_iff_export {F Vik Vwk si : ℝ} (hF : F = Vik - si * Vwk) (hVw : 0 < Vwk) :
    0 < F ↔ hovAbundant Vik Vwk si := by
  rw [hovAbundant, lt_div_iff₀ hVw, hF, sub_pos]

/-- Feenstra, p. 39: under the HOV equation, country `i` imports the services of factor `k`
(`F < 0`) exactly when it is scarce in `k`, `V i k / V w k < s i`. -/
theorem hov_scarce_iff_import {F Vik Vwk si : ℝ} (hF : F = Vik - si * Vwk) (hVw : 0 < Vwk) :
    F < 0 ↔ Vik / Vwk < si := by
  rw [div_lt_iff₀ hVw, hF, sub_neg]

/-- Feenstra, fn 5, p. 38: with prices `p`, `D i = s i • D w` gives `p·D i = s i (p·D w)`, so
`s i = p·D i / p·D w`. -/
theorem hov_footnote_5 [Fintype γ] (p Di Dw : γ → ℝ) (si : ℝ) (hD : Di = si • Dw)
    (hp : p ⬝ᵥ Dw ≠ 0) :
    si = p ⬝ᵥ Di / p ⬝ᵥ Dw := by
  rw [hD, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hp]

/-- Feenstra, fn 6, p. 38: if trade is balanced in country `i` (`p·D i = p·Y i`) and world
consumption equals world output, then `s i = p·Y i / p·Y w = GDP i / GDP w`. -/
theorem hov_footnote_6 [Fintype ι] [Fintype γ] (p : γ → ℝ) (Y D : ι → γ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (i : ι)
    (hD : D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (hbal : p ⬝ᵥ D i = p ⬝ᵥ Y i)
    (hp : ∑ j, p ⬝ᵥ Y j ≠ 0) :
    s i = p ⬝ᵥ Y i / ∑ j, p ⬝ᵥ Y j := by
  have hw : p ⬝ᵥ Dw = ∑ j, p ⬝ᵥ Y j := by rw [hDw, dotProduct_sum]
  rw [← hbal, ← hw]
  exact hov_footnote_5 p (D i) Dw (s i) hD (hw ▸ hp)

/-- Feenstra, fn 13, p. 48: without balanced trade, since `GDP i = p·Y i = p·D i + p·T i`,
the consumption share is `s i = (GDP i - p·T i) / GDP w`. -/
theorem hov_footnote_13 [Fintype ι] [Fintype γ] (p : γ → ℝ) (Y D : ι → γ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (i : ι)
    (hD : D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (hp : ∑ j, p ⬝ᵥ Y j ≠ 0) :
    s i = (p ⬝ᵥ Y i - p ⬝ᵥ (Y i - D i)) / ∑ j, p ⬝ᵥ Y j := by
  have hw : p ⬝ᵥ Dw = ∑ j, p ⬝ᵥ Y j := by rw [hDw, dotProduct_sum]
  rw [dotProduct_sub, sub_sub_cancel, ← hw]
  exact hov_footnote_5 p (D i) Dw (s i) hD (hw ▸ hp)

/-- Feenstra, p. 50: when the consumption shares sum to one, the factor contents of trade
`V i - s i V w` from (2.1) sum to zero over all countries: world exports of factor services
equal world imports. -/
theorem hov_world_factor_content [Fintype ι] (V : ι → κ → ℝ) (s : ι → ℝ) (hs : ∑ i, s i = 1) :
    ∑ i, (V i - s i • ∑ j, V j) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, sub_self]

/-- Feenstra, p. 38 and p. 50: in the HOV economy (with the consumption shares summing to one)
the factor contents of trade `A T i` sum to zero over the world. -/
theorem hov_world_factor_content_trade [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ)
    (s : ι → ℝ) (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (hs : ∑ i, s i = 1) :
    ∑ i, A *ᵥ (Y i - D i) = 0 := by
  rw [Finset.sum_congr rfl fun i _ => hov_equation_2_1 A Y D V s Dw hfull hD hDw i]
  exact hov_world_factor_content V s hs

end Feenstra.HeckscherOhlin

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Leamer (1980) and Brecher–Choudhri (Feenstra, Chapter 2, pp. 39–41)

Two factors, capital `K` and labour `L`, of country `i`, with world endowments `K w`, `L w`,
consumption share `s` and factor contents `F_K = K - s K w`, `F_L = L - s L w` (2.2a,b).

* **Theorem (Leamer 1980)** (2.3), p. 39: if capital is abundant relative to labour,
  `K/K w > L/L w`, the capital/labour ratio embodied in production exceeds that embodied in
  consumption, `K/L > (K - F_K)/(L - F_L)` (`leamer1980_equation_2_3`); the HOV version
  (`leamer1980_hov`).
* p. 40: the consumption ratio is `K w / L w` whatever the share `s`, so (2.3) is robust to trade
  imbalance (`leamer_consumption_ratio`, `leamer1980_robust_imbalance`).
* p. 40, **printed claim false without balanced trade**: "the consumption point lies to the right
  of and below the endowment point" fails with a trade surplus (`leamer_diagram_printed_false`);
  it holds with balanced trade at positive factor prices, `s = (wL + rK)/(wL w + rK w)`
  (`leamer_diagram_balanced`), and more generally whenever `L/L w < s < K/K w`
  (`leamer_diagram_of_share`); with balanced trade the slope from endowment to consumption
  point is `-w/r` (`leamer_balanced_slope`). Fn 7's case of both factors exported
  (`leamer_both_exported`).
* fn 7, p. 41 (Brecher–Choudhri 1982a): `F_L > 0` iff per capita expenditure is below the world
  average, `p·D/L < p·D w/L w` (`brecherChoudhri_footnote_7`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- Feenstra, p. 39: capital is **abundant relative to labour** in country `i` when
`K/K w > L/L w`. -/
def leamerCapitalAbundant (K L Kw Lw : ℝ) : Prop :=
  L / Lw < K / Kw

/-- Feenstra, p. 40: with `F_K = K - s K w` and `F_L = L - s L w` (2.2a,b) and `s > 0`, the
capital/labour ratio embodied in consumption is the world ratio `K w / L w`, whatever the value
of `s` (so whatever the trade imbalance). -/
theorem leamer_consumption_ratio {K L Kw Lw s FK FL : ℝ} (hFK : FK = K - s * Kw)
    (hFL : FL = L - s * Lw) (hs : 0 < s) :
    (K - FK) / (L - FL) = Kw / Lw := by
  rw [hFK, hFL, sub_sub_cancel, sub_sub_cancel, mul_div_mul_left _ _ hs.ne']

/-- Feenstra, **Theorem (Leamer 1980)**, (2.3), p. 39. With positive endowments, a positive
consumption share and the HOV factor contents (2.2a,b), if capital is abundant relative to
labour then `K/L > (K - F_K)/(L - F_L)`: the capital/labour ratio embodied in production
exceeds that embodied in consumption. -/
theorem leamer1980_equation_2_3 {K L Kw Lw s FK FL : ℝ} (hFK : FK = K - s * Kw)
    (hFL : FL = L - s * Lw) (hs : 0 < s) (hL : 0 < L) (hKw : 0 < Kw) (hLw : 0 < Lw)
    (habund : leamerCapitalAbundant K L Kw Lw) :
    (K - FK) / (L - FL) < K / L := by
  rw [leamer_consumption_ratio hFK hFL hs]
  rw [leamerCapitalAbundant, div_lt_div_iff₀ hLw hKw] at habund
  rw [div_lt_div_iff₀ hLw hL]
  linarith

/-- Feenstra, p. 40: the comparison (2.3) does not depend on the consumption share: for any two
shares `s, s' > 0`, the consumption capital/labour ratios agree (moving the consumption point
along the diagonal has no effect), so Leamer's test is robust to unbalanced trade. -/
theorem leamer1980_robust_imbalance {K L Kw Lw s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    (K - (K - s * Kw)) / (L - (L - s * Lw)) = (K - (K - s' * Kw)) / (L - (L - s' * Lw)) := by
  rw [leamer_consumption_ratio rfl rfl hs, leamer_consumption_ratio rfl rfl hs']

/-- Feenstra, **Theorem (Leamer 1980)** in the HOV economy: with full employment, proportional
consumption and world consumption equal to world output, if country `i` (with positive share
and endowments) is capital abundant, the capital/labour ratio embodied in its production exceeds
that embodied in its consumption. -/
theorem leamer1980_hov {ι γ κ : Type*} [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (Dw : γ → ℝ)
    (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (i : ι)
    (capital labour : κ) (hs : 0 < s i) (hL : 0 < V i labour)
    (hKw : 0 < ∑ j, V j capital) (hLw : 0 < ∑ j, V j labour)
    (habund : leamerCapitalAbundant (V i capital) (V i labour) (∑ j, V j capital)
      (∑ j, V j labour)) :
    (V i capital - (A *ᵥ (Y i - D i)) capital) / (V i labour - (A *ᵥ (Y i - D i)) labour) <
      V i capital / V i labour :=
  leamer1980_equation_2_3 (equation_2_2a A Y D V s Dw hfull hD hDw i capital)
    (equation_2_2b A Y D V s Dw hfull hD hDw i labour) hs hL hKw hLw habund

/-- Feenstra, p. 40 (corrected form): if the consumption share lies strictly between the labour
and capital endowment shares, `L/L w < s < K/K w`, then the consumption point `(s L w, s K w)`
is to the right of and below the endowment point `(L, K)`. -/
theorem leamer_diagram_of_share {K L Kw Lw s : ℝ} (hKw : 0 < Kw) (hLw : 0 < Lw)
    (h1 : L / Lw < s) (h2 : s < K / Kw) :
    L < s * Lw ∧ s * Kw < K :=
  ⟨(div_lt_iff₀ hLw).1 h1, (lt_div_iff₀ hKw).1 h2⟩

/-- Feenstra, p. 40 (corrected form): with **balanced trade** at common positive factor prices
`w, r`, the consumption share is the GDP share `s = (wL + rK)/(wL w + rK w)`; if capital is
abundant, the consumption point is to the right of and below the endowment point. -/
theorem leamer_diagram_balanced {K L Kw Lw w r : ℝ} (hKw : 0 < Kw)
    (hLw : 0 < Lw) (hw : 0 < w) (hr : 0 < r) (habund : leamerCapitalAbundant K L Kw Lw) :
    L < (w * L + r * K) / (w * Lw + r * Kw) * Lw ∧
      (w * L + r * K) / (w * Lw + r * Kw) * Kw < K := by
  rw [leamerCapitalAbundant, div_lt_div_iff₀ hLw hKw] at habund
  have hden : 0 < w * Lw + r * Kw := by positivity
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith

/-- Feenstra, p. 40: with balanced trade, `s = (wL + rK)/(wL w + rK w)`, the value of the
factor content of trade is zero, `w F_L + r F_K = 0`, so the line from the endowment point to the
consumption point has slope `F_K / F_L = -w/r`, the factor price ratio. -/
theorem leamer_balanced_slope {K L Kw Lw w r : ℝ} (hden : w * Lw + r * Kw ≠ 0) (hr : r ≠ 0)
    (hFL : L - (w * L + r * K) / (w * Lw + r * Kw) * Lw ≠ 0) :
    w * (L - (w * L + r * K) / (w * Lw + r * Kw) * Lw) +
        r * (K - (w * L + r * K) / (w * Lw + r * Kw) * Kw) = 0 ∧
      (K - (w * L + r * K) / (w * Lw + r * Kw) * Kw) /
        (L - (w * L + r * K) / (w * Lw + r * Kw) * Lw) = -(w / r) := by
  have h0 : w * (L - (w * L + r * K) / (w * Lw + r * Kw) * Lw) +
      r * (K - (w * L + r * K) / (w * Lw + r * Kw) * Kw) = 0 := by
    field_simp
    ring
  refine ⟨h0, ?_⟩
  set FL := L - (w * L + r * K) / (w * Lw + r * Kw) * Lw
  set FK := K - (w * L + r * K) / (w * Lw + r * Kw) * Kw
  rw [div_eq_iff hFL]
  field_simp
  linarith

/-- Feenstra, p. 40, **printed claim false as stated**: "since the consumption point must lie
on the diagonal, it is necessarily to the right of and below the endowment point". Without
balanced trade this fails: with `L = 1`, `K = 2`, `L w = K w = 10` (capital abundant) and a
trade surplus giving `s = 1/20`, the consumption point `(1/2, 1/2)` is to the left of and below
`(1, 2)`. -/
theorem leamer_diagram_printed_false :
    ¬ ∀ K L Kw Lw s : ℝ, 0 < K → 0 < L → 0 < Kw → 0 < Lw → 0 < s → s ≤ 1 →
      leamerCapitalAbundant K L Kw Lw → L < s * Lw ∧ s * Kw < K := by
  intro h
  have := (h 2 1 10 10 (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [leamerCapitalAbundant]; norm_num)).1
  norm_num at this

/-- Feenstra, p. 41 and fn 7: with a large enough trade surplus a capital-abundant country
exports the services of both factors (`F_K > 0` and `F_L > 0`), as the United States did in
1947; Leamer's comparison (2.3) still holds. Instance: `L = 1`, `K = 2`, `L w = K w = 10`,
`s = 1/20`. -/
theorem leamer_both_exported :
    let K : ℝ := 2
    let L : ℝ := 1
    let Kw : ℝ := 10
    let Lw : ℝ := 10
    let s : ℝ := 1 / 20
    leamerCapitalAbundant K L Kw Lw ∧ 0 < K - s * Kw ∧ 0 < L - s * Lw ∧
      (K - (K - s * Kw)) / (L - (L - s * Lw)) < K / L := by
  norm_num [leamerCapitalAbundant]

/-- Feenstra, fn 7, p. 41 (Brecher and Choudhri 1982a): with `F_L = L - s L w` and
`s = p·D / p·D w` (fn 5), country `i` exports labour services exactly when its per capita
expenditure is below the world average: `F_L > 0 ↔ p·D/L < p·D w/L w`. -/
theorem brecherChoudhri_footnote_7 {L Lw FL s pD pDw : ℝ} (hFL : FL = L - s * Lw)
    (hs : s = pD / pDw) (hL : 0 < L) (hLw : 0 < Lw) (hpDw : 0 < pDw) :
    0 < FL ↔ pD / L < pDw / Lw := by
  rw [hFL, hs, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hpDw, div_lt_div_iff₀ hL hLw]
  constructor <;> intro h <;> linarith

end Feenstra.HeckscherOhlin

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Partial and complete tests of the HOV theorem (Feenstra, Chapter 2, pp. 41–48)

* (2.4), p. 42: with as many goods as factors and `A` invertible, `T = A⁻¹(V - sV w)`
  (`equation_2_4`, `equation_2_4_hov`).
* (2.5), p. 43 (Baldwin's regression of `T` on `A'`): when `A` has full row rank, `AA'` is
  positive definite and so is its inverse (`partialTests_gram_posDef`,
  `partialTests_gram_inv_posDef`); `β̂ = (AA')⁻¹ A T` solves the normal equations and minimises
  the sum of squared residuals (`partialTests_ols_normal`, `partialTests_ols_min`); under HOV,
  `β̂ = (AA')⁻¹ (V - sV w)` (`equation_2_5`).
* p. 43: the sign pattern of `β̂` can differ from that of `V - sV w`: an explicit example
  (`partialTests_sign_reversal`).
* (2.6), p. 44: the scalar form `T_j = ∑ₖ β_jk (V_k - s V w_k)` with `β = A⁻¹`
  (`equation_2_6`), and `β_jk` is the Rybczynski effect of factor `k` on output `j`
  (`partialTests_rybczynski_effect`).
* pp. 46–47: the sign and rank tests of Bowen, Leamer and Sveikauskas (1987)
  (`hovSignTest`, `hovRankTest`); both pass in every country, factor and pair of factors when the
  HOV equation holds exactly (`hovSignTest_of_hov`, `hovRankTest_of_hov`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- If `G` is invertible and `G b = v`, then `G⁻¹ v = b`. -/
theorem partialTests_inv_mulVec_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : IsUnit G.det) {b v : n → ℝ} (h : G *ᵥ b = v) : G⁻¹ *ᵥ v = b := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]

/-- Feenstra, (2.4), p. 42: with as many goods as factors and `A` invertible, the HOV equation
`A T = V - s V w` can be solved for net exports, `T = A⁻¹ (V - s V w)`. -/
theorem equation_2_4 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : IsUnit A.det) (T v : n → ℝ) (hHOV : A *ᵥ T = v) : T = A⁻¹ *ᵥ v :=
  (partialTests_inv_mulVec_of_mulVec hA hHOV).symm

/-- Feenstra, (2.4), p. 42, in the HOV economy: with a square invertible requirements matrix,
`T i = A⁻¹ (V i - s i V w)`. -/
theorem equation_2_4_hov {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A.det) (Y D : ι → n → ℝ) (V : ι → n → ℝ) (s : ι → ℝ)
    (Dw : n → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) :
    Y i - D i = A⁻¹ *ᵥ (V i - s i • ∑ j, V j) :=
  equation_2_4 A hA _ _ (hov_equation_2_1 A Y D V s Dw hfull hD hDw i)

/-- Feenstra, (2.5), p. 43: if `A` (factors × goods) has full row rank (its rows are linearly
independent, `x ↦ x A` injective), then `AA'` is positive definite. -/
theorem partialTests_gram_posDef {κ γ : Type*} [Fintype κ] [Fintype γ] (A : Matrix κ γ ℝ)
    (hA : Function.Injective A.vecMul) : (A * Aᵀ).PosDef := by
  have h := PosDef.mul_conjTranspose_self A hA
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Feenstra, (2.5), p. 43: with `A` of full row rank, `(AA')⁻¹` is positive definite. -/
theorem partialTests_gram_inv_posDef {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) : (A * Aᵀ)⁻¹.PosDef :=
  (partialTests_gram_posDef A hA).inv

/-- With `A` of full row rank, `det (AA') ≠ 0`. -/
theorem partialTests_gram_isUnit_det {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) : IsUnit (A * Aᵀ).det :=
  (isUnit_iff_isUnit_det _).1 (partialTests_gram_posDef A hA).isUnit

/-- Feenstra, (2.5), p. 43: the OLS estimator of Baldwin's regression `T = A'β` is
`β̂ = (AA')⁻¹ A T`. -/
noncomputable def partialTestsOLS {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (T : γ → ℝ) : κ → ℝ :=
  (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ T)

/-- Feenstra, (2.5), p. 43: `β̂` solves the normal equations `A (T - A'β̂) = 0`. -/
theorem partialTests_ols_normal {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) (T : γ → ℝ) :
    A *ᵥ (T - Aᵀ *ᵥ partialTestsOLS A T) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, partialTestsOLS, mulVec_mulVec,
    mul_nonsing_inv _ (partialTests_gram_isUnit_det A hA), one_mulVec, sub_self]

/-- Feenstra, (2.5), p. 43: `β̂ = (AA')⁻¹ A T` is the ordinary least squares estimator: it
minimises the sum of squared residuals `‖T - A'β‖²` over all `β`. -/
theorem partialTests_ols_min {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (hA : Function.Injective A.vecMul) (T : γ → ℝ) (β : κ → ℝ) :
    (T - Aᵀ *ᵥ partialTestsOLS A T) ⬝ᵥ (T - Aᵀ *ᵥ partialTestsOLS A T) ≤
      (T - Aᵀ *ᵥ β) ⬝ᵥ (T - Aᵀ *ᵥ β) := by
  set e := T - Aᵀ *ᵥ partialTestsOLS A T with he
  set u := Aᵀ *ᵥ (partialTestsOLS A T - β) with hu
  have hsplit : T - Aᵀ *ᵥ β = e + u := by
    rw [he, hu, mulVec_sub]
    abel
  have hcross : e ⬝ᵥ u = 0 := by
    rw [hu, dotProduct_mulVec, vecMul_transpose, he, partialTests_ols_normal A hA T,
      zero_dotProduct]
  have hcross' : u ⬝ᵥ e = 0 := by rw [dotProduct_comm, hcross]
  have hsq : 0 ≤ u ⬝ᵥ u := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg (u x)
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hcross']
  linarith

/-- Feenstra, (2.5), p. 43: under the HOV theorem `A T = V - s V w`, Baldwin's estimator is the
contaminated estimate `β̂ = (AA')⁻¹ (V - s V w)`. -/
theorem equation_2_5 {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    (A : Matrix κ γ ℝ) (T : γ → ℝ) (v : κ → ℝ) (hHOV : A *ᵥ T = v) :
    partialTestsOLS A T = (A * Aᵀ)⁻¹ *ᵥ v := by
  rw [partialTestsOLS, hHOV]

/-- The requirements matrix of the sign-reversal example: two factors, three goods. -/
def partialTestsExampleA : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 1, 0; 1, 1, 1]

/-- Feenstra, p. 43: **sign reversal** in Baldwin's regression. For the full-row-rank matrix
`A = [[1,1,0],[1,1,1]]` and net exports `T = (0,1,1)`, the factor contents are
`A T = V - s V w = (1, 2)`, both positive (the country is abundant in both factors), yet
`β̂ = (AA')⁻¹ (1, 2) = (-1/2, 1)`: the first coefficient has the opposite sign. -/
theorem partialTests_sign_reversal :
    Function.Injective partialTestsExampleA.vecMul ∧
      partialTestsExampleA *ᵥ ![0, 1, 1] = ![1, 2] ∧
      partialTestsOLS partialTestsExampleA ![0, 1, 1] = ![-1 / 2, 1] ∧
      0 < (![1, 2] : Fin 2 → ℝ) 0 ∧ (![-1 / 2, 1] : Fin 2 → ℝ) 0 < 0 := by
  have hT : partialTestsExampleA *ᵥ ![0, 1, 1] = ![1, 2] := by
    ext i
    fin_cases i <;>
      simp [partialTestsExampleA, mulVec, dotProduct, Fin.sum_univ_succ, one_add_one_eq_two]
  have hG : partialTestsExampleA * partialTestsExampleAᵀ = !![2, 2; 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [partialTestsExampleA, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hdet : IsUnit (partialTestsExampleA * partialTestsExampleAᵀ).det := by
    rw [hG, det_fin_two_of]
    norm_num
  have hinj : Function.Injective partialTestsExampleA.vecMul := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h2 := congrFun hxy 2
    simp [partialTestsExampleA, vecMul, dotProduct, Fin.sum_univ_succ] at h0 h2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      linarith
    · simpa using h2
  refine ⟨hinj, hT, ?_, by norm_num, by norm_num⟩
  rw [partialTestsOLS, hT]
  apply partialTests_inv_mulVec_of_mulVec hdet
  rw [hG]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- Feenstra, (2.6), p. 44: the scalar form of (2.4): writing `β = A⁻¹`, net exports of good `j`
are `T_j = ∑ₖ β_jk (V_k - s V w_k)`. -/
theorem equation_2_6 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : IsUnit A.det) (T v : n → ℝ) (hHOV : A *ᵥ T = v) (j : n) :
    T j = ∑ k, A⁻¹ j k * v k := by
  rw [equation_2_4 A hA T v hHOV]
  rfl

/-- Feenstra, p. 44: the coefficients `β_jk = (A⁻¹)_jk` are Rybczynski effects: with full
employment `A Y = V` and `A` invertible, raising the endowment of factor `k` by `t` changes the
output of good `j` by `t β_jk`. -/
theorem partialTests_rybczynski_effect {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A.det) (V V' Y Y' : n → ℝ) (hY : A *ᵥ Y = V)
    (hY' : A *ᵥ Y' = V') (k : n) (t : ℝ) (hV' : V' = V + t • Pi.single k 1) (j : n) :
    Y' j - Y j = t * A⁻¹ j k := by
  rw [equation_2_4 A hA Y' V' hY', equation_2_4 A hA Y V hY, hV', mulVec_add, mulVec_smul]
  simp [mulVec_single]

/-- Feenstra, p. 46: the **sign test** of Bowen, Leamer and Sveikauskas (1987) for country `i`
and factor `k`: the measured factor content `F_k` has the sign of `V_k - s V w_k`. -/
def hovSignTest {κ : Type*} (F v : κ → ℝ) (k : κ) : Prop :=
  SignType.sign (F k) = SignType.sign (v k)

/-- Feenstra, p. 47: the **rank test** for country `i` and factors `k, l`: `F_k > F_l` exactly
when `V_k - s V w_k > V_l - s V w_l`. -/
def hovRankTest {κ : Type*} (F v : κ → ℝ) (k l : κ) : Prop :=
  F l < F k ↔ v l < v k

/-- Feenstra, pp. 46–47: if the HOV equation (2.1) holds exactly, `A T = V - s V w`, the sign
test is passed for every factor. -/
theorem hovSignTest_of_hov {κ γ : Type*} [Fintype γ] (A : Matrix κ γ ℝ) (T : γ → ℝ)
    (v : κ → ℝ) (hHOV : A *ᵥ T = v) (k : κ) : hovSignTest (A *ᵥ T) v k := by
  rw [hovSignTest, hHOV]

/-- Feenstra, p. 47: if the HOV equation (2.1) holds exactly, the rank test is passed for every
pair of factors. -/
theorem hovRankTest_of_hov {κ γ : Type*} [Fintype γ] (A : Matrix κ γ ℝ) (T : γ → ℝ)
    (v : κ → ℝ) (hHOV : A *ᵥ T = v) (k l : κ) : hovRankTest (A *ᵥ T) v k l := by
  rw [hovRankTest, hHOV]

end Feenstra.HeckscherOhlin

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Technology differences: Trefler (1993a, 1995, 1998) (Feenstra, Chapter 2, pp. 50–56)

* (2.7), p. 50: the HOV equation in efficiency units, `F i k = π i k V i k - s i ∑ⱼ π j k V j k`.
* **Theorem (Trefler 1993a)**, p. 50: with the United States as numeraire (`π US = 1`), the
  productivities solving (2.7) for every country exist and are unique whenever the factor
  contents balance over the world, `s US ≠ 0` and every other country's endowment is nonzero
  (`trefler1993a`, all factors at once `trefler1993a_all_factors`). This holds for **all** such
  data, not only "almost all": the coefficient matrix of the reduced system (the US equations
  dropped) has determinant `s US ∏ V i` (`trefler1993a_reduced_mulVec`,
  `trefler1993a_reduced_det`,
  `trefler1993a_reduced_isUnit`). Without the hypotheses uniqueness fails
  (`trefler1993a_not_unique_zero_endowment`, `trefler1993a_not_unique_zero_share`), and the
  solution need not be positive (`trefler1993a_negative_productivity`).
* **Problem 2.1**, p. 61: with zero factor content of trade, `π i = (s i / V i)/(s US / V US)`,
  so `π i / π j = (s i / V i)/(s j / V j)`; for labour this is relative GDP per capita (fn 16,
  Gabaix) (`problem_2_1`, `problem_2_1_ratio`, `problem_2_1_gabaix`).
* (2.8)–(2.10), pp. 52–53: uniform technology differences `δ i A i = A US` give
  `A US T i = δ i V i - s i ∑ⱼ δ j V j` (`equation_2_8`, `equation_2_9`, `equation_2_10`).
* (2.11)–(2.13), pp. 55–56: if every country's output is exported to each country in
  proportion to the importer's GDP share, `X i j = s j Y i` (2.11), the factor content of
  bilateral exports is `F i j = s j V i` (2.11′); with the algebra (2.12), the
  **Theorem (Trefler 1998)** (2.13) `V i - s i ∑ⱼ V j = ∑_{j≠i} F i j - ∑_{j≠i} F j i` holds as
  an identity (`equation_2_11_prime`, `equation_2_12`, `trefler1998_equation_2_13`); the implied
  net exports are `Y i - s i Y w` (`trefler1998_net_exports`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- Feenstra, (2.7), p. 50: the HOV equation in efficiency units for factor `k` (written for one
factor): `F i = π i V i - s i ∑ⱼ π j V j` for every country `i`. -/
def treflerEquation_2_7 {ι : Type*} [Fintype ι] (s V F π : ι → ℝ) : Prop :=
  ∀ i, F i = π i * V i - s i * ∑ j, π j * V j

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50, for one factor. Let the consumption shares sum
to one, the US share be nonzero, every non-US endowment be nonzero, and the factor contents
balance over the world, `∑ᵢ F i = 0` (as `F = A T` does when world trade balances). Then there
is exactly one productivity vector `π` with `π US = 1` solving (2.7) for **every** country
(the US included). -/
theorem trefler1993a {ι : Type*} [Fintype ι] (us : ι) (s V F : ι → ℝ)
    (hs : ∑ i, s i = 1) (hus : s us ≠ 0) (hV : ∀ i, i ≠ us → V i ≠ 0) (hF : ∑ i, F i = 0) :
    ∃! π : ι → ℝ, π us = 1 ∧ treflerEquation_2_7 s V F π := by
  classical
  set Z := (V us - F us) / s us with hZ
  have hZus : V us = F us + s us * Z := by
    rw [hZ, mul_div_cancel₀ _ hus]
    ring
  set π : ι → ℝ := fun i => if i = us then 1 else (F i + s i * Z) / V i with hπ
  have hz : ∀ i, π i * V i = F i + s i * Z := by
    intro i
    by_cases hi : i = us
    · subst hi
      simp [hπ, hZus]
    · simp only [hπ, hi, ↓reduceIte]
      exact div_mul_cancel₀ _ (hV i hi)
  have hsum : ∑ j, π j * V j = Z := by
    rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_add_distrib, hF, ← Finset.sum_mul, hs]
    ring
  refine ⟨π, ⟨by simp [hπ], fun i => ?_⟩, ?_⟩
  · rw [hsum, hz]
    ring
  · rintro π' ⟨h1, h2⟩
    have hZ' : ∑ j, π' j * V j = Z := by
      have := h2 us
      rw [h1, one_mul] at this
      rw [hZ, eq_div_iff hus]
      linarith
    funext i
    by_cases hi : i = us
    · rw [hi, h1]
      simp [hπ]
    · have := h2 i
      rw [hZ'] at this
      simp only [hπ, hi, ↓reduceIte]
      rw [eq_div_iff (hV i hi)]
      linarith

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50, all factors at once: under the hypotheses of
`trefler1993a` for every factor `k`, there is exactly one productivity array `π i k` with
`π US k = 1` such that (2.7) holds for every country and factor. -/
theorem trefler1993a_all_factors {ι κ : Type*} [Fintype ι] (us : ι)
    (s : ι → ℝ) (V F : ι → κ → ℝ) (hs : ∑ i, s i = 1) (hus : s us ≠ 0)
    (hV : ∀ i, i ≠ us → ∀ k, V i k ≠ 0) (hF : ∀ k, ∑ i, F i k = 0) :
    ∃! π : ι → κ → ℝ, (∀ k, π us k = 1) ∧
      ∀ i k, F i k = π i k * V i k - s i * ∑ j, π j k * V j k := by
  have h := fun k => trefler1993a us s (fun i => V i k) (fun i => F i k) hs hus
    (fun i hi => hV i hi k) (hF k)
  choose π hπ huniq using h
  refine ⟨fun i k => π k i, ⟨fun k => (hπ k).1, fun i k => (hπ k).2 i⟩, ?_⟩
  rintro π' ⟨h1, h2⟩
  funext i k
  have := huniq k (fun i => π' i k) ⟨h1 k, fun i => h2 i k⟩
  exact congrFun this i

/-- Feenstra, p. 50: the coefficient matrix `(I - s 1ᵀ) diag(V)` of the reduced system (2.7)
(US equations dropped, `π US = 1` moved to the right side): it maps `π` to
`π i V i - s i ∑ⱼ π j V j`. -/
theorem trefler1993a_reduced_mulVec {σ : Type*} [Fintype σ] [DecidableEq σ] (s V x : σ → ℝ) :
    ((1 - replicateCol Unit s * replicateRow Unit (fun _ => (1 : ℝ))) * diagonal V) *ᵥ x =
      fun i => x i * V i - s i * ∑ j, x j * V j := by
  ext i
  simp only [mulVec, dotProduct, diagonal, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    univ_unique, PUnit.default_eq_unit, replicateCol_apply, replicateRow_apply, mul_one, sum_const,
    card_singleton, one_smul, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [mul_comm (x i)]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- Feenstra, p. 50 (the determinant behind Trefler 1993a): by the matrix determinant lemma,
`det((I - s 1ᵀ) diag(V)) = (1 - ∑ s) ∏ V`. -/
theorem trefler1993a_det {σ : Type*} [Fintype σ] [DecidableEq σ] (s V : σ → ℝ) :
    ((1 - replicateCol Unit s * replicateRow Unit (fun _ => (1 : ℝ))) * diagonal V).det =
      (1 - ∑ i, s i) * ∏ i, V i := by
  have h : (1 : Matrix σ σ ℝ) - replicateCol Unit s * replicateRow Unit (fun _ => (1 : ℝ)) =
      1 + replicateCol Unit (-s) * replicateRow Unit (fun _ => (1 : ℝ)) := by
    ext i j
    simp [sub_eq_add_neg, Matrix.mul_apply]
  rw [det_mul, det_diagonal, h, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, sub_eq_add_neg]

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50, corrected from "for almost all datasets": the
reduced system over the non-US countries has determinant `s US ∏_{i ≠ US} V i` when the shares
sum to one, so it is nonsingular for every dataset with `s US ≠ 0` and nonzero endowments. -/
theorem trefler1993a_reduced_det {ι : Type*} [Fintype ι] [DecidableEq ι] (us : ι) (s V : ι → ℝ)
    (hs : ∑ i, s i = 1) :
    ((1 - replicateCol Unit (fun i : {i // i ≠ us} => s i) *
        replicateRow Unit (fun _ => (1 : ℝ))) * diagonal (fun i : {i // i ≠ us} => V i)).det =
      s us * ∏ i : {i // i ≠ us}, V i := by
  rw [trefler1993a_det]
  congr 1
  have h1 : ∑ i : {i // i ≠ us}, s i = ∑ i ∈ univ.erase us, s i :=
    (Finset.sum_subtype (univ.erase us) (fun i => by simp) s).symm
  rw [h1, Finset.sum_erase_eq_sub (mem_univ us), hs]
  ring

/-- Feenstra, **Theorem (Trefler 1993a)**, p. 50: the reduced system is nonsingular for every
dataset with `s US ≠ 0` and nonzero non-US endowments (so it has a unique solution for any
factor contents of trade). -/
theorem trefler1993a_reduced_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (us : ι)
    (s V : ι → ℝ) (hs : ∑ i, s i = 1) (hus : s us ≠ 0) (hV : ∀ i, i ≠ us → V i ≠ 0) :
    IsUnit ((1 - replicateCol Unit (fun i : {i // i ≠ us} => s i) *
        replicateRow Unit (fun _ => (1 : ℝ))) * diagonal (fun i : {i // i ≠ us} => V i)).det := by
  rw [trefler1993a_reduced_det us s V hs, isUnit_iff_ne_zero]
  exact mul_ne_zero hus (Finset.prod_ne_zero_iff.2 fun i _ => hV i i.2)

/-- Feenstra, p. 50: without nonzero endowments the productivities are not unique. With two
countries (US = 0), shares `(1/2, 1/2)`, endowments `(1, 0)` and factor contents
`(1/2, -1/2)`, both `π = (1, 0)` and `π = (1, 1)` solve (2.7). -/
theorem trefler1993a_not_unique_zero_endowment :
    treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 0] ![1 / 2, -1 / 2] ![1, 0] ∧
      treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 0] ![1 / 2, -1 / 2] ![1, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  refine ⟨fun i => ?_, fun i => ?_, fun h => by simpa using congrFun h 1⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> norm_num

/-- Feenstra, p. 50: without `s US ≠ 0` the productivities are not unique. With two countries
(US = 0), shares `(0, 1)`, endowments `(1, 1)` and factor contents `(1, -1)`, both `π = (1, 0)`
and `π = (1, 1)` solve (2.7). -/
theorem trefler1993a_not_unique_zero_share :
    treflerEquation_2_7 ![0, 1] ![1, 1] ![1, -1] ![1, 0] ∧
      treflerEquation_2_7 ![0, 1] ![1, 1] ![1, -1] ![1, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  refine ⟨fun i => ?_, fun i => ?_, fun h => by simpa using congrFun h 1⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_succ]

/-- Feenstra, pp. 50–51: nothing in the inversion of (2.7) guarantees positive productivities.
With two countries (US = 0), shares `(1/2, 1/2)`, endowments `(1, 1)` and factor contents
`(3, -3)`, the unique solution with `π US = 1` has `π 1 = -5 < 0`. -/
theorem trefler1993a_negative_productivity :
    ∀ π : Fin 2 → ℝ, π 0 = 1 → treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 1] ![3, -3] π →
      π 1 = -5 := by
  intro π h0 h
  have huniq := trefler1993a (0 : Fin 2) ![1 / 2, 1 / 2] ![1, 1] ![3, -3]
    (by simp [Fin.sum_univ_succ]; norm_num) (by norm_num)
    (fun i _ => by fin_cases i <;> simp) (by simp [Fin.sum_univ_succ])
  have hsol : treflerEquation_2_7 ![1 / 2, 1 / 2] ![1, 1] ![3, -3] ![1, -5] := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_succ] <;> norm_num
  have := huniq.unique ⟨h0, h⟩ ⟨by simp, hsol⟩
  rw [this]
  simp

/-- Feenstra, **Problem 2.1**, p. 61: if the factor content of trade is zero, the solution of
(2.7) with `π US = 1` is `π i = (s i / V i) / (s US / V US)`. -/
theorem problem_2_1 {ι : Type*} [Fintype ι] (us : ι) (s V π : ι → ℝ) (hus : s us ≠ 0)
    (hVus : V us ≠ 0) (h1 : π us = 1) (h : treflerEquation_2_7 s V (fun _ => 0) π) (i : ι)
    (hVi : V i ≠ 0) :
    π i = (s i / V i) / (s us / V us) := by
  have hZ : ∑ j, π j * V j = V us / s us := by
    have := h us
    rw [h1, one_mul] at this
    rw [eq_div_iff hus]
    linarith
  have hπV : π i * V i = s i * (V us / s us) := by
    have := h i
    rw [hZ] at this
    simp only at this
    linarith
  rw [eq_div_of_mul_eq hVi hπV]
  field_simp

/-- Feenstra, **Problem 2.1**, p. 61: with zero factor content of trade, relative productivities
are `π i / π j = (s i / V i) / (s j / V j)`. -/
theorem problem_2_1_ratio {ι : Type*} [Fintype ι] (us : ι) (s V π : ι → ℝ) (hus : s us ≠ 0)
    (hVus : V us ≠ 0) (h1 : π us = 1) (h : treflerEquation_2_7 s V (fun _ => 0) π) (i j : ι)
    (hVi : V i ≠ 0) (hVj : V j ≠ 0) (hsj : s j ≠ 0) :
    π i / π j = (s i / V i) / (s j / V j) := by
  rw [problem_2_1 us s V π hus hVus h1 h i hVi, problem_2_1 us s V π hus hVus h1 h j hVj]
  field_simp

/-- Feenstra, **Problem 2.1** and fn 16, p. 52 (Gabaix 1999): for labour, with GDP shares
`s i = GDP i / GDP w`, the zero-trade solution is relative GDP per capita,
`π i = (GDP i / L i) / (GDP US / L US)`. -/
theorem problem_2_1_gabaix {ι : Type*} [Fintype ι] (us : ι) (G L π : ι → ℝ) (Gw : ℝ)
    (hGw : Gw ≠ 0) (hGus : G us ≠ 0) (hLus : L us ≠ 0) (h1 : π us = 1)
    (h : treflerEquation_2_7 (fun i => G i / Gw) L (fun _ => 0) π) (i : ι) (hLi : L i ≠ 0) :
    π i = (G i / L i) / (G us / L us) := by
  rw [problem_2_1 us (fun i => G i / Gw) L π (div_ne_zero hGus hGw) hLus h1 h i hLi]
  field_simp

/-- Feenstra, (2.8), p. 52: uniform technology differences `δ i A i = A US` mean
`A i = A US / δ i` (for `δ i ≠ 0`). -/
theorem equation_2_8 {κ γ : Type*} (AUS Ai : Matrix κ γ ℝ) (δi : ℝ) (hδ : δi • Ai = AUS)
    (hδ0 : δi ≠ 0) : Ai = δi⁻¹ • AUS := by
  rw [← hδ, smul_smul, inv_mul_cancel₀ hδ0, one_smul]

/-- Feenstra, (2.9), p. 52: with country-specific technologies, full employment `A i Y i = V i`
and proportional consumption `D i = s i D w`, `D w = ∑ⱼ Y j`, the factor content of trade
measured with country `i`'s technology is `A i T i = V i - A i (s i ∑ⱼ Y j)`. -/
theorem equation_2_9 {ι γ κ : Type*} [Fintype ι] [Fintype γ] (A : ι → Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (Dw : γ → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (i : ι) :
    A i *ᵥ (Y i - D i) = V i - A i *ᵥ (s i • ∑ j, Y j) := by
  rw [mulVec_sub, hfull, hD, hDw]

/-- Feenstra, (2.10), p. 53: the HOV equation with uniform technology differences. If
`δ i A i = A US` for every country, then the factor content of trade measured with the US
technology is `F i US = A US T i = δ i V i - s i ∑ⱼ δ j V j`. -/
theorem equation_2_10 {ι γ κ : Type*} [Fintype ι] [Fintype γ] (AUS : Matrix κ γ ℝ)
    (A : ι → Matrix κ γ ℝ) (δ : ι → ℝ) (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (hδ : ∀ i, δ i • A i = AUS) (hfull : ∀ i, A i *ᵥ Y i = V i)
    (hD : ∀ i, D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (i : ι) :
    AUS *ᵥ (Y i - D i) = δ i • V i - s i • ∑ j, δ j • V j := by
  have hAY : ∀ j, AUS *ᵥ Y j = δ j • V j := by
    intro j
    rw [← hδ j, smul_mulVec, hfull]
  rw [mulVec_sub, hAY, hD, mulVec_smul, hDw, mulVec_sum]
  simp only [hAY]

/-- Feenstra, (2.11′), p. 55: if country `i`'s exports to `j ≠ i` are `X i j = s j Y i` (2.11)
and their factor content is measured with the exporter's technology, `F i j = A i X i j`, then
by full employment `F i j = s j V i`. -/
theorem equation_2_11_prime {ι γ κ : Type*} [Fintype γ] (A : ι → Matrix κ γ ℝ)
    (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (X : ι → ι → γ → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hX : ∀ i j, j ≠ i → X i j = s j • Y i) (i j : ι)
    (hji : j ≠ i) :
    A i *ᵥ X i j = s j • V i := by
  rw [hX i j hji, mulVec_smul, hfull]

/-- Feenstra, (2.12), p. 55: with the shares summing to one, country `i`'s relative endowment is
`V i - s i ∑ⱼ V j = (∑_{j≠i} s j) V i - s i ∑_{j≠i} V j`. -/
theorem equation_2_12 {ι κ : Type*} [Fintype ι] [DecidableEq ι] (V : ι → κ → ℝ) (s : ι → ℝ)
    (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j = (1 - s i) • V i - s i • ∑ j ∈ univ.erase i, V j ∧
      V i - s i • ∑ j, V j = (∑ j ∈ univ.erase i, s j) • V i - s i • ∑ j ∈ univ.erase i, V j := by
  have hV : ∑ j, V j = V i + ∑ j ∈ univ.erase i, V j := (add_sum_erase _ _ (mem_univ i)).symm
  have hsi : ∑ j ∈ univ.erase i, s j = 1 - s i := by
    rw [Finset.sum_erase_eq_sub (mem_univ i), hs]
  have h1 : V i - s i • ∑ j, V j = (1 - s i) • V i - s i • ∑ j ∈ univ.erase i, V j := by
    rw [hV, smul_add, sub_smul, one_smul]
    abel
  exact ⟨h1, by rw [hsi, h1]⟩

/-- Feenstra, **Theorem (Trefler 1998)**, (2.13), p. 56: if every country's output is exported
to each other country in proportion to the importer's GDP share (2.11), and bilateral factor
contents are measured with the exporter's technology, then the HOV equation holds as an
identity: `V i - s i ∑ⱼ V j = ∑_{j≠i} F i j - ∑_{j≠i} F j i`. -/
theorem trefler1998_equation_2_13 {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (A : ι → Matrix κ γ ℝ) (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (X : ι → ι → γ → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hX : ∀ i j, j ≠ i → X i j = s j • Y i)
    (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j =
      ∑ j ∈ univ.erase i, A i *ᵥ X i j - ∑ j ∈ univ.erase i, A j *ᵥ X j i := by
  have h1 : ∑ j ∈ univ.erase i, A i *ᵥ X i j = (∑ j ∈ univ.erase i, s j) • V i := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj =>
      equation_2_11_prime A Y V s X hfull hX i j (ne_of_mem_erase hj)
  have h2 : ∑ j ∈ univ.erase i, A j *ᵥ X j i = s i • ∑ j ∈ univ.erase i, V j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      equation_2_11_prime A Y V s X hfull hX j i (ne_of_mem_erase hj).symm
  rw [h1, h2]
  exact (equation_2_12 V s hs i).2

/-- Feenstra, p. 55: under (2.11) the net exports `T i = ∑_{j≠i} X i j - ∑_{j≠i} X j i` are
`Y i - s i ∑ⱼ Y j`, the same as with proportional consumption `D i = s i Y w`. -/
theorem trefler1998_net_exports {ι γ : Type*} [Fintype ι] [DecidableEq ι] (Y : ι → γ → ℝ)
    (s : ι → ℝ) (X : ι → ι → γ → ℝ) (hX : ∀ i j, j ≠ i → X i j = s j • Y i)
    (hs : ∑ i, s i = 1) (i : ι) :
    ∑ j ∈ univ.erase i, X i j - ∑ j ∈ univ.erase i, X j i = Y i - s i • ∑ j, Y j := by
  have h1 : ∑ j ∈ univ.erase i, X i j = (∑ j ∈ univ.erase i, s j) • Y i := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => hX i j (ne_of_mem_erase hj)
  have h2 : ∑ j ∈ univ.erase i, X j i = s i • ∑ j ∈ univ.erase i, Y j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj => hX j i (ne_of_mem_erase hj).symm
  rw [h1, h2]
  exact ((equation_2_12 Y s hs i).2).symm

end Feenstra.HeckscherOhlin

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Deardorff (1984b) and Helpman (1984a) (Feenstra, Chapter 2, pp. 56–60)

**Deardorff's law of comparative advantage.**
* (2.14), p. 57: profit maximisation at autarky prices, autarky consumption equal to autarky
  production, and revealed preference (from the gains from trade, Chapter 6, taken as a stated
  hypothesis as in the book) give `p^a·D ≥ p^a·D^a = p^a·Y^a ≥ p^a·Y` (`equation_2_14`).
* (2.15), p. 57: with balanced trade `p·T = 0`, `(p^a - p)·T ≤ 0` (`deardorff_equation_2_15`);
  from a production set and a utility function with strict gains from trade the inequality is
  strict (`deardorff_equation_2_15_model`), with an instance where all hypotheses hold
  (`deardorff_instance`). With two goods: a country exporting good 1 has a lower autarky relative
  price of good 1 (`deardorff_two_goods`).

**Helpman's bilateral factor-content inequalities (no FPE).** Identical constant-returns
technologies `f k` (concave on `ℝ^L₊`), common goods prices `p ≥ 0`, and each country in a factor
market equilibrium (MWG `IsFactorEqm`) at its own factor prices `w`. Country `i` exports the share
`λ k` of its output of good `k` to `j`, `X i j = (λ k f k (z i k))ₖ`, with factor content
`F i j = ∑ₖ λ k z i k` measured with the exporter's technology.
* (2.16), p. 58: `p·(Y j + X i j) ≤ G(p, V j + F i j) ≤ p·Y j + w j·F i j`
  (`equation_2_16`), using superadditivity of concave constant-returns functions
  (`helpman_superadditive`) and the supergradient property of GDP (MWG
  `factorEqm_supergradient`); also in the book's GDP-function form, with `G` concave and
  differentiable with gradient `w j` (`equation_2_16_gdp`).
* p. 59: with constant returns the value of output equals factor payments, `p·X i j = w i·F i j`
  (`helpman_zero_profit`, `helpman_value_exports`).
* (2.17)–(2.19), p. 59: `(w j - w i)·F i j ≥ 0`, `(w j - w i)·F j i ≤ 0`, and
  **Helpman (1984a)** `(w j - w i)·(F i j - F j i) ≥ 0` (`equation_2_17`, `equation_2_18`,
  `helpman1984a_equation_2_19`, and `equation_2_17_gdp`); an instance with factor prices not
  equalised in which all hypotheses hold (`helpman_instance`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset MWG.GeneralEquilibriumExamples MWG.ConsumerChoice

/-- Feenstra, (2.14), p. 57: if autarky production `Y^a` maximises the value of output at
autarky prices (so `p^a·Y ≤ p^a·Y^a` for the feasible free-trade production `Y`), autarky
consumption equals autarky production, and the free-trade consumption `D` was not affordable at
autarky prices (`p^a·D^a ≤ p^a·D`, revealed preference from the gains from trade), then
`p^a·Y ≤ p^a·D`, i.e. `p^a·(Y - D) ≤ 0`. -/
theorem equation_2_14 {γ : Type*} [Fintype γ] (pa Ya Da Y D : γ → ℝ)
    (hprofit : pa ⬝ᵥ Y ≤ pa ⬝ᵥ Ya) (hautarky : Da = Ya) (hRP : pa ⬝ᵥ Da ≤ pa ⬝ᵥ D) :
    pa ⬝ᵥ (Y - D) ≤ 0 := by
  rw [dotProduct_sub]
  rw [hautarky] at hRP
  linarith

/-- Feenstra, **(2.15), Deardorff (1984b)**, p. 57: under the hypotheses of (2.14) and balanced
trade at free-trade prices, `p·T = 0`, the net exports `T = Y - D` satisfy `(p^a - p)·T ≤ 0`:
on average countries export goods whose autarky prices are below free-trade prices. -/
theorem deardorff_equation_2_15 {γ : Type*} [Fintype γ] (pa p Ya Da Y D : γ → ℝ)
    (hprofit : pa ⬝ᵥ Y ≤ pa ⬝ᵥ Ya) (hautarky : Da = Ya) (hRP : pa ⬝ᵥ Da ≤ pa ⬝ᵥ D)
    (hbal : p ⬝ᵥ (Y - D) = 0) :
    (pa - p) ⬝ᵥ (Y - D) ≤ 0 := by
  rw [sub_dotProduct, hbal, sub_zero]
  exact equation_2_14 pa Ya Da Y D hprofit hautarky hRP

/-- Feenstra, (2.14)–(2.15), p. 57, from primitives: production set `P`, autarky production
`Y^a ∈ P` maximising `p^a·y` on `P`, free-trade production `Y ∈ P`, autarky consumption `Y^a`
maximising utility `u` on the autarky budget set, and strict gains from trade `u Y^a < u D`
(Chapter 6, a hypothesis here). With balanced trade, `(p^a - p)·(Y - D) < 0`. -/
theorem deardorff_equation_2_15_model {γ : Type*} [Fintype γ] (P : Set (γ → ℝ))
    (u : (γ → ℝ) → ℝ) (pa p Ya Y D : γ → ℝ) (hYa : ∀ y ∈ P, pa ⬝ᵥ y ≤ pa ⬝ᵥ Ya) (hY : Y ∈ P)
    (hDa : ∀ d, pa ⬝ᵥ d ≤ pa ⬝ᵥ Ya → u d ≤ u Ya) (hgains : u Ya < u D)
    (hbal : p ⬝ᵥ (Y - D) = 0) :
    (pa - p) ⬝ᵥ (Y - D) < 0 := by
  have hRP : pa ⬝ᵥ Ya < pa ⬝ᵥ D := by
    by_contra h
    exact absurd (hDa D (not_lt.1 h)) (not_le.2 hgains)
  have := hYa Y hY
  rw [sub_dotProduct, hbal, sub_zero, dotProduct_sub]
  linarith

/-- Feenstra, p. 57: the hypotheses of `deardorff_equation_2_15_model` can all hold. Two goods,
`P = {y : y₀ + y₁ ≤ 2}`, autarky prices `(1, 1)` and production `(1, 1)`, Leontief utility
`min d₀ d₁`, free-trade prices `(2, 1)`, production `(2, 0)` and consumption `(4/3, 4/3)`. -/
theorem deardorff_instance :
    let P : Set (Fin 2 → ℝ) := {y | y 0 + y 1 ≤ 2}
    let u : (Fin 2 → ℝ) → ℝ := fun d => min (d 0) (d 1)
    let pa : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![2, 1]
    let Ya : Fin 2 → ℝ := ![1, 1]
    let Y : Fin 2 → ℝ := ![2, 0]
    let D : Fin 2 → ℝ := ![4 / 3, 4 / 3]
    (∀ y ∈ P, pa ⬝ᵥ y ≤ pa ⬝ᵥ Ya) ∧ Y ∈ P ∧ (∀ d, pa ⬝ᵥ d ≤ pa ⬝ᵥ Ya → u d ≤ u Ya) ∧
      u Ya < u D ∧ p ⬝ᵥ (Y - D) = 0 := by
  intro P u pa p Ya Y D
  refine ⟨fun y hy => ?_, ?_, fun d hd => ?_, ?_, ?_⟩
  · change y 0 + y 1 ≤ 2 at hy
    simp [pa, Ya, dotProduct, Fin.sum_univ_succ]
    linarith
  · simp [P, Y]
  · simp [pa, Ya, dotProduct, Fin.sum_univ_succ] at hd
    simp only [u, Ya, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
    have h0 := min_le_left (d 0) (d 1)
    have h1 := min_le_right (d 0) (d 1)
    linarith
  · simp only [u, Ya, D, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
    norm_num
  · simp [p, Y, D, dotProduct, Fin.sum_univ_succ]
    norm_num

/-- Feenstra, p. 57: with two goods, positive free-trade and autarky prices, balanced trade and
Deardorff's inequality, a country exporting good 1 (`T₀ > 0`) has a weakly lower autarky
relative price of good 1: `p^a₀ / p^a₁ ≤ p₀ / p₁`. -/
theorem deardorff_two_goods (pa p T : Fin 2 → ℝ) (hp1 : 0 < p 1) (hpa1 : 0 < pa 1)
    (hD : (pa - p) ⬝ᵥ T ≤ 0) (hbal : p ⬝ᵥ T = 0) (hT : 0 < T 0) :
    pa 0 / pa 1 ≤ p 0 / p 1 := by
  rw [sub_dotProduct, hbal, sub_zero] at hD
  simp only [dotProduct, Fin.sum_univ_two] at hD hbal
  rw [div_le_div_iff₀ hpa1 hp1]
  have hT1 : T 1 = -(p 0 * T 0) / p 1 := by
    field_simp
    linarith
  rw [hT1] at hD
  have key : (pa 0 * p 1 - p 0 * pa 1) * T 0 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hD hp1.le
    rw [mul_add, mul_zero] at h
    have : p 1 * (pa 1 * (-(p 0 * T 0) / p 1)) = -(pa 1 * p 0 * T 0) := by
      field_simp
    linarith
  nlinarith

/-- Feenstra, p. 58: a concave function on `ℝ^L₊` that is homogeneous of degree one
(constant returns to scale) is superadditive, `g x + g y ≤ g (x + y)`. -/
theorem helpman_superadditive {L : ℕ} {g : (Fin L → ℝ) → ℝ}
    (hconc : ConcaveOn ℝ (nonnegOrthant L) g)
    (hcrs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, g (t • x) = t * g x)
    {x y : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) (hy : y ∈ nonnegOrthant L) :
    g x + g y ≤ g (x + y) := by
  have h := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hxy : x + y ∈ nonnegOrthant L := fun l => add_nonneg (hx l) (hy l)
  rw [← smul_add (1 / 2 : ℝ) x y, hcrs (1 / 2) (by norm_num) _ hxy, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- Feenstra, p. 59: with constant returns to scale, profit maximisation implies zero profit:
the value of output equals the payments to the factors used, `p k f k (z) = w·z`. -/
theorem helpman_zero_profit {κ : Type*} {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {w : Fin L → ℝ} {k : κ} {z : Fin L → ℝ}
    (hcrs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hopt : IsOptimalInput f p w k z) :
    p k * f k z = w ⬝ᵥ z := by
  have hz := hopt.1
  have h2z : (2 : ℝ) • z ∈ nonnegOrthant L := fun l => by
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hz l)
  have h0z : (0 : ℝ) • z ∈ nonnegOrthant L := fun l => by simp
  have h2 := hopt.2 _ h2z
  have h0 := hopt.2 _ h0z
  rw [hcrs 2 (by norm_num) z hz, dotProduct_smul, smul_eq_mul] at h2
  rw [hcrs 0 le_rfl z hz, dotProduct_smul, smul_eq_mul] at h0
  linarith

/-- Feenstra, p. 58: the gross exports from `i` to `j` when `i` ships the share `λ k` of its
output of good `k`: `X i j k = λ k f k (z i k)`. -/
def helpmanExports {κ : Type*} {L : ℕ} (f : κ → (Fin L → ℝ) → ℝ) (zi : κ → Fin L → ℝ)
    (lam : κ → ℝ) : κ → ℝ :=
  fun k => lam k * f k (zi k)

/-- Feenstra, p. 58: the factor content of these exports measured with the exporter's
technology, `F i j = ∑ₖ λ k z i k`. -/
def helpmanFactorContent {κ : Type*} [Fintype κ] {L : ℕ} (zi : κ → Fin L → ℝ) (lam : κ → ℝ) :
    Fin L → ℝ :=
  ∑ k, lam k • zi k

/-- Feenstra, p. 59: with constant returns, the value of country `i`'s exports equals the value
of the factors embodied in them at `i`'s factor prices, `p·X i j = w i·F i j`. -/
theorem helpman_value_exports {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ}
    {p : κ → ℝ} {Vi wi : Fin L → ℝ} {zi : κ → Fin L → ℝ}
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hi : IsFactorEqm f p Vi wi zi) (lam : κ → ℝ) :
    p ⬝ᵥ helpmanExports f zi lam = wi ⬝ᵥ helpmanFactorContent zi lam := by
  rw [helpmanFactorContent, dotProduct_sum, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  change p k * (lam k * f k (zi k)) = wi ⬝ᵥ (lam k • zi k)
  rw [dotProduct_smul, smul_eq_mul, ← helpman_zero_profit (hcrs k) (hi.2.1 k)]
  ring

/-- Feenstra, **(2.16)**, p. 58. With identical concave constant-returns technologies and
nonnegative goods prices, if country `j` imported the factors `F i j` embodied in `i`'s exports
instead of the goods `X i j`, it could produce `Y j + X i j`; so
`p·(Y j + X i j) ≤ G(p, V j + F i j) ≤ p·Y j + w j·F i j`, the second step by the supergradient
property of GDP at `j`'s equilibrium (MWG `factorEqm_supergradient`). -/
theorem equation_2_16 {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (lam : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    p ⬝ᵥ (fun k => f k (zj k) + helpmanExports f zi lam k) ≤
      p ⬝ᵥ (fun k => f k (zj k)) + wj ⬝ᵥ helpmanFactorContent zi lam := by
  set z' : κ → Fin L → ℝ := fun k => zj k + lam k • zi k with hz'
  have hzi : ∀ k, lam k • zi k ∈ nonnegOrthant L := fun k l => by
    simpa using mul_nonneg (hlam k) ((hi.2.1 k).1 l)
  have hz'm : ∀ k, z' k ∈ nonnegOrthant L := fun k l =>
    add_nonneg ((hj.2.1 k).1 l) (hzi k l)
  have hfeas : p ⬝ᵥ (fun k => f k (zj k) + helpmanExports f zi lam k) ≤
      ∑ k, p k * f k (z' k) := by
    rw [dotProduct]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
    have h := helpman_superadditive (hconc k) (hcrs k) ((hj.2.1 k).1) (hzi k)
    rw [hcrs k (lam k) (hlam k) _ ((hi.2.1 k).1)] at h
    exact h
  have hsup := factorEqm_supergradient hj hz'm
  have hsum : ∑ k, z' k = Vj + helpmanFactorContent zi lam := by
    rw [hz', Finset.sum_add_distrib, hj.2.2, helpmanFactorContent]
  rw [hsum, dotProduct_add] at hsup
  have hY : p ⬝ᵥ (fun k => f k (zj k)) = ∑ k, p k * f k (zj k) := rfl
  rw [hY]
  linarith

/-- Feenstra, **(2.17)**, p. 59: combining (2.16) with `p·X i j = w i·F i j`, the factors
embodied in `i`'s exports to `j` are worth more at `j`'s factor prices:
`(w j - w i)·F i j ≥ 0`. -/
theorem equation_2_17 {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (lam : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    0 ≤ (wj - wi) ⬝ᵥ helpmanFactorContent zi lam := by
  have h16 := equation_2_16 hconc hcrs hp hi hj lam hlam
  have hval := helpman_value_exports hcrs hi lam
  have hsplit : p ⬝ᵥ (fun k => f k (zj k) + helpmanExports f zi lam k) =
      p ⬝ᵥ (fun k => f k (zj k)) + p ⬝ᵥ helpmanExports f zi lam := by
    rw [← dotProduct_add]
    rfl
  rw [hsplit, hval] at h16
  rw [sub_dotProduct]
  linarith

/-- Feenstra, **(2.18)**, p. 59: by the same argument for `j`'s exports to `i` (share `μ`),
`(w j - w i)·F j i ≤ 0`. -/
theorem equation_2_18 {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) :
    (wj - wi) ⬝ᵥ helpmanFactorContent zj mu ≤ 0 := by
  have h := equation_2_17 hconc hcrs hp hj hi mu hmu
  rw [sub_dotProduct] at h ⊢
  linarith

/-- Feenstra, **(2.19), Helpman (1984a)**, p. 59: without factor price equalisation, the net
bilateral factor flows go towards the country with higher factor prices:
`(w j - w i)·(F i j - F j i) ≥ 0`. -/
theorem helpman1984a_equation_2_19 {κ : Type*} [Fintype κ] {L : ℕ}
    {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ} {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (lam mu : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) (hmu : ∀ k, 0 ≤ mu k) :
    0 ≤ (wj - wi) ⬝ᵥ (helpmanFactorContent zi lam - helpmanFactorContent zj mu) := by
  have h1 := equation_2_17 hconc hcrs hp hi hj lam hlam
  have h2 := equation_2_18 hconc hcrs hp hi hj mu hmu
  rw [dotProduct_sub]
  linarith

/-- Feenstra, (2.16), p. 58, in the book's GDP-function form: if `G(p, ·)` is concave on
`ℝ^L₊` and differentiable at `V j` with gradient `w j` (`∂G/∂V = w j`), then
`G(p, V j + F) ≤ G(p, V j) + w j·F` for any `F` with `V j + F ≥ 0`. -/
theorem equation_2_16_gdp {L : ℕ} {G : (Fin L → ℝ) → ℝ} {G' : (Fin L → ℝ) →L[ℝ] ℝ}
    {Vj wj F : Fin L → ℝ} (hconc : ConcaveOn ℝ (nonnegOrthant L) G)
    (hVj : Vj ∈ nonnegOrthant L) (hVF : Vj + F ∈ nonnegOrthant L) (hG : HasFDerivAt G G' Vj)
    (hgrad : ∀ v, G' v = wj ⬝ᵥ v) :
    G (Vj + F) ≤ G Vj + wj ⬝ᵥ F := by
  have h := concave_le_fderiv hconc hVj hVF hG
  rwa [add_sub_cancel_left, hgrad] at h

/-- Feenstra, (2.16)–(2.17), p. 58–59, in the book's GDP-function form: if
`p·(Y j + X) ≤ G(p, V j + F)` (feasibility), `G(p, V j) = p·Y j`, `G` is concave and
differentiable at `V j` with gradient `w j`, and `p·X = w i·F` (constant returns in `i`), then
`(w j - w i)·F ≥ 0`. -/
theorem equation_2_17_gdp {γ : Type*} [Fintype γ] {L : ℕ} {G : (Fin L → ℝ) → ℝ}
    {G' : (Fin L → ℝ) →L[ℝ] ℝ} (p Yj X : γ → ℝ) {Vj wi wj F : Fin L → ℝ}
    (hconc : ConcaveOn ℝ (nonnegOrthant L) G) (hVj : Vj ∈ nonnegOrthant L)
    (hVF : Vj + F ∈ nonnegOrthant L) (hG : HasFDerivAt G G' Vj) (hgrad : ∀ v, G' v = wj ⬝ᵥ v)
    (hfeas : p ⬝ᵥ (Yj + X) ≤ G (Vj + F)) (hGDP : G Vj = p ⬝ᵥ Yj) (hval : p ⬝ᵥ X = wi ⬝ᵥ F) :
    0 ≤ (wj - wi) ⬝ᵥ F := by
  have h := equation_2_16_gdp hconc hVj hVF hG hgrad
  rw [dotProduct_add] at hfeas
  rw [sub_dotProduct]
  linarith

/-- The linear technologies of the Helpman instance: good 0 is `2 z₀ + z₁`, good 1 is
`z₀ + 2 z₁`. -/
def helpmanExampleTech : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun z => 2 * z 0 + z 1, fun z => z 0 + 2 * z 1]

/-- Feenstra, pp. 58–59: the hypotheses of Helpman's inequalities can hold **without factor
price equalisation**. Linear (hence concave, constant-returns) technologies
`f₀ = 2z₀ + z₁`, `f₁ = z₀ + 2z₁`, prices `(1, 1)`; country `i` owns `(1, 0)`, produces good 0,
factor prices `(2, 3)`; country `j` owns `(0, 1)`, produces good 1, factor prices `(3, 2)`.
With export shares `λ = (1/2, 0)` and `μ = (0, 1/2)`, (2.19) holds strictly:
`(w j - w i)·(F i j - F j i) = 1`. -/
theorem helpman_instance :
    let p : Fin 2 → ℝ := ![1, 1]
    let wi : Fin 2 → ℝ := ![2, 3]
    let wj : Fin 2 → ℝ := ![3, 2]
    let zi : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    let zj : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 1]]
    let lam : Fin 2 → ℝ := ![1 / 2, 0]
    let mu : Fin 2 → ℝ := ![0, 1 / 2]
    (∀ k, ConcaveOn ℝ (nonnegOrthant 2) (helpmanExampleTech k)) ∧
      (∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant 2,
        helpmanExampleTech k (t • x) = t * helpmanExampleTech k x) ∧
      IsFactorEqm helpmanExampleTech p ![1, 0] wi zi ∧
      IsFactorEqm helpmanExampleTech p ![0, 1] wj zj ∧ wi ≠ wj ∧
      (wj - wi) ⬝ᵥ (helpmanFactorContent zi lam - helpmanFactorContent zj mu) = 1 := by
  intro p wi wj zi zj lam mu
  refine ⟨fun k => ?_, fun k t _ x _ => ?_, ⟨fun l => ?_, fun k => ⟨fun l => ?_, fun z' hz' => ?_⟩,
    ?_⟩, ⟨fun l => ?_, fun k => ⟨fun l => ?_, fun z' hz' => ?_⟩, ?_⟩, fun h => ?_, ?_⟩
  · refine ⟨convex_nonnegOrthant 2, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    fin_cases k <;> simp [helpmanExampleTech] <;> ring
  · fin_cases k <;> simp [helpmanExampleTech] <;> ring
  · fin_cases l <;> simp [wi]
  · fin_cases k <;> fin_cases l <;> simp [zi]
  · have h0 := hz' 0
    have h1 := hz' 1
    fin_cases k <;> simp [helpmanExampleTech, p, wi, zi, dotProduct, Fin.sum_univ_succ] <;>
      linarith
  · ext l
    fin_cases l <;> simp [zi, Fin.sum_univ_succ]
  · fin_cases l <;> simp [wj]
  · fin_cases k <;> fin_cases l <;> simp [zj]
  · have h0 := hz' 0
    have h1 := hz' 1
    fin_cases k <;> simp [helpmanExampleTech, p, wj, zj, dotProduct, Fin.sum_univ_succ] <;>
      linarith
  · ext l
    fin_cases l <;> simp [zj, Fin.sum_univ_succ]
  · have := congrFun h 0
    simp [wi, wj] at this
  · simp [helpmanFactorContent, wi, wj, zi, zj, lam, mu, dotProduct, Fin.sum_univ_succ]
    norm_num

end Feenstra.HeckscherOhlin

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problem 2.2: HOV with nonhomothetic (linear expenditure system) tastes (Feenstra, pp. 61–62)

Stone–Geary utility `U = ∏ᵢ (dᵢ - d̄ᵢ)^φᵢ` with `φᵢ > 0`, `∑ φᵢ = 1` (Hunter and Markusen 1988).

* (a): with income `I > p·d̄`, the demand `dᵢ = d̄ᵢ + φᵢ (I - p·d̄)/pᵢ` exhausts the budget and
  maximises `U` over all affordable bundles with `d ≥ d̄` (`problem_2_2_a_budget`,
  `problem_2_2_a`), by the weighted AM–GM inequality.
* (b): at unit prices, `dᵢ = δᵢ + φᵢ I` with `δᵢ = d̄ᵢ - φᵢ ∑ⱼ d̄ⱼ` and `∑ δᵢ = 0`
  (`problem_2_2_b`, `problem_2_2_b_sum`); interpretation: the budget share of good `i` falls with
  income exactly when `δᵢ > 0` (a necessity) (`problem_2_2_b_share`).
* (c): with total demand `D j = δ L j + φ E j`, the HOV equation becomes
  `A T i = V i - s i V w - A δ (L i - s i L w)` with `s i = E i / E w` the expenditure share
  (`problem_2_2_c`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- Feenstra, Problem 2.2(a), p. 62: the linear expenditure system demand
`dᵢ = d̄ᵢ + φᵢ (I - p·d̄)/pᵢ`. -/
noncomputable def problemLESDemand {γ : Type*} [Fintype γ] (p dbar φ : γ → ℝ) (I : ℝ) :
    γ → ℝ :=
  fun i => dbar i + φ i * (I - p ⬝ᵥ dbar) / p i

/-- Feenstra, Problem 2.2(a), p. 62: the LES demand spends the whole income, `p·d = I`. -/
theorem problem_2_2_a_budget {γ : Type*} [Fintype γ] (p dbar φ : γ → ℝ) (I : ℝ)
    (hp : ∀ i, 0 < p i) (hφ : ∑ i, φ i = 1) :
    p ⬝ᵥ problemLESDemand p dbar φ I = I := by
  have h : ∀ i, p i * problemLESDemand p dbar φ I i = p i * dbar i + φ i * (I - p ⬝ᵥ dbar) := by
    intro i
    rw [problemLESDemand, mul_add, mul_div_cancel₀ _ (hp i).ne']
  rw [dotProduct, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.sum_mul,
    hφ, one_mul, dotProduct]
  ring

/-- Feenstra, **Problem 2.2(a)**, p. 62: with positive prices, weights `φᵢ > 0` summing to one
and income above the cost of minimum consumption, the LES demand maximises the Stone–Geary
utility `∏ᵢ (dᵢ - d̄ᵢ)^φᵢ` over all bundles `d ≥ d̄` with `p·d ≤ I`. -/
theorem problem_2_2_a {γ : Type*} [Fintype γ] (p dbar φ : γ → ℝ) (I : ℝ) (hp : ∀ i, 0 < p i)
    (hφpos : ∀ i, 0 < φ i) (hφ : ∑ i, φ i = 1) (hI : p ⬝ᵥ dbar < I) (d : γ → ℝ)
    (hd : ∀ i, dbar i ≤ d i) (hbudget : p ⬝ᵥ d ≤ I) :
    ∏ i, (d i - dbar i) ^ φ i ≤ ∏ i, (problemLESDemand p dbar φ I i - dbar i) ^ φ i := by
  set m := I - p ⬝ᵥ dbar with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  -- rewrite both sides as `∏ (φᵢ/pᵢ)^φᵢ · ∏ xᵢ^φᵢ` with `xᵢ = pᵢ (dᵢ - d̄ᵢ)/φᵢ`
  have hsplit : ∀ e : γ → ℝ, (∀ i, 0 ≤ e i) →
      ∏ i, e i ^ φ i = (∏ i, (φ i / p i) ^ φ i) * ∏ i, (p i * e i / φ i) ^ φ i := by
    intro e he
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.mul_rpow (div_pos (hφpos i) (hp i)).le
      (div_nonneg (mul_nonneg (hp i).le (he i)) (hφpos i).le)]
    congr 1
    have := (hp i).ne'
    have := (hφpos i).ne'
    field_simp
  have hstar : ∀ i, problemLESDemand p dbar φ I i - dbar i = φ i * m / p i := by
    intro i
    rw [problemLESDemand, hm]
    ring
  have hxstar : ∀ i, p i * (problemLESDemand p dbar φ I i - dbar i) / φ i = m := by
    intro i
    rw [hstar i]
    have := (hp i).ne'
    have := (hφpos i).ne'
    field_simp
  have hC : 0 ≤ ∏ i, (φ i / p i) ^ φ i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (div_pos (hφpos i) (hp i)).le _
  have hL := hsplit (fun i => d i - dbar i) (fun i => sub_nonneg.2 (hd i))
  have hR := hsplit (fun i => problemLESDemand p dbar φ I i - dbar i)
    (fun i => by rw [hstar i]; exact (div_pos (mul_pos (hφpos i) hm0) (hp i)).le)
  beta_reduce at hL hR
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_ hC
  simp only [hxstar]
  rw [← Real.rpow_sum_of_pos hm0, hφ, Real.rpow_one]
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ φ
    (fun i => p i * (d i - dbar i) / φ i) (fun i _ => (hφpos i).le) hφ
    (fun i _ => div_nonneg (mul_nonneg (hp i).le (sub_nonneg.2 (hd i))) (hφpos i).le)
  have hsum : ∑ i, φ i * (p i * (d i - dbar i) / φ i) = p ⬝ᵥ d - p ⬝ᵥ dbar := by
    rw [← dotProduct_sub, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hφpos i).ne'
    field_simp
    rfl
  rw [hsum] at hamgm
  linarith

/-- Feenstra, **Problem 2.2(b)**, p. 62: at unit prices the LES demand is `dᵢ = δᵢ + φᵢ I` with
`δᵢ = d̄ᵢ - φᵢ ∑ⱼ d̄ⱼ`. -/
theorem problem_2_2_b {γ : Type*} [Fintype γ] (dbar φ : γ → ℝ) (I : ℝ) (i : γ) :
    problemLESDemand (fun _ => 1) dbar φ I i = (dbar i - φ i * ∑ j, dbar j) + φ i * I := by
  simp [problemLESDemand, dotProduct]
  ring

/-- Feenstra, Problem 2.2(b), p. 62: the coefficients `δᵢ = d̄ᵢ - φᵢ ∑ⱼ d̄ⱼ` sum to zero (they
are minimum consumptions measured relative to their mean). -/
theorem problem_2_2_b_sum {γ : Type*} [Fintype γ] (dbar φ : γ → ℝ) (hφ : ∑ i, φ i = 1) :
    ∑ i, (dbar i - φ i * ∑ j, dbar j) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hφ, one_mul, sub_self]

/-- Feenstra, Problem 2.2(b), p. 62, interpretation: with `dᵢ = δᵢ + φᵢ I` the budget share
`dᵢ / I = δᵢ / I + φᵢ` falls as income rises (`I < I'`) exactly when `δᵢ > 0`: goods with
positive `δᵢ` are necessities (Engel's law), goods with negative `δᵢ` luxuries. -/
theorem problem_2_2_b_share {δ φ I I' : ℝ} (hI : 0 < I) (hII' : I < I') :
    (δ + φ * I') / I' < (δ + φ * I) / I ↔ 0 < δ := by
  have hI' : 0 < I' := hI.trans hII'
  rw [div_lt_div_iff₀ hI' hI]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Feenstra, **Problem 2.2(c)**, p. 62: with total demand `D j = δ L j + φ E j` (`L j` the
population, `E j` total expenditure), full employment, world demand equal to world output and
`s i = E i / E w`, the HOV equation becomes `A T i = V i - s i V w - A δ (L i - s i L w)`: the
per-capita-income correction adds the factor content of the minimum-consumption terms. -/
theorem problem_2_2_c {ι γ κ : Type*} [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (δ φ : γ → ℝ) (L E : ι → ℝ)
    (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ j, D j = L j • δ + E j • φ)
    (hDw : ∑ j, D j = ∑ j, Y j) (hE : ∑ j, E j ≠ 0) (i : ι) :
    A *ᵥ (Y i - D i) = V i - (E i / ∑ j, E j) • ∑ j, V j -
      (L i - (E i / ∑ j, E j) * ∑ j, L j) • (A *ᵥ δ) := by
  set s := E i / ∑ j, E j with hs
  have hsum : ∑ j, D j = (∑ j, L j) • δ + (∑ j, E j) • φ := by
    rw [Finset.sum_congr rfl fun j _ => hD j, Finset.sum_add_distrib, Finset.sum_smul,
      Finset.sum_smul]
  have hEi : E i = s * ∑ j, E j := by rw [hs, div_mul_cancel₀ _ hE]
  have hDi : D i = s • ∑ j, Y j + (L i - s * ∑ j, L j) • δ := by
    rw [← hDw, hsum, hD i, hEi, smul_add, smul_smul, smul_smul, sub_smul, mul_comm s]
    abel
  rw [mulVec_sub, hfull, hDi, mulVec_add, mulVec_smul, mulVec_smul, mulVec_sum]
  simp only [hfull]
  abel

end Feenstra.HeckscherOhlin

set_option linter.style.longLine false
#print axioms Feenstra.HeckscherOhlin.hoRelDemand
#print axioms Feenstra.HeckscherOhlin.hoConsumption2
#print axioms Feenstra.HeckscherOhlin.hoConsumption1
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand
#print axioms Feenstra.HeckscherOhlin.hoDemand_denom_pos
#print axioms Feenstra.HeckscherOhlin.hoConsumption_budget
#print axioms Feenstra.HeckscherOhlin.hoConsumption_unique
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand_eq
#print axioms Feenstra.HeckscherOhlin.ho_footnote_3
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand_pos_iff
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand_neg_iff
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand_eq_zero_iff
#print axioms Feenstra.HeckscherOhlin.hoCobbDouglas
#print axioms Feenstra.HeckscherOhlin.hoCobbDouglas_relDemand
#print axioms Feenstra.HeckscherOhlin.hoCobbDouglas_consumption
#print axioms Feenstra.HeckscherOhlin.hoPrice
#print axioms Feenstra.HeckscherOhlin.hoDet
#print axioms Feenstra.HeckscherOhlin.hoOutput
#print axioms Feenstra.HeckscherOhlin.hoIsDiversified
#print axioms Feenstra.HeckscherOhlin.hoModelExcessDemand
#print axioms Feenstra.HeckscherOhlin.hoModelConsumption
#print axioms Feenstra.HeckscherOhlin.hoIsAutarky
#print axioms Feenstra.HeckscherOhlin.hoIsFreeTrade
#print axioms Feenstra.HeckscherOhlin.hoLabourAbundant
#print axioms Feenstra.HeckscherOhlin.hoDet_pos
#print axioms Feenstra.HeckscherOhlin.hoUnitCost_pos
#print axioms Feenstra.HeckscherOhlin.hoPrice_pos
#print axioms Feenstra.HeckscherOhlin.hoPrice_strictMonoOn
#print axioms Feenstra.HeckscherOhlin.hoOutput_sum
#print axioms Feenstra.HeckscherOhlin.hoOutput_isFactorEqm
#print axioms Feenstra.HeckscherOhlin.hoOutput_eq_of_isFactorEqm
#print axioms Feenstra.HeckscherOhlin.hoOutput_smul
#print axioms Feenstra.HeckscherOhlin.hoModelExcessDemand_smul
#print axioms Feenstra.HeckscherOhlin.hoEndowment_pos
#print axioms Feenstra.HeckscherOhlin.hoDet_continuousOn
#print axioms Feenstra.HeckscherOhlin.hoOutput_continuousOn
#print axioms Feenstra.HeckscherOhlin.hoPrice_continuousOn
#print axioms Feenstra.HeckscherOhlin.hoModelExcessDemand_continuousOn
#print axioms Feenstra.HeckscherOhlin.hoRevealed
#print axioms Feenstra.HeckscherOhlin.hoOutput_mono
#print axioms Feenstra.HeckscherOhlin.hoOutput_zero_pos_of_le
#print axioms Feenstra.HeckscherOhlin.hoOutput_one_pos_of_le
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand_pos_of_lt_autarky
#print axioms Feenstra.HeckscherOhlin.hoExcessDemand_neg_of_autarky_lt
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_autarky_unique
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_foreign_excessDemand_pos
#print axioms Feenstra.HeckscherOhlin.ho_footnote_2
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_autarkyPrice_lt
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_home_excessDemand_neg
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_freeTrade_exists
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_tradeTriangles
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_freeTrade_unique
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_stolperSamuelson
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_autarky_realReturns
#print axioms Feenstra.HeckscherOhlin.hoOutput_leontief
#print axioms Feenstra.HeckscherOhlin.hoPrice_leontief
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_instance
#print axioms Feenstra.HeckscherOhlin.heckscherOhlin_instance_tradePattern
#print axioms Feenstra.HeckscherOhlin.hovTotalRequirements
#print axioms Feenstra.HeckscherOhlin.hov_footnote_4
#print axioms Feenstra.HeckscherOhlin.hov_footnote_4_recursion
#print axioms Feenstra.HeckscherOhlin.hov_consumption_proportional
#print axioms Feenstra.HeckscherOhlin.hov_equation_2_1
#print axioms Feenstra.HeckscherOhlin.equation_2_2a
#print axioms Feenstra.HeckscherOhlin.equation_2_2b
#print axioms Feenstra.HeckscherOhlin.hovAbundant
#print axioms Feenstra.HeckscherOhlin.hov_abundant_iff_export
#print axioms Feenstra.HeckscherOhlin.hov_scarce_iff_import
#print axioms Feenstra.HeckscherOhlin.hov_footnote_5
#print axioms Feenstra.HeckscherOhlin.hov_footnote_6
#print axioms Feenstra.HeckscherOhlin.hov_footnote_13
#print axioms Feenstra.HeckscherOhlin.hov_world_factor_content
#print axioms Feenstra.HeckscherOhlin.hov_world_factor_content_trade
#print axioms Feenstra.HeckscherOhlin.leamerCapitalAbundant
#print axioms Feenstra.HeckscherOhlin.leamer_consumption_ratio
#print axioms Feenstra.HeckscherOhlin.leamer1980_equation_2_3
#print axioms Feenstra.HeckscherOhlin.leamer1980_robust_imbalance
#print axioms Feenstra.HeckscherOhlin.leamer1980_hov
#print axioms Feenstra.HeckscherOhlin.leamer_diagram_of_share
#print axioms Feenstra.HeckscherOhlin.leamer_diagram_balanced
#print axioms Feenstra.HeckscherOhlin.leamer_balanced_slope
#print axioms Feenstra.HeckscherOhlin.leamer_diagram_printed_false
#print axioms Feenstra.HeckscherOhlin.leamer_both_exported
#print axioms Feenstra.HeckscherOhlin.brecherChoudhri_footnote_7
#print axioms Feenstra.HeckscherOhlin.partialTests_inv_mulVec_of_mulVec
#print axioms Feenstra.HeckscherOhlin.equation_2_4
#print axioms Feenstra.HeckscherOhlin.equation_2_4_hov
#print axioms Feenstra.HeckscherOhlin.partialTests_gram_posDef
#print axioms Feenstra.HeckscherOhlin.partialTests_gram_inv_posDef
#print axioms Feenstra.HeckscherOhlin.partialTests_gram_isUnit_det
#print axioms Feenstra.HeckscherOhlin.partialTestsOLS
#print axioms Feenstra.HeckscherOhlin.partialTests_ols_normal
#print axioms Feenstra.HeckscherOhlin.partialTests_ols_min
#print axioms Feenstra.HeckscherOhlin.equation_2_5
#print axioms Feenstra.HeckscherOhlin.partialTestsExampleA
#print axioms Feenstra.HeckscherOhlin.partialTests_sign_reversal
#print axioms Feenstra.HeckscherOhlin.equation_2_6
#print axioms Feenstra.HeckscherOhlin.partialTests_rybczynski_effect
#print axioms Feenstra.HeckscherOhlin.hovSignTest
#print axioms Feenstra.HeckscherOhlin.hovRankTest
#print axioms Feenstra.HeckscherOhlin.hovSignTest_of_hov
#print axioms Feenstra.HeckscherOhlin.hovRankTest_of_hov
#print axioms Feenstra.HeckscherOhlin.treflerEquation_2_7
#print axioms Feenstra.HeckscherOhlin.trefler1993a
#print axioms Feenstra.HeckscherOhlin.trefler1993a_all_factors
#print axioms Feenstra.HeckscherOhlin.trefler1993a_reduced_mulVec
#print axioms Feenstra.HeckscherOhlin.trefler1993a_det
#print axioms Feenstra.HeckscherOhlin.trefler1993a_reduced_det
#print axioms Feenstra.HeckscherOhlin.trefler1993a_reduced_isUnit
#print axioms Feenstra.HeckscherOhlin.trefler1993a_not_unique_zero_endowment
#print axioms Feenstra.HeckscherOhlin.trefler1993a_not_unique_zero_share
#print axioms Feenstra.HeckscherOhlin.trefler1993a_negative_productivity
#print axioms Feenstra.HeckscherOhlin.problem_2_1
#print axioms Feenstra.HeckscherOhlin.problem_2_1_ratio
#print axioms Feenstra.HeckscherOhlin.problem_2_1_gabaix
#print axioms Feenstra.HeckscherOhlin.equation_2_8
#print axioms Feenstra.HeckscherOhlin.equation_2_9
#print axioms Feenstra.HeckscherOhlin.equation_2_10
#print axioms Feenstra.HeckscherOhlin.equation_2_11_prime
#print axioms Feenstra.HeckscherOhlin.equation_2_12
#print axioms Feenstra.HeckscherOhlin.trefler1998_equation_2_13
#print axioms Feenstra.HeckscherOhlin.trefler1998_net_exports
#print axioms Feenstra.HeckscherOhlin.equation_2_14
#print axioms Feenstra.HeckscherOhlin.deardorff_equation_2_15
#print axioms Feenstra.HeckscherOhlin.deardorff_equation_2_15_model
#print axioms Feenstra.HeckscherOhlin.deardorff_instance
#print axioms Feenstra.HeckscherOhlin.deardorff_two_goods
#print axioms Feenstra.HeckscherOhlin.helpman_superadditive
#print axioms Feenstra.HeckscherOhlin.helpman_zero_profit
#print axioms Feenstra.HeckscherOhlin.helpmanExports
#print axioms Feenstra.HeckscherOhlin.helpmanFactorContent
#print axioms Feenstra.HeckscherOhlin.helpman_value_exports
#print axioms Feenstra.HeckscherOhlin.equation_2_16
#print axioms Feenstra.HeckscherOhlin.equation_2_17
#print axioms Feenstra.HeckscherOhlin.equation_2_18
#print axioms Feenstra.HeckscherOhlin.helpman1984a_equation_2_19
#print axioms Feenstra.HeckscherOhlin.equation_2_16_gdp
#print axioms Feenstra.HeckscherOhlin.equation_2_17_gdp
#print axioms Feenstra.HeckscherOhlin.helpmanExampleTech
#print axioms Feenstra.HeckscherOhlin.helpman_instance
#print axioms Feenstra.HeckscherOhlin.problemLESDemand
#print axioms Feenstra.HeckscherOhlin.problem_2_2_a_budget
#print axioms Feenstra.HeckscherOhlin.problem_2_2_a
#print axioms Feenstra.HeckscherOhlin.problem_2_2_b
#print axioms Feenstra.HeckscherOhlin.problem_2_2_b_sum
#print axioms Feenstra.HeckscherOhlin.problem_2_2_b_share
#print axioms Feenstra.HeckscherOhlin.problem_2_2_c
