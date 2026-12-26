import MWGGeneralEquilibriumExamples.TwoByTwo
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.MinMax
import RealExchangeRate.CESIndex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The two-by-two model: basic definitions (Feenstra, Ch. 1, pp. 4–9)

Shared definitions for the two-good, two-factor model of Feenstra's Chapter 1. The technology is
the 2 × 2 model of `MWG.GeneralEquilibriumExamples.TwoByTwo` (production functions `fᵢ` on `ℝ²₊`
and cost-minimising unit input vectors `aᵢ(w)`), with the conventions

* goods: index `0` is Feenstra's good 1, index `1` his good 2;
* factors: index `0` is labour `L` (price `w`), index `1` is capital `K` (price `r`), so a factor
  price vector is `![w, r]` and an endowment is `![L, K]`.

Definitions:

* `twoSectorPPS f L K`: the production possibilities set allowed by the resource constraints
  (1.1), p. 5 (the set of MWG's Exercise 15.D.2);
* `twoSectorPPF S y₁`: the frontier `y₂ = h(y₁, L, K)`, p. 5, the largest `y₂` with `(y₁, y₂) ∈ S`;
* `twoSectorGDP S p`: the GDP function (1.2), p. 6, `G = sup {p·y : y ∈ S}`;
* `twoSectorMinUnitCost f w r`: the unit-cost function (1.5), p. 8, as a minimum;
* `twoSectorUnitCost M i w r`, `twoSectorLabourReq`, `twoSectorCapitalReq`: `cᵢ(w, r)`, `a_iL` and
  `a_iK` of the 2 × 2 model;
* `twoSectorZeroProfit` (1.7) and `twoSectorFullEmployment` (1.8), p. 9.

Lemma: `twoSectorUnitCost_eq` (`cᵢ = w a_iL + r a_iK`, p. 8).
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice

/-- Feenstra, resource constraints (1.1), p. 5: the production possibilities set of an economy with
production functions `f₁, f₂` and endowments `(L, K)`: outputs `y ≥ 0` producible from inputs
`vᵢ ≥ 0` with `L₁ + L₂ ≤ L`, `K₁ + K₂ ≤ K` and `yᵢ ≤ fᵢ(vᵢ)`. -/
def twoSectorPPS (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (L K : ℝ) : Set (Fin 2 → ℝ) :=
  productionPossibilitySet f ![L, K]

/-- Feenstra, p. 5: the production possibility frontier `y₂ = h(y₁, L, K)`, the largest output of
good 2 compatible with output `y₁` of good 1 in the production possibilities set `S`. -/
noncomputable def twoSectorPPF (S : Set (Fin 2 → ℝ)) (y₁ : ℝ) : ℝ :=
  sSup {y₂ | ![y₁, y₂] ∈ S}

/-- Feenstra, GDP function (1.2), p. 6: `G(p) = max {p₁y₁ + p₂y₂ : y ∈ S}` (as a supremum). For
the two-by-two economy `S = twoSectorPPS f L K` and this is `G(p₁, p₂, L, K)`. -/
noncomputable def twoSectorGDP (S : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) : ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' S)

/-- Feenstra, unit-cost function (1.5), p. 8: `cᵢ(w, r) = min {wLᵢ + rKᵢ : Lᵢ, Kᵢ ≥ 0,
fᵢ(Lᵢ, Kᵢ) ≥ 1}` (as an infimum). -/
noncomputable def twoSectorMinUnitCost (f : (Fin 2 → ℝ) → ℝ) (w r : ℝ) : ℝ :=
  sInf ((fun v : Fin 2 → ℝ => w * v 0 + r * v 1) '' {v | (∀ l, 0 ≤ v l) ∧ 1 ≤ f v})

/-- Feenstra, p. 8: the unit cost `cᵢ(w, r)` of the two-by-two model `M` (good `i`, wage `w`,
rental `r`). -/
def twoSectorUnitCost (M : TwoByTwo) (i : Fin 2) (w r : ℝ) : ℝ := M.c i ![w, r]

/-- Feenstra, p. 8: `a_iL(w, r)`, the labour used per unit of good `i`. -/
def twoSectorLabourReq (M : TwoByTwo) (i : Fin 2) (w r : ℝ) : ℝ := M.a i ![w, r] 0

/-- Feenstra, p. 8: `a_iK(w, r)`, the capital used per unit of good `i`. -/
def twoSectorCapitalReq (M : TwoByTwo) (i : Fin 2) (w r : ℝ) : ℝ := M.a i ![w, r] 1

/-- Feenstra, zero-profit conditions (1.7), p. 9: `pᵢ = cᵢ(w, r)` for both goods. -/
def twoSectorZeroProfit (M : TwoByTwo) (p : Fin 2 → ℝ) (w r : ℝ) : Prop :=
  ∀ i, p i = twoSectorUnitCost M i w r

/-- Feenstra, full-employment conditions (1.8), p. 9: `a₁L y₁ + a₂L y₂ = L` and
`a₁K y₁ + a₂K y₂ = K`. -/
def twoSectorFullEmployment (M : TwoByTwo) (w r : ℝ) (y : Fin 2 → ℝ) (L K : ℝ) : Prop :=
  twoSectorLabourReq M 0 w r * y 0 + twoSectorLabourReq M 1 w r * y 1 = L ∧
    twoSectorCapitalReq M 0 w r * y 0 + twoSectorCapitalReq M 1 w r * y 1 = K

/-- Feenstra, p. 8: `cᵢ(w, r) = w a_iL + r a_iK`. -/
theorem twoSectorUnitCost_eq (M : TwoByTwo) (i : Fin 2) (w r : ℝ) :
    twoSectorUnitCost M i w r = w * twoSectorLabourReq M i w r + r * twoSectorCapitalReq M i w r :=
  by rw [twoSectorUnitCost, TwoByTwo.c, TwoByTwo.dot_two]; rfl

/-- `![w, r]` is strictly positive when `w, r > 0`. -/
theorem twoSector_factorPrices_pos {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    StrictlyPositive ![w, r] := fun l => by
  fin_cases l
  · exact hw
  · exact hr

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Ricardian model (Feenstra, Ch. 1, pp. 1–4)

One factor (labour), two goods, two countries. At home good `i` needs `aᵢ` units of labour per unit
and the labour force is `L`; abroad the data are `aᵢ*` and `L*` (written `a₁'`, `a₂'`, `L'`). Good 2
is the numeraire and `p = p₁/p₂`. Outputs are pairs `(y₁, y₂) : ℝ × ℝ`.

* `ricardoPPS`, `ricardoSupply`: the (linear) production possibility set and the competitive
  (GDP-maximising) outputs at relative price `p`; `ricardoWage`: the wage `max (p/a₁) (1/a₂)`.
* Specialisation (p. 2): `ricardo_supply_of_lt` (`p < a₁/a₂`: only good 2),
  `ricardo_supply_of_gt` (`p > a₁/a₂`: only good 1), `ricardo_supply_of_eq`, and
  `ricardo_bothProduced_iff` (both goods are produced iff `p = a₁/a₂`), with the wage form
  `ricardo_wageEqual_iff` (`p₁/a₁ = p₂/a₂`).
* The "stair-step" world relative supply (p. 3, Figure 1.2), `ricardoWorldRelSupply`:
  `ricardo_relSupply_of_lt_autarky` (`{0}`), `ricardo_relSupply_at_autarky`
  (`[0, (L/a₁)/(L*/a₂*)]`),
  `ricardo_relSupply_between` (`{(L/a₁)/(L*/a₂*)}`), `ricardo_relSupply_at_autarky_foreign`
  (`[(L/a₁)/(L*/a₂*), ∞)`), `ricardo_relSupply_of_gt_autarky` (empty: no good 2 is supplied).
* Trade (pp. 3–4): `ricardo_tradeEqm_price_mem` (a free-trade price lies between the autarky
  prices), `ricardo_tradePattern` (trade follows comparative advantage), the instance
  `ricardo_tradeEqm_instance` with home absolutely less productive in both goods, and footnote 2
  (`footnote_2`: home's wage is lower when `a₁ > a₁*`).
* Gains from trade (p. 4): `ricardo_pps_subset_tradeBudget`, `ricardo_gainsFromTrade` (a
  consumption point above the PPF when `p ≠ pᵃ`); footnote 1: `footnote_1` (a large home country
  trades at its autarky price) and `footnote_1_noGain` (at `p = pᵃ` the trade budget set is the
  PPS).
-/

namespace Feenstra.TwoSectorModels

/-- Feenstra, p. 2: the Ricardian production possibility set `{y ≥ 0 : a₁y₁ + a₂y₂ ≤ L}`. -/
def ricardoPPS (a₁ a₂ L : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ a₁ * y.1 + a₂ * y.2 ≤ L}

/-- Feenstra, p. 2: competitive outputs at the relative price `p` of good 1 (good 2 the
numeraire): points of the PPS maximising the value of output `p y₁ + y₂`. -/
def ricardoSupply (a₁ a₂ L p : ℝ) : Set (ℝ × ℝ) :=
  {y | y ∈ ricardoPPS a₁ a₂ L ∧ ∀ y' ∈ ricardoPPS a₁ a₂ L, p * y'.1 + y'.2 ≤ p * y.1 + y.2}

/-- Feenstra, p. 2 and footnote 2: the competitive wage, the larger of the values of the marginal
product of labour in the two industries, `p/a₁` and `1/a₂`. -/
noncomputable def ricardoWage (a₁ a₂ p : ℝ) : ℝ := max (p / a₁) (1 / a₂)

/-- Feenstra, p. 2: if `p < a₁/a₂` the economy specialises in good 2, producing `(0, L/a₂)`. -/
theorem ricardo_supply_of_lt {a₁ a₂ L p : ℝ} (ha₂ : 0 < a₂) (hL : 0 ≤ L)
    (hp : p < a₁ / a₂) : ricardoSupply a₁ a₂ L p = {(0, L / a₂)} := by
  rw [lt_div_iff₀ ha₂] at hp
  have hc : a₂ * (L / a₂) = L := mul_div_cancel₀ L ha₂.ne'
  ext ⟨y₁, y₂⟩
  simp only [ricardoSupply, ricardoPPS, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
    Prod.forall]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hopt⟩
    have h4 := hopt 0 (L / a₂) ⟨le_rfl, div_nonneg hL ha₂.le, by rw [hc]; linarith⟩
    have h5 : L ≤ a₂ * (p * y₁ + y₂) := by
      have := mul_le_mul_of_nonneg_left h4 ha₂.le
      linarith
    have hy₁ : y₁ = 0 := by nlinarith
    refine ⟨hy₁, ?_⟩
    rw [eq_div_iff ha₂.ne']
    subst hy₁
    nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨le_rfl, div_nonneg hL ha₂.le, by rw [hc]; linarith⟩, fun z₁ z₂ hz => ?_⟩
    obtain ⟨hz1, hz2, hz3⟩ := hz
    rw [mul_zero, zero_add, le_div_iff₀ ha₂]
    nlinarith

/-- Feenstra, p. 2: if `p > a₁/a₂` the economy specialises in good 1, producing `(L/a₁, 0)`. -/
theorem ricardo_supply_of_gt {a₁ a₂ L p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 ≤ L)
    (hp : a₁ / a₂ < p) : ricardoSupply a₁ a₂ L p = {(L / a₁, 0)} := by
  rw [div_lt_iff₀ ha₂] at hp
  have hp0 : 0 < p := by nlinarith
  have hc : a₁ * (L / a₁) = L := mul_div_cancel₀ L ha₁.ne'
  ext ⟨y₁, y₂⟩
  simp only [ricardoSupply, ricardoPPS, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
    Prod.forall]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hopt⟩
    have h4 := hopt (L / a₁) 0 ⟨div_nonneg hL ha₁.le, le_rfl, by rw [hc]; linarith⟩
    have h5 : p * L ≤ a₁ * (p * y₁ + y₂) := by
      have := mul_le_mul_of_nonneg_left h4 ha₁.le
      have e : a₁ * (p * (L / a₁) + 0) = p * L := by rw [add_zero, mul_left_comm, hc]
      linarith
    have h6 : p * (a₁ * y₁ + a₂ * y₂) ≤ p * L := mul_le_mul_of_nonneg_left h3 hp0.le
    have hy₂ : y₂ = 0 := by nlinarith
    refine ⟨?_, hy₂⟩
    rw [eq_div_iff ha₁.ne']
    subst hy₂
    nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨div_nonneg hL ha₁.le, le_rfl, by rw [hc]; linarith⟩, fun z₁ z₂ hz => ?_⟩
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have e : p * (L / a₁) + 0 = p * L / a₁ := by ring
    rw [e, le_div_iff₀ ha₁]
    have h6 : p * (a₁ * z₁ + a₂ * z₂) ≤ p * L := mul_le_mul_of_nonneg_left hz3 hp0.le
    nlinarith

/-- Feenstra, p. 2: at `p = a₁/a₂` the competitive outputs are all the points on the PPF. -/
theorem ricardo_supply_of_eq {a₁ a₂ L p : ℝ} (ha₂ : 0 < a₂) (hL : 0 ≤ L) (hp : p = a₁ / a₂) :
    ricardoSupply a₁ a₂ L p = {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ a₁ * y.1 + a₂ * y.2 = L} := by
  have hpa : a₂ * p = a₁ := by rw [hp]; field_simp
  have hc : a₂ * (L / a₂) = L := mul_div_cancel₀ L ha₂.ne'
  ext ⟨y₁, y₂⟩
  simp only [ricardoSupply, ricardoPPS, Set.mem_ofPred_eq, Prod.forall]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hopt⟩
    have h4 := hopt 0 (L / a₂) ⟨le_rfl, div_nonneg hL ha₂.le, by rw [hc]; linarith⟩
    have h5 := mul_le_mul_of_nonneg_left h4 ha₂.le
    refine ⟨h1, h2, le_antisymm h3 ?_⟩
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, h3.le⟩, fun z₁ z₂ hz => ?_⟩
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have : a₂ * (p * z₁ + z₂) ≤ a₂ * (p * y₁ + y₂) := by nlinarith
    exact le_of_mul_le_mul_left this ha₂

/-- Feenstra, p. 2: both goods are produced at home (by a competitive economy) if and only if the
relative price equals the relative labour requirement, `p = a₁/a₂`. -/
theorem ricardo_bothProduced_iff {a₁ a₂ L p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 < L) :
    (∃ y ∈ ricardoSupply a₁ a₂ L p, 0 < y.1 ∧ 0 < y.2) ↔ p = a₁ / a₂ := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    rcases lt_trichotomy p (a₁ / a₂) with h | h | h
    · rw [ricardo_supply_of_lt ha₂ hL.le h] at hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy] at h1
      exact absurd h1 (lt_irrefl 0)
    · exact h
    · rw [ricardo_supply_of_gt ha₁ ha₂ hL.le h] at hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy] at h2
      exact absurd h2 (lt_irrefl 0)
  · intro hp
    refine ⟨(L / (2 * a₁), L / (2 * a₂)), ?_, by positivity, by positivity⟩
    rw [ricardo_supply_of_eq ha₂ hL.le hp]
    refine ⟨by positivity, by positivity, ?_⟩
    simp only
    field_simp
    ring

/-- Feenstra, p. 2: the wages `p₁/a₁` and `p₂/a₂` paid in the two industries are equal if and only
if `p = p₁/p₂ = a₁/a₂`. -/
theorem ricardo_wageEqual_iff {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hp₂ : 0 < p₂) :
    p₁ / a₁ = p₂ / a₂ ↔ p₁ / p₂ = a₁ / a₂ := by
  rw [div_eq_div_iff ha₁.ne' ha₂.ne', div_eq_div_iff hp₂.ne' ha₂.ne']
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 3, Figure 1.2: the world relative supply `(y₁ + y₁*)/(y₂ + y₂*)` at the relative
price `p`, over all competitive outputs of the two countries with some good 2 produced. -/
def ricardoWorldRelSupply (a₁ a₂ L a₁' a₂' L' p : ℝ) : Set ℝ :=
  {s | ∃ y ∈ ricardoSupply a₁ a₂ L p, ∃ y' ∈ ricardoSupply a₁' a₂' L' p,
    0 < y.2 + y'.2 ∧ s = (y.1 + y'.1) / (y.2 + y'.2)}

/-- Feenstra, p. 3: below both autarky prices both countries specialise in good 2 and world
relative supply is `0`. -/
theorem ricardo_relSupply_of_lt_autarky {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : p < a₁ / a₂)
    (hp' : p < a₁' / a₂') : ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = {0} := by
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_lt ha₂ hL.le hp,
    ricardo_supply_of_lt ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, rfl⟩
    simp
  · rintro rfl
    exact ⟨by positivity, by simp⟩

/-- Feenstra, p. 3: between the autarky prices `pᵃ < p < pᵃ*` home specialises in good 1 and
foreign in good 2, so world relative supply is `(L/a₁)/(L*/a₂*)`. -/
theorem ricardo_relSupply_between {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : a₁ / a₂ < p)
    (hp' : p < a₁' / a₂') :
    ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = {(L / a₁) / (L' / a₂')} := by
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_gt ha₁ ha₂ hL.le hp,
    ricardo_supply_of_lt ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, rfl⟩
    simp
  · rintro rfl
    exact ⟨by positivity, by simp⟩

/-- Feenstra, p. 3: above both autarky prices both countries specialise in good 1; no good 2 is
supplied, so there is no (finite) world relative supply. -/
theorem ricardo_relSupply_of_gt_autarky {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : a₁ / a₂ < p)
    (hp' : a₁' / a₂' < p) : ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = ∅ := by
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_gt ha₁ ha₂ hL.le hp,
    ricardo_supply_of_gt ha₁' ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  simp at h

/-- Feenstra, p. 3, the first flat segment of Figure 1.2: at home's autarky price `p = pᵃ < pᵃ*`,
world relative supply takes every value in `[0, (L/a₁)/(L*/a₂*)]`. -/
theorem ricardo_relSupply_at_autarky {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : p = a₁ / a₂)
    (hp' : p < a₁' / a₂') :
    ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = Set.Icc 0 ((L / a₁) / (L' / a₂')) := by
  have hC : 0 < L' / a₂' := by positivity
  have hA : 0 < L / a₁ := by positivity
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_eq ha₂ hL.le hp,
    ricardo_supply_of_lt ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, hpos, rfl⟩
    simp only [add_zero] at hpos ⊢
    refine ⟨div_nonneg h1 hpos.le, ?_⟩
    rw [div_le_div_iff₀ hpos hC]
    have hy1 : y.1 ≤ L / a₁ := by rw [le_div_iff₀ ha₁]; nlinarith
    nlinarith
  · rintro ⟨hs0, hs1⟩
    set A := L / a₁ with hAdef
    set C := L' / a₂' with hCdef
    set B := L / a₂ with hBdef
    have hB : 0 < B := by positivity
    have hsC : s * C ≤ A := by rwa [le_div_iff₀ hC] at hs1
    -- `t ∈ [0, 1]` with `t A / ((1 - t) B + C) = s`
    set t := s * (B + C) / (A + s * B) with ht
    have hden : 0 < A + s * B := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; nlinarith
    refine ⟨(t * A, (1 - t) * B), ⟨by positivity, by nlinarith, ?_⟩, ?_, ?_⟩
    · simp only [hAdef, hBdef]
      field_simp
      ring
    · simp only
      nlinarith
    · simp only [add_zero]
      have hpos : 0 < (1 - t) * B + C := by nlinarith
      rw [eq_div_iff hpos.ne', ht]
      field_simp
      ring

/-- Feenstra, p. 3, the second flat segment of Figure 1.2: at foreign's autarky price
`p = pᵃ* > pᵃ`, world relative supply takes every value in `[(L/a₁)/(L*/a₂*), ∞)`. -/
theorem ricardo_relSupply_at_autarky_foreign {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L')
    (hp : a₁ / a₂ < p) (hp' : p = a₁' / a₂') :
    ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = Set.Ici ((L / a₁) / (L' / a₂')) := by
  have hC : 0 < L' / a₂' := by positivity
  have hA : 0 < L / a₁ := by positivity
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_gt ha₁ ha₂ hL.le hp,
    ricardo_supply_of_eq ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, hpos, rfl⟩
    simp only [zero_add] at hpos ⊢
    rw [div_le_div_iff₀ hC hpos]
    have hy2 : y.2 ≤ L' / a₂' := by rw [le_div_iff₀ ha₂']; nlinarith
    nlinarith
  · intro hs
    set A := L / a₁ with hAdef
    set C := L' / a₂' with hCdef
    have hsC : A ≤ s * C := by rwa [div_le_iff₀ hC] at hs
    have hs0 : 0 < s := lt_of_lt_of_le (div_pos hA hC) hs
    -- foreign output of good 2 `u` with `(A + (L' - a₂' u)/a₁')/u = s`
    set u := (A + L' / a₁') / (s + a₂' / a₁') with hu
    have hden : 0 < s + a₂' / a₁' := by positivity
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ C := by
      rw [hu, div_le_iff₀ hden, hCdef]
      have e : L' / a₂' * (s + a₂' / a₁') = s * (L' / a₂') + L' / a₁' := by
        field_simp
      rw [e]
      linarith
    have hv : 0 ≤ (L' - a₂' * u) / a₁' := by
      apply div_nonneg _ ha₁'.le
      have := mul_le_mul_of_nonneg_left hu1 ha₂'.le
      rw [hCdef, mul_div_cancel₀ L' ha₂'.ne'] at this
      linarith
    refine ⟨((L' - a₂' * u) / a₁', u), ⟨hv, hu0.le, ?_⟩, ?_, ?_⟩
    · simp only
      field_simp
      ring
    · simpa using hu0
    · simp only [zero_add]
      rw [eq_div_iff hu0.ne']
      have e : s * u = A + L' / a₁' - a₂' / a₁' * u := by
        rw [hu]
        field_simp
        ring
      rw [e]
      field_simp
      ring

/-- Feenstra, pp. 3–4: a free-trade equilibrium of the two-country Ricardian economy at the
relative price `p`: home outputs `y` and foreign outputs `y'` are competitive, consumption `d`,
`d'` is nonnegative and satisfies each country's budget constraint (balanced trade), and world
markets for both goods clear. -/
def ricardoIsTradeEqm (a₁ a₂ L a₁' a₂' L' p : ℝ) (y d y' d' : ℝ × ℝ) : Prop :=
  y ∈ ricardoSupply a₁ a₂ L p ∧ y' ∈ ricardoSupply a₁' a₂' L' p ∧
    0 ≤ d.1 ∧ 0 ≤ d.2 ∧ 0 ≤ d'.1 ∧ 0 ≤ d'.2 ∧
    p * d.1 + d.2 = p * y.1 + y.2 ∧ p * d'.1 + d'.2 = p * y'.1 + y'.2 ∧
    d.1 + d'.1 = y.1 + y'.1 ∧ d.2 + d'.2 = y.2 + y'.2

/-- Feenstra, p. 3: if the world consumes some of each good, a free-trade price lies between the
two autarky prices, `pᵃ ≤ p ≤ pᵃ*` (home has the comparative advantage in good 1). -/
theorem ricardo_tradeEqm_price_mem {a₁ a₂ L a₁' a₂' L' p : ℝ} {y d y' d' : ℝ × ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L')
    (hca : a₁ / a₂ < a₁' / a₂') (h : ricardoIsTradeEqm a₁ a₂ L a₁' a₂' L' p y d y' d')
    (hd₁ : 0 < d.1 + d'.1) (hd₂ : 0 < d.2 + d'.2) : a₁ / a₂ ≤ p ∧ p ≤ a₁' / a₂' := by
  obtain ⟨hy, hy', -, -, -, -, -, -, hc1, hc2⟩ := h
  constructor
  · by_contra hlt
    replace hlt := not_le.mp hlt
    rw [ricardo_supply_of_lt ha₂ hL.le hlt, Set.mem_singleton_iff] at hy
    rw [ricardo_supply_of_lt ha₂' hL'.le (hlt.trans hca), Set.mem_singleton_iff] at hy'
    rw [hy, hy'] at hc1
    simp only [add_zero] at hc1
    linarith
  · by_contra hlt
    replace hlt := not_le.mp hlt
    rw [ricardo_supply_of_gt ha₁ ha₂ hL.le (hca.trans hlt), Set.mem_singleton_iff] at hy
    rw [ricardo_supply_of_gt ha₁' ha₂' hL'.le hlt, Set.mem_singleton_iff] at hy'
    rw [hy, hy'] at hc2
    simp only [add_zero] at hc2
    linarith

/-- Feenstra, p. 4: trade follows comparative advantage. If the free-trade price lies above home's
autarky price (as it does when `pᵃ < p < pᵃ*`, `a₁/a₂ < a₁*/a₂*`), then in any free-trade
equilibrium in which home consumes some good 2, home exports good 1 (`d₁ < y₁`) and foreign
exports good 2 (`d₂* < y₂*`). -/
theorem ricardo_tradePattern {a₁ a₂ L a₁' a₂' L' p : ℝ} {y d y' d' : ℝ × ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 < L) (hp : a₁ / a₂ < p)
    (h : ricardoIsTradeEqm a₁ a₂ L a₁' a₂' L' p y d y' d')
    (hd : 0 < d.2) : d.1 < y.1 ∧ d'.2 < y'.2 := by
  obtain ⟨hy, -, -, -, -, -, hb, -, -, hc2⟩ := h
  have hp0 : 0 < p := lt_trans (div_pos ha₁ ha₂) hp
  rw [ricardo_supply_of_gt ha₁ ha₂ hL.le hp, Set.mem_singleton_iff] at hy
  subst hy
  simp only [add_zero] at hb hc2 ⊢
  refine ⟨?_, by linarith⟩
  by_contra hle
  replace hle := not_lt.mp hle
  have := mul_le_mul_of_nonneg_left hle hp0.le
  linarith

/-- Feenstra, p. 4: non-vacuity of `ricardo_tradePattern`, with home absolutely less productive in
both goods (`a₁ = 2 > a₁* = 1`, `a₂ = 4 > a₂* = 1`) but with the comparative advantage in good 1
(`1/2 < 1`): at `p = 3/4` home produces `(2, 0)`, foreign `(0, 1)`, and consumption `(1, 3/4)` and
`(1, 1/4)` is a free-trade equilibrium in which home exports good 1. -/
theorem ricardo_tradeEqm_instance :
    ricardoIsTradeEqm 2 4 4 1 1 1 (3 / 4) (2, 0) (1, 3 / 4) (0, 1) (1, 1 / 4) ∧
      (1 : ℝ) < 2 ∧ (1 / 4 : ℝ) < 1 := by
  refine ⟨⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · rw [ricardo_supply_of_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ricardo_supply_of_lt (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Feenstra, footnote 2, p. 4: when `pᵃ < p < pᵃ*`, home's wage is `w = p/a₁`, foreign's is
`w* = 1/a₂* > p/a₁*`, and if home is less productive in good 1 (`a₁ > a₁*`) then `w < w*`: wages
are set by absolute advantage. -/
theorem footnote_2 {a₁ a₂ a₁' a₂' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁' : 0 < a₁')
    (ha₂' : 0 < a₂') (hp : a₁ / a₂ < p) (hp' : p < a₁' / a₂') (habs : a₁' < a₁) :
    ricardoWage a₁ a₂ p = p / a₁ ∧ ricardoWage a₁' a₂' p = 1 / a₂' ∧ p / a₁' < 1 / a₂' ∧
      ricardoWage a₁ a₂ p < ricardoWage a₁' a₂' p := by
  have hp0 : 0 < p := lt_trans (div_pos ha₁ ha₂) hp
  have h1 : 1 / a₂ < p / a₁ := by
    rw [div_lt_div_iff₀ ha₂ ha₁]; rw [div_lt_iff₀ ha₂] at hp; linarith
  have h2 : p / a₁' < 1 / a₂' := by
    rw [div_lt_div_iff₀ ha₁' ha₂']; rw [lt_div_iff₀ ha₂'] at hp'; linarith
  have h3 : p / a₁ < p / a₁' := div_lt_div_of_pos_left hp0 ha₁' habs
  have e1 : ricardoWage a₁ a₂ p = p / a₁ := max_eq_left h1.le
  have e2 : ricardoWage a₁' a₂' p = 1 / a₂' := max_eq_right (h2.le)
  exact ⟨e1, e2, h2, by rw [e1, e2]; linarith⟩

/-- Feenstra, p. 4: the trade budget set `{d ≥ 0 : p d₁ + d₂ ≤ p y₁ + y₂}` contains the PPS
(trade never shrinks the consumption possibilities). -/
theorem ricardo_pps_subset_tradeBudget {a₁ a₂ L p : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ ricardoSupply a₁ a₂ L p) :
    ricardoPPS a₁ a₂ L ⊆ {d | 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ p * d.1 + d.2 ≤ p * y.1 + y.2} :=
  fun d hd => ⟨hd.1, hd.2.1, hy.2 d hd⟩

/-- Feenstra, p. 4: gains from trade. If the free-trade price differs from the autarky price
`a₁/a₂`, then for any autarky consumption point `A` with both goods consumed there is a point `C`
in the trade budget set with more of both goods; if `A` is on the PPF, `C` lies above it. -/
theorem ricardo_gainsFromTrade {a₁ a₂ L p : ℝ} {y A : ℝ × ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (hp0 : 0 < p) (hp : p ≠ a₁ / a₂) (hy : y ∈ ricardoSupply a₁ a₂ L p)
    (hA : A ∈ ricardoPPS a₁ a₂ L) (hA₁ : 0 < A.1) (hA₂ : 0 < A.2) :
    ∃ C : ℝ × ℝ, (0 ≤ C.1 ∧ 0 ≤ C.2 ∧ p * C.1 + C.2 ≤ p * y.1 + y.2) ∧ A.1 < C.1 ∧ A.2 < C.2 ∧
      (a₁ * A.1 + a₂ * A.2 = L → C ∉ ricardoPPS a₁ a₂ L) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  have hgap : p * A.1 + A.2 < p * y.1 + y.2 := by
    rcases lt_or_gt_of_ne hp with h | h
    · rw [ricardo_supply_of_lt ha₂ hL.le h, Set.mem_singleton_iff] at hy
      rw [hy]
      rw [lt_div_iff₀ ha₂] at h
      simp only [mul_zero, zero_add]
      rw [lt_div_iff₀ ha₂]
      nlinarith
    · rw [ricardo_supply_of_gt ha₁ ha₂ hL.le h, Set.mem_singleton_iff] at hy
      rw [hy]
      rw [div_lt_iff₀ ha₂] at h
      simp only [add_zero]
      have e : p * (L / a₁) = p * L / a₁ := by ring
      rw [e, lt_div_iff₀ ha₁]
      have := mul_le_mul_of_nonneg_left hA3 hp0.le
      nlinarith
  set ε := p * y.1 + y.2 - (p * A.1 + A.2) with hε
  have hε0 : 0 < ε := by linarith
  set δ := ε / (p + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨(A.1 + δ, A.2 + δ), ⟨by simp only; linarith, by simp only; linarith, ?_⟩,
    by simp only; linarith, by simp only; linarith, fun hfr hC => ?_⟩
  · simp only
    have e : p * (A.1 + δ) + (A.2 + δ) = p * A.1 + A.2 + ε := by
      rw [hδ]; field_simp; ring
    linarith
  · obtain ⟨-, -, hC3⟩ := hC
    simp only at hC3
    nlinarith

/-- Feenstra, footnote 1, p. 4: if home is large relative to foreign, in the sense that world
relative demand at home's autarky price is below `(L/a₁)/(L*/a₂*)`, then (with relative demand
positive and nonincreasing) any world equilibrium price, at which relative demand equals world
relative supply, is home's autarky price `pᵃ = a₁/a₂`. -/
theorem footnote_1 {a₁ a₂ L a₁' a₂' L' p : ℝ} {D : ℝ → ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L') (hca : a₁ / a₂ < a₁' / a₂')
    (hDpos : ∀ q, 0 < D q) (hDanti : ∀ q q', q ≤ q' → D q' ≤ D q)
    (hlarge : D (a₁ / a₂) < (L / a₁) / (L' / a₂'))
    (heqm : D p ∈ ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p) : p = a₁ / a₂ := by
  rcases lt_trichotomy p (a₁ / a₂) with h | h | h
  · rw [ricardo_relSupply_of_lt_autarky ha₂ hL ha₂' hL' h (h.trans hca),
      Set.mem_singleton_iff] at heqm
    exact absurd heqm (hDpos p).ne'
  · exact h
  · exfalso
    have hD : D p < (L / a₁) / (L' / a₂') := lt_of_le_of_lt (hDanti _ _ h.le) hlarge
    rcases lt_trichotomy p (a₁' / a₂') with h' | h' | h'
    · rw [ricardo_relSupply_between ha₁ ha₂ hL ha₂' hL' h h', Set.mem_singleton_iff] at heqm
      linarith
    · rw [ricardo_relSupply_at_autarky_foreign ha₁ ha₂ hL ha₁' ha₂' hL' h h', Set.mem_Ici] at heqm
      linarith
    · rw [ricardo_relSupply_of_gt_autarky ha₁ ha₂ hL ha₁' ha₂' hL' h h'] at heqm
      exact heqm

/-- Feenstra, footnote 1, p. 4: at the autarky price `p = a₁/a₂` there is no gain from trade: the
trade budget set of any competitive output is exactly the PPS. -/
theorem footnote_1_noGain {a₁ a₂ L p : ℝ} {y : ℝ × ℝ} (ha₂ : 0 < a₂) (hL : 0 ≤ L)
    (hp : p = a₁ / a₂) (hy : y ∈ ricardoSupply a₁ a₂ L p) :
    {d : ℝ × ℝ | 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ p * d.1 + d.2 ≤ p * y.1 + y.2} = ricardoPPS a₁ a₂ L := by
  rw [ricardo_supply_of_eq ha₂ hL hp] at hy
  obtain ⟨-, -, hy3⟩ := hy
  have hpa : a₂ * p = a₁ := by rw [hp]; field_simp
  have e : ∀ x₁ x₂ : ℝ, a₂ * (p * x₁ + x₂) = a₁ * x₁ + a₂ * x₂ := fun x₁ x₂ => by
    rw [← hpa]; ring
  ext d
  simp only [Set.mem_ofPred_eq, ricardoPPS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have := mul_le_mul_of_nonneg_left h3 ha₂.le
    rw [e, e] at this
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have : a₂ * (p * d.1 + d.2) ≤ a₂ * (p * y.1 + y.2) := by rw [e, e]; linarith
    exact le_of_mul_le_mul_left this ha₂

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Unit-cost functions and the equilibrium conditions (Feenstra, Ch. 1, pp. 8–9 and 11)

In the 2 × 2 model `M` (`MWG.GeneralEquilibriumExamples.TwoByTwo` with its standing assumptions
`M.IsModel`), with wage `w > 0` and rental `r > 0`:

* (1.5), p. 8: `equation_1_5` (the unit cost is the minimum `min {wL + rK : f(L, K) ≥ 1}`, attained
  at `(a_iL, a_iK)`), and constant returns: `twoSector_cost_eq_mul_unitCost` (the cost of `q` units
  is `q cᵢ`), `twoSector_averageCost_eq_unitCost`, `twoSector_marginalCost_eq_unitCost`.
* p. 8: the unit cost is nondecreasing (`twoSector_unitCost_mono`), concave
  (`twoSector_unitCost_concaveOn`) and homogeneous of degree one (`twoSector_unitCost_hom`).
* (1.6), p. 8 (Shephard's lemma): `equation_1_6_labour` (`∂cᵢ/∂w = a_iL`) and
  `equation_1_6_capital` (`∂cᵢ/∂r = a_iK`), from MWG's `unitCost_hasDerivAt`; and the book's
  envelope argument, `equation_1_6_envelope` (the bracket in (1.6) vanishes), with the instance
  `equation_1_6_envelope_instance`.
* (1.7)–(1.8), p. 9: `equations_1_7_1_8` (with positive outputs, an allocation `Lᵢ = yᵢ a_iL`,
  `Kᵢ = yᵢ a_iK` is a competitive equilibrium iff zero profit (1.7) and full employment (1.8)
  hold), with the Leontief instance `equations_1_7_1_8_instance`.
* Footnote 7, p. 11: `footnote_7` (the iso-cost curve `cᵢ(w, r) = pᵢ` has slope
  `dr/dw = -a_iL/a_iK`, and the gradient `(a_iL, a_iK)` is orthogonal to it), `footnote_7_inputs`
  (`= -Lᵢ/Kᵢ`), and the Leontief instance `footnote_7_instance`.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

variable {M : TwoByTwo}

/-- `![w, r] = ![w/r, 1]` scaled by `r`: the unit cost is `cᵢ(w, r) = r gᵢ(w/r)` with
`gᵢ(ω) = cᵢ(ω, 1)`. -/
theorem twoSector_unitCost_eq_g (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : twoSectorUnitCost M i w r = r * M.g i (w / r) := by
  have := TwoByTwo.c_eq_g hM i (twoSector_factorPrices_pos hw hr)
  simpa [twoSectorUnitCost] using this

/-- The unit input vector depends only on `w/r`. -/
theorem twoSector_a_eq_rel (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    M.a i ![w, r] = M.a i ![w / r, 1] := by
  have := TwoByTwo.a_eq_rel hM i (twoSector_factorPrices_pos hw hr)
  simpa using this

/-- Cost minimisation: `cᵢ(w, r) ≤ w a_iL(w', r') + r a_iK(w', r')` for all positive prices. -/
theorem twoSector_unitCost_le (hM : M.IsModel) (i : Fin 2) {w r w' r' : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r') :
    twoSectorUnitCost M i w r ≤
      w * twoSectorLabourReq M i w' r' + r * twoSectorCapitalReq M i w' r' := by
  have := TwoByTwo.c_le hM i (twoSector_factorPrices_pos hw' hr') (twoSector_factorPrices_pos hw hr)
  rw [TwoByTwo.dot_two] at this
  simpa [twoSectorUnitCost, twoSectorLabourReq, twoSectorCapitalReq] using this

/-- Feenstra, unit-cost function (1.5), p. 8: in the 2 × 2 model the unit cost `cᵢ(w, r)` is the
minimum of `wLᵢ + rKᵢ` over `Lᵢ, Kᵢ ≥ 0` with `fᵢ(Lᵢ, Kᵢ) ≥ 1`, attained at `(a_iL, a_iK)`. -/
theorem equation_1_5 (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    twoSectorMinUnitCost (M.f i) w r = twoSectorUnitCost M i w r ∧
      M.f i (M.a i ![w, r]) = 1 := by
  have hpos := twoSector_factorPrices_pos hw hr
  have ham := hM.a_mem i ![w, r] hpos
  refine ⟨?_, ham.2⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨M.a i ![w, r], ⟨ham.1, ham.2.ge⟩, ?_⟩, ?_⟩
  · rw [twoSectorUnitCost_eq]; rfl
  · rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
    have := hM.a_min i ![w, r] hpos v hv0 hv1
    simp only [TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [twoSectorUnitCost_eq]
    simpa [twoSectorLabourReq, twoSectorCapitalReq] using this

/-- Feenstra, p. 8: the minimum cost of producing `q` units of good `i`. -/
noncomputable def twoSectorCost (f : (Fin 2 → ℝ) → ℝ) (w r q : ℝ) : ℝ :=
  sInf ((fun v : Fin 2 → ℝ => w * v 0 + r * v 1) '' {v | (∀ l, 0 ≤ v l) ∧ q ≤ f v})

/-- Feenstra, p. 8 (constant returns): the minimum cost of `q > 0` units is `q cᵢ(w, r)`. -/
theorem twoSector_cost_eq_mul_unitCost (hM : M.IsModel) (i : Fin 2) {w r q : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hq : 0 < q) :
    twoSectorCost (M.f i) w r q = q * twoSectorUnitCost M i w r := by
  have hpos := twoSector_factorPrices_pos hw hr
  have ham := hM.a_mem i ![w, r] hpos
  apply IsLeast.csInf_eq
  refine ⟨⟨q • M.a i ![w, r], ⟨fun l => ?_, ?_⟩, ?_⟩, ?_⟩
  · simpa using mul_nonneg hq.le (ham.1 l)
  · rw [hM.hom i _ ham.1 q hq.le, ham.2, mul_one]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [twoSectorUnitCost_eq]
    simp only [twoSectorLabourReq, twoSectorCapitalReq]
    ring
  · rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
    have hv' : q⁻¹ • v ∈ nonnegOrthant 2 := fun l => by
      simpa using mul_nonneg (inv_nonneg.2 hq.le) (hv0 l)
    have hf : 1 ≤ M.f i (q⁻¹ • v) := by
      rw [hM.hom i v hv0 _ (inv_nonneg.2 hq.le), le_inv_mul_iff₀ hq, mul_one]
      exact hv1
    have := hM.a_min i ![w, r] hpos _ hv' hf
    simp only [TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul] at this
    rw [twoSectorUnitCost_eq]
    simp only [twoSectorLabourReq, twoSectorCapitalReq]
    have h2 := mul_le_mul_of_nonneg_left this hq.le
    have e : q * (w * (q⁻¹ * v 0) + r * (q⁻¹ * v 1)) = w * v 0 + r * v 1 := by
      field_simp
    linarith

/-- Feenstra, p. 8: under constant returns the average cost equals the unit cost. -/
theorem twoSector_averageCost_eq_unitCost (hM : M.IsModel) (i : Fin 2) {w r q : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hq : 0 < q) :
    twoSectorCost (M.f i) w r q / q = twoSectorUnitCost M i w r := by
  rw [twoSector_cost_eq_mul_unitCost hM i hw hr hq]
  field_simp

/-- Feenstra, p. 8: under constant returns the marginal cost equals the unit cost. -/
theorem twoSector_marginalCost_eq_unitCost (hM : M.IsModel) (i : Fin 2) {w r q : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hq : 0 < q) :
    HasDerivAt (fun q' => twoSectorCost (M.f i) w r q') (twoSectorUnitCost M i w r) q := by
  have h := (hasDerivAt_id q).mul_const (twoSectorUnitCost M i w r)
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with q' hq'
  exact twoSector_cost_eq_mul_unitCost hM i hw hr hq'

/-- Feenstra, p. 8: the unit cost is nondecreasing in `(w, r)`. -/
theorem twoSector_unitCost_mono (hM : M.IsModel) (i : Fin 2) {w r w' r' : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hww : w ≤ w') (hrr : r ≤ r') :
    twoSectorUnitCost M i w r ≤ twoSectorUnitCost M i w' r' := by
  have hw' := lt_of_lt_of_le hw hww
  have hr' := lt_of_lt_of_le hr hrr
  have h := twoSector_unitCost_le hM i hw hr hw' hr'
  have hL := hM.a_pos i ![w', r'] 0 (twoSector_factorPrices_pos hw' hr')
  have hK := hM.a_pos i ![w', r'] 1 (twoSector_factorPrices_pos hw' hr')
  rw [twoSectorUnitCost_eq M i w' r']
  simp only [twoSectorLabourReq, twoSectorCapitalReq] at h ⊢
  nlinarith

/-- Feenstra, p. 8: the unit cost is concave in `(w, r)` on the positive quadrant. -/
theorem twoSector_unitCost_concaveOn (hM : M.IsModel) (i : Fin 2) :
    ConcaveOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) (fun x : ℝ × ℝ => twoSectorUnitCost M i x.1 x.2) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  rintro ⟨w, r⟩ ⟨hw, hr⟩ ⟨w', r'⟩ ⟨hw', hr'⟩ a b ha hb hab
  simp only [Set.mem_Ioi] at hw hr hw' hr'
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hm1 : 0 < a * w + b * w' := by
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp only [zero_add] at hab; subst hab; simp [hw']
    · positivity
  have hm2 : 0 < a * r + b * r' := by
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp only [zero_add] at hab; subst hab; simp [hr']
    · positivity
  have h1 := twoSector_unitCost_le hM i hw hr hm1 hm2
  have h2 := twoSector_unitCost_le hM i hw' hr' hm1 hm2
  rw [twoSectorUnitCost_eq M i (a * w + b * w') (a * r + b * r')]
  have e1 := mul_le_mul_of_nonneg_left h1 ha
  have e2 := mul_le_mul_of_nonneg_left h2 hb
  linarith

/-- Feenstra, p. 8: the unit cost is homogeneous of degree one, `cᵢ(tw, tr) = t cᵢ(w, r)`. -/
theorem twoSector_unitCost_hom (hM : M.IsModel) (i : Fin 2) {w r t : ℝ} (hw : 0 < w) (hr : 0 < r)
    (ht : 0 < t) : twoSectorUnitCost M i (t * w) (t * r) = t * twoSectorUnitCost M i w r := by
  have h := TwoByTwo.c_smul hM i (twoSector_factorPrices_pos hw hr) ht
  have e : t • ![w, r] = ![t * w, t * r] := by
    funext l; fin_cases l <;> simp
  rw [e] at h
  exact h

/-- Feenstra, (1.6), p. 8 (Shephard's lemma): `∂cᵢ/∂w = a_iL`. -/
theorem equation_1_6_labour (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    HasDerivAt (fun w' => twoSectorUnitCost M i w' r) (twoSectorLabourReq M i w r) w := by
  have hg := TwoByTwo.unitCost_hasDerivAt hM i (div_pos hw hr)
  have hlin : HasDerivAt (fun w' => w' / r) (1 / r) w := (hasDerivAt_id w).div_const r
  have hcomp := (hg.comp w hlin).const_mul r
  have heq : (fun w' => twoSectorUnitCost M i w' r) =ᶠ[𝓝 w] fun w' => r * M.g i (w' / r) := by
    filter_upwards [Ioi_mem_nhds hw] with w' hw'
    exact twoSector_unitCost_eq_g hM i hw' hr
  rw [twoSectorLabourReq, twoSector_a_eq_rel hM i hw hr]
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp

/-- Feenstra, (1.6), p. 8 (Shephard's lemma): `∂cᵢ/∂r = a_iK`. -/
theorem equation_1_6_capital (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    HasDerivAt (fun r' => twoSectorUnitCost M i w r') (twoSectorCapitalReq M i w r) r := by
  have hg := TwoByTwo.unitCost_hasDerivAt hM i (div_pos hw hr)
  have hlin : HasDerivAt (fun r' => w / r') ((0 * r - w * 1) / r ^ 2) r :=
    (hasDerivAt_const r w).div (hasDerivAt_id r) hr.ne'
  have hprod := (hasDerivAt_id r).mul (hg.comp r hlin)
  have heq : (fun r' => twoSectorUnitCost M i w r') =ᶠ[𝓝 r] fun r' => id r' * M.g i (w / r') := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    exact twoSector_unitCost_eq_g hM i hw hr'
  rw [twoSectorCapitalReq, twoSector_a_eq_rel hM i hw hr]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Function.comp_apply, id]
  rw [TwoByTwo.g_eq]
  field_simp
  ring

/-- Feenstra, (1.6), p. 8, the book's envelope argument: if the input requirements `a_L(w)`,
`a_K(w)` stay on the isoquant `f(a_L, a_K) = 1` as the wage varies, and the profit-maximisation
conditions `p f_L = w`, `p f_K = r` hold, then the bracket `w ∂a_L/∂w + r ∂a_K/∂w` in (1.6)
vanishes, so the cost `w a_L(w) + r a_K(w)` has derivative `a_L`. -/
theorem equation_1_6_envelope {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {aL aK : ℝ → ℝ}
    {aL' aK' w r p : ℝ} (haL : HasDerivAt aL aL' w) (haK : HasDerivAt aK aK' w)
    (hf : HasFDerivAt f f' (aL w, aK w)) (hiso : ∀ᶠ w' in 𝓝 w, f (aL w', aK w') = 1)
    (hpL : p * f' (1, 0) = w) (hpK : p * f' (0, 1) = r) :
    w * aL' + r * aK' = 0 ∧
      HasDerivAt (fun w' => w' * aL w' + r * aK w') (aL w) w := by
  have hcomp : HasDerivAt (fun w' => f (aL w', aK w')) (f' (aL', aK')) w :=
    hf.comp_hasDerivAt w (haL.prodMk haK)
  have hconst : HasDerivAt (fun w' => f (aL w', aK w')) 0 w :=
    (hasDerivAt_const w (1 : ℝ)).congr_of_eventuallyEq hiso
  have h0 : f' (aL', aK') = 0 := hcomp.unique hconst
  have hdec : f' (aL', aK') = aL' * f' (1, 0) + aK' * f' (0, 1) := by
    have e : ((aL', aK') : ℝ × ℝ) = aL' • ((1 : ℝ), (0 : ℝ)) + aK' • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hbr : w * aL' + r * aK' = 0 := by
    rw [← hpL, ← hpK]
    have : p * f' (aL', aK') = 0 := by rw [h0, mul_zero]
    rw [hdec] at this
    linarith
  refine ⟨hbr, ?_⟩
  have h := ((hasDerivAt_id w).mul haL).add (haK.const_mul r)
  refine h.congr_deriv ?_
  simp only [id]
  linarith

/-- Non-vacuity of `equation_1_6_envelope`: `f(L, K) = L + K` with `a_L = a_K = 1/2` (constant),
`w = r = p = 1`. -/
theorem equation_1_6_envelope_instance :
    HasFDerivAt (fun x : ℝ × ℝ => x.1 + x.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∧
      (∀ w' : ℝ, (fun _ : ℝ => (1 / 2 : ℝ)) w' + (fun _ : ℝ => (1 / 2 : ℝ)) w' = 1) ∧
      (1 : ℝ) * (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 1 ∧
      (1 : ℝ) * (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 := by
  refine ⟨hasFDerivAt_fst.add hasFDerivAt_snd, fun _ => by norm_num, by simp, by simp⟩

/-- Feenstra, (1.7)–(1.8), p. 9: with factor prices `w, r > 0` and outputs `y₁, y₂ > 0`, the
allocation `(Lᵢ, Kᵢ) = yᵢ (a_iL, a_iK)` is a competitive equilibrium of the factor markets (MWG's
`IsFactorEqm`, at output prices `p` and endowments `(L, K)`) if and only if the zero-profit
conditions (1.7) and the full-employment conditions (1.8) hold. -/
theorem equations_1_7_1_8 (hM : M.IsModel) {p y : Fin 2 → ℝ} {w r L K : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hy : ∀ i, 0 < y i) :
    IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]) ↔
      twoSectorZeroProfit M p w r ∧ twoSectorFullEmployment M w r y L K := by
  rw [TwoByTwo.interior_eqm_iff hM (twoSector_factorPrices_pos hw hr) hy]
  have hfe : (∑ j, y j • M.a j ![w, r] = ![L, K]) ↔ twoSectorFullEmployment M w r y L K := by
    rw [twoSectorFullEmployment, twoSectorLabourReq, twoSectorLabourReq, twoSectorCapitalReq,
      twoSectorCapitalReq]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      funext l
      fin_cases l
      · simp [Fin.sum_univ_two]
        linarith
      · simp [Fin.sum_univ_two]
        linarith
  rw [hfe]
  rfl

/-- Non-vacuity of (1.7)–(1.8) (MWG's Leontief model, `a₁ = (2, 1)`, `a₂ = (1, 2)`): at
`p = (3, 3)`, `(w, r) = (1, 1)`, `y = (1, 1)` and `(L, K) = (3, 3)` both hold. -/
theorem equations_1_7_1_8_instance :
    twoSectorZeroProfit leontiefModel ![3, 3] 1 1 ∧
      twoSectorFullEmployment leontiefModel 1 1 ![1, 1] 3 3 := by
  have h := leontief_instances.2.2.1
  have e : (fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) =
      fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1] := rfl
  rw [e] at h
  exact (equations_1_7_1_8 leontiefModel_isModel (L := 3) (K := 3) one_pos one_pos
    (fun j => by fin_cases j <;> norm_num)).1 h

/-- Feenstra, footnote 7, p. 11: along an iso-cost curve `cᵢ(w, ρ(w)) = pᵢ` (with `ρ`
differentiable), the slope is `dr/dw = -a_iL/a_iK`; equivalently the gradient `(a_iL, a_iK)` of
`cᵢ` is orthogonal to the tangent `(1, dr/dw)`. -/
theorem footnote_7 (hM : M.IsModel) (i : Fin 2) {ρ : ℝ → ℝ} {ρ' w p : ℝ} (hw : 0 < w)
    (hρ : 0 < ρ w) (hρd : HasDerivAt ρ ρ' w)
    (hiso : ∀ᶠ w' in 𝓝 w, twoSectorUnitCost M i w' (ρ w') = p) :
    twoSectorLabourReq M i w (ρ w) * 1 + twoSectorCapitalReq M i w (ρ w) * ρ' = 0 ∧
      ρ' = -(twoSectorLabourReq M i w (ρ w) / twoSectorCapitalReq M i w (ρ w)) := by
  have hω : 0 < w / ρ w := div_pos hw hρ
  have hg := TwoByTwo.unitCost_hasDerivAt hM i hω
  have hq : HasDerivAt (fun w' => w' / ρ w') ((1 * ρ w - w * ρ') / ρ w ^ 2) w :=
    (hasDerivAt_id w).div hρd hρ.ne'
  have hprod := hρd.mul (hg.comp w hq)
  have hpos : ∀ᶠ w' in 𝓝 w, 0 < w' ∧ 0 < ρ w' := by
    filter_upwards [Ioi_mem_nhds hw, hρd.continuousAt.eventually (Ioi_mem_nhds hρ)] with w' h1 h2
    exact ⟨h1, h2⟩
  have heq : (fun w' => twoSectorUnitCost M i w' (ρ w')) =ᶠ[𝓝 w]
      fun w' => ρ w' * (M.g i ∘ fun w' => w' / ρ w') w' := by
    filter_upwards [hpos] with w' h
    exact twoSector_unitCost_eq_g hM i h.1 h.2
  have h1 := hprod.congr_of_eventuallyEq heq
  have h2 : HasDerivAt (fun w' => twoSectorUnitCost M i w' (ρ w')) 0 w :=
    (hasDerivAt_const w p).congr_of_eventuallyEq hiso
  have h3 := h1.unique h2
  have hK : 0 < twoSectorCapitalReq M i w (ρ w) :=
    hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hρ)
  have key : twoSectorLabourReq M i w (ρ w) * 1 + twoSectorCapitalReq M i w (ρ w) * ρ' = 0 := by
    rw [twoSectorLabourReq, twoSectorCapitalReq, twoSector_a_eq_rel hM i hw hρ]
    simp only [Function.comp_apply] at h3
    rw [TwoByTwo.g_eq] at h3
    field_simp at h3
    have h4 : ρ w * (M.a i ![w / ρ w, 1] 0 * 1 + M.a i ![w / ρ w, 1] 1 * ρ') = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left hρ.ne'
  refine ⟨key, ?_⟩
  field_simp
  linarith

/-- Feenstra, footnote 7, p. 11: with factor use `Lᵢ = yᵢ a_iL`, `Kᵢ = yᵢ a_iK` (`yᵢ > 0`), the
iso-cost slope `-a_iL/a_iK` equals `-Lᵢ/Kᵢ`, and the gradient `(a_iL, a_iK)` has slope
`a_iK/a_iL = Kᵢ/Lᵢ`. -/
theorem footnote_7_inputs {aL aK y : ℝ} (hy : 0 < y) :
    -(aL / aK) = -((y * aL) / (y * aK)) ∧ aK / aL = (y * aK) / (y * aL) := by
  rw [mul_div_mul_left _ _ hy.ne', mul_div_mul_left _ _ hy.ne']
  exact ⟨rfl, rfl⟩

/-- Non-vacuity of `footnote_7` (Leontief good 1, `c₁(w, r) = 2w + r`): the iso-cost curve
`c₁ = 3` is `ρ(w) = 3 - 2w`, with slope `-2 = -a₁L/a₁K`. -/
theorem footnote_7_instance :
    (∀ w : ℝ, twoSectorUnitCost leontiefModel 0 w (3 - 2 * w) = 3) ∧
      HasDerivAt (fun w : ℝ => 3 - 2 * w) (-2) (1 / 2) ∧
      (-2 : ℝ) = -(twoSectorLabourReq leontiefModel 0 (1 / 2) 2 /
        twoSectorCapitalReq leontiefModel 0 (1 / 2) 2) := by
  refine ⟨fun w => ?_, ?_, ?_⟩
  · rw [twoSectorUnitCost_eq]
    simp only [twoSectorLabourReq, twoSectorCapitalReq, leontiefModel]
    norm_num
    ring
  · have := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 3
    simpa using this
  · simp only [twoSectorLabourReq, twoSectorCapitalReq, leontiefModel]
    norm_num

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The production possibility frontier and the GDP function (Feenstra, Ch. 1, pp. 4–8)

* p. 5 and footnote 4: the production possibilities set is convex when the production functions
  are concave (`twoSectorPPS_convex`, from MWG's `exercise_15_D_2`); the frontier
  `y₂ = h(y₁, L, K)` of any convex set with bounded sections is concave on its (convex) domain
  (`twoSectorPPF_concaveOn`, `twoSectorPPF_domain_convex`).
* (1.2), p. 6: the competitive allocation maximises GDP ("invisible hand",
  `twoSector_invisibleHand`, from MWG's `factorEqm_supergradient`), so `G` is the value of
  competitive output (`twoSector_gdp_eq_competitive`); substituting the constraint, a
  GDP-maximising point lies on the frontier and its `y₁` maximises `p₁y₁ + p₂h(y₁)`
  (`twoSector_gdp_substitution`).
* (1.3), p. 6: the first-order condition `p = p₁/p₂ = -∂h/∂y₁` (`equation_1_3`).
* Instances: `twoSector_gdp_instance` (Leontief, `G = 6`), `twoSector_ppf_instance` (the triangle
  `twoSectorExampleTriangle`, for `twoSectorPPF_concaveOn` and `equation_1_3`).
* (1.4), p. 7: `∂G/∂pᵢ = yᵢ` (`equation_1_4`, by the envelope argument: `G(p') - p'·y ≥ 0` with
  equality at `p`), with the instance `equation_1_4_instance`; and the book's own computation,
  where the bracket in (1.4) vanishes because `p₁dy₁ + p₂dy₂ = 0` along the frontier
  (`equation_1_4_envelope_one`, `equation_1_4_envelope_two`).
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

/-- Feenstra, p. 5, footnote 4 (and Problem 1.1): with production functions concave on `ℝ²₊`, the
production possibilities set allowed by (1.1) is convex (MWG, Exercise 15.D.2). -/
theorem twoSectorPPS_convex {f : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hfc : ∀ i, ConcaveOn ℝ (nonnegOrthant 2) (f i)) (L K : ℝ) :
    Convex ℝ (twoSectorPPS f L K) :=
  exercise_15_D_2 hfc ![L, K]

/-- The combination `a(x, u) + b(x', v)` of two output vectors. -/
theorem twoSector_vec_combo (a b x u x' v : ℝ) :
    a • ![x, u] + b • ![x', v] = ![a * x + b * x', a * u + b * v] := by
  funext l; fin_cases l <;> simp

/-- Feenstra, p. 5: the domain `{y₁ : ∃ y₂, (y₁, y₂) ∈ S}` of the frontier of a convex set is
convex. -/
theorem twoSectorPPF_domain_convex {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S} := by
  rintro x ⟨u, hu⟩ x' ⟨v, hv⟩ a b ha hb hab
  refine ⟨a * u + b * v, ?_⟩
  have := hS hu hv ha hb hab
  rw [twoSector_vec_combo] at this
  simpa using this

/-- Feenstra, p. 5: the frontier `y₂ = h(y₁)` of a convex production possibilities set (with
sections bounded above) is concave in `y₁`, `∂²h/∂y₁² ≤ 0` in the smooth case. -/
theorem twoSectorPPF_concaveOn {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S)
    (hbdd : ∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ S}) :
    ConcaveOn ℝ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S} (twoSectorPPF S) := by
  refine ⟨twoSectorPPF_domain_convex hS, ?_⟩
  rintro x ⟨u₀, hu₀⟩ x' ⟨v₀, hv₀⟩ a b ha hb hab
  simp only [smul_eq_mul]
  have key : ∀ u ∈ {y₂ | ![x, y₂] ∈ S}, ∀ v ∈ {y₂ | ![x', y₂] ∈ S},
      a * u + b * v ≤ twoSectorPPF S (a * x + b * x') := by
    intro u hu v hv
    apply le_csSup (hbdd _)
    have := hS hu hv ha hb hab
    rw [twoSector_vec_combo] at this
    exact this
  rcases eq_or_lt_of_le ha with h0 | ha'
  · subst h0
    simp only [zero_add] at hab
    subst hab
    simp
  rcases eq_or_lt_of_le hb with h0 | hb'
  · subst h0
    simp only [add_zero] at hab
    subst hab
    simp
  set H := twoSectorPPF S (a * x + b * x')
  have hv : ∀ v ∈ {y₂ | ![x', y₂] ∈ S}, a * twoSectorPPF S x + b * v ≤ H := by
    intro v hv
    have : twoSectorPPF S x ≤ (H - b * v) / a := by
      refine csSup_le ⟨u₀, hu₀⟩ fun u hu => ?_
      rw [le_div_iff₀ ha']
      linarith [key u hu v hv]
    rw [le_div_iff₀ ha'] at this
    linarith
  have : twoSectorPPF S x' ≤ (H - a * twoSectorPPF S x) / b := by
    refine csSup_le ⟨v₀, hv₀⟩ fun v hv' => ?_
    rw [le_div_iff₀ hb']
    linarith [hv v hv']
  rw [le_div_iff₀ hb'] at this
  linarith

/-- Feenstra, p. 6 ("invisible hand"): with output prices `p ≥ 0`, a competitive equilibrium
allocation `z` of the factor markets (MWG's `IsFactorEqm`) produces outputs `fᵢ(zᵢ)` that maximise
GDP `p·y` over the production possibilities set. -/
theorem twoSector_invisibleHand {f : Fin 2 → (Fin 2 → ℝ) → ℝ} {p w : Fin 2 → ℝ} {L K : ℝ}
    {z : Fin 2 → Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i) (hf0 : ∀ i, ∀ v ∈ nonnegOrthant 2, 0 ≤ f i v)
    (h : IsFactorEqm f p ![L, K] w z) :
    IsGreatest ((fun y => p ⬝ᵥ y) '' twoSectorPPS f L K) (p ⬝ᵥ fun i => f i (z i)) := by
  have hz : ∀ i, z i ∈ nonnegOrthant 2 := fun i => (h.2.1 i).1
  refine ⟨⟨fun i => f i (z i), ⟨fun i => hf0 i _ (hz i), z, hz, fun l => ?_, fun i => le_rfl⟩,
    rfl⟩, ?_⟩
  · have := congrFun h.2.2 l
    rw [Finset.sum_apply] at this
    rw [this]
  · rintro _ ⟨y, ⟨hy0, z', hz', hzs, hyz⟩, rfl⟩
    have hsg := factorEqm_supergradient h hz'
    have hw : ∀ l, 0 < w l := h.1
    have hres : w ⬝ᵥ ∑ j, z' j ≤ w ⬝ᵥ ![L, K] := by
      rw [TwoByTwo.dot_two, TwoByTwo.dot_two]
      have h0 := hzs 0
      have h1 := hzs 1
      simp only [Finset.sum_apply] at h0 h1 ⊢
      have := mul_le_mul_of_nonneg_left h0 (hw 0).le
      have := mul_le_mul_of_nonneg_left h1 (hw 1).le
      linarith
    have hval : p ⬝ᵥ y ≤ ∑ j, p j * f j (z' j) := by
      rw [dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hyz j) (hp j)
    simp only [dotProduct] at hval ⊢
    linarith

/-- Feenstra, (1.2), p. 6: the GDP function equals the value of competitive output. -/
theorem twoSector_gdp_eq_competitive {f : Fin 2 → (Fin 2 → ℝ) → ℝ} {p w : Fin 2 → ℝ} {L K : ℝ}
    {z : Fin 2 → Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i) (hf0 : ∀ i, ∀ v ∈ nonnegOrthant 2, 0 ≤ f i v)
    (h : IsFactorEqm f p ![L, K] w z) :
    twoSectorGDP (twoSectorPPS f L K) p = p ⬝ᵥ fun i => f i (z i) :=
  (twoSector_invisibleHand hp hf0 h).csSup_eq

/-- Feenstra, p. 6: substituting the constraint `y₂ = h(y₁)` into (1.2). If `y` maximises `p·y`
over `S` and `p₂ > 0` (sections of `S` bounded above), then `y` lies on the frontier,
`y₂ = h(y₁)`, and `y₁` maximises `p₁y₁' + p₂h(y₁')` over the domain of `h`. -/
theorem twoSector_gdp_substitution {S : Set (Fin 2 → ℝ)} {p y : Fin 2 → ℝ}
    (hbdd : ∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ S}) (hp₂ : 0 < p 1) (hy : y ∈ S)
    (hmax : ∀ y' ∈ S, p ⬝ᵥ y' ≤ p ⬝ᵥ y) :
    y 1 = twoSectorPPF S (y 0) ∧ ∀ y₁ ∈ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S},
      p 0 * y₁ + p 1 * twoSectorPPF S y₁ ≤ p 0 * y 0 + p 1 * y 1 := by
  have hyv : ![y 0, y 1] = y := by funext l; fin_cases l <;> simp
  have hsec : ∀ y₁, ∀ y₂, ![y₁, y₂] ∈ S → p 0 * y₁ + p 1 * y₂ ≤ p 0 * y 0 + p 1 * y 1 := by
    intro y₁ y₂ h
    have := hmax _ h
    rw [TwoByTwo.dot_two, TwoByTwo.dot_two] at this
    simpa using this
  have hopt : ∀ y₁ ∈ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S},
      p 0 * y₁ + p 1 * twoSectorPPF S y₁ ≤ p 0 * y 0 + p 1 * y 1 := by
    rintro y₁ ⟨y₂, hy₂⟩
    have : twoSectorPPF S y₁ ≤ (p 0 * y 0 + p 1 * y 1 - p 0 * y₁) / p 1 := by
      refine csSup_le ⟨y₂, hy₂⟩ fun v hv => ?_
      rw [le_div_iff₀ hp₂]
      linarith [hsec y₁ v hv]
    rw [le_div_iff₀ hp₂] at this
    linarith
  refine ⟨le_antisymm (le_csSup (hbdd _) (by rw [Set.mem_ofPred_eq, hyv]; exact hy)) ?_, hopt⟩
  have := hopt (y 0) ⟨y 1, by rw [hyv]; exact hy⟩
  have h2 : p 1 * twoSectorPPF S (y 0) ≤ p 1 * y 1 := by linarith
  exact le_of_mul_le_mul_left h2 hp₂

/-- Feenstra, (1.3), p. 6: at a GDP-maximising point `y` with `p₂ > 0`, if `y₁` is interior to the
domain of the frontier `h` and `h` is differentiable there, then `p₁ + p₂ ∂h/∂y₁ = 0`, i.e. the
relative price equals the slope of the PPF, `p = p₁/p₂ = -∂h/∂y₁`. -/
theorem equation_1_3 {S : Set (Fin 2 → ℝ)} {p y : Fin 2 → ℝ} {h' : ℝ}
    (hbdd : ∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ S}) (hp₂ : 0 < p 1) (hy : y ∈ S)
    (hmax : ∀ y' ∈ S, p ⬝ᵥ y' ≤ p ⬝ᵥ y)
    (hint : {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ S} ∈ 𝓝 (y 0))
    (hh : HasDerivAt (twoSectorPPF S) h' (y 0)) :
    p 0 + p 1 * h' = 0 ∧ p 0 / p 1 = -h' := by
  obtain ⟨hfr, hopt⟩ := twoSector_gdp_substitution hbdd hp₂ hy hmax
  have hloc : IsLocalMax (fun y₁ => p 0 * y₁ + p 1 * twoSectorPPF S y₁) (y 0) := by
    filter_upwards [hint] with y₁ hy₁
    rw [← hfr]
    exact hopt y₁ hy₁
  have hd : HasDerivAt (fun y₁ => p 0 * y₁ + p 1 * twoSectorPPF S y₁) (p 0 * 1 + p 1 * h') (y 0) :=
    ((hasDerivAt_id (y 0)).const_mul (p 0)).add (hh.const_mul (p 1))
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [mul_one] at h0
  refine ⟨h0, ?_⟩
  rw [div_eq_iff hp₂.ne']
  linarith

/-- `(update p i t)·y = p·y + (t - pᵢ) yᵢ`. -/
theorem twoSector_update_dot (p y : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    Function.update p i t ⬝ᵥ y = p ⬝ᵥ y + (t - p i) * y i := by
  rw [TwoByTwo.dot_two, TwoByTwo.dot_two]
  fin_cases i
  · simp; ring
  · simp; ring

/-- Feenstra, (1.4), p. 7: `∂G/∂pᵢ = yᵢ`. If `y ∈ S` attains the GDP function at `p` (and `S` is
bounded in every price direction), then wherever `G` has a partial derivative in `pᵢ` it equals
the output `yᵢ` (envelope theorem: `G(p') - p'·y ≥ 0` with equality at `p' = p`). -/
theorem equation_1_4 {S : Set (Fin 2 → ℝ)} {p y : Fin 2 → ℝ} (i : Fin 2) {d : ℝ}
    (hbdd : ∀ q : Fin 2 → ℝ, BddAbove ((fun y => q ⬝ᵥ y) '' S)) (hy : y ∈ S)
    (hmax : twoSectorGDP S p = p ⬝ᵥ y)
    (hd : HasDerivAt (fun t => twoSectorGDP S (Function.update p i t)) d (p i)) : d = y i := by
  have hlin : HasDerivAt (fun t => Function.update p i t ⬝ᵥ y) (y i) (p i) := by
    have : (fun t => Function.update p i t ⬝ᵥ y) = fun t => p ⬝ᵥ y + (t - p i) * y i := by
      funext t; exact twoSector_update_dot p y i t
    rw [this]
    have := (((hasDerivAt_id (p i)).sub_const (p i)).mul_const (y i)).const_add (p ⬝ᵥ y)
    simpa using this
  have hmin : IsLocalMin (fun t => twoSectorGDP S (Function.update p i t) -
      Function.update p i t ⬝ᵥ y) (p i) := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.update_eq_self, hmax, sub_self, sub_nonneg]
    exact le_csSup (hbdd _) ⟨y, hy, rfl⟩
  have := hmin.hasDerivAt_eq_zero (hd.sub hlin)
  linarith

/-- Non-vacuity of `equation_1_4`: for a one-point production set `S = {y}` the GDP function is
`G(p) = p·y`, which attains at `y` and has `∂G/∂p₁ = y₁`. -/
theorem equation_1_4_instance (p y : Fin 2 → ℝ) :
    (∀ q : Fin 2 → ℝ, BddAbove ((fun y' => q ⬝ᵥ y') '' {y})) ∧
      twoSectorGDP {y} p = p ⬝ᵥ y ∧
      HasDerivAt (fun t => twoSectorGDP {y} (Function.update p 0 t)) (y 0) (p 0) := by
  have hG : ∀ q, twoSectorGDP {y} q = q ⬝ᵥ y := fun q => by
    simp [twoSectorGDP]
  refine ⟨fun q => by simp, hG p, ?_⟩
  simp only [hG]
  have : (fun t => Function.update p 0 t ⬝ᵥ y) = fun t => p ⬝ᵥ y + (t - p 0) * y 0 := by
    funext t; exact twoSector_update_dot p y 0 t
  rw [this]
  have := (((hasDerivAt_id (p 0)).sub_const (p 0)).mul_const (y 0)).const_add (p ⬝ᵥ y)
  simpa using this

/-- Feenstra, (1.4), p. 7, the book's computation for `i = 1`: if outputs `y₁(p₁)`, `y₂(p₁) =
h(y₁(p₁))` move along the frontier and satisfy the first-order condition (1.3),
`p₁ + p₂h'(y₁) = 0`, then `p₁dy₁ + p₂dy₂ = 0` and `∂(p₁y₁ + p₂y₂)/∂p₁ = y₁`. -/
theorem equation_1_4_envelope_one {Y₁ Y₂ h : ℝ → ℝ} {Y₁' h' t p₂ : ℝ}
    (hY₁ : HasDerivAt Y₁ Y₁' t) (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) (hh : HasDerivAt h h' (Y₁ t))
    (hfoc : t + p₂ * h' = 0) :
    t * Y₁' + p₂ * (h' * Y₁') = 0 ∧ HasDerivAt (fun s => s * Y₁ s + p₂ * Y₂ s) (Y₁ t) t := by
  have hbr : t * Y₁' + p₂ * (h' * Y₁') = 0 := by linear_combination Y₁' * hfoc
  refine ⟨hbr, ?_⟩
  have e : (fun s => s * Y₁ s + p₂ * Y₂ s) = fun s => s * Y₁ s + p₂ * h (Y₁ s) := by
    funext s; rw [hY₂]
  rw [e]
  have := ((hasDerivAt_id t).mul hY₁).add ((hh.comp t hY₁).const_mul p₂)
  refine this.congr_deriv ?_
  simp only [id]
  linarith

/-- Feenstra, (1.4), p. 7, the book's computation for `i = 2`: with the first-order condition
`p₁ + p₂h'(y₁) = 0` at `p₂ = t`, `∂(p₁y₁ + p₂y₂)/∂p₂ = y₂`. -/
theorem equation_1_4_envelope_two {Y₁ Y₂ h : ℝ → ℝ} {Y₁' h' t p₁ : ℝ}
    (hY₁ : HasDerivAt Y₁ Y₁' t) (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) (hh : HasDerivAt h h' (Y₁ t))
    (hfoc : p₁ + t * h' = 0) :
    p₁ * Y₁' + t * (h' * Y₁') = 0 ∧ HasDerivAt (fun s => p₁ * Y₁ s + s * Y₂ s) (Y₂ t) t := by
  have hbr : p₁ * Y₁' + t * (h' * Y₁') = 0 := by linear_combination Y₁' * hfoc
  refine ⟨hbr, ?_⟩
  have e : (fun s => p₁ * Y₁ s + s * Y₂ s) = fun s => p₁ * Y₁ s + s * h (Y₁ s) := by
    funext s; rw [hY₂]
  rw [e]
  have := (hY₁.const_mul p₁).add ((hasDerivAt_id t).mul (hh.comp t hY₁))
  refine this.congr_deriv ?_
  simp only [id, Function.comp_apply, hY₂]
  linarith

/-- Non-vacuity of `twoSector_invisibleHand`: in MWG's Leontief model with endowments `(3, 3)` and
prices `(3, 3)`, the competitive outputs `(1, 1)` give `G = 6`. -/
theorem twoSector_gdp_instance : twoSectorGDP (twoSectorPPS leontiefModel.f 3 3) ![3, 3] = 6 := by
  have h := leontief_instances.2.2.1
  rw [twoSector_gdp_eq_competitive (fun i => by fin_cases i <;> norm_num)
    leontiefModel_isModel.f_nonneg h]
  rw [TwoByTwo.dot_two]
  norm_num [leontiefModel]

/-- The triangle `{y ≥ 0 : y₁ + y₂ ≤ 1}` (the Ricardian set with `a₁ = a₂ = L = 1`), used for
instances. -/
def twoSectorExampleTriangle : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1}

/-- The frontier of `twoSectorExampleTriangle` is `h(y₁) = 1 - y₁` on `[0, 1]`. -/
theorem twoSectorExampleTriangle_ppf {y₁ : ℝ} (h0 : 0 ≤ y₁) (h1 : y₁ ≤ 1) :
    twoSectorPPF twoSectorExampleTriangle y₁ = 1 - y₁ := by
  have e : {y₂ | ![y₁, y₂] ∈ twoSectorExampleTriangle} = Set.Icc 0 (1 - y₁) := by
    ext y₂
    simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_Icc]
    constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h3⟩; exact ⟨h0, h2, by linarith⟩
  rw [twoSectorPPF, e, csSup_Icc (by linarith)]

/-- Non-vacuity of `twoSectorPPF_concaveOn` and `equation_1_3`: the triangle is convex with
bounded sections; at `p = (1, 1)` the point `(1/2, 1/2)` maximises GDP, `1/2` is interior to the
frontier's domain, and `h'(1/2) = -1 = -p₁/p₂`. -/
theorem twoSector_ppf_instance :
    Convex ℝ twoSectorExampleTriangle ∧
      (∀ y₁, BddAbove {y₂ | ![y₁, y₂] ∈ twoSectorExampleTriangle}) ∧
      ![1 / 2, 1 / 2] ∈ twoSectorExampleTriangle ∧
      (∀ y' ∈ twoSectorExampleTriangle, ![1, 1] ⬝ᵥ y' ≤ ![1, 1] ⬝ᵥ ![1 / 2, 1 / 2]) ∧
      {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ twoSectorExampleTriangle} ∈ 𝓝 (1 / 2 : ℝ) ∧
      HasDerivAt (twoSectorPPF twoSectorExampleTriangle) (-1) (1 / 2) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ⊆ {y₁ : ℝ | ∃ y₂, ![y₁, y₂] ∈ twoSectorExampleTriangle} := by
    intro y₁ hy
    refine ⟨0, ?_⟩
    simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨hy.1.le, le_rfl, by linarith [hy.2]⟩
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, fun y₁ => ⟨1, fun y₂ hy => ?_⟩, ?_, fun y' hy' => ?_,
    Filter.mem_of_superset hnhds hIoo, ?_⟩
  · rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
    simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith
  · simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hy
    linarith [hy.1, hy.2.2]
  · simp only [twoSectorExampleTriangle, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · obtain ⟨-, -, h⟩ := hy'
    rw [TwoByTwo.dot_two, TwoByTwo.dot_two]
    norm_num
    linarith
  · have h : HasDerivAt (fun y₁ : ℝ => 1 - y₁) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y₁ hy
    exact twoSectorExampleTriangle_ppf hy.1.le hy.2.le

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Determination of factor prices (Feenstra, Ch. 1, pp. 9–13)

In the 2 × 2 model `M` with `M.IsModel`; "no factor intensity reversal" is `twoSectorNoFIR M`:
one good is labour intensive at every factor price vector (MWG's `M.FactorIntensity` for good 1,
or the same for good 2, handled through the relabelled model `twoSectorSwapGoods`), under which
the unit-cost curves cross at most once (MWG, footnote 14).

* **Lemma (factor price insensitivity)**, p. 10: `factorPriceInsensitivity` (each price vector
  `(p₁, p₂)` corresponds to at most one `(w, r)` at which both zero-profit conditions hold) and
  `factorPriceInsensitivity_endowments` (equilibria with both goods produced at the same prices
  have the same factor prices, whatever the endowments). Both hypotheses are needed for the
  argument; `factorPriceInsensitivity_needs_both_goods` shows that with only one good produced
  the factor prices are not pinned down by `(p₁, p₂)` (MWG's Leontief model).
* **Factor price equalization theorem** (Samuelson 1949), p. 13: `factorPriceEqualization`, with
  the instance `factorPriceEqualization_instance`.
* The one-sector contrast, pp. 10 and 13: `oneSector_wage_strictAntiOn` (with diminishing marginal
  product `f_LL < 0` the wage `w = p f_L` falls as labour grows), with the Cobb–Douglas instance
  `oneSector_wage_instance`.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

variable {M : TwoByTwo}

/-- Feenstra, p. 10: no factor intensity reversals: one industry is the labour-intensive one at
every factor price vector, either good 1 (`a₁L/a₁K > a₂L/a₂K` everywhere, MWG's
`FactorIntensity`) or good 2. -/
def twoSectorNoFIR (M : TwoByTwo) : Prop :=
  M.FactorIntensity ∨ ∀ w, StrictlyPositive w → M.a 0 w 0 / M.a 0 w 1 < M.a 1 w 0 / M.a 1 w 1

/-- The 2 × 2 model with the two goods relabelled. -/
def twoSectorSwapGoods (M : TwoByTwo) : TwoByTwo where
  f := ![M.f 1, M.f 0]
  a := ![M.a 1, M.a 0]

/-- Relabelling the goods preserves the standing assumptions of the 2 × 2 model. -/
theorem twoSectorSwapGoods_isModel (hM : M.IsModel) : (twoSectorSwapGoods M).IsModel where
  f_nonneg j := by fin_cases j; exacts [hM.f_nonneg 1, hM.f_nonneg 0]
  hom j := by fin_cases j; exacts [hM.hom 1, hM.hom 0]
  a_mem j := by fin_cases j; exacts [hM.a_mem 1, hM.a_mem 0]
  a_min j := by fin_cases j; exacts [hM.a_min 1, hM.a_min 0]
  a_unique j := by fin_cases j; exacts [hM.a_unique 1, hM.a_unique 0]
  a_pos j := by fin_cases j; exacts [hM.a_pos 1, hM.a_pos 0]
  a_cont j := by fin_cases j; exacts [hM.a_cont 1, hM.a_cont 0]

/-- Feenstra, Lemma (factor price insensitivity), p. 10: with no factor intensity reversals, the
zero-profit conditions (1.7) at given prices `(p₁, p₂)` have at most one solution `(w, r) ≫ 0`
(MWG's `factor_price_equalization`, applied to the model or to its relabelling). -/
theorem factorPriceInsensitivity (hM : M.IsModel) (hNo : twoSectorNoFIR M) {p : Fin 2 → ℝ}
    {w r w' r' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r')
    (h : twoSectorZeroProfit M p w r) (h' : twoSectorZeroProfit M p w' r') : w = w' ∧ r = r' := by
  rcases hNo with hFI | hFI
  · have e := TwoByTwo.factor_price_equalization hM hFI (twoSector_factorPrices_pos hw hr)
      (twoSector_factorPrices_pos hw' hr') (fun j => (h j).symm) (fun j => (h' j).symm)
    exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩
  · have e := TwoByTwo.factor_price_equalization (twoSectorSwapGoods_isModel hM) hFI
      (p := ![p 1, p 0]) (twoSector_factorPrices_pos hw hr) (twoSector_factorPrices_pos hw' hr')
      (fun j => by fin_cases j; exacts [(h 1).symm, (h 0).symm])
      (fun j => by fin_cases j; exacts [(h' 1).symm, (h' 0).symm])
    exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩

/-- Feenstra, Lemma (factor price insensitivity), p. 10: so long as both goods are produced and
there are no factor intensity reversals, the factor prices of a competitive equilibrium depend
only on the product prices: two equilibria at the same prices `p`, for any endowments `(L, K)` and
`(L', K')`, have the same `(w, r)`. -/
theorem factorPriceInsensitivity_endowments (hM : M.IsModel) (hNo : twoSectorNoFIR M)
    {p y y' : Fin 2 → ℝ} {w r w' r' L K L' K' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w')
    (hr' : 0 < r') (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i)
    (h : IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]))
    (h' : IsFactorEqm M.f p ![L', K'] ![w', r'] (fun j => y' j • M.a j ![w', r'])) :
    w = w' ∧ r = r' :=
  factorPriceInsensitivity hM hNo hw hr hw' hr' ((equations_1_7_1_8 hM hw hr hy).1 h).1
    ((equations_1_7_1_8 hM hw' hr' hy').1 h').1

/-- Feenstra, p. 10, the hypothesis "both goods are produced" in the lemma is needed: in MWG's
Leontief model (`a₁ = (2, 1)`, `a₂ = (1, 2)`, no factor intensity reversal) at prices `(3, 3)` and
endowments `(2, 1)`, specialising in good 1 (`y = (1, 0)`) is an equilibrium both at
`(w, r) = (1, 1)` and at `(w, r) = (1/2, 2)`. -/
theorem factorPriceInsensitivity_needs_both_goods :
    twoSectorNoFIR leontiefModel ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![2, 1] ![1, 1]
        (fun j => (![1, 0] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![2, 1] ![1 / 2, 2]
        (fun j => (![1, 0] : Fin 2 → ℝ) j • leontiefModel.a j ![1 / 2, 2]) ∧
      (![1, 1] : Fin 2 → ℝ) ≠ ![1 / 2, 2] := by
  have hc : ∀ (w : Fin 2 → ℝ) (j : Fin 2), leontiefModel.c j w =
      w 0 * ![![2, 1], ![1, 2]] j 0 + w 1 * ![![2, 1], ![1, 2]] j 1 := fun w j => by
    rw [TwoByTwo.c, TwoByTwo.dot_two]; rfl
  refine ⟨Or.inl leontiefModel_factorIntensity, ?_, ?_, ?_⟩
  · rw [TwoByTwo.exercise_15_D_6a leontiefModel_isModel]
    refine ⟨fun l => by fin_cases l <;> norm_num, ![1, 0], fun j => by fin_cases j <;> norm_num,
      fun j => ?_, fun j hj => ?_, fun j => rfl, ?_⟩
    · fin_cases j <;> norm_num [hc]
    · fin_cases j
      · norm_num [hc]
      · norm_num at hj
    · funext l
      fin_cases l <;> norm_num [leontiefModel, Fin.sum_univ_two]
  · rw [TwoByTwo.exercise_15_D_6a leontiefModel_isModel]
    refine ⟨fun l => by fin_cases l <;> norm_num, ![1, 0], fun j => by fin_cases j <;> norm_num,
      fun j => ?_, fun j hj => ?_, fun j => rfl, ?_⟩
    · fin_cases j <;> norm_num [hc]
    · fin_cases j
      · norm_num [hc]
      · norm_num at hj
    · funext l
      fin_cases l <;> norm_num [leontiefModel, Fin.sum_univ_two]
  · intro h
    have := congrFun h 0
    norm_num at this

/-- Feenstra, **Factor Price Equalization Theorem** (Samuelson 1949), p. 13: two countries with
identical technologies `M` (and no factor intensity reversals), facing the same free-trade prices
`p`, each producing both goods in a competitive equilibrium with its own endowments, have equal
factor prices. -/
theorem factorPriceEqualization (hM : M.IsModel) (hNo : twoSectorNoFIR M)
    {p y yf : Fin 2 → ℝ} {w r wf rf L K Lf Kf : ℝ} (hw : 0 < w) (hr : 0 < r) (hwf : 0 < wf)
    (hrf : 0 < rf) (hy : ∀ i, 0 < y i) (hyf : ∀ i, 0 < yf i)
    (hhome : IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]))
    (hforeign : IsFactorEqm M.f p ![Lf, Kf] ![wf, rf] (fun j => yf j • M.a j ![wf, rf])) :
    w = wf ∧ r = rf :=
  factorPriceInsensitivity_endowments hM hNo hw hr hwf hrf hy hyf hhome hforeign

/-- Non-vacuity of `factorPriceEqualization` (MWG's Leontief model): at prices `(3, 3)` home, with
endowments `(3, 3)`, produces `(1, 1)` and foreign, with endowments `(4, 3)`, produces
`(5/3, 2/3)`, both at factor prices `(1, 1)`. -/
theorem factorPriceEqualization_instance :
    twoSectorNoFIR leontiefModel ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![3, 3] ![1, 1]
        (fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![4, 3] ![1, 1]
        (fun j => (![5 / 3, 2 / 3] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) := by
  obtain ⟨-, -, h1, h2⟩ := leontief_instances
  refine ⟨Or.inl leontiefModel_factorIntensity, h1, ?_⟩
  have e : (![3, 3] + ![1, 0] : Fin 2 → ℝ) = ![4, 3] := by
    funext l; fin_cases l <;> norm_num
  rw [e] at h2
  exact h2

/-- Feenstra, p. 10 (and p. 13): the contrast with a one-sector economy. If the marginal product
of labour `f_L(·, K)` has derivative `f_LL < 0` (diminishing marginal product) and `p > 0`, the
wage `w = p f_L` is strictly decreasing in the labour endowment. -/
theorem oneSector_wage_strictAntiOn {fL fLL : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hd : ∀ L, 0 < L → HasDerivAt fL (fLL L) L) (hneg : ∀ L, 0 < L → fLL L < 0) :
    StrictAntiOn (fun L => p * fL L) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun L hL => ((hd L hL).continuousAt.const_mul p).continuousWithinAt) fun L hL => ?_
  rw [interior_Ioi] at hL
  rw [((hd L hL).const_mul p).deriv]
  exact mul_neg_of_pos_of_neg hp (hneg L hL)

/-- Non-vacuity of `oneSector_wage_strictAntiOn`: for `f(L, K) = √(LK)` (constant returns), the
marginal product of labour is `f_L = √K/(2√L)`, with negative derivative `-√K/(4L√L)`. -/
theorem oneSector_wage_instance {K : ℝ} (hK : 0 < K) :
    (∀ L, 0 < L → HasDerivAt (fun L' => Real.sqrt (L' * K)) (Real.sqrt K / (2 * Real.sqrt L)) L) ∧
      (∀ L, 0 < L → HasDerivAt (fun L' => Real.sqrt K / (2 * Real.sqrt L'))
        (-(Real.sqrt K / (4 * L * Real.sqrt L))) L) ∧
      (∀ L, 0 < L → -(Real.sqrt K / (4 * L * Real.sqrt L)) < 0) := by
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun L hL => ?_⟩
  · have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have h := (Real.hasDerivAt_sqrt hL.ne').mul_const (Real.sqrt K)
    have e : (fun L' => Real.sqrt (L' * K)) =ᶠ[𝓝 L] fun L' => Real.sqrt L' * Real.sqrt K := by
      filter_upwards [Ioi_mem_nhds hL] with L' hL'
      exact Real.sqrt_mul hL'.le K
    refine (h.congr_of_eventuallyEq e).congr_deriv ?_
    field_simp
  · have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have h := (hasDerivAt_const L (Real.sqrt K)).div
      ((Real.hasDerivAt_sqrt hL.ne').const_mul 2) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt hL.le]
    ring
  · have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have : 0 < Real.sqrt K / (4 * L * Real.sqrt L) := by positivity
    linarith

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 1.1–1.4 (Feenstra, Ch. 1, pp. 29–30)

* **Problem 1.1**: `problem_1_1` (the set of outputs producible with full employment `v₁ + v₂ = V`
  is convex when `f₁, f₂` are concave, by the hint's allocation `λv₁ᵃ + (1 - λ)v₁ᵇ`).
* **Problem 1.2**: `problem_1_2_a` (for `f` homogeneous of degree one the marginal product `f_L` is
  homogeneous of degree zero), `problem_1_2_b` (`f_L(L/K, 1) = f_L(L, K)`), with the instance
  `problem_1_2_instance` (`f = √(LK)`).
* **Problem 1.3**: `problem_1_3_a` (Lagrangian first-order conditions: `f₁L = μ f₂L`,
  `f₁K = μ f₂K`), `problem_1_3_b` (the PPF slope `dy₁/dy₂ = -μ = -f₁L/f₂L = -f₁K/f₂K`), with the
  instances `problem_1_3_a_instance`, `problem_1_3_b_instance`.
* **Problem 1.4**, with `twoSectorGDPAlloc` the GDP function as a maximum over full-employment
  allocations: `problem_1_4_a` (`∂G/∂pᵢ = yᵢ`), `problem_1_4_b_labour` and
  `problem_1_4_b_capital` (`∂G/∂L = pᵢ f_iL = w`, `∂G/∂K = pᵢ f_iK = r`), with the instances
  `problem_1_4_a_instance`, `problem_1_4_b_instance`; `problem_1_4_c` (for a `C²` GDP function
  `∂²G/∂pᵢ∂L = ∂²G/∂L∂pᵢ`) and `problem_1_4_c_reciprocity` (`∂yᵢ/∂L = ∂w/∂pᵢ`: the Rybczynski
  and Stolper–Samuelson derivatives coincide), with the instance `problem_1_4_c_instance`.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

/-- Feenstra, Problem 1.1, p. 29: outputs producible with full employment of the endowment `V`,
`v₁ + v₂ = V` with `vᵢ ≥ 0` and `yᵢ ≤ fᵢ(vᵢ)`. -/
def twoSectorPPSFullEmployment (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (V : Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) :=
  {y | ∃ v : Fin 2 → Fin 2 → ℝ, (∀ i, v i ∈ nonnegOrthant 2) ∧ v 0 + v 1 = V ∧
    ∀ i, y i ≤ f i (v i)}

/-- Feenstra, Problem 1.1, p. 29: with concave production functions the set of outputs that can be
produced with full employment is convex: allocate `λv₁ᵃ + (1 - λ)v₁ᵇ` to industry 1 and
`λv₂ᵃ + (1 - λ)v₂ᵇ` to industry 2. -/
theorem problem_1_1 {f : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hfc : ∀ i, ConcaveOn ℝ (nonnegOrthant 2) (f i)) (V : Fin 2 → ℝ) :
    Convex ℝ (twoSectorPPSFullEmployment f V) := by
  rintro ya ⟨va, hva, hsa, hya⟩ yb ⟨vb, hvb, hsb, hyb⟩ a b ha hb hab
  refine ⟨fun i => a • va i + b • vb i, fun i => (hfc i).1 (hva i) (hvb i) ha hb hab, ?_,
    fun i => ?_⟩
  · simp only
    rw [show a • va 0 + b • vb 0 + (a • va 1 + b • vb 1) = a • (va 0 + va 1) + b • (vb 0 + vb 1)
      by simp only [smul_add]; abel, hsa, hsb, ← add_smul, hab, one_smul]
  · have := (hfc i).2 (hva i) (hvb i) ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    nlinarith [hya i, hyb i]

/-- Feenstra, Problem 1.2(a), p. 29: if `f` is homogeneous of degree one on the positive quadrant,
`f(λL, λK) = λf(L, K)`, then differentiating in `L` shows that the marginal product `f_L` is
homogeneous of degree zero: `f_L(λL, λK) = f_L(L, K)`. -/
theorem problem_1_2_a {f fL : ℝ → ℝ → ℝ}
    (hom : ∀ t L K : ℝ, 0 < t → 0 < L → 0 < K → f (t * L) (t * K) = t * f L K)
    (hfL : ∀ L K : ℝ, 0 < L → 0 < K → HasDerivAt (fun L' => f L' K) (fL L K) L)
    {t L K : ℝ} (ht : 0 < t) (hL : 0 < L) (hK : 0 < K) : fL (t * L) (t * K) = fL L K := by
  have h1 : HasDerivAt (fun L' => f (t * L') (t * K)) (fL (t * L) (t * K) * t) L := by
    have := (hfL (t * L) (t * K) (mul_pos ht hL) (mul_pos ht hK)).comp L
      ((hasDerivAt_id L).const_mul t)
    rw [mul_one] at this
    exact this
  have h2 : HasDerivAt (fun L' => f (t * L') (t * K)) (t * fL L K) L := by
    refine ((hfL L K hL hK).const_mul t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hL] with L' hL'
    exact hom t L' K ht hL' hK
  have := h1.unique h2
  rw [mul_comm] at this
  exact mul_left_cancel₀ ht.ne' this

/-- Feenstra, Problem 1.2(b), p. 29: `f_L(L/K, 1) = f_L(L, K)` (take `λ = 1/K` in
`problem_1_2_a`). -/
theorem problem_1_2_b {f fL : ℝ → ℝ → ℝ}
    (hom : ∀ t L K : ℝ, 0 < t → 0 < L → 0 < K → f (t * L) (t * K) = t * f L K)
    (hfL : ∀ L K : ℝ, 0 < L → 0 < K → HasDerivAt (fun L' => f L' K) (fL L K) L)
    {L K : ℝ} (hL : 0 < L) (hK : 0 < K) : fL (L / K) 1 = fL L K := by
  have := problem_1_2_a hom hfL (inv_pos.2 hK) hL hK
  rwa [inv_mul_eq_div, inv_mul_cancel₀ hK.ne'] at this

/-- Non-vacuity of Problem 1.2: `f(L, K) = √(LK)` is homogeneous of degree one with marginal
product `f_L = √K/(2√L)`. -/
theorem problem_1_2_instance :
    (∀ t L K : ℝ, 0 < t → 0 < L → 0 < K →
        Real.sqrt ((t * L) * (t * K)) = t * Real.sqrt (L * K)) ∧
      ∀ L K : ℝ, 0 < L → 0 < K →
        HasDerivAt (fun L' => Real.sqrt (L' * K)) (Real.sqrt K / (2 * Real.sqrt L)) L := by
  refine ⟨fun t L K ht _ _ => ?_, fun L K hL hK => (oneSector_wage_instance hK).1 L hL⟩
  rw [show (t * L) * (t * K) = t ^ 2 * (L * K) by ring, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le]

/-- Feenstra, Problem 1.3(a), p. 29, the Lagrangian first-order conditions: if the allocation
`x₀ = (L₁, K₁)` maximises `y₁ = f₁(L₁, K₁)` (locally) subject to `f₂(L - L₁, K - K₁) = y₂`, both
production functions are strictly differentiable and `f₂L > 0`, then there is a multiplier `μ`
with `f₁L = μ f₂L` and `f₁K = μ f₂K` (marginal products evaluated at the two industries' inputs). -/
theorem problem_1_3_a {f₁ f₂ : ℝ × ℝ → ℝ} {f₁' f₂' : ℝ × ℝ →L[ℝ] ℝ} {V x₀ : ℝ × ℝ}
    (hmax : IsLocalMaxOn f₁ {x | f₂ (V - x) = f₂ (V - x₀)} x₀)
    (hf₁ : HasStrictFDerivAt f₁ f₁' x₀) (hf₂ : HasStrictFDerivAt f₂ f₂' (V - x₀))
    (hf₂L : 0 < f₂' (1, 0)) :
    ∃ μ : ℝ, f₁' (1, 0) = μ * f₂' (1, 0) ∧ f₁' (0, 1) = μ * f₂' (0, 1) := by
  have hφ : HasStrictFDerivAt (𝕜 := ℝ) (fun x : ℝ × ℝ => f₂ (V - x))
      (f₂'.comp (-(ContinuousLinearMap.id ℝ (ℝ × ℝ)))) x₀ := by
    have h := (hasStrictFDerivAt_const (𝕜 := ℝ) V x₀).sub (hasStrictFDerivAt_id x₀)
    have := hf₂.comp x₀ h
    simpa using this
  obtain ⟨a, b, hab, hsum⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inr hmax) hφ hf₁
  have hv : ∀ v : ℝ × ℝ, b * f₁' v = a * f₂' v := by
    intro v
    have := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F v) hsum
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, zero_apply] at this
    linarith
  have hb : b ≠ 0 := by
    intro hb0
    have h1 := hv (1, 0)
    rw [hb0, zero_mul] at h1
    have ha : a = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact h
      · exact absurd h hf₂L.ne'
    exact hab (by rw [ha, hb0]; rfl)
  refine ⟨a / b, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, hv]
  · rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, hv]

/-- Non-vacuity of `problem_1_3_a`: with `f₁ = f₂ = L + K` every allocation on the constraint
maximises `y₁`. -/
theorem problem_1_3_a_instance (V x₀ : ℝ × ℝ) :
    IsLocalMaxOn (fun x : ℝ × ℝ => x.1 + x.2)
        {x | (fun x : ℝ × ℝ => x.1 + x.2) (V - x) = (fun x : ℝ × ℝ => x.1 + x.2) (V - x₀)} x₀ ∧
      HasStrictFDerivAt (fun x : ℝ × ℝ => x.1 + x.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ ∧
      (0 : ℝ) < (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
  refine ⟨?_, hasStrictFDerivAt_fst.add hasStrictFDerivAt_snd, by simp⟩
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_
  simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at hx
  linarith

/-- Feenstra, Problem 1.3(b), p. 29, the slope of the PPF: let the efficient allocation
`X(y₂) = (L₁, K₁)` of industry 1 be differentiable in `y₂`, keep `f₂(L - L₁, K - K₁) = y₂`, and
satisfy the first-order conditions `f₁L = μ f₂L`, `f₁K = μ f₂K` at `y₂`. Then `y₁ = f₁(X(y₂))`
has `dy₁/dy₂ = -μ = -f₁L/f₂L = -f₁K/f₂K`: the slope is minus the ratio of marginal products. -/
theorem problem_1_3_b {f₁ f₂ : ℝ × ℝ → ℝ} {f₁' f₂' : ℝ × ℝ →L[ℝ] ℝ} {V X' : ℝ × ℝ}
    {X : ℝ → ℝ × ℝ} {y₂ μ : ℝ} (hX : HasDerivAt X X' y₂)
    (hcon : ∀ᶠ s in 𝓝 y₂, f₂ (V - X s) = s)
    (hf₁ : HasFDerivAt f₁ f₁' (X y₂)) (hf₂ : HasFDerivAt f₂ f₂' (V - X y₂))
    (hL : f₁' (1, 0) = μ * f₂' (1, 0)) (hK : f₁' (0, 1) = μ * f₂' (0, 1))
    (hf₂L : f₂' (1, 0) ≠ 0) (hf₂K : f₂' (0, 1) ≠ 0) :
    HasDerivAt (fun s => f₁ (X s)) (-μ) y₂ ∧ -μ = -(f₁' (1, 0) / f₂' (1, 0)) ∧
      -μ = -(f₁' (0, 1) / f₂' (0, 1)) := by
  have hdec : ∀ (F : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ), F v = v.1 * F (1, 0) + v.2 * F (0, 1) := by
    intro F v
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc1 : HasDerivAt (fun s => f₂ (V - X s)) (f₂' (-X')) y₂ := by
    exact hf₂.comp_hasDerivAt y₂ ((hasDerivAt_const y₂ V).sub hX) |>.congr_deriv (by
      rw [zero_sub])
  have hc2 : HasDerivAt (fun s => f₂ (V - X s)) 1 y₂ :=
    (hasDerivAt_id y₂).congr_of_eventuallyEq hcon
  have hone : f₂' X' = -1 := by
    have := hc1.unique hc2
    rw [map_neg] at this
    linarith
  have hH : HasDerivAt (fun s => f₁ (X s)) (f₁' X') y₂ := hf₁.comp_hasDerivAt y₂ hX
  have hval : f₁' X' = -μ := by
    rw [hdec f₁', hL, hK]
    rw [hdec f₂'] at hone
    linear_combination μ * hone
  refine ⟨hval ▸ hH, ?_, ?_⟩
  · rw [hL, mul_div_assoc, div_self hf₂L, mul_one]
  · rw [hK, mul_div_assoc, div_self hf₂K, mul_one]

/-- Non-vacuity of `problem_1_3_b`: `f₁ = f₂ = L + K`, `V = (L, K)`, `X(s) = (L + K - s, 0)`,
`μ = 1`, so `y₁ = L + K - y₂` with slope `-1`. -/
theorem problem_1_3_b_instance (V : ℝ × ℝ) (y₂ : ℝ) :
    HasDerivAt (fun s : ℝ => ((V.1 + V.2 - s, 0) : ℝ × ℝ)) ((-1, 0) : ℝ × ℝ) y₂ ∧
      (∀ s : ℝ, (fun x : ℝ × ℝ => x.1 + x.2) (V - ((V.1 + V.2 - s, 0) : ℝ × ℝ)) = s) ∧
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) =
        1 * (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
  refine ⟨?_, fun s => by simp; ring, by simp⟩
  have h1 : HasDerivAt (fun s : ℝ => V.1 + V.2 - s) (-1) y₂ := by
    simpa using (hasDerivAt_id y₂).const_sub (V.1 + V.2)
  exact h1.prodMk (hasDerivAt_const y₂ (0 : ℝ))

/-- Feenstra, Problem 1.4, p. 29: the GDP function `G(p, L, K)`, the maximum of
`p₁f₁(L₁, K₁) + p₂f₂(L₂, K₂)` over allocations with `L₁ + L₂ = L`, `K₁ + K₂ = K` (all
nonnegative). -/
noncomputable def twoSectorGDPAlloc (f : Fin 2 → ℝ → ℝ → ℝ) (p : Fin 2 → ℝ) (L K : ℝ) : ℝ :=
  sSup {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
    g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁)}

/-- Membership of an allocation's GDP in the set defining `twoSectorGDPAlloc`, as a lower bound. -/
theorem twoSectorGDPAlloc_ge {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ : ℝ}
    (hbdd : BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
      g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁)})
    (h0 : 0 ≤ L₁) (h1 : L₁ ≤ L) (h2 : 0 ≤ K₁) (h3 : K₁ ≤ K) :
    p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁) ≤ twoSectorGDPAlloc f p L K :=
  le_csSup hbdd ⟨L₁, K₁, h0, h1, h2, h3, rfl⟩

/-- Feenstra, Problem 1.4(a), p. 29: `∂G/∂pᵢ = yᵢ`. If the feasible allocation `(L₁, K₁)` attains
`G` at `(p, L, K)`, then any partial derivative of `G` in `pᵢ` equals the output
`yᵢ = (f₁(L₁, K₁), f₂(L - L₁, K - K₁))ᵢ`. -/
theorem problem_1_4_a {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ d : ℝ} (i : Fin 2)
    (hbdd : ∀ q : Fin 2 → ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
      g = q 0 * f 0 L₁ K₁ + q 1 * f 1 (L - L₁) (K - K₁)})
    (h0 : 0 ≤ L₁) (h1 : L₁ ≤ L) (h2 : 0 ≤ K₁) (h3 : K₁ ≤ K)
    (hopt : twoSectorGDPAlloc f p L K = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁))
    (hd : HasDerivAt (fun t => twoSectorGDPAlloc f (Function.update p i t) L K) d (p i)) :
    d = ![f 0 L₁ K₁, f 1 (L - L₁) (K - K₁)] i := by
  set y : Fin 2 → ℝ := ![f 0 L₁ K₁, f 1 (L - L₁) (K - K₁)] with hy
  have hval : ∀ q : Fin 2 → ℝ, q 0 * f 0 L₁ K₁ + q 1 * f 1 (L - L₁) (K - K₁) = q ⬝ᵥ y := by
    intro q; rw [TwoByTwo.dot_two]; simp [hy]
  have hlin : HasDerivAt (fun t => Function.update p i t ⬝ᵥ y) (y i) (p i) := by
    have : (fun t => Function.update p i t ⬝ᵥ y) = fun t => p ⬝ᵥ y + (t - p i) * y i := by
      funext t; exact twoSector_update_dot p y i t
    rw [this]
    have := (((hasDerivAt_id (p i)).sub_const (p i)).mul_const (y i)).const_add (p ⬝ᵥ y)
    simpa using this
  have hmin : IsLocalMin (fun t => twoSectorGDPAlloc f (Function.update p i t) L K -
      Function.update p i t ⬝ᵥ y) (p i) := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.update_eq_self, hopt, hval, sub_self, sub_nonneg]
    rw [← hval]
    exact twoSectorGDPAlloc_ge (hbdd _) h0 h1 h2 h3
  have := hmin.hasDerivAt_eq_zero (hd.sub hlin)
  linarith

/-- Feenstra, Problem 1.4(b), p. 29, labour: at an optimal allocation with both industries using
labour (`0 < L₁ < L`), the shadow value of labour `∂G/∂L` equals the value of the marginal product
of labour in each industry, `p₂f₂L = p₁f₁L`; under competition this is the wage `w`. -/
theorem problem_1_4_b_labour {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ dL f₁L f₂L : ℝ}
    (hbdd : ∀ L' : ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ K ∧
      g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L' - L₁) (K - K₁)})
    (h0 : 0 < L₁) (h1 : L₁ < L) (h2 : 0 ≤ K₁) (h3 : K₁ ≤ K)
    (hopt : twoSectorGDPAlloc f p L K = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁))
    (hd : HasDerivAt (fun L' => twoSectorGDPAlloc f p L' K) dL L)
    (hf₁ : HasDerivAt (fun t => f 0 t K₁) f₁L L₁)
    (hf₂ : HasDerivAt (fun t => f 1 t (K - K₁)) f₂L (L - L₁)) :
    dL = p 1 * f₂L ∧ dL = p 0 * f₁L := by
  constructor
  · -- move the extra labour into industry 2
    have hg : HasDerivAt (fun L' => p 0 * f 0 L₁ K₁ + p 1 * f 1 (L' - L₁) (K - K₁))
        (p 1 * f₂L) L := by
      have := (hf₂.comp L ((hasDerivAt_id L).sub_const L₁)).const_mul (p 1)
      simpa using this.const_add (p 0 * f 0 L₁ K₁)
    have hmin : IsLocalMin (fun L' => twoSectorGDPAlloc f p L' K -
        (p 0 * f 0 L₁ K₁ + p 1 * f 1 (L' - L₁) (K - K₁))) L := by
      filter_upwards [Ioi_mem_nhds h1] with L' hL'
      simp only [hopt, sub_self, sub_nonneg]
      exact twoSectorGDPAlloc_ge (hbdd L') h0.le hL'.le h2 h3
    have := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith
  · -- move the extra labour into industry 1
    have hg : HasDerivAt (fun L' => p 0 * f 0 (L₁ + (L' - L)) K₁ +
        p 1 * f 1 (L - L₁) (K - K₁)) (p 0 * f₁L) L := by
      have hin : HasDerivAt (fun L' : ℝ => L₁ + (L' - L)) 1 L := by
        simpa using ((hasDerivAt_id L).sub_const L).const_add L₁
      have hf₁' : HasDerivAt (fun t => f 0 t K₁) f₁L (L₁ + (L - L)) := by
        rwa [sub_self, add_zero]
      have h := hf₁'.comp L hin
      exact ((h.const_mul (p 0)).add_const (p 1 * f 1 (L - L₁) (K - K₁))).congr_deriv
        (by rw [mul_one])
    have hmin : IsLocalMin (fun L' => twoSectorGDPAlloc f p L' K -
        (p 0 * f 0 (L₁ + (L' - L)) K₁ + p 1 * f 1 (L - L₁) (K - K₁))) L := by
      filter_upwards [Ioi_mem_nhds (show L - L₁ < L by linarith)] with L' hL'
      simp only [Set.mem_Ioi] at hL'
      have hfeas := twoSectorGDPAlloc_ge (hbdd L') (L₁ := L₁ + (L' - L)) (K₁ := K₁)
        (by linarith) (by linarith) h2 h3
      have e : L' - (L₁ + (L' - L)) = L - L₁ := by ring
      rw [e] at hfeas
      simp only [sub_self, add_zero, hopt, sub_nonneg]
      exact hfeas
    have h0' := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith

/-- Feenstra, Problem 1.4(b), p. 29, capital: with `0 < K₁ < K` at the optimum, `∂G/∂K` equals
`p₂f₂K = p₁f₁K`, the rental `r`. -/
theorem problem_1_4_b_capital {f : Fin 2 → ℝ → ℝ → ℝ} {p : Fin 2 → ℝ} {L K L₁ K₁ dK f₁K f₂K : ℝ}
    (hbdd : ∀ K' : ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L ∧ 0 ≤ K₁ ∧ K₁ ≤ K' ∧
      g = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K' - K₁)})
    (h0 : 0 ≤ L₁) (h1 : L₁ ≤ L) (h2 : 0 < K₁) (h3 : K₁ < K)
    (hopt : twoSectorGDPAlloc f p L K = p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K - K₁))
    (hd : HasDerivAt (fun K' => twoSectorGDPAlloc f p L K') dK K)
    (hf₁ : HasDerivAt (fun t => f 0 L₁ t) f₁K K₁)
    (hf₂ : HasDerivAt (fun t => f 1 (L - L₁) t) f₂K (K - K₁)) :
    dK = p 1 * f₂K ∧ dK = p 0 * f₁K := by
  constructor
  · have hg : HasDerivAt (fun K' => p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K' - K₁))
        (p 1 * f₂K) K := by
      have := (hf₂.comp K ((hasDerivAt_id K).sub_const K₁)).const_mul (p 1)
      simpa using this.const_add (p 0 * f 0 L₁ K₁)
    have hmin : IsLocalMin (fun K' => twoSectorGDPAlloc f p L K' -
        (p 0 * f 0 L₁ K₁ + p 1 * f 1 (L - L₁) (K' - K₁))) K := by
      filter_upwards [Ioi_mem_nhds h3] with K' hK'
      simp only [hopt, sub_self, sub_nonneg]
      exact twoSectorGDPAlloc_ge (hbdd K') h0 h1 h2.le hK'.le
    have := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith
  · have hg : HasDerivAt (fun K' => p 0 * f 0 L₁ (K₁ + (K' - K)) +
        p 1 * f 1 (L - L₁) (K - K₁)) (p 0 * f₁K) K := by
      have hin : HasDerivAt (fun K' : ℝ => K₁ + (K' - K)) 1 K := by
        simpa using ((hasDerivAt_id K).sub_const K).const_add K₁
      have hf₁' : HasDerivAt (fun t => f 0 L₁ t) f₁K (K₁ + (K - K)) := by
        rwa [sub_self, add_zero]
      have h := hf₁'.comp K hin
      exact ((h.const_mul (p 0)).add_const (p 1 * f 1 (L - L₁) (K - K₁))).congr_deriv
        (by rw [mul_one])
    have hmin : IsLocalMin (fun K' => twoSectorGDPAlloc f p L K' -
        (p 0 * f 0 L₁ (K₁ + (K' - K)) + p 1 * f 1 (L - L₁) (K - K₁))) K := by
      filter_upwards [Ioi_mem_nhds (show K - K₁ < K by linarith)] with K' hK'
      simp only [Set.mem_Ioi] at hK'
      have hfeas := twoSectorGDPAlloc_ge (hbdd K') (L₁ := L₁) (K₁ := K₁ + (K' - K))
        h0 h1 (by linarith) (by linarith)
      have e : K' - (K₁ + (K' - K)) = K - K₁ := by ring
      rw [e] at hfeas
      simp only [sub_self, add_zero, hopt, sub_nonneg]
      exact hfeas
    have h0' := hmin.hasDerivAt_eq_zero (hd.sub hg)
    linarith

/-- Non-vacuity of `problem_1_4_a`: with `f₁(L, K) = L`, `f₂(L, K) = K`, `L = K = 1` and
`p = (1, 1)`, the allocation `(L₁, K₁) = (1, 0)` is optimal, `G(p, 1, 1) = p₁ + p₂` for `p ≥ 0`,
and `∂G/∂p₁ = 1 = y₁`. -/
theorem problem_1_4_a_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L _ => L, fun _ K => K]
    (∀ q : Fin 2 → ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ 1 ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = q 0 * f 0 L₁ K₁ + q 1 * f 1 (1 - L₁) (1 - K₁)}) ∧
      twoSectorGDPAlloc f ![1, 1] 1 1 = (![1, 1] : Fin 2 → ℝ) 0 * f 0 1 0 +
        (![1, 1] : Fin 2 → ℝ) 1 * f 1 (1 - 1) (1 - 0) ∧
      HasDerivAt (fun t => twoSectorGDPAlloc f (Function.update ![1, 1] 0 t) 1 1) 1
        ((![1, 1] : Fin 2 → ℝ) 0) := by
  intro f
  have hset : ∀ q : Fin 2 → ℝ, {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ 1 ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = q 0 * f 0 L₁ K₁ + q 1 * f 1 (1 - L₁) (1 - K₁)} =
      {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ 1 ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
        g = q 0 * L₁ + q 1 * (1 - K₁)} := fun q => by simp [f]
  have hG : ∀ q : Fin 2 → ℝ, 0 ≤ q 0 → 0 ≤ q 1 → twoSectorGDPAlloc f q 1 1 = q 0 + q 1 := by
    intro q hq0 hq1
    rw [twoSectorGDPAlloc, hset]
    apply IsGreatest.csSup_eq
    refine ⟨⟨1, 0, by norm_num, le_rfl, le_rfl, by norm_num, by ring⟩, ?_⟩
    rintro _ ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
    nlinarith
  refine ⟨fun q => ?_, ?_, ?_⟩
  · rw [hset]
    refine ⟨|q 0| + |q 1|, ?_⟩
    rintro _ ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
    have e1 : q 0 * L₁ ≤ |q 0| := by
      calc q 0 * L₁ ≤ |q 0 * L₁| := le_abs_self _
        _ = |q 0| * L₁ := by rw [abs_mul, abs_of_nonneg a0]
        _ ≤ |q 0| * 1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
        _ = |q 0| := mul_one _
    have e2 : q 1 * (1 - K₁) ≤ |q 1| := by
      calc q 1 * (1 - K₁) ≤ |q 1 * (1 - K₁)| := le_abs_self _
        _ = |q 1| * (1 - K₁) := by rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - K₁ by linarith)]
        _ ≤ |q 1| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |q 1| := mul_one _
    linarith
  · rw [hG _ (by norm_num) (by norm_num)]
    simp [f]
  · have h : HasDerivAt (fun t : ℝ => t + 1) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)
    simp only [Matrix.cons_val_zero]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [hG _ (by simpa using ht.le) (by simp)]
    simp

/-- Non-vacuity of `problem_1_4_b_labour`: with `f₁ = f₂ = L + K`, `p = (1, 1)` and `K = 1`,
`G(p, L, 1) = L + 1` for `L ≥ 0`, every allocation is optimal (here `(L₁, K₁) = (1/2, 1/2)` at
`L = 1`), and `∂G/∂L = 1 = p₂f₂L = p₁f₁L`. -/
theorem problem_1_4_b_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L K => L + K, fun L K => L + K]
    (∀ L' : ℝ, BddAbove {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = (![1, 1] : Fin 2 → ℝ) 0 * f 0 L₁ K₁ + (![1, 1] : Fin 2 → ℝ) 1 * f 1 (L' - L₁) (1 - K₁)}) ∧
      twoSectorGDPAlloc f ![1, 1] 1 1 = (![1, 1] : Fin 2 → ℝ) 0 * f 0 (1 / 2) (1 / 2) +
        (![1, 1] : Fin 2 → ℝ) 1 * f 1 (1 - 1 / 2) (1 - 1 / 2) ∧
      HasDerivAt (fun L' => twoSectorGDPAlloc f ![1, 1] L' 1) 1 1 := by
  intro f
  have hset : ∀ L' : ℝ, {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧
      g = (![1, 1] : Fin 2 → ℝ) 0 * f 0 L₁ K₁ + (![1, 1] : Fin 2 → ℝ) 1 * f 1 (L' - L₁) (1 - K₁)} =
      {g | ∃ L₁ K₁ : ℝ, 0 ≤ L₁ ∧ L₁ ≤ L' ∧ 0 ≤ K₁ ∧ K₁ ≤ 1 ∧ g = L' + 1} := fun L' => by
    ext g
    simp only [Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
      exact ⟨L₁, K₁, a0, a1, b0, b1, by simp; ring⟩
    · rintro ⟨L₁, K₁, a0, a1, b0, b1, rfl⟩
      exact ⟨L₁, K₁, a0, a1, b0, b1, by simp; ring⟩
  have hG : ∀ L' : ℝ, 0 ≤ L' → twoSectorGDPAlloc f ![1, 1] L' 1 = L' + 1 := by
    intro L' hL'
    rw [twoSectorGDPAlloc, hset]
    apply IsGreatest.csSup_eq
    refine ⟨⟨0, 0, le_rfl, hL', le_rfl, by norm_num, rfl⟩, ?_⟩
    rintro _ ⟨L₁, K₁, -, -, -, -, rfl⟩
    exact le_rfl
  refine ⟨fun L' => ?_, ?_, ?_⟩
  · rw [hset]
    refine ⟨L' + 1, ?_⟩
    rintro _ ⟨L₁, K₁, -, -, -, -, rfl⟩
    exact le_rfl
  · rw [hG 1 (by norm_num)]
    simp [f]
    norm_num
  · have h : HasDerivAt (fun L' : ℝ => L' + 1) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with L' hL'
    exact hG L' hL'.le

/-- Feenstra, Problem 1.4(c), p. 30: for a GDP function `G(p, V)` (prices `p`, endowments `V`)
that is `C²` at `x`, the cross partials agree: `∂²G/∂pᵢ∂V_ℓ = ∂²G/∂V_ℓ∂pᵢ` (in Fréchet form,
differentiating the `pᵢ`-partial in the `V_ℓ` direction equals differentiating the `V_ℓ`-partial
in the `pᵢ` direction). -/
theorem problem_1_4_c {G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) (i l : Fin 2) :
    fderiv ℝ (fun z => fderiv ℝ G z (Pi.single i 1, 0)) x (0, Pi.single l 1) =
      fderiv ℝ (fun z => fderiv ℝ G z (0, Pi.single l 1)) x (Pi.single i 1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ v h, fderiv ℝ (fun z => fderiv ℝ G z v) x h = fderiv ℝ (fderiv ℝ G) x h v := by
    intro v h
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    rw [this.fderiv]
    simp
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  rw [key, key]
  exact hsymm _ _

/-- Feenstra, Problem 1.4(c), p. 30, interpretation: if `yᵢ(p, V) = ∂G/∂pᵢ` (Problem 1.4(a)) and
`w_ℓ(p, V) = ∂G/∂V_ℓ` (Problem 1.4(b)) near `x`, then `∂yᵢ/∂V_ℓ = ∂w_ℓ/∂pᵢ`: the Rybczynski
derivative (output response to an endowment) equals the Stolper–Samuelson derivative (factor
price response to a product price). -/
theorem problem_1_4_c_reciprocity {G : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    {y w : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) (i l : Fin 2)
    (hy : ∀ᶠ z in 𝓝 x, fderiv ℝ G z (Pi.single i 1, 0) = y z)
    (hw : ∀ᶠ z in 𝓝 x, fderiv ℝ G z (0, Pi.single l 1) = w z) :
    fderiv ℝ y x (0, Pi.single l 1) = fderiv ℝ w x (Pi.single i 1, 0) := by
  have h := problem_1_4_c hG i l
  rw [Filter.EventuallyEq.fderiv_eq hy, Filter.EventuallyEq.fderiv_eq hw] at h
  exact h

/-- Non-vacuity of Problem 1.4(c): `G(p, V) = p₁V₁` (a one-factor, linear economy) is `C²`. -/
theorem problem_1_4_c_instance (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ContDiffAt ℝ 2 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.1 0 * z.2 0) x := by
  have h1 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.1 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd
  exact (h1.mul h2).contDiffAt

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Jones' algebra: cost shares and employment shares (Feenstra, Chapter 1, pp. 13–17)

The algebra behind the comparative statics of the 2 × 2 model, in the cost shares `θᵢⱼ` and
the employment shares `λᵢⱼ` and the percentage changes ("hats"). The hats are plain real numbers
here; `StolperSamuelson.lean` and `Rybczynski.lean` show that they are exact logarithmic
derivatives along smooth paths and that the hypotheses below then hold.

* (1.10): the inverse of the cost-share matrix (`equation_1_10`, `equation_1_10_matrix`);
* (1.11): `|θ| = θ1L θ2K − θ1K θ2L = θ1L − θ2L = θ2K − θ1K` (`equation_1_11`);
* footnote 9: `L1/K1 > L2/K2 ⇔ θ1L > θ2L` at common factor prices (`footnote_9`), with the
  cost share `jonesCostShare`;
* (1.12a), (1.12b) (`equation_1_12a`, `equation_1_12b`) and the magnification effect (1.13)
  `ŵ > p̂1 > p̂2 > r̂` (`equation_1_13`), via "a price change is a weighted average of the factor
  price changes" (`jonesWeightedAverage_between`);
* (1.15) the inverse of the employment-share matrix (`equation_1_15`), (1.16)
  `|λ| = λ1L − λ1K = λ2K − λ2L` (`equation_1_16`), footnote 10 (`footnote_10`), and the
  Rybczynski magnification (1.17) `ŷ1 > L̂ > 0 > ŷ2` (`equation_1_17`, with the general form
  `ŷ1 > L̂ > K̂ > ŷ2` in `jonesMagnification_endowments`);
* the positivity of `θ1K` in (1.12a) is needed (`equation_1_12a_needs_capital_share`);
* numerical instances of the hypothesis bundles (`equation_1_13_instance`,
  `equation_1_17_instance`).
-/

namespace Feenstra.TwoSectorModels

/-- Feenstra, p. 14: the cost share of a factor in an industry, `θ = w a / (w a + r a')`, where
`w` is the price and `a` the unit requirement of the factor, and `r`, `a'` those of the other
factor. -/
noncomputable def jonesCostShare (w a r a' : ℝ) : ℝ := w * a / (w * a + r * a')

/-- Feenstra, p. 14: the two cost shares of an industry sum to one, `θiL + θiK = 1`. -/
theorem jonesCostShare_add {w r aL aK : ℝ} (hw : 0 < w) (hr : 0 < r) (haL : 0 < aL)
    (haK : 0 < aK) : jonesCostShare w aL r aK + jonesCostShare r aK w aL = 1 := by
  unfold jonesCostShare
  have : 0 < w * aL + r * aK := by positivity
  rw [add_comm (r * aK) (w * aL), ← add_div, div_self this.ne']

/-- Feenstra, p. 14: the cost shares lie strictly between zero and one. -/
theorem jonesCostShare_mem_Ioo {w r aL aK : ℝ} (hw : 0 < w) (hr : 0 < r) (haL : 0 < aL)
    (haK : 0 < aK) : 0 < jonesCostShare w aL r aK ∧ jonesCostShare w aL r aK < 1 := by
  unfold jonesCostShare
  have h1 : 0 < w * aL := by positivity
  have h2 : 0 < r * aK := by positivity
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Feenstra, (1.10), p. 14: the system `p̂1 = θ1L ŵ + θ1K r̂`, `p̂2 = θ2L ŵ + θ2K r̂` (1.9′)
has the unique solution `ŵ = (θ2K p̂1 − θ1K p̂2)/|θ|`, `r̂ = (θ1L p̂2 − θ2L p̂1)/|θ|` when
`|θ| = θ1L θ2K − θ1K θ2L ≠ 0`. -/
theorem equation_1_10 {θ1L θ1K θ2L θ2K : ℝ} (hθ : θ1L * θ2K - θ1K * θ2L ≠ 0)
    (p1 p2 wh rh : ℝ) :
    (p1 = θ1L * wh + θ1K * rh ∧ p2 = θ2L * wh + θ2K * rh) ↔
      (wh = (θ2K * p1 - θ1K * p2) / (θ1L * θ2K - θ1K * θ2L) ∧
        rh = (θ1L * p2 - θ2L * p1) / (θ1L * θ2K - θ1K * θ2L)) := by
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hθ, e1, e2]; ring
    · rw [eq_div_iff hθ, e1, e2]; ring
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hθ]; ring
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hθ]; ring

/-- Feenstra, (1.10), p. 14, in matrix form: `|θ|⁻¹ [[θ2K, −θ1K], [−θ2L, θ1L]]` is the inverse of
the cost-share matrix `[[θ1L, θ1K], [θ2L, θ2K]]`. -/
theorem equation_1_10_matrix {θ1L θ1K θ2L θ2K : ℝ} (hθ : θ1L * θ2K - θ1K * θ2L ≠ 0) :
    !![θ1L, θ1K; θ2L, θ2K] *
        ((θ1L * θ2K - θ1K * θ2L)⁻¹ • !![θ2K, -θ1K; -θ2L, θ1L]) = 1 := by
  rw [Matrix.mul_smul]
  have h : !![θ1L, θ1K; θ2L, θ2K] * !![θ2K, -θ1K; -θ2L, θ1L] =
      (θ1L * θ2K - θ1K * θ2L) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h, smul_smul, inv_mul_cancel₀ hθ, one_smul]

/-- Feenstra, (1.11), p. 14: with `θiL + θiK = 1`, the determinant of the cost-share matrix is
`|θ| = θ1L θ2K − θ1K θ2L = θ1L − θ2L = θ2K − θ1K`. -/
theorem equation_1_11 {θ1L θ1K θ2L θ2K : ℝ} (h1 : θ1L + θ1K = 1) (h2 : θ2L + θ2K = 1) :
    θ1L * θ2K - θ1K * θ2L = θ1L - θ2L ∧ θ1L - θ2L = θ2K - θ1K := by
  constructor
  · have e1 : θ1K = 1 - θ1L := by linarith
    have e2 : θ2K = 1 - θ2L := by linarith
    rw [e1, e2]; ring
  · linarith

/-- Feenstra, footnote 9, p. 14: at common factor prices `w, r > 0`, industry 1 is labour
intensive, `L1/K1 > L2/K2` (with `Li = yi aiL`, `Ki = yi aiK`), if and only if its labour cost
share is larger, `θ1L > θ2L`. -/
theorem footnote_9 {w r a1L a1K a2L a2K y1 y2 : ℝ} (hw : 0 < w) (hr : 0 < r) (h1L : 0 < a1L)
    (h1K : 0 < a1K) (h2L : 0 < a2L) (h2K : 0 < a2K) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    (y2 * a2L) / (y2 * a2K) < (y1 * a1L) / (y1 * a1K) ↔
      jonesCostShare w a2L r a2K < jonesCostShare w a1L r a1K := by
  unfold jonesCostShare
  rw [mul_div_mul_left _ _ hy1.ne', mul_div_mul_left _ _ hy2.ne', div_lt_div_iff₀ h2K h1K,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have hd : (0 : ℝ) < a1L * a2K - a2L * a1K := by linarith
    nlinarith [mul_pos hw hr, mul_pos (mul_pos hw hr) hd]
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have hd : (0 : ℝ) ≤ a2L * a1K - a1L * a2K := by linarith
    nlinarith [mul_pos hw hr, mul_nonneg (mul_pos hw hr).le hd]

/-- Feenstra, p. 15: since the cost shares sum to one, a price change `p̂ = θL ŵ + θK r̂` is a
weighted average of the factor price changes and lies strictly between them when `ŵ > r̂`
and both shares are positive. -/
theorem jonesWeightedAverage_between {θL θK wh rh : ℝ} (h : θL + θK = 1) (hL : 0 < θL)
    (hK : 0 < θK) (hwr : rh < wh) : rh < θL * wh + θK * rh ∧ θL * wh + θK * rh < wh := by
  have e : θK = 1 - θL := by linarith
  subst e
  constructor <;> nlinarith

/-- Feenstra, (1.12a), p. 14: if industry 1 is labour intensive (`|θ| = θ2K − θ1K > 0`) and
`p̂1 > p̂2`, then `ŵ = [(θ2K − θ1K) p̂1 + θ1K (p̂1 − p̂2)]/(θ2K − θ1K) > p̂1` (strict when
`θ1K > 0`). -/
theorem equation_1_12a {θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h1K : 0 < θ1K) (e1 : p1 = θ1L * wh + θ1K * rh)
    (e2 : p2 = θ2L * wh + θ2K * rh) (hp : p2 < p1) :
    wh = ((θ2K - θ1K) * p1 + θ1K * (p1 - p2)) / (θ2K - θ1K) ∧ p1 < wh := by
  have hdet : θ2K - θ1K ≠ 0 := by linarith
  have hsol := (equation_1_10 (by rw [(equation_1_11 h1 h2).1]; linarith) p1 p2 wh rh).1 ⟨e1, e2⟩
  refine ⟨?_, ?_⟩
  · rw [hsol.1, (equation_1_11 h1 h2).1, (equation_1_11 h1 h2).2]
    congr 1; ring
  · have hpos : 0 < θ2K - θ1K := by linarith
    have : wh = p1 + θ1K * (p1 - p2) / (θ2K - θ1K) := by
      rw [hsol.1, (equation_1_11 h1 h2).1, (equation_1_11 h1 h2).2]
      field_simp; ring
    rw [this]
    have : 0 < θ1K * (p1 - p2) / (θ2K - θ1K) := div_pos (mul_pos h1K (by linarith)) hpos
    linarith

/-- Feenstra, (1.12b), p. 14: in the same setting
`r̂ = [(θ1L − θ2L) p̂2 − θ2L (p̂1 − p̂2)]/(θ1L − θ2L) < p̂2` (strict when `θ2L > 0`). -/
theorem equation_1_12b {θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h2L : 0 < θ2L) (e1 : p1 = θ1L * wh + θ1K * rh)
    (e2 : p2 = θ2L * wh + θ2K * rh) (hp : p2 < p1) :
    rh = ((θ1L - θ2L) * p2 - θ2L * (p1 - p2)) / (θ1L - θ2L) ∧ rh < p2 := by
  have hsol := (equation_1_10 (by rw [(equation_1_11 h1 h2).1]; linarith) p1 p2 wh rh).1 ⟨e1, e2⟩
  have hpos : 0 < θ1L - θ2L := by linarith
  refine ⟨?_, ?_⟩
  · rw [hsol.2, (equation_1_11 h1 h2).1]
    congr 1; ring
  · have : rh = p2 - θ2L * (p1 - p2) / (θ1L - θ2L) := by
      rw [hsol.2, (equation_1_11 h1 h2).1]
      field_simp; ring
    rw [this]
    have : 0 < θ2L * (p1 - p2) / (θ1L - θ2L) := div_pos (mul_pos h2L (by linarith)) hpos
    linarith

/-- Feenstra, (1.13), p. 15 (Jones's magnification effect): if industry 1 is labour intensive,
`θ1L > θ2L`, the shares `θ1K, θ2L` are positive and `p̂1 > p̂2`, then `ŵ > p̂1 > p̂2 > r̂`. -/
theorem equation_1_13 {θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h1K : 0 < θ1K) (h2L : 0 < θ2L)
    (e1 : p1 = θ1L * wh + θ1K * rh) (e2 : p2 = θ2L * wh + θ2K * rh) (hp : p2 < p1) :
    p1 < wh ∧ p2 < p1 ∧ rh < p2 :=
  ⟨(equation_1_12a h1 h2 hθ h1K e1 e2 hp).2, hp, (equation_1_12b h1 h2 hθ h2L e1 e2 hp).2⟩

/-- Feenstra, (1.15), p. 17: the system `λ1L ŷ1 + λ2L ŷ2 = L̂`, `λ1K ŷ1 + λ2K ŷ2 = K̂` (1.14′)
has the unique solution `ŷ1 = (λ2K L̂ − λ2L K̂)/|λ|`, `ŷ2 = (λ1L K̂ − λ1K L̂)/|λ|` when
`|λ| = λ1L λ2K − λ2L λ1K ≠ 0`. -/
theorem equation_1_15 {lam1L lam2L lam1K lam2K : ℝ} (hlam : lam1L * lam2K - lam2L * lam1K ≠ 0)
    (y1 y2 Lh Kh : ℝ) :
    (lam1L * y1 + lam2L * y2 = Lh ∧ lam1K * y1 + lam2K * y2 = Kh) ↔
      (y1 = (lam2K * Lh - lam2L * Kh) / (lam1L * lam2K - lam2L * lam1K) ∧
        y2 = (lam1L * Kh - lam1K * Lh) / (lam1L * lam2K - lam2L * lam1K)) := by
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hlam, ← e1, ← e2]; ring
    · rw [eq_div_iff hlam, ← e1, ← e2]; ring
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hlam]; ring
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hlam]; ring

/-- Feenstra, (1.16), p. 17: with `λ1L + λ2L = 1` and `λ1K + λ2K = 1`, the determinant of the
employment-share matrix is `|λ| = λ1L λ2K − λ2L λ1K = λ1L − λ1K = λ2K − λ2L`. -/
theorem equation_1_16 {lam1L lam2L lam1K lam2K : ℝ} (hL : lam1L + lam2L = 1)
    (hK : lam1K + lam2K = 1) :
    lam1L * lam2K - lam2L * lam1K = lam1L - lam1K ∧ lam1L - lam1K = lam2K - lam2L := by
  constructor
  · have e1 : lam2L = 1 - lam1L := by linarith
    have e2 : lam2K = 1 - lam1K := by linarith
    rw [e1, e2]; ring
  · linarith

/-- Feenstra, footnote 10, p. 17: with `L = L1 + L2`, `K = K1 + K2` (all positive) and the
employment shares `λiL = Li/L`, `λiK = Ki/K`, `L1/K1 > L/K > L2/K2` if and only if
`λ1L > λ1K` and `λ2K > λ2L`. -/
theorem footnote_10 {L1 L2 K1 K2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hK1 : 0 < K1)
    (hK2 : 0 < K2) :
    ((L1 + L2) / (K1 + K2) < L1 / K1 ∧ L2 / K2 < (L1 + L2) / (K1 + K2)) ↔
      (K1 / (K1 + K2) < L1 / (L1 + L2) ∧ L2 / (L1 + L2) < K2 / (K1 + K2)) := by
  have hL : 0 < L1 + L2 := by linarith
  have hK : 0 < K1 + K2 := by linarith
  rw [div_lt_div_iff₀ hK hK1, div_lt_div_iff₀ hK2 hK, div_lt_div_iff₀ hK hL,
    div_lt_div_iff₀ hL hK]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- Feenstra, (1.14′)–(1.17), p. 17, general form of the Rybczynski magnification: if industry 1
is labour intensive, `λ1L > λ1K`, all four employment shares are positive and `L̂ > K̂`, then
`ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem jonesMagnification_endowments {lam1L lam2L lam1K lam2K y1 y2 Lh Kh : ℝ}
    (hL : lam1L + lam2L = 1) (hK : lam1K + lam2K = 1) (hlam : lam1K < lam1L) (h1L : 0 < lam1L)
    (h2L : 0 < lam2L) (h1K : 0 < lam1K)
    (h2K : 0 < lam2K) (e1 : lam1L * y1 + lam2L * y2 = Lh) (e2 : lam1K * y1 + lam2K * y2 = Kh)
    (hLK : Kh < Lh) : Lh < y1 ∧ Kh < Lh ∧ y2 < Kh := by
  -- `L̂ − K̂ = (λ1L − λ1K)(ŷ1 − ŷ2)`, so `ŷ1 > ŷ2`; then both hats are weighted averages.
  have hdiff : Lh - Kh = (lam1L - lam1K) * (y1 - y2) := by
    rw [← e1, ← e2]
    have : lam2L = 1 - lam1L := by linarith
    have : lam2K = 1 - lam1K := by linarith
    subst_vars; ring
  have hy : y2 < y1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have a1 := jonesWeightedAverage_between hL h1L h2L hy
  have a2 := jonesWeightedAverage_between hK h1K h2K hy
  rw [e1] at a1
  rw [e2] at a2
  exact ⟨a1.2, hLK, a2.1⟩

/-- Feenstra, (1.17), p. 17: if industry 1 is labour intensive (`λ1L > λ1K`), the shares are
positive, `L̂ > 0` and `K̂ = 0`, then `ŷ1 = λ2K L̂/(λ2K − λ2L) > L̂ > 0 > ŷ2 = −λ1K L̂/|λ|`. -/
theorem equation_1_17 {lam1L lam2L lam1K lam2K y1 y2 Lh : ℝ} (hL : lam1L + lam2L = 1)
    (hK : lam1K + lam2K = 1) (hlam : lam1K < lam1L) (h1L : 0 < lam1L) (h2L : 0 < lam2L)
    (h1K : 0 < lam1K)
    (h2K : 0 < lam2K) (e1 : lam1L * y1 + lam2L * y2 = Lh) (e2 : lam1K * y1 + lam2K * y2 = 0)
    (hLh : 0 < Lh) :
    y1 = lam2K / (lam2K - lam2L) * Lh ∧ y2 = -(lam1K / (lam1L * lam2K - lam2L * lam1K)) * Lh ∧
      Lh < y1 ∧ 0 < Lh ∧ y2 < 0 := by
  have hdet : lam1L * lam2K - lam2L * lam1K ≠ 0 := by
    rw [(equation_1_16 hL hK).1]; linarith
  have hsol := (equation_1_15 hdet y1 y2 Lh 0).1 ⟨e1, e2⟩
  have hm := jonesMagnification_endowments hL hK hlam h1L h2L h1K h2K e1 e2 hLh
  refine ⟨?_, ?_, hm.1, hLh, hm.2.2⟩
  · rw [hsol.1, (equation_1_16 hL hK).1, (equation_1_16 hL hK).2]
    ring
  · rw [hsol.2]
    ring

/-- Non-vacuity of (1.13): its hypotheses hold for the cost shares
`θ = ((2/3, 1/3), (1/3, 2/3))` with `ŵ = 1, r̂ = 0`, so `p̂ = (2/3, 1/3)`. -/
theorem equation_1_13_instance : ∃ θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ,
    θ1L + θ1K = 1 ∧ θ2L + θ2K = 1 ∧ θ2L < θ1L ∧ 0 < θ1K ∧ 0 < θ2L ∧
      p1 = θ1L * wh + θ1K * rh ∧ p2 = θ2L * wh + θ2K * rh ∧ p2 < p1 :=
  ⟨2 / 3, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 1 / 3, 1, 0, by norm_num⟩

/-- Non-vacuity of (1.17): its hypotheses hold for the employment shares
`λ1L = 2/3, λ2L = 1/3, λ1K = 1/3, λ2K = 2/3` with `L̂ = 1, K̂ = 0` and `ŷ = (2, −1)`. -/
theorem equation_1_17_instance : ∃ lam1L lam2L lam1K lam2K y1 y2 Lh : ℝ,
    lam1L + lam2L = 1 ∧ lam1K + lam2K = 1 ∧ lam1K < lam1L ∧ 0 < lam1L ∧ 0 < lam2L ∧
      0 < lam1K ∧ 0 < lam2K ∧ lam1L * y1 + lam2L * y2 = Lh ∧ lam1K * y1 + lam2K * y2 = 0 ∧
      0 < Lh :=
  ⟨2 / 3, 1 / 3, 1 / 3, 2 / 3, 2, -1, 1, by norm_num⟩

/-- The positivity of the capital share `θ1K` in (1.12a) is needed (the book leaves it
implicit): with `θ1 = (1, 0)`, `θ2 = (0, 1)`, `ŵ = 1`, `r̂ = 0`, industry 1 is labour intensive
and `p̂1 = 1 > p̂2 = 0`, but `ŵ = p̂1`, so the strict magnification `ŵ > p̂1` fails. -/
theorem equation_1_12a_needs_capital_share : ¬ ∀ θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ,
    θ1L + θ1K = 1 → θ2L + θ2K = 1 → θ2L < θ1L → p1 = θ1L * wh + θ1K * rh →
      p2 = θ2L * wh + θ2K * rh → p2 < p1 → p1 < wh := by
  intro h
  have := h 1 0 0 1 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Changes in endowments: Rybczynski (Feenstra, Chapter 1, pp. 16–21 and Problem 1.5)

At fixed product prices the factor prices, and so the unit requirements `a_iL, a_iK`, are fixed
(the factor price insensitivity lemma; in the model, `rybczynski_factorPrices_fixed`). The full
employment conditions (1.8) `a1L y1 + a2L y2 = L`, `a1K y1 + a2K y2 = K` are then linear in the
outputs, and the endowment comparative statics are proved as exact derivatives along a
differentiable path `s ↦ (L(s), K(s))` of endowments.

* (1.14): `a1L dy1 + a2L dy2 = dL`, `a1K dy1 + a2K dy2 = dK` (`equation_1_14`), and (1.14′)
  `λ1L ŷ1 + λ2L ŷ2 = L̂`, `λ1K ŷ1 + λ2K ŷ2 = K̂` with the employment shares `rybczynskiShare`
  (`equation_1_14_prime`, `rybczynskiShare_add`);
* (1.17) and its general form `ŷ1 > L̂ > K̂ > ŷ2` along the path (`equation_1_17_differential`,
  `rybczynski_differential`);
* the Rybczynski (1955) theorem in the model, global form with magnification, for labour
  (`rybczynski`, from MWG's `proposition_15_D_2` and `exercise_15_D_5`) and for capital
  (`rybczynski_capital`);
* (1.8′) and the cone of diversification: positive outputs solve (1.8′) exactly when `L/K` lies
  strictly between `a2L/a2K` and `a1L/a1K` (`equation_1_8_prime`), the outputs are unique
  (`equation_1_8_prime_unique`), and in the model's equilibrium only one good is produced
  outside the cone (`coneOfDiversification`, `coneOfDiversification_outside`);
* (1.18): the Rybczynski line for `ΔL` is straight with slope `dy2/dy1 = −a1K/a2K`
  (`equation_1_18`, `rybczynskiLine`), that for `ΔK` has slope `−a1L/a2L`
  (`rybczynskiLine_capital`), and the line meets the `y1` axis when `(L, K)` is on the ray of
  `(a1L, a1K)` (`rybczynskiLine_axis`);
* Problem 1.5, the part inside cone A: as capital grows, `y1` falls and `y2` rises linearly, and
  `y1` reaches zero at the cone's capital-intensive edge (`problem_1_5_coneA`);
* instances (`rybczynski_differential_instance`, `equation_1_8_prime_instance`,
  `rybczynski_instance`).
-/

namespace Feenstra.TwoSectorModels

open MWG.ConsumerChoice MWG.CompetitiveMarkets MWG.GeneralEquilibriumExamples Filter Topology

/-- Feenstra, p. 17: the employment share `λ = y a / V` of an industry with output `y` and unit
requirement `a` in the endowment `V` of a factor (`λiL = Li/L`). -/
noncomputable def rybczynskiShare (y a V : ℝ) : ℝ := y * a / V

/-- Feenstra, p. 17: under full employment the employment shares of a factor sum to one,
`λ1L + λ2L = 1`. -/
theorem rybczynskiShare_add {y1 y2 a1 a2 V : ℝ} (hV : 0 < V) (hfe : a1 * y1 + a2 * y2 = V) :
    rybczynskiShare y1 a1 V + rybczynskiShare y2 a2 V = 1 := by
  rw [rybczynskiShare, rybczynskiShare, ← add_div, div_eq_one_iff_eq hV.ne']
  linarith

/-- The employment shares are positive. -/
theorem rybczynskiShare_pos {y a V : ℝ} (hy : 0 < y) (ha : 0 < a) (hV : 0 < V) :
    0 < rybczynskiShare y a V :=
  div_pos (mul_pos hy ha) hV

/-- Feenstra, (1.14), p. 16: at fixed unit requirements (fixed product prices) with
`|A| = a1L a2K − a2L a1K ≠ 0`, if the outputs satisfy full employment (1.8) near `t` along a
differentiable endowment path, then the outputs are differentiable with
`dy1 = (a2K dL − a2L dK)/|A|`, `dy2 = (a1L dK − a1K dL)/|A|`, and these solve
`a1L dy1 + a2L dy2 = dL`, `a1K dy1 + a2K dy2 = dK`. -/
theorem equation_1_14 {a1L a1K a2L a2K : ℝ} (hdet : a1L * a2K - a2L * a1K ≠ 0)
    {L K y1 y2 : ℝ → ℝ} {L' K' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) :
    HasDerivAt y1 ((a2K * L' - a2L * K') / (a1L * a2K - a2L * a1K)) t ∧
      HasDerivAt y2 ((a1L * K' - a1K * L') / (a1L * a2K - a2L * a1K)) t ∧
      a1L * ((a2K * L' - a2L * K') / (a1L * a2K - a2L * a1K)) +
          a2L * ((a1L * K' - a1K * L') / (a1L * a2K - a2L * a1K)) = L' ∧
      a1K * ((a2K * L' - a2L * K') / (a1L * a2K - a2L * a1K)) +
          a2K * ((a1L * K' - a1K * L') / (a1L * a2K - a2L * a1K)) = K' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine HasDerivAt.congr_of_eventuallyEq
      (((hL.const_mul a2K).sub (hK.const_mul a2L)).div_const (a1L * a2K - a2L * a1K)) ?_
    refine hfe.mono fun s hs => ?_
    simp only [Pi.sub_apply]
    rw [eq_div_iff hdet, ← hs.1, ← hs.2]; ring
  · refine HasDerivAt.congr_of_eventuallyEq
      (((hK.const_mul a1L).sub (hL.const_mul a1K)).div_const (a1L * a2K - a2L * a1K)) ?_
    refine hfe.mono fun s hs => ?_
    simp only [Pi.sub_apply]
    rw [eq_div_iff hdet, ← hs.1, ← hs.2]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring

/-- Feenstra, (1.14′), p. 17 (Jones' algebra): along a differentiable endowment path with full
employment and positive outputs and endowments at `t`, the hats `ŷi = yi'/yi`, `L̂ = L'/L`,
`K̂ = K'/K` satisfy `λ1L ŷ1 + λ2L ŷ2 = L̂` and `λ1K ŷ1 + λ2K ŷ2 = K̂`, where `λiL = yi aiL/L`. -/
theorem equation_1_14_prime {a1L a1K a2L a2K : ℝ} {L K y1 y2 : ℝ → ℝ} {L' K' y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1 : HasDerivAt y1 y1' t)
    (hy2 : HasDerivAt y2 y2' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t)
    (hKt : 0 < K t) :
    rybczynskiShare (y1 t) a1L (L t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2L (L t) * (y2' / y2 t) = L' / L t ∧
      rybczynskiShare (y1 t) a1K (K t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2K (K t) * (y2' / y2 t) = K' / K t := by
  -- differentiate the two full employment identities
  have hdL : HasDerivAt L (a1L * y1' + a2L * y2') t :=
    HasDerivAt.congr_of_eventuallyEq ((hy1.const_mul a1L).add (hy2.const_mul a2L))
      (hfe.mono fun s hs => hs.1.symm)
  have hdK : HasDerivAt K (a1K * y1' + a2K * y2') t :=
    HasDerivAt.congr_of_eventuallyEq ((hy1.const_mul a1K).add (hy2.const_mul a2K))
      (hfe.mono fun s hs => hs.2.symm)
  rw [hL.unique hdL, hK.unique hdK]
  unfold rybczynskiShare
  constructor
  · field_simp
  · field_simp

/-- The key sign: with positive outputs, full employment and good 1 labour intensive
(`a2L/a2K < a1L/a1K`), industry 1 employs a larger share of labour than of capital,
`λ1K < λ1L`. -/
theorem rybczynskiShare_lt {a1L a1K a2L a2K y1 y2 L K : ℝ} (h1K : 0 < a1K) (h2K : 0 < a2K)
    (hFI : a2L / a2K < a1L / a1K) (hy1 : 0 < y1) (hy2 : 0 < y2) (hL : 0 < L) (hK : 0 < K)
    (hfeL : a1L * y1 + a2L * y2 = L) (hfeK : a1K * y1 + a2K * y2 = K) :
    rybczynskiShare y1 a1K K < rybczynskiShare y1 a1L L := by
  rw [div_lt_div_iff₀ h2K h1K] at hFI
  unfold rybczynskiShare
  rw [div_lt_div_iff₀ hK hL, ← hfeL, ← hfeK]
  nlinarith [mul_pos (mul_pos hy1 hy2) (by linarith : (0 : ℝ) < a1L * a2K - a2L * a1K)]

/-- Feenstra, (1.14′)–(1.17), p. 17, general Rybczynski magnification along an endowment path:
with good 1 labour intensive, positive requirements, outputs and endowments, and `L̂ > K̂`,
the outputs satisfy `ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem rybczynski_differential {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L K y1 y2 : ℝ → ℝ}
    {L' K' y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1 : HasDerivAt y1 y1' t)
    (hy2 : HasDerivAt y2 y2' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t)
    (hKt : 0 < K t) (hLK : K' / K t < L' / L t) :
    L' / L t < y1' / y1 t ∧ K' / K t < L' / L t ∧ y2' / y2 t < K' / K t := by
  obtain ⟨e1, e2⟩ := equation_1_14_prime hfe hL hK hy1 hy2 hy1t hy2t hLt hKt
  obtain ⟨fL, fK⟩ := hfe.self_of_nhds
  exact jonesMagnification_endowments (rybczynskiShare_add hLt fL) (rybczynskiShare_add hKt fK)
    (rybczynskiShare_lt h1K h2K hFI hy1t hy2t hLt hKt fL fK)
    (rybczynskiShare_pos hy1t h1L hLt) (rybczynskiShare_pos hy2t h2L hLt)
    (rybczynskiShare_pos hy1t h1K hKt) (rybczynskiShare_pos hy2t h2K hKt) e1 e2 hLK

/-- Feenstra, (1.17), p. 17, along an endowment path: if labour grows and capital is fixed
(`L̂ > 0 = K̂`), then `ŷ1 > L̂ > 0 > ŷ2`. -/
theorem equation_1_17_differential {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L y1 y2 : ℝ → ℝ} {K : ℝ}
    {L' y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hL : HasDerivAt L L' t) (hy1 : HasDerivAt y1 y1' t) (hy2 : HasDerivAt y2 y2' t)
    (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t) (hKt : 0 < K) (hL' : 0 < L') :
    L' / L t < y1' / y1 t ∧ 0 < L' / L t ∧ y2' / y2 t < 0 := by
  have h := rybczynski_differential (K := fun _ => K) (K' := 0) h1L h1K h2L h2K hFI hfe hL
    (hasDerivAt_const t K) hy1 hy2 hy1t hy2t hLt hKt (by simp only [zero_div]; positivity)
  simp only [zero_div] at h
  exact h

/-- Feenstra, p. 16: at fixed product prices the factor prices are fixed: two interior
equilibria of the model at the same product prices (with any endowments) have the same factor
prices, hence the same unit requirements `a_ij`. -/
theorem rybczynski_factorPrices_fixed {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V V' w w' q q' : Fin 2 → ℝ} (hw : StrictlyPositive w) (hw' : StrictlyPositive w')
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w))
    (h' : IsFactorEqm M.f p V' w' (fun j => q' j • M.a j w')) :
    w = w' ∧ ∀ j, M.a j w = M.a j w' := by
  obtain ⟨hpc, -⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  obtain ⟨hpc', -⟩ := (TwoByTwo.interior_eqm_iff hM hw' hq').1 h'
  have hww : w = w' := TwoByTwo.factor_price_equalization hM hFI hw hw'
    (fun j => (hpc j).symm) (fun j => (hpc' j).symm)
  exact ⟨hww, fun j => by rw [hww]⟩

/-- Feenstra, Rybczynski (1955) theorem, p. 18, global form in the model, with magnification:
at fixed product prices, raising the labour endowment from `L` to `L + δ` (capital fixed)
between interior equilibria leaves the factor prices unchanged and gives
`y1'/y1 > (L + δ)/L > 1 > y2'/y2`: the labour-intensive output rises proportionally more than
labour and the other output falls. -/
theorem rybczynski {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w w' q q' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : StrictlyPositive w)
    (hw' : StrictlyPositive w') (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w))
    (h' : IsFactorEqm M.f p (V + ![δ, 0]) w' (fun j => q' j • M.a j w')) :
    w = w' ∧ (V 0 + δ) / V 0 < q' 0 / q 0 ∧ 1 < (V 0 + δ) / V 0 ∧ q' 1 / q 1 < 1 := by
  have hww := (rybczynski_factorPrices_fixed hM hFI hw hw' hq hq' h h').1
  have hmag := TwoByTwo.exercise_15_D_5 hM hFI hδ hw hw' hq hq' h h'
  have hRyb := TwoByTwo.proposition_15_D_2 hM hFI hδ hw hw' hq hq' h h'
  obtain ⟨-, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  have hz := congrFun hsum 0
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
  have hV0 : 0 < V 0 := by
    rw [← hz]
    have := hM.a_pos 0 w 0 hw
    have := hM.a_pos 1 w 0 hw
    nlinarith [hq 0, hq 1]
  refine ⟨hww, hmag, ?_, ?_⟩
  · rw [lt_div_iff₀ hV0]; linarith
  · rw [div_lt_one (hq 1)]; exact hRyb.2

/-- Feenstra, Rybczynski (1955) theorem, p. 18, for capital: at fixed product prices, raising
the capital endowment by `δ > 0` (labour fixed) between interior equilibria raises the output
of the capital-intensive good 2 and lowers that of good 1. -/
theorem rybczynski_capital {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w w' q q' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : StrictlyPositive w)
    (hw' : StrictlyPositive w') (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w))
    (h' : IsFactorEqm M.f p (V + ![0, δ]) w' (fun j => q' j • M.a j w')) :
    q' 0 < q 0 ∧ q 1 < q' 1 := by
  obtain ⟨-, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  obtain ⟨-, hsum'⟩ := (TwoByTwo.interior_eqm_iff hM hw' hq').1 h'
  have hww := (rybczynski_factorPrices_fixed hM hFI hw hw' hq hq' h h').1
  subst hww
  have hdet := hFI.det_pos hM hw
  obtain ⟨c0, c1⟩ := TwoByTwo.outputs_cramer (a := fun j => M.a j w) hdet.ne' hsum
  obtain ⟨c0', c1'⟩ := TwoByTwo.outputs_cramer (a := fun j => M.a j w) hdet.ne' hsum'
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at c0' c1'
  have ha10 := hM.a_pos 1 w 0 hw
  have ha00 := hM.a_pos 0 w 0 hw
  constructor
  · rw [c0, c0', div_lt_div_iff_of_pos_right hdet]
    nlinarith
  · rw [c1, c1', div_lt_div_iff_of_pos_right hdet]
    nlinarith

/-- Feenstra, (1.8′), p. 18, and Figure 1.8: with positive capital requirements and good 1
labour intensive, the endowment `(L, K)` with `K > 0` is a positive combination
`y1 (a1L, a1K) + y2 (a2L, a2K)` of the requirement vectors if and only if it lies strictly inside
the cone of diversification, `a2L/a2K < L/K < a1L/a1K`. (Positivity of `a1L`, `a2L` and `L` is
not needed.) -/
theorem equation_1_8_prime {a1L a1K a2L a2K L K : ℝ} (h1K : 0 < a1K) (h2K : 0 < a2K)
    (hFI : a2L / a2K < a1L / a1K) (hK : 0 < K) :
    (∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ a1L * y1 + a2L * y2 = L ∧ a1K * y1 + a2K * y2 = K) ↔
      a2L / a2K < L / K ∧ L / K < a1L / a1K := by
  rw [div_lt_div_iff₀ h2K h1K] at hFI
  have hdet : 0 < a1L * a2K - a2L * a1K := by linarith
  rw [div_lt_div_iff₀ h2K hK, div_lt_div_iff₀ hK h1K]
  constructor
  · rintro ⟨y1, y2, hy1, hy2, e1, e2⟩
    rw [← e1, ← e2]
    constructor
    · nlinarith [mul_pos hy1 hdet]
    · nlinarith [mul_pos hy2 hdet]
  · rintro ⟨hlo, hhi⟩
    refine ⟨(a2K * L - a2L * K) / (a1L * a2K - a2L * a1K),
      (a1L * K - a1K * L) / (a1L * a2K - a2L * a1K), div_pos (by linarith) hdet,
      div_pos (by linarith) hdet, ?_, ?_⟩
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring

/-- Feenstra, p. 18: for any endowment the outputs solving (1.8′) are unique when
`|A| = a1L a2K − a2L a1K ≠ 0`. -/
theorem equation_1_8_prime_unique {a1L a1K a2L a2K L K : ℝ}
    (hdet : a1L * a2K - a2L * a1K ≠ 0) :
    ∃! y : ℝ × ℝ, a1L * y.1 + a2L * y.2 = L ∧ a1K * y.1 + a2K * y.2 = K := by
  refine ⟨((a2K * L - a2L * K) / (a1L * a2K - a2L * a1K),
    (a1L * K - a1K * L) / (a1L * a2K - a2L * a1K)), ⟨?_, ?_⟩, ?_⟩
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · rintro ⟨y1, y2⟩ ⟨e1, e2⟩
    simp only at e1 e2
    ext
    · simp only; rw [eq_div_iff hdet, ← e1, ← e2]; ring
    · simp only; rw [eq_div_iff hdet, ← e1, ← e2]; ring

/-- Feenstra, p. 19, the cone of diversification in the model's equilibrium (MWG's
Exercise 15.D.6(b)): if `ŵ` breaks even in both goods at prices `p` and `(w, q)` is an
equilibrium allowing specialisation with endowment `V ≫ 0`, both goods are produced if and
only if `V` lies strictly inside the cone spanned by `a₂(ŵ)` and `a₁(ŵ)`. -/
theorem coneOfDiversification {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w what q : Fin 2 → ℝ} (hwhat : StrictlyPositive what)
    (hc : ∀ j, M.c j what = p j) (hV : StrictlyPositive V) (hq : ∀ j, 0 ≤ q j)
    (hpc : ∀ j, p j ≤ M.c j w) (hqp : ∀ j, 0 < q j → p j = M.c j w)
    (hw : StrictlyPositive w) (hsum : ∑ j, q j • M.a j w = V) :
    (∀ j, 0 < q j) ↔ M.a 1 what 0 / M.a 1 what 1 < V 0 / V 1 ∧
      V 0 / V 1 < M.a 0 what 0 / M.a 0 what 1 :=
  TwoByTwo.exercise_15_D_6b hM hFI hwhat hc hV hq hpc hqp hw hsum

/-- Feenstra, p. 19: if the endowment lies outside the cone of diversification, exactly one good
is produced. -/
theorem coneOfDiversification_outside {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w what q : Fin 2 → ℝ} (hwhat : StrictlyPositive what)
    (hc : ∀ j, M.c j what = p j) (hV : StrictlyPositive V) (hq : ∀ j, 0 ≤ q j)
    (hpc : ∀ j, p j ≤ M.c j w) (hqp : ∀ j, 0 < q j → p j = M.c j w)
    (hw : StrictlyPositive w) (hsum : ∑ j, q j • M.a j w = V)
    (hout : ¬ (M.a 1 what 0 / M.a 1 what 1 < V 0 / V 1 ∧
      V 0 / V 1 < M.a 0 what 0 / M.a 0 what 1)) :
    (q 0 = 0 ∧ 0 < q 1) ∨ (0 < q 0 ∧ q 1 = 0) := by
  have hnot := mt (coneOfDiversification hM hFI hwhat hc hV hq hpc hqp hw hsum).1 hout
  have hz := congrFun hsum 0
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
  have hV0 := hV 0
  have ha0 := hM.a_pos 0 w 0 hw
  have ha1 := hM.a_pos 1 w 0 hw
  rcases eq_or_lt_of_le (hq 0) with h0 | h0 <;> rcases eq_or_lt_of_le (hq 1) with h1 | h1
  · rw [← h0, ← h1] at hz; simp at hz; linarith
  · exact Or.inl ⟨h0.symm, h1⟩
  · exact Or.inr ⟨h0, h1.symm⟩
  · exact absurd (fun j => by fin_cases j <;> assumption) hnot

/-- Feenstra, (1.18), p. 21: along a labour-endowment path with capital fixed and full
employment, `a1K dy1 + a2K dy2 = 0`, so the Rybczynski line for `ΔL` has slope
`dy2/dy1 = −a1K/a2K`, constant at fixed product prices. -/
theorem equation_1_18 {a1L a1K a2L a2K : ℝ} (h2K : 0 < a2K) {L y1 y2 : ℝ → ℝ} {K y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hy1 : HasDerivAt y1 y1' t) (hy2 : HasDerivAt y2 y2' t) :
    a1K * y1' + a2K * y2' = 0 ∧ y2' = -(a1K / a2K) * y1' := by
  have hdK : HasDerivAt (fun _ : ℝ => K) (a1K * y1' + a2K * y2') t :=
    HasDerivAt.congr_of_eventuallyEq ((hy1.const_mul a1K).add (hy2.const_mul a2K))
      (hfe.mono fun s hs => hs.2.symm)
  have h0 : a1K * y1' + a2K * y2' = 0 := hdK.unique (hasDerivAt_const t K)
  refine ⟨h0, ?_⟩
  field_simp
  linarith

/-- Feenstra, p. 20, the Rybczynski line is straight: any two output points supported by
endowments with the same capital stock (at the same unit requirements) satisfy
`y2 − y2⁰ = −(a1K/a2K)(y1 − y1⁰)`. -/
theorem rybczynskiLine {a1K a2K K y1 y2 y1₀ y2₀ : ℝ} (h2K : 0 < a2K)
    (h : a1K * y1 + a2K * y2 = K) (h₀ : a1K * y1₀ + a2K * y2₀ = K) :
    y2 - y2₀ = -(a1K / a2K) * (y1 - y1₀) := by
  field_simp
  linarith

/-- Feenstra, p. 20, the Rybczynski line for `ΔK`: with labour fixed, output points satisfy
`y2 − y2⁰ = −(a1L/a2L)(y1 − y1⁰)`. -/
theorem rybczynskiLine_capital {a1L a2L L y1 y2 y1₀ y2₀ : ℝ} (h2L : 0 < a2L)
    (h : a1L * y1 + a2L * y2 = L) (h₀ : a1L * y1₀ + a2L * y2₀ = L) :
    y2 - y2₀ = -(a1L / a2L) * (y1 - y1₀) := by
  field_simp
  linarith

/-- Feenstra, p. 21: the Rybczynski line for `ΔL` meets the `y1` axis when the endowment lies on
the ray of `(a1L, a1K)`: then `y2 = 0` and `y1 = K/a1K` (complete specialisation in good 1). -/
theorem rybczynskiLine_axis {a1L a1K a2L a2K L K y1 y2 : ℝ} (h1K : 0 < a1K)
    (hdet : a1L * a2K - a2L * a1K ≠ 0) (hray : L / K = a1L / a1K) (hK : 0 < K)
    (hfeL : a1L * y1 + a2L * y2 = L) (hfeK : a1K * y1 + a2K * y2 = K) :
    y2 = 0 ∧ y1 = K / a1K := by
  rw [div_eq_div_iff hK.ne' h1K.ne'] at hray
  have hy2 : y2 * (a1L * a2K - a2L * a1K) = 0 := by
    linear_combination a1L * hfeK - a1K * hfeL - hray
  have hy2' : y2 = 0 := by
    rcases mul_eq_zero.1 hy2 with h | h
    · exact h
    · exact absurd h hdet
  refine ⟨hy2', ?_⟩
  rw [eq_div_iff h1K.ne', ← hfeK, hy2']
  ring

/-- Feenstra, Problem 1.5, p. 30, the part inside cone A: at fixed unit requirements with good 1
labour intensive (`|A| > 0`) and labour `L` fixed, the outputs supporting `(L, K)` are
`y1(K) = (a2K L − a2L K)/|A|`, `y2(K) = (a1L K − a1K L)/|A|`; as capital grows `y1` falls and
`y2` rises at constant rates, and `y1` reaches zero when `K/L = a2K/a2L`, the cone's
capital-intensive edge, where the economy specialises in good 2. -/
theorem problem_1_5_coneA {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h2L : 0 < a2L)
    (hdet : 0 < a1L * a2K - a2L * a1K) (L K : ℝ) :
    (a1L * ((a2K * L - a2L * K) / (a1L * a2K - a2L * a1K)) +
        a2L * ((a1L * K - a1K * L) / (a1L * a2K - a2L * a1K)) = L ∧
      a1K * ((a2K * L - a2L * K) / (a1L * a2K - a2L * a1K)) +
        a2K * ((a1L * K - a1K * L) / (a1L * a2K - a2L * a1K)) = K) ∧
      HasDerivAt (fun k => (a2K * L - a2L * k) / (a1L * a2K - a2L * a1K))
        (-a2L / (a1L * a2K - a2L * a1K)) K ∧
      HasDerivAt (fun k => (a1L * k - a1K * L) / (a1L * a2K - a2L * a1K))
        (a1L / (a1L * a2K - a2L * a1K)) K ∧
      -a2L / (a1L * a2K - a2L * a1K) < 0 ∧ 0 < a1L / (a1L * a2K - a2L * a1K) ∧
      (a2K * L - a2L * (a2K * L / a2L)) / (a1L * a2K - a2L * a1K) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, div_neg_of_neg_of_pos (by linarith) hdet, div_pos h1L hdet, ?_⟩
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring
  · have := (((hasDerivAt_id K).const_mul a2L).const_sub (a2K * L)).div_const
      (a1L * a2K - a2L * a1K)
    simpa using this
  · have := (((hasDerivAt_id K).const_mul a1L).sub_const (a1K * L)).div_const
      (a1L * a2K - a2L * a1K)
    simpa using this
  · field_simp; ring

/-- Non-vacuity of the differential Rybczynski results, by applying (1.17) to a concrete path:
with `a1 = (2, 1)`, `a2 = (1, 2)`, capital `K = 3` and labour `L(s) = 3 + s`, the outputs
`y1(s) = 1 + 2s/3`, `y2(s) = 1 − s/3` satisfy full employment, and at `t = 0`
`ŷ1 = 2/3 > L̂ = 1/3 > 0 > ŷ2 = −1/3`. -/
theorem rybczynski_differential_instance :
    (1 : ℝ) / (3 + 0) < (2 / 3) / (1 + 2 * 0 / 3) ∧ (0 : ℝ) < 1 / (3 + 0) ∧
      (-(1 / 3) : ℝ) / (1 - 0 / 3) < 0 :=
  equation_1_17_differential (a1L := 2) (a1K := 1) (a2L := 1) (a2K := 2)
    (L := fun s => 3 + s) (y1 := fun s => 1 + 2 * s / 3) (y2 := fun s => 1 - s / 3) (K := 3)
    (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun s => ⟨by ring, by ring⟩)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add 3)
    (by simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const 3).const_add 1)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).div_const 3).const_sub 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity of (1.8′): with `a1 = (2, 1)`, `a2 = (1, 2)` the endowment `(3, 3)` is produced
with positive outputs `(1, 1)`, while `(3, 1)`, outside the cone (`L/K = 3 > a1L/a1K = 2`), is not
a positive combination of the requirement vectors. -/
theorem equation_1_8_prime_instance :
    (∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 2 * y1 + 1 * y2 = 3 ∧ 1 * y1 + 2 * y2 = 3) ∧
      ¬ (∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 2 * y1 + 1 * y2 = 3 ∧ 1 * y1 + 2 * y2 = 1) := by
  refine ⟨⟨1, 1, by norm_num⟩, ?_⟩
  rw [equation_1_8_prime (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity of the global Rybczynski theorems, by applying them in MWG's Leontief model at
`p = (3, 3)`, `w = (1, 1)`: raising labour from `(3, 3)` to `(4, 3)` moves outputs from `(1, 1)` to
`(5/3, 2/3)` (`y1'/y1 = 5/3 > L'/L = 4/3 > 1 > y2'/y2 = 2/3`), and raising capital to `(3, 4)`
moves them to `(2/3, 5/3)`. -/
theorem rybczynski_instance :
    ((![1, 1] : Fin 2 → ℝ) = ![1, 1] ∧
      ((![3, 3] : Fin 2 → ℝ) 0 + 1) / (![3, 3] : Fin 2 → ℝ) 0 <
        (![5 / 3, 2 / 3] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) 0 ∧
      1 < ((![3, 3] : Fin 2 → ℝ) 0 + 1) / (![3, 3] : Fin 2 → ℝ) 0 ∧
      (![5 / 3, 2 / 3] : Fin 2 → ℝ) 1 / (![1, 1] : Fin 2 → ℝ) 1 < 1) ∧
    ((![2 / 3, 5 / 3] : Fin 2 → ℝ) 0 < (![1, 1] : Fin 2 → ℝ) 0 ∧
      (![1, 1] : Fin 2 → ℝ) 1 < (![2 / 3, 5 / 3] : Fin 2 → ℝ) 1) := by
  have hw : StrictlyPositive (![1, 1] : Fin 2 → ℝ) := fun l => by fin_cases l <;> norm_num
  have hq : ∀ j, 0 < (![1, 1] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have hc1 : ∀ j, leontiefModel.c j ![1, 1] = ![3, 3] j := leontief_instances.1
  have hcap : IsFactorEqm leontiefModel.f ![3, 3] (![3, 3] + ![0, 1]) ![1, 1]
      (fun j => (![2 / 3, 5 / 3] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) := by
    refine (TwoByTwo.interior_eqm_iff (p := ![3, 3]) (zbar := ![3, 3] + ![0, 1])
      (q := ![2 / 3, 5 / 3]) leontiefModel_isModel hw
      (fun j => by fin_cases j <;> norm_num)).2 ⟨fun j => (hc1 j).symm, ?_⟩
    funext l
    fin_cases l <;> norm_num [leontiefModel, Fin.sum_univ_two]
  refine ⟨rybczynski leontiefModel_isModel leontiefModel_factorIntensity one_pos hw hw hq
    (fun j => by fin_cases j <;> norm_num) leontief_instances.2.2.1 leontief_instances.2.2.2,
    rybczynski_capital leontiefModel_isModel leontiefModel_factorIntensity one_pos hw hw hq
    (fun j => by fin_cases j <;> norm_num) leontief_instances.2.2.1 hcap⟩

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Factor price equalisation revisited: the FPE set (Feenstra, Chapter 1, pp. 22–23)

The integrated world equilibrium (Samuelson 1949, Dixit and Norman 1980): with factors mobile,
the world is one economy with endowment `V^w`, factor prices `w` and outputs equal to world
demands `Dᵢʷ`, so `V^w = A₁ + A₂` with `Aᵢ = aᵢ(w) Dᵢʷ`. In the model this is an interior factor
market equilibrium `IsFactorEqm M.f p V^w w (Dᵢ aᵢ(w))` of MWG's `TwoByTwo`. Home's endowment
`V` is measured from the origin `0`, foreign's `V^w − V` from `0* = V^w`.

* The FPE set is the parallelogram `0 A₁ 0* A₂` (`fpeSet`, its interior `fpeSetOpen`; vertices
  `fpeSet_vertices`, `0* = A₁ + A₂` in `fpeSet_world_endowment`).
* Linear algebra: `V` lies in the FPE set if and only if, at the integrated equilibrium's unit
  requirements, both countries' endowments are fully employed with nonnegative outputs
  (`fpeSet_iff`; positive outputs and the open set in `fpeSetOpen_iff`), and the two countries'
  outputs then add up to world demand (`fpeSet_outputs_add`).
* In the model (`factorPriceEqualization_revisited`): `V` lies in the open FPE set if and only if
  there are free-trade equilibria at the integrated equilibrium's product prices with both
  countries producing both goods; and in any such equilibria both countries have the integrated
  equilibrium's factor prices (FPE) and world outputs equal world demands
  (`factorPriceEqualization_fpeSet`). So outside the FPE set (point `B′` of Figure 1.11) at least
  one country must specialise.
* Instances in MWG's Leontief model (`factorPriceEqualization_revisited_instance`).

The demand side (that the integrated equilibrium's product prices still clear goods markets
with trade, given identical homothetic preferences) belongs to Chapter 2 and is not formalised
here.
-/

namespace Feenstra.TwoSectorModels

open MWG.ConsumerChoice MWG.CompetitiveMarkets MWG.GeneralEquilibriumExamples

/-- Feenstra, p. 23, Figure 1.11: the factor price equalisation set, the parallelogram
`0 A₁ 0* A₂` spanned by `A₁` and `A₂`: endowments `s₁ A₁ + s₂ A₂` with `0 ≤ sᵢ ≤ 1`. -/
def fpeSet (A₁ A₂ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {V | ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧ V = s₁ • A₁ + s₂ • A₂}

/-- The interior of the FPE parallelogram: `0 < sᵢ < 1`. -/
def fpeSetOpen (A₁ A₂ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {V | ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ 0 < s₂ ∧ s₂ < 1 ∧ V = s₁ • A₁ + s₂ • A₂}

/-- Feenstra, p. 23: the vertices `0`, `A₁`, `A₂` and `0* = A₁ + A₂` lie in the FPE set. -/
theorem fpeSet_vertices (A₁ A₂ : Fin 2 → ℝ) :
    0 ∈ fpeSet A₁ A₂ ∧ A₁ ∈ fpeSet A₁ A₂ ∧ A₂ ∈ fpeSet A₁ A₂ ∧ A₁ + A₂ ∈ fpeSet A₁ A₂ :=
  ⟨⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩,
    ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩,
    ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by simp⟩,
    ⟨1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by simp⟩⟩

/-- Feenstra, p. 23: in the integrated world equilibrium the world endowment (the foreign
origin `0*`) is `A₁ + A₂` with `Aᵢ = Dᵢʷ aᵢ`. -/
theorem fpeSet_world_endowment {a : Fin 2 → Fin 2 → ℝ} {D Vw : Fin 2 → ℝ}
    (hiwe : ∑ j, D j • a j = Vw) : Vw = D 0 • a 0 + D 1 • a 1 := by
  rw [← hiwe, Fin.sum_univ_two]

/-- A homogeneous 2 × 2 system with nonzero determinant has only the zero solution. -/
theorem fpeSet_det_eq_zero {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {u v : ℝ} (h0 : u * a 0 0 + v * a 1 0 = 0) (h1 : u * a 0 1 + v * a 1 1 = 0) :
    u = 0 ∧ v = 0 := by
  have hu : u * (a 0 0 * a 1 1 - a 1 0 * a 0 1) = 0 := by
    linear_combination a 1 1 * h0 - a 1 0 * h1
  have hv : v * (a 0 0 * a 1 1 - a 1 0 * a 0 1) = 0 := by
    linear_combination a 0 0 * h1 - a 0 1 * h0
  exact ⟨(mul_eq_zero.1 hu).resolve_right hdet, (mul_eq_zero.1 hv).resolve_right hdet⟩

/-- The coordinates of `∑ⱼ yⱼ aⱼ`. -/
theorem fpeSet_sum_apply (y : Fin 2 → ℝ) (a : Fin 2 → Fin 2 → ℝ) (l : Fin 2) :
    (∑ j, y j • a j) l = y 0 * a 0 l + y 1 * a 1 l := by
  simp [Fin.sum_univ_two]

/-- Feenstra, p. 23: if both countries' endowments are fully employed at the integrated
equilibrium's unit requirements, their outputs add up to world demand, `yᵢ + yᵢ* = Dᵢʷ`. -/
theorem fpeSet_outputs_add {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {D V y yf : Fin 2 → ℝ} (hy : ∑ j, y j • a j = V)
    (hyf : ∑ j, yf j • a j = D 0 • a 0 + D 1 • a 1 - V) : ∀ j, y j + yf j = D j := by
  have e : ∀ l, (y 0 + yf 0 - D 0) * a 0 l + (y 1 + yf 1 - D 1) * a 1 l = 0 := by
    intro l
    have h1 := congrFun hy l
    have h2 := congrFun hyf l
    rw [fpeSet_sum_apply] at h1 h2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    linear_combination h1 + h2
  obtain ⟨h0, h1⟩ := fpeSet_det_eq_zero hdet (e 0) (e 1)
  intro j
  fin_cases j
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

/-- Feenstra, p. 23 (Dixit–Norman), linear algebra: with world demands `D ≫ 0` and
`Aᵢ = Dᵢ aᵢ`, the home endowment `V` lies in the FPE parallelogram if and only if, at the unit
requirements `aᵢ`, both `V` and the foreign endowment `A₁ + A₂ − V` are fully employed with
nonnegative outputs. -/
theorem fpeSet_iff {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {D : Fin 2 → ℝ} (hD : ∀ j, 0 < D j) (V : Fin 2 → ℝ) :
    V ∈ fpeSet (D 0 • a 0) (D 1 • a 1) ↔ ∃ y yf : Fin 2 → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j, 0 ≤ yf j) ∧
      ∑ j, y j • a j = V ∧ ∑ j, yf j • a j = D 0 • a 0 + D 1 • a 1 - V := by
  constructor
  · rintro ⟨s₁, s₂, h1, h1', h2, h2', rfl⟩
    refine ⟨![s₁ * D 0, s₂ * D 1], ![(1 - s₁) * D 0, (1 - s₂) * D 1], fun j => ?_, fun j => ?_,
      ?_, ?_⟩
    · fin_cases j
      · exact mul_nonneg h1 (hD 0).le
      · exact mul_nonneg h2 (hD 1).le
    · fin_cases j
      · exact mul_nonneg (by linarith) (hD 0).le
      · exact mul_nonneg (by linarith) (hD 1).le
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨y, yf, hy, hyf, hsy, hsyf⟩
    have hadd := fpeSet_outputs_add hdet hsy hsyf
    refine ⟨y 0 / D 0, y 1 / D 1, div_nonneg (hy 0) (hD 0).le, ?_, div_nonneg (hy 1) (hD 1).le,
      ?_, ?_⟩
    · rw [div_le_one (hD 0)]; linarith [hadd 0, hyf 0]
    · rw [div_le_one (hD 1)]; linarith [hadd 1, hyf 1]
    · rw [← hsy]
      funext l
      rw [fpeSet_sum_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hD 0).ne'
      have := (hD 1).ne'
      field_simp

/-- Feenstra, p. 23, the open FPE set: `V` lies strictly inside the parallelogram if and only if
both countries' endowments are fully employed with positive outputs of both goods at the
integrated equilibrium's unit requirements. -/
theorem fpeSetOpen_iff {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {D : Fin 2 → ℝ} (hD : ∀ j, 0 < D j) (V : Fin 2 → ℝ) :
    V ∈ fpeSetOpen (D 0 • a 0) (D 1 • a 1) ↔ ∃ y yf : Fin 2 → ℝ, (∀ j, 0 < y j) ∧
      (∀ j, 0 < yf j) ∧ ∑ j, y j • a j = V ∧ ∑ j, yf j • a j = D 0 • a 0 + D 1 • a 1 - V := by
  constructor
  · rintro ⟨s₁, s₂, h1, h1', h2, h2', rfl⟩
    refine ⟨![s₁ * D 0, s₂ * D 1], ![(1 - s₁) * D 0, (1 - s₂) * D 1], fun j => ?_, fun j => ?_,
      ?_, ?_⟩
    · fin_cases j
      · exact mul_pos h1 (hD 0)
      · exact mul_pos h2 (hD 1)
    · fin_cases j
      · exact mul_pos (by linarith) (hD 0)
      · exact mul_pos (by linarith) (hD 1)
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨y, yf, hy, hyf, hsy, hsyf⟩
    have hadd := fpeSet_outputs_add hdet hsy hsyf
    refine ⟨y 0 / D 0, y 1 / D 1, div_pos (hy 0) (hD 0), ?_, div_pos (hy 1) (hD 1), ?_, ?_⟩
    · rw [div_lt_one (hD 0)]; linarith [hadd 0, hyf 0]
    · rw [div_lt_one (hD 1)]; linarith [hadd 1, hyf 1]
    · rw [← hsy]
      funext l
      rw [fpeSet_sum_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hD 0).ne'
      have := (hD 1).ne'
      field_simp

/-- Feenstra, factor price equalisation revisited, pp. 22–23: let `(p, w)` with outputs `D ≫ 0`
be an integrated world equilibrium with world endowment `V^w`. Home's endowment `V` lies in
the open FPE set `0 A₁ 0* A₂` (with `Aᵢ = Dᵢ aᵢ(w)`) if and only if, at the product prices `p`,
there are equilibria of home (endowment `V`) and foreign (endowment `V^w − V`) in which both
countries produce both goods. -/
theorem factorPriceEqualization_revisited {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {p Vw w D : Fin 2 → ℝ} (hw : StrictlyPositive w)
    (hD : ∀ j, 0 < D j) (hiwe : IsFactorEqm M.f p Vw w (fun j => D j • M.a j w))
    (V : Fin 2 → ℝ) :
    V ∈ fpeSetOpen (D 0 • M.a 0 w) (D 1 • M.a 1 w) ↔
      ∃ wh wf yh yf : Fin 2 → ℝ, StrictlyPositive wh ∧ StrictlyPositive wf ∧
        (∀ j, 0 < yh j) ∧ (∀ j, 0 < yf j) ∧
        IsFactorEqm M.f p V wh (fun j => yh j • M.a j wh) ∧
        IsFactorEqm M.f p (Vw - V) wf (fun j => yf j • M.a j wf) := by
  obtain ⟨hpc, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hD).1 hiwe
  have hVw := fpeSet_world_endowment hsum
  have hdet := (hFI.det_pos hM hw).ne'
  rw [fpeSetOpen_iff (a := fun j => M.a j w) hdet hD]
  constructor
  · rintro ⟨y, yf, hy, hyf, hsy, hsyf⟩
    refine ⟨w, w, y, yf, hw, hw, hy, hyf, (TwoByTwo.interior_eqm_iff hM hw hy).2 ⟨hpc, hsy⟩,
      (TwoByTwo.interior_eqm_iff hM hw hyf).2 ⟨hpc, by rw [hVw]; exact hsyf⟩⟩
  · rintro ⟨wh, wf, yh, yf, hwh, hwf, hyh, hyf, hh, hf⟩
    obtain ⟨hpch, hsumh⟩ := (TwoByTwo.interior_eqm_iff hM hwh hyh).1 hh
    obtain ⟨hpcf, hsumf⟩ := (TwoByTwo.interior_eqm_iff hM hwf hyf).1 hf
    have e1 : wh = w := TwoByTwo.factor_price_equalization hM hFI hwh hw
      (fun j => (hpch j).symm) (fun j => (hpc j).symm)
    have e2 : wf = w := TwoByTwo.factor_price_equalization hM hFI hwf hw
      (fun j => (hpcf j).symm) (fun j => (hpc j).symm)
    subst e1 e2
    exact ⟨yh, yf, hyh, hyf, hsumh, by rw [← hVw]; exact hsumf⟩

/-- Feenstra, p. 23: in any equilibria at the integrated equilibrium's product prices in which
both countries produce both goods, factor prices are equalised at the integrated equilibrium's
`w`, and the two countries' outputs add up to world demand, `yᵢ + yᵢ* = Dᵢʷ`. -/
theorem factorPriceEqualization_fpeSet {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {p Vw w D V wh wf yh yf : Fin 2 → ℝ} (hw : StrictlyPositive w)
    (hD : ∀ j, 0 < D j) (hiwe : IsFactorEqm M.f p Vw w (fun j => D j • M.a j w))
    (hwh : StrictlyPositive wh) (hwf : StrictlyPositive wf) (hyh : ∀ j, 0 < yh j)
    (hyf : ∀ j, 0 < yf j) (hh : IsFactorEqm M.f p V wh (fun j => yh j • M.a j wh))
    (hf : IsFactorEqm M.f p (Vw - V) wf (fun j => yf j • M.a j wf)) :
    wh = w ∧ wf = w ∧ ∀ j, yh j + yf j = D j := by
  obtain ⟨hpc, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hD).1 hiwe
  obtain ⟨hpch, hsumh⟩ := (TwoByTwo.interior_eqm_iff hM hwh hyh).1 hh
  obtain ⟨hpcf, hsumf⟩ := (TwoByTwo.interior_eqm_iff hM hwf hyf).1 hf
  have e1 : wh = w := TwoByTwo.factor_price_equalization hM hFI hwh hw
    (fun j => (hpch j).symm) (fun j => (hpc j).symm)
  have e2 : wf = w := TwoByTwo.factor_price_equalization hM hFI hwf hw
    (fun j => (hpcf j).symm) (fun j => (hpc j).symm)
  subst e1 e2
  refine ⟨rfl, rfl, fpeSet_outputs_add (hFI.det_pos hM hwh).ne' hsumh ?_⟩
  rw [← fpeSet_world_endowment hsum]
  exact hsumf

/-- Non-vacuity in MWG's Leontief model: `p = (3, 3)`, `w = (1, 1)` and world outputs
`D = (1, 1)` with `V^w = (3, 3)` form an integrated world equilibrium; the home endowment
`(3/2, 3/2)` lies in the open FPE set (so both countries can be diversified with equal factor
prices), while `(3, 1/10)` (a point like `B′`) lies outside the FPE set, so at these prices no
pair of equilibria has both countries producing both goods. -/
theorem factorPriceEqualization_revisited_instance :
    IsFactorEqm leontiefModel.f ![3, 3] ![3, 3] ![1, 1]
        (fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) ∧
      ![3 / 2, 3 / 2] ∈ fpeSetOpen ((![1, 1] : Fin 2 → ℝ) 0 • leontiefModel.a 0 ![1, 1])
        ((![1, 1] : Fin 2 → ℝ) 1 • leontiefModel.a 1 ![1, 1]) ∧
      ![3, 1 / 10] ∉ fpeSet ((![1, 1] : Fin 2 → ℝ) 0 • leontiefModel.a 0 ![1, 1])
        ((![1, 1] : Fin 2 → ℝ) 1 • leontiefModel.a 1 ![1, 1]) ∧
      ¬ ∃ wh wf yh yf : Fin 2 → ℝ, StrictlyPositive wh ∧ StrictlyPositive wf ∧
        (∀ j, 0 < yh j) ∧ (∀ j, 0 < yf j) ∧
        IsFactorEqm leontiefModel.f ![3, 3] ![3, 1 / 10] wh
          (fun j => yh j • leontiefModel.a j wh) ∧
        IsFactorEqm leontiefModel.f ![3, 3] (![3, 3] - ![3, 1 / 10]) wf
          (fun j => yf j • leontiefModel.a j wf) := by
  have hw : StrictlyPositive (![1, 1] : Fin 2 → ℝ) := fun l => by fin_cases l <;> norm_num
  have hD : ∀ j, 0 < (![1, 1] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have hiwe := leontief_instances.2.2.1
  have hout : ![3, 1 / 10] ∉ fpeSet ((![1, 1] : Fin 2 → ℝ) 0 • leontiefModel.a 0 ![1, 1])
      ((![1, 1] : Fin 2 → ℝ) 1 • leontiefModel.a 1 ![1, 1]) := by
    rintro ⟨s₁, s₂, h1, h1', h2, h2', hV⟩
    have e0 := congrFun hV 0
    have e1 := congrFun hV 1
    norm_num [leontiefModel] at e0 e1
    linarith
  refine ⟨hiwe, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, hout, ?_⟩
  · funext l
    fin_cases l <;> norm_num [leontiefModel]
  · intro hex
    have hin := (factorPriceEqualization_revisited leontiefModel_isModel
      leontiefModel_factorIntensity hw hD hiwe _).2 hex
    obtain ⟨s₁, s₂, h1, h1', h2, h2', hV⟩ := hin
    exact hout ⟨s₁, s₂, h1.le, h1'.le, h2.le, h2'.le, hV⟩

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Factor intensity reversals: which cone, which factor prices

Feenstra (2004), *Advanced International Trade*, Chapter 1, "Factor Intensity Reversals",
pp. 24–25 (Figures 1.6 and 1.12).

With a factor intensity reversal (FIR) the zero-profit conditions `c_i(w, r) = p_i`, `i = 1, 2`,
have two solutions `A = (w_A, r_A)` and `B = (w_B, r_B)`. At each solution every good has a
cost-minimising technique (input vector per unit of output): `a_i` at `A`, `b_i` at `B`. We use
only what cost minimisation gives: each technique breaks even at its own factor prices and
costs at least `p_i` at the other solution's factor prices (the other technique is feasible).

From these four inequalities alone we prove:

* `fir_factorPrices_opposite`: two distinct solutions have `w` and `r` moving in opposite
  directions (they lie on one downward-sloping iso-cost curve);
* `fir_cones_ordered`: if `w_A < w_B`, every technique at `A` is at least as labour-intensive as
  every technique at `B`, so cone `A` lies on the labour-abundant side of cone `B`
  (Figure 1.12);
* `fir_laborAbundant_lowWage` (the claim on pp. 24–25): an endowment in cone `A` that is more
  labour-abundant than some technique of cone `B` gets the low wage and the high rental,
  `w_A < w_B` and `r_A > r_B`; `fir_capitalAbundant_highWage` is the mirror statement for a
  capital-abundant endowment in cone `B`.

`fir_instance` shows that the hypotheses hold for the activity-analysis technology of
`FeenstraTwoSectorModels.FIROutputs` (Problem 1.5).
-/

namespace Feenstra.TwoSectorModels

/-- Helper for the FIR inequalities: cost minimisation at the second solution together with
zero profit at the first gives `(w_A − w_B) a_iL + (r_A − r_B) a_iK ≤ 0`. -/
theorem fir_revealed_le {wA rA wB rB aL aK p : ℝ} (hz : wA * aL + rA * aK = p)
    (hmin : p ≤ wB * aL + rB * aK) : (wA - wB) * aL + (rA - rB) * aK ≤ 0 := by
  nlinarith

/-- Feenstra, p. 24 (Figure 1.6): two distinct solutions `A ≠ B` of the zero-profit conditions,
each with its cost-minimising techniques, have factor prices moving in opposite directions:
`w_A < w_B ↔ r_B < r_A`. Only good 1's techniques are needed. -/
theorem fir_factorPrices_opposite {wA rA wB rB aL aK bL bK p : ℝ} (haL : 0 < aL) (haK : 0 < aK)
    (hbL : 0 < bL) (hbK : 0 < bK) (hzA : wA * aL + rA * aK = p) (hzB : wB * bL + rB * bK = p)
    (hminA : p ≤ wA * bL + rA * bK) (hminB : p ≤ wB * aL + rB * aK)
    (hne : (wA, rA) ≠ (wB, rB)) : (wA < wB ∧ rB < rA) ∨ (wB < wA ∧ rA < rB) := by
  have hE := fir_revealed_le hzA hminB
  have hF := fir_revealed_le hzB hminA
  rcases lt_trichotomy wA wB with h | h | h
  · left
    refine ⟨h, ?_⟩
    by_contra hr
    replace hr := not_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr h) hbL, mul_nonneg (sub_nonneg.mpr hr) hbK.le]
  · subst h
    have h1 : (rA - rB) * aK ≤ 0 := by linarith
    have h2 : (rB - rA) * bK ≤ 0 := by linarith
    have h3 : rA - rB ≤ 0 := by
      by_contra h4
      replace h4 := not_le.mp h4
      nlinarith [mul_pos h4 haK]
    have h4 : rB - rA ≤ 0 := by
      by_contra h5
      replace h5 := not_le.mp h5
      nlinarith [mul_pos h5 hbK]
    exact absurd (by rw [show rA = rB by linarith]) hne
  · right
    refine ⟨h, ?_⟩
    by_contra hr
    replace hr := not_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr h) haL, mul_nonneg (sub_nonneg.mpr hr) haK.le]

/-- Feenstra, Figure 1.12, p. 24: the cones are ordered by factor intensity. If `w_A < w_B`
(so `r_A > r_B`), every cost-minimising technique `a_i` at `A` is at least as labour-intensive
as every technique `b_j` at `B`: `b_jL / b_jK ≤ a_iL / a_iK`, written without division. -/
theorem fir_cones_ordered {wA rA wB rB : ℝ} {aL aK bL bK p : Fin 2 → ℝ}
    (haK : ∀ i, 0 < aK i) (hbK : ∀ i, 0 < bK i)
    (hzA : ∀ i, wA * aL i + rA * aK i = p i) (hzB : ∀ i, wB * bL i + rB * bK i = p i)
    (hminA : ∀ i, p i ≤ wA * bL i + rA * bK i) (hminB : ∀ i, p i ≤ wB * aL i + rB * aK i)
    (hw : wA < wB) (hr : rB < rA) (i j : Fin 2) : bL j * aK i ≤ aL i * bK j := by
  have hE := fir_revealed_le (hzA i) (hminB i)
  have hF := fir_revealed_le (hzB j) (hminA j)
  -- `E`: `(rA - rB) aK_i ≤ (wB - wA) aL_i`;  `F`: `(wB - wA) bL_j ≤ (rA - rB) bK_j`.
  have hdw : 0 < wB - wA := by linarith
  have hdr : 0 < rA - rB := by linarith
  have h1 : (wB - wA) * bL j * aK i ≤ (rA - rB) * bK j * aK i :=
    mul_le_mul_of_nonneg_right (by linarith) (haK i).le
  have h2 : (rA - rB) * aK i * bK j ≤ (wB - wA) * aL i * bK j :=
    mul_le_mul_of_nonneg_right (by linarith) (hbK j).le
  have h3 : (wB - wA) * (bL j * aK i) ≤ (wB - wA) * (aL i * bK j) := by nlinarith
  exact le_of_mul_le_mul_left h3 hdw

/-- Feenstra, "Factor Intensity Reversals", pp. 24–25 (Figure 1.12): a labour-abundant economy
in cone `A` has the low wage and the high rental. The endowment `(L, K) = y_1 a_1 + y_2 a_2`
(`y ≥ 0`) lies in cone `A`, and it is more labour-abundant than some technique `b_j` of
cone `B` (`L / K > b_jL / b_jK`). Then `w_A < w_B` and `r_A > r_B`: factor prices depend on
endowments across cones. -/
theorem fir_laborAbundant_lowWage {wA rA wB rB : ℝ} {aL aK bL bK p y : Fin 2 → ℝ}
    (haL : ∀ i, 0 < aL i) (haK : ∀ i, 0 < aK i) (hbL : ∀ i, 0 < bL i) (hbK : ∀ i, 0 < bK i)
    (hzA : ∀ i, wA * aL i + rA * aK i = p i) (hzB : ∀ i, wB * bL i + rB * bK i = p i)
    (hminA : ∀ i, p i ≤ wA * bL i + rA * bK i) (hminB : ∀ i, p i ≤ wB * aL i + rB * aK i)
    (hne : (wA, rA) ≠ (wB, rB)) (hy : ∀ i, 0 ≤ y i) {L K : ℝ}
    (hL : L = y 0 * aL 0 + y 1 * aL 1) (hK : K = y 0 * aK 0 + y 1 * aK 1)
    (habund : ∃ j, K * bL j < L * bK j) : wA < wB ∧ rB < rA := by
  rcases fir_factorPrices_opposite (haL 0) (haK 0) (hbL 0) (hbK 0) (hzA 0) (hzB 0) (hminA 0)
    (hminB 0) hne with h | h
  · exact h
  · exfalso
    obtain ⟨j, hj⟩ := habund
    have hE0 := fir_revealed_le (hzA 0) (hminB 0)
    have hE1 := fir_revealed_le (hzA 1) (hminB 1)
    have hF := fir_revealed_le (hzB j) (hminA j)
    have hdw : 0 < wA - wB := by linarith
    have hdr : 0 < rB - rA := by linarith
    -- summing `E_i` over the endowment: `(wA - wB) L ≤ (rB - rA) K`
    have hsum : (wA - wB) * L ≤ (rB - rA) * K := by
      rw [hL, hK]
      nlinarith [mul_nonneg (hy 0) (neg_nonneg.mpr hE0), mul_nonneg (hy 1) (neg_nonneg.mpr hE1)]
    have hK0 : 0 ≤ K := by
      rw [hK]
      nlinarith [mul_nonneg (hy 0) (haK 0).le, mul_nonneg (hy 1) (haK 1).le]
    -- `F_j`: `(rB - rA) bK_j ≤ (wA - wB) bL_j`
    have h1 : (wA - wB) * L * bK j ≤ (rB - rA) * K * bK j :=
      mul_le_mul_of_nonneg_right hsum (hbK j).le
    have h2 : (rB - rA) * bK j * K ≤ (wA - wB) * bL j * K :=
      mul_le_mul_of_nonneg_right (by linarith) hK0
    have h3 : (wA - wB) * (L * bK j) ≤ (wA - wB) * (K * bL j) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 hdw
    linarith

/-- Feenstra, p. 25 (Figure 1.12): the mirror statement. A capital-abundant economy in cone `B`
(its endowment `y_1 b_1 + y_2 b_2` is more capital-abundant than some technique `a_j` of
cone `A`) has the high wage and the low rental: `w_A < w_B` and `r_B < r_A`. -/
theorem fir_capitalAbundant_highWage {wA rA wB rB : ℝ} {aL aK bL bK p y : Fin 2 → ℝ}
    (haL : ∀ i, 0 < aL i) (haK : ∀ i, 0 < aK i) (hbL : ∀ i, 0 < bL i) (hbK : ∀ i, 0 < bK i)
    (hzA : ∀ i, wA * aL i + rA * aK i = p i) (hzB : ∀ i, wB * bL i + rB * bK i = p i)
    (hminA : ∀ i, p i ≤ wA * bL i + rA * bK i) (hminB : ∀ i, p i ≤ wB * aL i + rB * aK i)
    (hne : (wA, rA) ≠ (wB, rB)) (hy : ∀ i, 0 ≤ y i) {L K : ℝ}
    (hL : L = y 0 * bL 0 + y 1 * bL 1) (hK : K = y 0 * bK 0 + y 1 * bK 1)
    (habund : ∃ j, L * aK j < K * aL j) : wA < wB ∧ rB < rA := by
  -- Swap the roles of labour and capital: cone `B` is labour-abundant in `(K, L)` terms.
  have hne' : (rB, wB) ≠ (rA, wA) := by
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2.symm, h.1.symm⟩
  have := fir_laborAbundant_lowWage (wA := rB) (rA := wB) (wB := rA) (rB := wA)
    (aL := bK) (aK := bL) (bL := aK) (bK := aL) (p := p) (y := y) hbK hbL haK haL
    (fun i => by linarith [hzB i]) (fun i => by linarith [hzA i])
    (fun i => by linarith [hminB i]) (fun i => by linarith [hminA i]) hne' hy hK hL habund
  exact ⟨this.2, this.1⟩

/-- Non-vacuity of the FIR hypotheses: the activity-analysis technology of Problem 1.5
(`FeenstraTwoSectorModels.FIROutputs`) with `p = (5/9, 1)`. Good 1 uses `(1, 1)` per unit at
both solutions; good 2 uses `(3, 1)` at `A = (2/9, 1/3)` and `(1, 3)` at `B = (1/3, 2/9)`. The
endowment `(3, 2) = (3/2)(1, 1) + (1/2)(3, 1)` lies in cone `A` and is more labour-abundant
than `(1, 3)`, so the conclusion `w_A = 2/9 < 1/3 = w_B` applies. -/
theorem fir_instance :
    let aL : Fin 2 → ℝ := ![1, 3]
    let aK : Fin 2 → ℝ := ![1, 1]
    let bL : Fin 2 → ℝ := ![1, 1]
    let bK : Fin 2 → ℝ := ![1, 3]
    let p : Fin 2 → ℝ := ![5 / 9, 1]
    let y : Fin 2 → ℝ := ![3 / 2, 1 / 2]
    (∀ i, 0 < aL i) ∧ (∀ i, 0 < aK i) ∧ (∀ i, 0 < bL i) ∧ (∀ i, 0 < bK i) ∧
    (∀ i, (2 / 9 : ℝ) * aL i + 1 / 3 * aK i = p i) ∧
    (∀ i, (1 / 3 : ℝ) * bL i + 2 / 9 * bK i = p i) ∧
    (∀ i, p i ≤ (2 / 9 : ℝ) * bL i + 1 / 3 * bK i) ∧
    (∀ i, p i ≤ (1 / 3 : ℝ) * aL i + 2 / 9 * aK i) ∧
    ((2 / 9 : ℝ), (1 / 3 : ℝ)) ≠ ((1 / 3 : ℝ), (2 / 9 : ℝ)) ∧ (∀ i, 0 ≤ y i) ∧
    (3 : ℝ) = y 0 * aL 0 + y 1 * aL 1 ∧ (2 : ℝ) = y 0 * aK 0 + y 1 * aK 1 ∧
    (∃ j, (2 : ℝ) * bL j < 3 * bK j) := by
  intro aL aK bL bK p y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1, ?_⟩⟩
  all_goals norm_num [Fin.forall_fin_two, aL, aK, bL, bK, p, y]

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Outputs under a factor intensity reversal (Problem 1.5)

Feenstra (2004), Chapter 1, p. 25 (footnote 13) and Problem 1.5, p. 30: with factor intensity
reversals, outputs depend non-monotonically on the endowments.

The book's problem asks for a drawing; we prove the claim behind it for a concrete technology
with a factor intensity reversal. There are three activities (inputs per unit of output,
labour first): good 1 uses `(1, 1)`; good 2 can use `(3, 1)` or `(1, 3)`. Prices are
`p_1 = 5/9`, `p_2 = 1`. The zero-profit conditions have two solutions:
`A = (w, r) = (2/9, 1/3)` (good 2 uses `(3, 1)` and is labour-intensive) and
`B = (1/3, 2/9)` (good 2 uses `(1, 3)` and is capital-intensive), so cone `A` spans
`K/L ∈ [1/3, 1]` and cone `B` spans `K/L ∈ [1, 3]`.

Outputs are those maximising GDP `p_1 y_1 + p_2 y_2` subject to full employment (the GDP function
of p. 6). With labour `L = 3` and capital `K` growing:

* `fir_optimal_specialised_low`: `K ≤ 1` (below cone `A`): only good 2 is produced, `y_2 = K`;
* `fir_optimal_coneA`: `1 ≤ K ≤ 3` (cone `A`): `y_1 = (3K − 3)/2`, `y_2 = (3 − K)/2`, GDP
  `(K + 2)/3` (slope `r_A = 1/3`);
* `fir_optimal_coneB`: `3 ≤ K ≤ 9` (cone `B`): `y_1 = (9 − K)/2`, `y_2 = (K − 3)/2`, GDP
  `(2K + 9)/9` (slope `r_B = 2/9`);
* `fir_optimal_specialised_high`: `K ≥ 9` (beyond cone `B`): only good 2, `y_2 = 3`.

Each characterisation is an `↔`: the plan is the unique GDP maximiser. `problem_1_5` collects
the non-monotonicity: `y_1` rises through cone `A` and falls through cone `B`, while `y_2` rises,
falls, then rises again. The two cones meet on the ray `K = L` because good 1 is Leontief; with
smooth isoquants there is a band between the cones where only good 1 is produced.
-/

namespace Feenstra.TwoSectorModels

/-- GDP of the activity levels `x_1` (good 1, inputs `(1, 1)`), `x_a` (good 2, inputs `(3, 1)`)
and `x_b` (good 2, inputs `(1, 3)`) at prices `p_1 = 5/9`, `p_2 = 1`. -/
noncomputable def firGDP (x1 xa xb : ℝ) : ℝ := 5 / 9 * x1 + xa + xb

/-- Feasibility of the activity levels with endowments `(L, K)` (inputs used do not exceed the
endowments). -/
def firFeasible (L K x1 xa xb : ℝ) : Prop :=
  0 ≤ x1 ∧ 0 ≤ xa ∧ 0 ≤ xb ∧ x1 + 3 * xa + xb ≤ L ∧ x1 + xa + 3 * xb ≤ K

/-- The plan `(x_1, x_a, x_b)` maximises GDP at endowments `(L, K)` (the competitive outputs). -/
def firOptimal (L K x1 xa xb : ℝ) : Prop :=
  firFeasible L K x1 xa xb ∧
    ∀ x1' xa' xb', firFeasible L K x1' xa' xb' → firGDP x1' xa' xb' ≤ firGDP x1 xa xb

/-- Problem 1.5, cone `A` (`1 ≤ K ≤ 3`, `L = 3`): the unique GDP maximiser produces both goods,
good 2 with the labour-intensive technique `(3, 1)`: `y_1 = (3K − 3)/2`, `y_2 = (3 − K)/2`.
GDP is `(K + 2)/3 = w_A L + r_A K` with `(w_A, r_A) = (2/9, 1/3)`. -/
theorem fir_optimal_coneA {K x1 xa xb : ℝ} (hK1 : 1 ≤ K) (hK3 : K ≤ 3) :
    firOptimal 3 K x1 xa xb ↔ x1 = (3 * K - 3) / 2 ∧ xa = (3 - K) / 2 ∧ xb = 0 := by
  -- every feasible plan has GDP at most `(K + 2)/3`, with slack `(2/9) x_b`
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ (K + 2) / 3 := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K ((3 * K - 3) / 2) ((3 - K) / 2) 0 := by
    refine ⟨?_, ?_, le_rfl, ?_, ?_⟩ <;> linarith
  have hval : firGDP ((3 * K - 3) / 2) ((3 - K) / 2) 0 = (K + 2) / 3 := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Problem 1.5, cone `B` (`3 ≤ K ≤ 9`, `L = 3`): the unique GDP maximiser produces both goods,
good 2 with the capital-intensive technique `(1, 3)`: `y_1 = (9 − K)/2`, `y_2 = (K − 3)/2`.
GDP is `(2K + 9)/9 = w_B L + r_B K` with `(w_B, r_B) = (1/3, 2/9)`. -/
theorem fir_optimal_coneB {K x1 xa xb : ℝ} (hK3 : 3 ≤ K) (hK9 : K ≤ 9) :
    firOptimal 3 K x1 xa xb ↔ x1 = (9 - K) / 2 ∧ xa = 0 ∧ xb = (K - 3) / 2 := by
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ (2 * K + 9) / 9 := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K ((9 - K) / 2) 0 ((K - 3) / 2) := by
    refine ⟨?_, le_rfl, ?_, ?_, ?_⟩ <;> linarith
  have hval : firGDP ((9 - K) / 2) 0 ((K - 3) / 2) = (2 * K + 9) / 9 := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Problem 1.5, below cone `A` (`0 ≤ K ≤ 1`, `L = 3`): the economy specialises in good 2 with
the technique `(3, 1)`, `y_2 = K`, and some labour is idle when `K < 1` (`w = 0`, `r = 1`). -/
theorem fir_optimal_specialised_low {K x1 xa xb : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    firOptimal 3 K x1 xa xb ↔ x1 = 0 ∧ xa = K ∧ xb = 0 := by
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ K := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K 0 K 0 := by
    refine ⟨le_rfl, hK0, le_rfl, ?_, ?_⟩ <;> linarith
  have hval : firGDP 0 K 0 = K := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Problem 1.5, beyond cone `B` (`K ≥ 9`, `L = 3`): the economy specialises in good 2 with the
technique `(1, 3)`, `y_2 = 3`, and some capital is idle when `K > 9` (`w = 1`, `r = 0`). -/
theorem fir_optimal_specialised_high {K x1 xa xb : ℝ} (hK9 : 9 ≤ K) :
    firOptimal 3 K x1 xa xb ↔ x1 = 0 ∧ xa = 0 ∧ xb = 3 := by
  have hbound : ∀ y1 ya yb, firFeasible 3 K y1 ya yb → firGDP y1 ya yb ≤ 3 := by
    rintro y1 ya yb ⟨h1, h2, h3, h4, h5⟩
    unfold firGDP
    linarith
  have hcand : firFeasible 3 K 0 0 3 := by
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> linarith
  have hval : firGDP 0 0 3 = 3 := by
    unfold firGDP; ring
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hmax⟩
    have hge := hmax _ _ _ hcand
    rw [hval] at hge
    unfold firGDP at hge
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun y1 ya yb hy => (hbound y1 ya yb hy).trans hval.ge⟩

/-- Feenstra, p. 25 and Problem 1.5, p. 30: outputs depend non-monotonically on the
endowments. With `L = 3`, as capital grows the GDP-maximising output of good 1,
`y_1 = x_1`, strictly rises through cone `A` (`1 ≤ K < K' ≤ 3`) and strictly falls through
cone `B` (`3 ≤ K < K' ≤ 9`); the output of good 2, `y_2 = x_a + x_b`, strictly rises below
cone `A`, falls through cone `A` and rises again through cone `B`. -/
theorem problem_1_5 :
    (∀ K K' x1 xa xb x1' xa' xb', 1 ≤ K → K < K' → K' ≤ 3 → firOptimal 3 K x1 xa xb →
      firOptimal 3 K' x1' xa' xb' → x1 < x1' ∧ xa' + xb' < xa + xb) ∧
    (∀ K K' x1 xa xb x1' xa' xb', 3 ≤ K → K < K' → K' ≤ 9 → firOptimal 3 K x1 xa xb →
      firOptimal 3 K' x1' xa' xb' → x1' < x1 ∧ xa + xb < xa' + xb') ∧
    (∀ K K' x1 xa xb x1' xa' xb', 0 ≤ K → K < K' → K' ≤ 1 → firOptimal 3 K x1 xa xb →
      firOptimal 3 K' x1' xa' xb' → x1 = 0 ∧ x1' = 0 ∧ xa + xb < xa' + xb') := by
  refine ⟨?_, ?_, ?_⟩
  · intro K K' x1 xa xb x1' xa' xb' h1 hlt h3 hopt hopt'
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneA h1 (by linarith)).mp hopt
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneA (by linarith) h3).mp hopt'
    constructor <;> linarith
  · intro K K' x1 xa xb x1' xa' xb' h3 hlt h9 hopt hopt'
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneB h3 (by linarith)).mp hopt
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_coneB (by linarith) h9).mp hopt'
    constructor <;> linarith
  · intro K K' x1 xa xb x1' xa' xb' h0 hlt h1 hopt hopt'
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_specialised_low h0 (by linarith)).mp hopt
    obtain ⟨rfl, rfl, rfl⟩ := (fir_optimal_specialised_low (by linarith) h1).mp hopt'
    exact ⟨rfl, rfl, by linarith⟩

/-- Problem 1.5, the turning point: the output of good 1 is not monotone in capital. At
`K = 2` (cone `A`), `K = 3` (the common ray) and `K = 6` (cone `B`) the GDP-maximising outputs
are `3/2`, `3` and `3/2`. -/
theorem problem_1_5_nonMonotone :
    firOptimal 3 2 (3 / 2) (1 / 2) 0 ∧ firOptimal 3 3 3 0 0 ∧ firOptimal 3 6 (3 / 2) 0 (3 / 2) ∧
      ¬ Monotone (fun K : ℝ => if K ≤ 3 then (3 * K - 3) / 2 else (9 - K) / 2) ∧
      ¬ Antitone (fun K : ℝ => if K ≤ 3 then (3 * K - 3) / 2 else (9 - K) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (fir_optimal_coneA (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num, rfl⟩
  · exact (fir_optimal_coneA (by norm_num) le_rfl).mpr ⟨by norm_num, by norm_num, rfl⟩
  · exact (fir_optimal_coneB (by norm_num) (by norm_num)).mpr ⟨by norm_num, rfl, by norm_num⟩
  · intro h
    have := h (show (3 : ℝ) ≤ 6 by norm_num)
    norm_num at this
  · intro h
    have := h (show (2 : ℝ) ≤ 3 by norm_num)
    norm_num at this

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lerner diagram and factor prices

Feenstra (2004), Chapter 1, Appendix "The Lerner Diagram and Factor Prices", pp. 26–28
(Figures 1.13 and 1.14).

Each industry has a constant-returns production function `f_i(L, K)`. Lerner's device is the
unit-value isoquant `f_i(L, K) = 1/p_i`: on it revenue is one, so with zero profits its
cost-minimising point lies on the line `wL + rK = 1`. We say that the line `wL + rK = 1`
*supports* the `1/p_i` isoquant (`lernerSupports`) if every input bundle producing at least
`1/p_i` costs at least one, and that it is *tangent* at `(L, K)` (`lernerTangentAt`) if moreover
`(L, K)` is on both the isoquant and the line. We prove:

* `lerner_supports_iff_profit_le`: the line supports the `1/p` isoquant iff profits
  `p f(L, K) − wL − rK` are nowhere positive (constant returns);
* `lerner_tangent_of_zeroProfit`: a zero-profit, profit-maximising input choice, rescaled to the
  `1/p` isoquant, is a point of tangency with `wL + rK = 1` (p. 26);
* `lerner_intercepts`: the line meets the axes at `L = 1/w` and `K = 1/r`, so factor prices are
  the reciprocals of the intercepts (p. 27);
* `lerner_equilibrium_of_mem_cone`: for any endowment strictly inside the cone spanned by the two
  tangency points, the common tangent's factor prices together with the allocation along the
  rays give GDP equal to factor income, and no allocation gives more;
* `lerner_factorPriceInsensitivity` (p. 27, a primal proof of the factor price insensitivity
  lemma): for an endowment strictly inside that cone, any factor prices supporting both
  isoquants at which some full-employment allocation's GDP equals factor income are the common
  tangent's, so they do not depend on the endowment; `lerner_factorPriceEqualization`: two
  countries with the same prices and technologies and endowments in the cone have equal factor
  prices;
* `lerner_fir_laborAbundant_lowWage` (pp. 27–28, Figure 1.14): with a factor intensity reversal
  there are two common tangents `A` and `B`; a labour-abundant endowment in cone `A` has the
  low wage and the high rental (from `fir_laborAbundant_lowWage`).

`lerner_instance` (Leontief technologies with one common tangent) and `lerner_fir_instance`
(a technology with two common tangents) show that the hypotheses hold.
-/

namespace Feenstra.TwoSectorModels

/-- The line `wL + rK = 1` supports the `1/p` isoquant of `f`: every nonnegative input bundle
producing at least `1/p` costs at least one (Feenstra, Figure 1.13, p. 27). -/
def lernerSupports (f : ℝ → ℝ → ℝ) (p w r : ℝ) : Prop :=
  ∀ L K, 0 ≤ L → 0 ≤ K → 1 / p ≤ f L K → 1 ≤ w * L + r * K

/-- The line `wL + rK = 1` is tangent to the `1/p` isoquant of `f` at `(L, K)`: it supports the
isoquant and `(L, K)` lies on both (Feenstra, Figure 1.13, p. 27). -/
def lernerTangentAt (f : ℝ → ℝ → ℝ) (p w r L K : ℝ) : Prop :=
  lernerSupports f p w r ∧ 0 ≤ L ∧ 0 ≤ K ∧ f L K = 1 / p ∧ w * L + r * K = 1

/-- Constant returns to scale for positive scalings. -/
def lernerCRS (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t L K, 0 < t → f (t * L) (t * K) = t * f L K

/-- Feenstra, p. 26: with constant returns, the line `wL + rK = 1` supports the `1/p` isoquant
iff profits are nowhere positive, `p f(L, K) ≤ wL + rK` for all `L, K ≥ 0`. -/
theorem lerner_supports_iff_profit_le {f : ℝ → ℝ → ℝ} {p w r : ℝ} (hf : lernerCRS f)
    (hp : 0 < p) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    lernerSupports f p w r ↔ ∀ L K, 0 ≤ L → 0 ≤ K → p * f L K ≤ w * L + r * K := by
  constructor
  · intro hs L K hL hK
    rcases le_or_gt (f L K) 0 with h0 | h0
    · have : p * f L K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le h0
      nlinarith [mul_nonneg hw hL, mul_nonneg hr hK]
    · set t := 1 / (p * f L K) with ht
      have hpf : 0 < p * f L K := mul_pos hp h0
      have htpos : 0 < t := by positivity
      have hft : f (t * L) (t * K) = 1 / p := by
        rw [hf t L K htpos, ht]
        field_simp
      have h1 := hs (t * L) (t * K) (mul_nonneg htpos.le hL) (mul_nonneg htpos.le hK) hft.ge
      have h2 : 1 ≤ t * (w * L + r * K) := by nlinarith
      rw [ht, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpf, one_mul] at h2
      exact h2
  · intro hπ L K hL hK h1
    have := hπ L K hL hK
    have h2 : 1 ≤ p * f L K := by
      rw [div_le_iff₀ hp] at h1
      linarith
    linarith

/-- Feenstra, p. 26: "revenue = costs" in each industry. If profits are nowhere positive and the
input choice `(L_i, K_i)` producing `y_i = f(L_i, K_i) > 0` breaks even, then the rescaled point
`(L_i, K_i)/(p y_i)` lies on the `1/p` isoquant and on the line `wL + rK = 1`, and that line
supports the isoquant: the isoquant is tangent to `wL + rK = 1`. -/
theorem lerner_tangent_of_zeroProfit {f : ℝ → ℝ → ℝ} {p w r Li Ki : ℝ} (hf : lernerCRS f)
    (hp : 0 < p) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hπ : ∀ L K, 0 ≤ L → 0 ≤ K → p * f L K ≤ w * L + r * K) (hLi : 0 ≤ Li) (hKi : 0 ≤ Ki)
    (hy : 0 < f Li Ki) (hzero : p * f Li Ki = w * Li + r * Ki) :
    lernerTangentAt f p w r (Li / (p * f Li Ki)) (Ki / (p * f Li Ki)) := by
  have hpf : 0 < p * f Li Ki := mul_pos hp hy
  refine ⟨(lerner_supports_iff_profit_le hf hp hw hr).mpr hπ, div_nonneg hLi hpf.le,
    div_nonneg hKi hpf.le, ?_, ?_⟩
  · have := hf (1 / (p * f Li Ki)) Li Ki (by positivity)
    rw [one_div_mul_eq_div, one_div_mul_eq_div] at this
    rw [this]
    field_simp
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, ← hzero, div_self hpf.ne']

/-- Feenstra, p. 27: the line `wL + rK = 1` meets the labour axis at `L = 1/w` and the capital
axis at `K = 1/r`; the factor prices are the reciprocals of the intercepts. -/
theorem lerner_intercepts {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    (∀ L, w * L + r * 0 = 1 ↔ L = 1 / w) ∧ (∀ K, w * 0 + r * K = 1 ↔ K = 1 / r) := by
  refine ⟨fun L => ?_, fun K => ?_⟩
  · rw [mul_zero, add_zero, eq_div_iff hw.ne', mul_comm]
  · rw [mul_zero, zero_add, eq_div_iff hr.ne', mul_comm]

/-- Feenstra, p. 27: with a common tangent `wL + rK = 1` touching the `1/p_i` isoquants at
`t_i = (tL_i, tK_i)`, an endowment `V = y_1 t_1 + y_2 t_2` with `y_1, y_2 > 0` (strictly inside
the cone of diversification) is fully employed by producing along the two rays; GDP equals
factor income `w V_L + r V_K`, and every allocation of `V` gives at most that GDP. -/
theorem lerner_equilibrium_of_mem_cone {f : Fin 2 → ℝ → ℝ → ℝ} {p tL tK y : Fin 2 → ℝ}
    {w r : ℝ} (hf : ∀ i, lernerCRS (f i)) (hp : ∀ i, 0 < p i) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (htan : ∀ i, lernerTangentAt (f i) (p i) w r (tL i) (tK i)) (hy : ∀ i, 0 < y i) :
    p 0 * f 0 (y 0 * tL 0) (y 0 * tK 0) + p 1 * f 1 (y 1 * tL 1) (y 1 * tK 1) =
        w * (y 0 * tL 0 + y 1 * tL 1) + r * (y 0 * tK 0 + y 1 * tK 1) ∧
      ∀ L0 K0 L1 K1, 0 ≤ L0 → 0 ≤ K0 → 0 ≤ L1 → 0 ≤ K1 →
        L0 + L1 = y 0 * tL 0 + y 1 * tL 1 → K0 + K1 = y 0 * tK 0 + y 1 * tK 1 →
        p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 ≤
          w * (y 0 * tL 0 + y 1 * tL 1) + r * (y 0 * tK 0 + y 1 * tK 1) := by
  have hval : ∀ i, p i * f i (y i * tL i) (y i * tK i) = y i := by
    intro i
    rw [hf i (y i) (tL i) (tK i) (hy i), (htan i).2.2.2.1]
    field_simp [(hp i).ne']
  constructor
  · rw [hval 0, hval 1]
    have h0 := (htan 0).2.2.2.2
    have h1 := (htan 1).2.2.2.2
    linear_combination (-(y 0)) * h0 - y 1 * h1
  · intro L0 K0 L1 K1 hL0 hK0 hL1 hK1 hL hK
    have hπ0 := (lerner_supports_iff_profit_le (hf 0) (hp 0) hw hr).mp (htan 0).1 L0 K0 hL0 hK0
    have hπ1 := (lerner_supports_iff_profit_le (hf 1) (hp 1) hw hr).mp (htan 1).1 L1 K1 hL1 hK1
    rw [← hL, ← hK]
    linarith

/-- Feenstra, p. 27, the factor price insensitivity lemma by the Lerner diagram (a primal proof).
Let `wL + rK = 1` be a common tangent touching the `1/p_i` isoquants at `t_1, t_2`, linearly
independent, and let the endowment `V = y_1 t_1 + y_2 t_2` (`y_1, y_2 > 0`) lie strictly inside
the cone. If other factor prices `(w', r')` support both isoquants and some full-employment
allocation of `V` has GDP equal to factor income `w' V_L + r' V_K` (an equilibrium at `V`), then
`(w', r') = (w, r)`: equilibrium factor prices do not depend on `V` inside the cone. -/
theorem lerner_factorPriceInsensitivity {f : Fin 2 → ℝ → ℝ → ℝ} {p tL tK y : Fin 2 → ℝ}
    {w r w' r' : ℝ} (hf : ∀ i, lernerCRS (f i)) (hp : ∀ i, 0 < p i) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (htan : ∀ i, lernerTangentAt (f i) (p i) w r (tL i) (tK i))
    (hdet : tL 0 * tK 1 - tL 1 * tK 0 ≠ 0) (hy : ∀ i, 0 < y i)
    (hs' : ∀ i, lernerSupports (f i) (p i) w' r')
    (heq : ∃ L0 K0 L1 K1, 0 ≤ L0 ∧ 0 ≤ K0 ∧ 0 ≤ L1 ∧ 0 ≤ K1 ∧
      L0 + L1 = y 0 * tL 0 + y 1 * tL 1 ∧ K0 + K1 = y 0 * tK 0 + y 1 * tK 1 ∧
      p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 =
        w' * (y 0 * tL 0 + y 1 * tL 1) + r' * (y 0 * tK 0 + y 1 * tK 1)) :
    w' = w ∧ r' = r := by
  obtain ⟨L0, K0, L1, K1, hL0, hK0, hL1, hK1, hL, hK, hgdp⟩ := heq
  have hle := (lerner_equilibrium_of_mem_cone hf hp hw hr htan hy).2 L0 K0 L1 K1 hL0 hK0 hL1 hK1
    hL hK
  -- `(w', r')` costs at least one at each tangency point
  have hge : ∀ i, 1 ≤ w' * tL i + r' * tK i := fun i =>
    hs' i (tL i) (tK i) (htan i).2.1 (htan i).2.2.1 (htan i).2.2.2.1.ge
  have h0 := (htan 0).2.2.2.2
  have h1 := (htan 1).2.2.2.2
  -- so `w'·t_i = 1 = w·t_i` for both rays
  have hwV : w * (y 0 * tL 0 + y 1 * tL 1) + r * (y 0 * tK 0 + y 1 * tK 1) = y 0 + y 1 := by
    linear_combination y 0 * h0 + y 1 * h1
  have hsum : y 0 * (w' * tL 0 + r' * tK 0 - 1) + y 1 * (w' * tL 1 + r' * tK 1 - 1) ≤ 0 := by
    have e : y 0 * (w' * tL 0 + r' * tK 0 - 1) + y 1 * (w' * tL 1 + r' * tK 1 - 1) =
        (w' * (y 0 * tL 0 + y 1 * tL 1) + r' * (y 0 * tK 0 + y 1 * tK 1)) - (y 0 + y 1) := by
      ring
    rw [e]
    linarith
  have hn0 := mul_nonneg (hy 0).le (sub_nonneg.mpr (hge 0))
  have hn1 := mul_nonneg (hy 1).le (sub_nonneg.mpr (hge 1))
  have he0 : w' * tL 0 + r' * tK 0 = 1 := by
    have : y 0 * (w' * tL 0 + r' * tK 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hy 0).ne'
    · linarith
  have he1 : w' * tL 1 + r' * tK 1 = 1 := by
    have : y 1 * (w' * tL 1 + r' * tK 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hy 1).ne'
    · linarith
  have hwd : (w' - w) * (tL 0 * tK 1 - tL 1 * tK 0) = 0 := by
    linear_combination tK 1 * he0 - tK 0 * he1 - tK 1 * h0 + tK 0 * h1
  have hrd : (r' - r) * (tL 0 * tK 1 - tL 1 * tK 0) = 0 := by
    linear_combination -(tL 1) * he0 + tL 0 * he1 + tL 1 * h0 - tL 0 * h1
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp hwd with h | h
    · linarith
    · exact absurd h hdet
  · rcases mul_eq_zero.mp hrd with h | h
    · linarith
    · exact absurd h hdet

/-- Feenstra, p. 27: factor price equalization by the Lerner diagram. Two countries with the same
prices (free trade) and technologies, both with endowments strictly inside the cone of the
common tangent, have the same equilibrium factor prices. -/
theorem lerner_factorPriceEqualization {f : Fin 2 → ℝ → ℝ → ℝ} {p tL tK y yS : Fin 2 → ℝ}
    {w r wH rH wF rF : ℝ} (hf : ∀ i, lernerCRS (f i)) (hp : ∀ i, 0 < p i) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (htan : ∀ i, lernerTangentAt (f i) (p i) w r (tL i) (tK i))
    (hdet : tL 0 * tK 1 - tL 1 * tK 0 ≠ 0) (hy : ∀ i, 0 < y i) (hyS : ∀ i, 0 < yS i)
    (hsH : ∀ i, lernerSupports (f i) (p i) wH rH) (hsF : ∀ i, lernerSupports (f i) (p i) wF rF)
    (heqH : ∃ L0 K0 L1 K1, 0 ≤ L0 ∧ 0 ≤ K0 ∧ 0 ≤ L1 ∧ 0 ≤ K1 ∧
      L0 + L1 = y 0 * tL 0 + y 1 * tL 1 ∧ K0 + K1 = y 0 * tK 0 + y 1 * tK 1 ∧
      p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 =
        wH * (y 0 * tL 0 + y 1 * tL 1) + rH * (y 0 * tK 0 + y 1 * tK 1))
    (heqF : ∃ L0 K0 L1 K1, 0 ≤ L0 ∧ 0 ≤ K0 ∧ 0 ≤ L1 ∧ 0 ≤ K1 ∧
      L0 + L1 = yS 0 * tL 0 + yS 1 * tL 1 ∧ K0 + K1 = yS 0 * tK 0 + yS 1 * tK 1 ∧
      p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 =
        wF * (yS 0 * tL 0 + yS 1 * tL 1) + rF * (yS 0 * tK 0 + yS 1 * tK 1)) :
    wH = wF ∧ rH = rF := by
  obtain ⟨h1, h2⟩ := lerner_factorPriceInsensitivity hf hp hw hr htan hdet hy hsH heqH
  obtain ⟨h3, h4⟩ := lerner_factorPriceInsensitivity hf hp hw hr htan hdet hyS hsF heqF
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- Feenstra, pp. 27–28 (Figure 1.14): with a factor intensity reversal the isoquants have two
common tangents `w_A L + r_A K = 1` (touching at `tA_i`) and `w_B L + r_B K = 1` (touching at
`tB_i`). An endowment in cone `A` (a nonnegative combination of `tA_1, tA_2`) that is more
labour-abundant than some tangency point `tB_j` of cone `B` has the low wage and the high
rental: `w_A < w_B` and `r_B < r_A`. -/
theorem lerner_fir_laborAbundant_lowWage {f : Fin 2 → ℝ → ℝ → ℝ} {p aL aK bL bK y : Fin 2 → ℝ}
    {wA rA wB rB L K : ℝ}
    (hA : ∀ i, lernerTangentAt (f i) (p i) wA rA (aL i) (aK i))
    (hB : ∀ i, lernerTangentAt (f i) (p i) wB rB (bL i) (bK i))
    (haL : ∀ i, 0 < aL i) (haK : ∀ i, 0 < aK i) (hbL : ∀ i, 0 < bL i) (hbK : ∀ i, 0 < bK i)
    (hne : (wA, rA) ≠ (wB, rB)) (hy : ∀ i, 0 ≤ y i)
    (hL : L = y 0 * aL 0 + y 1 * aL 1) (hK : K = y 0 * aK 0 + y 1 * aK 1)
    (habund : ∃ j, K * bL j < L * bK j) : wA < wB ∧ rB < rA :=
  fir_laborAbundant_lowWage (p := fun _ => 1) haL haK hbL hbK (fun i => (hA i).2.2.2.2)
    (fun i => (hB i).2.2.2.2)
    (fun i => (hA i).1 (bL i) (bK i) (hbL i).le (hbK i).le (hB i).2.2.2.1.ge)
    (fun i => (hB i).1 (aL i) (aK i) (haL i).le (haK i).le (hA i).2.2.2.1.ge) hne hy hL hK habund

/-- Leontief production `min(L/α, K/β)` has constant returns to scale. -/
theorem lerner_leontief_crs {α β : ℝ} : lernerCRS (fun L K => min (L / α) (K / β)) := by
  intro t L K ht
  simp only
  rw [mul_div_assoc, mul_div_assoc, mul_min_of_nonneg _ _ ht.le]

/-- Non-vacuity of the Lerner hypotheses (Figure 1.13): Leontief industries
`f_1 = min(L, K)` and `f_2 = min(2L/3, 2K)` at prices `p = (1, 1)`. The line `L/2 + K/2 = 1`
is tangent to both unit isoquants, at `(1, 1)` and at `(3/2, 1/2)`, which are linearly
independent; both technologies have constant returns. -/
theorem lerner_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L K => min (L / 1) (K / 1),
      fun L K => min (L / (3 / 2)) (K / (1 / 2))]
    let tL : Fin 2 → ℝ := ![1, 3 / 2]
    let tK : Fin 2 → ℝ := ![1, 1 / 2]
    (∀ i, lernerCRS (f i)) ∧ (∀ i, lernerTangentAt (f i) 1 (1 / 2) (1 / 2) (tL i) (tK i)) ∧
      tL 0 * tK 1 - tL 1 * tK 0 ≠ 0 := by
  intro f tL tK
  refine ⟨Fin.forall_fin_two.mpr ⟨lerner_leontief_crs, lerner_leontief_crs⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, by norm_num [tL, tK]⟩
  · refine ⟨?_, by norm_num [tL], by norm_num [tK], by norm_num [f, tL, tK],
      by norm_num [tL, tK]⟩
    intro L K _ _ h
    simp only [f, Matrix.cons_val_zero, div_one, le_min_iff] at h
    linarith
  · refine ⟨?_, by norm_num [tL], by norm_num [tK], by norm_num [f, tL, tK],
      by norm_num [tL, tK]⟩
    intro L K _ _ h
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, div_one, le_min_iff] at h
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
    linarith

/-- Non-vacuity of the two-tangent hypotheses (Figure 1.14): good 1 is Leontief
`f_1 = min(L, K)` with `p_1 = 5/9`; good 2 has two techniques, `f_2 = max(min(L/3, K),
min(L, K/3))`, with `p_2 = 1` (the technology of Problem 1.5). Both lines
`(2/9)L + (1/3)K = 1` (cone `A`, tangent at `(9/5, 9/5)` and `(3, 1)`) and
`(1/3)L + (2/9)K = 1` (cone `B`, tangent at `(9/5, 9/5)` and `(1, 3)`) are common tangents. -/
theorem lerner_fir_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L K => min L K,
      fun L K => max (min (L / 3) K) (min L (K / 3))]
    let p : Fin 2 → ℝ := ![5 / 9, 1]
    (∀ i, lernerCRS (f i)) ∧
      (∀ i, lernerTangentAt (f i) (p i) (2 / 9) (1 / 3) (![9 / 5, 3] i) (![9 / 5, 1] i)) ∧
      (∀ i, lernerTangentAt (f i) (p i) (1 / 3) (2 / 9) (![9 / 5, 1] i) (![9 / 5, 3] i)) := by
  intro f p
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro t L K ht
    simp only [f, Matrix.cons_val_zero]
    exact (mul_min_of_nonneg _ _ ht.le).symm
  · intro t L K ht
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_assoc, mul_div_assoc, mul_max_of_nonneg _ _ ht.le,
      mul_min_of_nonneg _ _ ht.le, mul_min_of_nonneg _ _ ht.le]
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_zero, le_min_iff] at h
    norm_num at h
    linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_one, Matrix.cons_val_zero, le_max_iff, le_min_iff] at h
    rw [div_one, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
    rcases h with h | h <;> linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_zero, le_min_iff] at h
    norm_num at h
    linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_one, Matrix.cons_val_zero, le_max_iff, le_min_iff] at h
    rw [div_one, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
    rcases h with h | h <;> linarith

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# CES technologies in the Lerner diagram: equal elasticities, and the printed "twice" claim

Feenstra (2004), Chapter 1, Appendix, p. 28.

Industry `i` has the CES production function `cesIndex γ_i σ_i L K`
`= [γ^{1/σ} L^{(σ−1)/σ} + (1−γ)^{1/σ} K^{(σ−1)/σ}]^{σ/(σ−1)}` (the Obstfeld–Rogoff index of
`RealExchangeRate.CESIndex`, elasticity of substitution `σ`). Its unit-cost function is
`cesCostFn γ σ w r = [γ w^{1−σ} + (1−γ) r^{1−σ}]^{1/(1−σ)}`:
`cesCost_eq_mul_cesPrice` writes it through the Obstfeld–Rogoff price index and
`cesCost_isLeast` proves (from `cesPrice_isLeast_cost`) that it is the least cost of one unit
of output.

The book's claims (p. 28):

* equal elasticities (and different weights) make it impossible for the isoquants to intersect
  twice. We prove more: the `1/p_i` isoquants meet at most once
  (`lerner_ces_equalSigma_isoquants`), and so do the iso-cost curves `c_i(w, r) = p_i`
  (`lerner_ces_equalSigma_isocost`), so there is no factor intensity reversal. With
  `u = w^{1−σ}`, `v = r^{1−σ}` (or `u = L^ρ`, `v = K^ρ`) both curves are straight lines.
* different elasticities and at least one intersection guarantee a second one. **False as
  printed**: `lerner_ces_twice_printed_false` gives CES technologies with `σ_1 = 1/2`,
  `σ_2 = 1/3` whose unit-value isoquants meet exactly once, at `(L, K) = (1/3, 2/3)`
  (`lerner_ces_isoquant_example`), and `lerner_ces_isocost_twice_printed_false` gives
  technologies with `σ_1 = 1/2`, `σ_2 = 3/4` whose iso-cost curves meet exactly once, at
  `(w, r) = (1/16, 81/16)` (`lerner_ces_isocost_example`). In both examples the elasticities are
  on the same side of one; the true statement for `σ_1 < 1 < σ_2` is in
  `FeenstraTwoSectorModels.LernerCESTwice`.
-/

namespace Feenstra.TwoSectorModels

open Real ObstfeldRogoff.RealExchangeRate.CESIndex

/-- The CES unit-cost function with weight `γ` on labour (wage `w`) and elasticity of
substitution `σ ≠ 1`: `[γ w^{1−σ} + (1−γ) r^{1−σ}]^{1/(1−σ)}`. -/
noncomputable def cesCostFn (γ σ w r : ℝ) : ℝ :=
  (γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ)) ^ (1 / (1 - σ))

/-- The intersections of the iso-cost curves `c_1(w, r) = p_1` and `c_2(w, r) = p_2` of two CES
industries in the positive quadrant (Feenstra, Figure 1.6). -/
def lernerCESIsocostCrossings (γ1 σ1 γ2 σ2 p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ cesCostFn γ1 σ1 q.1 q.2 = p1 ∧ cesCostFn γ2 σ2 q.1 q.2 = p2}

/-- The intersections of the unit-value isoquants `f_1(L, K) = 1/p_1` and `f_2(L, K) = 1/p_2` of
two CES industries in the positive quadrant (Feenstra, Figures 1.13–1.14). -/
def lernerCESIsoquantCrossings (γ1 σ1 γ2 σ2 p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ cesIndex γ1 σ1 q.1 q.2 = 1 / p1 ∧ cesIndex γ2 σ2 q.1 q.2 = 1 / p2}

/-- The CES unit cost through the Obstfeld–Rogoff price index (20): along the ray through
`(w, r)`, `c(w, r) = w · P(r/w)` with `P(p) = [γ + (1−γ) p^{1−σ}]^{1/(1−σ)}`. -/
theorem cesCost_eq_mul_cesPrice {γ σ w r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : σ ≠ 1)
    (hw : 0 < w) (hr : 0 ≤ r) : cesCostFn γ σ w r = w * cesPrice γ σ (r / w) := by
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hwα : 0 < w ^ (1 - σ) := rpow_pos_of_pos hw _
  have hX : 0 ≤ γ + (1 - γ) * (r / w) ^ (1 - σ) := by
    have := rpow_nonneg (div_nonneg hr hw.le) (1 - σ)
    nlinarith
  have hsplit : γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ) =
      w ^ (1 - σ) * (γ + (1 - γ) * (r / w) ^ (1 - σ)) := by
    rw [div_rpow hr hw.le]
    field_simp
  unfold cesCostFn cesPrice
  rw [hsplit, mul_rpow hwα.le hX, ← rpow_mul hw.le, mul_one_div_cancel hα, rpow_one]

/-- The CES unit-cost function is the least cost of one unit of CES output (Feenstra, (1.5),
p. 9, for CES technologies), from the Obstfeld–Rogoff duality `cesPrice_isLeast_cost`: every
interior bundle with `f(L, K) = 1` costs at least `c(w, r)`, and some interior bundle with
`f(L, K) = 1` costs exactly `c(w, r)`. -/
theorem cesCost_isLeast {γ σ w r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hw : 0 < w) (hr : 0 < r) :
    (∀ L K, 0 < L → 0 < K → cesIndex γ σ L K = 1 → cesCostFn γ σ w r ≤ w * L + r * K) ∧
      ∃ L K, 0 < L ∧ 0 < K ∧ cesIndex γ σ L K = 1 ∧ w * L + r * K = cesCostFn γ σ w r := by
  have hp : 0 < r / w := div_pos hr hw
  obtain ⟨hmin, hone, hcost⟩ := cesPrice_isLeast_cost hγ0 hγ1 hσ hσ1 hp
  rw [cesCost_eq_mul_cesPrice hγ0.le hγ1.le hσ1 hw hr.le]
  have hP := cesPrice_pos (θ := σ) hγ0 hγ1 hp
  have hD := cesDenom_pos (θ := σ) hγ0 hγ1 hp
  refine ⟨fun L K hL hK h1 => ?_, ?_⟩
  · have := hmin L K hL hK h1
    have e : w * L + r * K = w * (L + r / w * K) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this hw.le
  · refine ⟨cesDemandT γ σ (r / w) (cesPrice γ σ (r / w)),
      cesDemandN γ σ (r / w) (cesPrice γ σ (r / w)), ?_, ?_, hone, ?_⟩
    · unfold cesDemandT
      positivity
    · unfold cesDemandN
      have : 0 < 1 - γ := by linarith
      have := rpow_pos_of_pos hp (-σ)
      positivity
    · have e : w * cesDemandT γ σ (r / w) (cesPrice γ σ (r / w)) +
          r * cesDemandN γ σ (r / w) (cesPrice γ σ (r / w)) =
          w * (cesDemandT γ σ (r / w) (cesPrice γ σ (r / w)) +
            r / w * cesDemandN γ σ (r / w) (cesPrice γ σ (r / w))) := by
        field_simp
      rw [e, hcost]

/-- On the iso-cost curve `c(w, r) = p`, the variables `u = w^{1−σ}`, `v = r^{1−σ}` satisfy the
linear equation `γ u + (1−γ) v = p^{1−σ}`. -/
theorem cesCost_eq_linear {γ σ w r p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ : σ ≠ 1)
    (hw : 0 < w) (hr : 0 < r) (h : cesCostFn γ σ w r = p) :
    γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ) = p ^ (1 - σ) := by
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hX : 0 ≤ γ * w ^ (1 - σ) + (1 - γ) * r ^ (1 - σ) := by
    have := rpow_pos_of_pos hw (1 - σ)
    have := rpow_pos_of_pos hr (1 - σ)
    nlinarith
  rw [← h, cesCostFn, one_div, rpow_inv_rpow hX hα]

/-- On the isoquant `f(L, K) = y` of a CES technology, `u = L^ρ`, `v = K^ρ` with
`ρ = (σ−1)/σ` satisfy the linear equation `γ^{1/σ} u + (1−γ)^{1/σ} v = y^ρ`. -/
theorem cesIndex_eq_linear {γ σ L K y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ0 : 0 < σ)
    (hσ : σ ≠ 1) (hL : 0 < L) (hK : 0 < K) (h : cesIndex γ σ L K = y) :
    γ ^ (1 / σ) * L ^ ((σ - 1) / σ) + (1 - γ) ^ (1 / σ) * K ^ ((σ - 1) / σ) =
      y ^ ((σ - 1) / σ) := by
  have hρ : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hσ) hσ0.ne'
  have hX : 0 ≤ γ ^ (1 / σ) * L ^ ((σ - 1) / σ) + (1 - γ) ^ (1 / σ) * K ^ ((σ - 1) / σ) := by
    have := rpow_nonneg hγ0 (1 / σ)
    have := rpow_nonneg (sub_nonneg.mpr hγ1) (1 / σ)
    have := rpow_pos_of_pos hL ((σ - 1) / σ)
    have := rpow_pos_of_pos hK ((σ - 1) / σ)
    positivity
  have he : σ / (σ - 1) = ((σ - 1) / σ)⁻¹ := (inv_div _ _).symm
  rw [← h, cesIndex, he, rpow_inv_rpow hX hρ]

/-- Two straight lines `g_i u + h_i v = P_i` with `g_1 h_2 − g_2 h_1 ≠ 0` meet at most once. -/
theorem cesCost_linear_unique {g1 h1 g2 h2 P1 P2 u v u' v' : ℝ} (hh1 : h1 ≠ 0)
    (hdet : g1 * h2 - g2 * h1 ≠ 0) (e1 : g1 * u + h1 * v = P1) (e2 : g2 * u + h2 * v = P2)
    (e1' : g1 * u' + h1 * v' = P1) (e2' : g2 * u' + h2 * v' = P2) : u = u' ∧ v = v' := by
  have hu : (u - u') * (g1 * h2 - g2 * h1) = 0 := by
    linear_combination h2 * e1 - h1 * e2 - h2 * e1' + h1 * e2'
  have hu' : u = u' := by
    rcases mul_eq_zero.mp hu with h | h
    · linarith
    · exact absurd h hdet
  refine ⟨hu', ?_⟩
  subst hu'
  have hv : h1 * (v - v') = 0 := by linear_combination e1 - e1'
  rcases mul_eq_zero.mp hv with h | h
  · exact absurd h hh1
  · linarith

/-- Feenstra, p. 28: "if the elasticities are the same across industries, then it is impossible
for the isoquants to intersect twice". For CES technologies with a common elasticity `σ ≠ 1`
and different weights `γ_1 ≠ γ_2`, the iso-cost curves `c_1(w, r) = p_1`, `c_2(w, r) = p_2`
meet at most once: the zero-profit conditions have at most one solution, so there is no factor
intensity reversal. -/
theorem lerner_ces_equalSigma_isocost {γ1 γ2 σ p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hne : γ1 ≠ γ2) (hσ : σ ≠ 1) :
    (lernerCESIsocostCrossings γ1 σ γ2 σ p1 p2).Subsingleton := by
  rintro ⟨w, r⟩ ⟨hw, hr, h1, h2⟩ ⟨w', r'⟩ ⟨hw', hr', h1', h2'⟩
  simp only at hw hr h1 h2 hw' hr' h1' h2'
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hdet : γ1 * (1 - γ2) - γ2 * (1 - γ1) ≠ 0 := by
    intro h
    apply hne
    linarith
  obtain ⟨hu, hv⟩ := cesCost_linear_unique (by linarith) hdet
    (cesCost_eq_linear hγ1.le hγ1'.le hσ hw hr h1) (cesCost_eq_linear hγ2.le hγ2'.le hσ hw hr h2)
    (cesCost_eq_linear hγ1.le hγ1'.le hσ hw' hr' h1')
    (cesCost_eq_linear hγ2.le hγ2'.le hσ hw' hr' h2')
  rw [rpow_left_injOn hα hw.le hw'.le hu, rpow_left_injOn hα hr.le hr'.le hv]

/-- Feenstra, p. 28: with a common elasticity of substitution `σ` (`0 < σ`, `σ ≠ 1`) and
different weights, the unit-value isoquants `f_1(L, K) = 1/p_1`, `f_2(L, K) = 1/p_2` of two CES
technologies meet at most once. -/
theorem lerner_ces_equalSigma_isoquants {γ1 γ2 σ p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hne : γ1 ≠ γ2) (hσ0 : 0 < σ) (hσ : σ ≠ 1) :
    (lernerCESIsoquantCrossings γ1 σ γ2 σ p1 p2).Subsingleton := by
  rintro ⟨L, K⟩ ⟨hL, hK, h1, h2⟩ ⟨L', K'⟩ ⟨hL', hK', h1', h2'⟩
  simp only at hL hK h1 h2 hL' hK' h1' h2'
  have hρ : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hσ) hσ0.ne'
  have hs : 1 / σ ≠ 0 := one_div_ne_zero hσ0.ne'
  have hc1 : 0 < 1 - γ1 := by linarith
  have hc2 : 0 < 1 - γ2 := by linarith
  have hdet : γ1 ^ (1 / σ) * (1 - γ2) ^ (1 / σ) - γ2 ^ (1 / σ) * (1 - γ1) ^ (1 / σ) ≠ 0 := by
    intro h
    rw [← mul_rpow hγ1.le hc2.le, ← mul_rpow hγ2.le hc1.le, sub_eq_zero] at h
    have := rpow_left_injOn hs (mul_nonneg hγ1.le hc2.le) (mul_nonneg hγ2.le hc1.le) h
    apply hne
    linarith
  obtain ⟨hu, hv⟩ := cesCost_linear_unique (rpow_pos_of_pos hc1 _).ne' hdet
    (cesIndex_eq_linear hγ1.le hγ1'.le hσ0 hσ hL hK h1)
    (cesIndex_eq_linear hγ2.le hγ2'.le hσ0 hσ hL hK h2)
    (cesIndex_eq_linear hγ1.le hγ1'.le hσ0 hσ hL' hK' h1')
    (cesIndex_eq_linear hγ2.le hγ2'.le hσ0 hσ hL' hK' h2')
  rw [rpow_left_injOn hρ hL.le hL'.le hu, rpow_left_injOn hρ hK.le hK'.le hv]

/-- The isoquant counterexample: CES technologies with weights and elasticities
`(γ_1, σ_1) = (1/2, 1/2)` and `(γ_2, σ_2) = (1/3, 1/3)` at prices `p = (9/8, 1)`. With
`u = 1/L`, `v = 1/K` the `1/p_1` isoquant is the line `u + v = 9/2` and the `1/p_2` isoquant is
the ellipse `u² + 8v² = 27`; in the positive quadrant they meet only at `(u, v) = (3, 3/2)`,
i.e. `(L, K) = (1/3, 2/3)` (the other root `(5, −1/2)` is outside). -/
theorem lerner_ces_isoquant_example :
    lernerCESIsoquantCrossings (1 / 2) (1 / 2) (1 / 3) (1 / 3) (9 / 8) 1 =
      {((1 : ℝ) / 3, (2 : ℝ) / 3)} := by
  ext ⟨L, K⟩
  simp only [lernerCESIsoquantCrossings, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq, cesIndex]
  norm_num
  constructor
  · rintro ⟨hL, hK, h1, h2⟩
    rw [rpow_neg_one, rpow_neg_one, rpow_neg_one, inv_eq_iff_eq_inv] at h1
    norm_num at h1
    have hY : 0 < 1 / 27 * (L ^ 2)⁻¹ + 8 / 27 * (K ^ 2)⁻¹ := by positivity
    have hY1 : 1 / 27 * (L ^ 2)⁻¹ + 8 / 27 * (K ^ 2)⁻¹ = 1 := by
      have h1mem : (1 : ℝ) ∈ {y : ℝ | 0 ≤ y} := by simp
      exact rpow_left_injOn (show (-(1 / 2) : ℝ) ≠ 0 by norm_num) hY.le h1mem
        (h2.trans (one_rpow _).symm)
    set u := L⁻¹ with hu
    set v := K⁻¹ with hv
    have hu0 : 0 < u := inv_pos.mpr hL
    have hv0 : 0 < v := inv_pos.mpr hK
    rw [← inv_pow, ← inv_pow, ← hu, ← hv] at hY1
    have hsum : u + v = 9 / 2 := by linarith
    have hv' : v = 9 / 2 - u := by linarith
    rw [hv'] at hY1 hv0
    have hq : (u - 3) * (u - 5) = 0 := by nlinarith
    have hu3 : u = 3 := by
      rcases mul_eq_zero.mp hq with h | h
      · linarith
      · linarith
    refine ⟨?_, ?_⟩
    · rw [← inv_inv L, ← hu, hu3]
      norm_num
    · rw [← inv_inv K, ← hv, hv', hu3]
      norm_num
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Feenstra, p. 28, **false as printed**: "if the elasticities of substitution differ across
industries … and the `1/p_i` isoquants intersect at least once, then … they intersect twice."
The CES technologies `(γ, σ) = (1/2, 1/2)` and `(1/3, 1/3)` with `p = (9/8, 1)` have different
elasticities and isoquants that meet exactly once (`lerner_ces_isoquant_example`). -/
theorem lerner_ces_twice_printed_false :
    ¬ (∀ γ1 σ1 γ2 σ2 p1 p2 : ℝ, 0 < γ1 → γ1 < 1 → 0 < γ2 → γ2 < 1 → 0 < σ1 → σ1 ≠ 1 →
      0 < σ2 → σ2 ≠ 1 → σ1 ≠ σ2 → 0 < p1 → 0 < p2 →
      (lernerCESIsoquantCrossings γ1 σ1 γ2 σ2 p1 p2).Nonempty →
      ∃ q ∈ lernerCESIsoquantCrossings γ1 σ1 γ2 σ2 p1 p2,
        ∃ q' ∈ lernerCESIsoquantCrossings γ1 σ1 γ2 σ2 p1 p2, q ≠ q') := by
  intro h
  obtain ⟨q, hq, q', hq', hne⟩ := h (1 / 2) (1 / 2) (1 / 3) (1 / 3) (9 / 8) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lerner_ces_isoquant_example]; exact Set.singleton_nonempty _)
  rw [lerner_ces_isoquant_example, Set.mem_singleton_iff] at hq hq'
  exact hne (hq.trans hq'.symm)

/-- The iso-cost counterexample: CES unit costs `(γ_1, σ_1) = (1/4, 1/2)` and
`(γ_2, σ_2) = (1/2, 3/4)` at prices `p = (49/16, 1)`. With `x = w^{1/4}`, `y = r^{1/4}` the curve
`c_1 = p_1` is the ellipse `x² + 3y² = 7` and `c_2 = p_2` is the line `x + y = 2`; in the
positive quadrant they meet only at `(x, y) = (1/2, 3/2)`, i.e. `(w, r) = (1/16, 81/16)` (the
other root `(5/2, −1/2)` is outside). -/
theorem lerner_ces_isocost_example :
    lernerCESIsocostCrossings (1 / 4) (1 / 2) (1 / 2) (3 / 4) (49 / 16) 1 =
      {((1 : ℝ) / 16, (81 : ℝ) / 16)} := by
  ext ⟨w, r⟩
  simp only [lernerCESIsocostCrossings, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hw, hr, h1, h2⟩
    have e1 := cesCost_eq_linear (by norm_num) (by norm_num) (by norm_num) hw hr h1
    have e2 := cesCost_eq_linear (by norm_num) (by norm_num) (by norm_num) hw hr h2
    norm_num at e1 e2
    -- `x = w^{1/4}`, `y = r^{1/4}`; `w^{1/2} = x²`
    set x := w ^ (1 / 4 : ℝ) with hx
    set y := r ^ (1 / 4 : ℝ) with hy
    have hx0 : 0 < x := rpow_pos_of_pos hw _
    have hy0 : 0 < y := rpow_pos_of_pos hr _
    have hwx : w ^ (1 / 2 : ℝ) = x ^ 2 := by
      rw [hx, ← rpow_natCast, ← rpow_mul hw.le]
      norm_num
    have hry : r ^ (1 / 2 : ℝ) = y ^ 2 := by
      rw [hy, ← rpow_natCast, ← rpow_mul hr.le]
      norm_num
    have hw4 : w = x ^ 4 := by
      rw [hx, ← rpow_natCast, ← rpow_mul hw.le]
      norm_num
    have hr4 : r = y ^ 4 := by
      rw [hy, ← rpow_natCast, ← rpow_mul hr.le]
      norm_num
    rw [hwx, hry] at e1
    have hy' : y = 2 - x := by linarith
    rw [hy'] at e1 hy0
    have hq : (2 * x - 1) * (2 * x - 5) = 0 := by nlinarith
    have hx1 : x = 1 / 2 := by
      rcases mul_eq_zero.mp hq with h | h
      · linarith
      · linarith
    refine ⟨?_, ?_⟩
    · rw [hw4, hx1]
      norm_num
    · rw [hr4, hy', hx1]
      norm_num
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;>
    · unfold cesCostFn
      norm_num

/-- Feenstra, p. 28, **false as printed** for the iso-cost curves of Figure 1.6 ("under exactly
the same conditions, the iso-cost lines … intersect twice"): the CES unit costs
`(γ, σ) = (1/4, 1/2)` and `(1/2, 3/4)` with `p = (49/16, 1)` have different elasticities and
iso-cost curves that meet exactly once (`lerner_ces_isocost_example`). -/
theorem lerner_ces_isocost_twice_printed_false :
    ¬ (∀ γ1 σ1 γ2 σ2 p1 p2 : ℝ, 0 < γ1 → γ1 < 1 → 0 < γ2 → γ2 < 1 → 0 < σ1 → σ1 ≠ 1 →
      0 < σ2 → σ2 ≠ 1 → σ1 ≠ σ2 → 0 < p1 → 0 < p2 →
      (lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2).Nonempty →
      ∃ q ∈ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2,
        ∃ q' ∈ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2, q ≠ q') := by
  intro h
  obtain ⟨q, hq, q', hq', hne⟩ := h (1 / 4) (1 / 2) (1 / 2) (3 / 4) (49 / 16) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lerner_ces_isocost_example]; exact Set.singleton_nonempty _)
  rw [lerner_ces_isocost_example, Set.mem_singleton_iff] at hq hq'
  exact hne (hq.trans hq'.symm)

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# CES technologies with elasticities on opposite sides of one: two crossings

Feenstra (2004), Chapter 1, Appendix, p. 28: the corrected form of the claim refuted in
`FeenstraTwoSectorModels.LernerCES` ("different elasticities and one intersection guarantee a
second one").

Along the ray `r/w = e^s`, the log unit cost of a CES industry is
`cesLogRay γ σ s = (1/(1−σ)) log(γ + (1−γ) e^{(1−σ)s})`, and `c(w, r) = w exp(cesLogRay γ σ s)`
(`cesCost_eq_exp_logRay`). Its derivative is the capital share `θ_K(s)` (`cesShare`), which
rises with `s` when `σ < 1` and falls when `σ > 1`. The iso-cost curves `c_1 = p_1`, `c_2 = p_2`
meet exactly where the gap `G(s) = cesLogRay_1(s) − cesLogRay_2(s)` equals `log p_1 − log p_2`,
one crossing for each such `s` (`lernerCES_mem_crossings_iff`).

When `σ_1 < 1 < σ_2`:

* `G' = θ_{1K} − θ_{2K}` is strictly increasing, so `G` is strictly convex
  (`lernerCESGap_strictConvexOn`) and the curves meet at most twice;
* `G(s) ≥ s + C_1` and `G(s) ≥ −s + C_2` (`lernerCESGap_ge_right`, `lernerCESGap_ge_left`),
  so `G → ∞` at both ends.

Hence (`lerner_ces_twice`): if the curves cross, in the sense that some point of the iso-cost
curve of industry 1 lies strictly on the far side of the curve of industry 2
(`c_1(w, r) = p_1`, `c_2(w, r) > p_2`), they meet **exactly twice**; if they only touch, they meet
at most once (`lerner_ces_touch_atMostOne`). `lerner_ces_twice_corrected` combines the two: an
intersection is either one of exactly two, or a single point of tangency.
`lerner_ces_twice_instance` shows that the crossing hypothesis holds for
`(γ, σ) = (1/2, 1/2)` and `(1/2, 2)` with `p = (1, 1/2)`.
-/

namespace Feenstra.TwoSectorModels

open Real Set ObstfeldRogoff.RealExchangeRate.CESIndex

/-- The log CES unit cost along the ray `r/w = e^s` (per unit wage):
`(1/(1−σ)) log(γ + (1−γ) e^{(1−σ)s})`. -/
noncomputable def cesLogRay (γ σ s : ℝ) : ℝ :=
  1 / (1 - σ) * log (γ + (1 - γ) * exp ((1 - σ) * s))

/-- The capital share of cost along the ray `r/w = e^s`:
`θ_K = (1−γ) e^{(1−σ)s} / (γ + (1−γ) e^{(1−σ)s})`. -/
noncomputable def cesShare (γ σ s : ℝ) : ℝ :=
  (1 - γ) * exp ((1 - σ) * s) / (γ + (1 - γ) * exp ((1 - σ) * s))

/-- The gap between the log unit costs of two CES industries along the ray `r/w = e^s`. -/
noncomputable def lernerCESGap (γ1 σ1 γ2 σ2 s : ℝ) : ℝ := cesLogRay γ1 σ1 s - cesLogRay γ2 σ2 s

/-- The argument `γ + (1−γ) e^{(1−σ)s}` of the log CES cost is positive. -/
theorem cesLogRay_arg_pos {γ σ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < γ + (1 - γ) * exp ((1 - σ) * s) := by
  have : 0 < 1 - γ := by linarith
  positivity

/-- The CES unit cost along a ray: `c(w, r) = w exp(cesLogRay γ σ (log (r/w)))`. -/
theorem cesCost_eq_exp_logRay {γ σ w r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 1)
    (hw : 0 < w) (hr : 0 < r) :
    cesCostFn γ σ w r = w * exp (cesLogRay γ σ (log (r / w))) := by
  rw [cesCost_eq_mul_cesPrice hγ0.le hγ1.le hσ hw hr.le]
  congr 1
  have hX := cesLogRay_arg_pos (σ := σ) (s := log (r / w)) hγ0 hγ1
  have hpr : cesPrice γ σ (r / w) =
      (γ + (1 - γ) * exp ((1 - σ) * log (r / w))) ^ (1 / (1 - σ)) := by
    unfold cesPrice
    rw [mul_comm (1 - σ), exp_mul, exp_log (div_pos hr hw)]
  rw [hpr, cesLogRay, ← log_rpow hX, exp_log (rpow_pos_of_pos hX _)]

/-- The point `(w, w e^s)` of the ray `r/w = e^s` has unit cost `w exp(cesLogRay γ σ s)`. -/
theorem cesCost_ray_point {γ σ w s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 1) (hw : 0 < w) :
    cesCostFn γ σ w (w * exp s) = w * exp (cesLogRay γ σ s) := by
  rw [cesCost_eq_exp_logRay hγ0 hγ1 hσ hw (mul_pos hw (exp_pos s)),
    mul_div_cancel_left₀ _ hw.ne', log_exp]

/-- The derivative of the log unit cost along the ray is the capital share (Shephard's lemma in
logs): `d cesLogRay / ds = θ_K(s)`. -/
theorem cesLogRay_hasDerivAt {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 1) (s : ℝ) :
    HasDerivAt (cesLogRay γ σ) (cesShare γ σ s) s := by
  have hα : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hX := cesLogRay_arg_pos (σ := σ) (s := s) hγ0 hγ1
  have h1 : HasDerivAt (fun s => (1 - σ) * s) (1 - σ) s := by
    simpa using (hasDerivAt_id s).const_mul (1 - σ)
  have h2 : HasDerivAt (fun s => γ + (1 - γ) * exp ((1 - σ) * s))
      ((1 - γ) * (exp ((1 - σ) * s) * (1 - σ))) s :=
    ((h1.exp).const_mul (1 - γ)).const_add γ
  have h3 := (h2.log hX.ne').const_mul (1 / (1 - σ))
  change HasDerivAt (fun s => 1 / (1 - σ) * log (γ + (1 - γ) * exp ((1 - σ) * s))) _ s
  convert h3 using 1
  unfold cesShare
  field_simp

/-- The capital share rises along the ray when `σ < 1`. -/
theorem cesShare_strictMono {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ < 1) :
    StrictMono (cesShare γ σ) := by
  intro a b hab
  have he : exp ((1 - σ) * a) < exp ((1 - σ) * b) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (by linarith))
  have hXa := cesLogRay_arg_pos (σ := σ) (s := a) hγ0 hγ1
  have hXb := cesLogRay_arg_pos (σ := σ) (s := b) hγ0 hγ1
  have hc : 0 < 1 - γ := by linarith
  unfold cesShare
  rw [div_lt_div_iff₀ hXa hXb]
  nlinarith [mul_pos (mul_pos hc hγ0) (sub_pos.mpr he)]

/-- The capital share falls along the ray when `σ > 1`. -/
theorem cesShare_strictAnti {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : 1 < σ) :
    StrictAnti (cesShare γ σ) := by
  intro a b hab
  have he : exp ((1 - σ) * b) < exp ((1 - σ) * a) :=
    exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (by linarith))
  have hXa := cesLogRay_arg_pos (σ := σ) (s := a) hγ0 hγ1
  have hXb := cesLogRay_arg_pos (σ := σ) (s := b) hγ0 hγ1
  have hc : 0 < 1 - γ := by linarith
  unfold cesShare
  rw [div_lt_div_iff₀ hXb hXa]
  nlinarith [mul_pos (mul_pos hc hγ0) (sub_pos.mpr he)]

/-- With `σ_1 < 1 < σ_2` the gap `G(s)` between the log unit costs is strictly convex in
`s = log(r/w)`: its derivative `θ_{1K} − θ_{2K}` is strictly increasing. -/
theorem lernerCESGap_strictConvexOn {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) :
    StrictConvexOn ℝ univ (lernerCESGap γ1 σ1 γ2 σ2) := by
  have hd : ∀ s, HasDerivAt (lernerCESGap γ1 σ1 γ2 σ2) (cesShare γ1 σ1 s - cesShare γ2 σ2 s) s :=
    fun s => (cesLogRay_hasDerivAt hγ1 hγ1' hσ1.ne s).sub
      (cesLogRay_hasDerivAt hγ2 hγ2' hσ2.ne' s)
  have hcont : Continuous (lernerCESGap γ1 σ1 γ2 σ2) :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hderiv : deriv (lernerCESGap γ1 σ1 γ2 σ2) =
      fun s => cesShare γ1 σ1 s - cesShare γ2 σ2 s := funext fun s => (hd s).deriv
  refine StrictMono.strictConvexOn_univ_of_deriv hcont ?_
  rw [hderiv]
  intro a b hab
  have h1 := cesShare_strictMono hγ1 hγ1' hσ1 hab
  have h2 := cesShare_strictAnti hγ2 hγ2' hσ2 hab
  simp only
  linarith

/-- The gap is continuous in `s`. -/
theorem lernerCESGap_continuous {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 ≠ 1) (hσ2 : σ2 ≠ 1) :
    Continuous (lernerCESGap γ1 σ1 γ2 σ2) :=
  continuous_iff_continuousAt.mpr fun s =>
    ((cesLogRay_hasDerivAt hγ1 hγ1' hσ1 s).sub (cesLogRay_hasDerivAt hγ2 hγ2' hσ2 s)).continuousAt

/-- Two lower bounds on the log of the CES cost argument. -/
theorem cesLogRay_log_bounds {γ σ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    log γ ≤ log (γ + (1 - γ) * exp ((1 - σ) * s)) ∧
      log (1 - γ) + (1 - σ) * s ≤ log (γ + (1 - γ) * exp ((1 - σ) * s)) := by
  have hc : 0 < 1 - γ := by linarith
  have he := exp_pos ((1 - σ) * s)
  refine ⟨log_le_log hγ0 (by nlinarith), ?_⟩
  rw [← log_exp ((1 - σ) * s), ← log_mul hc.ne' (exp_pos _).ne', log_exp]
  exact log_le_log (by positivity) (by linarith)

/-- With `σ_1 < 1 < σ_2`, `G(s) ≥ s + log(1−γ_1)/(1−σ_1) − log γ_2/(1−σ_2)`: the gap grows
without bound as `r/w → ∞`. -/
theorem lernerCESGap_ge_right {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (s : ℝ) :
    s + log (1 - γ1) / (1 - σ1) - log γ2 / (1 - σ2) ≤ lernerCESGap γ1 σ1 γ2 σ2 s := by
  obtain ⟨-, h1⟩ := cesLogRay_log_bounds (σ := σ1) (s := s) hγ1 hγ1'
  obtain ⟨h2, -⟩ := cesLogRay_log_bounds (σ := σ2) (s := s) hγ2 hγ2'
  have ha1 : 0 < 1 - σ1 := by linarith
  have ha2 : 1 - σ2 < 0 := by linarith
  have hn1 : 1 - σ1 ≠ 0 := ha1.ne'
  have hn2 : 1 - σ2 ≠ 0 := ha2.ne
  unfold lernerCESGap cesLogRay
  have e1 : s + log (1 - γ1) / (1 - σ1) = 1 / (1 - σ1) * (log (1 - γ1) + (1 - σ1) * s) := by
    field_simp
    ring
  have t1 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr ha1).le
  have t2 := mul_le_mul_of_nonpos_left h2 (one_div_neg.mpr ha2).le
  rw [div_eq_mul_one_div (log γ2), mul_comm (log γ2)]
  linarith

/-- With `σ_1 < 1 < σ_2`, `G(s) ≥ −s + log γ_1/(1−σ_1) − log(1−γ_2)/(1−σ_2)`: the gap grows
without bound as `r/w → 0`. -/
theorem lernerCESGap_ge_left {γ1 σ1 γ2 σ2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (s : ℝ) :
    -s + log γ1 / (1 - σ1) - log (1 - γ2) / (1 - σ2) ≤ lernerCESGap γ1 σ1 γ2 σ2 s := by
  obtain ⟨h1, -⟩ := cesLogRay_log_bounds (σ := σ1) (s := s) hγ1 hγ1'
  obtain ⟨-, h2⟩ := cesLogRay_log_bounds (σ := σ2) (s := s) hγ2 hγ2'
  have ha1 : 0 < 1 - σ1 := by linarith
  have ha2 : 1 - σ2 < 0 := by linarith
  have hn1 : 1 - σ1 ≠ 0 := ha1.ne'
  have hn2 : 1 - σ2 ≠ 0 := ha2.ne
  unfold lernerCESGap cesLogRay
  have e2 : s + log (1 - γ2) / (1 - σ2) = 1 / (1 - σ2) * (log (1 - γ2) + (1 - σ2) * s) := by
    field_simp
    ring
  have t1 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr ha1).le
  have t2 := mul_le_mul_of_nonpos_left h2 (one_div_neg.mpr ha2).le
  rw [div_eq_mul_one_div (log γ1), mul_comm (log γ1)]
  linarith

/-- A point `(w, r)` is an intersection of the iso-cost curves iff `s = log(r/w)` solves
`G(s) = log p_1 − log p_2` and `w = p_1 / exp(cesLogRay_1(s))`, `r = w e^s`. -/
theorem lernerCES_mem_crossings_iff {γ1 σ1 γ2 σ2 p1 p2 w r : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 ≠ 1) (hσ2 : σ2 ≠ 1) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    (w, r) ∈ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 ↔
      lernerCESGap γ1 σ1 γ2 σ2 (log (r / w)) = log p1 - log p2 ∧
        w = p1 / exp (cesLogRay γ1 σ1 (log (r / w))) ∧ r = w * exp (log (r / w)) ∧ 0 < w ∧
          0 < r := by
  constructor
  · rintro ⟨hw, hr, h1, h2⟩
    simp only at hw hr h1 h2
    rw [cesCost_eq_exp_logRay hγ1 hγ1' hσ1 hw hr] at h1
    rw [cesCost_eq_exp_logRay hγ2 hγ2' hσ2 hw hr] at h2
    refine ⟨?_, ?_, ?_, hw, hr⟩
    · unfold lernerCESGap
      rw [← h1, ← h2, log_mul hw.ne' (exp_pos _).ne', log_mul hw.ne' (exp_pos _).ne', log_exp,
        log_exp]
      ring
    · rw [← h1, mul_div_cancel_right₀ _ (exp_pos _).ne']
    · rw [exp_log (div_pos hr hw), mul_div_cancel₀ _ hw.ne']
  · rintro ⟨hG, hw1, hr1, hw, hr⟩
    generalize log (r / w) = s at hG hw1 hr1
    refine ⟨hw, hr, ?_, ?_⟩ <;> simp only <;> rw [hr1]
    · rw [cesCost_ray_point hγ1 hγ1' hσ1 hw, hw1, div_mul_cancel₀ _ (exp_pos _).ne']
    · rw [cesCost_ray_point hγ2 hγ2' hσ2 hw]
      unfold lernerCESGap at hG
      have : cesLogRay γ2 σ2 s = cesLogRay γ1 σ1 s - log p1 + log p2 := by linarith
      rw [this, exp_add, exp_sub, exp_log hp1, exp_log hp2, hw1]
      field_simp

/-- Every solution `s` of `G(s) = log p_1 − log p_2` gives an intersection of the iso-cost curves,
`(w, r) = (p_1 e^{−cesLogRay_1(s)}, w e^s)`. -/
theorem lernerCES_crossing_of_gap {γ1 σ1 γ2 σ2 p1 p2 s : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 ≠ 1) (hσ2 : σ2 ≠ 1) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hG : lernerCESGap γ1 σ1 γ2 σ2 s = log p1 - log p2) :
    (p1 / exp (cesLogRay γ1 σ1 s), p1 / exp (cesLogRay γ1 σ1 s) * exp s) ∈
      lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 := by
  have hw : 0 < p1 / exp (cesLogRay γ1 σ1 s) := div_pos hp1 (exp_pos _)
  rw [lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 hp1 hp2,
    mul_div_cancel_left₀ _ hw.ne', log_exp]
  exact ⟨hG, rfl, rfl, hw, mul_pos hw (exp_pos s)⟩

/-- A strictly convex function on `ℝ` takes no value at three points. -/
theorem lernerCES_strictConvex_three {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f) {x y z c : ℝ}
    (hxy : x < y) (hyz : y < z) (hx : f x = c) (hy : f y = c) (hz : f z = c) : False := by
  have hxz : 0 < z - x := by linarith
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) hxz
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) hxz
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have hcomb : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
  have := hf.2 (mem_univ x) (mem_univ z) (by linarith) ha hb hab
  simp only [smul_eq_mul] at this
  rw [hcomb, hx, hy, hz, ← add_mul, hab, one_mul] at this
  exact lt_irrefl _ this

/-- Feenstra, p. 28, corrected: CES industries with `σ_1 < 1 < σ_2`. If the iso-cost curves
`c_1(w, r) = p_1` and `c_2(w, r) = p_2` cross, in the sense that some point of the first lies
strictly on the far side of the second (`c_1(w, r) = p_1` and `c_2(w, r) > p_2`), then they
intersect **exactly twice**: there is a factor intensity reversal with exactly two solutions of
the zero-profit conditions. -/
theorem lerner_ces_twice {γ1 σ1 γ2 σ2 p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hcross : ∃ w r, 0 < w ∧ 0 < r ∧ cesCostFn γ1 σ1 w r = p1 ∧ p2 < cesCostFn γ2 σ2 w r) :
    ∃ q1 q2, q1 ≠ q2 ∧ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 = {q1, q2} := by
  set G := lernerCESGap γ1 σ1 γ2 σ2 with hGdef
  set ℓ := log p1 - log p2 with hℓ
  have hconv := lernerCESGap_strictConvexOn hγ1 hγ1' hγ2 hγ2' hσ1 hσ2
  have hcont := lernerCESGap_continuous hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne'
  -- the crossing point gives `G(s₀) < ℓ`
  obtain ⟨w, r, hw, hr, h1, h2⟩ := hcross
  set s0 := log (r / w)
  have hs0 : G s0 < ℓ := by
    rw [cesCost_eq_exp_logRay hγ1 hγ1' hσ1.ne hw hr] at h1
    rw [cesCost_eq_exp_logRay hγ2 hγ2' hσ2.ne' hw hr] at h2
    have hl2 := log_lt_log hp2 h2
    rw [← h1, log_mul hw.ne' (exp_pos _).ne', log_exp] at hℓ
    rw [log_mul hw.ne' (exp_pos _).ne', log_exp] at hl2
    rw [hℓ, hGdef]
    unfold lernerCESGap
    linarith
  -- a solution to the right of `s₀`
  set C1 := log (1 - γ1) / (1 - σ1) - log γ2 / (1 - σ2)
  set tR := max s0 (ℓ - C1) + 1
  have htR : s0 < tR := by simp only [tR]; linarith [le_max_left s0 (ℓ - C1)]
  have hGR : ℓ < G tR := by
    have := lernerCESGap_ge_right hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 tR
    have : ℓ - C1 < tR := by simp only [tR]; linarith [le_max_right s0 (ℓ - C1)]
    simp only [C1] at *
    linarith
  obtain ⟨sb, ⟨hsb0, -⟩, hsb⟩ :=
    intermediate_value_Ioo htR.le hcont.continuousOn ⟨hs0, hGR⟩
  -- a solution to the left of `s₀`
  set C2 := log γ1 / (1 - σ1) - log (1 - γ2) / (1 - σ2)
  set tL := min s0 (C2 - ℓ) - 1
  have htL : tL < s0 := by simp only [tL]; linarith [min_le_left s0 (C2 - ℓ)]
  have hGL : ℓ < G tL := by
    have := lernerCESGap_ge_left hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 tL
    have : tL < C2 - ℓ := by simp only [tL]; linarith [min_le_right s0 (C2 - ℓ)]
    simp only [C2] at *
    linarith
  obtain ⟨sa, ⟨-, hsa0⟩, hsa⟩ :=
    intermediate_value_Ioo' htL.le hcont.continuousOn ⟨hs0, hGL⟩
  have hab : sa < sb := hsa0.trans hsb0
  refine ⟨(p1 / exp (cesLogRay γ1 σ1 sa), p1 / exp (cesLogRay γ1 σ1 sa) * exp sa),
    (p1 / exp (cesLogRay γ1 σ1 sb), p1 / exp (cesLogRay γ1 σ1 sb) * exp sb), ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · intro h
    have hwpos : 0 < p1 / exp (cesLogRay γ1 σ1 sa) := div_pos hp1 (exp_pos _)
    simp only [Prod.mk.injEq] at h
    obtain ⟨hw', hr'⟩ := h
    rw [hw'] at hr'
    have hpos : 0 < p1 / exp (cesLogRay γ1 σ1 sb) := div_pos hp1 (exp_pos _)
    have := mul_left_cancel₀ hpos.ne' hr'
    exact hab.ne (exp_injective this)
  · rintro ⟨w', r'⟩ hq
    have hq' := (lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2).mp hq
    obtain ⟨hG', hw', hr', -, -⟩ := hq'
    set s := log (r' / w')
    have key : s = sa ∨ s = sb := by
      by_contra hne
      push Not at hne
      obtain ⟨hna, hnb⟩ := hne
      rcases lt_or_gt_of_ne hna with h | h
      · exact lernerCES_strictConvex_three hconv h hab hG' hsa hsb
      · rcases lt_or_gt_of_ne hnb with h' | h'
        · exact lernerCES_strictConvex_three hconv h h' hsa hG' hsb
        · exact lernerCES_strictConvex_three hconv hab h' hsa hsb hG'
    rcases key with h | h
    · left
      rw [Prod.mk.injEq, hr', hw', h]
      exact ⟨rfl, rfl⟩
    · right
      rw [Set.mem_singleton_iff, Prod.mk.injEq, hr', hw', h]
      exact ⟨rfl, rfl⟩
  · intro q hq
    rcases hq with rfl | hq
    · exact lernerCES_crossing_of_gap hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2 hsa
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact lernerCES_crossing_of_gap hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2 hsb

/-- Feenstra, p. 28, the complementary case: with `σ_1 < 1 < σ_2`, if the iso-cost curve of
industry 1 never lies strictly beyond that of industry 2 (`c_1 = p_1 ⇒ c_2 ≤ p_2`), the curves
only touch: they have at most one point in common. -/
theorem lerner_ces_touch_atMostOne {γ1 σ1 γ2 σ2 p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (htouch : ∀ w r, 0 < w → 0 < r → cesCostFn γ1 σ1 w r = p1 → cesCostFn γ2 σ2 w r ≤ p2) :
    (lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2).Subsingleton := by
  have hconv := lernerCESGap_strictConvexOn hγ1 hγ1' hγ2 hγ2' hσ1 hσ2
  -- `G ≥ ℓ` everywhere
  have hge : ∀ s, log p1 - log p2 ≤ lernerCESGap γ1 σ1 γ2 σ2 s := by
    intro s
    set w := p1 / exp (cesLogRay γ1 σ1 s)
    have hw : 0 < w := div_pos hp1 (exp_pos _)
    have h1' : w * exp (cesLogRay γ1 σ1 s) = p1 := div_mul_cancel₀ _ (exp_pos _).ne'
    have h1 : cesCostFn γ1 σ1 w (w * exp s) = p1 := by
      rw [cesCost_ray_point hγ1 hγ1' hσ1.ne hw, h1']
    have h2 := htouch w (w * exp s) hw (mul_pos hw (exp_pos s)) h1
    rw [cesCost_ray_point hγ2 hγ2' hσ2.ne' hw] at h2
    have hl := log_le_log (mul_pos hw (exp_pos _)) h2
    rw [log_mul hw.ne' (exp_pos _).ne', log_exp] at hl
    have hl1 : log w + cesLogRay γ1 σ1 s = log p1 := by
      rw [← h1', log_mul hw.ne' (exp_pos _).ne', log_exp]
    unfold lernerCESGap
    linarith
  rintro ⟨w, r⟩ hq ⟨w', r'⟩ hq'
  obtain ⟨hG, hw, hr, -, -⟩ :=
    (lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2).mp hq
  obtain ⟨hG', hw', hr', -, -⟩ :=
    (lernerCES_mem_crossings_iff hγ1 hγ1' hγ2 hγ2' hσ1.ne hσ2.ne' hp1 hp2).mp hq'
  set s := log (r / w)
  set s' := log (r' / w')
  have hss : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hconv.2 (mem_univ s) (mem_univ s') (ne_of_lt h) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have := hge (1 / 2 * s + 1 / 2 * s')
      linarith
    · have := hconv.2 (mem_univ s') (mem_univ s) (ne_of_lt h) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have := hge (1 / 2 * s' + 1 / 2 * s)
      linarith
  rw [Prod.mk.injEq, hr, hr', hw, hw', hss]
  exact ⟨rfl, rfl⟩

/-- Feenstra, p. 28, the corrected claim: CES industries with `σ_1 < 1 < σ_2` whose iso-cost
curves intersect at least once either intersect exactly twice, or intersect exactly once at a
point where they touch (the curve `c_1 = p_1` never lies strictly beyond `c_2 = p_2`). -/
theorem lerner_ces_twice_corrected {γ1 σ1 γ2 σ2 p1 p2 : ℝ} (hγ1 : 0 < γ1) (hγ1' : γ1 < 1)
    (hγ2 : 0 < γ2) (hγ2' : γ2 < 1) (hσ1 : σ1 < 1) (hσ2 : 1 < σ2) (hp1 : 0 < p1) (hp2 : 0 < p2)
    (hne : (lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2).Nonempty) :
    (∃ q1 q2, q1 ≠ q2 ∧ lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 = {q1, q2}) ∨
      ((∃ q, lernerCESIsocostCrossings γ1 σ1 γ2 σ2 p1 p2 = {q}) ∧
        ∀ w r, 0 < w → 0 < r → cesCostFn γ1 σ1 w r = p1 → cesCostFn γ2 σ2 w r ≤ p2) := by
  by_cases hcross : ∃ w r, 0 < w ∧ 0 < r ∧ cesCostFn γ1 σ1 w r = p1 ∧ p2 < cesCostFn γ2 σ2 w r
  · exact Or.inl (lerner_ces_twice hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 hp1 hp2 hcross)
  · right
    have htouch : ∀ w r, 0 < w → 0 < r → cesCostFn γ1 σ1 w r = p1 →
        cesCostFn γ2 σ2 w r ≤ p2 := by
      intro w r hw hr h1
      by_contra h2
      exact hcross ⟨w, r, hw, hr, h1, not_le.mp h2⟩
    refine ⟨?_, htouch⟩
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, (lerner_ces_touch_atMostOne hγ1 hγ1' hγ2 hγ2' hσ1 hσ2 hp1 hp2
      htouch).eq_singleton_of_mem hq⟩

/-- Non-vacuity of `lerner_ces_twice`: `(γ_1, σ_1) = (1/2, 1/2)`, `(γ_2, σ_2) = (1/2, 2)` and
`p = (1, 1/2)`. At `(w, r) = (1, 1)`, `c_1 = 1 = p_1` and `c_2 = 1 > p_2`, so the iso-cost curves
meet exactly twice. -/
theorem lerner_ces_twice_instance :
    ∃ q1 q2, q1 ≠ q2 ∧ lernerCESIsocostCrossings (1 / 2) (1 / 2) (1 / 2) 2 1 (1 / 2) = {q1, q2} :=
  lerner_ces_twice (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨1, 1, by norm_num, by norm_num, by unfold cesCostFn; norm_num,
      by unfold cesCostFn; norm_num⟩

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Differentiability of solution paths

General lemmas (no economics) that turn a defining equation `F(t, p(t)) = 0` into the
differentiability of the solution path `p`, with the explicit derivative. Two kinds of result:

* `..._exists`: `F` is `Cⁿ` (`n ≠ 0`) at a solution `(t₀, p₀)` and the derivative in the unknown is
  nondegenerate. Then a path through `p₀` exists, is `Cⁿ` at `t₀`, has the stated derivative, and
  near `(t₀, p₀)` the solutions of the equation are exactly the graph of the path
  (implicit function theorem, Mathlib's `ContDiffAt.implicitFunction`).
* `..._hasFDerivAt`, `..._hasDerivAt`: a *given* path of solutions which is merely continuous at
  `t₀` is differentiable there; `F` need only be differentiable at the one point.

Contents:

* vector unknown: `implicitPath_exists`, `implicitPath_hasFDerivAt`, uniqueness
  `solutionPath_eventuallyEq`;
* scalar unknown: `scalarPath_exists`, `scalarPath_hasFDerivAt` (parameter in a normed space),
  `scalarPath_exists_real`, `scalarPath_hasDerivAt` (real parameter, ordinary partial derivatives,
  derivative `-(a / b)`);
* continuity for free when the equation is strictly monotone in the unknown:
  `scalarPath_continuousAt_of_strictMonoOn`, `scalarPath_continuousAt_of_strictAntiOn`, and with
  the derivative `scalarPath_hasDerivAt_of_strictMonoOn`, `scalarPath_hasDerivAt_of_strictAntiOn`;
* separable equations `φ(x) = s`: `separablePath_exists`, `separablePath_hasDerivAt`,
  `separablePath_hasDerivAt_of_strictMonoOn`, `separablePath_hasDerivAt_of_strictAntiOn`;
* two equations in two unknowns with Cramer's rule: `pairPath_exists`, `pairPath_hasFDerivAt`,
  `pairPath_exists_real`, `pairPath_hasDerivAt`; separable systems `φ₁(x, y) = s₁`,
  `φ₂(x, y) = s₂`: `separablePair_exists`, `separablePair_hasDerivAt`;
* linear two-by-two systems with differentiable coefficients: `linearPair_iff`,
  `linearPair_hasDerivAt`, `linearPair_exists`;
* optimisers: `extremumPath_hasDerivAt` (path of local extrema, from the second-order condition)
  and `envelopePath_hasFDerivAt`, `envelopePath_hasDerivAt` (envelope theorem for a continuous
  path of maximisers, with no differentiability of the maximiser).
-/

namespace Feenstra.TwoSectorModels

open Filter Topology Asymptotics
open scoped ContDiff

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Local uniqueness of solution paths: if near `(t₀, p₀)` the solutions are exactly the graph of
`p`, then every path of solutions that is continuous at `t₀` and passes through `p₀` agrees with
`p` near `t₀`. -/
theorem solutionPath_eventuallyEq {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    {S : T × U → Prop} {p q : T → U} {t₀ : T} {p₀ : U}
    (hiff : ∀ᶠ v in 𝓝 (t₀, p₀), S v ↔ v.2 = p v.1) (hq : ContinuousAt q t₀) (hq0 : q t₀ = p₀)
    (hS : ∀ᶠ t in 𝓝 t₀, S (t, q t)) : q =ᶠ[𝓝 t₀] p := by
  have hc : Tendsto (fun t => (t, q t)) (𝓝 t₀) (𝓝 (t₀, p₀)) := by
    rw [← hq0]; exact continuousAt_id.prodMk hq
  filter_upwards [hc.eventually hiff, hS] with t h1 h2
  exact h1.1 h2

/-- Continuous solutions are differentiable (vector unknown): if `F` is differentiable at
`(t₀, p t₀)`, its derivative in the unknown is the isomorphism `B`, and `p` is a path of solutions
of `F(t, p t) = 0` continuous at `t₀`, then `p` is differentiable at `t₀` with derivative
`-B⁻¹ ∘ ∂F/∂t`. -/
theorem implicitPath_hasFDerivAt {F : E × G → H} {F' : E × G →L[ℝ] H} {B : G ≃L[ℝ] H}
    {p : E → G} {t₀ : E} (hF : HasFDerivAt F F' (t₀, p t₀)) (hB : ∀ q, F' (0, q) = B q)
    (hp : ContinuousAt p t₀) (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) :
    HasFDerivAt p (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G)) t₀ := by
  have hc : Tendsto (fun t => (t, p t)) (𝓝 t₀) (𝓝 (t₀, p t₀)) := continuousAt_id.prodMk hp
  -- the increment of the path
  set z : E → E × G := fun t => (t, p t) - (t₀, p t₀) with hz
  set u : E → G := fun t => p t - p t₀ -
    (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G)) (t - t₀) with hu
  have h1 : (fun t => F' (z t)) =o[𝓝 t₀] z := by
    have h := hF.isLittleO.comp_tendsto hc
    refine (h.neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsol] with t ht
    simp only [Function.comp_apply, ht, hsol.self_of_nhds, sub_zero, zero_sub, neg_neg, hz]
  have hzdec : ∀ t, F' (z t) = F' (t - t₀, 0) + B (p t - p t₀) := by
    intro t
    rw [← hB, ← map_add]
    simp [hz]
  have hub : ∀ t, u t = B.symm (F' (z t)) := by
    intro t
    rw [hzdec, map_add, ContinuousLinearEquiv.symm_apply_apply]
    simp only [hu, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe]
    abel
  have h2 : u =o[𝓝 t₀] z := by
    have : u = fun t => (B.symm : H →L[ℝ] G) (F' (z t)) := funext hub
    rw [this]
    exact (ContinuousLinearMap.isBigO_comp _ _ _).trans_isLittleO h1
  have h3 : (fun t => ((0 : E), u t)) =o[𝓝 t₀] z := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)) h2
    simp [Prod.norm_def]
  have h4 : z =O[𝓝 t₀] fun t => t - t₀ := by
    refine h3.right_isBigO_sub.trans ?_
    have : (fun t => z t - ((0 : E), u t)) = fun t =>
        ((ContinuousLinearMap.id ℝ E).prod
          (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G))) (t - t₀) := by
      funext t
      simp only [hz, hu, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
      ext1
      · simp
      · simp only [Prod.snd_sub]; abel
    rw [this]
    exact ContinuousLinearMap.isBigO_comp _ _ _
  exact HasFDerivAt.of_isLittleO (h2.trans_isBigO h4)

/-- Implicit function theorem for solution paths (vector unknown): if `F` is `Cⁿ` (`n ≠ 0`) at a
solution `(t₀, p₀)` of `F = 0` and its derivative in the unknown is the isomorphism `B`, there is
a `Cⁿ` path of solutions through `p₀`, with derivative `-B⁻¹ ∘ ∂F/∂t`, and near `(t₀, p₀)` there
are no other solutions. -/
theorem implicitPath_exists [CompleteSpace E] [CompleteSpace G] [CompleteSpace H] {n : ℕ∞ω}
    (hn : n ≠ 0) {F : E × G → H} {F' : E × G →L[ℝ] H} {B : G ≃L[ℝ] H} {t₀ : E} {p₀ : G}
    (hC : ContDiffAt ℝ n F (t₀, p₀)) (hF : HasFDerivAt F F' (t₀, p₀)) (h0 : F (t₀, p₀) = 0)
    (hB : ∀ q, F' (0, q) = B q) :
    ∃ p : E → G, p t₀ = p₀ ∧ ContDiffAt ℝ n p t₀ ∧
      HasFDerivAt p (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) ∧ ∀ᶠ v in 𝓝 (t₀, p₀), F v = 0 ↔ v.2 = p v.1 := by
  have hinv : (fderiv ℝ F (t₀, p₀) ∘L ContinuousLinearMap.inr ℝ E G).IsInvertible := by
    refine ⟨B, ?_⟩
    ext q
    rw [hF.fderiv]
    simp [hB]
  have hself := hC.implicitFunction_apply_self hn hinv
  have hCp := hC.contDiffAt_implicitFunction hn hinv
  have hev := hC.eventually_apply_implicitFunction hn hinv
  simp only [h0] at hself hCp hev
  refine ⟨hC.implicitFunction hn hinv, hself, hCp, ?_, hev, ?_⟩
  · exact implicitPath_hasFDerivAt (by rw [hself]; exact hF) hB hCp.continuousAt hev
  · filter_upwards [hC.eventually_apply_eq_iff_implicitFunction hn hinv] with v hv
    rw [h0] at hv
    rw [hv, eq_comm]

/-- The isomorphism of `ℝ` given by multiplication by `b ≠ 0`, used for scalar equations. -/
noncomputable def scalarPathEquiv (b : ℝ) (hb : b ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse (b • ContinuousLinearMap.id ℝ ℝ)
    (b⁻¹ • ContinuousLinearMap.id ℝ ℝ) (fun x => by simp [hb]) (fun x => by simp [hb])

/-- The inverse of `scalarPathEquiv b` is multiplication by `b⁻¹`. -/
theorem scalarPathEquiv_symm_apply (b : ℝ) (hb : b ≠ 0) (x : ℝ) :
    (scalarPathEquiv b hb).symm x = b⁻¹ * x := rfl

/-- The derivative of a scalar function in the unknown is multiplication by `F'(0, 1)`. -/
theorem scalarPath_partial (F' : E × ℝ →L[ℝ] ℝ) (hb : F' (0, 1) ≠ 0) (q : ℝ) :
    F' (0, q) = scalarPathEquiv (F' (0, 1)) hb q := by
  have : ((0 : E), q) = q • ((0 : E), (1 : ℝ)) := by simp
  rw [this, map_smul]
  simp [scalarPathEquiv, mul_comm]

/-- The two forms of the derivative of a scalar solution path. -/
theorem scalarPath_derivative_eq (F' : E × ℝ →L[ℝ] ℝ) (hb : F' (0, 1) ≠ 0) :
    -(((scalarPathEquiv (F' (0, 1)) hb).symm : ℝ →L[ℝ] ℝ) ∘L F' ∘L
        ContinuousLinearMap.inl ℝ E ℝ) =
      -((F' (0, 1))⁻¹ • (F' ∘L ContinuousLinearMap.inl ℝ E ℝ)) := by
  ext v
  simp [scalarPathEquiv_symm_apply]

/-- Continuous solutions are differentiable (one equation, one unknown, parameter in a normed
space): if `F(t, p t) = 0` near `t₀`, `p` is continuous at `t₀`, `F` is differentiable at
`(t₀, p t₀)` and `∂F/∂p = F'(0, 1) ≠ 0`, then `p` has derivative `-(∂F/∂p)⁻¹ ∂F/∂t` at `t₀`. -/
theorem scalarPath_hasFDerivAt {F : E × ℝ → ℝ} {F' : E × ℝ →L[ℝ] ℝ} {p : E → ℝ} {t₀ : E}
    (hF : HasFDerivAt F F' (t₀, p t₀)) (hb : F' (0, 1) ≠ 0) (hp : ContinuousAt p t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) :
    HasFDerivAt p (-((F' (0, 1))⁻¹ • (F' ∘L ContinuousLinearMap.inl ℝ E ℝ))) t₀ :=
  scalarPath_derivative_eq F' hb ▸
    implicitPath_hasFDerivAt hF (scalarPath_partial F' hb) hp hsol

/-- Implicit function theorem, one equation in one unknown, parameter in a complete normed space:
a `Cⁿ` path of solutions exists through `(t₀, p₀)`, has derivative `-(∂F/∂p)⁻¹ ∂F/∂t`, and is
locally the only solution. -/
theorem scalarPath_exists [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0) {F : E × ℝ → ℝ}
    {F' : E × ℝ →L[ℝ] ℝ} {t₀ : E} {p₀ : ℝ} (hC : ContDiffAt ℝ n F (t₀, p₀))
    (hF : HasFDerivAt F F' (t₀, p₀)) (h0 : F (t₀, p₀) = 0) (hb : F' (0, 1) ≠ 0) :
    ∃ p : E → ℝ, p t₀ = p₀ ∧ ContDiffAt ℝ n p t₀ ∧
      HasFDerivAt p (-((F' (0, 1))⁻¹ • (F' ∘L ContinuousLinearMap.inl ℝ E ℝ))) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) ∧ ∀ᶠ v in 𝓝 (t₀, p₀), F v = 0 ↔ v.2 = p v.1 :=
  scalarPath_derivative_eq F' hb ▸ implicitPath_exists hn hC hF h0 (scalarPath_partial F' hb)

/-- The partial derivatives of a function of two real variables, read off its derivative. -/
theorem scalarPath_partials_eq {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {t₀ p₀ a b : ℝ}
    (hF : HasFDerivAt F F' (t₀, p₀)) (ha : HasDerivAt (fun t => F (t, p₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b p₀) : F' (1, 0) = a ∧ F' (0, 1) = b := by
  have h1 : HasDerivAt (fun t => F (t, p₀)) (F' (1, 0)) t₀ :=
    hF.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ p₀))
  have h2 : HasDerivAt (fun q => F (t₀, q)) (F' (0, 1)) p₀ :=
    hF.comp_hasDerivAt p₀ ((hasDerivAt_const p₀ t₀).prodMk (hasDerivAt_id p₀))
  exact ⟨h1.unique ha, h2.unique hb⟩

/-- Continuous solutions are differentiable, real parameter, with ordinary partial derivatives:
if `F(t, p t) = 0` near `t₀`, `p` is continuous at `t₀`, `F` is differentiable at `(t₀, p t₀)` with
`∂F/∂t = a` and `∂F/∂p = b ≠ 0`, then `p'(t₀) = -(a / b)`. -/
theorem scalarPath_hasDerivAt {F : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {t₀ a b : ℝ}
    (hF : DifferentiableAt ℝ F (t₀, p t₀)) (ha : HasDerivAt (fun t => F (t, p t₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b (p t₀)) (hb0 : b ≠ 0) (hp : ContinuousAt p t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) : HasDerivAt p (-(a / b)) t₀ := by
  obtain ⟨e1, e2⟩ := scalarPath_partials_eq hF.hasFDerivAt ha hb
  refine (scalarPath_hasFDerivAt hF.hasFDerivAt (by rwa [e2]) hp hsol).hasDerivAt.congr_deriv ?_
  simp [e1, e2, div_eq_inv_mul]

/-- Implicit function theorem, one equation in one unknown, real parameter, with ordinary partial
derivatives `∂F/∂t = a`, `∂F/∂p = b ≠ 0` at the solution `(t₀, p₀)`: a `Cⁿ` path of solutions
exists with `p'(t₀) = -(a / b)` and is locally the only solution. -/
theorem scalarPath_exists_real {n : ℕ∞ω} (hn : n ≠ 0) {F : ℝ × ℝ → ℝ} {t₀ p₀ a b : ℝ}
    (hC : ContDiffAt ℝ n F (t₀, p₀)) (h0 : F (t₀, p₀) = 0)
    (ha : HasDerivAt (fun t => F (t, p₀)) a t₀) (hb : HasDerivAt (fun q => F (t₀, q)) b p₀)
    (hb0 : b ≠ 0) :
    ∃ p : ℝ → ℝ, p t₀ = p₀ ∧ ContDiffAt ℝ n p t₀ ∧ HasDerivAt p (-(a / b)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) ∧ ∀ᶠ v in 𝓝 (t₀, p₀), F v = 0 ↔ v.2 = p v.1 := by
  have hD := hC.differentiableAt hn
  obtain ⟨-, e2⟩ := scalarPath_partials_eq hD.hasFDerivAt ha hb
  obtain ⟨p, hp0, hpC, -, hsol, hiff⟩ :=
    scalarPath_exists hn hC hD.hasFDerivAt h0 (by rwa [e2])
  subst hp0
  exact ⟨p, rfl, hpC, scalarPath_hasDerivAt hD ha hb hb0 hpC.continuousAt hsol, hsol, hiff⟩

/-- Continuity of a solution path from monotonicity: if `F(t, ·)` is strictly increasing on a
neighbourhood `D` of `p t₀` (for `t` near `t₀`), `F(·, q)` is continuous at `t₀` for `q ∈ D`, and
`p t ∈ D` solves `F(t, p t) = 0` near `t₀`, then `p` is continuous at `t₀`. -/
theorem scalarPath_continuousAt_of_strictMonoOn {T : Type*} [TopologicalSpace T] {F : T × ℝ → ℝ}
    {D : Set ℝ} {p : T → ℝ} {t₀ : T} (hD : D ∈ 𝓝 (p t₀))
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) : ContinuousAt p t₀ := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hD
  have hD0 := hmem.self_of_nhds
  have hm0 := hmono.self_of_nhds
  have h0 := hsol.self_of_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt ha hl)
    have hqD : q ∈ D := hsub ⟨(le_max_right _ _).trans_lt hq1, hq2.trans hu⟩
    have hneg : F (t₀, q) < 0 := h0 ▸ hm0 hqD hD0 hq2
    filter_upwards [(hcont q hqD).eventually (Iio_mem_nhds hneg), hmono, hmem, hsol]
      with t h1 h2 h3 h4
    refine ((le_max_left _ _).trans_lt hq1).trans ((h2.lt_iff_lt hqD h3).1 ?_)
    simp only [h4]
    exact h1
  · obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min ha hu)
    have hqD : q ∈ D := hsub ⟨hl.trans hq1, hq2.trans_le (min_le_right _ _)⟩
    have hpos : 0 < F (t₀, q) := h0 ▸ hm0 hD0 hqD hq1
    filter_upwards [(hcont q hqD).eventually (Ioi_mem_nhds hpos), hmono, hmem, hsol]
      with t h1 h2 h3 h4
    refine ((h2.lt_iff_lt h3 hqD).1 ?_).trans (hq2.trans_le (min_le_left _ _))
    simp only [h4]
    exact h1

/-- Continuity of a solution path from monotonicity, `F(t, ·)` strictly decreasing (for example
the first-order condition of a strictly concave problem). -/
theorem scalarPath_continuousAt_of_strictAntiOn {T : Type*} [TopologicalSpace T] {F : T × ℝ → ℝ}
    {D : Set ℝ} {p : T → ℝ} {t₀ : T} (hD : D ∈ 𝓝 (p t₀))
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) : ContinuousAt p t₀ :=
  scalarPath_continuousAt_of_strictMonoOn (F := fun v => -F v) hD
    (hanti.mono fun _ h => h.neg) (fun q hq => (hcont q hq).neg) hmem
    (hsol.mono fun t ht => by simp only [ht, neg_zero])

/-- Solutions of a strictly increasing equation are differentiable, with no continuity assumption
on the path: `p'(t₀) = -(a / b)`. -/
theorem scalarPath_hasDerivAt_of_strictMonoOn {F : ℝ × ℝ → ℝ} {D : Set ℝ} {p : ℝ → ℝ}
    {t₀ a b : ℝ} (hD : D ∈ 𝓝 (p t₀))
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) (hF : DifferentiableAt ℝ F (t₀, p t₀))
    (ha : HasDerivAt (fun t => F (t, p t₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b (p t₀)) (hb0 : b ≠ 0) :
    HasDerivAt p (-(a / b)) t₀ :=
  scalarPath_hasDerivAt hF ha hb hb0
    (scalarPath_continuousAt_of_strictMonoOn hD hmono hcont hmem hsol) hsol

/-- Solutions of a strictly decreasing equation are differentiable, with no continuity assumption
on the path: `p'(t₀) = -(a / b)`. -/
theorem scalarPath_hasDerivAt_of_strictAntiOn {F : ℝ × ℝ → ℝ} {D : Set ℝ} {p : ℝ → ℝ}
    {t₀ a b : ℝ} (hD : D ∈ 𝓝 (p t₀))
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) (hF : DifferentiableAt ℝ F (t₀, p t₀))
    (ha : HasDerivAt (fun t => F (t, p t₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b (p t₀)) (hb0 : b ≠ 0) :
    HasDerivAt p (-(a / b)) t₀ :=
  scalarPath_hasDerivAt hF ha hb hb0
    (scalarPath_continuousAt_of_strictAntiOn hD hanti hcont hmem hsol) hsol

/-- Separable equation `φ(x(t)) = s(t)`: a continuous solution has `x' = s' / φ'(x)`. -/
theorem separablePath_hasDerivAt {φ s x : ℝ → ℝ} {φ' s' t₀ : ℝ} (hφ : HasDerivAt φ φ' (x t₀))
    (hs : HasDerivAt s s' t₀) (hφ0 : φ' ≠ 0) (hx : ContinuousAt x t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, φ (x t) = s t) : HasDerivAt x (s' / φ') t₀ := by
  have hF : DifferentiableAt ℝ (fun v : ℝ × ℝ => φ v.2 - s v.1) (t₀, x t₀) :=
    (hφ.differentiableAt.comp (t₀, x t₀) differentiableAt_snd).sub
      (hs.differentiableAt.comp (t₀, x t₀) differentiableAt_fst)
  have h := scalarPath_hasDerivAt (F := fun v : ℝ × ℝ => φ v.2 - s v.1) hF
    (hs.const_sub (φ (x t₀))) (hφ.sub_const (s t₀)) hφ0 hx
    (hsol.mono fun t ht => by simp only [ht, sub_self])
  exact h.congr_deriv (by rw [neg_div, neg_neg])

/-- Separable equation `φ(x) = s`: if `φ` is `Cⁿ` at `x₀` with `φ'(x₀) ≠ 0`, the solution is a
`Cⁿ` function of `s` near `φ(x₀)`, with derivative `1 / φ'(x₀)`, and is locally unique. Compose it
with a differentiable `s(t)` for a parametrised right-hand side. -/
theorem separablePath_exists {n : ℕ∞ω} (hn : n ≠ 0) {φ : ℝ → ℝ} {φ' x₀ : ℝ}
    (hC : ContDiffAt ℝ n φ x₀) (hφ : HasDerivAt φ φ' x₀) (hφ0 : φ' ≠ 0) :
    ∃ x : ℝ → ℝ, x (φ x₀) = x₀ ∧ ContDiffAt ℝ n x (φ x₀) ∧ HasDerivAt x (1 / φ') (φ x₀) ∧
      (∀ᶠ s in 𝓝 (φ x₀), φ (x s) = s) ∧
      ∀ᶠ v in 𝓝 (φ x₀, x₀), φ v.2 = v.1 ↔ v.2 = x v.1 := by
  have hCF : ContDiffAt ℝ n (fun v : ℝ × ℝ => φ v.2 - v.1) (φ x₀, x₀) :=
    (ContDiffAt.comp (φ x₀, x₀) hC contDiffAt_snd).sub contDiffAt_fst
  obtain ⟨x, h0, h1, h2, h3, h4⟩ := scalarPath_exists_real hn
    (F := fun v : ℝ × ℝ => φ v.2 - v.1) hCF (sub_self _)
    ((hasDerivAt_id (φ x₀)).const_sub (φ x₀)) (hφ.sub_const (φ x₀)) hφ0
  refine ⟨x, h0, h1, h2.congr_deriv (by rw [neg_div, neg_neg]), ?_, ?_⟩
  · exact h3.mono fun s hs => sub_eq_zero.1 hs
  · exact h4.mono fun v hv => by rw [← hv, sub_eq_zero]

/-- Separable equation `φ(x(t)) = s(t)` with `φ` strictly increasing on a neighbourhood `D` of
`x t₀`: any solution path in `D` has `x' = s' / φ'(x)`; continuity of the path is not assumed. -/
theorem separablePath_hasDerivAt_of_strictMonoOn {φ s x : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ : ℝ}
    (hD : D ∈ 𝓝 (x t₀)) (hmono : StrictMonoOn φ D) (hmem : ∀ᶠ t in 𝓝 t₀, x t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, φ (x t) = s t) (hφ : HasDerivAt φ φ' (x t₀)) (hs : HasDerivAt s s' t₀)
    (hφ0 : φ' ≠ 0) : HasDerivAt x (s' / φ') t₀ := by
  refine separablePath_hasDerivAt hφ hs hφ0 ?_ hsol
  refine scalarPath_continuousAt_of_strictMonoOn (F := fun v : ℝ × ℝ => φ v.2 - s v.1) hD
    (Eventually.of_forall fun t a ha b hb hab => ?_) (fun q _ => ?_) hmem
    (hsol.mono fun t ht => by simp only [ht, sub_self])
  · exact sub_lt_sub_right (hmono ha hb hab) _
  · exact continuousAt_const.sub hs.continuousAt

/-- Separable equation `φ(x(t)) = s(t)` with `φ` strictly decreasing on a neighbourhood `D` of
`x t₀`: any solution path in `D` has `x' = s' / φ'(x)`; continuity of the path is not assumed. -/
theorem separablePath_hasDerivAt_of_strictAntiOn {φ s x : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ : ℝ}
    (hD : D ∈ 𝓝 (x t₀)) (hanti : StrictAntiOn φ D) (hmem : ∀ᶠ t in 𝓝 t₀, x t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, φ (x t) = s t) (hφ : HasDerivAt φ φ' (x t₀)) (hs : HasDerivAt s s' t₀)
    (hφ0 : φ' ≠ 0) : HasDerivAt x (s' / φ') t₀ := by
  have h := separablePath_hasDerivAt_of_strictMonoOn (φ := fun q => -φ q) (s := fun t => -s t) hD
    hanti.neg hmem (hsol.mono fun t ht => by simp only [ht]) hφ.neg hs.neg (neg_ne_zero.2 hφ0)
  exact h.congr_deriv (neg_div_neg_eq _ _)

/-- The isomorphism of `ℝ²` with matrix `(a, b; c, d)`, `ad - bc ≠ 0`, used for two equations in
two unknowns; its inverse is Cramer's rule. -/
noncomputable def pairPathEquiv (a b c d : ℝ) (hD : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((a * d - b * c)⁻¹ • (d • ContinuousLinearMap.fst ℝ ℝ ℝ -
        b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((a * d - b * c)⁻¹ • (a • ContinuousLinearMap.snd ℝ ℝ ℝ -
        c • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun x => by
      have h := inv_mul_cancel₀ hD
      ext
      · simp
        linear_combination x.1 * h
      · simp
        linear_combination x.2 * h)
    (fun x => by
      have h := inv_mul_cancel₀ hD
      ext
      · simp
        linear_combination x.1 * h
      · simp
        linear_combination x.2 * h)

/-- The inverse of `pairPathEquiv` is Cramer's rule. -/
theorem pairPathEquiv_symm_apply (a b c d : ℝ) (hD : a * d - b * c ≠ 0) (x : ℝ × ℝ) :
    (pairPathEquiv a b c d hD).symm x = ((a * d - b * c)⁻¹ * (d * x.1 - b * x.2),
      (a * d - b * c)⁻¹ * (a * x.2 - c * x.1)) := rfl

/-- The derivative of a pair of functions in the two unknowns, as the matrix of partials. -/
theorem pairPath_partial (F₁' F₂' : E × ℝ × ℝ →L[ℝ] ℝ)
    (hD : F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0) ≠ 0) (q : ℝ × ℝ) :
    (F₁'.prod F₂') (0, q) = pairPathEquiv (F₁' (0, 1, 0)) (F₁' (0, 0, 1)) (F₂' (0, 1, 0))
      (F₂' (0, 0, 1)) hD q := by
  have e : ((0 : E), q) =
      q.1 • ((0 : E), (1 : ℝ), (0 : ℝ)) + q.2 • ((0 : E), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [e, map_add, map_smul, map_smul]
  ext
  · simp [pairPathEquiv, mul_comm]
  · simp [pairPathEquiv, mul_comm]

/-- Continuous solutions are differentiable (two equations, two unknowns, parameter in a normed
space). If `(x, y)` solves `F₁(t, x, y) = 0`, `F₂(t, x, y) = 0` near `t₀`, is continuous at `t₀`,
and `D = F₁ₓF₂ᵧ - F₁ᵧF₂ₓ ≠ 0` there, then `x` and `y` are differentiable at `t₀` with Cramer's
derivatives `x' = (F₁ᵧ F₂ₜ - F₂ᵧ F₁ₜ)/D`, `y' = (F₂ₓ F₁ₜ - F₁ₓ F₂ₜ)/D`. -/
theorem pairPath_hasFDerivAt {F₁ F₂ : E × ℝ × ℝ → ℝ} {F₁' F₂' : E × ℝ × ℝ →L[ℝ] ℝ}
    {x y : E → ℝ} {t₀ : E} (hF₁ : HasFDerivAt F₁ F₁' (t₀, x t₀, y t₀))
    (hF₂ : HasFDerivAt F₂ F₂' (t₀, x t₀, y t₀))
    (hD : F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0) ≠ 0)
    (hx : ContinuousAt x t₀) (hy : ContinuousAt y t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0) (h₂ : ∀ᶠ t in 𝓝 t₀, F₂ (t, x t, y t) = 0) :
    HasFDerivAt x ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₁' (0, 0, 1) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₂' (0, 0, 1) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ ∧
      HasFDerivAt y ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₂' (0, 1, 0) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₁' (0, 1, 0) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ := by
  have h := implicitPath_hasFDerivAt (F := fun v => (F₁ v, F₂ v)) (p := fun t => (x t, y t))
    (hF₁.prodMk hF₂) (pairPath_partial F₁' F₂' hD) (hx.prodMk hy)
    (by filter_upwards [h₁, h₂] with t a b; simp only [a, b]; rfl)
  constructor
  · refine (hasFDerivAt_fst.comp t₀ h).congr_fderiv ?_
    ext v
    simp [pairPathEquiv_symm_apply]
    ring
  · refine (hasFDerivAt_snd.comp t₀ h).congr_fderiv ?_
    ext v
    simp [pairPathEquiv_symm_apply]
    ring

/-- Implicit function theorem, two equations in two unknowns, parameter in a complete normed
space, with explicit determinant `D ≠ 0`: a `Cⁿ` pair of paths of solutions exists through
`(x₀, y₀)`, with Cramer's derivatives, and is locally the only solution. -/
theorem pairPath_exists [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0) {F₁ F₂ : E × ℝ × ℝ → ℝ}
    {F₁' F₂' : E × ℝ × ℝ →L[ℝ] ℝ} {t₀ : E} {x₀ y₀ : ℝ} (hC₁ : ContDiffAt ℝ n F₁ (t₀, x₀, y₀))
    (hC₂ : ContDiffAt ℝ n F₂ (t₀, x₀, y₀)) (hF₁ : HasFDerivAt F₁ F₁' (t₀, x₀, y₀))
    (hF₂ : HasFDerivAt F₂ F₂' (t₀, x₀, y₀)) (h₁ : F₁ (t₀, x₀, y₀) = 0)
    (h₂ : F₂ (t₀, x₀, y₀) = 0)
    (hD : F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0) ≠ 0) :
    ∃ x y : E → ℝ, x t₀ = x₀ ∧ y t₀ = y₀ ∧ ContDiffAt ℝ n x t₀ ∧ ContDiffAt ℝ n y t₀ ∧
      HasFDerivAt x ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₁' (0, 0, 1) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₂' (0, 0, 1) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ ∧
      HasFDerivAt y ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₂' (0, 1, 0) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₁' (0, 1, 0) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0 ∧ F₂ (t, x t, y t) = 0) ∧
      ∀ᶠ v in 𝓝 (t₀, x₀, y₀), (F₁ v = 0 ∧ F₂ v = 0) ↔ v.2 = (x v.1, y v.1) := by
  obtain ⟨p, hp0, hpC, -, hsol, hiff⟩ := implicitPath_exists hn (F := fun v => (F₁ v, F₂ v))
    (hC₁.prodMk hC₂) (hF₁.prodMk hF₂) (by simp only [h₁, h₂]; rfl) (pairPath_partial F₁' F₂' hD)
  have hs : ∀ᶠ t in 𝓝 t₀, F₁ (t, (p t).1, (p t).2) = 0 ∧ F₂ (t, (p t).1, (p t).2) = 0 :=
    hsol.mono fun t ht => Prod.mk_eq_zero.1 ht
  have hx0 : (p t₀).1 = x₀ := by rw [hp0]
  have hy0 : (p t₀).2 = y₀ := by rw [hp0]
  have hxC : ContDiffAt ℝ n (fun t => (p t).1) t₀ := contDiffAt_fst.comp t₀ hpC
  have hyC : ContDiffAt ℝ n (fun t => (p t).2) t₀ := contDiffAt_snd.comp t₀ hpC
  obtain ⟨hx, hy⟩ := pairPath_hasFDerivAt (x := fun t => (p t).1) (y := fun t => (p t).2)
    (by simp only [hx0, hy0]; exact hF₁) (by simp only [hx0, hy0]; exact hF₂) hD
    hxC.continuousAt hyC.continuousAt (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
  exact ⟨fun t => (p t).1, fun t => (p t).2, hx0, hy0, hxC, hyC, hx, hy, hs,
    hiff.mono fun v hv => by rw [← Prod.mk_eq_zero]; exact hv⟩

/-- The partial derivatives of a function of three real variables, read off its derivative. -/
theorem pairPath_partials_eq {F : ℝ × ℝ × ℝ → ℝ} {F' : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t₀ x₀ y₀ a₀ a₁ a₂ : ℝ} (hF : HasFDerivAt F F' (t₀, x₀, y₀))
    (h0 : HasDerivAt (fun t => F (t, x₀, y₀)) a₀ t₀)
    (h1 : HasDerivAt (fun u => F (t₀, u, y₀)) a₁ x₀)
    (h2 : HasDerivAt (fun u => F (t₀, x₀, u)) a₂ y₀) :
    F' (1, 0, 0) = a₀ ∧ F' (0, 1, 0) = a₁ ∧ F' (0, 0, 1) = a₂ := by
  have e0 : HasDerivAt (fun t => F (t, x₀, y₀)) (F' (1, 0, 0)) t₀ :=
    hF.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (x₀, y₀)))
  have e1 : HasDerivAt (fun u => F (t₀, u, y₀)) (F' (0, 1, 0)) x₀ :=
    hF.comp_hasDerivAt x₀ ((hasDerivAt_const x₀ t₀).prodMk
      ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ y₀)))
  have e2 : HasDerivAt (fun u => F (t₀, x₀, u)) (F' (0, 0, 1)) y₀ :=
    hF.comp_hasDerivAt y₀ ((hasDerivAt_const y₀ t₀).prodMk
      ((hasDerivAt_const y₀ x₀).prodMk (hasDerivAt_id y₀)))
  exact ⟨e0.unique h0, e1.unique h1, e2.unique h2⟩

/-- Continuous solutions are differentiable, two equations in two unknowns, real parameter, with
ordinary partial derivatives: `(a₀, a₁, a₂)` those of `F₁` and `(b₀, b₁, b₂)` those of `F₂` in
`(t, x, y)`, `D = a₁b₂ - a₂b₁ ≠ 0`. Then `x' = (a₂b₀ - b₂a₀)/D` and `y' = (b₁a₀ - a₁b₀)/D`. -/
theorem pairPath_hasDerivAt {F₁ F₂ : ℝ × ℝ × ℝ → ℝ} {x y : ℝ → ℝ} {t₀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ (t₀, x t₀, y t₀)) (hF₂ : DifferentiableAt ℝ F₂ (t₀, x t₀, y t₀))
    (ha₀ : HasDerivAt (fun t => F₁ (t, x t₀, y t₀)) a₀ t₀)
    (ha₁ : HasDerivAt (fun u => F₁ (t₀, u, y t₀)) a₁ (x t₀))
    (ha₂ : HasDerivAt (fun u => F₁ (t₀, x t₀, u)) a₂ (y t₀))
    (hb₀ : HasDerivAt (fun t => F₂ (t, x t₀, y t₀)) b₀ t₀)
    (hb₁ : HasDerivAt (fun u => F₂ (t₀, u, y t₀)) b₁ (x t₀))
    (hb₂ : HasDerivAt (fun u => F₂ (t₀, x t₀, u)) b₂ (y t₀))
    (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hx : ContinuousAt x t₀) (hy : ContinuousAt y t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0) (h₂ : ∀ᶠ t in 𝓝 t₀, F₂ (t, x t, y t) = 0) :
    HasDerivAt x ((a₂ * b₀ - b₂ * a₀) / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      HasDerivAt y ((b₁ * a₀ - a₁ * b₀) / (a₁ * b₂ - a₂ * b₁)) t₀ := by
  obtain ⟨p0, p1, p2⟩ := pairPath_partials_eq hF₁.hasFDerivAt ha₀ ha₁ ha₂
  obtain ⟨q0, q1, q2⟩ := pairPath_partials_eq hF₂.hasFDerivAt hb₀ hb₁ hb₂
  obtain ⟨h3, h4⟩ := pairPath_hasFDerivAt hF₁.hasFDerivAt hF₂.hasFDerivAt
    (by rwa [p1, p2, q1, q2]) hx hy h₁ h₂
  rw [p1, p2, q1, q2] at h3 h4
  constructor
  · refine h3.hasDerivAt.congr_deriv ?_
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [show ((1 : ℝ), (0 : ℝ × ℝ)) = (1, 0, 0) from rfl, p0, q0, div_eq_inv_mul]
  · refine h4.hasDerivAt.congr_deriv ?_
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [show ((1 : ℝ), (0 : ℝ × ℝ)) = (1, 0, 0) from rfl, p0, q0, div_eq_inv_mul]

/-- Implicit function theorem, two equations in two unknowns, real parameter, with ordinary
partial derivatives (notation of `pairPath_hasDerivAt`) and `a₁b₂ - a₂b₁ ≠ 0`. -/
theorem pairPath_exists_real {n : ℕ∞ω} (hn : n ≠ 0) {F₁ F₂ : ℝ × ℝ × ℝ → ℝ}
    {t₀ x₀ y₀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (hC₁ : ContDiffAt ℝ n F₁ (t₀, x₀, y₀))
    (hC₂ : ContDiffAt ℝ n F₂ (t₀, x₀, y₀)) (h₁ : F₁ (t₀, x₀, y₀) = 0) (h₂ : F₂ (t₀, x₀, y₀) = 0)
    (ha₀ : HasDerivAt (fun t => F₁ (t, x₀, y₀)) a₀ t₀)
    (ha₁ : HasDerivAt (fun u => F₁ (t₀, u, y₀)) a₁ x₀)
    (ha₂ : HasDerivAt (fun u => F₁ (t₀, x₀, u)) a₂ y₀)
    (hb₀ : HasDerivAt (fun t => F₂ (t, x₀, y₀)) b₀ t₀)
    (hb₁ : HasDerivAt (fun u => F₂ (t₀, u, y₀)) b₁ x₀)
    (hb₂ : HasDerivAt (fun u => F₂ (t₀, x₀, u)) b₂ y₀) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ x y : ℝ → ℝ, x t₀ = x₀ ∧ y t₀ = y₀ ∧ ContDiffAt ℝ n x t₀ ∧ ContDiffAt ℝ n y t₀ ∧
      HasDerivAt x ((a₂ * b₀ - b₂ * a₀) / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      HasDerivAt y ((b₁ * a₀ - a₁ * b₀) / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0 ∧ F₂ (t, x t, y t) = 0) ∧
      ∀ᶠ v in 𝓝 (t₀, x₀, y₀), (F₁ v = 0 ∧ F₂ v = 0) ↔ v.2 = (x v.1, y v.1) := by
  have hF₁ := hC₁.differentiableAt hn
  have hF₂ := hC₂.differentiableAt hn
  obtain ⟨-, p1, p2⟩ := pairPath_partials_eq hF₁.hasFDerivAt ha₀ ha₁ ha₂
  obtain ⟨-, q1, q2⟩ := pairPath_partials_eq hF₂.hasFDerivAt hb₀ hb₁ hb₂
  obtain ⟨x, y, hx0, hy0, hxC, hyC, -, -, hsol, hiff⟩ := pairPath_exists hn hC₁ hC₂
    hF₁.hasFDerivAt hF₂.hasFDerivAt h₁ h₂ (by rwa [p1, p2, q1, q2])
  subst hx0 hy0
  obtain ⟨hx, hy⟩ := pairPath_hasDerivAt hF₁ hF₂ ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hD hxC.continuousAt
    hyC.continuousAt (hsol.mono fun _ h => h.1) (hsol.mono fun _ h => h.2)
  exact ⟨x, y, rfl, rfl, hxC, hyC, hx, hy, hsol, hiff⟩

/-- Separable system `φ₁(x, y) = s₁(t)`, `φ₂(x, y) = s₂(t)`, with gradients `(a₁, a₂)`,
`(b₁, b₂)` at the solution and `D = a₁b₂ - a₂b₁ ≠ 0`: a continuous solution path has
`x' = (b₂s₁' - a₂s₂')/D`, `y' = (a₁s₂' - b₁s₁')/D`. -/
theorem separablePair_hasDerivAt {φ₁ φ₂ : ℝ × ℝ → ℝ} {s₁ s₂ x y : ℝ → ℝ}
    {t₀ a₁ a₂ b₁ b₂ s₁' s₂' : ℝ}
    (hφ₁ : HasFDerivAt φ₁ (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t₀, y t₀))
    (hφ₂ : HasFDerivAt φ₂ (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t₀, y t₀))
    (hs₁ : HasDerivAt s₁ s₁' t₀) (hs₂ : HasDerivAt s₂ s₂' t₀) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hx : ContinuousAt x t₀) (hy : ContinuousAt y t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, φ₁ (x t, y t) = s₁ t) (h₂ : ∀ᶠ t in 𝓝 t₀, φ₂ (x t, y t) = s₂ t) :
    HasDerivAt x ((b₂ * s₁' - a₂ * s₂') / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      HasDerivAt y ((a₁ * s₂' - b₁ * s₁') / (a₁ * b₂ - a₂ * b₁)) t₀ := by
  have key : ∀ {φ : ℝ × ℝ → ℝ} {s : ℝ → ℝ} {a b s' : ℝ},
      HasFDerivAt φ (a • ContinuousLinearMap.fst ℝ ℝ ℝ +
        b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t₀, y t₀) → HasDerivAt s s' t₀ →
      DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ => φ v.2 - s v.1) (t₀, x t₀, y t₀) ∧
        HasDerivAt (fun t => φ (x t₀, y t₀) - s t) (-s') t₀ ∧
        HasDerivAt (fun u => φ (u, y t₀) - s t₀) a (x t₀) ∧
        HasDerivAt (fun u => φ (x t₀, u) - s t₀) b (y t₀) := by
    intro φ s a b s' hφ hs
    refine ⟨?_, hs.const_sub _, HasDerivAt.sub_const _ ?_, HasDerivAt.sub_const _ ?_⟩
    · exact (DifferentiableAt.comp (t₀, x t₀, y t₀) hφ.differentiableAt differentiableAt_snd).sub
        (DifferentiableAt.comp (t₀, x t₀, y t₀) hs.differentiableAt differentiableAt_fst)
    · have e : HasDerivAt (fun u : ℝ => (u, y t₀)) ((1 : ℝ), (0 : ℝ)) (x t₀) :=
        (hasDerivAt_id (x t₀)).prodMk (hasDerivAt_const (x t₀) (y t₀))
      exact (hφ.comp_hasDerivAt (x t₀) e).congr_deriv (by simp)
    · have e : HasDerivAt (fun u : ℝ => (x t₀, u)) ((0 : ℝ), (1 : ℝ)) (y t₀) :=
        (hasDerivAt_const (y t₀) (x t₀)).prodMk (hasDerivAt_id (y t₀))
      exact (hφ.comp_hasDerivAt (y t₀) e).congr_deriv (by simp)
  obtain ⟨d1, p0, p1, p2⟩ := key hφ₁ hs₁
  obtain ⟨d2, q0, q1, q2⟩ := key hφ₂ hs₂
  obtain ⟨hx', hy'⟩ := pairPath_hasDerivAt (F₁ := fun v : ℝ × ℝ × ℝ => φ₁ v.2 - s₁ v.1)
    (F₂ := fun v : ℝ × ℝ × ℝ => φ₂ v.2 - s₂ v.1) d1 d2 p0 p1 p2 q0 q1 q2 hD hx hy
    (h₁.mono fun t ht => by simp only [ht, sub_self])
    (h₂.mono fun t ht => by simp only [ht, sub_self])
  exact ⟨hx'.congr_deriv (by ring), hy'.congr_deriv (by ring)⟩

/-- Separable system `φ₁(x, y) = s₁`, `φ₂(x, y) = s₂` (inverse function theorem in two unknowns):
with gradients `(a₁, a₂)`, `(b₁, b₂)` at `(x₀, y₀)` and `D = a₁b₂ - a₂b₁ ≠ 0`, the solution is a
`Cⁿ` function `(X, Y)` of `s = (s₁, s₂)` near `s⁰ = (φ₁(x₀, y₀), φ₂(x₀, y₀))`, locally unique, with
`∂X/∂s₁ = b₂/D`, `∂X/∂s₂ = -a₂/D`, `∂Y/∂s₁ = -b₁/D`, `∂Y/∂s₂ = a₁/D`. -/
theorem separablePair_exists {n : ℕ∞ω} (hn : n ≠ 0) {φ₁ φ₂ : ℝ × ℝ → ℝ}
    {x₀ y₀ a₁ a₂ b₁ b₂ : ℝ} {s₀ : ℝ × ℝ} (hC₁ : ContDiffAt ℝ n φ₁ (x₀, y₀))
    (hC₂ : ContDiffAt ℝ n φ₂ (x₀, y₀))
    (hφ₁ : HasFDerivAt φ₁ (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hφ₂ : HasFDerivAt φ₂ (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (h₁ : φ₁ (x₀, y₀) = s₀.1) (h₂ : φ₂ (x₀, y₀) = s₀.2) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ X Y : ℝ × ℝ → ℝ, X s₀ = x₀ ∧ Y s₀ = y₀ ∧ ContDiffAt ℝ n X s₀ ∧ ContDiffAt ℝ n Y s₀ ∧
      HasFDerivAt X ((a₁ * b₂ - a₂ * b₁)⁻¹ • (b₂ • ContinuousLinearMap.fst ℝ ℝ ℝ -
        a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) s₀ ∧
      HasFDerivAt Y ((a₁ * b₂ - a₂ * b₁)⁻¹ • (a₁ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)) s₀ ∧
      (∀ᶠ s in 𝓝 s₀, φ₁ (X s, Y s) = s.1 ∧ φ₂ (X s, Y s) = s.2) ∧
      ∀ᶠ v in 𝓝 (s₀, x₀, y₀), (φ₁ v.2 = v.1.1 ∧ φ₂ v.2 = v.1.2) ↔ v.2 = (X v.1, Y v.1) := by
  have hC : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffAt ℝ n φ (x₀, y₀) →
      ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℝ × ℝ => φ v.2) (s₀, x₀, y₀) := fun h =>
    ContDiffAt.comp (s₀, x₀, y₀) h contDiffAt_snd
  have hd : ∀ {φ : ℝ × ℝ → ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ}, HasFDerivAt φ φ' (x₀, y₀) →
      HasFDerivAt (fun v : (ℝ × ℝ) × ℝ × ℝ => φ v.2)
        (φ' ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) (s₀, x₀, y₀) := fun h =>
    HasFDerivAt.comp (s₀, x₀, y₀) h hasFDerivAt_snd
  have hπ₁ : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ × ℝ => v.1.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (s₀, x₀, y₀) := hasFDerivAt_fst.comp (s₀, x₀, y₀) hasFDerivAt_fst
  have hπ₂ : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ × ℝ => v.1.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (s₀, x₀, y₀) := hasFDerivAt_snd.comp (s₀, x₀, y₀) hasFDerivAt_fst
  obtain ⟨X, Y, hX0, hY0, hXC, hYC, hX, hY, hsol, hiff⟩ := pairPath_exists hn
    (F₁ := fun v : (ℝ × ℝ) × ℝ × ℝ => φ₁ v.2 - v.1.1)
    (F₂ := fun v : (ℝ × ℝ) × ℝ × ℝ => φ₂ v.2 - v.1.2)
    ((hC hC₁).sub (by fun_prop)) ((hC hC₂).sub (by fun_prop)) ((hd hφ₁).sub hπ₁)
    ((hd hφ₂).sub hπ₂) (sub_eq_zero.2 h₁) (sub_eq_zero.2 h₂) (by simpa using hD)
  refine ⟨X, Y, hX0, hY0, hXC, hYC, hX.congr_fderiv ?_, hY.congr_fderiv ?_, ?_, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · exact hsol.mono fun s hs => ⟨sub_eq_zero.1 hs.1, sub_eq_zero.1 hs.2⟩
  · exact hiff.mono fun v hv => by rw [← hv, sub_eq_zero, sub_eq_zero]

/-- Cramer's rule for `a x + b y = u`, `c x + d y = v` with `ad - bc ≠ 0`. -/
theorem linearPair_iff {a b c d u v x y : ℝ} (hD : a * d - b * c ≠ 0) :
    (a * x + b * y = u ∧ c * x + d * y = v) ↔
      x = (d * u - b * v) / (a * d - b * c) ∧ y = (a * v - c * u) / (a * d - b * c) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> rw [eq_div_iff hD] <;> ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD] <;> ring

/-- Linear systems with differentiable data: if near `t₀` the pair `(x, y)` solves
`a x + b y = u`, `c x + d y = v`, where all six data are functions of `t` differentiable at `t₀`,
and `D = ad - bc ≠ 0` at `t₀`, then `x` and `y` are differentiable at `t₀` with
`x' = (d ũ - b ṽ)/D`, `y' = (a ṽ - c ũ)/D`, where `ũ = u' - a'x - b'y`, `ṽ = v' - c'x - d'y`. No
continuity of the solution is assumed. -/
theorem linearPair_hasDerivAt {a b c d u v x y : ℝ → ℝ} {a' b' c' d' u' v' t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) (hc : HasDerivAt c c' t₀)
    (hd : HasDerivAt d d' t₀) (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀)
    (hD : a t₀ * d t₀ - b t₀ * c t₀ ≠ 0)
    (hsol : ∀ᶠ t in 𝓝 t₀, a t * x t + b t * y t = u t ∧ c t * x t + d t * y t = v t) :
    HasDerivAt x ((d t₀ * (u' - a' * x t₀ - b' * y t₀) - b t₀ * (v' - c' * x t₀ - d' * y t₀)) /
        (a t₀ * d t₀ - b t₀ * c t₀)) t₀ ∧
      HasDerivAt y ((a t₀ * (v' - c' * x t₀ - d' * y t₀) -
        c t₀ * (u' - a' * x t₀ - b' * y t₀)) / (a t₀ * d t₀ - b t₀ * c t₀)) t₀ := by
  have hdet := (ha.mul hd).sub (hb.mul hc)
  have hne : ∀ᶠ t in 𝓝 t₀, a t * d t - b t * c t ≠ 0 :=
    hdet.continuousAt.eventually_ne hD
  have hx := ((hd.mul hu).sub (hb.mul hv)).div hdet hD
  have hy := ((ha.mul hv).sub (hc.mul hu)).div hdet hD
  obtain ⟨e1, e2⟩ := hsol.self_of_nhds
  constructor
  · refine (hx.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hsol, hne] with t h1 h2
      exact ((linearPair_iff h2).1 h1).1
    · simp only [Pi.sub_apply, Pi.mul_apply]
      rw [← e1, ← e2, div_eq_div_iff (pow_ne_zero 2 hD) hD]
      ring
  · refine (hy.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hsol, hne] with t h1 h2
      exact ((linearPair_iff h2).1 h1).2
    · simp only [Pi.sub_apply, Pi.mul_apply]
      rw [← e1, ← e2, div_eq_div_iff (pow_ne_zero 2 hD) hD]
      ring

/-- Linear systems with differentiable data and `ad - bc ≠ 0` at `t₀` have a path of solutions near
`t₀` (any two such paths agree near `t₀` by `linearPair_iff`; the derivatives are those of
`linearPair_hasDerivAt`). -/
theorem linearPair_exists {a b c d u v : ℝ → ℝ} {t₀ : ℝ} (ha : ContinuousAt a t₀)
    (hb : ContinuousAt b t₀) (hc : ContinuousAt c t₀) (hd : ContinuousAt d t₀)
    (hD : a t₀ * d t₀ - b t₀ * c t₀ ≠ 0) :
    ∃ x y : ℝ → ℝ,
      ∀ᶠ t in 𝓝 t₀, a t * x t + b t * y t = u t ∧ c t * x t + d t * y t = v t := by
  refine ⟨fun t => (d t * u t - b t * v t) / (a t * d t - b t * c t),
    fun t => (a t * v t - c t * u t) / (a t * d t - b t * c t), ?_⟩
  filter_upwards [((ha.mul hd).sub (hb.mul hc)).eventually_ne hD] with t ht
  exact (linearPair_iff ht).2 ⟨rfl, rfl⟩

/-- Paths of local extrema (maximisers or minimisers): let `x(t)` be a local extremum of
`Φ(t, ·)` for `t` near `t₀`, continuous at `t₀`, and let `g(t, q) = ∂Φ/∂q(t, q)` along the path be
differentiable at `(t₀, x t₀)` with `∂g/∂t = a` and `∂g/∂q = b ≠ 0` (the second-order condition).
Then `x'(t₀) = -(a / b)`. -/
theorem extremumPath_hasDerivAt {Φ : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t₀ a b : ℝ}
    (hext : ∀ᶠ t in 𝓝 t₀, IsLocalExtr (Φ t) (x t))
    (hΦ : ∀ᶠ t in 𝓝 t₀, HasDerivAt (Φ t) (g (t, x t)) (x t))
    (hg : DifferentiableAt ℝ g (t₀, x t₀)) (ha : HasDerivAt (fun t => g (t, x t₀)) a t₀)
    (hb : HasDerivAt (fun q => g (t₀, q)) b (x t₀)) (hb0 : b ≠ 0) (hx : ContinuousAt x t₀) :
    HasDerivAt x (-(a / b)) t₀ :=
  scalarPath_hasDerivAt hg ha hb hb0 hx
    (by filter_upwards [hext, hΦ] with t h1 h2; exact h1.hasDerivAt_eq_zero h2)

/-- Envelope theorem for a continuous path of maximisers: if near `t₀` the choice `x t` is at least
as good as `x t₀` at `t`, and `x t₀` at least as good as `x t` at `t₀`, `Φ` is strictly
differentiable at `(t₀, x t₀)` and `x` is continuous at `t₀`, then the value `Φ(t, x t)` has
derivative `∂Φ/∂t`. No differentiability of the maximiser, and no second-order condition. -/
theorem envelopePath_hasFDerivAt {Φ : E × G → ℝ} {Φ' : E × G →L[ℝ] ℝ} {x : E → G} {t₀ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' (t₀, x t₀)) (hx : ContinuousAt x t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, Φ (t, x t₀) ≤ Φ (t, x t))
    (h₂ : ∀ᶠ t in 𝓝 t₀, Φ (t₀, x t) ≤ Φ (t₀, x t₀)) :
    HasFDerivAt (fun t => Φ (t, x t)) (Φ' ∘L ContinuousLinearMap.inl ℝ E G) t₀ := by
  have ho := hΦ.isLittleO
  have hc0 : Tendsto (fun t => (((t, x t₀), (t₀, x t₀)) : (E × G) × E × G)) (𝓝 t₀)
      (𝓝 ((t₀, x t₀), (t₀, x t₀))) :=
    (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
  have hc1 : Tendsto (fun t => (((t, x t), (t₀, x t)) : (E × G) × E × G)) (𝓝 t₀)
      (𝓝 ((t₀, x t₀), (t₀, x t₀))) :=
    (continuousAt_id.prodMk hx).prodMk (continuousAt_const.prodMk hx)
  refine HasFDerivAt.of_isLittleO (isLittleO_iff.2 fun ε hε => ?_)
  filter_upwards [h₁, h₂, (isLittleO_iff.1 (ho.comp_tendsto hc0) hε),
    (isLittleO_iff.1 (ho.comp_tendsto hc1) hε)] with t a1 a2 a3 a4
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    norm_nonneg, sup_of_le_left, Real.norm_eq_abs] at a3 a4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Real.norm_eq_abs]
  rw [abs_le] at a3 a4 ⊢
  constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]

/-- Envelope theorem, real parameter: with the hypotheses of `envelopePath_hasFDerivAt`, the value
`Φ(t, x t)` of a continuous path of maximisers has derivative `a = ∂Φ/∂t(t₀, x t₀)`. -/
theorem envelopePath_hasDerivAt {Φ : ℝ × G → ℝ} {Φ' : ℝ × G →L[ℝ] ℝ} {x : ℝ → G} {t₀ a : ℝ}
    (hΦ : HasStrictFDerivAt Φ Φ' (t₀, x t₀)) (ha : HasDerivAt (fun t => Φ (t, x t₀)) a t₀)
    (hx : ContinuousAt x t₀) (h₁ : ∀ᶠ t in 𝓝 t₀, Φ (t, x t₀) ≤ Φ (t, x t))
    (h₂ : ∀ᶠ t in 𝓝 t₀, Φ (t₀, x t) ≤ Φ (t₀, x t₀)) :
    HasDerivAt (fun t => Φ (t, x t)) a t₀ := by
  have e : HasDerivAt (fun t => Φ (t, x t₀)) (Φ' (1, 0)) t₀ :=
    hΦ.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (x t₀)))
  refine (envelopePath_hasFDerivAt hΦ hx h₁ h₂).hasDerivAt.congr_deriv ?_
  simpa using e.unique ha

end Feenstra.TwoSectorModels

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chapter 1 comparative statics without assuming differentiable solutions

The differential results of Chapter 1 in the modules `StolperSamuelson`, `UnitCost`, `Rybczynski`,
`GDPFunction` and `Problems` take the path of factor prices, outputs or inputs as differentiable.
Here differentiability is proved from the equations that define the path, with the general lemmas of
`SolutionPaths`; the versions carry the suffix `_solved`.

* **Unit costs are `C¹`** at all `w, r > 0`, from `IsModel` alone: `unitCost_hasFDerivAt` (Shephard,
  total derivative), `unitCost_input_continuousOn`, `unitCost_contDiffAt`.
* **Zero profits (1.7)**, Jacobian `zeroProfitDet` (`|A|`, positive under factor intensity,
  `zeroProfitDet_pos`): factor prices as `C¹` functions of product prices, locally unique
  (`zeroProfit_exists`); along a price path, `zeroProfit_path_exists`; every continuous path of
  solutions is differentiable (`zeroProfit_path_hasDerivAt`); under factor intensity continuity is
  automatic (`zeroProfit_path_continuousAt`).
* (1.9), (1.9′): `equation_1_9_solved`, `equation_1_9_prime_solved`,
  `equation_1_9_prime_prices_solved`.
* Stolper–Samuelson: `stolperSamuelson_magnification_solved`,
  `stolperSamuelson_magnification_solved_exists`, `stolperSamuelson_differential_solved`; worked
  Cobb–Douglas instances `stolperSamuelson_solved_instance`,
  `stolperSamuelson_solved_exists_instance` (model `cdTwoByTwo`, `cdTwoByTwo_isModel`).
* Footnote 7: `footnote_7_solved`, `footnote_7_solved_exists`.
* Rybczynski: `equation_1_14_prime_solved`, `rybczynski_differential_solved`,
  `rybczynski_differential_solved_exists`, `equation_1_17_differential_solved`,
  `equation_1_18_solved`, instance `rybczynski_solved_instance`; `|A| ≠ 0` is needed
  (`rybczynski_solved_needs_det`).
* Optimisers, from the first-order conditions near the point and the second-order condition at it:
  `equation_1_4_envelope_one_solved`, `equation_1_4_envelope_two_solved`,
  `equation_1_6_envelope_solved` (with `isoquant_minimiser_foc`,
  `equation_1_6_envelope_solved_exists`), `problem_1_3_b_solved`, each with an instance.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

variable {M : TwoByTwo}

/-- Feenstra, (1.6), p. 8 (Shephard's lemma, total derivative): the unit cost `c_j(w, r)` is
differentiable as a function of two variables at `w, r > 0`, with gradient `(a_jL, a_jK)`. -/
theorem unitCost_hasFDerivAt (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    HasFDerivAt (fun v : ℝ × ℝ => M.c j ![v.1, v.2])
      (M.a j ![w, r] 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        M.a j ![w, r] 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (w, r) := by
  have hq : HasFDerivAt (fun v : ℝ × ℝ => v.1 * v.2⁻¹)
      (w • (-(r ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (w, r) :=
    HasFDerivAt.mul (hasFDerivAt_fst (p := (w, r)))
      ((hasDerivAt_inv hr.ne').comp_hasFDerivAt (w, r) (hasFDerivAt_snd (p := (w, r))))
  have hg : HasDerivAt (M.g j) (M.a j ![w * r⁻¹, 1] 0) (w * r⁻¹) :=
    TwoByTwo.unitCost_hasDerivAt hM j (by positivity)
  have hprod := (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, r))).mul (hg.comp_hasFDerivAt (w, r) hq)
  have hpos : ∀ᶠ v : ℝ × ℝ in 𝓝 (w, r), 0 < v.1 ∧ 0 < v.2 :=
    (continuousAt_fst.eventually (Ioi_mem_nhds hw)).and
      (continuousAt_snd.eventually (Ioi_mem_nhds hr))
  have ha : M.a j ![w, r] = M.a j ![w * r⁻¹, 1] := by
    rw [← div_eq_mul_inv]; exact twoSector_a_eq_rel hM j hw hr
  refine (hprod.congr_of_eventuallyEq (hpos.mono fun v hv => ?_)).congr_fderiv ?_
  · have := jonesUnitCost_eq_rel hM j hv.1 hv.2
    rw [div_eq_mul_inv] at this
    exact this
  · rw [ha]
    ext
    · simp
      field_simp
    · simp only [Function.comp_apply, TwoByTwo.g_eq]
      simp
      field_simp
      ring

/-- The unit requirements `a_jl(w, r)` are continuous in both factor prices on `w, r > 0`. -/
theorem unitCost_input_continuousOn (hM : M.IsModel) (j l : Fin 2) :
    ContinuousOn (fun v : ℝ × ℝ => M.a j ![v.1, v.2] l) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have h : ContinuousOn (fun v : ℝ × ℝ => M.a j ![v.1 / v.2, 1] l) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (hM.a_cont j l).comp
      (continuousOn_fst.div continuousOn_snd fun v hv => (Set.mem_Ioi.1 hv.2).ne')
      (fun v hv => div_pos (Set.mem_Ioi.1 hv.1) (Set.mem_Ioi.1 hv.2))
  exact h.congr fun v hv => by
    simp only [twoSector_a_eq_rel hM j (Set.mem_Ioi.1 hv.1) (Set.mem_Ioi.1 hv.2)]

/-- Feenstra, p. 8: in the two-by-two model the unit cost `c_j(w, r)` is continuously
differentiable at every `w, r > 0`. This follows from `IsModel` alone. -/
theorem unitCost_contDiffAt (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun v : ℝ × ℝ => M.c j ![v.1, v.2]) (w, r) := by
  refine contDiffAt_one_iff.2 ⟨fun v => M.a j ![v.1, v.2] 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    M.a j ![v.1, v.2] 1 • ContinuousLinearMap.snd ℝ ℝ ℝ, Set.Ioi 0 ×ˢ Set.Ioi 0,
    prod_mem_nhds (Ioi_mem_nhds hw) (Ioi_mem_nhds hr), ?_, fun v hv => ?_⟩
  · exact ((unitCost_input_continuousOn hM j 0).smul continuousOn_const).add
      ((unitCost_input_continuousOn hM j 1).smul continuousOn_const)
  · exact unitCost_hasFDerivAt hM j hv.1 hv.2

/-- The determinant `|A| = a1L a2K - a2L a1K` of the unit requirements at `(w, r)`; it is the
Jacobian of the zero-profit conditions (1.7) in `(w, r)`. -/
def zeroProfitDet (M : TwoByTwo) (w r : ℝ) : ℝ :=
  M.a 0 ![w, r] 0 * M.a 1 ![w, r] 1 - M.a 1 ![w, r] 0 * M.a 0 ![w, r] 1

/-- If good 1 is labour intensive then `|A| > 0` at all positive factor prices. -/
theorem zeroProfitDet_pos (hM : M.IsModel) (hFI : M.FactorIntensity) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : 0 < zeroProfitDet M w r :=
  hFI.det_pos hM (jonesFactorPrices_pos hw hr)

/-- Feenstra, (1.7), p. 9, and p. 10: the zero-profit conditions `c_1(w, r) = p_1`,
`c_2(w, r) = p_2` define the factor prices as functions of the product prices. If they hold at
`w₀, r₀ > 0` and `|A| ≠ 0` there, then near `p₀` there are `C¹` functions `W(p), R(p) > 0` that
solve them, with `∂W/∂p1 = a2K/|A|`, `∂W/∂p2 = -a1K/|A|`, `∂R/∂p1 = -a2L/|A|`,
`∂R/∂p2 = a1L/|A|`, and near `(p₀, w₀, r₀)` there is no other solution. -/
theorem zeroProfit_exists (hM : M.IsModel) {w₀ r₀ : ℝ} (hw : 0 < w₀) (hr : 0 < r₀)
    (hD : zeroProfitDet M w₀ r₀ ≠ 0) {p₀ : ℝ × ℝ} (h₁ : M.c 0 ![w₀, r₀] = p₀.1)
    (h₂ : M.c 1 ![w₀, r₀] = p₀.2) :
    ∃ W R : ℝ × ℝ → ℝ, W p₀ = w₀ ∧ R p₀ = r₀ ∧ ContDiffAt ℝ 1 W p₀ ∧ ContDiffAt ℝ 1 R p₀ ∧
      HasFDerivAt W ((zeroProfitDet M w₀ r₀)⁻¹ •
        (M.a 1 ![w₀, r₀] 1 • ContinuousLinearMap.fst ℝ ℝ ℝ -
          M.a 0 ![w₀, r₀] 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀ ∧
      HasFDerivAt R ((zeroProfitDet M w₀ r₀)⁻¹ •
        (M.a 0 ![w₀, r₀] 0 • ContinuousLinearMap.snd ℝ ℝ ℝ -
          M.a 1 ![w₀, r₀] 0 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p₀ ∧
      (∀ᶠ p in 𝓝 p₀, 0 < W p ∧ 0 < R p ∧ M.c 0 ![W p, R p] = p.1 ∧ M.c 1 ![W p, R p] = p.2) ∧
      ∀ᶠ v in 𝓝 (p₀, w₀, r₀), (M.c 0 ![v.2.1, v.2.2] = v.1.1 ∧ M.c 1 ![v.2.1, v.2.2] = v.1.2) ↔
        v.2 = (W v.1, R v.1) := by
  have e : M.a 0 ![w₀, r₀] 0 * M.a 1 ![w₀, r₀] 1 - M.a 0 ![w₀, r₀] 1 * M.a 1 ![w₀, r₀] 0 =
      zeroProfitDet M w₀ r₀ := by rw [zeroProfitDet]; ring
  obtain ⟨W, R, hW0, hR0, hWC, hRC, hW, hR, hsol, hiff⟩ := separablePair_exists one_ne_zero
    (unitCost_contDiffAt hM 0 hw hr) (unitCost_contDiffAt hM 1 hw hr)
    (unitCost_hasFDerivAt hM 0 hw hr) (unitCost_hasFDerivAt hM 1 hw hr) h₁ h₂ (by rwa [e])
  rw [e] at hW hR
  refine ⟨W, R, hW0, hR0, hWC, hRC, hW, hR, ?_, hiff⟩
  filter_upwards [hsol, hWC.continuousAt.eventually (Ioi_mem_nhds (hW0 ▸ hw)),
    hRC.continuousAt.eventually (Ioi_mem_nhds (hR0 ▸ hr))] with p h1 h2 h3
  exact ⟨h2, h3, h1.1, h1.2⟩

/-- Feenstra, (1.9), p. 13, solved for the factor prices: let `(w(s), r(s))` satisfy the
zero-profit conditions (1.7) near `t` at product prices differentiable at `t`, be continuous at `t`
with `w(t), r(t) > 0`, and let `|A| ≠ 0` at `(w(t), r(t))`. Then `w` and `r` are differentiable at
`t` with `w' = (a2K p1' - a1K p2')/|A|` and `r' = (a1L p2' - a2L p1')/|A|`. -/
theorem zeroProfit_path_hasDerivAt (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    HasDerivAt w ((M.a 1 ![w t, r t] 1 * p1' - M.a 0 ![w t, r t] 1 * p2') /
        zeroProfitDet M (w t) (r t)) t ∧
      HasDerivAt r ((M.a 0 ![w t, r t] 0 * p2' - M.a 1 ![w t, r t] 0 * p1') /
        zeroProfitDet M (w t) (r t)) t := by
  have e : M.a 0 ![w t, r t] 0 * M.a 1 ![w t, r t] 1 - M.a 0 ![w t, r t] 1 * M.a 1 ![w t, r t] 0 =
      zeroProfitDet M (w t) (r t) := by rw [zeroProfitDet]; ring
  rw [← e] at hD ⊢
  exact separablePair_hasDerivAt (unitCost_hasFDerivAt hM 0 hwt hrt)
    (unitCost_hasFDerivAt hM 1 hwt hrt) hdp1 hdp2 hD hw hr hzp1 hzp2

/-- Under factor intensity every positive path of solutions of the zero-profit conditions is
continuous where the product prices are: the solution is globally unique (factor price
insensitivity), so it coincides with the one of `zeroProfit_exists`. -/
theorem zeroProfit_path_continuousAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r p1 p2 : ℝ → ℝ} {t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hp1 : ContinuousAt p1 t) (hp2 : ContinuousAt p2 t) :
    ContinuousAt w t ∧ ContinuousAt r t := by
  obtain ⟨hwt, hrt⟩ := hpos.self_of_nhds
  obtain ⟨W, R, -, -, hWC, hRC, -, -, hsol, -⟩ := zeroProfit_exists hM hwt hrt
    (zeroProfitDet_pos hM hFI hwt hrt).ne' (p₀ := (p1 t, p2 t)) hzp1.self_of_nhds
    hzp2.self_of_nhds
  have hp : ContinuousAt (fun s => (p1 s, p2 s)) t := hp1.prodMk hp2
  have heq : ∀ᶠ s in 𝓝 t, w s = W (p1 s, p2 s) ∧ r s = R (p1 s, p2 s) := by
    filter_upwards [hpos, hzp1, hzp2, hp.eventually hsol] with s h1 h2 h3 h4
    have h := TwoByTwo.factor_price_equalization hM hFI (p := ![p1 s, p2 s])
      (jonesFactorPrices_pos h1.1 h1.2) (jonesFactorPrices_pos h4.1 h4.2.1)
      (fun j => by fin_cases j; exacts [h2, h3])
      (fun j => by fin_cases j; exacts [h4.2.2.1, h4.2.2.2])
    exact ⟨congrFun h 0, congrFun h 1⟩
  exact ⟨(ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hWC.continuousAt hp).congr
      (heq.mono fun s h => h.1.symm),
    (ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hRC.continuousAt hp).congr
      (heq.mono fun s h => h.2.symm)⟩

/-- Existence of a zero-profit path: if `(w₀, r₀)`, positive, breaks even at the prices
`(p1(t), p2(t))`, the prices are differentiable at `t` and `|A| ≠ 0` at `(w₀, r₀)`, then there is a
positive path `(w(s), r(s))` through `(w₀, r₀)` satisfying (1.7) near `t`, differentiable at `t`
with the derivatives of `zeroProfit_path_hasDerivAt`. -/
theorem zeroProfit_path_exists (hM : M.IsModel) {w₀ r₀ : ℝ} (hw : 0 < w₀) (hr : 0 < r₀)
    (hD : zeroProfitDet M w₀ r₀ ≠ 0) {p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (h₁ : M.c 0 ![w₀, r₀] = p1 t) (h₂ : M.c 1 ![w₀, r₀] = p2 t) (hdp1 : HasDerivAt p1 p1' t)
    (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w r : ℝ → ℝ, w t = w₀ ∧ r t = r₀ ∧ (∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s) ∧
      (∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) ∧ (∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s) ∧
      HasDerivAt w ((M.a 1 ![w₀, r₀] 1 * p1' - M.a 0 ![w₀, r₀] 1 * p2') /
        zeroProfitDet M w₀ r₀) t ∧
      HasDerivAt r ((M.a 0 ![w₀, r₀] 0 * p2' - M.a 1 ![w₀, r₀] 0 * p1') /
        zeroProfitDet M w₀ r₀) t := by
  obtain ⟨W, R, hW0, hR0, hWC, hRC, -, -, hsol, -⟩ := zeroProfit_exists hM hw hr hD
    (p₀ := (p1 t, p2 t)) h₁ h₂
  have hp : ContinuousAt (fun s => (p1 s, p2 s)) t := hdp1.continuousAt.prodMk hdp2.continuousAt
  have hs := hp.eventually hsol
  subst hW0 hR0
  have h := zeroProfit_path_hasDerivAt hM (w := fun s => W (p1 s, p2 s))
    (r := fun s => R (p1 s, p2 s)) hw hr hD
    (ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hWC.continuousAt hp)
    (ContinuousAt.comp (f := fun s => (p1 s, p2 s)) hRC.continuousAt hp)
    (hs.mono fun s h => h.2.2.1) (hs.mono fun s h => h.2.2.2) hdp1 hdp2
  exact ⟨fun s => W (p1 s, p2 s), fun s => R (p1 s, p2 s), rfl, rfl,
    hs.mono fun s h => ⟨h.1, h.2.1⟩, hs.mono fun s h => h.2.2.1, hs.mono fun s h => h.2.2.2,
    h.1, h.2⟩

/-- Feenstra, (1.9), p. 13, with the factor prices solved from zero profits: along a continuous
path of solutions of (1.7) with `|A| ≠ 0` at `t`, and product prices differentiable at `t`, the
factor prices are differentiable and `p_j' = a_jL w' + a_jK r'` for both goods. (Under factor
intensity continuity is automatic: `zeroProfit_path_continuousAt`.) -/
theorem equation_1_9_solved (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      (∀ j, HasDerivAt (fun s => M.c j ![w s, r s])
        (M.a j ![w t, r t] 0 * w' + M.a j ![w t, r t] 1 * r') t) ∧
      p1' = M.a 0 ![w t, r t] 0 * w' + M.a 0 ![w t, r t] 1 * r' ∧
      p2' = M.a 1 ![w t, r t] 0 * w' + M.a 1 ![w t, r t] 1 * r' := by
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt hD hw hr hzp1 hzp2 hdp1 hdp2
  have h := fun j => equation_1_9 hM j hwt hrt h1 h2
  exact ⟨_, _, h1, h2, h, hdp1.unique ((h 0).congr_of_eventuallyEq (hzp1.mono fun _ e => e.symm)),
    hdp2.unique ((h 1).congr_of_eventuallyEq (hzp2.mono fun _ e => e.symm))⟩

/-- Feenstra, (1.9′), p. 14, with the factor prices solved from zero profits: under the hypotheses
of `equation_1_9_solved` the logarithmic derivative of each unit cost is `θ_jL ŵ + θ_jK r̂`, where
`ŵ = w'/w` and `r̂ = r'/r` exist. -/
theorem equation_1_9_prime_solved (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      ∀ j, HasDerivAt (fun s => Real.log (M.c j ![w s, r s]))
        (jonesThetaL M j (w t) (r t) * (w' / w t) +
          jonesThetaK M j (w t) (r t) * (r' / r t)) t := by
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt hD hw hr hzp1 hzp2 hdp1 hdp2
  exact ⟨_, _, h1, h2, fun j => equation_1_9_prime hM j hwt hrt h1 h2⟩

/-- Feenstra, (1.9′) with zero profits (1.7), p. 14, factor prices solved: under the hypotheses of
`equation_1_9_solved`, `ŵ` and `r̂` exist and `p̂_j = θ_jL ŵ + θ_jK r̂` for both goods. -/
theorem equation_1_9_prime_prices_solved (hM : M.IsModel) {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (hwt : 0 < w t) (hrt : 0 < r t) (hD : zeroProfitDet M (w t) (r t) ≠ 0)
    (hw : ContinuousAt w t) (hr : ContinuousAt r t)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      p1' / p1 t = jonesThetaL M 0 (w t) (r t) * (w' / w t) +
        jonesThetaK M 0 (w t) (r t) * (r' / r t) ∧
      p2' / p2 t = jonesThetaL M 1 (w t) (r t) * (w' / w t) +
        jonesThetaK M 1 (w t) (r t) * (r' / r t) := by
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt hD hw hr hzp1 hzp2 hdp1 hdp2
  exact ⟨_, _, h1, h2, equation_1_9_prime_prices hM 0 hwt hrt h1 h2 hzp1 hdp1,
    equation_1_9_prime_prices hM 1 hwt hrt h1 h2 hzp2 hdp2⟩

/-- Feenstra, (1.13), p. 15 (the magnification effect), for every zero-profit path: let good 1 be
labour intensive and let positive factor prices `(w(s), r(s))` satisfy (1.7) near `t` at product
prices differentiable at `t` with `p̂1 > p̂2`. Then `w` and `r` are differentiable at `t` and
`ŵ > p̂1 > p̂2 > r̂`. Neither differentiability nor continuity of the path is assumed. -/
theorem stolperSamuelson_magnification_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      p1' / p1 t < w' / w t ∧ p2' / p2 t < p1' / p1 t ∧ r' / r t < p2' / p2 t := by
  obtain ⟨hwt, hrt⟩ := hpos.self_of_nhds
  obtain ⟨hw, hr⟩ := zeroProfit_path_continuousAt hM hFI hpos hzp1 hzp2 hdp1.continuousAt
    hdp2.continuousAt
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hwt hrt (zeroProfitDet_pos hM hFI hwt hrt).ne'
    hw hr hzp1 hzp2 hdp1 hdp2
  exact ⟨_, _, h1, h2,
    stolperSamuelson_magnification hM hFI hwt hrt h1 h2 hzp1 hzp2 hdp1 hdp2 hp⟩

/-- Feenstra, (1.13), p. 15, existence form: if `(w₀, r₀)`, positive, breaks even at
`(p1(t), p2(t))`, good 1 is labour intensive and `p̂1 > p̂2`, then there is a zero-profit path of
factor prices through `(w₀, r₀)`, differentiable at `t`, with `ŵ > p̂1 > p̂2 > r̂`. -/
theorem stolperSamuelson_magnification_solved_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w₀ r₀ : ℝ} (hw : 0 < w₀) (hr : 0 < r₀) {p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ}
    (h₁ : M.c 0 ![w₀, r₀] = p1 t) (h₂ : M.c 1 ![w₀, r₀] = p2 t) (hdp1 : HasDerivAt p1 p1' t)
    (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    ∃ (w r : ℝ → ℝ) (w' r' : ℝ), w t = w₀ ∧ r t = r₀ ∧ (∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s) ∧
      (∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) ∧ (∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s) ∧
      HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      p1' / p1 t < w' / w₀ ∧ p2' / p2 t < p1' / p1 t ∧ r' / r₀ < p2' / p2 t := by
  obtain ⟨w, r, hw0, hr0, hpos, hz1, hz2, -, -⟩ := zeroProfit_path_exists hM hw hr
    (zeroProfitDet_pos hM hFI hw hr).ne' h₁ h₂ hdp1 hdp2
  obtain ⟨w', r', hw', hr', h⟩ :=
    stolperSamuelson_magnification_solved hM hFI hpos hz1 hz2 hdp1 hdp2 hp
  rw [hw0, hr0] at h
  exact ⟨w, r, w', r', hw0, hr0, hpos, hz1, hz2, hw', hr', h⟩

/-- Feenstra, Stolper–Samuelson theorem, p. 15, differential form for every zero-profit path (no
differentiability or continuity of the factor prices assumed): if good 1 is labour intensive and
`p̂1 > p̂2`, the real wage rises and the real rental falls in terms of both goods. -/
theorem stolperSamuelson_differential_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r p1 p2 : ℝ → ℝ} {p1' p2' t : ℝ} (hpos : ∀ᶠ s in 𝓝 t, 0 < w s ∧ 0 < r s)
    (hzp1 : ∀ᶠ s in 𝓝 t, M.c 0 ![w s, r s] = p1 s) (hzp2 : ∀ᶠ s in 𝓝 t, M.c 1 ![w s, r s] = p2 s)
    (hdp1 : HasDerivAt p1 p1' t) (hdp2 : HasDerivAt p2 p2' t) (hp : p2' / p2 t < p1' / p1 t) :
    ∃ w' r' : ℝ, HasDerivAt w w' t ∧ HasDerivAt r r' t ∧
      (HasDerivAt (fun s => Real.log (w s / p1 s)) (w' / w t - p1' / p1 t) t ∧
        0 < w' / w t - p1' / p1 t) ∧
      (HasDerivAt (fun s => Real.log (w s / p2 s)) (w' / w t - p2' / p2 t) t ∧
        0 < w' / w t - p2' / p2 t) ∧
      (HasDerivAt (fun s => Real.log (r s / p1 s)) (r' / r t - p1' / p1 t) t ∧
        r' / r t - p1' / p1 t < 0) ∧
      (HasDerivAt (fun s => Real.log (r s / p2 s)) (r' / r t - p2' / p2 t) t ∧
        r' / r t - p2' / p2 t < 0) := by
  obtain ⟨w', r', hw', hr', -⟩ :=
    stolperSamuelson_magnification_solved hM hFI hpos hzp1 hzp2 hdp1 hdp2 hp
  obtain ⟨hwt, hrt⟩ := hpos.self_of_nhds
  exact ⟨w', r', hw', hr',
    stolperSamuelson_differential hM hFI hwt hrt hw' hr' hzp1 hzp2 hdp1 hdp2 hp⟩

/-- The unit cost is strictly increasing in the rental. -/
theorem unitCost_strictMonoOn_rental (hM : M.IsModel) (i : Fin 2) {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (fun q => twoSectorUnitCost M i w q) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun q hq => (equation_1_6_capital hM i hw hq).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioi] at hq
  rw [(equation_1_6_capital hM i hw hq).deriv]
  exact hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hq)

/-- Feenstra, footnote 7, p. 11, for every positive iso-cost curve: if `ρ(w') > 0` and
`c_i(w', ρ(w')) = p` for `w'` near `w > 0`, then `ρ` is differentiable at `w` with slope
`dr/dw = -a_iL/a_iK`, and the gradient `(a_iL, a_iK)` is orthogonal to the tangent. Neither
differentiability nor continuity of `ρ` is assumed. -/
theorem footnote_7_solved (hM : M.IsModel) (i : Fin 2) {ρ : ℝ → ℝ} {w p : ℝ} (hw : 0 < w)
    (hρ : ∀ᶠ w' in 𝓝 w, 0 < ρ w')
    (hiso : ∀ᶠ w' in 𝓝 w, twoSectorUnitCost M i w' (ρ w') = p) :
    HasDerivAt ρ (-(twoSectorLabourReq M i w (ρ w) / twoSectorCapitalReq M i w (ρ w))) w ∧
      twoSectorLabourReq M i w (ρ w) * 1 + twoSectorCapitalReq M i w (ρ w) *
        -(twoSectorLabourReq M i w (ρ w) / twoSectorCapitalReq M i w (ρ w)) = 0 := by
  have hρw := hρ.self_of_nhds
  have hK : twoSectorCapitalReq M i w (ρ w) ≠ 0 :=
    (hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hρw)).ne'
  have h := scalarPath_hasDerivAt_of_strictMonoOn (p := ρ) (t₀ := w)
    (F := fun v : ℝ × ℝ => twoSectorUnitCost M i v.1 v.2 - p) (Ioi_mem_nhds hρw)
    (by
      filter_upwards [Ioi_mem_nhds hw] with w' hw' a ha b hb hab
      exact sub_lt_sub_right (unitCost_strictMonoOn_rental hM i hw' ha hb hab) _)
    (fun q hq => (equation_1_6_labour hM i hw hq).continuousAt.sub continuousAt_const) hρ
    (hiso.mono fun w' h => by simp only [h, sub_self])
    ((unitCost_hasFDerivAt hM i hw hρw).differentiableAt.sub_const p)
    ((equation_1_6_labour hM i hw hρw).sub_const p)
    ((equation_1_6_capital hM i hw hρw).sub_const p) hK
  exact ⟨h, (footnote_7 hM i hw hρw h hiso).1⟩

/-- Feenstra, footnote 7, p. 11, existence: through every `(w₀, r₀)` with `w₀, r₀ > 0` there passes
an iso-cost curve `r = ρ(w)`, positive near `w₀` and `C¹` at `w₀`. -/
theorem footnote_7_solved_exists (hM : M.IsModel) (i : Fin 2) {w₀ r₀ : ℝ} (hw : 0 < w₀)
    (hr : 0 < r₀) :
    ∃ ρ : ℝ → ℝ, ρ w₀ = r₀ ∧ ContDiffAt ℝ 1 ρ w₀ ∧ (∀ᶠ w in 𝓝 w₀, 0 < ρ w) ∧
      (∀ᶠ w in 𝓝 w₀, twoSectorUnitCost M i w (ρ w) = twoSectorUnitCost M i w₀ r₀) ∧
      HasDerivAt ρ (-(twoSectorLabourReq M i w₀ r₀ / twoSectorCapitalReq M i w₀ r₀)) w₀ := by
  obtain ⟨ρ, h0, hC, hd, hsol, -⟩ := scalarPath_exists_real (t₀ := w₀) (p₀ := r₀) one_ne_zero
    (F := fun v : ℝ × ℝ => twoSectorUnitCost M i v.1 v.2 - twoSectorUnitCost M i w₀ r₀)
    ((unitCost_contDiffAt hM i hw hr).sub contDiffAt_const) (sub_self _)
    ((equation_1_6_labour hM i hw hr).sub_const _) ((equation_1_6_capital hM i hw hr).sub_const _)
    (hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hr)).ne'
  exact ⟨ρ, h0, hC, hC.continuousAt.eventually (Ioi_mem_nhds (h0 ▸ hr)),
    hsol.mono fun w h => sub_eq_zero.1 h, hd⟩

/-- Feenstra, (1.14′), p. 17, with the outputs solved from full employment: if the outputs satisfy
(1.8) near `t` at fixed unit requirements with `|A| ≠ 0`, and the endowments are differentiable at
`t`, then the outputs are differentiable at `t` and their hats solve (1.14′). -/
theorem equation_1_14_prime_solved {a1L a1K a2L a2K : ℝ} (hdet : a1L * a2K - a2L * a1K ≠ 0)
    {L K y1 y2 : ℝ → ℝ} {L' K' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t)
    (hLt : 0 < L t) (hKt : 0 < K t) :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      rybczynskiShare (y1 t) a1L (L t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2L (L t) * (y2' / y2 t) = L' / L t ∧
      rybczynskiShare (y1 t) a1K (K t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2K (K t) * (y2' / y2 t) = K' / K t := by
  obtain ⟨h1, h2, -, -⟩ := equation_1_14 hdet hfe hL hK
  exact ⟨_, _, h1, h2, equation_1_14_prime hfe hL hK h1 h2 hy1t hy2t hLt hKt⟩

/-- Feenstra, (1.14′)–(1.17), p. 17, Rybczynski magnification for every full-employment path: with
good 1 labour intensive, endowments differentiable at `t` and `L̂ > K̂`, the outputs that satisfy
(1.8) near `t` are differentiable at `t` and `ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem rybczynski_differential_solved {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L K y1 y2 : ℝ → ℝ}
    {L' K' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t)
    (hLt : 0 < L t) (hKt : 0 < K t) (hLK : K' / K t < L' / L t) :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      L' / L t < y1' / y1 t ∧ K' / K t < L' / L t ∧ y2' / y2 t < K' / K t := by
  have hdet : a1L * a2K - a2L * a1K ≠ 0 := by
    rw [div_lt_div_iff₀ h2K h1K] at hFI
    exact (sub_pos.2 hFI).ne'
  obtain ⟨h1, h2, -, -⟩ := equation_1_14 hdet hfe hL hK
  exact ⟨_, _, h1, h2,
    rybczynski_differential h1L h1K h2L h2K hFI hfe hL hK h1 h2 hy1t hy2t hLt hKt hLK⟩

/-- Feenstra, Rybczynski, pp. 17–20, existence form: if good 1 is labour intensive, the endowments
are differentiable at `t`, lie in the cone of diversification there and `L̂ > K̂`, then there are
outputs satisfying full employment (1.8) at every `s`, positive near `t`, differentiable at `t`,
with `ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem rybczynski_differential_solved_exists {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L)
    (h1K : 0 < a1K) (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L K : ℝ → ℝ}
    {L' K' t : ℝ} (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hKt : 0 < K t)
    (hcone : a2L / a2K < L t / K t ∧ L t / K t < a1L / a1K) (hLK : K' / K t < L' / L t) :
    ∃ (y1 y2 : ℝ → ℝ) (y1' y2' : ℝ),
      (∀ s, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s) ∧
      (∀ᶠ s in 𝓝 t, 0 < y1 s ∧ 0 < y2 s) ∧ HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      L' / L t < y1' / y1 t ∧ K' / K t < L' / L t ∧ y2' / y2 t < K' / K t := by
  have hdet : a1L * a2K - a2L * a1K ≠ 0 := by
    have h := hFI
    rw [div_lt_div_iff₀ h2K h1K] at h
    exact (sub_pos.2 h).ne'
  have hLt : 0 < L t := by
    have h := (div_pos h2L h2K).trans hcone.1
    rwa [div_pos_iff_of_pos_right hKt] at h
  set y1 : ℝ → ℝ := fun s => (a2K * L s - a2L * K s) / (a1L * a2K - a2L * a1K) with hy1
  set y2 : ℝ → ℝ := fun s => (a1L * K s - a1K * L s) / (a1L * a2K - a2L * a1K) with hy2
  have hfe : ∀ s, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s := fun s =>
    (linearPair_iff hdet).2 ⟨rfl, rfl⟩
  obtain ⟨z1, z2, hz1, hz2, e1, e2⟩ := (equation_1_8_prime h1K h2K hFI hKt).2 hcone
  obtain ⟨f1, f2⟩ := (linearPair_iff hdet).1 ⟨e1, e2⟩
  have hy1t : 0 < y1 t := by rw [hy1]; simp only; rw [← f1]; exact hz1
  have hy2t : 0 < y2 t := by rw [hy2]; simp only; rw [← f2]; exact hz2
  obtain ⟨y1', y2', h1, h2, h⟩ := rybczynski_differential_solved h1L h1K h2L h2K hFI
    (Eventually.of_forall hfe) hL hK hy1t hy2t hLt hKt hLK
  exact ⟨y1, y2, y1', y2', hfe, (h1.continuousAt.eventually (Ioi_mem_nhds hy1t)).and
    (h2.continuousAt.eventually (Ioi_mem_nhds hy2t)), h1, h2, h⟩

/-- Feenstra, (1.17), p. 17, for every full-employment path: if labour grows and capital is fixed
(`L̂ > 0 = K̂`), the outputs are differentiable at `t` and `ŷ1 > L̂ > 0 > ŷ2`. -/
theorem equation_1_17_differential_solved {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L y1 y2 : ℝ → ℝ} {K : ℝ}
    {L' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hL : HasDerivAt L L' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t) (hKt : 0 < K)
    (hL' : 0 < L') :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      L' / L t < y1' / y1 t ∧ 0 < L' / L t ∧ y2' / y2 t < 0 := by
  have h := rybczynski_differential_solved (K := fun _ => K) (K' := 0) h1L h1K h2L h2K hFI hfe hL
    (hasDerivAt_const t K) hy1t hy2t hLt hKt (by simp only [zero_div]; positivity)
  simpa only [zero_div] using h

/-- Feenstra, (1.18), p. 21, for every full-employment path: with `|A| ≠ 0`, capital fixed and the
labour endowment differentiable at `t`, the outputs are differentiable and the Rybczynski line for
`ΔL` has slope `dy2/dy1 = -a1K/a2K`. -/
theorem equation_1_18_solved {a1L a1K a2L a2K : ℝ} (h2K : 0 < a2K)
    (hdet : a1L * a2K - a2L * a1K ≠ 0) {L y1 y2 : ℝ → ℝ} {K L' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hL : HasDerivAt L L' t) :
    ∃ y1' y2' : ℝ, HasDerivAt y1 y1' t ∧ HasDerivAt y2 y2' t ∧
      a1K * y1' + a2K * y2' = 0 ∧ y2' = -(a1K / a2K) * y1' := by
  obtain ⟨h1, h2, -, -⟩ := equation_1_14 (K := fun _ => K) hdet hfe hL (hasDerivAt_const t K)
  exact ⟨_, _, h1, h2, equation_1_18 h2K hfe h1 h2⟩

/-- The condition `|A| ≠ 0` cannot be dropped from `equation_1_14_prime_solved` and
`equation_1_18_solved`: with identical unit requirements `a_ij = 1` and constant endowments
`L = K = 2`, the positive outputs `y1(s) = 1 + |s|`, `y2(s) = 1 - |s|` (for `|s| < 1`) satisfy full
employment but are not differentiable at `s = 0`. -/
theorem rybczynski_solved_needs_det :
    ∃ y1 y2 : ℝ → ℝ, (∀ s, (1 : ℝ) * y1 s + 1 * y2 s = 2) ∧ 0 < y1 0 ∧ 0 < y2 0 ∧
      ¬ DifferentiableAt ℝ y1 0 := by
  refine ⟨fun s => 1 + |s|, fun s => 1 - |s|, fun s => by ring, by simp, by simp, fun h => ?_⟩
  refine not_differentiableAt_abs_zero ((h.sub_const 1).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun s => by ring

/-- Feenstra, (1.4), p. 7, `i = 1`, with the output choice solved from the second-order condition.
Let the frontier `h` have marginal cost `h₁ = h'` strictly decreasing on a neighbourhood `D` of
`Y₁(t)` (strict concavity), with `h'' = h₂ ≠ 0` at `Y₁(t)`, and let `Y₁(s) ∈ D` maximise
`s y + p₂ h(y)` (locally) for `p₁ = s` near `t`. Then `Y₁` is differentiable at `t` with
`Y₁' = -1/(p₂ h₂)`, the bracket `p₁dy₁ + p₂dy₂` vanishes and `∂(p₁y₁ + p₂y₂)/∂p₁ = y₁`. -/
theorem equation_1_4_envelope_one_solved {Y₁ Y₂ h h₁ : ℝ → ℝ} {D : Set ℝ} {h₂ t p₂ : ℝ}
    (hp₂ : 0 < p₂) (hD : D ∈ 𝓝 (Y₁ t)) (hh : ∀ y ∈ D, HasDerivAt h (h₁ y) y)
    (hconc : StrictAntiOn h₁ D) (hh₂ : HasDerivAt h₁ h₂ (Y₁ t)) (hsoc : h₂ ≠ 0)
    (hmem : ∀ᶠ s in 𝓝 t, Y₁ s ∈ D)
    (hmax : ∀ᶠ s in 𝓝 t, IsLocalMax (fun y => s * y + p₂ * h y) (Y₁ s))
    (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) :
    HasDerivAt Y₁ (-(1 / (p₂ * h₂))) t ∧
      t * -(1 / (p₂ * h₂)) + p₂ * (h₁ (Y₁ t) * -(1 / (p₂ * h₂))) = 0 ∧
      HasDerivAt (fun s => s * Y₁ s + p₂ * Y₂ s) (Y₁ t) t := by
  have hfoc : ∀ᶠ s in 𝓝 t, s + p₂ * h₁ (Y₁ s) = 0 := by
    filter_upwards [hmem, hmax] with s h1 h2
    have := h2.hasDerivAt_eq_zero (((hasDerivAt_id _).const_mul s).add ((hh _ h1).const_mul p₂))
    simpa using this
  have hY : HasDerivAt Y₁ (-(1 / (p₂ * h₂))) t :=
    scalarPath_hasDerivAt_of_strictAntiOn (F := fun v : ℝ × ℝ => v.1 + p₂ * h₁ v.2) hD
      (Eventually.of_forall fun s a ha b hb hab =>
        add_lt_add_right (mul_lt_mul_of_pos_left (hconc ha hb hab) hp₂) _)
      (fun q _ => (continuousAt_id (x := t)).add continuousAt_const) hmem hfoc
      (differentiableAt_fst.add
        ((DifferentiableAt.comp (t, Y₁ t) hh₂.differentiableAt differentiableAt_snd).const_mul p₂))
      ((hasDerivAt_id' t).add_const (p₂ * h₁ (Y₁ t))) ((hh₂.const_mul p₂).const_add t)
      (mul_ne_zero hp₂.ne' hsoc)
  exact ⟨hY, equation_1_4_envelope_one hY hY₂ (hh _ hmem.self_of_nhds) hfoc.self_of_nhds⟩

/-- Feenstra, (1.4), p. 7, `i = 2`, with the output choice solved from the second-order condition:
as `equation_1_4_envelope_one_solved`, but `Y₁(s)` maximises `p₁ y + s h(y)` for `p₂ = s` near
`t > 0`. Then `Y₁' = -h'(Y₁)/(t h₂)`, the bracket vanishes and `∂(p₁y₁ + p₂y₂)/∂p₂ = y₂`. -/
theorem equation_1_4_envelope_two_solved {Y₁ Y₂ h h₁ : ℝ → ℝ} {D : Set ℝ} {h₂ t p₁ : ℝ}
    (ht : 0 < t) (hD : D ∈ 𝓝 (Y₁ t)) (hh : ∀ y ∈ D, HasDerivAt h (h₁ y) y)
    (hconc : StrictAntiOn h₁ D) (hh₂ : HasDerivAt h₁ h₂ (Y₁ t)) (hsoc : h₂ ≠ 0)
    (hmem : ∀ᶠ s in 𝓝 t, Y₁ s ∈ D)
    (hmax : ∀ᶠ s in 𝓝 t, IsLocalMax (fun y => p₁ * y + s * h y) (Y₁ s))
    (hY₂ : ∀ s, Y₂ s = h (Y₁ s)) :
    HasDerivAt Y₁ (-(h₁ (Y₁ t) / (t * h₂))) t ∧
      p₁ * -(h₁ (Y₁ t) / (t * h₂)) + t * (h₁ (Y₁ t) * -(h₁ (Y₁ t) / (t * h₂))) = 0 ∧
      HasDerivAt (fun s => p₁ * Y₁ s + s * Y₂ s) (Y₂ t) t := by
  have hfoc : ∀ᶠ s in 𝓝 t, p₁ + s * h₁ (Y₁ s) = 0 := by
    filter_upwards [hmem, hmax] with s h1 h2
    have := h2.hasDerivAt_eq_zero (((hasDerivAt_id _).const_mul p₁).add ((hh _ h1).const_mul s))
    simpa using this
  have hY : HasDerivAt Y₁ (-(h₁ (Y₁ t) / (t * h₂))) t :=
    scalarPath_hasDerivAt_of_strictAntiOn (F := fun v : ℝ × ℝ => p₁ + v.1 * h₁ v.2) hD
      (by
        filter_upwards [Ioi_mem_nhds ht] with s hs a ha b hb hab
        exact add_lt_add_right (mul_lt_mul_of_pos_left (hconc ha hb hab) hs) _)
      (fun q _ => continuousAt_const.add ((continuousAt_id (x := t)).mul continuousAt_const))
      hmem hfoc
      ((differentiableAt_fst.mul
        (DifferentiableAt.comp (t, Y₁ t) hh₂.differentiableAt differentiableAt_snd)).const_add p₁)
      (((hasDerivAt_mul_const (h₁ (Y₁ t))).const_add p₁)) ((hh₂.const_mul t).const_add p₁)
      (mul_ne_zero ht.ne' hsoc)
  exact ⟨hY, equation_1_4_envelope_two hY hY₂ (hh _ hmem.self_of_nhds) hfoc.self_of_nhds⟩

/-- Non-vacuity of `equation_1_4_envelope_one_solved` and `equation_1_4_envelope_two_solved`, by
applying them to the frontier `h(y) = 1 - y²/2` at `p₁ = p₂ = 1/2`: the maximisers are
`Y₁ = p₁/p₂`, so `∂Y₁/∂p₁ = 2` and `∂Y₁/∂p₂ = -2`. -/
theorem equation_1_4_envelope_solved_instance :
    HasDerivAt (fun s : ℝ => s / (1 / 2)) (-(1 / (1 / 2 * -1))) (1 / 2) ∧
      HasDerivAt (fun s : ℝ => 1 / 2 / s) (-(-(1 / 2 / (1 / 2)) / (1 / 2 * -1))) (1 / 2) := by
  have hh : ∀ y ∈ Set.univ, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-y) y := fun y _ => by
    have := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
    refine this.congr_deriv ?_
    norm_num
  have hanti : StrictAntiOn (fun y : ℝ => -y) Set.univ := fun a _ b _ hab => neg_lt_neg hab
  constructor
  · refine (equation_1_4_envelope_one_solved (Y₁ := fun s : ℝ => s / (1 / 2)) (Y₂ := _)
      (h₁ := fun y => -y) (h₂ := -1) (t := 1 / 2) (p₂ := 1 / 2) (by norm_num) univ_mem hh hanti
      (hasDerivAt_neg _) (by norm_num) (Eventually.of_forall fun _ => Set.mem_univ _)
      (Eventually.of_forall fun s => Eventually.of_forall fun y => ?_) (fun _ => rfl)).1
    simp only
    nlinarith [sq_nonneg (y - s / (1 / 2))]
  · refine (equation_1_4_envelope_two_solved (Y₁ := fun s : ℝ => 1 / 2 / s) (Y₂ := _)
      (h₁ := fun y => -y) (h₂ := -1) (t := 1 / 2) (p₁ := 1 / 2) (by norm_num) univ_mem hh hanti
      (hasDerivAt_neg _) (by norm_num) (Eventually.of_forall fun _ => Set.mem_univ _)
      ?_ (fun _ => rfl)).1
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    refine Eventually.of_forall fun y => ?_
    have hs' : (0 : ℝ) < s := hs
    obtain ⟨z, hz⟩ : ∃ z, z = 1 / 2 / s := ⟨_, rfl⟩
    have hz' : (1 : ℝ) / 2 = s * z := by rw [hz]; field_simp
    simp only
    rw [← hz, hz']
    nlinarith [mul_nonneg hs'.le (sq_nonneg (y - z))]

/-- Feenstra, p. 8, first-order conditions of cost minimisation: if `x₀` minimises (locally) the
cost `w L + r K` on the isoquant `f = f(x₀)`, `f` is strictly differentiable at `x₀` with a nonzero
gradient `(fL, fK)`, then `p fL = w` and `p fK = r` for some `p` (the marginal cost). This supplies
the hypothesis `hfoc` of `equation_1_6_envelope_solved`. -/
theorem isoquant_minimiser_foc {f : ℝ × ℝ → ℝ} {fL fK w r : ℝ} {x₀ : ℝ × ℝ}
    (hf : HasStrictFDerivAt f (fL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀) (hne : fL ≠ 0 ∨ fK ≠ 0)
    (hmin : IsLocalMinOn (fun x : ℝ × ℝ => w * x.1 + r * x.2) {x | f x = f x₀} x₀) :
    ∃ p : ℝ, p * fL = w ∧ p * fK = r := by
  have hc : HasStrictFDerivAt (fun x : ℝ × ℝ => w * x.1 + r * x.2)
      (w • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ :=
    (hasStrictFDerivAt_fst.const_mul w).add (hasStrictFDerivAt_snd.const_mul r)
  obtain ⟨a, b, hab, hsum⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl hmin) hf hc
  have h1 : a * fL + b * w = 0 := by simpa using congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F (1, 0)) hsum
  have h2 : a * fK + b * r = 0 := by simpa using congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ => F (0, 1)) hsum
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul, add_zero, mul_eq_zero] at h1 h2
    have ha : a = 0 := by
      rcases hne with h | h
      · exact h1.resolve_right h
      · exact h2.resolve_right h
    exact hab (by rw [ha, hb0]; rfl)
  refine ⟨-(a / b), ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith

/-- The function `w f_K(x) - r f_L(x)`, whose vanishing is the tangency of the isoquant and the
iso-cost line, is differentiable jointly in `(w, x)`. -/
theorem isoquant_tangency_hasFDerivAt {fL fK : ℝ × ℝ → ℝ} {fLL fLK fKL fKK w r : ℝ} {x₀ : ℝ × ℝ}
    (hfL : HasFDerivAt fL (fLL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fLK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hfK : HasFDerivAt fK (fKL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fKK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀) :
    HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1 * fK v.2 - r * fL v.2)
      (fK x₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        ((w * fKL - r * fLL) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (w * fKK - r * fLK) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
            ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (w, x₀) := by
  have h1 := HasFDerivAt.comp (w, x₀) hfK (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, x₀)))
  have h2 := HasFDerivAt.comp (w, x₀) hfL (hasFDerivAt_snd (𝕜 := ℝ) (p := (w, x₀)))
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := (w, x₀))).mul h1).sub (h2.const_mul r)).congr_fderiv ?_
  ext
  · simp
  · simp
  · simp

/-- Feenstra, (1.6), p. 8, the envelope argument with the input choice solved from the second-order
condition. Let `(a_L(w'), a_K(w'))` be continuous at `w ≠ 0` and, for `w'` near `w`, lie on the
isoquant `f = 1` and satisfy `p f_L = w'`, `p f_K = r` for some `p` (necessary for cost
minimisation: `isoquant_minimiser_foc`). If `f_L, f_K` are differentiable at the point, with
second derivatives `f_LL, f_LK, f_KL, f_KK`, and the bordered Hessian condition
`f_L² f_KK - f_L f_K (f_LK + f_KL) + f_K² f_LL ≠ 0` holds, then `a_L`, `a_K` are differentiable at
`w`, the bracket in (1.6) vanishes and the cost has derivative `a_L`. -/
theorem equation_1_6_envelope_solved {f fL fK : ℝ × ℝ → ℝ} {fLL fLK fKL fKK w r : ℝ}
    {aL aK : ℝ → ℝ} (hw : w ≠ 0) (haL : ContinuousAt aL w) (haK : ContinuousAt aK w)
    (hf : HasFDerivAt f (fL (aL w, aK w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fK (aL w, aK w) • ContinuousLinearMap.snd ℝ ℝ ℝ) (aL w, aK w))
    (hfL : HasFDerivAt fL (fLL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fLK • ContinuousLinearMap.snd ℝ ℝ ℝ) (aL w, aK w))
    (hfK : HasFDerivAt fK (fKL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fKK • ContinuousLinearMap.snd ℝ ℝ ℝ) (aL w, aK w))
    (hiso : ∀ᶠ w' in 𝓝 w, f (aL w', aK w') = 1)
    (hfoc : ∀ᶠ w' in 𝓝 w, ∃ p, p * fL (aL w', aK w') = w' ∧ p * fK (aL w', aK w') = r)
    (hsoc : fL (aL w, aK w) ^ 2 * fKK - fL (aL w, aK w) * fK (aL w, aK w) * (fLK + fKL) +
      fK (aL w, aK w) ^ 2 * fLL ≠ 0) :
    ∃ aL' aK' : ℝ, HasDerivAt aL aL' w ∧ HasDerivAt aK aK' w ∧ w * aL' + r * aK' = 0 ∧
      HasDerivAt (fun w' => w' * aL w' + r * aK w') (aL w) w := by
  obtain ⟨p, hpL, hpK⟩ := hfoc.self_of_nhds
  have hp : p ≠ 0 := fun h => hw (by rw [← hpL, h, zero_mul])
  have hF₁ : HasFDerivAt (fun v : ℝ × ℝ × ℝ => f v.2 - 1)
      ((fL (aL w, aK w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fK (aL w, aK w) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
          ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (w, aL w, aK w) :=
    (HasFDerivAt.comp (w, aL w, aK w) hf hasFDerivAt_snd).sub_const 1
  obtain ⟨h1, h2⟩ := pairPath_hasFDerivAt hF₁
    (isoquant_tangency_hasFDerivAt (w := w) (r := r) hfL hfK) (by
      have e : fL (aL w, aK w) * (w * fKK - r * fLK) - fK (aL w, aK w) * (w * fKL - r * fLL) =
          p * (fL (aL w, aK w) ^ 2 * fKK - fL (aL w, aK w) * fK (aL w, aK w) * (fLK + fKL) +
            fK (aL w, aK w) ^ 2 * fLL) := by
        linear_combination (-(fL (aL w, aK w) * fKK) + fK (aL w, aK w) * fKL) * hpL +
          (fL (aL w, aK w) * fLK - fK (aL w, aK w) * fLL) * hpK
      simpa [e] using mul_ne_zero hp hsoc) haL haK
    (hiso.mono fun w' h => by simp only [h, sub_self])
    (hfoc.mono fun w' h => by
      obtain ⟨q, h1, h2⟩ := h
      linear_combination (-(fK (aL w', aK w'))) * h1 + fL (aL w', aK w') * h2)
  exact ⟨_, _, h1.hasDerivAt, h2.hasDerivAt, equation_1_6_envelope h1.hasDerivAt h2.hasDerivAt hf
    hiso (p := p) (by simpa using hpL) (by simpa using hpK)⟩

/-- Feenstra, (1.6), p. 8, existence of the input choice: if `f, f_L, f_K` are `C¹` at `x₀`,
`f(x₀) = 1`, the tangency `w₀ f_K = r f_L` holds with `p f_L = w₀`, `p f_K = r`, `w₀ ≠ 0`, and the
bordered Hessian condition of `equation_1_6_envelope_solved` holds, then there are inputs
`a_L(w)`, `a_K(w)`, `C¹` at `w₀`, that lie on the isoquant and satisfy the tangency near `w₀`. -/
theorem equation_1_6_envelope_solved_exists {f fL fK : ℝ × ℝ → ℝ}
    {fLL fLK fKL fKK w₀ r p : ℝ} {x₀ : ℝ × ℝ} (hw : w₀ ≠ 0) (hC : ContDiffAt ℝ 1 f x₀)
    (hCL : ContDiffAt ℝ 1 fL x₀) (hCK : ContDiffAt ℝ 1 fK x₀)
    (hf : HasFDerivAt f (fL x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fK x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hfL : HasFDerivAt fL (fLL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fLK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hfK : HasFDerivAt fK (fKL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fKK • ContinuousLinearMap.snd ℝ ℝ ℝ) x₀)
    (hiso : f x₀ = 1) (hpL : p * fL x₀ = w₀) (hpK : p * fK x₀ = r)
    (hsoc : fL x₀ ^ 2 * fKK - fL x₀ * fK x₀ * (fLK + fKL) + fK x₀ ^ 2 * fLL ≠ 0) :
    ∃ aL aK : ℝ → ℝ, aL w₀ = x₀.1 ∧ aK w₀ = x₀.2 ∧ ContDiffAt ℝ 1 aL w₀ ∧ ContDiffAt ℝ 1 aK w₀ ∧
      ∀ᶠ w in 𝓝 w₀, f (aL w, aK w) = 1 ∧ w * fK (aL w, aK w) = r * fL (aL w, aK w) := by
  have hp : p ≠ 0 := fun h => hw (by rw [← hpL, h, zero_mul])
  have hs : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.2) (w₀, x₀) := contDiffAt_snd
  obtain ⟨aL, aK, h1, h2, h3, h4, -, -, h5, -⟩ := pairPath_exists (n := 1) one_ne_zero
    (t₀ := w₀) (x₀ := x₀.1) (y₀ := x₀.2) (F₁ := fun v : ℝ × ℝ × ℝ => f v.2 - 1)
    ((ContDiffAt.comp (w₀, x₀) hC hs).sub contDiffAt_const)
    ((contDiffAt_fst.mul (ContDiffAt.comp (w₀, x₀) hCK hs)).sub
      (contDiffAt_const.mul (ContDiffAt.comp (w₀, x₀) hCL hs)))
    ((HasFDerivAt.comp (w₀, x₀) hf hasFDerivAt_snd).sub_const 1)
    (isoquant_tangency_hasFDerivAt (w := w₀) (r := r) hfL hfK) (sub_eq_zero.2 hiso)
    (by change w₀ * fK x₀ - r * fL x₀ = 0; rw [← hpL, ← hpK]; ring) (by
      have e : fL x₀ * (w₀ * fKK - r * fLK) - fK x₀ * (w₀ * fKL - r * fLL) =
          p * (fL x₀ ^ 2 * fKK - fL x₀ * fK x₀ * (fLK + fKL) + fK x₀ ^ 2 * fLL) := by
        linear_combination (-(fL x₀ * fKK) + fK x₀ * fKL) * hpL + (fL x₀ * fLK - fK x₀ * fLL) * hpK
      simpa [e] using mul_ne_zero hp hsoc)
  exact ⟨aL, aK, h1, h2, h3, h4, h5.mono fun w h => ⟨sub_eq_zero.1 h.1, sub_eq_zero.1 h.2⟩⟩

/-- Non-vacuity of `equation_1_6_envelope_solved`, by applying it to `f(L, K) = L K`, `r = 1`, at
`w = 1`: the cost-minimising inputs on `L K = 1` are `a_L = 1/√w`, `a_K = √w`, and the bordered
Hessian expression is `-2`. -/
theorem equation_1_6_envelope_solved_instance :
    ∃ aL' aK' : ℝ, HasDerivAt (fun w => (√w)⁻¹) aL' 1 ∧ HasDerivAt (fun w => √w) aK' 1 ∧
      1 * aL' + 1 * aK' = 0 ∧
      HasDerivAt (fun w' => w' * (√w')⁻¹ + 1 * √w') (√(1 : ℝ))⁻¹ 1 := by
  have hs : ContinuousAt (fun w : ℝ => √w) 1 := Real.continuous_sqrt.continuousAt
  have hpos : ∀ᶠ w : ℝ in 𝓝 1, 0 < w := Ioi_mem_nhds one_pos
  refine equation_1_6_envelope_solved (f := fun x => x.1 * x.2) (fL := fun x => x.2)
    (fK := fun x => x.1) (fLL := 0) (fLK := 1) (fKL := 1) (fKK := 0) one_ne_zero
    (hs.inv₀ (by simp)) hs ?_ ?_ ?_ ?_ ?_ (by simp)
  · refine (hasFDerivAt_fst.mul hasFDerivAt_snd).congr_fderiv ?_
    ext <;> simp
  · exact hasFDerivAt_snd.congr_fderiv (by ext <;> simp)
  · exact hasFDerivAt_fst.congr_fderiv (by ext <;> simp)
  · filter_upwards [hpos] with w hw
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 hw).ne'
  · filter_upwards [hpos] with w hw
    exact ⟨√w, Real.mul_self_sqrt hw.le, mul_inv_cancel₀ (Real.sqrt_pos.2 hw).ne'⟩

/-- Feenstra, Problem 1.3(b), p. 29, with the efficient allocation solved from the second-order
condition. Let `X(s) = (L₁, K₁)` be continuous at `y₂` and, for `s` near `y₂`, satisfy
`f₂(V - X(s)) = s` and the first-order conditions `f₁L = μ f₂L`, `f₁K = μ f₂K` for some multiplier
(necessary for efficiency: `problem_1_3_a`), with multiplier `μ` at `y₂` and `f₂L, f₂K ≠ 0` there.
If the marginal products are differentiable at the allocation and
`(f₁LL + μ f₂LL) f₂K² - (f₁LK + f₁KL + μ (f₂LK + f₂KL)) f₂L f₂K + (f₁KK + μ f₂KK) f₂L² ≠ 0`, then
`X` is differentiable at `y₂` and `dy₁/dy₂ = -μ = -f₁L/f₂L = -f₁K/f₂K`. -/
theorem problem_1_3_b_solved {f₁ f₂ f₁L f₁K f₂L f₂K : ℝ × ℝ → ℝ} {V : ℝ × ℝ} {X : ℝ → ℝ × ℝ}
    {y₂ μ f₁LL f₁LK f₁KL f₁KK f₂LL f₂LK f₂KL f₂KK : ℝ} (hX : ContinuousAt X y₂)
    (hcon : ∀ᶠ s in 𝓝 y₂, f₂ (V - X s) = s)
    (hfoc : ∀ᶠ s in 𝓝 y₂, ∃ m, f₁L (X s) = m * f₂L (V - X s) ∧ f₁K (X s) = m * f₂K (V - X s))
    (hf₁ : HasFDerivAt f₁ (f₁L (X y₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₁K (X y₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂))
    (hf₂ : HasFDerivAt f₂ (f₂L (V - X y₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂K (V - X y₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (V - X y₂))
    (hf₁L : HasFDerivAt f₁L (f₁LL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₁LK • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂))
    (hf₁K : HasFDerivAt f₁K (f₁KL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₁KK • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂))
    (hf₂L : HasFDerivAt f₂L (f₂LL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂LK • ContinuousLinearMap.snd ℝ ℝ ℝ) (V - X y₂))
    (hf₂K : HasFDerivAt f₂K (f₂KL • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂KK • ContinuousLinearMap.snd ℝ ℝ ℝ) (V - X y₂))
    (hL : f₁L (X y₂) = μ * f₂L (V - X y₂)) (hK : f₁K (X y₂) = μ * f₂K (V - X y₂))
    (hL0 : f₂L (V - X y₂) ≠ 0) (hK0 : f₂K (V - X y₂) ≠ 0)
    (hsoc : (f₁LL + μ * f₂LL) * f₂K (V - X y₂) ^ 2 -
      (f₁LK + f₁KL + μ * (f₂LK + f₂KL)) * f₂L (V - X y₂) * f₂K (V - X y₂) +
      (f₁KK + μ * f₂KK) * f₂L (V - X y₂) ^ 2 ≠ 0) :
    DifferentiableAt ℝ X y₂ ∧ HasDerivAt (fun s => f₁ (X s)) (-μ) y₂ ∧
      -μ = -(f₁L (X y₂) / f₂L (V - X y₂)) ∧ -μ = -(f₁K (X y₂) / f₂K (V - X y₂)) := by
  have hsub : HasFDerivAt (fun x : ℝ × ℝ => V - x) (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) (X y₂) :=
    (hasFDerivAt_id (X y₂)).const_sub V
  have g₂ := HasFDerivAt.comp (X y₂) hf₂ hsub
  have g₂L := HasFDerivAt.comp (X y₂) hf₂L hsub
  have g₂K := HasFDerivAt.comp (X y₂) hf₂K hsub
  -- the constraint and the elimination of the multiplier: a separable system in `(L₁, K₁)`
  have hφ₁ : HasFDerivAt (fun x : ℝ × ℝ => f₂ (V - x))
      ((-f₂L (V - X y₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-f₂K (V - X y₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂) :=
    g₂.congr_fderiv (by ext <;> simp)
  have hφ₂ : HasFDerivAt (fun x : ℝ × ℝ => f₁L x * f₂K (V - x) - f₁K x * f₂L (V - x))
      ((f₁LL * f₂K (V - X y₂) - f₁L (X y₂) * f₂KL - f₁KL * f₂L (V - X y₂) +
          f₁K (X y₂) * f₂LL) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f₁LK * f₂K (V - X y₂) - f₁L (X y₂) * f₂KK - f₁KK * f₂L (V - X y₂) +
          f₁K (X y₂) * f₂LK) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X y₂) := by
    refine ((hf₁L.mul g₂K).sub (hf₁K.mul g₂L)).congr_fderiv ?_
    ext
    · simp
      ring
    · simp
      ring
  have hXd : ∃ x' y' : ℝ, HasDerivAt (fun s => (X s).1) x' y₂ ∧
      HasDerivAt (fun s => (X s).2) y' y₂ := by
    obtain ⟨h1, h2⟩ := separablePair_hasDerivAt (x := fun s => (X s).1) (y := fun s => (X s).2)
      (s₁ := fun s => s) (s₂ := fun _ => 0) hφ₁ hφ₂ (hasDerivAt_id y₂) (hasDerivAt_const y₂ 0)
      (by
        rw [hL, hK]
        convert hsoc using 1
        ring)
      (continuousAt_fst.comp hX) (continuousAt_snd.comp hX) hcon
      (hfoc.mono fun s h => by
        obtain ⟨m, h1, h2⟩ := h
        simp only [Prod.mk.eta]
        rw [h1, h2]
        ring)
    exact ⟨_, _, h1, h2⟩
  obtain ⟨x', y', hx', hy'⟩ := hXd
  have hXD : HasDerivAt X (x', y') y₂ := hx'.prodMk hy'
  refine ⟨hXD.differentiableAt, ?_⟩
  simpa using problem_1_3_b hXD hcon hf₁ hf₂ (μ := μ) (by simpa using hL) (by simpa using hK)
    (by simpa using hL0) (by simpa using hK0)

/-- Non-vacuity of `problem_1_3_b_solved`, by applying it to `f₁ = f₂ = L K` with endowment
`V = (2, 2)` at `y₂ = 1`: the efficient allocation is `X(s) = (2 - √s, 2 - √s)`, the multiplier at
`y₂ = 1` is `μ = 1`, the second-order expression is `-4`, and `dy₁/dy₂ = -1`. -/
theorem problem_1_3_b_solved_instance :
    HasDerivAt (fun s : ℝ => (2 - √s) * (2 - √s)) (-1) 1 := by
  have hpos : ∀ᶠ w : ℝ in 𝓝 1, 0 < w := Ioi_mem_nhds one_pos
  have hc : ContinuousAt (fun s : ℝ => 2 - √s) 1 :=
    continuousAt_const.sub Real.continuous_sqrt.continuousAt
  have e : ∀ s : ℝ, ((2, 2) : ℝ × ℝ) - (2 - √s, 2 - √s) = (√s, √s) := fun s => by
    ext <;> simp
  have hfst : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.1)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    fun x => hasFDerivAt_fst.congr_fderiv (by ext <;> simp)
  have hsnd : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    fun x => hasFDerivAt_snd.congr_fderiv (by ext <;> simp)
  have hmul : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.1 * x.2)
      (x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    fun x => (hasFDerivAt_fst.mul hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
  refine (problem_1_3_b_solved (f₁ := fun x => x.1 * x.2) (f₂ := fun x => x.1 * x.2)
    (f₁L := fun x => x.2) (f₁K := fun x => x.1) (f₂L := fun x => x.2) (f₂K := fun x => x.1)
    (V := (2, 2)) (X := fun s => (2 - √s, 2 - √s)) (μ := 1) (hc.prodMk hc) ?_ ?_ (hmul _)
    (hmul _) (hsnd _) (hfst _) (hsnd _) (hfst _) ?_ ?_ ?_ ?_ ?_).2.1
  · filter_upwards [hpos] with s hs
    rw [e]
    exact Real.mul_self_sqrt hs.le
  · filter_upwards [hpos] with s hs
    have h0 := (Real.sqrt_pos.2 hs).ne'
    refine ⟨(2 - √s) / √s, ?_, ?_⟩ <;> rw [e] <;> field_simp
  all_goals norm_num

/-- The Cobb–Douglas unit cost `(w/α)^α (r/(1-α))^(1-α)`, used for the worked instance. -/
noncomputable def cdUnitCost (α w r : ℝ) : ℝ := (w / α) ^ α * (r / (1 - α)) ^ (1 - α)

/-- The Cobb–Douglas unit cost is positive. -/
theorem cdUnitCost_pos {α w r : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : 0 < w) (hr : 0 < r) :
    0 < cdUnitCost α w r :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hw h0) _)
    (Real.rpow_pos_of_pos (div_pos hr (sub_pos.2 h1)) _)

/-- The logarithm of the Cobb–Douglas unit cost. -/
theorem log_cdUnitCost {α w r : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : 0 < w) (hr : 0 < r) :
    Real.log (cdUnitCost α w r) =
      α * (Real.log w - Real.log α) + (1 - α) * (Real.log r - Real.log (1 - α)) := by
  have h2 := sub_pos.2 h1
  rw [cdUnitCost, Real.log_mul (Real.rpow_pos_of_pos (div_pos hw h0) _).ne'
    (Real.rpow_pos_of_pos (div_pos hr h2) _).ne', Real.log_rpow (div_pos hw h0),
    Real.log_rpow (div_pos hr h2), Real.log_div hw.ne' h0.ne', Real.log_div hr.ne' h2.ne']

/-- Cobb–Douglas cost minimisation: every bundle producing at least one unit costs at least
`cdUnitCost α w r`, with equality only at `(α C/w, (1-α) C/r)`. -/
theorem cdUnitCost_le {α w r z₀ z₁ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : 0 < w) (hr : 0 < r)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz : 1 ≤ z₀ ^ α * z₁ ^ (1 - α)) :
    cdUnitCost α w r ≤ w * z₀ + r * z₁ ∧ (w * z₀ + r * z₁ ≤ cdUnitCost α w r →
      z₀ = α * cdUnitCost α w r / w ∧ z₁ = (1 - α) * cdUnitCost α w r / r) := by
  have h2 := sub_pos.2 h1
  have hC := cdUnitCost_pos h0 h1 hw hr
  have hlC := log_cdUnitCost h0 h1 hw hr
  set C := cdUnitCost α w r with hCdef
  have hz₀' : 0 < z₀ := by
    refine lt_of_le_of_ne hz₀ fun h => ?_
    rw [← h, Real.zero_rpow h0.ne', zero_mul] at hz
    linarith
  have hz₁' : 0 < z₁ := by
    refine lt_of_le_of_ne hz₁ fun h => ?_
    rw [← h, Real.zero_rpow h2.ne', mul_zero] at hz
    linarith
  have hlz : 0 ≤ α * Real.log z₀ + (1 - α) * Real.log z₁ := by
    have h := Real.log_nonneg hz
    rwa [Real.log_mul (Real.rpow_pos_of_pos hz₀' _).ne' (Real.rpow_pos_of_pos hz₁' _).ne',
      Real.log_rpow hz₀', Real.log_rpow hz₁'] at h
  -- normalised quantities
  obtain ⟨x, hx⟩ : ∃ x, x = w * z₀ / (α * C) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r * z₁ / ((1 - α) * C) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have hlx : Real.log x = Real.log w + Real.log z₀ - (Real.log α + Real.log C) := by
    rw [hx, Real.log_div (by positivity) (by positivity), Real.log_mul hw.ne' hz₀'.ne',
      Real.log_mul h0.ne' hC.ne']
  have hly : Real.log y = Real.log r + Real.log z₁ - (Real.log (1 - α) + Real.log C) := by
    rw [hy, Real.log_div (by positivity) (by positivity), Real.log_mul hr.ne' hz₁'.ne',
      Real.log_mul h2.ne' hC.ne']
  have hsum : 0 ≤ α * Real.log x + (1 - α) * Real.log y := by
    have : α * Real.log x + (1 - α) * Real.log y =
        α * Real.log z₀ + (1 - α) * Real.log z₁ := by
      rw [hlx, hly]; linear_combination -hlC
    rwa [this]
  have hcost : w * z₀ + r * z₁ = C * (α * x + (1 - α) * y) := by
    rw [hx, hy]; field_simp
  have ex := Real.log_le_sub_one_of_pos hx0
  have ey := Real.log_le_sub_one_of_pos hy0
  have ex' := mul_le_mul_of_nonneg_left ex h0.le
  have ey' := mul_le_mul_of_nonneg_left ey h2.le
  refine ⟨?_, fun hle => ?_⟩
  · rw [hcost]
    exact le_mul_of_one_le_right hC.le (by linarith)
  · rw [hcost] at hle
    have hle' : α * x + (1 - α) * y ≤ 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.1 h) hC
      linarith
    have hx1 : x = 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx0 h) h0
      linarith
    have hy1 : y = 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy0 h) h2
      linarith
    rw [hx1, eq_div_iff (by positivity)] at hx
    rw [hy1, eq_div_iff (by positivity)] at hy
    constructor
    · rw [eq_div_iff hw.ne']; linarith
    · rw [eq_div_iff hr.ne']; linarith

/-- The Cobb–Douglas two-by-two model `f_j(L, K) = L^{α_j} K^{1-α_j}`, with its cost-minimising
unit requirements `a_jL = α_j c_j/w`, `a_jK = (1-α_j) c_j/r`. -/
noncomputable def cdTwoByTwo (α : Fin 2 → ℝ) : TwoByTwo where
  f := fun j z => z 0 ^ α j * z 1 ^ (1 - α j)
  a := fun j w => ![α j * cdUnitCost (α j) (w 0) (w 1) / w 0,
    (1 - α j) * cdUnitCost (α j) (w 0) (w 1) / w 1]

/-- The unit cost of the Cobb–Douglas model is `cdUnitCost`. -/
theorem cdTwoByTwo_c (α : Fin 2 → ℝ) (j : Fin 2) {w : Fin 2 → ℝ} (hw : StrictlyPositive w) :
    (cdTwoByTwo α).c j w = cdUnitCost (α j) (w 0) (w 1) := by
  have h0 := (hw 0).ne'
  have h1 := (hw 1).ne'
  rw [TwoByTwo.c, TwoByTwo.dot_two]
  simp only [cdTwoByTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The Cobb–Douglas model with exponents in `(0, 1)` satisfies the standing assumptions of the
two-by-two model. -/
theorem cdTwoByTwo_isModel {α : Fin 2 → ℝ} (h0 : ∀ j, 0 < α j) (h1 : ∀ j, α j < 1) :
    (cdTwoByTwo α).IsModel := by
  have h2 : ∀ j, 0 < 1 - α j := fun j => sub_pos.2 (h1 j)
  have hpos : ∀ j w l, StrictlyPositive w → 0 < (cdTwoByTwo α).a j w l := by
    intro j w l hw
    have hC := cdUnitCost_pos (h0 j) (h1 j) (hw 0) (hw 1)
    fin_cases l
    · exact div_pos (mul_pos (h0 j) hC) (hw 0)
    · exact div_pos (mul_pos (h2 j) hC) (hw 1)
  have hdot : ∀ j w, StrictlyPositive w →
      w ⬝ᵥ (cdTwoByTwo α).a j w = cdUnitCost (α j) (w 0) (w 1) := fun j w hw =>
    cdTwoByTwo_c α j hw
  refine ⟨?_, ?_, ?_, ?_, ?_, hpos, ?_⟩
  · exact fun j z hz => mul_nonneg (Real.rpow_nonneg (hz 0) _) (Real.rpow_nonneg (hz 1) _)
  · intro j z hz t ht
    change (t * z 0) ^ α j * (t * z 1) ^ (1 - α j) = t * (z 0 ^ α j * z 1 ^ (1 - α j))
    rw [Real.mul_rpow ht (hz 0), Real.mul_rpow ht (hz 1)]
    have e : t ^ α j * t ^ (1 - α j) = t := by
      rw [← Real.rpow_add_of_nonneg ht (h0 j).le (h2 j).le, add_sub_cancel, Real.rpow_one]
    linear_combination (z 0 ^ α j * z 1 ^ (1 - α j)) * e
  · intro j w hw
    refine ⟨fun l => (hpos j w l hw).le, ?_⟩
    have hC := cdUnitCost_pos (h0 j) (h1 j) (hw 0) (hw 1)
    have p0 := hpos j w 0 hw
    have p1 := hpos j w 1 hw
    have hw0 := hw 0
    have hw1 := hw 1
    change (cdTwoByTwo α).a j w 0 ^ α j * (cdTwoByTwo α).a j w 1 ^ (1 - α j) = 1
    refine Real.eq_one_of_pos_of_log_eq_zero
      (mul_pos (Real.rpow_pos_of_pos p0 _) (Real.rpow_pos_of_pos p1 _)) ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos p0 _).ne' (Real.rpow_pos_of_pos p1 _).ne',
      Real.log_rpow p0, Real.log_rpow p1]
    change α j * Real.log (α j * cdUnitCost (α j) (w 0) (w 1) / w 0) +
      (1 - α j) * Real.log ((1 - α j) * cdUnitCost (α j) (w 0) (w 1) / w 1) = 0
    rw [Real.log_div (mul_pos (h0 j) hC).ne' hw0.ne', Real.log_div (mul_pos (h2 j) hC).ne' hw1.ne',
      Real.log_mul (h0 j).ne' hC.ne', Real.log_mul (h2 j).ne' hC.ne']
    linear_combination log_cdUnitCost (h0 j) (h1 j) hw0 hw1
  · intro j w hw z hz hf
    rw [hdot j w hw, TwoByTwo.dot_two]
    exact (cdUnitCost_le (h0 j) (h1 j) (hw 0) (hw 1) (hz 0) (hz 1) hf).1
  · intro j w hw z hz hf hle
    rw [hdot j w hw, TwoByTwo.dot_two] at hle
    obtain ⟨e0, e1⟩ := (cdUnitCost_le (h0 j) (h1 j) (hw 0) (hw 1) (hz 0) (hz 1) hf).2 hle
    funext l
    fin_cases l
    · exact e0
    · exact e1
  · intro j l
    have hC : ContinuousOn (fun t : ℝ => cdUnitCost (α j) t 1) (Set.Ioi 0) :=
      ((continuousOn_id.div_const _).rpow_const fun t _ => Or.inr (h0 j).le).mul continuousOn_const
    fin_cases l
    · exact (hC.const_mul (α j)).div continuousOn_id fun t ht => (Set.mem_Ioi.1 ht).ne'
    · exact (hC.const_mul (1 - α j)).div continuousOn_const fun t _ => one_ne_zero

/-- In the Cobb–Douglas model good 1 is labour intensive when its labour exponent is larger. -/
theorem cdTwoByTwo_factorIntensity {α : Fin 2 → ℝ} (h0 : ∀ j, 0 < α j) (h1 : ∀ j, α j < 1)
    (h : α 1 < α 0) : (cdTwoByTwo α).FactorIntensity := by
  intro w hw
  have hw0 := hw 0
  have hw1 := hw 1
  have e : ∀ j, (cdTwoByTwo α).a j w 0 / (cdTwoByTwo α).a j w 1 =
      α j / (1 - α j) * (w 1 / w 0) := by
    intro j
    have hC := (cdUnitCost_pos (h0 j) (h1 j) hw0 hw1).ne'
    have h2 := (sub_pos.2 (h1 j)).ne'
    simp only [cdTwoByTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  rw [e, e]
  refine mul_lt_mul_of_pos_right ?_ (div_pos hw1 hw0)
  rw [div_lt_div_iff₀ (sub_pos.2 (h1 1)) (sub_pos.2 (h1 0))]
  nlinarith

/-- The Cobb–Douglas unit cost along `w = e^{as}`, `r = e^{bs}` grows at rate `α a + (1-α) b`. -/
theorem cdUnitCost_exp {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a b s : ℝ) :
    cdUnitCost α (Real.exp (a * s)) (Real.exp (b * s)) =
      cdUnitCost α 1 1 * Real.exp ((α * a + (1 - α) * b) * s) := by
  have hp := cdUnitCost_pos h0 h1 one_pos one_pos
  refine Real.log_injOn_pos (cdUnitCost_pos h0 h1 (Real.exp_pos _) (Real.exp_pos _))
    (mul_pos hp (Real.exp_pos _)) ?_
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', log_cdUnitCost h0 h1 one_pos one_pos,
    log_cdUnitCost h0 h1 (Real.exp_pos _) (Real.exp_pos _), Real.log_exp, Real.log_exp,
    Real.log_exp, Real.log_one]
  ring

/-- Non-vacuity of the solved Stolper–Samuelson theorems, every-path form, by applying
`stolperSamuelson_magnification_solved` in the Cobb–Douglas model with `α = (2/3, 1/3)` (good 1
labour intensive) to the prices `p1(s) = p1(0) eˢ`, `p2(s) = p2(0)`, so `p̂1 = 1 > p̂2 = 0`. The
factor prices `w = e^{2s}`, `r = e^{-s}` break even at every `s`, and the theorem yields their
differentiability at `0` with `ŵ > 1 > 0 > r̂` (in fact `ŵ = 2`, `r̂ = -1`). -/
theorem stolperSamuelson_solved_instance :
    (∀ s : ℝ, (cdTwoByTwo ![2 / 3, 1 / 3]).c 0 ![Real.exp (2 * s), Real.exp (-1 * s)] =
        cdUnitCost (2 / 3) 1 1 * Real.exp s ∧
      (cdTwoByTwo ![2 / 3, 1 / 3]).c 1 ![Real.exp (2 * s), Real.exp (-1 * s)] =
        cdUnitCost (1 / 3) 1 1) ∧
    ∃ w' r' : ℝ, HasDerivAt (fun s : ℝ => Real.exp (2 * s)) w' 0 ∧
      HasDerivAt (fun s : ℝ => Real.exp (-1 * s)) r' 0 ∧ 1 < w' ∧ r' < 0 := by
  have h0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have h1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := fun j => by fin_cases j <;> norm_num
  have hc0 : ∀ s : ℝ, (cdTwoByTwo ![2 / 3, 1 / 3]).c 0 ![Real.exp (2 * s), Real.exp (-1 * s)] =
      cdUnitCost (2 / 3) 1 1 * Real.exp s := fun s => by
    rw [cdTwoByTwo_c _ _ (jonesFactorPrices_pos (Real.exp_pos _) (Real.exp_pos _))]
    refine (cdUnitCost_exp (α := 2 / 3) (by norm_num) (by norm_num) 2 (-1) s).trans ?_
    congr 2
    ring
  have hc1 : ∀ s : ℝ, (cdTwoByTwo ![2 / 3, 1 / 3]).c 1 ![Real.exp (2 * s), Real.exp (-1 * s)] =
      cdUnitCost (1 / 3) 1 1 := fun s => by
    rw [cdTwoByTwo_c _ _ (jonesFactorPrices_pos (Real.exp_pos _) (Real.exp_pos _))]
    refine (cdUnitCost_exp (α := 1 / 3) (by norm_num) (by norm_num) 2 (-1) s).trans ?_
    rw [show ((1 : ℝ) / 3 * 2 + (1 - 1 / 3) * -1) * s = 0 by ring, Real.exp_zero, mul_one]
  have hC := cdUnitCost_pos (α := 2 / 3) (by norm_num) (by norm_num) one_pos one_pos
  refine ⟨fun s => ⟨hc0 s, hc1 s⟩, ?_⟩
  obtain ⟨w', r', hw, hr, h3, -, h4⟩ := stolperSamuelson_magnification_solved
    (cdTwoByTwo_isModel h0 h1) (cdTwoByTwo_factorIntensity h0 h1 (by norm_num))
    (w := fun s => Real.exp (2 * s)) (r := fun s => Real.exp (-1 * s))
    (p1 := fun s => cdUnitCost (2 / 3) 1 1 * Real.exp s) (p2 := fun _ => cdUnitCost (1 / 3) 1 1)
    (t := 0) (Eventually.of_forall fun s => ⟨Real.exp_pos _, Real.exp_pos _⟩)
    (Eventually.of_forall hc0) (Eventually.of_forall hc1)
    ((Real.hasDerivAt_exp 0).const_mul _) (hasDerivAt_const 0 _)
    (by rw [zero_div]; exact div_pos (by positivity) (by positivity))
  refine ⟨w', r', hw, hr, ?_, ?_⟩
  · simpa [hC.ne'] using h3
  · simpa using h4

/-- Non-vacuity of the existence form, by applying `stolperSamuelson_magnification_solved_exists`
to the same Cobb–Douglas economy at `(w₀, r₀) = (1, 1)`: nothing about the path is supplied. -/
theorem stolperSamuelson_solved_exists_instance :
    ∃ (w r : ℝ → ℝ) (w' r' : ℝ), w 0 = 1 ∧ r 0 = 1 ∧ (∀ᶠ s in 𝓝 0, 0 < w s ∧ 0 < r s) ∧
      (∀ᶠ s in 𝓝 0, (cdTwoByTwo ![2 / 3, 1 / 3]).c 0 ![w s, r s] =
        cdUnitCost (2 / 3) 1 1 * Real.exp s) ∧
      (∀ᶠ s in 𝓝 0, (cdTwoByTwo ![2 / 3, 1 / 3]).c 1 ![w s, r s] = cdUnitCost (1 / 3) 1 1) ∧
      HasDerivAt w w' 0 ∧ HasDerivAt r r' 0 ∧ 1 < w' ∧ r' < 0 := by
  have h0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have h1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := fun j => by fin_cases j <;> norm_num
  have hC := cdUnitCost_pos (α := 2 / 3) (by norm_num) (by norm_num) one_pos one_pos
  obtain ⟨w, r, w', r', a1, a2, a3, a4, a5, a6, a7, a8, -, a9⟩ :=
    stolperSamuelson_magnification_solved_exists (cdTwoByTwo_isModel h0 h1)
      (cdTwoByTwo_factorIntensity h0 h1 (by norm_num)) one_pos one_pos
      (p1 := fun s => cdUnitCost (2 / 3) 1 1 * Real.exp s) (p2 := fun _ => cdUnitCost (1 / 3) 1 1)
      (t := 0) (by
        rw [cdTwoByTwo_c _ _ (jonesFactorPrices_pos one_pos one_pos), Real.exp_zero, mul_one]
        rfl)
      (cdTwoByTwo_c _ _ (jonesFactorPrices_pos one_pos one_pos))
      ((Real.hasDerivAt_exp 0).const_mul _) (hasDerivAt_const 0 _)
      (by rw [zero_div]; exact div_pos (by positivity) (by positivity))
  refine ⟨w, r, w', r', a1, a2, a3, a4, a5, a6, a7, ?_, ?_⟩
  · simpa [hC.ne'] using a8
  · simpa using a9

/-- Non-vacuity of the solved Rybczynski theorems, by applying
`rybczynski_differential_solved_exists` with `a1 = (2, 1)`, `a2 = (1, 2)`, `L(s) = 3 + s`, `K = 3`
at `s = 0` (`L/K = 1` lies in the cone `(1/2, 2)`): outputs exist and `ŷ1 > 1/3 > 0 > ŷ2`. -/
theorem rybczynski_solved_instance :
    ∃ (y1 y2 : ℝ → ℝ) (y1' y2' : ℝ), (∀ s, 2 * y1 s + 1 * y2 s = 3 + s ∧ 1 * y1 s + 2 * y2 s = 3) ∧
      (∀ᶠ s in 𝓝 0, 0 < y1 s ∧ 0 < y2 s) ∧ HasDerivAt y1 y1' 0 ∧ HasDerivAt y2 y2' 0 ∧
      1 / 3 < y1' / y1 0 ∧ y2' / y2 0 < 0 := by
  obtain ⟨y1, y2, y1', y2', h1, h2, h3, h4, h5, -, h6⟩ := rybczynski_differential_solved_exists
    (a1L := 2) (a1K := 1) (a2L := 1) (a2K := 2) (L := fun s => 3 + s) (K := fun _ => 3) (t := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((hasDerivAt_id' (0 : ℝ)).const_add 3) (hasDerivAt_const 0 3) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨y1, y2, y1', y2', h1, h2, h3, h4, ?_, ?_⟩
  · simpa using h5
  · simpa using h6

end Feenstra.TwoSectorModels

set_option linter.style.longLine false
#print axioms Feenstra.TwoSectorModels.twoSectorPPS
#print axioms Feenstra.TwoSectorModels.twoSectorPPF
#print axioms Feenstra.TwoSectorModels.twoSectorGDP
#print axioms Feenstra.TwoSectorModels.twoSectorMinUnitCost
#print axioms Feenstra.TwoSectorModels.twoSectorUnitCost
#print axioms Feenstra.TwoSectorModels.twoSectorLabourReq
#print axioms Feenstra.TwoSectorModels.twoSectorCapitalReq
#print axioms Feenstra.TwoSectorModels.twoSectorZeroProfit
#print axioms Feenstra.TwoSectorModels.twoSectorFullEmployment
#print axioms Feenstra.TwoSectorModels.twoSectorUnitCost_eq
#print axioms Feenstra.TwoSectorModels.twoSector_factorPrices_pos
#print axioms Feenstra.TwoSectorModels.ricardoPPS
#print axioms Feenstra.TwoSectorModels.ricardoSupply
#print axioms Feenstra.TwoSectorModels.ricardoWage
#print axioms Feenstra.TwoSectorModels.ricardo_supply_of_lt
#print axioms Feenstra.TwoSectorModels.ricardo_supply_of_gt
#print axioms Feenstra.TwoSectorModels.ricardo_supply_of_eq
#print axioms Feenstra.TwoSectorModels.ricardo_bothProduced_iff
#print axioms Feenstra.TwoSectorModels.ricardo_wageEqual_iff
#print axioms Feenstra.TwoSectorModels.ricardoWorldRelSupply
#print axioms Feenstra.TwoSectorModels.ricardo_relSupply_of_lt_autarky
#print axioms Feenstra.TwoSectorModels.ricardo_relSupply_between
#print axioms Feenstra.TwoSectorModels.ricardo_relSupply_of_gt_autarky
#print axioms Feenstra.TwoSectorModels.ricardo_relSupply_at_autarky
#print axioms Feenstra.TwoSectorModels.ricardo_relSupply_at_autarky_foreign
#print axioms Feenstra.TwoSectorModels.ricardoIsTradeEqm
#print axioms Feenstra.TwoSectorModels.ricardo_tradeEqm_price_mem
#print axioms Feenstra.TwoSectorModels.ricardo_tradePattern
#print axioms Feenstra.TwoSectorModels.ricardo_tradeEqm_instance
#print axioms Feenstra.TwoSectorModels.footnote_2
#print axioms Feenstra.TwoSectorModels.ricardo_pps_subset_tradeBudget
#print axioms Feenstra.TwoSectorModels.ricardo_gainsFromTrade
#print axioms Feenstra.TwoSectorModels.footnote_1
#print axioms Feenstra.TwoSectorModels.footnote_1_noGain
#print axioms Feenstra.TwoSectorModels.twoSector_unitCost_eq_g
#print axioms Feenstra.TwoSectorModels.twoSector_a_eq_rel
#print axioms Feenstra.TwoSectorModels.twoSector_unitCost_le
#print axioms Feenstra.TwoSectorModels.equation_1_5
#print axioms Feenstra.TwoSectorModels.twoSectorCost
#print axioms Feenstra.TwoSectorModels.twoSector_cost_eq_mul_unitCost
#print axioms Feenstra.TwoSectorModels.twoSector_averageCost_eq_unitCost
#print axioms Feenstra.TwoSectorModels.twoSector_marginalCost_eq_unitCost
#print axioms Feenstra.TwoSectorModels.twoSector_unitCost_mono
#print axioms Feenstra.TwoSectorModels.twoSector_unitCost_concaveOn
#print axioms Feenstra.TwoSectorModels.twoSector_unitCost_hom
#print axioms Feenstra.TwoSectorModels.equation_1_6_labour
#print axioms Feenstra.TwoSectorModels.equation_1_6_capital
#print axioms Feenstra.TwoSectorModels.equation_1_6_envelope
#print axioms Feenstra.TwoSectorModels.equation_1_6_envelope_instance
#print axioms Feenstra.TwoSectorModels.equations_1_7_1_8
#print axioms Feenstra.TwoSectorModels.equations_1_7_1_8_instance
#print axioms Feenstra.TwoSectorModels.footnote_7
#print axioms Feenstra.TwoSectorModels.footnote_7_inputs
#print axioms Feenstra.TwoSectorModels.footnote_7_instance
#print axioms Feenstra.TwoSectorModels.twoSectorPPS_convex
#print axioms Feenstra.TwoSectorModels.twoSector_vec_combo
#print axioms Feenstra.TwoSectorModels.twoSectorPPF_domain_convex
#print axioms Feenstra.TwoSectorModels.twoSectorPPF_concaveOn
#print axioms Feenstra.TwoSectorModels.twoSector_invisibleHand
#print axioms Feenstra.TwoSectorModels.twoSector_gdp_eq_competitive
#print axioms Feenstra.TwoSectorModels.twoSector_gdp_substitution
#print axioms Feenstra.TwoSectorModels.equation_1_3
#print axioms Feenstra.TwoSectorModels.twoSector_update_dot
#print axioms Feenstra.TwoSectorModels.equation_1_4
#print axioms Feenstra.TwoSectorModels.equation_1_4_instance
#print axioms Feenstra.TwoSectorModels.equation_1_4_envelope_one
#print axioms Feenstra.TwoSectorModels.equation_1_4_envelope_two
#print axioms Feenstra.TwoSectorModels.twoSector_gdp_instance
#print axioms Feenstra.TwoSectorModels.twoSectorExampleTriangle
#print axioms Feenstra.TwoSectorModels.twoSectorExampleTriangle_ppf
#print axioms Feenstra.TwoSectorModels.twoSector_ppf_instance
#print axioms Feenstra.TwoSectorModels.twoSectorNoFIR
#print axioms Feenstra.TwoSectorModels.twoSectorSwapGoods
#print axioms Feenstra.TwoSectorModels.twoSectorSwapGoods_isModel
#print axioms Feenstra.TwoSectorModels.factorPriceInsensitivity
#print axioms Feenstra.TwoSectorModels.factorPriceInsensitivity_endowments
#print axioms Feenstra.TwoSectorModels.factorPriceInsensitivity_needs_both_goods
#print axioms Feenstra.TwoSectorModels.factorPriceEqualization
#print axioms Feenstra.TwoSectorModels.factorPriceEqualization_instance
#print axioms Feenstra.TwoSectorModels.oneSector_wage_strictAntiOn
#print axioms Feenstra.TwoSectorModels.oneSector_wage_instance
#print axioms Feenstra.TwoSectorModels.twoSectorPPSFullEmployment
#print axioms Feenstra.TwoSectorModels.problem_1_1
#print axioms Feenstra.TwoSectorModels.problem_1_2_a
#print axioms Feenstra.TwoSectorModels.problem_1_2_b
#print axioms Feenstra.TwoSectorModels.problem_1_2_instance
#print axioms Feenstra.TwoSectorModels.problem_1_3_a
#print axioms Feenstra.TwoSectorModels.problem_1_3_a_instance
#print axioms Feenstra.TwoSectorModels.problem_1_3_b
#print axioms Feenstra.TwoSectorModels.problem_1_3_b_instance
#print axioms Feenstra.TwoSectorModels.twoSectorGDPAlloc
#print axioms Feenstra.TwoSectorModels.twoSectorGDPAlloc_ge
#print axioms Feenstra.TwoSectorModels.problem_1_4_a
#print axioms Feenstra.TwoSectorModels.problem_1_4_b_labour
#print axioms Feenstra.TwoSectorModels.problem_1_4_b_capital
#print axioms Feenstra.TwoSectorModels.problem_1_4_a_instance
#print axioms Feenstra.TwoSectorModels.problem_1_4_b_instance
#print axioms Feenstra.TwoSectorModels.problem_1_4_c
#print axioms Feenstra.TwoSectorModels.problem_1_4_c_reciprocity
#print axioms Feenstra.TwoSectorModels.problem_1_4_c_instance
#print axioms Feenstra.TwoSectorModels.jonesCostShare
#print axioms Feenstra.TwoSectorModels.jonesCostShare_add
#print axioms Feenstra.TwoSectorModels.jonesCostShare_mem_Ioo
#print axioms Feenstra.TwoSectorModels.equation_1_10
#print axioms Feenstra.TwoSectorModels.equation_1_10_matrix
#print axioms Feenstra.TwoSectorModels.equation_1_11
#print axioms Feenstra.TwoSectorModels.footnote_9
#print axioms Feenstra.TwoSectorModels.jonesWeightedAverage_between
#print axioms Feenstra.TwoSectorModels.equation_1_12a
#print axioms Feenstra.TwoSectorModels.equation_1_12b
#print axioms Feenstra.TwoSectorModels.equation_1_13
#print axioms Feenstra.TwoSectorModels.equation_1_15
#print axioms Feenstra.TwoSectorModels.equation_1_16
#print axioms Feenstra.TwoSectorModels.footnote_10
#print axioms Feenstra.TwoSectorModels.jonesMagnification_endowments
#print axioms Feenstra.TwoSectorModels.equation_1_17
#print axioms Feenstra.TwoSectorModels.equation_1_13_instance
#print axioms Feenstra.TwoSectorModels.equation_1_17_instance
#print axioms Feenstra.TwoSectorModels.equation_1_12a_needs_capital_share
#print axioms Feenstra.TwoSectorModels.jonesThetaL
#print axioms Feenstra.TwoSectorModels.jonesThetaK
#print axioms Feenstra.TwoSectorModels.jonesFactorPrices_pos
#print axioms Feenstra.TwoSectorModels.jonesUnitCost_eq_sum
#print axioms Feenstra.TwoSectorModels.jonesThetaL_eq
#print axioms Feenstra.TwoSectorModels.jonesTheta_add
#print axioms Feenstra.TwoSectorModels.jonesTheta_pos
#print axioms Feenstra.TwoSectorModels.jonesThetaL_lt
#print axioms Feenstra.TwoSectorModels.jonesUnitCost_eq_rel
#print axioms Feenstra.TwoSectorModels.equation_1_9
#print axioms Feenstra.TwoSectorModels.jonesHat_hasDerivAt
#print axioms Feenstra.TwoSectorModels.equation_1_9_prime
#print axioms Feenstra.TwoSectorModels.equation_1_9_prime_prices
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_magnification
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_differential
#print axioms Feenstra.TwoSectorModels.figure_1_7_ray
#print axioms Feenstra.TwoSectorModels.stolperSamuelson
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_differential_instance
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_instance
#print axioms Feenstra.TwoSectorModels.rybczynskiShare
#print axioms Feenstra.TwoSectorModels.rybczynskiShare_add
#print axioms Feenstra.TwoSectorModels.rybczynskiShare_pos
#print axioms Feenstra.TwoSectorModels.equation_1_14
#print axioms Feenstra.TwoSectorModels.equation_1_14_prime
#print axioms Feenstra.TwoSectorModels.rybczynskiShare_lt
#print axioms Feenstra.TwoSectorModels.rybczynski_differential
#print axioms Feenstra.TwoSectorModels.equation_1_17_differential
#print axioms Feenstra.TwoSectorModels.rybczynski_factorPrices_fixed
#print axioms Feenstra.TwoSectorModels.rybczynski
#print axioms Feenstra.TwoSectorModels.rybczynski_capital
#print axioms Feenstra.TwoSectorModels.equation_1_8_prime
#print axioms Feenstra.TwoSectorModels.equation_1_8_prime_unique
#print axioms Feenstra.TwoSectorModels.coneOfDiversification
#print axioms Feenstra.TwoSectorModels.coneOfDiversification_outside
#print axioms Feenstra.TwoSectorModels.equation_1_18
#print axioms Feenstra.TwoSectorModels.rybczynskiLine
#print axioms Feenstra.TwoSectorModels.rybczynskiLine_capital
#print axioms Feenstra.TwoSectorModels.rybczynskiLine_axis
#print axioms Feenstra.TwoSectorModels.problem_1_5_coneA
#print axioms Feenstra.TwoSectorModels.rybczynski_differential_instance
#print axioms Feenstra.TwoSectorModels.equation_1_8_prime_instance
#print axioms Feenstra.TwoSectorModels.rybczynski_instance
#print axioms Feenstra.TwoSectorModels.fpeSet
#print axioms Feenstra.TwoSectorModels.fpeSetOpen
#print axioms Feenstra.TwoSectorModels.fpeSet_vertices
#print axioms Feenstra.TwoSectorModels.fpeSet_world_endowment
#print axioms Feenstra.TwoSectorModels.fpeSet_det_eq_zero
#print axioms Feenstra.TwoSectorModels.fpeSet_sum_apply
#print axioms Feenstra.TwoSectorModels.fpeSet_outputs_add
#print axioms Feenstra.TwoSectorModels.fpeSet_iff
#print axioms Feenstra.TwoSectorModels.fpeSetOpen_iff
#print axioms Feenstra.TwoSectorModels.factorPriceEqualization_revisited
#print axioms Feenstra.TwoSectorModels.factorPriceEqualization_fpeSet
#print axioms Feenstra.TwoSectorModels.factorPriceEqualization_revisited_instance
#print axioms Feenstra.TwoSectorModels.fir_revealed_le
#print axioms Feenstra.TwoSectorModels.fir_factorPrices_opposite
#print axioms Feenstra.TwoSectorModels.fir_cones_ordered
#print axioms Feenstra.TwoSectorModels.fir_laborAbundant_lowWage
#print axioms Feenstra.TwoSectorModels.fir_capitalAbundant_highWage
#print axioms Feenstra.TwoSectorModels.fir_instance
#print axioms Feenstra.TwoSectorModels.firGDP
#print axioms Feenstra.TwoSectorModels.firFeasible
#print axioms Feenstra.TwoSectorModels.firOptimal
#print axioms Feenstra.TwoSectorModels.fir_optimal_coneA
#print axioms Feenstra.TwoSectorModels.fir_optimal_coneB
#print axioms Feenstra.TwoSectorModels.fir_optimal_specialised_low
#print axioms Feenstra.TwoSectorModels.fir_optimal_specialised_high
#print axioms Feenstra.TwoSectorModels.problem_1_5
#print axioms Feenstra.TwoSectorModels.problem_1_5_nonMonotone
#print axioms Feenstra.TwoSectorModels.lernerSupports
#print axioms Feenstra.TwoSectorModels.lernerTangentAt
#print axioms Feenstra.TwoSectorModels.lernerCRS
#print axioms Feenstra.TwoSectorModels.lerner_supports_iff_profit_le
#print axioms Feenstra.TwoSectorModels.lerner_tangent_of_zeroProfit
#print axioms Feenstra.TwoSectorModels.lerner_intercepts
#print axioms Feenstra.TwoSectorModels.lerner_equilibrium_of_mem_cone
#print axioms Feenstra.TwoSectorModels.lerner_factorPriceInsensitivity
#print axioms Feenstra.TwoSectorModels.lerner_factorPriceEqualization
#print axioms Feenstra.TwoSectorModels.lerner_fir_laborAbundant_lowWage
#print axioms Feenstra.TwoSectorModels.lerner_leontief_crs
#print axioms Feenstra.TwoSectorModels.lerner_instance
#print axioms Feenstra.TwoSectorModels.lerner_fir_instance
#print axioms Feenstra.TwoSectorModels.cesCostFn
#print axioms Feenstra.TwoSectorModels.lernerCESIsocostCrossings
#print axioms Feenstra.TwoSectorModels.lernerCESIsoquantCrossings
#print axioms Feenstra.TwoSectorModels.cesCost_eq_mul_cesPrice
#print axioms Feenstra.TwoSectorModels.cesCost_isLeast
#print axioms Feenstra.TwoSectorModels.cesCost_eq_linear
#print axioms Feenstra.TwoSectorModels.cesIndex_eq_linear
#print axioms Feenstra.TwoSectorModels.cesCost_linear_unique
#print axioms Feenstra.TwoSectorModels.lerner_ces_equalSigma_isocost
#print axioms Feenstra.TwoSectorModels.lerner_ces_equalSigma_isoquants
#print axioms Feenstra.TwoSectorModels.lerner_ces_isoquant_example
#print axioms Feenstra.TwoSectorModels.lerner_ces_twice_printed_false
#print axioms Feenstra.TwoSectorModels.lerner_ces_isocost_example
#print axioms Feenstra.TwoSectorModels.lerner_ces_isocost_twice_printed_false
#print axioms Feenstra.TwoSectorModels.cesLogRay
#print axioms Feenstra.TwoSectorModels.cesShare
#print axioms Feenstra.TwoSectorModels.lernerCESGap
#print axioms Feenstra.TwoSectorModels.cesLogRay_arg_pos
#print axioms Feenstra.TwoSectorModels.cesCost_eq_exp_logRay
#print axioms Feenstra.TwoSectorModels.cesCost_ray_point
#print axioms Feenstra.TwoSectorModels.cesLogRay_hasDerivAt
#print axioms Feenstra.TwoSectorModels.cesShare_strictMono
#print axioms Feenstra.TwoSectorModels.cesShare_strictAnti
#print axioms Feenstra.TwoSectorModels.lernerCESGap_strictConvexOn
#print axioms Feenstra.TwoSectorModels.lernerCESGap_continuous
#print axioms Feenstra.TwoSectorModels.cesLogRay_log_bounds
#print axioms Feenstra.TwoSectorModels.lernerCESGap_ge_right
#print axioms Feenstra.TwoSectorModels.lernerCESGap_ge_left
#print axioms Feenstra.TwoSectorModels.lernerCES_mem_crossings_iff
#print axioms Feenstra.TwoSectorModels.lernerCES_crossing_of_gap
#print axioms Feenstra.TwoSectorModels.lernerCES_strictConvex_three
#print axioms Feenstra.TwoSectorModels.lerner_ces_twice
#print axioms Feenstra.TwoSectorModels.lerner_ces_touch_atMostOne
#print axioms Feenstra.TwoSectorModels.lerner_ces_twice_corrected
#print axioms Feenstra.TwoSectorModels.lerner_ces_twice_instance
#print axioms Feenstra.TwoSectorModels.solutionPath_eventuallyEq
#print axioms Feenstra.TwoSectorModels.implicitPath_hasFDerivAt
#print axioms Feenstra.TwoSectorModels.implicitPath_exists
#print axioms Feenstra.TwoSectorModels.scalarPathEquiv
#print axioms Feenstra.TwoSectorModels.scalarPathEquiv_symm_apply
#print axioms Feenstra.TwoSectorModels.scalarPath_partial
#print axioms Feenstra.TwoSectorModels.scalarPath_derivative_eq
#print axioms Feenstra.TwoSectorModels.scalarPath_hasFDerivAt
#print axioms Feenstra.TwoSectorModels.scalarPath_exists
#print axioms Feenstra.TwoSectorModels.scalarPath_partials_eq
#print axioms Feenstra.TwoSectorModels.scalarPath_hasDerivAt
#print axioms Feenstra.TwoSectorModels.scalarPath_exists_real
#print axioms Feenstra.TwoSectorModels.scalarPath_continuousAt_of_strictMonoOn
#print axioms Feenstra.TwoSectorModels.scalarPath_continuousAt_of_strictAntiOn
#print axioms Feenstra.TwoSectorModels.scalarPath_hasDerivAt_of_strictMonoOn
#print axioms Feenstra.TwoSectorModels.scalarPath_hasDerivAt_of_strictAntiOn
#print axioms Feenstra.TwoSectorModels.separablePath_hasDerivAt
#print axioms Feenstra.TwoSectorModels.separablePath_exists
#print axioms Feenstra.TwoSectorModels.separablePath_hasDerivAt_of_strictMonoOn
#print axioms Feenstra.TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn
#print axioms Feenstra.TwoSectorModels.pairPathEquiv
#print axioms Feenstra.TwoSectorModels.pairPathEquiv_symm_apply
#print axioms Feenstra.TwoSectorModels.pairPath_partial
#print axioms Feenstra.TwoSectorModels.pairPath_hasFDerivAt
#print axioms Feenstra.TwoSectorModels.pairPath_exists
#print axioms Feenstra.TwoSectorModels.pairPath_partials_eq
#print axioms Feenstra.TwoSectorModels.pairPath_hasDerivAt
#print axioms Feenstra.TwoSectorModels.pairPath_exists_real
#print axioms Feenstra.TwoSectorModels.separablePair_hasDerivAt
#print axioms Feenstra.TwoSectorModels.separablePair_exists
#print axioms Feenstra.TwoSectorModels.linearPair_iff
#print axioms Feenstra.TwoSectorModels.linearPair_hasDerivAt
#print axioms Feenstra.TwoSectorModels.linearPair_exists
#print axioms Feenstra.TwoSectorModels.extremumPath_hasDerivAt
#print axioms Feenstra.TwoSectorModels.envelopePath_hasFDerivAt
#print axioms Feenstra.TwoSectorModels.envelopePath_hasDerivAt
#print axioms Feenstra.TwoSectorModels.unitCost_hasFDerivAt
#print axioms Feenstra.TwoSectorModels.unitCost_input_continuousOn
#print axioms Feenstra.TwoSectorModels.unitCost_contDiffAt
#print axioms Feenstra.TwoSectorModels.zeroProfitDet
#print axioms Feenstra.TwoSectorModels.zeroProfitDet_pos
#print axioms Feenstra.TwoSectorModels.zeroProfit_exists
#print axioms Feenstra.TwoSectorModels.zeroProfit_path_hasDerivAt
#print axioms Feenstra.TwoSectorModels.zeroProfit_path_continuousAt
#print axioms Feenstra.TwoSectorModels.zeroProfit_path_exists
#print axioms Feenstra.TwoSectorModels.equation_1_9_solved
#print axioms Feenstra.TwoSectorModels.equation_1_9_prime_solved
#print axioms Feenstra.TwoSectorModels.equation_1_9_prime_prices_solved
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_magnification_solved
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_magnification_solved_exists
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_differential_solved
#print axioms Feenstra.TwoSectorModels.unitCost_strictMonoOn_rental
#print axioms Feenstra.TwoSectorModels.footnote_7_solved
#print axioms Feenstra.TwoSectorModels.footnote_7_solved_exists
#print axioms Feenstra.TwoSectorModels.equation_1_14_prime_solved
#print axioms Feenstra.TwoSectorModels.rybczynski_differential_solved
#print axioms Feenstra.TwoSectorModels.rybczynski_differential_solved_exists
#print axioms Feenstra.TwoSectorModels.equation_1_17_differential_solved
#print axioms Feenstra.TwoSectorModels.equation_1_18_solved
#print axioms Feenstra.TwoSectorModels.rybczynski_solved_needs_det
#print axioms Feenstra.TwoSectorModels.equation_1_4_envelope_one_solved
#print axioms Feenstra.TwoSectorModels.equation_1_4_envelope_two_solved
#print axioms Feenstra.TwoSectorModels.equation_1_4_envelope_solved_instance
#print axioms Feenstra.TwoSectorModels.isoquant_minimiser_foc
#print axioms Feenstra.TwoSectorModels.isoquant_tangency_hasFDerivAt
#print axioms Feenstra.TwoSectorModels.equation_1_6_envelope_solved
#print axioms Feenstra.TwoSectorModels.equation_1_6_envelope_solved_exists
#print axioms Feenstra.TwoSectorModels.equation_1_6_envelope_solved_instance
#print axioms Feenstra.TwoSectorModels.problem_1_3_b_solved
#print axioms Feenstra.TwoSectorModels.problem_1_3_b_solved_instance
#print axioms Feenstra.TwoSectorModels.cdUnitCost
#print axioms Feenstra.TwoSectorModels.cdUnitCost_pos
#print axioms Feenstra.TwoSectorModels.log_cdUnitCost
#print axioms Feenstra.TwoSectorModels.cdUnitCost_le
#print axioms Feenstra.TwoSectorModels.cdTwoByTwo
#print axioms Feenstra.TwoSectorModels.cdTwoByTwo_c
#print axioms Feenstra.TwoSectorModels.cdTwoByTwo_isModel
#print axioms Feenstra.TwoSectorModels.cdTwoByTwo_factorIntensity
#print axioms Feenstra.TwoSectorModels.cdUnitCost_exp
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_solved_instance
#print axioms Feenstra.TwoSectorModels.stolperSamuelson_solved_exists_instance
#print axioms Feenstra.TwoSectorModels.rybczynski_solved_instance
