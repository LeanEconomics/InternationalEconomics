/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MWGGeneralEquilibriumExamples.TwoByTwo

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
