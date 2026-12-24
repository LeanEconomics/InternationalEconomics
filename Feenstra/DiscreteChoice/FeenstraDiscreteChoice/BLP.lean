/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-!
# BLP random coefficients (Feenstra, Appendix B, pp. 435–436)

Definitions for the random-coefficients model of Berry, Levinsohn and Pakes: characteristics
`z_j ∈ ℝ^K`, individual taste coefficients `β^h = β̄ + η^h`.

* (B.3′) `blpUtility`: `u_j^h = β^h · z_j − α p_j + ξ_j`.
* (B.1′) `blpRandomUtility`, `equation_B_1_prime`: substituting `β^h = β̄ + η^h` gives
  `V_j^h = β̄ · z_j − α p_j + ξ_j + (η^h · z_j + ε_j^h)`, the mean utility `blpMeanUtility`
  plus a composite error; `blpRandomUtility_eta_zero`: with no taste heterogeneity the error is
  `ε_j^h` alone, as in (B.1)–(B.3).
* `blpSimulatedShare`: the simulated choice probability, the fraction of draws for which `j`
  has the highest utility (`blpSimulatedShare_nonneg`, `blpSimulatedShare_le_one`).

The estimation by simulation itself (matching simulated to observed shares) is computation and
is not formalised.
-/

namespace Feenstra.DiscreteChoice

variable {ι : Type*} {K : Type*} [Fintype K]

/-- Feenstra, (B.3′), p. 435: utility with individual coefficients,
`u_j^h = β^h · z_j − α p_j + ξ_j`. -/
def blpUtility (βh : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ : ι → ℝ) (j : ι) : ℝ :=
  βh ⬝ᵥ z j - α * p j + ξ j

/-- Feenstra, p. 436: the mean utility `β̄ · z_j − α p_j + ξ_j` common to all consumers. -/
def blpMeanUtility (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ : ι → ℝ) (j : ι) : ℝ :=
  βbar ⬝ᵥ z j - α * p j + ξ j

/-- Feenstra, (B.1′), p. 436: `V_j^h = β̄ · z_j − α p_j + ξ_j + (η^h · z_j + ε_j^h)`. -/
def blpRandomUtility (βbar ηh : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ εh : ι → ℝ) (j : ι) : ℝ :=
  blpMeanUtility βbar α z p ξ j + (ηh ⬝ᵥ z j + εh j)

/-- Feenstra, (B.1′), p. 436: with `β^h = β̄ + η^h`, the utility (B.3′) plus `ε_j^h` is the
mean utility plus the composite error `η^h · z_j + ε_j^h`. -/
theorem equation_B_1_prime (βbar ηh : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ εh : ι → ℝ)
    (j : ι) :
    blpUtility (βbar + ηh) α z p ξ j + εh j = blpRandomUtility βbar ηh α z p ξ εh j := by
  simp only [blpUtility, blpRandomUtility, blpMeanUtility, add_dotProduct]
  ring

/-- Without taste heterogeneity (`η^h = 0`) the composite error of (B.1′) is `ε_j^h`, as in
(B.1). -/
theorem blpRandomUtility_eta_zero (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ εh : ι → ℝ)
    (j : ι) :
    blpRandomUtility βbar 0 α z p ξ εh j = blpMeanUtility βbar α z p ξ j + εh j := by
  simp [blpRandomUtility]

/-- Feenstra, p. 436: the simulated choice probability of product `j`: given draws
`r ↦ (η^r, ε^r)`, the fraction of draws for which `j` has the highest utility (B.1′). -/
noncomputable def blpSimulatedShare [Fintype ι] {R : ℕ} (βbar : K → ℝ) (α : ℝ)
    (z : ι → K → ℝ) (p ξ : ι → ℝ) (η : Fin R → K → ℝ) (ε : Fin R → ι → ℝ) (j : ι) : ℝ := by
  classical
  exact ((Finset.univ.filter fun r : Fin R => ∀ k, blpRandomUtility βbar (η r) α z p ξ (ε r) k ≤
    blpRandomUtility βbar (η r) α z p ξ (ε r) j).card : ℝ) / R

/-- The simulated share is nonnegative. -/
theorem blpSimulatedShare_nonneg [Fintype ι] {R : ℕ} (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ)
    (p ξ : ι → ℝ) (η : Fin R → K → ℝ) (ε : Fin R → ι → ℝ) (j : ι) :
    0 ≤ blpSimulatedShare βbar α z p ξ η ε j := by
  unfold blpSimulatedShare
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The simulated share is at most one. -/
theorem blpSimulatedShare_le_one [Fintype ι] {R : ℕ} (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ)
    (p ξ : ι → ℝ) (η : Fin R → K → ℝ) (ε : Fin R → ι → ℝ) (j : ι) :
    blpSimulatedShare βbar α z p ξ η ε j ≤ 1 := by
  classical
  unfold blpSimulatedShare
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR; simp
  · rw [div_le_one (by exact_mod_cast hR)]
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin R)) (fun r => ∀ k,
      blpRandomUtility βbar (η r) α z p ξ (ε r) k ≤ blpRandomUtility βbar (η r) α z p ξ (ε r) j)
    rw [Finset.card_univ, Fintype.card_fin] at h
    convert (Nat.cast_le (α := ℝ)).mpr h

end Feenstra.DiscreteChoice
