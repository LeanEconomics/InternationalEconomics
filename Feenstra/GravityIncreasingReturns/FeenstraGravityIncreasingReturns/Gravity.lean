/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The frictionless gravity equation

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 144–146, equations
(5.13)–(5.16).

Countries `i, j : ι` (finitely many) are completely specialised: each product is indexed by its
producer `i` and a label `k : κ`, with output value `yᵢₖ` (prices are equal everywhere and
normalised to one). GDP is `Yⁱ = Σₖ yᵢₖ` and world GDP `Yʷ = Σᵢ Yⁱ`. We prove:

* (5.13) under identical homothetic demand (each country spends the same share `bᵢₖ` of its
  expenditure on product `(i, k)`), balanced trade (expenditure = GDP) and market clearing,
  exports of product `k` from `i` to `j` are `Xₖⁱʲ = sʲ yᵢₖ` with `sʲ = Yʲ/Yʷ`
  (`equation_5_13`); such demands exist (`gravity_demand_exists`);
* (5.14) `Xⁱʲ = sʲYⁱ = YⁱYʲ/Yʷ = sʲsⁱYʷ = Xʲⁱ` (`equation_5_14`);
* (5.15) `Xⁱʲ + Xʲⁱ = (2/Yʷ)YⁱYʲ` (`equation_5_15`) and (5.16) `= 2sⁱsʲYʷ` (`equation_5_16`);
* the expenditure shares sum to one (`gravity_shares_sum`).
-/

namespace Feenstra.GravityIncreasingReturns

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- GDP of country `i`, `Yⁱ = Σₖ yᵢₖ` (p. 145). -/
def gravityGDP (y : ι → κ → ℝ) (i : ι) : ℝ := ∑ k, y i k

/-- World GDP, `Yʷ = Σᵢ Yⁱ` (p. 145). -/
def gravityWorldGDP (y : ι → κ → ℝ) : ℝ := ∑ i, gravityGDP y i

/-- Country `j`'s share of world GDP, `sʲ = Yʲ/Yʷ` (p. 145). -/
noncomputable def gravityShare (y : ι → κ → ℝ) (j : ι) : ℝ := gravityGDP y j / gravityWorldGDP y

/-- Total exports from `i` to `j`, `Xⁱʲ = Σₖ sʲ yᵢₖ`, the sum of (5.13) over products. -/
noncomputable def gravityExports (y : ι → κ → ℝ) (i j : ι) : ℝ := ∑ k, gravityShare y j * y i k

/-- The shares `sʲ` sum to one when world GDP is nonzero (p. 145). -/
theorem gravity_shares_sum (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) :
    ∑ j, gravityShare y j = 1 := by
  simp only [gravityShare]
  rw [← Finset.sum_div]
  exact div_self hw

/-- Feenstra, (5.13), p. 145. Let `D i j k` be country `j`'s purchases of product `k` of country
`i`. Under identical homothetic demand at common prices (`D i j k = bᵢₖ Eʲ`, the same budget share
`bᵢₖ` in every country), balanced trade (`Eʲ = Yʲ`) and market clearing (`Σⱼ D i j k = yᵢₖ`),
with `Yʷ ≠ 0`, exports are `Xₖⁱʲ = D i j k = sʲ yᵢₖ`. -/
theorem equation_5_13 (y : ι → κ → ℝ) (D : ι → ι → κ → ℝ) (b : ι → κ → ℝ) (E : ι → ℝ)
    (hdem : ∀ i j k, D i j k = b i k * E j) (hbal : ∀ j, E j = gravityGDP y j)
    (hclear : ∀ i k, ∑ j, D i j k = y i k) (hw : gravityWorldGDP y ≠ 0) :
    ∀ i j k, D i j k = gravityShare y j * y i k := by
  intro i j k
  have hb : b i k = y i k / gravityWorldGDP y := by
    rw [eq_div_iff hw, ← hclear i k, gravityWorldGDP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hdem, hbal]
  rw [hdem, hbal, hb, gravityShare]
  ring

/-- Non-vacuity of (5.13): for any outputs with `Yʷ ≠ 0`, the demands `D i j k = (yᵢₖ/Yʷ)Yʲ`
are identical-homothetic, satisfy balanced trade and clear every market. -/
theorem gravity_demand_exists (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) :
    ∃ (D : ι → ι → κ → ℝ) (b : ι → κ → ℝ) (E : ι → ℝ),
      (∀ i j k, D i j k = b i k * E j) ∧ (∀ j, E j = gravityGDP y j) ∧
        ∀ i k, ∑ j, D i j k = y i k := by
  refine ⟨fun i j k => y i k / gravityWorldGDP y * gravityGDP y j,
    fun i k => y i k / gravityWorldGDP y, gravityGDP y, fun _ _ _ => rfl, fun _ => rfl,
    fun i k => ?_⟩
  rw [← Finset.mul_sum]
  change y i k / gravityWorldGDP y * gravityWorldGDP y = y i k
  field_simp

/-- Feenstra, (5.14), p. 145: `Xⁱʲ = sʲYⁱ = YⁱYʲ/Yʷ = sʲsⁱYʷ = Xʲⁱ` (`Yʷ ≠ 0`). -/
theorem equation_5_14 (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) (i j : ι) :
    gravityExports y i j = gravityShare y j * gravityGDP y i ∧
      gravityShare y j * gravityGDP y i = gravityGDP y j * gravityGDP y i / gravityWorldGDP y ∧
      gravityGDP y j * gravityGDP y i / gravityWorldGDP y =
        gravityShare y j * gravityShare y i * gravityWorldGDP y ∧
      gravityShare y j * gravityShare y i * gravityWorldGDP y = gravityExports y j i := by
  have hX : ∀ a b : ι, gravityExports y a b = gravityShare y b * gravityGDP y a := by
    intro a b
    rw [gravityExports, gravityGDP, Finset.mul_sum]
  refine ⟨hX i j, by rw [gravityShare]; ring, by simp only [gravityShare]; field_simp, ?_⟩
  rw [hX j i, gravityShare, gravityShare]
  field_simp

/-- Feenstra, (5.15), p. 145: bilateral trade `Xⁱʲ + Xʲⁱ = (2/Yʷ)YⁱYʲ`. -/
theorem equation_5_15 (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) (i j : ι) :
    gravityExports y i j + gravityExports y j i =
      2 / gravityWorldGDP y * (gravityGDP y i * gravityGDP y j) := by
  obtain ⟨h1, h2, -, -⟩ := equation_5_14 y hw i j
  obtain ⟨h1', h2', -, -⟩ := equation_5_14 y hw j i
  rw [h1, h2, h1', h2']
  ring

/-- Feenstra, (5.16), p. 146: `Xⁱʲ + Xʲⁱ = 2sⁱsʲYʷ`. -/
theorem equation_5_16 (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) (i j : ι) :
    gravityExports y i j + gravityExports y j i =
      2 * gravityShare y i * gravityShare y j * gravityWorldGDP y := by
  rw [equation_5_15 y hw, gravityShare, gravityShare]
  field_simp

end Feenstra.GravityIncreasingReturns
