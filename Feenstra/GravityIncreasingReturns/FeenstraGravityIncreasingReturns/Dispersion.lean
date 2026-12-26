/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.Gravity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Basic

/-!
# Helpman's theorem and the size dispersion index

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 146–147, equations (5.16)–(5.18).

Trade flows satisfy the frictionless gravity equation `Xⁱʲ = YⁱYʲ/Yʷ` (5.14). For a region
`A` (a finite set of countries) with GDP `Yᴬ = Σ_{i∈A} Yⁱ`, regional shares `sⁱᴬ = Yⁱ/Yᴬ` and
world share `sᴬ = Yᴬ/Yʷ`, we prove:

* the two-country derivation in the text: `(Xⁱʲ + Xʲⁱ)/Yᴬ = 2sⁱᴬsʲᴬsᴬ` and
  `2sⁱᴬsʲᴬ = 1 − (sⁱᴬ)² − (sʲᴬ)²` (`helpman_two_country`);
* **Helpman's theorem (5.17)** for any finite region (the text proves only two countries):
  the volume of trade within `A`, `Σ_{i≠j∈A} Xⁱʲ`, over `Yᴬ` equals `sᴬ(1 − Σ_{i∈A}(sⁱᴬ)²)`
  (`helpman_equation_5_17`), and its form for the economy of `Gravity.lean`
  (`helpman_equation_5_17_gravity`);
* the dispersion index `1 − Σᵢ sᵢ²` with shares summing to one over `n` countries equals
  `1 − 1/n − Σᵢ(sᵢ − 1/n)²`, so it is at most `1 − 1/n`, with equality iff all shares are `1/n`
  (`helpmanDispersion_le`, `helpmanDispersion_eq_max_iff`); for nonnegative shares it lies in
  `[0, 1 − sₖ²]` and tends to `0` as one share tends to `1` (`helpmanDispersion_bounds`,
  `helpmanDispersion_tendsto_zero`);
* (5.18) the log form for a pair of countries (`helpman_equation_5_18`).
-/

namespace Feenstra.GravityIncreasingReturns

open Finset Filter Topology

/-- Feenstra, (5.16)–(5.17), p. 146, the two-country case as derived in the text: with
`Xⁱʲ = Xʲⁱ = YⁱYʲ/Yʷ`, `Yᴬ = Yⁱ + Yʲ ≠ 0` and `Yʷ ≠ 0`,
`(Xⁱʲ + Xʲⁱ)/Yᴬ = 2sⁱᴬsʲᴬsᴬ = sᴬ(1 − (sⁱᴬ)² − (sʲᴬ)²)`. (The text's `sⁱᴬ = Yʲ/Yᴬ` is a misprint for
`Yⁱ/Yᴬ`.) -/
theorem helpman_two_country {Yi Yj Yw : ℝ} (hA : Yi + Yj ≠ 0) (hw : Yw ≠ 0) :
    (Yi * Yj / Yw + Yj * Yi / Yw) / (Yi + Yj) =
        2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) * ((Yi + Yj) / Yw) ∧
      Yi / (Yi + Yj) + Yj / (Yi + Yj) = 1 ∧
      2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) =
        1 - (Yi / (Yi + Yj)) ^ 2 - (Yj / (Yi + Yj)) ^ 2 := by
  refine ⟨by field_simp; ring, by field_simp, by field_simp; ring⟩

/-- The off-diagonal sum `Σ_{i∈A} Σ_{j∈A, j≠i} YⁱYʲ = (Yᴬ)² − Σ_{i∈A} (Yⁱ)²`. -/
theorem helpman_offDiagonal_sum {ι : Type*} [DecidableEq ι] (A : Finset ι) (Y : ι → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A.erase i, Y i * Y j = (∑ i ∈ A, Y i) ^ 2 - ∑ i ∈ A, Y i ^ 2 := by
  have h : ∀ i ∈ A, ∑ j ∈ A.erase i, Y i * Y j = Y i * (∑ j ∈ A, Y j) - Y i ^ 2 := by
    intro i hi
    rw [← mul_sum, sum_erase_eq_sub hi]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, ← sum_mul]
  ring

/-- **Helpman's theorem** (Helpman 1987), Feenstra (5.17), p. 146, for an arbitrary finite
region `A`: if `Xⁱʲ = YⁱYʲ/Yʷ` for all countries (complete specialisation, identical homothetic
tastes and free trade, via (5.14)), then
`(Σ_{i∈A} Σ_{j∈A, j≠i} Xⁱʲ)/Yᴬ = sᴬ(1 − Σ_{i∈A}(sⁱᴬ)²)`, with `Yᴬ = Σ_{i∈A}Yⁱ ≠ 0`,
`sⁱᴬ = Yⁱ/Yᴬ`, `sᴬ = Yᴬ/Yʷ`, `Yʷ ≠ 0`. -/
theorem helpman_equation_5_17 {ι : Type*} [DecidableEq ι] (A : Finset ι) (Y : ι → ℝ)
    (X : ι → ι → ℝ) (Yw : ℝ) (hX : ∀ i j, X i j = Y i * Y j / Yw) (hw : Yw ≠ 0)
    (hA : ∑ i ∈ A, Y i ≠ 0) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, X i j) / ∑ i ∈ A, Y i =
      (∑ i ∈ A, Y i) / Yw * (1 - ∑ i ∈ A, (Y i / ∑ l ∈ A, Y l) ^ 2) := by
  have h1 : ∑ i ∈ A, ∑ j ∈ A.erase i, X i j = ((∑ i ∈ A, Y i) ^ 2 - ∑ i ∈ A, Y i ^ 2) / Yw := by
    rw [← helpman_offDiagonal_sum, sum_div]
    exact sum_congr rfl fun i _ => by rw [sum_div]; exact sum_congr rfl fun j _ => hX i j
  have h2 : ∑ i ∈ A, (Y i / ∑ l ∈ A, Y l) ^ 2 = (∑ i ∈ A, Y i ^ 2) / (∑ l ∈ A, Y l) ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => div_pow _ _ _
  rw [h1, h2]
  field_simp

/-- Helpman's theorem (5.17), p. 146, for the specialised economy of (5.13)–(5.14): the volume
of trade within `A` over `Yᴬ` is `sᴬ` times the dispersion index of the regional shares. -/
theorem helpman_equation_5_17_gravity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (y : ι → κ → ℝ) (A : Finset ι) (hw : gravityWorldGDP y ≠ 0)
    (hA : ∑ i ∈ A, gravityGDP y i ≠ 0) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, gravityExports y i j) / ∑ i ∈ A, gravityGDP y i =
      (∑ i ∈ A, gravityGDP y i) / gravityWorldGDP y *
        (1 - ∑ i ∈ A, (gravityGDP y i / ∑ l ∈ A, gravityGDP y l) ^ 2) := by
  refine helpman_equation_5_17 A (gravityGDP y) (gravityExports y) _ (fun i j => ?_) hw hA
  obtain ⟨h1, h2, -, -⟩ := equation_5_14 y hw i j
  rw [h1, h2, mul_comm (gravityGDP y j)]

/-- The size dispersion index `1 − Σᵢ sᵢ²` (p. 146). -/
def helpmanDispersion {ι : Type*} [Fintype ι] (s : ι → ℝ) : ℝ := 1 - ∑ i, s i ^ 2

/-- With shares summing to one over `n ≥ 1` countries,
`1 − Σᵢ sᵢ² = 1 − 1/n − Σᵢ(sᵢ − 1/n)²`. -/
theorem helpmanDispersion_eq {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ)
    (hs : ∑ i, s i = 1) :
    helpmanDispersion s =
      1 - 1 / Fintype.card ι - ∑ i, (s i - 1 / Fintype.card ι) ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∑ i, (s i - 1 / Fintype.card ι) ^ 2 =
      ∑ i, s i ^ 2 - 2 / Fintype.card ι * ∑ i, s i +
        Fintype.card ι * (1 / Fintype.card ι) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    congr 1
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [helpmanDispersion, e, hs]
  field_simp
  ring

/-- Feenstra, p. 147: with `n` countries and shares summing to one, the dispersion index is at
most `1 − 1/n`. -/
theorem helpmanDispersion_le {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ)
    (hs : ∑ i, s i = 1) : helpmanDispersion s ≤ 1 - 1 / Fintype.card ι := by
  rw [helpmanDispersion_eq s hs]
  have : 0 ≤ ∑ i, (s i - 1 / Fintype.card ι) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Feenstra, p. 147: the maximum `1 − 1/n` is attained exactly when every share is `1/n`. -/
theorem helpmanDispersion_eq_max_iff {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ)
    (hs : ∑ i, s i = 1) :
    helpmanDispersion s = 1 - 1 / Fintype.card ι ↔ ∀ i, s i = 1 / Fintype.card ι := by
  rw [helpmanDispersion_eq s hs]
  constructor
  · intro h i
    have h0 : ∑ i, (s i - 1 / Fintype.card ι) ^ 2 = 0 := by linarith
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (s i - 1 / Fintype.card ι)).mp h0 i
      (mem_univ i)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    simp [h]

/-- Feenstra, p. 147: for nonnegative shares summing to one, `0 ≤ 1 − Σᵢ sᵢ² ≤ 1 − sₖ²` for
every country `k`. -/
theorem helpmanDispersion_bounds {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∑ i, s i = 1)
    (h0 : ∀ i, 0 ≤ s i) (k : ι) :
    0 ≤ helpmanDispersion s ∧ helpmanDispersion s ≤ 1 - s k ^ 2 := by
  have hle : ∀ i, s i ≤ 1 := fun i => by
    rw [← hs]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  refine ⟨?_, ?_⟩
  · rw [helpmanDispersion, sub_nonneg, ← hs]
    exact sum_le_sum fun i _ => by nlinarith [h0 i, hle i]
  · rw [helpmanDispersion]
    have := single_le_sum (f := fun i => s i ^ 2) (fun j _ => sq_nonneg (s j)) (mem_univ k)
    linarith

/-- Feenstra, p. 147: as one country's share tends to one (shares nonnegative, summing to one),
the dispersion index tends to zero. -/
theorem helpmanDispersion_tendsto_zero {ι α : Type*} [Fintype ι] {l : Filter α}
    (s : α → ι → ℝ) (hs : ∀ t, ∑ i, s t i = 1) (h0 : ∀ t i, 0 ≤ s t i) (k : ι)
    (hk : Tendsto (fun t => s t k) l (𝓝 1)) :
    Tendsto (fun t => helpmanDispersion (s t)) l (𝓝 0) := by
  have hup : Tendsto (fun t => 1 - s t k ^ 2) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hk.pow 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun t => (helpmanDispersion_bounds (s t) (hs t) (h0 t) k).1)
    (fun t => (helpmanDispersion_bounds (s t) (hs t) (h0 t) k).2)

/-- Feenstra, (5.18), p. 147: for a pair of countries with `Yⁱ, Yʲ, Yʷ > 0` and
`Xⁱʲ = Xʲⁱ = YⁱYʲ/Yʷ`,
`ln((Xⁱʲ + Xʲⁱ)/(Yⁱ + Yʲ)) = ln(sⁱ + sʲ) + ln(1 − (Yⁱ/(Yⁱ+Yʲ))² − (Yʲ/(Yⁱ+Yʲ))²)`. -/
theorem helpman_equation_5_18 {Yi Yj Yw : ℝ} (hi : 0 < Yi) (hj : 0 < Yj) (hw : 0 < Yw) :
    Real.log ((Yi * Yj / Yw + Yj * Yi / Yw) / (Yi + Yj)) =
      Real.log (Yi / Yw + Yj / Yw) +
        Real.log (1 - (Yi / (Yi + Yj)) ^ 2 - (Yj / (Yi + Yj)) ^ 2) := by
  have hA : 0 < Yi + Yj := by linarith
  obtain ⟨h1, -, h3⟩ := helpman_two_country hA.ne' hw.ne'
  have hpos : 0 < 1 - (Yi / (Yi + Yj)) ^ 2 - (Yj / (Yi + Yj)) ^ 2 := by
    rw [← h3]; positivity
  rw [← Real.log_mul (by positivity) hpos.ne', h1, ← h3]
  congr 1
  field_simp

end Feenstra.GravityIncreasingReturns
