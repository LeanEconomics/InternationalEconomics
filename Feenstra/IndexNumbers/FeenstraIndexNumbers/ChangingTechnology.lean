/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.InputPriceIndex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Changing technology: the mixture cost function and Diewert's Theorem 2

Feenstra, Appendix A, "Changing Technology", (A.11)–(A.13), p. 415. The reference technology is
the Minkowski combination `(1 − α)S⁰ + αS¹` of the two periods' technology sets, producing the
mixture `(1 − α)y⁰ + αy¹` of the two output vectors.

* `mixtureTech`, `mixtureCost` (A.11), `mixturePriceIndex` (A.12).
* `mixtureTech_zero`, `mixtureTech_one`: the endpoints are `S⁰` and `S¹`.
* `theorem_2_abstract`: the intermediate-value step: a continuous family of indexes with
  `P(0) ≤ P_L` and `P(1) ≥ P_P` takes a value between `P_P` and `P_L`.
* `theorem_2`: **Theorem 2 (Diewert 1983)**, (A.13), with the hypothesis the book omits:
  `α ↦ C(p, α)` continuous on `[0, 1]` (and `C(p⁰, α) ≠ 0`).
* `theorem_2_abstract_without_continuity_false`: without continuity the intermediate-value step
  fails.
* `mixtureCost_singleton`, `theorem_2_instance`: technologies `Sᵗ = {(aᵗ, yᵗ)}` (technical change
  in input requirements) satisfy every hypothesis of `theorem_2`.
-/

namespace Feenstra.IndexNumbers

open Set
open scoped Pointwise

variable {ι κ : Type*} [Fintype ι]

/-- The α-mixture technology `(1 − α)S⁰ + αS¹` (Minkowski combination), Feenstra p. 415. -/
def mixtureTech (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (α : ℝ) : Set ((ι → ℝ) × (κ → ℝ)) :=
  (1 - α) • S₀ + α • S₁

/-- Feenstra (A.11), p. 415: `C(p, α) = min_q {p·q : (q, (1 − α)y⁰ + αy¹) ∈ (1 − α)S⁰ + αS¹}`. -/
noncomputable def mixtureCost (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (y₀ y₁ : κ → ℝ) (p : ι → ℝ)
    (α : ℝ) : ℝ :=
  inputCost (mixtureTech S₀ S₁ α) p ((1 - α) • y₀ + α • y₁)

/-- Feenstra (A.12), p. 415: `P(p⁰, p¹, α) = C(p¹, α)/C(p⁰, α)`. -/
noncomputable def mixturePriceIndex (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (y₀ y₁ : κ → ℝ)
    (p₀ p₁ : ι → ℝ) (α : ℝ) : ℝ :=
  mixtureCost S₀ S₁ y₀ y₁ p₁ α / mixtureCost S₀ S₁ y₀ y₁ p₀ α

omit [Fintype ι] in
/-- At `α = 0` the mixture technology is `S⁰` (when `S¹` is nonempty). -/
lemma mixtureTech_zero (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₁ : S₁.Nonempty) :
    mixtureTech S₀ S₁ 0 = S₀ := by
  unfold mixtureTech
  rw [sub_zero, one_smul, zero_smul_set h₁, add_zero]

omit [Fintype ι] in
/-- At `α = 1` the mixture technology is `S¹` (when `S⁰` is nonempty). -/
lemma mixtureTech_one (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₀ : S₀.Nonempty) :
    mixtureTech S₀ S₁ 1 = S₁ := by
  unfold mixtureTech
  rw [sub_self, one_smul, zero_smul_set h₀, zero_add]

/-- At `α = 0` the mixture cost is the period-0 cost `C⁰(p, y⁰)`. -/
lemma mixtureCost_zero (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₁ : S₁.Nonempty) (y₀ y₁ : κ → ℝ)
    (p : ι → ℝ) : mixtureCost S₀ S₁ y₀ y₁ p 0 = inputCost S₀ p y₀ := by
  unfold mixtureCost
  rw [mixtureTech_zero S₀ S₁ h₁, sub_zero, one_smul, zero_smul, add_zero]

/-- At `α = 1` the mixture cost is the period-1 cost `C¹(p, y¹)`. -/
lemma mixtureCost_one (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₀ : S₀.Nonempty) (y₀ y₁ : κ → ℝ)
    (p : ι → ℝ) : mixtureCost S₀ S₁ y₀ y₁ p 1 = inputCost S₁ p y₁ := by
  unfold mixtureCost
  rw [mixtureTech_one S₀ S₁ h₀, sub_self, one_smul, zero_smul, zero_add]

/-- The intermediate-value step of Theorem 2 (Diewert 1983), Feenstra p. 415: if
`α ↦ P(α)` is continuous on `[0, 1]` with `P(0) ≤ P_L` and `P(1) ≥ P_P`, some `α ∈ [0, 1]`
has `P(α)` between `P_L` and `P_P` (in whichever order they are). -/
theorem theorem_2_abstract {P : ℝ → ℝ} {PL PP : ℝ} (hcont : ContinuousOn P (Icc 0 1))
    (h₀ : P 0 ≤ PL) (h₁ : PP ≤ P 1) :
    ∃ α ∈ Icc (0 : ℝ) 1, (PL ≤ P α ∧ P α ≤ PP) ∨ (PP ≤ P α ∧ P α ≤ PL) := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) hcont
  rcases le_total PL PP with h | h
  · obtain ⟨α, hα, hPα⟩ := hivt ⟨h₀, h.trans h₁⟩
    exact ⟨α, hα, Or.inl ⟨hPα.ge, hPα.le.trans h⟩⟩
  · by_cases h0 : PP ≤ P 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inr ⟨h0, h₀⟩⟩
    · obtain ⟨α, hα, hPα⟩ := hivt ⟨(not_le.mp h0).le, h₁⟩
      exact ⟨α, hα, Or.inr ⟨hPα.ge, hPα.le.trans h⟩⟩

/-- **Theorem 2 (Diewert 1983)**, Feenstra (A.13), p. 415: with cost-minimising data (A.7) in
both periods, there is `α ∈ [0, 1]` with `P(p⁰, p¹, α)` between `P_L` and `P_P`. The book omits
the hypothesis (Diewert's) that `α ↦ C(p, α)` is continuous on `[0, 1]`; it is assumed here,
together with `C(p⁰, α) ≠ 0`. -/
theorem theorem_2 {S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))} (hS₀ : ∀ x ∈ S₀, ∀ i, 0 ≤ x.1 i)
    (hS₁ : ∀ x ∈ S₁, ∀ i, 0 ≤ x.1 i) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hq₀ : (q₀, y₀) ∈ S₀) (hq₁ : (q₁, y₁) ∈ S₁)
    (hA7₀ : inputCost S₀ p₀ y₀ = ∑ i, q₀ i * p₀ i)
    (hA7₁ : inputCost S₁ p₁ y₁ = ∑ i, q₁ i * p₁ i)
    (hpos₀ : 0 < ∑ i, q₀ i * p₀ i) (hpos₁ : 0 < inputCost S₁ p₀ y₁)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i)
    (hcont₀ : ContinuousOn (mixtureCost S₀ S₁ y₀ y₁ p₀) (Icc 0 1))
    (hcont₁ : ContinuousOn (mixtureCost S₀ S₁ y₀ y₁ p₁) (Icc 0 1))
    (hne : ∀ α ∈ Icc (0 : ℝ) 1, mixtureCost S₀ S₁ y₀ y₁ p₀ α ≠ 0) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ q₀ q₁ ≤ mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ≤ paasche p₀ p₁ q₀ q₁) ∨
        (paasche p₀ p₁ q₀ q₁ ≤ mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex S₀ S₁ y₀ y₁ p₀ p₁ α ≤ laspeyres p₀ p₁ q₀ q₁) := by
  have hn₀ : S₀.Nonempty := ⟨_, hq₀⟩
  have hn₁ : S₁.Nonempty := ⟨_, hq₁⟩
  refine theorem_2_abstract (hcont₁.div hcont₀ hne) ?_ ?_
  · unfold mixturePriceIndex
    rw [mixtureCost_zero S₀ S₁ hn₁, mixtureCost_zero S₀ S₁ hn₁]
    exact inputPriceIndex_le_laspeyres hS₀ hp₁ hq₀ hA7₀ hpos₀
  · unfold mixturePriceIndex
    rw [mixtureCost_one S₀ S₁ hn₀, mixtureCost_one S₀ S₁ hn₀]
    exact paasche_le_inputPriceIndex hS₁ hp₀ hq₁ hA7₁ hpos₁ hnn₁

/-- Continuity cannot be dropped from the intermediate-value step of Theorem 2: a family that
jumps from `0` to `3` at `α = 1` satisfies `P(0) ≤ P_L = 2` and `P(1) ≥ P_P = 1` but never lies
between `1` and `2`. -/
theorem theorem_2_abstract_without_continuity_false :
    ¬ ∀ (P : ℝ → ℝ) (PL PP : ℝ), P 0 ≤ PL → PP ≤ P 1 →
      ∃ α ∈ Icc (0 : ℝ) 1, (PL ≤ P α ∧ P α ≤ PP) ∨ (PP ≤ P α ∧ P α ≤ PL) := by
  intro h
  obtain ⟨α, -, hα⟩ := h (fun α => if α < 1 then 0 else 3) 2 1 (by norm_num) (by norm_num)
  by_cases hα1 : α < 1
  · simp only [hα1, ite_true] at hα
    norm_num at hα
  · simp only [hα1, ite_false] at hα
    norm_num at hα

/-- The mixture cost of single-point technologies `Sᵗ = {(aᵗ, yᵗ)}`: the mixture requires the
inputs `(1 − α)a⁰ + αa¹`, so `C(p, α) = ∑ ((1 − α)aᵢ⁰ + αaᵢ¹) pᵢ`. -/
lemma mixtureCost_singleton (a₀ a₁ p : ι → ℝ) (y₀ y₁ : κ → ℝ) (α : ℝ) :
    mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p α =
      ∑ i, ((1 - α) * a₀ i + α * a₁ i) * p i := by
  unfold mixtureCost mixtureTech inputCost
  rw [Set.smul_set_singleton, Set.smul_set_singleton, Set.singleton_add_singleton]
  have hset : {q | (q, (1 - α) • y₀ + α • y₁) ∈
      ({(1 - α) • (a₀, y₀) + α • (a₁, y₁)} : Set ((ι → ℝ) × (κ → ℝ)))} =
      {(1 - α) • a₀ + α • a₁} := by
    ext q
    simp [Prod.ext_iff]
  rw [hset, Set.image_singleton, csInf_singleton]
  simp

/-- Non-vacuity of `theorem_2`: with single-point technologies `Sᵗ = {(aᵗ, yᵗ)}`, nonnegative
requirements, and positive costs, every hypothesis of Theorem 2 holds, hence its conclusion. -/
theorem theorem_2_instance (a₀ a₁ p₀ p₁ : ι → ℝ) (y₀ y₁ : κ → ℝ) (ha₀ : ∀ i, 0 ≤ a₀ i)
    (ha₁ : ∀ i, 0 ≤ a₁ i) (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i)
    (hc₀ : 0 < ∑ i, a₀ i * p₀ i) (hc₁ : 0 < ∑ i, a₁ i * p₀ i) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ a₀ a₁ ≤ mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ≤ paasche p₀ p₁ a₀ a₁) ∨
        (paasche p₀ p₁ a₀ a₁ ≤ mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ∧
          mixturePriceIndex {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ p₁ α ≤ laspeyres p₀ p₁ a₀ a₁) := by
  have hcost : ∀ (S : Set ((ι → ℝ) × (κ → ℝ))) (a p : ι → ℝ) (y : κ → ℝ), S = {(a, y)} →
      inputCost S p y = ∑ i, a i * p i := by
    rintro S a p y rfl
    exact inputCost_eq_of_isMin rfl fun q' hq' => by
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hq'
      rw [hq'.1]
  have hS : ∀ (a : ι → ℝ) (y : κ → ℝ), (∀ i, 0 ≤ a i) →
      ∀ x ∈ ({(a, y)} : Set ((ι → ℝ) × (κ → ℝ))), ∀ i, 0 ≤ x.1 i := by
    rintro a y ha x hx i
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ha i
  have hcont : ∀ p : ι → ℝ,
      ContinuousOn (mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p) (Icc 0 1) := by
    intro p
    have : mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p =
        fun α => ∑ i, ((1 - α) * a₀ i + α * a₁ i) * p i :=
      funext fun α => mixtureCost_singleton a₀ a₁ p y₀ y₁ α
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  have hne : ∀ α ∈ Icc (0 : ℝ) 1, mixtureCost {(a₀, y₀)} {(a₁, y₁)} y₀ y₁ p₀ α ≠ 0 := by
    rintro α ⟨h0, h1⟩
    rw [mixtureCost_singleton]
    have hsplit : ∑ i, ((1 - α) * a₀ i + α * a₁ i) * p₀ i =
        (1 - α) * ∑ i, a₀ i * p₀ i + α * ∑ i, a₁ i * p₀ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    rcases eq_or_lt_of_le h1 with h1 | h1
    · rw [h1]; norm_num; exact hc₁.ne'
    · have : 0 < (1 - α) * ∑ i, a₀ i * p₀ i := mul_pos (by linarith) hc₀
      have : 0 ≤ α * ∑ i, a₁ i * p₀ i := mul_nonneg h0 hc₁.le
      linarith
  exact theorem_2 (hS a₀ y₀ ha₀) (hS a₁ y₁ ha₁) hp₀ hp₁ rfl rfl (hcost _ _ _ _ rfl)
    (hcost _ _ _ _ rfl) hc₀ (by rw [hcost _ _ _ _ rfl]; exact hc₁)
    (Finset.sum_nonneg fun i _ => mul_nonneg (ha₁ i) (hp₁ i)) (hcont p₀) (hcont p₁) hne

end Feenstra.IndexNumbers
