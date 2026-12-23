/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deardorff–Staiger: factor content of trade and factor prices (Feenstra, Ch. 4, p. 99)

Feenstra cites (4.1), `(w² − w¹)·(F² − F¹) ≥ 0`, from Deardorff and Staiger (1988). Here `wᵗ` are
a country's factor prices in two years and `Fᵗ` the factor content of its exports, with
endowments `V` fixed. We formalise the revealed-preference argument behind it. In the
"equivalent autarky" reading, the factor content of consumption `Cᵗ = V − Fᵗ` is the factor
bundle the economy demands at prices `wᵗ`: it maximises `Φ(C) − wᵗ·C` for a fixed objective `Φ`
(for example the Cobb–Douglas `Φ(C) = Σ βₖ ln Cₖ`, which gives Deardorff and Staiger's
Cobb–Douglas case). Adding the two revealed-preference inequalities gives (4.1).

* `equation_4_1`: (4.1) from the two maximisation conditions;
* `equation_4_1_cobbDouglas`: with `Φ = Σ βₖ ln Cₖ` and `wₖ = βₖ/Cₖ`, `C` is the maximiser on the
  positive orthant, so (4.1) holds for any two such equilibria (`equation_4_1_instance`);
* `equation_4_1_not_factorwise`: (4.1) is an inner-product inequality. It does not give the
  factor-by-factor reading on p. 99 ("more imports of factor `k`, a lower wage for `k`"). There is
  an example satisfying all hypotheses (a concave quadratic `Φ`) in which imports of factor 1 rise
  and its price rises too.
-/

namespace Feenstra.IntermediateInputs

/-- Feenstra, (4.1), p. 99 (Deardorff and Staiger 1988): if in each year `t = 1, 2` the factor
content of consumption `V − Fᵗ` maximises `Φ(C) − wᵗ·C` over the admissible bundles `S`
(endowments `V` fixed), then `(w² − w¹)·(F² − F¹) ≥ 0`. -/
theorem equation_4_1 {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    {V F1 F2 w1 w2 : Fin n → ℝ} (h1 : V - F1 ∈ S) (h2 : V - F2 ∈ S)
    (hmax1 : ∀ C ∈ S, Φ C - ∑ k, w1 k * C k ≤ Φ (V - F1) - ∑ k, w1 k * (V - F1) k)
    (hmax2 : ∀ C ∈ S, Φ C - ∑ k, w2 k * C k ≤ Φ (V - F2) - ∑ k, w2 k * (V - F2) k) :
    0 ≤ ∑ k, (w2 k - w1 k) * (F2 k - F1 k) := by
  have a := hmax1 (V - F2) h2
  have b := hmax2 (V - F1) h1
  have e : ∑ k, (w2 k - w1 k) * (F2 k - F1 k) =
      (∑ k, w1 k * (V - F2) k + ∑ k, w2 k * (V - F1) k) -
        (∑ k, w1 k * (V - F1) k + ∑ k, w2 k * (V - F2) k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
  rw [e]
  linarith

/-- Feenstra, p. 99, Deardorff and Staiger's Cobb–Douglas case: with `Φ(C) = Σₖ βₖ ln Cₖ`
(`βₖ ≥ 0`) and factor prices `wₖ = βₖ/Cₖ`, the bundle `C ≫ 0` maximises `Φ(C') − w·C'` over the
positive orthant (by `ln x ≤ x − 1`). -/
theorem equation_4_1_cobbDouglas {n : ℕ} {β C : Fin n → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hC : ∀ k, 0 < C k) :
    ∀ C' ∈ {D : Fin n → ℝ | ∀ k, 0 < D k},
      (∑ k, β k * Real.log (C' k)) - ∑ k, β k / C k * C' k ≤
        (∑ k, β k * Real.log (C k)) - ∑ k, β k / C k * C k := by
  intro C' hC'
  rw [sub_le_sub_iff, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hC k
  have hk' : 0 < C' k := hC' k
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk' hk)
  rw [Real.log_div hk'.ne' hk.ne'] at hlog
  have := mul_le_mul_of_nonneg_left hlog (hβ k)
  have e : β k * (C' k / C k - 1) = β k / C k * C' k - β k / C k * C k := by
    field_simp
  nlinarith

/-- Non-vacuity of `equation_4_1`: any two Cobb–Douglas equilibria (`wᵗₖ = βₖ/(V − Fᵗ)ₖ` with
`V − Fᵗ ≫ 0`) satisfy (4.1). -/
theorem equation_4_1_instance {n : ℕ} {β V F1 F2 : Fin n → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (h1 : ∀ k, 0 < (V - F1) k) (h2 : ∀ k, 0 < (V - F2) k) :
    0 ≤ ∑ k, (β k / (V - F2) k - β k / (V - F1) k) * (F2 k - F1 k) :=
  equation_4_1 (Φ := fun C => ∑ k, β k * Real.log (C k)) (S := {D | ∀ k, 0 < D k}) h1 h2
    (equation_4_1_cobbDouglas hβ h1) (equation_4_1_cobbDouglas hβ h2)

/-- Feenstra, p. 99: (4.1) does not imply the factor-by-factor reading. With the concave
quadratic `Φ(C) = 20(C₁ + C₂) − (C₁² + C₁C₂ + C₂²)`, `w = ∇Φ(V − F)`, `V = (10, 10)`,
`F¹ = (9, 6)`, `F² = (8, 9)`, `w¹ = (14, 11)` and `w² = (15, 16)`, all hypotheses of
`equation_4_1` hold (on all of `ℝ²`). The import content of factor 1 rises (`F²₁ < F¹₁`), and its
price rises too (`w¹₁ < w²₁`). -/
theorem equation_4_1_not_factorwise :
    ∃ (Φ : (Fin 2 → ℝ) → ℝ) (V F1 F2 w1 w2 : Fin 2 → ℝ),
      (∀ C, Φ C - ∑ k, w1 k * C k ≤ Φ (V - F1) - ∑ k, w1 k * (V - F1) k) ∧
      (∀ C, Φ C - ∑ k, w2 k * C k ≤ Φ (V - F2) - ∑ k, w2 k * (V - F2) k) ∧
      F2 0 < F1 0 ∧ w1 0 < w2 0 := by
  refine ⟨fun C => 20 * (C 0 + C 1) - (C 0 ^ 2 + C 0 * C 1 + C 1 ^ 2), ![10, 10], ![9, 6],
    ![8, 9], ![14, 11], ![15, 16], fun C => ?_, fun C => ?_, by norm_num, by norm_num⟩
  · simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (C 0 - 1 + (C 1 - 4)), sq_nonneg (C 0 - 1), sq_nonneg (C 1 - 4)]
  · simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (C 0 - 2 + (C 1 - 1)), sq_nonneg (C 0 - 2), sq_nonneg (C 1 - 1)]

end Feenstra.IntermediateInputs
