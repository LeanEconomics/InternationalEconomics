/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.TranslogCCD

/-!
# Cost decompositions and total factor productivity

Feenstra, Appendix A, (A.17)–(A.21), pp. 417–418. `C₀`, `C₁` are the two periods' cost
functions (any positive functions of prices and outputs).

* `equation_A_17`, `equation_A_18`: the two telescoping decompositions of `C⁰(p⁰, y⁰)/C¹(p¹, y¹)`
  into price, output and technology ratios.
* `tfp` (A.19): total factor productivity, the geometric mean of the two technology ratios.
* `equation_A_20`: `C⁰(p⁰, y⁰)/C¹(p¹, y¹) = P_T⁻¹ · TFP · [output term]^{1/2}` when
  `P_T = [P⁰ P¹]^{1/2}` (Theorem 3); `equation_A_20_translog`: the translog case, with the
  observed Törnqvist index.
* `equation_A_21`: one output, constant returns: `ln TFP = ln P_T − ln[c¹(p¹)/c⁰(p⁰)]`;
  `equation_A_21_competition`: with unit cost equal to output price, the dual Törnqvist TFP.
* `translogCost_crs`, `equation_A_21_translog`: the translog with constant returns in its single
  output (`β = 1`, `δ = 0`, `φ = 0`) and the observed Törnqvist index.
-/

namespace Feenstra.IndexNumbers

variable {ι Y : Type*}

/-- Feenstra (A.17), p. 417: `C⁰(p⁰,y⁰)/C¹(p¹,y¹)` = prices × outputs × technology, evaluated
with period-0 technology first. -/
theorem equation_A_17 (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y)
    (h₁ : C₀ p₁ y₀ ≠ 0) (h₂ : C₀ p₁ y₁ ≠ 0) (h₃ : C₁ p₁ y₁ ≠ 0) :
    C₀ p₀ y₀ / C₁ p₁ y₁ =
      C₀ p₀ y₀ / C₀ p₁ y₀ * (C₀ p₁ y₀ / C₀ p₁ y₁) * (C₀ p₁ y₁ / C₁ p₁ y₁) := by
  field_simp

/-- Feenstra (A.18), p. 417: the same decomposition with period-1 technology first. -/
theorem equation_A_18 (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y)
    (h₁ : C₁ p₁ y₁ ≠ 0) (h₂ : C₁ p₀ y₁ ≠ 0) (h₃ : C₁ p₀ y₀ ≠ 0) :
    C₀ p₀ y₀ / C₁ p₁ y₁ =
      C₁ p₀ y₁ / C₁ p₁ y₁ * (C₁ p₀ y₀ / C₁ p₀ y₁) * (C₀ p₀ y₀ / C₁ p₀ y₀) := by
  field_simp

/-- Feenstra (A.19), p. 417: total factor productivity, the geometric mean of the technology
ratios of (A.17) and (A.18), `[C⁰(p¹,y¹)/C¹(p¹,y¹) · C⁰(p⁰,y⁰)/C¹(p⁰,y⁰)]^{1/2}`. -/
noncomputable def tfp (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y) : ℝ :=
  Real.sqrt (C₀ p₁ y₁ / C₁ p₁ y₁ * (C₀ p₀ y₀ / C₁ p₀ y₀))

/-- Feenstra (A.20), p. 417: if the price index `P_T` is the geometric mean
`[C⁰(p¹,y⁰)/C⁰(p⁰,y⁰) · C¹(p¹,y¹)/C¹(p⁰,y¹)]^{1/2}` (Theorem 3), then
`C⁰(p⁰,y⁰)/C¹(p¹,y¹) = P_T⁻¹ · TFP · [C⁰(p¹,y⁰)/C⁰(p¹,y¹) · C¹(p⁰,y⁰)/C¹(p⁰,y¹)]^{1/2}`
(costs positive). -/
theorem equation_A_20 (C₀ C₁ : (ι → ℝ) → Y → ℝ) (p₀ p₁ : ι → ℝ) (y₀ y₁ : Y) {PT : ℝ}
    (hC₀₀ : 0 < C₀ p₀ y₀) (hC₀₁ : 0 < C₀ p₁ y₀) (hC₀₂ : 0 < C₀ p₁ y₁)
    (hC₁₀ : 0 < C₁ p₀ y₀) (hC₁₁ : 0 < C₁ p₀ y₁) (hC₁₂ : 0 < C₁ p₁ y₁)
    (hT : PT = Real.sqrt (C₀ p₁ y₀ / C₀ p₀ y₀ * (C₁ p₁ y₁ / C₁ p₀ y₁))) :
    C₀ p₀ y₀ / C₁ p₁ y₁ =
      PT⁻¹ * tfp C₀ C₁ p₀ p₁ y₀ y₁ *
        Real.sqrt (C₀ p₁ y₀ / C₀ p₁ y₁ * (C₁ p₀ y₀ / C₁ p₀ y₁)) := by
  unfold tfp
  rw [hT, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (by positivity)),
    ← Real.sqrt_mul (by positivity)]
  rw [show (C₀ p₁ y₀ / C₀ p₀ y₀ * (C₁ p₁ y₁ / C₁ p₀ y₁))⁻¹ *
      (C₀ p₁ y₁ / C₁ p₁ y₁ * (C₀ p₀ y₀ / C₁ p₀ y₀)) *
      (C₀ p₁ y₀ / C₀ p₁ y₁ * (C₁ p₀ y₀ / C₁ p₀ y₁)) =
      (C₀ p₀ y₀ / C₁ p₁ y₁) * (C₀ p₀ y₀ / C₁ p₁ y₁) by field_simp]
  exact (Real.sqrt_mul_self (by positivity)).symm

/-- Feenstra (A.21), p. 418: with a single output and constant returns, `Cᵗ(p, y) = y cᵗ(p)`,
and `P_T = [P⁰(p⁰,p¹,y⁰) P¹(p⁰,p¹,y¹)]^{1/2}` (Theorem 3),
`ln TFP = ln P_T − ln[c¹(p¹)/c⁰(p⁰)]`. -/
theorem equation_A_21 (c₀ c₁ : (ι → ℝ) → ℝ) (p₀ p₁ : ι → ℝ) {y₀ y₁ PT : ℝ} (hy₀ : 0 < y₀)
    (hy₁ : 0 < y₁) (hc₀₀ : 0 < c₀ p₀) (hc₀₁ : 0 < c₀ p₁) (hc₁₀ : 0 < c₁ p₀)
    (hc₁₁ : 0 < c₁ p₁)
    (hT : PT = Real.sqrt ((y₀ * c₀ p₁) / (y₀ * c₀ p₀) * ((y₁ * c₁ p₁) / (y₁ * c₁ p₀)))) :
    Real.log (tfp (fun p y => y * c₀ p) (fun p y => y * c₁ p) p₀ p₁ y₀ y₁) =
      Real.log PT - Real.log (c₁ p₁ / c₀ p₀) := by
  have hPT : 0 < PT := by
    rw [hT]
    exact Real.sqrt_pos.mpr (by positivity)
  have key : tfp (fun p y => y * c₀ p) (fun p y => y * c₁ p) p₀ p₁ y₀ y₁ =
      PT / (c₁ p₁ / c₀ p₀) := by
    simp only [tfp]
    rw [hT, show c₁ p₁ / c₀ p₀ = Real.sqrt ((c₁ p₁ / c₀ p₀) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_div' _ (by positivity)]
    congr 1
    field_simp
  rw [key, Real.log_div hPT.ne' (by positivity)]

/-- Feenstra, p. 418: with perfect competition unit cost equals the output price,
`cᵗ(pᵗ) = πᵗ`, and (A.21) becomes the dual Törnqvist productivity measure
`ln TFP = ln P_T − ln(π¹/π⁰)`. -/
theorem equation_A_21_competition (c₀ c₁ : (ι → ℝ) → ℝ) (p₀ p₁ : ι → ℝ) {y₀ y₁ PT π₀ π₁ : ℝ}
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hc₀₀ : 0 < c₀ p₀) (hc₀₁ : 0 < c₀ p₁) (hc₁₀ : 0 < c₁ p₀)
    (hc₁₁ : 0 < c₁ p₁)
    (hT : PT = Real.sqrt ((y₀ * c₀ p₁) / (y₀ * c₀ p₀) * ((y₁ * c₁ p₁) / (y₁ * c₁ p₀))))
    (hπ₀ : c₀ p₀ = π₀) (hπ₁ : c₁ p₁ = π₁) :
    Real.log (tfp (fun p y => y * c₀ p) (fun p y => y * c₁ p) p₀ p₁ y₀ y₁) =
      Real.log PT - Real.log (π₁ / π₀) := by
  rw [equation_A_21 c₀ c₁ p₀ p₁ hy₀ hy₁ hc₀₀ hc₀₁ hc₁₀ hc₁₁ hT, hπ₀, hπ₁]

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- Feenstra (A.20), p. 417, for translog costs with a common symmetric `γ` (Theorem 3): the
total change in costs is the inverse of the observed Törnqvist index, times TFP, times the
output term. -/
theorem equation_A_20_translog {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) :
    translogCost θ₀ p₀ y₀ / translogCost θ₁ p₁ y₁ =
      (tornqvist p₀ p₁ q₀ q₁)⁻¹ * tfp (translogCost θ₀) (translogCost θ₁) p₀ p₁ y₀ y₁ *
        Real.sqrt (translogCost θ₀ p₁ y₀ / translogCost θ₀ p₁ y₁ *
          (translogCost θ₁ p₀ y₀ / translogCost θ₁ p₀ y₁)) :=
  equation_A_20 _ _ p₀ p₁ y₀ y₁ (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (theorem_3 hγ hcommon hp₀ hp₁ hs₀ hs₁).symm

/-- The translog with one output and `β = 1`, `δ = 0`, `φ = 0` has constant returns:
`C(p, y) = y C(p, 1)` for `y > 0`. -/
lemma translogCost_crs (θ : TranslogParams ι (Fin 1)) (hβ : θ.β 0 = 1) (hδ : θ.δ = 0)
    (hφ : θ.φ = 0) (p : ι → ℝ) {y : ℝ} (hy : 0 < y) :
    translogCost θ p (fun _ => y) = y * translogCost θ p (fun _ => 1) := by
  unfold translogCost translogLogCost
  simp only [hβ, hδ, hφ, Fin.sum_univ_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero, Real.log_one, one_mul]
  conv_rhs => rw [← Real.exp_log hy]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Feenstra (A.21), p. 418, for the translog: with one output, constant returns
(`β = 1`, `δ = 0`, `φ = 0`), a common symmetric `γ` and observed shares equal to the translog
shares, `ln TFP = ln P_T(p⁰, p¹, q⁰, q¹) − ln[c¹(p¹)/c⁰(p⁰)]` with the observed Törnqvist index
and `cᵗ(p) = Cᵗ(p, 1)`. -/
theorem equation_A_21_translog {θ₀ θ₁ : TranslogParams ι (Fin 1)}
    (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i) (hcommon : θ₁.γ = θ₀.γ)
    (hβ₀ : θ₀.β 0 = 1) (hδ₀ : θ₀.δ = 0) (hφ₀ : θ₀.φ = 0)
    (hβ₁ : θ₁.β 0 = 1) (hδ₁ : θ₁.δ = 0) (hφ₁ : θ₁.φ = 0)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ (fun _ => y₀) i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ (fun _ => y₁) i) :
    Real.log (tfp (fun p y => translogCost θ₀ p (fun _ => y))
        (fun p y => translogCost θ₁ p (fun _ => y)) p₀ p₁ y₀ y₁) =
      Real.log (tornqvist p₀ p₁ q₀ q₁) -
        Real.log (translogCost θ₁ p₁ (fun _ => 1) / translogCost θ₀ p₀ (fun _ => 1)) := by
  have h3 := theorem_3 hγ hcommon hp₀ hp₁ hs₀ hs₁
  have hC₀ : ∀ p y, 0 < y → translogCost θ₀ p (fun _ => y) =
      y * translogCost θ₀ p (fun _ => 1) := fun p y hy => translogCost_crs θ₀ hβ₀ hδ₀ hφ₀ p hy
  have hC₁ : ∀ p y, 0 < y → translogCost θ₁ p (fun _ => y) =
      y * translogCost θ₁ p (fun _ => 1) := fun p y hy => translogCost_crs θ₁ hβ₁ hδ₁ hφ₁ p hy
  have htfp : tfp (fun p y => translogCost θ₀ p (fun _ => y))
      (fun p y => translogCost θ₁ p (fun _ => y)) p₀ p₁ y₀ y₁ =
      tfp (fun p y => y * translogCost θ₀ p (fun _ => 1))
        (fun p y => y * translogCost θ₁ p (fun _ => 1)) p₀ p₁ y₀ y₁ := by
    simp only [tfp]
    rw [hC₀ p₁ y₁ hy₁, hC₁ p₁ y₁ hy₁, hC₀ p₀ y₀ hy₀, hC₁ p₀ y₀ hy₀]
  rw [htfp]
  refine equation_A_21 _ _ p₀ p₁ hy₀ hy₁ (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) ?_
  rw [← h3, hC₀ p₁ y₀ hy₀, hC₀ p₀ y₀ hy₀, hC₁ p₁ y₁ hy₁, hC₁ p₀ y₁ hy₁]

end Feenstra.IndexNumbers
