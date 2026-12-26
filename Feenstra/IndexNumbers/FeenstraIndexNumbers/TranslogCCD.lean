/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.Formulas
import FeenstraIndexNumbers.QuadraticIdentity

/-!
# The translog cost function and Theorem 3 (Caves–Christensen–Diewert 1982)

Feenstra, Appendix A, "Changing Technology", (A.14)–(A.16), p. 416.

* `TranslogParams`, `translogLogCost` (A.14), `translogCost`, `TranslogRestrictions` (A.15).
* `equation_A_15`: the restrictions make the translog cost linearly homogeneous in prices.
* `translogShare`: `sᵢ = ∂ln C/∂ln pᵢ`; `translogLogCost_eq_quadratic`, `translogShare_eq_grad`:
  in the log prices the translog is a quadratic and the shares are its gradient;
  `translogShare_hasDerivAt`: the shares are the log-price derivatives of `ln C` (Shephard).
* `translogShare_sum`, `translogShephard_shares`: under (A.15) the shares sum to one and the
  Shephard demands `qᵢ = C sᵢ / pᵢ` reproduce them (non-vacuity of the share hypotheses).
* `theorem_3_log`, `theorem_3`: **Theorem 3 (CCD 1982)**, (A.16),
  `[P⁰(p⁰, p¹, y⁰) P¹(p⁰, p¹, y¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)` with common `γ`.
* `theorem_3_sentence_printed_false`: the sentence before Theorem 3 pairs `P⁰` with `y¹`; that
  version is false.
-/

namespace Feenstra.IndexNumbers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Parameters of the translog cost function (A.14) for one period: `α₀`, `αᵢ`, `βₖ`, `γᵢⱼ`,
`δₖₗ`, `φᵢₖ`. -/
structure TranslogParams (ι κ : Type*) where
  α₀ : ℝ
  α : ι → ℝ
  β : κ → ℝ
  γ : ι → ι → ℝ
  δ : κ → κ → ℝ
  φ : ι → κ → ℝ

/-- Feenstra (A.14), p. 416: the translog log cost
`ln C(p, y) = α₀ + ∑ αᵢ ln pᵢ + ∑ βₖ ln yₖ + ½ ∑∑ γᵢⱼ ln pᵢ ln pⱼ + ½ ∑∑ δₖₗ ln yₖ ln yₗ
+ ∑∑ φᵢₖ ln pᵢ ln yₖ`. -/
noncomputable def translogLogCost (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) : ℝ :=
  θ.α₀ + ∑ i, θ.α i * Real.log (p i) + ∑ k, θ.β k * Real.log (y k) +
    (1 / 2) * ∑ i, ∑ j, θ.γ i j * Real.log (p i) * Real.log (p j) +
    (1 / 2) * ∑ k, ∑ l, θ.δ k l * Real.log (y k) * Real.log (y l) +
    ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (y k)

/-- The translog cost function `C(p, y) = exp(ln C(p, y))`. -/
noncomputable def translogCost (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) : ℝ :=
  Real.exp (translogLogCost θ p y)

/-- Feenstra (A.15), p. 416: `γᵢⱼ = γⱼᵢ`, `∑ αᵢ = 1`, `∑ᵢ γᵢⱼ = 0`, `∑ᵢ φᵢₖ = 0`. -/
def TranslogRestrictions (θ : TranslogParams ι κ) : Prop :=
  (∀ i j, θ.γ i j = θ.γ j i) ∧ ∑ i, θ.α i = 1 ∧ (∀ j, ∑ i, θ.γ i j = 0) ∧
    (∀ k, ∑ i, θ.φ i k = 0)

/-- The translog share `sᵢ(p, y) = αᵢ + ∑ⱼ γᵢⱼ ln pⱼ + ∑ₖ φᵢₖ ln yₖ = ∂ln C/∂ln pᵢ`. -/
noncomputable def translogShare (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  θ.α i + ∑ j, θ.γ i j * Real.log (p j) + ∑ k, θ.φ i k * Real.log (y k)

/-- The constant term of the translog as a quadratic in the log prices. -/
noncomputable def translogConst (θ : TranslogParams ι κ) (y : κ → ℝ) : ℝ :=
  θ.α₀ + ∑ k, θ.β k * Real.log (y k) +
    (1 / 2) * ∑ k, ∑ l, θ.δ k l * Real.log (y k) * Real.log (y l)

/-- The linear coefficients of the translog as a quadratic in the log prices. -/
noncomputable def translogLinear (θ : TranslogParams ι κ) (y : κ → ℝ) (i : ι) : ℝ :=
  θ.α i + ∑ k, θ.φ i k * Real.log (y k)

/-- In the log prices `z = ln p` the translog is the quadratic
`translogQuadratic (translogConst θ y) (translogLinear θ y) γ z`. -/
lemma translogLogCost_eq_quadratic (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) :
    translogLogCost θ p y = translogQuadratic (translogConst θ y) (translogLinear θ y) θ.γ
      (fun i => Real.log (p i)) := by
  unfold translogLogCost translogQuadratic translogConst translogLinear
  have h : ∑ i, (θ.α i + ∑ k, θ.φ i k * Real.log (y k)) * Real.log (p i) =
      ∑ i, θ.α i * Real.log (p i) + ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (y k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- The translog share is the gradient of the quadratic in the log prices. -/
lemma translogShare_eq_grad (θ : TranslogParams ι κ) (p : ι → ℝ) (y : κ → ℝ) (i : ι) :
    translogShare θ p y i =
      translogQuadraticGrad (translogLinear θ y) θ.γ (fun j => Real.log (p j)) i := by
  unfold translogShare translogQuadraticGrad translogLinear
  ring

/-- Feenstra, p. 416: the share `sᵢ` is the derivative of `ln C` with respect to `ln pᵢ`
(Shephard's lemma in logs): along any direction `e` in the log prices, the derivative of
`t ↦ ln C(exp(ln p + te), y)` at `0` is `∑ sᵢ eᵢ` (symmetric `γ`, positive `p`). -/
theorem translogShare_hasDerivAt (θ : TranslogParams ι κ) (hγ : ∀ i j, θ.γ i j = θ.γ j i)
    (p e : ι → ℝ) (y : κ → ℝ) :
    HasDerivAt (fun t : ℝ => translogLogCost θ (fun k => Real.exp (Real.log (p k) + t * e k)) y)
      (∑ i, translogShare θ p y i * e i) 0 := by
  have h := translogQuadratic_hasDerivAt_line (translogConst θ y) (translogLinear θ y) θ.γ hγ
    (fun i => Real.log (p i)) e
  have hfun : (fun t : ℝ => translogLogCost θ (fun k => Real.exp (Real.log (p k) + t * e k)) y) =
      fun t => translogQuadratic (translogConst θ y) (translogLinear θ y) θ.γ
        (fun k => Real.log (p k) + t * e k) := by
    funext t
    rw [translogLogCost_eq_quadratic]
    simp only [Real.log_exp]
  rw [hfun]
  simp only [translogShare_eq_grad]
  exact h

/-- Feenstra (A.15), p. 416: under the restrictions the translog cost is linearly homogeneous in
the input prices: `C(cp, y) = c C(p, y)` for `c > 0` and positive prices. -/
theorem equation_A_15 (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (y : κ → ℝ) {c : ℝ} (hc : 0 < c) :
    translogCost θ (fun i => c * p i) y = c * translogCost θ p y := by
  obtain ⟨hγ, hα, hγ0, hφ⟩ := hθ
  have hlog : ∀ i, Real.log (c * p i) = Real.log c + Real.log (p i) := fun i =>
    Real.log_mul hc.ne' (hp i).ne'
  have hγ0' : ∀ i, ∑ j, θ.γ i j = 0 := fun i => by
    rw [← hγ0 i]
    exact Finset.sum_congr rfl fun j _ => hγ i j
  have key : translogLogCost θ (fun i => c * p i) y = translogLogCost θ p y + Real.log c := by
    unfold translogLogCost
    simp only [hlog]
    have h1 : ∑ i, θ.α i * (Real.log c + Real.log (p i)) =
        Real.log c + ∑ i, θ.α i * Real.log (p i) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hα, one_mul]
    have h2 : ∑ i, ∑ j, θ.γ i j * (Real.log c + Real.log (p i)) *
        (Real.log c + Real.log (p j)) = ∑ i, ∑ j, θ.γ i j * Real.log (p i) * Real.log (p j) := by
      have e : ∀ i j, θ.γ i j * (Real.log c + Real.log (p i)) * (Real.log c + Real.log (p j)) =
          θ.γ i j * Real.log (p i) * Real.log (p j) +
            (Real.log c * (θ.γ i j * (Real.log c + Real.log (p i))) +
              Real.log (p j) * (θ.γ i j * Real.log c)) := fun i j => by ring
      simp only [e, Finset.sum_add_distrib]
      have z1 : ∑ i, ∑ j, Real.log c * (θ.γ i j * (Real.log c + Real.log (p i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, hγ0' i, zero_mul, mul_zero]
      have z2 : ∑ i, ∑ j, Real.log (p j) * (θ.γ i j * Real.log c) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, hγ0 j, zero_mul, mul_zero]
      rw [z1, z2]
      ring
    have h3 : ∑ i, ∑ k, θ.φ i k * (Real.log c + Real.log (p i)) * Real.log (y k) =
        ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (y k) := by
      have e : ∀ i k, θ.φ i k * (Real.log c + Real.log (p i)) * Real.log (y k) =
          θ.φ i k * Real.log (p i) * Real.log (y k) +
            Real.log c * Real.log (y k) * θ.φ i k := fun i k => by ring
      simp only [e, Finset.sum_add_distrib]
      have z : ∑ i, ∑ k, Real.log c * Real.log (y k) * θ.φ i k = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.mul_sum, hφ k, mul_zero]
      rw [z, add_zero]
    rw [h1, h2, h3]
    ring
  unfold translogCost
  rw [key, Real.exp_add, Real.exp_log hc]
  ring

omit [Fintype κ] in
/-- Non-vacuity of (A.15): Cobb–Douglas parameters (`γ = 0`, `φ = 0`, `∑ αᵢ = 1`) satisfy the
restrictions. -/
theorem translogRestrictions_cobbDouglas (θ : TranslogParams ι κ) (hα : ∑ i, θ.α i = 1)
    (hγ : θ.γ = 0) (hφ : θ.φ = 0) : TranslogRestrictions θ := by
  refine ⟨fun i j => by simp [hγ], hα, fun j => by simp [hγ], fun k => by simp [hφ]⟩

/-- Under (A.15) the translog shares sum to one. -/
lemma translogShare_sum (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ) (p : ι → ℝ)
    (y : κ → ℝ) : ∑ i, translogShare θ p y i = 1 := by
  obtain ⟨-, hα, hγ0, hφ⟩ := hθ
  unfold translogShare
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hα, Finset.sum_comm,
    Finset.sum_comm (f := fun i k => θ.φ i k * Real.log (y k))]
  simp only [← Finset.sum_mul, hγ0, hφ, zero_mul, Finset.sum_const_zero, add_zero]

/-- Non-vacuity of the share hypotheses of Theorem 3: under (A.15), the Shephard demands
`qᵢ = C(p, y) sᵢ(p, y)/pᵢ` have observed expenditure shares equal to the translog shares. -/
theorem translogShephard_shares (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (y : κ → ℝ) (i : ι) :
    expenditureShare p (fun j => translogCost θ p y * translogShare θ p y j / p j) i =
      translogShare θ p y i := by
  unfold expenditureShare
  have hC : 0 < translogCost θ p y := Real.exp_pos _
  have e : ∀ j, p j * (translogCost θ p y * translogShare θ p y j / p j) =
      translogCost θ p y * translogShare θ p y j := fun j => by
    field_simp [(hp j).ne']
  simp only [e]
  rw [← Finset.mul_sum, translogShare_sum θ hθ p y, mul_one]
  field_simp

/-- The theoretical index of a translog cost is the exponential of the change in log cost. -/
lemma translogCost_ratio (θ : TranslogParams ι κ) (p₀ p₁ : ι → ℝ) (y : κ → ℝ) :
    translogCost θ p₁ y / translogCost θ p₀ y =
      Real.exp (translogLogCost θ p₁ y - translogLogCost θ p₀ y) := by
  unfold translogCost
  rw [Real.exp_sub]

/-- **Theorem 3 (Caves–Christensen–Diewert 1982)** in logs, Feenstra (A.16), p. 416: with a
common symmetric `γ` in the two periods and observed shares equal to the translog shares
(Shephard's lemma at the observed data), `½ [ln P⁰(p⁰, p¹, y⁰) + ln P¹(p⁰, p¹, y¹)]` equals the
log Törnqvist index. -/
theorem theorem_3_log {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) :
    (1 / 2) * ((translogLogCost θ₀ p₁ y₀ - translogLogCost θ₀ p₀ y₀) +
      (translogLogCost θ₁ p₁ y₁ - translogLogCost θ₁ p₀ y₁)) =
        Real.log (tornqvist p₀ p₁ q₀ q₁) := by
  rw [equation_A_4_prime p₀ p₁ q₀ q₁ hp₀ hp₁]
  simp only [translogLogCost_eq_quadratic, hcommon]
  rw [translog_quadratic_identity _ _ _ hγ, translog_quadratic_identity _ _ _ hγ]
  simp only [hs₀, hs₁, translogShare_eq_grad, hcommon]
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap := translogQuadratic_grad_swap (translogLinear θ₀ y₀) (translogLinear θ₁ y₁) θ₀.γ
    (fun j => Real.log (p₀ j)) (fun j => Real.log (p₁ j)) i
  rw [Real.log_div (hp₁ i).ne' (hp₀ i).ne']
  linear_combination (1 / 2 : ℝ) * (1 / 2) * (Real.log (p₁ i) - Real.log (p₀ i)) * hswap

/-- **Theorem 3 (Caves–Christensen–Diewert 1982)**, Feenstra (A.16), p. 416: with a common
symmetric `γ` and observed shares equal to the translog shares,
`[P⁰(p⁰, p¹, y⁰) P¹(p⁰, p¹, y¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)`. Neither constant returns nor
constant technology is needed. -/
theorem theorem_3 {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) :
    Real.sqrt (translogCost θ₀ p₁ y₀ / translogCost θ₀ p₀ y₀ *
      (translogCost θ₁ p₁ y₁ / translogCost θ₁ p₀ y₁)) = tornqvist p₀ p₁ q₀ q₁ := by
  have hlog := theorem_3_log hγ hcommon hp₀ hp₁ hs₀ hs₁
  rw [translogCost_ratio, translogCost_ratio, ← Real.exp_add]
  set a := translogLogCost θ₀ p₁ y₀ - translogLogCost θ₀ p₀ y₀ +
    (translogLogCost θ₁ p₁ y₁ - translogLogCost θ₁ p₀ y₁)
  rw [show a = (1 / 2) * a + (1 / 2) * a by ring, Real.exp_add, hlog,
    Real.exp_log (tornqvist_pos _ _ _ _ hp₀ hp₁)]
  exact Real.sqrt_mul_self (tornqvist_pos _ _ _ _ hp₀ hp₁).le

/-- Translog parameters for the counterexample: two inputs, one output, `α = (1/2, 1/2)`,
`γ = 0`, `φ = (1/4, −1/4)`, other parameters zero. -/
noncomputable def translogMisprintParams : TranslogParams (Fin 2) (Fin 1) where
  α₀ := 0
  α := ![1 / 2, 1 / 2]
  β := 0
  γ := 0
  δ := 0
  φ := fun i _ => ![1 / 4, -1 / 4] i

/-- Feenstra, p. 416, the sentence before Theorem 3, misprint: it pairs `P⁰` with the
period-1 outputs, `[P⁰(p⁰, p¹, y¹) P¹(p⁰, p¹, y¹)]^{1/2} = P_T`. That is false: with
`translogMisprintParams` in both periods, `p⁰ = (1, 1)`, `p¹ = (e, 1)`, `y⁰ = 1`, `y¹ = e`,
`q⁰ = (1/2, 1/2)`, `q¹ = (3/(4e), 1/4)` (shares equal to the translog shares), the left side is
`e^{3/4}` while `P_T = e^{5/8}`. Theorem 3 itself (`theorem_3`) uses `P⁰(p⁰, p¹, y⁰)`. -/
theorem theorem_3_sentence_printed_false :
    ¬ ∀ (θ₀ θ₁ : TranslogParams (Fin 2) (Fin 1)), (∀ i j, θ₀.γ i j = θ₀.γ j i) →
      θ₁.γ = θ₀.γ → ∀ (p₀ p₁ q₀ q₁ : Fin 2 → ℝ) (y₀ y₁ : Fin 1 → ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) →
      (∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ y₀ i) →
      (∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ y₁ i) →
      Real.sqrt (translogCost θ₀ p₁ y₁ / translogCost θ₀ p₀ y₁ *
        (translogCost θ₁ p₁ y₁ / translogCost θ₁ p₀ y₁)) = tornqvist p₀ p₁ q₀ q₁ := by
  intro h
  set θ := translogMisprintParams
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hγ : ∀ i j, θ.γ i j = θ.γ j i := fun _ _ => rfl
  have hp₀ : ∀ i, (0 : ℝ) < ![1, 1] i := by
    intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) < ![Real.exp 1, 1] i := by
    intro i; fin_cases i
    · exact he
    · norm_num
  have hs₀ : ∀ i, expenditureShare ![1, 1] ![1 / 2, 1 / 2] i = translogShare θ ![1, 1] ![1] i := by
    intro i; fin_cases i <;>
      norm_num [θ, translogMisprintParams, expenditureShare, translogShare, Fin.sum_univ_two]
  have hs₁ : ∀ i, expenditureShare ![Real.exp 1, 1] ![3 / (4 * Real.exp 1), 1 / 4] i =
      translogShare θ ![Real.exp 1, 1] ![Real.exp 1] i := by
    intro i; fin_cases i <;>
      · simp [θ, translogMisprintParams, expenditureShare, translogShare, Fin.sum_univ_two]
        field_simp
        norm_num
  have hT := theorem_3 hγ rfl hp₀ hp₁ hs₀ hs₁
  have hbad := h θ θ hγ rfl _ _ _ _ _ _ hp₀ hp₁ hs₀ hs₁
  rw [← hT, translogCost_ratio, translogCost_ratio] at hbad
  have L₀ : translogLogCost θ ![1, 1] ![Real.exp 1] = 0 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
  have L₁ : translogLogCost θ ![Real.exp 1, 1] ![Real.exp 1] = 3 / 4 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
    norm_num
  have L₂ : translogLogCost θ ![1, 1] ![1] = 0 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
  have L₃ : translogLogCost θ ![Real.exp 1, 1] ![1] = 1 / 2 := by
    simp [θ, translogMisprintParams, translogLogCost, Fin.sum_univ_two]
  rw [L₀, L₁, L₂, L₃, Real.sqrt_inj (by positivity) (by positivity)] at hbad
  have := mul_right_cancel₀ (Real.exp_pos _).ne' hbad
  rw [Real.exp_eq_exp] at this
  norm_num at this

end Feenstra.IndexNumbers
