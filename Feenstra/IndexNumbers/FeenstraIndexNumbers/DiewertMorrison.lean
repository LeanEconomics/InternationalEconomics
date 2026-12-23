/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.TranslogGDP

/-!
# Productivity and Theorem 5 (Diewert–Morrison 1986); the GDP decomposition

Feenstra, Appendix A, "Terms of Trade and Productivity", (A.33)–(A.39), pp. 426–428.

* `productivityIndex` (A.33): `R(p, v) = G¹(p, v)/G⁰(p, v)`; `R_L = R(p⁰, v⁰)`, `R_P = R(p¹, v¹)`.
* `factorQuantityTornqvist`, `equation_A_35`: the Törnqvist quantity index of endowments
  (A.35), with the sum over the `M` factors (printed with upper limit `N`).
* `diewertMorrisonFactorShare`: `∂ln G/∂ln vₖ`; `diewertMorrisonFactorShare_hasDerivAt`;
  `diewertMorrisonFactorShare_sum`: under (A.29) the factor shares sum to one;
  `diewertMorrison_factorIncome`: with competitive factor prices `wₖvₖ = G ∂ln G/∂ln vₖ`,
  `w·v = p·q` (p. 426).
* `diewertMorrisonJointMatrix`, `diewertMorrisonLogVars`, `translogLogCost_eq_joint`: the
  translog is a quadratic in the joint log variables `(ln p, ln v)`;
  `diewertMorrison_quadratic_identity`: Diewert's identity for two quadratics with a common
  second-order matrix.
* `theorem_5_log`, `theorem_5`: **Theorem 5 (Diewert–Morrison 1986)**, (A.34),
  `(R_L R_P)^{1/2} = (p¹·q¹/p⁰·q⁰) / [P_T(p⁰, p¹, q⁰, q¹) Q_T(w⁰, w¹, v⁰, v¹)]`, with the two
  hypotheses the book leaves out: common second-order terms `γ, δ, φ`, and factor prices
  `wᵗ = ∇_v Gᵗ`; `theorem_5_instance`.
* `theorem_5_printed_false`: without common second-order terms (A.34) fails;
  `theorem_5_without_factorPrices_false`: without `wᵗ = ∇_v Gᵗ` it fails.
* `gdpShareTornqvist`, `tornqvist_sum_split`, `equation_A_36`: the split of the Törnqvist GDP
  price index into domestic, export and import blocks with shares relative to total GDP.
* `equation_A_37`, `equation_A_38`, `equation_A_39`: the decomposition of nominal GDP growth,
  Kohli's real-welfare measure and real GDP growth; `equation_A_37_of_theorem_5`.
-/

namespace Feenstra.IndexNumbers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feenstra (A.33), p. 426: the theoretical productivity index `R(p, v) = G¹(p, v)/G⁰(p, v)`.
The Laspeyres index is `R_L = R(p⁰, v⁰)` and the Paasche index `R_P = R(p¹, v¹)` (the book
prints `R_P = G¹(p¹, v¹)/G¹(p¹, v¹)`, a misprint for `G¹(p¹, v¹)/G⁰(p¹, v¹)`). -/
noncomputable def productivityIndex (G₀ G₁ : (ι → ℝ) → (κ → ℝ) → ℝ) (p : ι → ℝ) (v : κ → ℝ) :
    ℝ :=
  G₁ p v / G₀ p v

/-- Feenstra (A.35), p. 426: the Törnqvist quantity index of factor endowments
`Q_T(w⁰, w¹, v⁰, v¹)`, the Törnqvist formula with the roles of prices and quantities swapped. -/
noncomputable def factorQuantityTornqvist (w₀ w₁ v₀ v₁ : κ → ℝ) : ℝ :=
  tornqvist v₀ v₁ w₀ w₁

/-- Feenstra (A.35), p. 426: `ln Q_T = ∑ₖ ½ (wₖ⁰vₖ⁰/w⁰·v⁰ + wₖ¹vₖ¹/w¹·v¹) ln(vₖ¹/vₖ⁰)`, the sum
running over the `M` factors (the book prints the upper limit as `N`). -/
theorem equation_A_35 (w₀ w₁ : κ → ℝ) {v₀ v₁ : κ → ℝ} (hv₀ : ∀ k, 0 < v₀ k)
    (hv₁ : ∀ k, 0 < v₁ k) :
    Real.log (factorQuantityTornqvist w₀ w₁ v₀ v₁) =
      ∑ k, (1 / 2) * (w₀ k * v₀ k / ∑ l, w₀ l * v₀ l + w₁ k * v₁ k / ∑ l, w₁ l * v₁ l) *
        Real.log (v₁ k / v₀ k) := by
  unfold factorQuantityTornqvist
  rw [equation_A_4_prime _ _ _ _ hv₀ hv₁]
  have e : ∀ a b : κ → ℝ, ∑ l, a l * b l = ∑ l, b l * a l := fun a b =>
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold expenditureShare
  rw [e v₀ w₀, e v₁ w₁, mul_comm (v₀ k), mul_comm (v₁ k)]

/-- The factor share `σₖ(p, v) = βₖ + ∑ₗ δₖₗ ln vₗ + ∑ᵢ φᵢₖ ln pᵢ = ∂ln G/∂ln vₖ` of the translog
GDP function (A.27). -/
noncomputable def diewertMorrisonFactorShare (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ)
    (k : κ) : ℝ :=
  θ.β k + ∑ l, θ.δ k l * Real.log (v l) + ∑ i, θ.φ i k * Real.log (p i)

/-- The factor share is the translog share of the swapped parameters. -/
lemma diewertMorrisonFactorShare_eq_swap (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ)
    (k : κ) : diewertMorrisonFactorShare θ p v k = translogShare (translogGDPSwap θ) v p k :=
  rfl

/-- The factor share is the log-endowment derivative of `ln G`: along any direction `e` in the
log endowments, the derivative of `t ↦ ln G(p, exp(ln v + te))` at `0` is `∑ σₖ eₖ` (symmetric
`δ`). So `wₖvₖ = G σₖ` says `wₖ = ∂G/∂vₖ`. -/
theorem diewertMorrisonFactorShare_hasDerivAt (θ : TranslogParams ι κ)
    (hδ : ∀ k l, θ.δ k l = θ.δ l k) (p : ι → ℝ) (v e : κ → ℝ) :
    HasDerivAt (fun t : ℝ => translogLogCost θ p (fun k => Real.exp (Real.log (v k) + t * e k)))
      (∑ k, diewertMorrisonFactorShare θ p v k * e k) 0 := by
  have hfun : (fun t : ℝ =>
      translogLogCost θ p (fun k => Real.exp (Real.log (v k) + t * e k))) =
      fun t => translogLogCost (translogGDPSwap θ)
        (fun k => Real.exp (Real.log (v k) + t * e k)) p :=
    funext fun t => translogLogCost_swap θ p _
  rw [hfun]
  exact translogShare_hasDerivAt (translogGDPSwap θ) hδ v e p

/-- Under (A.29) the factor shares sum to one. -/
lemma diewertMorrisonFactorShare_sum (θ : TranslogParams ι κ)
    (hθ : TranslogGDPEndowmentRestrictions θ) (p : ι → ℝ) (v : κ → ℝ) :
    ∑ k, diewertMorrisonFactorShare θ p v k = 1 :=
  translogShare_sum (translogGDPSwap θ) ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2⟩ v p

/-- Feenstra, p. 426: with (A.29) and competitive factor prices `wₖvₖ = G(p, v) σₖ(p, v)`
(`w = ∇_v G`), factor income equals GDP: `w·v = p·q`. -/
theorem diewertMorrison_factorIncome {θ : TranslogParams ι κ}
    (hθ : TranslogGDPEndowmentRestrictions θ) {p q : ι → ℝ} {v w : κ → ℝ}
    (hw : ∀ k, w k * v k = translogGDP θ p v * diewertMorrisonFactorShare θ p v k)
    (hA24 : translogGDP θ p v = ∑ i, q i * p i) :
    ∑ k, w k * v k = ∑ i, q i * p i := by
  simp only [hw]
  rw [← Finset.mul_sum, diewertMorrisonFactorShare_sum θ hθ, mul_one, hA24]

/-- With (A.29) and competitive factor prices, the observed factor shares `wₖvₖ/w·v` are the
translog factor shares. -/
lemma diewertMorrison_factorShare_obs {θ : TranslogParams ι κ}
    (hθ : TranslogGDPEndowmentRestrictions θ) {p : ι → ℝ} {v w : κ → ℝ}
    (hw : ∀ k, w k * v k = translogGDP θ p v * diewertMorrisonFactorShare θ p v k) (k : κ) :
    expenditureShare v w k = diewertMorrisonFactorShare θ p v k := by
  have hG : 0 < translogGDP θ p v := Real.exp_pos _
  have hsum : ∑ l, v l * w l = translogGDP θ p v := by
    have : ∑ l, v l * w l = ∑ l, w l * v l := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [this]
    simp only [hw]
    rw [← Finset.mul_sum, diewertMorrisonFactorShare_sum θ hθ, mul_one]
  unfold expenditureShare
  rw [hsum, mul_comm, hw k]
  field_simp

/-- The second-order matrix of the translog in the joint log variables `(ln p, ln v)`:
`γ` on prices, `δ` on endowments, `φ` across. -/
def diewertMorrisonJointMatrix (θ : TranslogParams ι κ) : ι ⊕ κ → ι ⊕ κ → ℝ :=
  Sum.elim (fun i => Sum.elim (θ.γ i) (θ.φ i)) (fun k => Sum.elim (fun i => θ.φ i k) (θ.δ k))

/-- The joint log variables `(ln p, ln v)`. -/
noncomputable def diewertMorrisonLogVars (p : ι → ℝ) (v : κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim (fun i => Real.log (p i)) (fun k => Real.log (v k))

omit [Fintype ι] [Fintype κ] in
/-- The joint matrix is symmetric when `γ` and `δ` are. -/
lemma diewertMorrisonJointMatrix_symm {θ : TranslogParams ι κ} (hγ : ∀ i j, θ.γ i j = θ.γ j i)
    (hδ : ∀ k l, θ.δ k l = θ.δ l k) (a b : ι ⊕ κ) :
    diewertMorrisonJointMatrix θ a b = diewertMorrisonJointMatrix θ b a := by
  rcases a with i | k <;> rcases b with j | l
  · exact hγ i j
  · rfl
  · rfl
  · exact hδ k l

/-- The translog (A.27) is the quadratic in the joint log variables with linear terms `(α, β)`
and the joint second-order matrix. -/
lemma translogLogCost_eq_joint (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) :
    translogLogCost θ p v = translogQuadratic θ.α₀ (Sum.elim θ.α θ.β)
      (diewertMorrisonJointMatrix θ) (diewertMorrisonLogVars p v) := by
  unfold translogLogCost translogQuadratic
  simp only [Fintype.sum_sum_type, diewertMorrisonJointMatrix, diewertMorrisonLogVars,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i => θ.φ i k * Real.log (v k) * Real.log (p i))]
  have h : ∑ i, ∑ k, θ.φ i k * Real.log (v k) * Real.log (p i) =
      ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (v k) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- The price components of the joint gradient are the translog output shares. -/
lemma diewertMorrison_grad_inl (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) (i : ι) :
    translogQuadraticGrad (Sum.elim θ.α θ.β) (diewertMorrisonJointMatrix θ)
      (diewertMorrisonLogVars p v) (Sum.inl i) = translogShare θ p v i := by
  simp only [translogQuadraticGrad, Fintype.sum_sum_type, diewertMorrisonJointMatrix,
    diewertMorrisonLogVars, Sum.elim_inl, Sum.elim_inr, translogShare]
  ring

/-- The endowment components of the joint gradient are the factor shares. -/
lemma diewertMorrison_grad_inr (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) (k : κ) :
    translogQuadraticGrad (Sum.elim θ.α θ.β) (diewertMorrisonJointMatrix θ)
      (diewertMorrisonLogVars p v) (Sum.inr k) = diewertMorrisonFactorShare θ p v k := by
  simp only [translogQuadraticGrad, Fintype.sum_sum_type, diewertMorrisonJointMatrix,
    diewertMorrisonLogVars, Sum.elim_inl, Sum.elim_inr, diewertMorrisonFactorShare]
  ring

/-- Diewert's identity for two quadratics `fᵗ = cᵗ + aᵗᵀz + ½ zᵀAz` with a common symmetric
second-order matrix (Caves–Christensen–Diewert; used for Theorem 5): the average of the
differences `f¹ − f⁰` at `z⁰` and at `z¹` is
`f¹(z¹) − f⁰(z⁰) − ½ (∇f⁰(z⁰) + ∇f¹(z¹))ᵀ(z¹ − z⁰)`. -/
theorem diewertMorrison_quadratic_identity {τ : Type*} [Fintype τ] (c₀ c₁ : ℝ) (a₀ a₁ : τ → ℝ)
    (A₀ A₁ : τ → τ → ℝ) (hA : ∀ i j, A₀ i j = A₀ j i) (hcommon : A₁ = A₀) (z₀ z₁ : τ → ℝ) :
    (1 / 2) * ((translogQuadratic c₁ a₁ A₁ z₀ - translogQuadratic c₀ a₀ A₀ z₀) +
      (translogQuadratic c₁ a₁ A₁ z₁ - translogQuadratic c₀ a₀ A₀ z₁)) =
      translogQuadratic c₁ a₁ A₁ z₁ - translogQuadratic c₀ a₀ A₀ z₀ -
        (1 / 2) * ∑ i, (translogQuadraticGrad a₀ A₀ z₀ i + translogQuadraticGrad a₁ A₁ z₁ i) *
          (z₁ i - z₀ i) := by
  subst hcommon
  have hQ := translog_quadratic_identity c₀ a₀ A₁ hA z₀ z₁
  have hD : ∀ z : τ → ℝ, translogQuadratic c₁ a₁ A₁ z - translogQuadratic c₀ a₀ A₁ z =
      (c₁ - c₀) + (∑ i, a₁ i * z i - ∑ i, a₀ i * z i) := fun z => by
    unfold translogQuadratic
    ring
  have hS : ∑ i, (translogQuadraticGrad a₀ A₁ z₀ i + translogQuadraticGrad a₁ A₁ z₁ i) *
      (z₁ i - z₀ i) =
      ∑ i, (translogQuadraticGrad a₀ A₁ z₁ i + translogQuadraticGrad a₀ A₁ z₀ i) *
        (z₁ i - z₀ i) +
      ((∑ i, a₁ i * z₁ i - ∑ i, a₀ i * z₁ i) - (∑ i, a₁ i * z₀ i - ∑ i, a₀ i * z₀ i)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold translogQuadraticGrad
    ring
  rw [hS]
  linarith [hD z₀, hD z₁]

/-- **Theorem 5 (Diewert–Morrison 1986)** in logs, Feenstra (A.34), p. 426: for translog GDP
functions (A.27) with common symmetric second-order terms `γ, δ, φ` in the two periods, and
observed output and factor shares equal to the translog shares (revenue maximisation and
competitive factor prices), with observed GDP `Gᵗ(pᵗ, vᵗ) = pᵗ·qᵗ` (A.24),
`½ (ln R_L + ln R_P) = ln(p¹·q¹/p⁰·q⁰) − ln P_T(p⁰, p¹, q⁰, q¹) − ln Q_T(w⁰, w¹, v⁰, v¹)`. -/
theorem theorem_5_log {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hδ : ∀ k l, θ₀.δ k l = θ₀.δ l k) (hcγ : θ₁.γ = θ₀.γ) (hcδ : θ₁.δ = θ₀.δ)
    (hcφ : θ₁.φ = θ₀.φ) {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ w₀ w₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : ∀ k, 0 < v₀ k) (hv₁ : ∀ k, 0 < v₁ k)
    (hs₀ : ∀ i, expenditureShare p₀ q₀ i = translogShare θ₀ p₀ v₀ i)
    (hs₁ : ∀ i, expenditureShare p₁ q₁ i = translogShare θ₁ p₁ v₁ i)
    (hσ₀ : ∀ k, expenditureShare v₀ w₀ k = diewertMorrisonFactorShare θ₀ p₀ v₀ k)
    (hσ₁ : ∀ k, expenditureShare v₁ w₁ k = diewertMorrisonFactorShare θ₁ p₁ v₁ k)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) :
    (1 / 2) * (Real.log (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀) +
      Real.log (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁)) =
      Real.log ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) - Real.log (tornqvist p₀ p₁ q₀ q₁) -
        Real.log (factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  have hlogR : ∀ (p : ι → ℝ) (v : κ → ℝ),
      Real.log (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p v) =
        translogLogCost θ₁ p v - translogLogCost θ₀ p v := fun p v => by
    unfold productivityIndex translogGDP translogCost
    rw [← Real.exp_sub, Real.log_exp]
  have hlogX : Real.log ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) =
      translogLogCost θ₁ p₁ v₁ - translogLogCost θ₀ p₀ v₀ := by
    rw [← hA24₀, ← hA24₁]
    unfold translogGDP translogCost
    rw [← Real.exp_sub, Real.log_exp]
  have hM : diewertMorrisonJointMatrix θ₁ = diewertMorrisonJointMatrix θ₀ := by
    unfold diewertMorrisonJointMatrix
    rw [hcγ, hcδ, hcφ]
  rw [hlogR, hlogR, hlogX, equation_A_4_prime _ _ _ _ hp₀ hp₁, factorQuantityTornqvist,
    equation_A_4_prime _ _ _ _ hv₀ hv₁]
  simp only [translogLogCost_eq_joint]
  rw [diewertMorrison_quadratic_identity _ _ _ _ _ _ (diewertMorrisonJointMatrix_symm hγ hδ) hM,
    Fintype.sum_sum_type, mul_add]
  have h1 : (1 / 2) * ∑ i, (translogQuadraticGrad (Sum.elim θ₀.α θ₀.β)
      (diewertMorrisonJointMatrix θ₀) (diewertMorrisonLogVars p₀ v₀) (Sum.inl i) +
      translogQuadraticGrad (Sum.elim θ₁.α θ₁.β) (diewertMorrisonJointMatrix θ₁)
        (diewertMorrisonLogVars p₁ v₁) (Sum.inl i)) *
      (diewertMorrisonLogVars p₁ v₁ (Sum.inl i) - diewertMorrisonLogVars p₀ v₀ (Sum.inl i)) =
      ∑ i, (1 / 2) * (expenditureShare p₀ q₀ i + expenditureShare p₁ q₁ i) *
        Real.log (p₁ i / p₀ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diewertMorrison_grad_inl, diewertMorrison_grad_inl, hs₀, hs₁,
      Real.log_div (hp₁ i).ne' (hp₀ i).ne']
    simp only [diewertMorrisonLogVars, Sum.elim_inl]
    ring
  have h2 : (1 / 2) * ∑ k, (translogQuadraticGrad (Sum.elim θ₀.α θ₀.β)
      (diewertMorrisonJointMatrix θ₀) (diewertMorrisonLogVars p₀ v₀) (Sum.inr k) +
      translogQuadraticGrad (Sum.elim θ₁.α θ₁.β) (diewertMorrisonJointMatrix θ₁)
        (diewertMorrisonLogVars p₁ v₁) (Sum.inr k)) *
      (diewertMorrisonLogVars p₁ v₁ (Sum.inr k) - diewertMorrisonLogVars p₀ v₀ (Sum.inr k)) =
      ∑ k, (1 / 2) * (expenditureShare v₀ w₀ k + expenditureShare v₁ w₁ k) *
        Real.log (v₁ k / v₀ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diewertMorrison_grad_inr, diewertMorrison_grad_inr, hσ₀, hσ₁,
      Real.log_div (hv₁ k).ne' (hv₀ k).ne']
    simp only [diewertMorrisonLogVars, Sum.elim_inr]
    ring
  rw [h1, h2]
  ring

/-- **Theorem 5 (Diewert–Morrison 1986)**, Feenstra (A.34), p. 426: let the GDP functions be
translog (A.27) satisfying (A.29) in both periods, with **common** symmetric second-order terms
`γ, δ, φ` (the book does not state this; without it the result fails, see
`theorem_5_printed_false`), let `qᵗ` be revenue maximising at `pᵗ` (`p·qᵗ ≤ Gᵗ(p, vᵗ)` for all
positive `p`, with equality at `pᵗ`), and let factor prices be competitive,
`wₖᵗvₖᵗ = Gᵗ ∂ln Gᵗ/∂ln vₖ`, i.e. `wᵗ = ∇_v Gᵗ` (also not stated in the book; see
`theorem_5_without_factorPrices_false`). Then
`(R_L R_P)^{1/2} = (p¹·q¹/p⁰·q⁰) / [P_T(p⁰, p¹, q⁰, q¹) Q_T(w⁰, w¹, v⁰, v¹)]`. The book's
hypothesis that the `qᵗ` are nonzero is not needed. -/
theorem theorem_5 {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hθ₀ : TranslogGDPEndowmentRestrictions θ₀) (hθ₁ : TranslogGDPEndowmentRestrictions θ₁)
    (hcγ : θ₁.γ = θ₀.γ) (hcδ : θ₁.δ = θ₀.δ) (hcφ : θ₁.φ = θ₀.φ)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ w₀ w₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : ∀ k, 0 < v₀ k) (hv₁ : ∀ k, 0 < v₁ k)
    (hmax₀ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i)
    (hw₀ : ∀ k, w₀ k * v₀ k = translogGDP θ₀ p₀ v₀ * diewertMorrisonFactorShare θ₀ p₀ v₀ k)
    (hw₁ : ∀ k, w₁ k * v₁ k = translogGDP θ₁ p₁ v₁ * diewertMorrisonFactorShare θ₁ p₁ v₁ k) :
    Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
      productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) =
      ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) /
        (tornqvist p₀ p₁ q₀ q₁ * factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  have hγ₁ : ∀ i j, θ₁.γ i j = θ₁.γ j i := by rw [hcγ]; exact hγ
  have h := theorem_5_log hγ hθ₀.1 hcγ hcδ hcφ hp₀ hp₁ hv₀ hv₁
    (translogGDP_hotelling θ₀ hγ hp₀ hmax₀ hA24₀) (translogGDP_hotelling θ₁ hγ₁ hp₁ hmax₁ hA24₁)
    (diewertMorrison_factorShare_obs hθ₀ hw₀) (diewertMorrison_factorShare_obs hθ₁ hw₁)
    hA24₀ hA24₁
  have hR : ∀ (p : ι → ℝ) (v : κ → ℝ),
      0 < productivityIndex (translogGDP θ₀) (translogGDP θ₁) p v := fun p v =>
    div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hX : 0 < (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i := by
    rw [← hA24₀, ← hA24₁]
    exact div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hPT := tornqvist_pos p₀ p₁ q₀ q₁ hp₀ hp₁
  have hQT : 0 < factorQuantityTornqvist w₀ w₁ v₀ v₁ := tornqvist_pos v₀ v₁ w₀ w₁ hv₀ hv₁
  have hsq : 0 < Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
      productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) :=
    Real.sqrt_pos.mpr (mul_pos (hR _ _) (hR _ _))
  rw [← Real.exp_log hsq, Real.log_sqrt (mul_pos (hR _ _) (hR _ _)).le,
    Real.log_mul (hR _ _).ne' (hR _ _).ne', div_eq_mul_one_div _ (2 : ℝ), mul_comm, h,
    Real.exp_sub, Real.exp_sub, Real.exp_log hX, Real.exp_log hPT, Real.exp_log hQT, div_div]

/-- Non-vacuity of `theorem_5`: the GDP functions `Gᵗ(p, v) = e^{aᵗ} v p₁²/p₂`
(`translogGDPImportParams`, Hicks-neutral technical change, common second-order terms), the
revenue-maximising net outputs `translogGDPImportQuantity` and the competitive factor price
`wᵗ = Gᵗ(pᵗ, vᵗ)/vᵗ` satisfy every hypothesis, so (A.34) holds. -/
theorem theorem_5_instance (a₀ a₁ : ℝ) {p₀ p₁ : Fin 2 → ℝ} {v₀ v₁ : Fin 1 → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : 0 < v₀ 0) (hv₁ : 0 < v₁ 0) :
    Real.sqrt (productivityIndex (translogGDP (translogGDPImportParams a₀))
        (translogGDP (translogGDPImportParams a₁)) p₀ v₀ *
      productivityIndex (translogGDP (translogGDPImportParams a₀))
        (translogGDP (translogGDPImportParams a₁)) p₁ v₁) =
      ((∑ i, translogGDPImportQuantity a₁ p₁ v₁ i * p₁ i) /
          ∑ i, translogGDPImportQuantity a₀ p₀ v₀ i * p₀ i) /
        (tornqvist p₀ p₁ (translogGDPImportQuantity a₀ p₀ v₀)
          (translogGDPImportQuantity a₁ p₁ v₁) *
          factorQuantityTornqvist
            (fun _ => translogGDP (translogGDPImportParams a₀) p₀ v₀ / v₀ 0)
            (fun _ => translogGDP (translogGDPImportParams a₁) p₁ v₁ / v₁ 0) v₀ v₁) := by
  obtain ⟨hm₀, hA₀⟩ := translogGDPImport_max a₀ hp₀ hv₀
  obtain ⟨hm₁, hA₁⟩ := translogGDPImport_max a₁ hp₁ hv₁
  have hR : ∀ a, TranslogGDPEndowmentRestrictions (translogGDPImportParams a) := fun a =>
    ⟨fun k l => rfl, by simp [translogGDPImportParams], fun l => by
      simp [translogGDPImportParams], fun i => by simp [translogGDPImportParams]⟩
  have hσ : ∀ (a : ℝ) (p : Fin 2 → ℝ) (v : Fin 1 → ℝ) (k : Fin 1),
      diewertMorrisonFactorShare (translogGDPImportParams a) p v k = 1 := by
    intro a p v k
    simp [diewertMorrisonFactorShare, translogGDPImportParams]
  have hw : ∀ (a : ℝ) (p : Fin 2 → ℝ) (v : Fin 1 → ℝ), 0 < v 0 → ∀ k : Fin 1,
      (fun _ => translogGDP (translogGDPImportParams a) p v / v 0) k * v k =
        translogGDP (translogGDPImportParams a) p v *
          diewertMorrisonFactorShare (translogGDPImportParams a) p v k := by
    intro a p v hv k
    rw [hσ, mul_one, Subsingleton.elim k 0]
    field_simp
  exact theorem_5 (θ₀ := translogGDPImportParams a₀) (θ₁ := translogGDPImportParams a₁)
    (fun i j => rfl) (hR a₀) (hR a₁) rfl rfl rfl hp₀ hp₁
    (fun k => by rw [Subsingleton.elim k 0]; exact hv₀)
    (fun k => by rw [Subsingleton.elim k 0]; exact hv₁) hm₀ hA₀ hm₁ hA₁
    (hw a₀ p₀ v₀ hv₀) (hw a₁ p₁ v₁ hv₁)

/-- Translog GDP parameters with one good and two factors for the counterexamples:
`ln G = ln p + ½ ln v₁ + ½ ln v₂ + (d/2)(ln v₁ − ln v₂)²`, i.e. `δ = d [[1, −1], [−1, 1]]`. -/
noncomputable def diewertMorrisonCEParams (d : ℝ) : TranslogParams (Fin 1) (Fin 2) where
  α₀ := 0
  α := fun _ => 1
  β := fun _ => 1 / 2
  γ := 0
  δ := fun k l => if k = l then d else -d
  φ := 0

/-- The log of the counterexample GDP function. -/
lemma diewertMorrisonCE_log (d : ℝ) (p : Fin 1 → ℝ) (v : Fin 2 → ℝ) :
    translogLogCost (diewertMorrisonCEParams d) p v = Real.log (p 0) +
      ((1 / 2) * Real.log (v 0) + (1 / 2) * Real.log (v 1) +
        (d / 2) * (Real.log (v 0) - Real.log (v 1)) ^ 2) := by
  simp [translogLogCost, diewertMorrisonCEParams, Fin.sum_univ_two]
  ring

/-- The counterexample GDP function is `p` times a function of the endowments. -/
lemma diewertMorrisonCE_eq (d : ℝ) {p : Fin 1 → ℝ} (hp : 0 < p 0) (v : Fin 2 → ℝ) :
    translogGDP (diewertMorrisonCEParams d) p v = p 0 * Real.exp ((1 / 2) * Real.log (v 0) +
      (1 / 2) * Real.log (v 1) + (d / 2) * (Real.log (v 0) - Real.log (v 1)) ^ 2) := by
  unfold translogGDP translogCost
  rw [diewertMorrisonCE_log, Real.exp_add, Real.exp_log hp]

/-- The counterexample parameters satisfy (A.28) and (A.29). -/
lemma diewertMorrisonCE_restrictions (d : ℝ) :
    TranslogRestrictions (diewertMorrisonCEParams d) ∧
      TranslogGDPEndowmentRestrictions (diewertMorrisonCEParams d) := by
  refine ⟨⟨fun i j => rfl, by simp [diewertMorrisonCEParams], fun j => by
      simp [diewertMorrisonCEParams], fun k => by simp [diewertMorrisonCEParams]⟩,
    ⟨fun k l => ?_, by simp [diewertMorrisonCEParams], fun l => ?_,
      fun i => by simp [diewertMorrisonCEParams]⟩⟩
  · simp only [diewertMorrisonCEParams, eq_comm]
  · fin_cases l <;> simp [diewertMorrisonCEParams, Fin.sum_univ_two]

/-- With one good, `q = G(p, v)/p` is revenue maximising: `p'q = G(p', v)` for every `p'`. -/
lemma diewertMorrisonCE_max (d : ℝ) (v : Fin 2 → ℝ) :
    (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) →
      ∑ i, (fun _ : Fin 1 => translogGDP (diewertMorrisonCEParams d) (fun _ => 1) v) i * p i ≤
        translogGDP (diewertMorrisonCEParams d) p v) ∧
      translogGDP (diewertMorrisonCEParams d) (fun _ => 1) v =
        ∑ i, (fun _ : Fin 1 => translogGDP (diewertMorrisonCEParams d) (fun _ => 1) v) i *
          (fun _ : Fin 1 => (1 : ℝ)) i := by
  refine ⟨fun p hp => ?_, by simp⟩
  rw [diewertMorrisonCE_eq d (hp 0), diewertMorrisonCE_eq d one_pos]
  simp only [Fin.sum_univ_one]
  exact le_of_eq (by ring)

/-- Values of the counterexample GDP functions at `p = 1`: `G(1, (1, 1)) = 1` and
`G(1, (e, 1)) = e^{1/2 + d/2}`. -/
lemma diewertMorrisonCE_values (d : ℝ) :
    translogGDP (diewertMorrisonCEParams d) (fun _ => 1) (fun _ => 1) = 1 ∧
      translogGDP (diewertMorrisonCEParams d) (fun _ => 1) ![Real.exp 1, 1] =
        Real.exp (1 / 2 + d / 2) := by
  refine ⟨?_, ?_⟩
  · rw [diewertMorrisonCE_eq d one_pos]
    simp
  · rw [diewertMorrisonCE_eq d one_pos]
    simp

/-- Factor shares of the counterexample GDP functions at `p = 1`: `½` at `v = (1, 1)`, and
`½ + d` (factor 1), `½ − d` (factor 2) at `v = (e, 1)`. -/
lemma diewertMorrisonCE_shares (d : ℝ) :
    (∀ k, diewertMorrisonFactorShare (diewertMorrisonCEParams d) (fun _ => 1) (fun _ => 1) k =
      1 / 2) ∧
      diewertMorrisonFactorShare (diewertMorrisonCEParams d) (fun _ => 1) ![Real.exp 1, 1] 0 =
        1 / 2 + d ∧
      diewertMorrisonFactorShare (diewertMorrisonCEParams d) (fun _ => 1) ![Real.exp 1, 1] 1 =
        1 / 2 - d := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k <;> simp [diewertMorrisonFactorShare, diewertMorrisonCEParams]
  · simp [diewertMorrisonFactorShare, diewertMorrisonCEParams, Fin.sum_univ_two]
  · simp [diewertMorrisonFactorShare, diewertMorrisonCEParams]
    ring

/-- The endowments `(e, 1)` are positive. -/
lemma diewertMorrisonCE_v_pos : ∀ k, (0 : ℝ) < ![Real.exp 1, 1] k := by
  intro k
  fin_cases k
  · exact Real.exp_pos 1
  · simp

/-- Feenstra, Theorem 5, p. 426, **as printed is false**: the book assumes only that the GDP
functions are translog (A.27)–(A.29), each period with its own parameters. With one good, two
factors, prices `p⁰ = p¹ = 1`, endowments `v⁰ = (1, 1)`, `v¹ = (e, 1)`, `δ⁰ = 0` and
`δ¹ = −¼ [[1, −1], [−1, 1]]` (all else common), revenue-maximising nonzero `qᵗ` and competitive
factor prices (all positive), `(R_L R_P)^{1/2} = e^{−1/16}` while the right side of (A.34) is
`1`. `theorem_5` adds the hypothesis that `γ, δ, φ` are common to the two periods. -/
theorem theorem_5_printed_false :
    ¬ ∀ (θ₀ θ₁ : TranslogParams (Fin 1) (Fin 2)), (∀ i j, θ₀.γ i j = θ₀.γ j i) →
      TranslogRestrictions θ₀ → TranslogRestrictions θ₁ →
      TranslogGDPEndowmentRestrictions θ₀ → TranslogGDPEndowmentRestrictions θ₁ →
      ∀ (p₀ p₁ q₀ q₁ : Fin 1 → ℝ) (v₀ v₁ w₀ w₁ : Fin 2 → ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) → (∀ k, 0 < v₀ k) → (∀ k, 0 < v₁ k) →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀) →
      translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁) →
      translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i →
      (∀ k, w₀ k * v₀ k = translogGDP θ₀ p₀ v₀ * diewertMorrisonFactorShare θ₀ p₀ v₀ k) →
      (∀ k, w₁ k * v₁ k = translogGDP θ₁ p₁ v₁ * diewertMorrisonFactorShare θ₁ p₁ v₁ k) →
      (∀ i, q₀ i ≠ 0) → (∀ i, q₁ i ≠ 0) →
      Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
        productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) =
        ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) /
          (tornqvist p₀ p₁ q₀ q₁ * factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  intro h
  obtain ⟨hr₀, he₀⟩ := diewertMorrisonCE_restrictions 0
  obtain ⟨hr₁, he₁⟩ := diewertMorrisonCE_restrictions (-1 / 4)
  obtain ⟨hm₀, hA₀⟩ := diewertMorrisonCE_max 0 (fun _ => 1)
  obtain ⟨hm₁, hA₁⟩ := diewertMorrisonCE_max (-1 / 4) ![Real.exp 1, 1]
  obtain ⟨g₀₀, g₀₁⟩ := diewertMorrisonCE_values 0
  obtain ⟨g₁₀, g₁₁⟩ := diewertMorrisonCE_values (-1 / 4)
  obtain ⟨s₀, -, -⟩ := diewertMorrisonCE_shares 0
  obtain ⟨-, s₁₀, -⟩ := diewertMorrisonCE_shares (-1 / 4)
  have hv := diewertMorrisonCE_v_pos
  obtain ⟨W₀, hW₀⟩ : ∃ W : Fin 2 → ℝ, W = fun _ => 1 / 2 := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W : Fin 2 → ℝ,
      W = fun k => Real.exp (3 / 8) * ![1 / 4, 3 / 4] k / ![Real.exp 1, 1] k := ⟨_, rfl⟩
  have hw₀ : ∀ k, W₀ k * (fun _ => (1 : ℝ)) k =
      translogGDP (diewertMorrisonCEParams 0) (fun _ => 1) (fun _ => 1) *
        diewertMorrisonFactorShare (diewertMorrisonCEParams 0) (fun _ => 1) (fun _ => 1) k := by
    intro k
    rw [g₀₀, s₀, hW₀]
    ring
  have hw₁ : ∀ k, W₁ k * ![Real.exp 1, 1] k =
      translogGDP (diewertMorrisonCEParams (-1 / 4)) (fun _ => 1) ![Real.exp 1, 1] *
        diewertMorrisonFactorShare (diewertMorrisonCEParams (-1 / 4)) (fun _ => 1)
          ![Real.exp 1, 1] k := by
    obtain ⟨-, a, b⟩ := diewertMorrisonCE_shares (-1 / 4)
    intro k
    rw [g₁₁, hW₁, div_mul_cancel₀ _ (hv k).ne']
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, a]
      norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, b]
      norm_num
  have hbad := h _ _ (fun _ _ => rfl) hr₀ hr₁ he₀ he₁ (fun _ => 1) (fun _ => 1) _ _
    (fun _ => 1) ![Real.exp 1, 1] W₀ W₁ (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos)
    hv hm₀ hA₀ hm₁ hA₁ hw₀ hw₁ (fun _ => (Real.exp_pos _).ne') (fun _ => (Real.exp_pos _).ne')
  have hQT : factorQuantityTornqvist W₀ W₁ (fun _ => 1) ![Real.exp 1, 1] = Real.exp (3 / 8) := by
    have hl := equation_A_35 W₀ W₁ (fun _ => one_pos) hv
    unfold factorQuantityTornqvist at hl ⊢
    rw [← Real.exp_log (tornqvist_pos _ _ _ _ (fun _ => one_pos) hv), hl, Fin.sum_univ_two, hW₀,
      hW₁]
    congr 1
    simp [Fin.sum_univ_two]
    field_simp
    norm_num
  rw [tornqvist_self _ _ _ (fun _ => one_pos), one_mul, hQT] at hbad
  simp only [productivityIndex, g₀₀, g₀₁, g₁₀, g₁₁, Fin.sum_univ_one, mul_one, div_one] at hbad
  rw [one_mul, ← Real.exp_sub, ← Real.exp_sub] at hbad
  norm_num at hbad

/-- Feenstra, Theorem 5, p. 426: the hypothesis that factor prices are competitive,
`wᵗ = ∇_v Gᵗ`, cannot be dropped. With one good, two factors, a constant technology
`δ = 0` (so all second-order terms are common), `p = 1`, `v⁰ = (1, 1)`, `v¹ = (e, 1)` and
revenue-maximising `qᵗ`, the factor prices `w⁰ = w¹ = (1, 1)` make (A.34) fail. -/
theorem theorem_5_without_factorPrices_false :
    ¬ ∀ (θ₀ θ₁ : TranslogParams (Fin 1) (Fin 2)), (∀ i j, θ₀.γ i j = θ₀.γ j i) →
      TranslogGDPEndowmentRestrictions θ₀ → TranslogGDPEndowmentRestrictions θ₁ →
      θ₁.γ = θ₀.γ → θ₁.δ = θ₀.δ → θ₁.φ = θ₀.φ →
      ∀ (p₀ p₁ q₀ q₁ : Fin 1 → ℝ) (v₀ v₁ w₀ w₁ : Fin 2 → ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) → (∀ k, 0 < v₀ k) → (∀ k, 0 < v₁ k) →
      (∀ k, 0 < w₀ k) → (∀ k, 0 < w₁ k) →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀) →
      translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i →
      (∀ p : Fin 1 → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁) →
      translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i →
      Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
        productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) =
        ((∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i) /
          (tornqvist p₀ p₁ q₀ q₁ * factorQuantityTornqvist w₀ w₁ v₀ v₁) := by
  intro h
  obtain ⟨-, he₀⟩ := diewertMorrisonCE_restrictions 0
  obtain ⟨hm₀, hA₀⟩ := diewertMorrisonCE_max 0 (fun _ => 1)
  obtain ⟨hm₁, hA₁⟩ := diewertMorrisonCE_max 0 ![Real.exp 1, 1]
  obtain ⟨g₀, g₁⟩ := diewertMorrisonCE_values 0
  have hv := diewertMorrisonCE_v_pos
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hbad := h _ _ (fun _ _ => rfl) he₀ he₀ rfl rfl rfl (fun _ => 1) (fun _ => 1) _ _
    (fun _ => 1) ![Real.exp 1, 1] (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
    (fun _ => one_pos) hv (fun _ => one_pos) (fun _ => one_pos) hm₀ hA₀ hm₁ hA₁
  have hl := equation_A_35 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => one_pos) hv
  have hQ := tornqvist_pos (fun _ => (1 : ℝ)) ![Real.exp 1, 1] (fun _ => (1 : ℝ))
    (fun _ => (1 : ℝ)) (fun _ => one_pos) hv
  simp only [productivityIndex, g₀, g₁, Fin.sum_univ_one, mul_one, div_one,
    div_self (Real.exp_pos _).ne', Real.sqrt_one] at hbad
  unfold factorQuantityTornqvist at hl hbad
  rw [tornqvist_self _ _ _ (fun _ => one_pos), one_mul, eq_div_iff hQ.ne', one_mul] at hbad
  rw [hbad, Real.log_exp] at hl
  simp [Fin.sum_univ_two] at hl
  field_simp at hl
  linarith

/-- The Törnqvist index over one block of goods with shares relative to total GDP `Sᵗ`:
`∏ⱼ (pⱼ¹/pⱼ⁰)^{(pⱼ⁰qⱼ⁰/S⁰ + pⱼ¹qⱼ¹/S¹)/2}` (Feenstra, p. 427: `P_T(p_d, …)`, `P_T(p_xm, …)`). -/
noncomputable def gdpShareTornqvist {β : Type*} [Fintype β] (p₀ p₁ q₀ q₁ : β → ℝ)
    (S₀ S₁ : ℝ) : ℝ :=
  ∏ j, (p₁ j / p₀ j) ^ ((p₀ j * q₀ j / S₀ + p₁ j * q₁ j / S₁) / 2)

/-- The block Törnqvist index is positive at positive prices. -/
lemma gdpShareTornqvist_pos {β : Type*} [Fintype β] {p₀ p₁ : β → ℝ} (q₀ q₁ : β → ℝ)
    (S₀ S₁ : ℝ) (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j) :
    0 < gdpShareTornqvist p₀ p₁ q₀ q₁ S₀ S₁ :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (div_pos (hp₁ j) (hp₀ j)) _

/-- Feenstra, p. 427: for goods split into two blocks `δ ⊕ χ`, the Törnqvist index is the
product of the two block indexes with shares relative to total GDP. -/
theorem tornqvist_sum_split {δ χ : Type*} [Fintype δ] [Fintype χ] (p₀ p₁ q₀ q₁ : δ ⊕ χ → ℝ) :
    tornqvist p₀ p₁ q₀ q₁ =
      gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) := by
  unfold tornqvist gdpShareTornqvist expenditureShare
  rw [Fintype.prod_sum_type]

/-- Feenstra (A.36), p. 427: with goods split into domestic goods `δ`, exports `ξ` and imported
intermediates `μ`, the log Törnqvist GDP price index is the sum of three block sums, each with
shares relative to total GDP `pᵗ·qᵗ`. -/
theorem equation_A_36 {δ ξ μ : Type*} [Fintype δ] [Fintype ξ] [Fintype μ]
    {p₀ p₁ : δ ⊕ (ξ ⊕ μ) → ℝ} (q₀ q₁ : δ ⊕ (ξ ⊕ μ) → ℝ) (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) :
    Real.log (tornqvist p₀ p₁ q₀ q₁) =
      ∑ d, (1 / 2) * (p₀ (Sum.inl d) * q₀ (Sum.inl d) / ∑ i, p₀ i * q₀ i +
          p₁ (Sum.inl d) * q₁ (Sum.inl d) / ∑ i, p₁ i * q₁ i) *
        Real.log (p₁ (Sum.inl d) / p₀ (Sum.inl d)) +
      ∑ x, (1 / 2) * (p₀ (Sum.inr (Sum.inl x)) * q₀ (Sum.inr (Sum.inl x)) / ∑ i, p₀ i * q₀ i +
          p₁ (Sum.inr (Sum.inl x)) * q₁ (Sum.inr (Sum.inl x)) / ∑ i, p₁ i * q₁ i) *
        Real.log (p₁ (Sum.inr (Sum.inl x)) / p₀ (Sum.inr (Sum.inl x))) +
      ∑ m, (1 / 2) * (p₀ (Sum.inr (Sum.inr m)) * q₀ (Sum.inr (Sum.inr m)) / ∑ i, p₀ i * q₀ i +
          p₁ (Sum.inr (Sum.inr m)) * q₁ (Sum.inr (Sum.inr m)) / ∑ i, p₁ i * q₁ i) *
        Real.log (p₁ (Sum.inr (Sum.inr m)) / p₀ (Sum.inr (Sum.inr m))) := by
  rw [equation_A_4_prime _ _ _ _ hp₀ hp₁, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  rfl

/-- Feenstra (A.37), p. 427: if (A.34) holds, `(R_L R_P)^{1/2} = X/(P_T Q_T)` with
`X = p¹·q¹/p⁰·q⁰`, then splitting `P_T` into the domestic block `P_T(p_d, …)` and the traded block
`P_T(p_xm, …)` (shares relative to total GDP) gives
`X = (R_L R_P)^{1/2} P_T(p_d, …) P_T(p_xm, …) Q_T`. -/
theorem equation_A_37 {δ χ : Type*} [Fintype δ] [Fintype χ] {p₀ p₁ : δ ⊕ χ → ℝ}
    (q₀ q₁ : δ ⊕ χ → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) {RR X QT : ℝ}
    (hQT : QT ≠ 0) (hA34 : RR = X / (tornqvist p₀ p₁ q₀ q₁ * QT)) :
    X = RR * gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) * QT := by
  have hd := gdpShareTornqvist_pos (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
    (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) (fun d => hp₀ (Sum.inl d)) (fun d => hp₁ (Sum.inl d))
  have hc := gdpShareTornqvist_pos (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
    (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) (fun c => hp₀ (Sum.inr c)) (fun c => hp₁ (Sum.inr c))
  rw [hA34, tornqvist_sum_split]
  field_simp

/-- Feenstra (A.38), p. 427 (Kohli 2004): deflating nominal GDP growth by the cost-of-living
(domestic-block) index leaves productivity, the terms of trade and endowment growth:
`X / P_T(p_d, …) = (R_L R_P)^{1/2} P_T(p_xm, …) Q_T`, given (A.34). -/
theorem equation_A_38 {δ χ : Type*} [Fintype δ] [Fintype χ] {p₀ p₁ : δ ⊕ χ → ℝ}
    (q₀ q₁ : δ ⊕ χ → ℝ) (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) {RR X QT : ℝ}
    (hQT : QT ≠ 0) (hA34 : RR = X / (tornqvist p₀ p₁ q₀ q₁ * QT)) :
    X / gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) =
      RR * gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) * QT := by
  have hd := gdpShareTornqvist_pos (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
    (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) (fun d => hp₀ (Sum.inl d)) (fun d => hp₁ (Sum.inl d))
  rw [equation_A_37 q₀ q₁ hp₀ hp₁ hQT hA34]
  field_simp

/-- Feenstra (A.39), p. 428: deflating nominal GDP growth by the whole GDP price index gives
real GDP growth, productivity times endowment growth, `X / P_T = (R_L R_P)^{1/2} Q_T`, given
(A.34). -/
theorem equation_A_39 {p₀ p₁ : ι → ℝ} (q₀ q₁ : ι → ℝ) (hp₀ : ∀ i, 0 < p₀ i)
    (hp₁ : ∀ i, 0 < p₁ i) {RR X QT : ℝ} (hQT : QT ≠ 0)
    (hA34 : RR = X / (tornqvist p₀ p₁ q₀ q₁ * QT)) :
    X / tornqvist p₀ p₁ q₀ q₁ = RR * QT := by
  have hPT := tornqvist_pos p₀ p₁ q₀ q₁ hp₀ hp₁
  rw [hA34]
  field_simp

/-- Feenstra (A.37), p. 427, for translog GDP functions: under the hypotheses of `theorem_5`,
with goods split into domestic and traded blocks, nominal GDP growth is TFP times the
cost-of-living index times the terms of trade index times endowment growth. -/
theorem equation_A_37_of_theorem_5 {δ χ : Type*} [Fintype δ] [Fintype χ]
    {θ₀ θ₁ : TranslogParams (δ ⊕ χ) κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hθ₀ : TranslogGDPEndowmentRestrictions θ₀) (hθ₁ : TranslogGDPEndowmentRestrictions θ₁)
    (hcγ : θ₁.γ = θ₀.γ) (hcδ : θ₁.δ = θ₀.δ) (hcφ : θ₁.φ = θ₀.φ)
    {p₀ p₁ q₀ q₁ : δ ⊕ χ → ℝ} {v₀ v₁ w₀ w₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : ∀ k, 0 < v₀ k) (hv₁ : ∀ k, 0 < v₁ k)
    (hmax₀ : ∀ p : δ ⊕ χ → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : δ ⊕ χ → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i)
    (hw₀ : ∀ k, w₀ k * v₀ k = translogGDP θ₀ p₀ v₀ * diewertMorrisonFactorShare θ₀ p₀ v₀ k)
    (hw₁ : ∀ k, w₁ k * v₁ k = translogGDP θ₁ p₁ v₁ * diewertMorrisonFactorShare θ₁ p₁ v₁ k) :
    (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i =
      Real.sqrt (productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₀ v₀ *
          productivityIndex (translogGDP θ₀) (translogGDP θ₁) p₁ v₁) *
        gdpShareTornqvist (fun d => p₀ (Sum.inl d)) (fun d => p₁ (Sum.inl d))
          (fun d => q₀ (Sum.inl d)) (fun d => q₁ (Sum.inl d))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        gdpShareTornqvist (fun c => p₀ (Sum.inr c)) (fun c => p₁ (Sum.inr c))
          (fun c => q₀ (Sum.inr c)) (fun c => q₁ (Sum.inr c))
          (∑ i, p₀ i * q₀ i) (∑ i, p₁ i * q₁ i) *
        factorQuantityTornqvist w₀ w₁ v₀ v₁ :=
  equation_A_37 q₀ q₁ hp₀ hp₁ (tornqvist_pos v₀ v₁ w₀ w₁ hv₀ hv₁).ne'
    (theorem_5 hγ hθ₀ hθ₁ hcγ hcδ hcφ hp₀ hp₁ hv₀ hv₁ hmax₀ hA24₀ hmax₁ hA24₁ hw₀ hw₁)

end Feenstra.IndexNumbers
