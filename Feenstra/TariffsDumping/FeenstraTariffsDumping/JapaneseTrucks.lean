/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.BertrandDuopoly

/-!
# Tariffs on Japanese trucks and motorcycles: the pricing equation (Feenstra, Ch. 7, pp. 235–237)

The foreign exporter's first-order condition (7.32) is `p(1 - 1/η*(p, q, I)) = (1 + τ) e c*`,
with `η*` homogeneous of degree zero in `(p, q, I)`. Only the formal content is proved here;
the regressions of Table 7.2 are not formalised.

* `trucksPricingFOC`, `equation_7_32` ((7.28a) with marginal cost `e c*` in home currency).
* `equation_7_33`: the solution `p = φ[(1 + τ) e c*, q, I]` is homogeneous of degree one in its
  arguments; `equation_7_33_product`: `τ`, `e`, `c*` enter only through `(1 + τ) e c*`;
  `trucks_price_income_free`: if `η*` does not depend on `I`, neither does `φ`;
  `trucks_constElasticity_example`: an instance (constant elasticity `σ > 1`).
* `trucksPriceFn` (the log-linear specification of `φ`), `trucks_log_priceFn`;
  `trucksLogPrice` (the right side of (7.34)), `equation_7_34`: with the expected exchange rate a
  weighted geometric average of lagged spot rates (weights summing to one), the log-linear
  `φ` is (7.34) with `β_i = b w_i` and `β = b`.
* `equation_7_35a`: `Σ β_i = β` (symmetric pass-through); `equation_7_35b`: `φ` is
  homogeneous of degree one iff `b + Σ γ_j + δ = 1`; `trucks_income_free_delta_zero`: if `φ`
  does not depend on income then `δ = 0`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, the pricing condition (7.32), p. 236: the import price `p` satisfies
`p(1 - 1/η*(p, q, I)) = k`, where `k = (1 + τ) e c*`. -/
def trucksPricingFOC (ηs : ℝ → ℝ → ℝ → ℝ) (k p q I : ℝ) : Prop := p * (1 - 1 / ηs p q I) = k

/-- Feenstra, (7.32), p. 236: (7.28a) with marginal cost `e c*` (foreign cost `c*` converted at
the expected exchange rate `e`) is the pricing condition at `k = (1 + τ) e c*`. -/
theorem equation_7_32 (ηs : ℝ → ℝ → ℝ → ℝ) (τ e cs p q I : ℝ) :
    p * (1 - 1 / ηs p q I) = (1 + τ) * (e * cs) ↔ trucksPricingFOC ηs ((1 + τ) * e * cs) p q I := by
  rw [trucksPricingFOC, mul_assoc]

/-- Feenstra, (7.33), p. 236: if `η*` is homogeneous of degree zero in `(p, q, I)` and
`φ(k, q, I)` is the unique solution of the pricing condition, then `φ` is homogeneous of degree
one: `φ(λk, λq, λI) = λ φ(k, q, I)` for `λ > 0`. -/
theorem equation_7_33 {ηs φ : ℝ → ℝ → ℝ → ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ p q I, ηs (μ * p) (μ * q) (μ * I) = ηs p q I)
    (hsol : ∀ k q I, trucksPricingFOC ηs k (φ k q I) q I)
    (huniq : ∀ k q I p, trucksPricingFOC ηs k p q I → p = φ k q I) :
    ∀ μ : ℝ, 0 < μ → ∀ k q I, φ (μ * k) (μ * q) (μ * I) = μ * φ k q I := by
  intro μ hμ k q I
  refine (huniq (μ * k) (μ * q) (μ * I) (μ * φ k q I) ?_).symm
  have h := hsol k q I
  unfold trucksPricingFOC at h ⊢
  rw [hhom μ hμ, mul_assoc, h]

/-- Feenstra, p. 236: the tariff, the exchange rate and foreign marginal cost enter the pricing
equation only through their product `(1 + τ) e c*`. -/
theorem equation_7_33_product (φ : ℝ → ℝ → ℝ → ℝ) {τ e cs τ' e' cs' : ℝ} (q I : ℝ)
    (h : (1 + τ) * e * cs = (1 + τ') * e' * cs') :
    φ ((1 + τ) * e * cs) q I = φ ((1 + τ') * e' * cs') q I := by
  rw [h]

/-- Feenstra, p. 237: if the import-demand elasticity does not depend on income (unit income
elasticity), neither does the solution `φ` of the pricing condition. -/
theorem trucks_price_income_free {ηs φ : ℝ → ℝ → ℝ → ℝ}
    (hinc : ∀ p q I I', ηs p q I = ηs p q I')
    (hsol : ∀ k q I, trucksPricingFOC ηs k (φ k q I) q I)
    (huniq : ∀ k q I p, trucksPricingFOC ηs k p q I → p = φ k q I) (k q I I' : ℝ) :
    φ k q I = φ k q I' := by
  apply huniq
  have h := hsol k q I
  unfold trucksPricingFOC at h ⊢
  rw [← hinc]
  exact h

/-- An instance of the hypotheses of `equation_7_33`: with a constant elasticity `σ > 1`, the
pricing condition has the unique solution `φ(k, q, I) = σ k/(σ - 1)`. -/
theorem trucks_constElasticity_example {σ : ℝ} (hσ : 1 < σ) :
    (∀ μ : ℝ, 0 < μ → ∀ p q I : ℝ,
      (fun _ _ _ => σ : ℝ → ℝ → ℝ → ℝ) (μ * p) (μ * q) (μ * I) =
        (fun _ _ _ => σ : ℝ → ℝ → ℝ → ℝ) p q I) ∧
      (∀ k q I : ℝ, trucksPricingFOC (fun _ _ _ => σ) k (σ * k / (σ - 1)) q I) ∧
      ∀ k q I p : ℝ, trucksPricingFOC (fun _ _ _ => σ) k p q I → p = σ * k / (σ - 1) := by
  have hσ0 : σ ≠ 0 := by positivity
  have hσ1 : σ - 1 ≠ 0 := by linarith
  refine ⟨fun _ _ _ _ _ => rfl, fun k q I => ?_, fun k q I p h => ?_⟩
  · unfold trucksPricingFOC
    field_simp
  · unfold trucksPricingFOC at h
    rw [← h]
    field_simp

/-- Feenstra, the log-linear specification of `φ` behind (7.34), p. 236:
`φ(k, q, I) = e^a k^b ∏_j q_j^{γ_j} I^δ`. -/
noncomputable def trucksPriceFn (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ) (k : ℝ) (q : Fin M → ℝ)
    (I : ℝ) : ℝ :=
  Real.exp a * k ^ b * (∏ j, q j ^ γ j) * I ^ δ

/-- Feenstra, p. 236: for positive arguments,
`ln φ = a + b ln k + Σ_j γ_j ln q_j + δ ln I`. -/
theorem trucks_log_priceFn (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ) {k I : ℝ} {q : Fin M → ℝ}
    (hk : 0 < k) (hq : ∀ j, 0 < q j) (hI : 0 < I) :
    Real.log (trucksPriceFn a b δ γ k q I) =
      a + b * Real.log k + ∑ j, γ j * Real.log (q j) + δ * Real.log I := by
  have hprod : 0 < ∏ j, q j ^ γ j := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hq j) _
  unfold trucksPriceFn
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hI _).ne',
    Real.log_mul (by positivity) hprod.ne', Real.log_mul (by positivity)
      (Real.rpow_pos_of_pos hk _).ne', Real.log_exp, Real.log_rpow hk, Real.log_rpow hI,
    Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hq j) _).ne')]
  simp only [Real.log_rpow (hq _)]

/-- Feenstra, the right side of (7.34), p. 236, without the time trend: with `lncs = ln c*_t`,
`lns i = ln s_{t-i}`, `lnτ = ln(1 + τ_t)`, `lnq j = ln q_{jt}`, `lnI = ln I_t`,
`α + Σ_i β_i ln(c* s_{t-i}) + β ln(1 + τ) + Σ_j γ_j ln q_j + δ ln I`. -/
def trucksLogPrice (α : ℝ) {L M : ℕ} (β : Fin (L + 1) → ℝ) (βτ : ℝ) (γ : Fin M → ℝ) (δ : ℝ)
    (lncs : ℝ) (lns : Fin (L + 1) → ℝ) (lnτ : ℝ) (lnq : Fin M → ℝ) (lnI : ℝ) : ℝ :=
  α + ∑ i, β i * (lncs + lns i) + βτ * lnτ + ∑ j, γ j * lnq j + δ * lnI

/-- Feenstra, (7.34), p. 236: if `ln p = a + b ln k + Σ γ_j ln q_j + δ ln I` with
`k = (1 + τ) e c*` and the expected exchange rate a weighted geometric average of lagged spot
rates, `ln e = Σ_i w_i ln s_{t-i}` with `Σ_i w_i = 1`, then `ln p` is the regression (7.34)
with coefficients `β_i = b w_i` and `β = b`. -/
theorem equation_7_34 (a b δ : ℝ) {L M : ℕ} (w : Fin (L + 1) → ℝ) (hw : ∑ i, w i = 1)
    (γ : Fin M → ℝ) (lncs lnτ lnI : ℝ) (lns : Fin (L + 1) → ℝ) (lnq : Fin M → ℝ) :
    a + b * (lnτ + ∑ i, w i * lns i + lncs) + ∑ j, γ j * lnq j + δ * lnI =
      trucksLogPrice a (fun i => b * w i) b γ δ lncs lns lnτ lnq lnI := by
  unfold trucksLogPrice
  have hs : ∑ i, b * w i * (lncs + lns i) = b * lncs + b * ∑ i, w i * lns i := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw]
    simp only [mul_assoc, mul_one]
    rw [Finset.mul_sum]
  rw [hs]
  ring

/-- Feenstra, (7.35a), p. 237: in the specification of `equation_7_34` the exchange-rate
coefficients sum to the tariff coefficient, `Σ_i β_i = β` (symmetric pass-through of the
exchange rate and the tariff). -/
theorem equation_7_35a {L : ℕ} (b : ℝ) (w : Fin (L + 1) → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i, b * w i = b := by
  rw [← Finset.mul_sum, hw, mul_one]

/-- Feenstra, (7.35b), p. 237: the log-linear `φ` is homogeneous of degree one in `(k, q, I)`
(on positive arguments) if and only if `b + Σ_j γ_j + δ = 1`; with `b = Σ_i β_i` (7.35a) this
is `Σ_i β_i + Σ_j γ_j + δ = 1`. -/
theorem equation_7_35b (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ) :
    (∀ μ : ℝ, 0 < μ → ∀ k : ℝ, 0 < k → ∀ q : Fin M → ℝ, (∀ j, 0 < q j) → ∀ I : ℝ, 0 < I →
      trucksPriceFn a b δ γ (μ * k) (fun j => μ * q j) (μ * I) =
        μ * trucksPriceFn a b δ γ k q I) ↔ b + ∑ j, γ j + δ = 1 := by
  have hscale : ∀ μ : ℝ, 0 < μ → ∀ k : ℝ, 0 < k → ∀ q : Fin M → ℝ, (∀ j, 0 < q j) →
      ∀ I : ℝ, 0 < I → trucksPriceFn a b δ γ (μ * k) (fun j => μ * q j) (μ * I) =
        μ ^ (b + ∑ j, γ j + δ) * trucksPriceFn a b δ γ k q I := by
    intro μ hμ k hk q hq I hI
    unfold trucksPriceFn
    rw [Real.mul_rpow hμ.le hk.le, Real.mul_rpow hμ.le hI.le, Real.rpow_add hμ, Real.rpow_add hμ,
      Real.rpow_sum_of_pos hμ]
    simp only [Real.mul_rpow hμ.le (hq _).le, Finset.prod_mul_distrib]
    ring
  constructor
  · intro h
    have h1 := h (Real.exp 1) (Real.exp_pos 1) 1 one_pos (fun _ => 1) (fun _ => one_pos) 1 one_pos
    rw [hscale _ (Real.exp_pos 1) 1 one_pos _ (fun _ => one_pos) 1 one_pos] at h1
    have hf : 0 < trucksPriceFn a b δ γ 1 (fun _ => 1) 1 := by
      unfold trucksPriceFn
      simp [Real.exp_pos]
    have h2 := mul_right_cancel₀ hf.ne' h1
    rw [Real.exp_one_rpow] at h2
    exact Real.exp_injective h2
  · intro h μ hμ k hk q hq I hI
    rw [hscale μ hμ k hk q hq I hI, h, Real.rpow_one]

/-- Feenstra, p. 237: if the price `φ` does not depend on income (unit income elasticity), the
income coefficient is `δ = 0`. -/
theorem trucks_income_free_delta_zero (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ)
    (h : ∀ I : ℝ, 0 < I →
      trucksPriceFn a b δ γ 1 (fun _ => 1) I = trucksPriceFn a b δ γ 1 (fun _ => 1) 1) :
    δ = 0 := by
  have h1 := h (Real.exp 1) (Real.exp_pos 1)
  unfold trucksPriceFn at h1
  simp only [Real.one_rpow, Finset.prod_const_one, mul_one, Real.exp_one_rpow] at h1
  have h2 : Real.exp a * (Real.exp δ - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (Real.exp_pos a).ne'
  · simpa using (sub_eq_zero.1 h3)

end Feenstra.TariffsDumping
