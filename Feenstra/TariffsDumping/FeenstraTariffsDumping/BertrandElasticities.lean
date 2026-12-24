/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.CournotDuopoly

/-!
# Homogeneous demands and Bertrand elasticities (Feenstra, Ch. 7, Problems 7.5 and 7.7(a))

Bertrand competition in Feenstra (pp. 228–233) uses demand functions `d(p, q, I)` that are
homogeneous of degree zero in prices and expenditure. This module proves the properties of
their elasticities that the text uses.

* `problem_7_5_a`: the derivative (Fréchet derivative) of a function homogeneous of degree `α`
  is homogeneous of degree `α - 1`; `bertrand_euler`: Euler's relation `f'(v) v = α f(v)`.
* `bertrandOwnElasticity`: `η(p, q, I) = -q d_q / d`, with `d_q` the partial derivative in the
  second coordinate; `problem_7_5_b_partial`: `d_q` is homogeneous of degree `-1`;
  `problem_7_5_b`: `η` is homogeneous of degree zero.
* `problem_7_5_c`: with unit income elasticity, `d(p, q, I) = φ(p, q) I`: the income elasticity
  is one, `η` does not depend on `I` (`problem_7_5_c_income_free`), and `η` is a function of
  `q/p` alone.
* `problem_7_7_a`: `d_q q + d_p p + d_I I = 0`, and with unit income elasticity
  `d_p p/d = η - 1`.
* `bertrand_demand_example`: `d(p, q, I) = I e^{-q/p}/q` is homogeneous of degree zero with
  unit income elasticity (an instance of the hypotheses).
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, Problem 7.5(a), p. 252: if `f(λ v) = λ^α f(v)` for all `λ > 0` and `f` has
derivative `f'` at `v`, then `f` has derivative `λ^(α - 1) f'` at `λ v`: the first derivative is
homogeneous of degree `α - 1`. -/
theorem problem_7_5_a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {v : E} {α lam : ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, f (μ • w) = μ ^ α * f w) (hf : HasFDerivAt f f' v)
    (hlam : 0 < lam) : HasFDerivAt f (lam ^ (α - 1) • f') (lam • v) := by
  have heq : f = fun w => lam ^ α * f (lam⁻¹ • w) := by
    funext w
    rw [← hhom lam hlam, smul_inv_smul₀ hlam.ne']
  have hlin : HasFDerivAt (fun w : E => lam⁻¹ • w) (lam⁻¹ • ContinuousLinearMap.id ℝ E)
      (lam • v) := (hasFDerivAt_id (lam • v)).const_smul lam⁻¹
  have hf' : HasFDerivAt f f' (lam⁻¹ • lam • v) := by
    rwa [inv_smul_smul₀ hlam.ne']
  have hc := (hf'.comp (lam • v) hlin).const_mul (lam ^ α)
  have hD : lam ^ α • f'.comp (lam⁻¹ • ContinuousLinearMap.id ℝ E) = lam ^ (α - 1) • f' := by
    ext w
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
    rw [Real.rpow_sub_one hlam.ne']
    field_simp
  rw [heq, ← hD]
  exact hc

/-- Euler's relation for homogeneous functions (used in Problems 7.5 and 7.7, pp. 252–253): if
`f(λ v) = λ^α f(v)` for all `λ > 0` and `f` has derivative `f'` at `v`, then
`f'(v) = α f(v)`. -/
theorem bertrand_euler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {v : E} {α : ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, f (μ • w) = μ ^ α * f w) (hf : HasFDerivAt f f' v) :
    f' v = α * f v := by
  have hs : HasDerivAt (fun μ : ℝ => μ • v) ((1 : ℝ) • v) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const v
  have hf1 : HasFDerivAt f f' ((1 : ℝ) • v) := by rwa [one_smul]
  have h1 : HasDerivAt (fun μ : ℝ => f (μ • v)) (f' ((1 : ℝ) • v)) 1 :=
    hf1.comp_hasDerivAt (1 : ℝ) hs
  have h2 : HasDerivAt (fun μ : ℝ => μ ^ α * f v) (α * (1 : ℝ) ^ (α - 1) * f v) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const (f v)
  have heq : (fun μ : ℝ => f (μ • v)) =ᶠ[𝓝 1] fun μ => μ ^ α * f v := by
    filter_upwards [lt_mem_nhds one_pos] with μ hμ using hhom μ hμ v
  have h := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa using h

/-- Feenstra, the elasticity in Problem 7.5(b), p. 252: for demand `d(p, q, I)`,
`η(p, q, I) = -q d_q(p, q, I)/d(p, q, I)`, where `d_q` is the derivative of `s ↦ d(p, s, I)`
at `q`. -/
noncomputable def bertrandOwnElasticity (d : ℝ × ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  -(v.2.1 * deriv (fun s => d (v.1, s, v.2.2)) v.2.1) / d v

/-- Feenstra, Problem 7.5(b), p. 252 (first part): if `d` is homogeneous of degree zero in
`(p, q, I)`, its partial derivative `d_q` is homogeneous of degree minus one:
`d_q(λ v) = λ⁻¹ d_q(v)`. -/
theorem problem_7_5_b_partial {d : ℝ × ℝ × ℝ → ℝ} (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w)
    (v : ℝ × ℝ × ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (fun s => d ((lam • v).1, s, (lam • v).2.2)) (lam • v).2.1 =
      lam⁻¹ * deriv (fun s => d (v.1, s, v.2.2)) v.2.1 := by
  have hsec : (fun s => d ((lam • v).1, s, (lam • v).2.2)) =
      fun s => (fun r => d (v.1, r, v.2.2)) (lam⁻¹ * s) := by
    funext s
    rw [← hhom lam⁻¹ (inv_pos.2 hlam)]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    rw [inv_mul_cancel_left₀ hlam.ne', inv_mul_cancel_left₀ hlam.ne']
  rw [hsec, deriv_comp_mul_left (f := fun r => d (v.1, r, v.2.2)) (c := lam⁻¹)]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  rw [inv_mul_cancel_left₀ hlam.ne']

/-- Feenstra, Problem 7.5(b), p. 252: if `d` is homogeneous of degree zero in `(p, q, I)`, the
elasticity `η = -q d_q/d` is homogeneous of degree zero. -/
theorem problem_7_5_b {d : ℝ × ℝ × ℝ → ℝ} (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w)
    (v : ℝ × ℝ × ℝ) {lam : ℝ} (hlam : 0 < lam) :
    bertrandOwnElasticity d (lam • v) = bertrandOwnElasticity d v := by
  unfold bertrandOwnElasticity
  rw [problem_7_5_b_partial hhom v hlam, hhom lam hlam v]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hlam.ne', one_mul]

/-- Feenstra, Problem 7.5(c), p. 252 (first part): if demand is `d(p, q, I) = φ(p, q) I`, the
elasticity `η` does not depend on expenditure `I ≠ 0`: it equals `-q φ_q/φ`. -/
theorem problem_7_5_c_income_free {d : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hd : ∀ w, d w = φ (w.1, w.2.1) * w.2.2) (p q : ℝ) {I : ℝ} (hI : I ≠ 0) :
    bertrandOwnElasticity d (p, q, I) =
      -(q * deriv (fun s => φ (p, s)) q) / φ (p, q) := by
  unfold bertrandOwnElasticity
  simp only [hd]
  rw [deriv_mul_const_field, ← mul_assoc, neg_div, neg_div, mul_div_mul_right _ _ hI]

/-- Feenstra, Problem 7.5(c), p. 252: with unit income elasticity, `d(p, q, I) = φ(p, q) I`,
(i) the income elasticity `(∂d/∂I)(I/d)` is one; and if moreover `d` is homogeneous of degree
zero, (ii) `η(p, q, I)` is a function of `q/p` alone (for `p > 0`, `I ≠ 0`). -/
theorem problem_7_5_c {d : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hd : ∀ w, d w = φ (w.1, w.2.1) * w.2.2) (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w) :
    (∀ p q I : ℝ, φ (p, q) ≠ 0 → I ≠ 0 → deriv (fun J => d (p, q, J)) I * I / d (p, q, I) = 1) ∧
      ∃ g : ℝ → ℝ, ∀ p q I : ℝ, 0 < p → I ≠ 0 → bertrandOwnElasticity d (p, q, I) = g (q / p) := by
  refine ⟨fun p q I hφ hI => ?_,
    ⟨fun r => bertrandOwnElasticity d (1, r, 1), fun p q I hp hI => ?_⟩⟩
  · simp only [hd]
    rw [deriv_const_mul_field', deriv_id'']
    field_simp
  · have hv : ((p, q, I) : ℝ × ℝ × ℝ) = p • ((1 : ℝ), q / p, I / p) := by
      simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
    rw [hv, problem_7_5_b hhom _ hp, problem_7_5_c_income_free hd 1 (q / p)
      (div_ne_zero hI hp.ne')]
    exact (problem_7_5_c_income_free hd 1 (q / p) one_ne_zero).symm

/-- Feenstra, Problem 7.7(a), p. 252: for home demand `d(q, p, I)` homogeneous of degree zero
with derivative `D` at `v = (q, p, I)` and partial derivatives `d_q = D(1,0,0)`,
`d_p = D(0,1,0)`, `d_I = D(0,0,1)`: `d_q q + d_p p + d_I I = 0`; with unit income elasticity
`d_I I/d = 1` and `η = -d_q q/d`, `d_p p/d = η - 1`. -/
theorem problem_7_7_a {d : ℝ × ℝ × ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {q p I : ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w) (hD : HasFDerivAt d D (q, p, I)) :
    D (1, 0, 0) * q + D (0, 1, 0) * p + D (0, 0, 1) * I = 0 ∧
      (d (q, p, I) ≠ 0 → D (0, 0, 1) * I / d (q, p, I) = 1 →
        D (0, 1, 0) * p / d (q, p, I) = -(D (1, 0, 0) * q) / d (q, p, I) - 1) := by
  have hhom' : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = μ ^ (0 : ℝ) * d w := fun μ hμ w => by
    rw [Real.rpow_zero, one_mul, hhom μ hμ w]
  have he := bertrand_euler hhom' hD
  have hsplit : ((q, p, I) : ℝ × ℝ × ℝ) =
      q • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        I • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul] at he
  simp only [smul_eq_mul, zero_mul] at he
  have h1 : D (1, 0, 0) * q + D (0, 1, 0) * p + D (0, 0, 1) * I = 0 := by linarith
  refine ⟨h1, fun hd0 hinc => ?_⟩
  have hI' : D (0, 0, 1) * I = d (q, p, I) := by
    rw [div_eq_one_iff_eq hd0] at hinc
    exact hinc
  field_simp
  linarith

/-- Feenstra, an instance of the demand hypotheses of Problems 7.5–7.7 (pp. 252–253):
`d(p, q, I) = I e^{-q/p}/q` is homogeneous of degree zero in `(p, q, I)` and of the unit-income
form `φ(p, q) I` with `φ(p, q) = e^{-q/p}/q`. -/
theorem bertrand_demand_example :
    (∀ μ : ℝ, 0 < μ → ∀ w : ℝ × ℝ × ℝ,
      (fun v : ℝ × ℝ × ℝ => v.2.2 * Real.exp (-(v.2.1 / v.1)) / v.2.1) (μ • w) =
        (fun v : ℝ × ℝ × ℝ => v.2.2 * Real.exp (-(v.2.1 / v.1)) / v.2.1) w) ∧
      ∀ w : ℝ × ℝ × ℝ, w.2.2 * Real.exp (-(w.2.1 / w.1)) / w.2.1 =
        (fun r : ℝ × ℝ => Real.exp (-(r.2 / r.1)) / r.2) (w.1, w.2.1) * w.2.2 := by
  refine ⟨fun μ hμ w => ?_, fun w => by ring⟩
  obtain ⟨p, q, I⟩ := w
  simp only [Prod.smul_mk, smul_eq_mul]
  rw [mul_div_mul_left _ _ hμ.ne', mul_assoc, mul_div_mul_left _ _ hμ.ne']

end Feenstra.TariffsDumping
