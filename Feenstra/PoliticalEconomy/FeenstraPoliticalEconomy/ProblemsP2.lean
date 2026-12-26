/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.TwoCountry
import Mathlib.Probability.Moments.Variance

/-!
# Problem 9.4 and Empirical Exercise 9.2 (Feenstra, Ch. 9, pp. 336–337)

* `problem_9_4`: from `m(p^w τ) = x*(p^w/τ*)` with `m' < 0 < x*'`, the four inequalities (9.22):
  `∂p^w/∂τ < 0 < ∂p/∂τ` and `∂p^w/∂τ* > 0 > ∂p*/∂τ*` (from `equation_9_22_tau` and
  `equation_9_22_tauStar`).
* Empirical Exercise 9.2 (the analytic part of the hint): `empiricalExercise_9_2_taylor` (for the
  quadratic `f(α, β) = [(α - β) - (ᾱ - β̄)]²` the second-order Taylor expansion about the means is
  exact, with `f_αα = f_ββ = 2`, `f_αβ = -2`); `empiricalExercise_9_2_variance`
  (`var(α - β) = σ_α² + σ_β² - 2 cov(α, β)`, from Mathlib's `variance_sub`);
  `empiricalExercise_9_2_alpha_gradient` (for `α = a/(σ - 1)`, recovered from the coefficients
  `a = α(σ - 1)` and `σ`, the partial derivatives used in the delta-method variance).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology MeasureTheory ProbabilityTheory

/-- Feenstra, Problem 9.4, p. 336: the world price `p^w(τ, τ*)` defined by
`m(p^w τ) = x*(p^w/τ*)`, with `m' < 0` and `x*' > 0`, satisfies the inequalities (9.22):
`∂p^w/∂τ < 0`, `∂p/∂τ = p^w + τ ∂p^w/∂τ > 0`, `∂p^w/∂τ* > 0` and
`∂p*/∂τ* = (τ* ∂p^w/∂τ* - p^w)/τ*² < 0`. -/
theorem problem_9_4 {m xs : ℝ → ℝ} {pw : ℝ → ℝ → ℝ} {τ τs m' x' a b : ℝ}
    (hclear1 : ∀ᶠ s in 𝓝 τ, m (pw s τs * s) = xs (pw s τs / τs))
    (hclear2 : ∀ᶠ s in 𝓝 τs, m (pw τ s * τ) = xs (pw τ s / s))
    (ha : HasDerivAt (fun s => pw s τs) a τ) (hb : HasDerivAt (fun s => pw τ s) b τs)
    (hm : HasDerivAt m m' (pw τ τs * τ)) (hx : HasDerivAt xs x' (pw τ τs / τs))
    (hm' : m' < 0) (hx' : 0 < x') (hpw : 0 < pw τ τs) (hτ : 0 < τ) (hτs : 0 < τs) :
    a < 0 ∧ 0 < pw τ τs + τ * a ∧ 0 < b ∧ (b * τs - pw τ τs * 1) / τs ^ 2 < 0 := by
  obtain ⟨-, h1, h2⟩ :=
    equation_9_22_tau (P := fun s => pw s τs) hclear1 ha hm hx hm' hx' hpw hτ hτs
  obtain ⟨-, h3, h4⟩ :=
    equation_9_22_tauStar (Q := fun s => pw τ s) hclear2 hb hm hx hm' hx' hpw hτ hτs
  exact ⟨h1, h2, h3, h4⟩

/-- Feenstra, Empirical Exercise 9.2 (hint), p. 337: for `f(α, β) = [(α - β) - (ᾱ - β̄)]²` the
second-order Taylor expansion about `(ᾱ, β̄)` is exact: `f(ᾱ, β̄) = f_α = f_β = 0` there and
`f = ½ f_αα (α - ᾱ)² + ½ f_ββ (β - β̄)² + f_αβ (α - ᾱ)(β - β̄)` with `f_αα = f_ββ = 2`,
`f_αβ = -2`. -/
theorem empiricalExercise_9_2_taylor (α β αbar βbar : ℝ) :
    ((α - β) - (αbar - βbar)) ^ 2 =
      1 / 2 * 2 * (α - αbar) ^ 2 + 1 / 2 * 2 * (β - βbar) ^ 2 + (-2) * (α - αbar) * (β - βbar) := by
  ring

/-- Feenstra, Empirical Exercise 9.2 (hint), p. 337: `var(α - β) = σ_α² + σ_β² - 2 cov(α, β)` for
square-integrable estimators (Mathlib's `variance_sub`). -/
theorem empiricalExercise_9_2_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ] = Var[X; μ] + Var[Y; μ] - 2 * cov[X, Y; μ] := by
  rw [variance_sub hX hY]
  ring

/-- Feenstra, Empirical Exercise 9.2, p. 337: `α` is recovered from the Table 9.1 coefficients
`a = α(σ - 1)` and `σ` as `α = a/(σ - 1)`. Its partial derivatives are `∂α/∂a = 1/(σ - 1)` and
`∂α/∂σ = -a/(σ - 1)²`, so the delta-method variance is
`σ_a²/(σ - 1)² + a² σ_σ²/(σ - 1)⁴ - 2 a cov(a, σ)/(σ - 1)³`. -/
theorem empiricalExercise_9_2_alpha_gradient {a σ va vs c : ℝ} (hσ : σ ≠ 1) :
    HasDerivAt (fun x => x / (σ - 1)) (1 / (σ - 1)) a ∧
    HasDerivAt (fun s => a / (s - 1)) (-a / (σ - 1) ^ 2) σ ∧
    (1 / (σ - 1)) ^ 2 * va + (-a / (σ - 1) ^ 2) ^ 2 * vs +
        2 * (1 / (σ - 1)) * (-a / (σ - 1) ^ 2) * c =
      va / (σ - 1) ^ 2 + a ^ 2 * vs / (σ - 1) ^ 4 - 2 * a * c / (σ - 1) ^ 3 := by
  have h1 : σ - 1 ≠ 0 := sub_ne_zero.2 hσ
  refine ⟨?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using (hasDerivAt_id' a).div_const (σ - 1)
  · have h := ((hasDerivAt_id' σ).sub_const 1).inv h1
    have h2 := h.const_mul a
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp
  · field_simp
    ring

end Feenstra.PoliticalEconomy
