/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.CESMultiproduct

/-!
# Quality choice under a voluntary export restraint (Feenstra, Ch. 8, pp. 267–271)

The foreign firm's exports are limited, `∑ᵢ cᵢ = ∑ᵢ dᵢ/f(zᵢ) ≤ X̄`, with multiplier `λ`.

* `verExports`, `equation_8_11`: the Lagrangian equals `∑ᵢ (qᵢ − (gᵢ + λ)/f(zᵢ))dᵢ + λX̄`.
* `equation_8_12_min`: optimal characteristics minimise `(gᵢ + λ)/f`; `equation_8_12`: the
  first-order condition `(1/f)∂f/∂z = (1/(gᵢ + λ))∂gᵢ/∂z`.
* `equation_8_13`: the linear system from totally differentiating (8.12),
  `H·dz/dλ = ∇g/(g + λ)²` with positive definite `H`, gives `dz/dλ = H⁻¹∇g/(g + λ)²`.
* `equation_8_14`: with `∇f = κ∇g` (`κ > 0`, from (8.12)) and `∇g ≠ 0`, `df/dλ = ∇f·dz/dλ > 0`;
  `equation_8_14_needs_gradient`: without `∂g/∂z ≠ 0` the inequality can fail (an instance where
  the optimal characteristics, hence quality, do not move with `λ`).
* `equation_8_4_prime`, `equation_8_4_prime_min`: under an ad valorem tariff the profit is
  `∑ (qᵢ/(1 + τ) − gᵢ/f)dᵢ` and optimal characteristics still minimise `gᵢ/f`, as in (8.5).
* `equation_8_15`: in the CES case the prices `pᵢ = μ(gᵢ + λ)` satisfy the first-order
  conditions of (8.11) (this is the content of Problem 8.4).
* `ver_priceRatio_falls`, `ver_washingtonApples`, `ver_adValorem_relative_unchanged`
  (pp. 269–270): the same dollar increase lowers the relative price of the dearer good, and with
  homothetic demand shifts demand towards it; an ad valorem tariff changes neither.
* `ver_envelope`, `equation_8_16`, `equation_8_16_smallest_for_highest`: by the envelope theorem
  `d ln qᵢ/dλ = d ln μ/dλ + μ/pᵢ`, smallest for the highest-priced products.
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι : Type*} [Fintype ι]

/-- Feenstra, p. 267: the firm's exports `∑ᵢ cᵢ = ∑ᵢ dᵢ/f(zᵢ)` (with `fz i = f(zᵢ)`). -/
noncomputable def verExports (dv fz : ι → ℝ) : ℝ := ∑ i, dv i / fz i

/-- Feenstra, (8.11), p. 268: the Lagrangian of the VER problem combines into
`∑ᵢ (qᵢ − (gᵢ + λ)/f(zᵢ))dᵢ + λX̄`. -/
theorem equation_8_11 (q gz fz dv : ι → ℝ) (lam Xbar : ℝ) :
    ∑ i, (q i - gz i / fz i) * dv i + lam * (Xbar - verExports dv fz) =
      ∑ i, (q i - (gz i + lam) / fz i) * dv i + lam * Xbar := by
  unfold verExports
  rw [mul_sub, Finset.mul_sum]
  have : ∑ i, (q i - (gz i + lam) / fz i) * dv i =
      ∑ i, (q i - gz i / fz i) * dv i - ∑ i, lam * (dv i / fz i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- Feenstra, p. 268: maximising (8.11) over characteristics (with `q` chosen at the same time and
positive demands), each `zᵢ` minimises `(gᵢ(z) + λ)/f(z)`. -/
theorem equation_8_12_min {Z : Type*} {d : (ι → ℝ) → ι → ℝ} {f : Z → ℝ} {g : ι → Z → ℝ}
    {lam : ℝ} {q : ι → ℝ} {z : ι → Z}
    (hmax : ∀ z' : ι → Z, ∑ i, (q i - (g i (z' i) + lam) / f (z' i)) * d q i ≤
      ∑ i, (q i - (g i (z i) + lam) / f (z i)) * d q i)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) :
    (g i (z i) + lam) / f (z i) ≤ (g i w + lam) / f w :=
  quality_characteristics_min (r := fun j q => q j) (κ := fun j x => (g j x + lam) / f x)
    hmax hd i w

/-- Feenstra, (8.12), p. 268: at an interior minimum of `(g + λ)/f` (with `f > 0`, `g + λ > 0`),
`(1/f(z))·∂f/∂z = (1/(g(z) + λ))·∂g/∂z`. -/
theorem equation_8_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {f' g' : StrongDual ℝ E} {z : E} {lam : ℝ}
    (hmin : IsLocalMin (fun x => (g x + lam) / f x) z)
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hfz : 0 < f z) (hgz : 0 < g z + lam) :
    (1 / f z) • f' = (1 / (g z + lam)) • g' :=
  equation_8_5 (g := fun x => g x + lam) hmin hf (hg.add_const lam) hfz hgz

/-- Feenstra, (8.13), p. 268: totally differentiating (8.12) gives the linear system
`H·(dz/dλ) = ∇g/(g + λ)²`, `H` the Hessian of `ln(g + λ) − ln f`; when `H` is positive definite
(second-order condition) `dz/dλ = H⁻¹∇g/(g + λ)²`. -/
theorem equation_8_13 {K : Type*} [Fintype K] [DecidableEq K] {H : Matrix K K ℝ}
    (hH : H.PosDef) {v gradg : K → ℝ} {gl : ℝ}
    (hsys : H.mulVec v = (1 / gl ^ 2) • gradg) :
    v = H⁻¹.mulVec ((1 / gl ^ 2) • gradg) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).1 hH.isUnit
  rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec]

/-- Feenstra, (8.14), p. 268: if `H` is positive definite, `H·(dz/dλ) = ∇g/(g + λ)²` and, by
(8.12), `∇f = κ∇g` with `κ > 0`, then quality rises with the multiplier,
`df/dλ = ∇f·(dz/dλ) > 0`, provided `∇g ≠ 0`. -/
theorem equation_8_14 {K : Type*} [Fintype K] {H : Matrix K K ℝ} (hH : H.PosDef)
    {v gradf gradg : K → ℝ} {gl κ : ℝ} (hgl : gl ≠ 0) (hκ : 0 < κ)
    (hsys : H.mulVec v = (1 / gl ^ 2) • gradg) (hprop : gradf = κ • gradg) (hg : gradg ≠ 0) :
    0 < gradf ⬝ᵥ v := by
  have hc : 0 < 1 / gl ^ 2 := by positivity
  have hv : v ≠ 0 := by
    rintro rfl
    rw [Matrix.mulVec_zero] at hsys
    exact hg (by
      have := congrArg (fun w => (gl ^ 2) • w) hsys.symm
      simp only [smul_smul, smul_zero] at this
      rwa [show gl ^ 2 * (1 / gl ^ 2) = 1 by field_simp, one_smul] at this)
  have hq := hH.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hq
  have hg' : gradg = gl ^ 2 • H.mulVec v := by
    rw [hsys, smul_smul, show gl ^ 2 * (1 / gl ^ 2) = 1 by field_simp, one_smul]
  rw [hprop, hg', smul_dotProduct, smul_dotProduct, dotProduct_comm, smul_eq_mul, smul_eq_mul]
  positivity

/-- Feenstra, (8.14), p. 268: the strict inequality needs `∂g/∂z ≠ 0`. With `g(z) = 1 + (z − 1)²`
and `f(z) = 2 − (z − 1)²`, `z = 1` minimises `(g + λ)/f` for every `λ ≥ 0` (and the second-order
condition holds strictly), `g'(1) = 0`, so the optimal quality `f(1) = 2` does not change with
`λ`: `df/dλ = 0`. -/
theorem equation_8_14_needs_gradient :
    (∀ lam : ℝ, 0 ≤ lam → ∀ z : ℝ, 0 < 2 - (z - 1) ^ 2 →
      (1 + (1 - 1) ^ 2 + lam) / (2 - (1 - 1) ^ 2) ≤ (1 + (z - 1) ^ 2 + lam) / (2 - (z - 1) ^ 2)) ∧
      HasDerivAt (fun z : ℝ => 1 + (z - 1) ^ 2) 0 1 ∧
      HasDerivAt (fun _ : ℝ => (2 : ℝ) - (1 - 1) ^ 2) 0 0 := by
  refine ⟨fun lam hlam z hz => ?_, ?_, hasDerivAt_const _ _⟩
  · rw [div_le_div_iff₀ (by norm_num) hz]
    nlinarith [sq_nonneg (z - 1), mul_nonneg hlam (sq_nonneg (z - 1))]
  · have := ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2 |>.const_add 1
    convert this using 1 <;> norm_num

/-- Feenstra, (8.4′), p. 269: with an ad valorem tariff `τ` the profit
`∑ (pᵢ/(1 + τ) − gᵢ)cᵢ` equals `∑ (qᵢ/(1 + τ) − gᵢ/f(zᵢ))dᵢ`. -/
theorem equation_8_4_prime (p gz fz dv : ι → ℝ) (τ : ℝ) (hf : ∀ i, fz i ≠ 0) :
    ∑ i, (p i / (1 + τ) - gz i) * (dv i / fz i) =
      ∑ i, ((p i / fz i) / (1 + τ) - gz i / fz i) * dv i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (1 + τ) 0 with h | h
  · simp [h]; field_simp [hf i]
  · field_simp [hf i]

/-- Feenstra, p. 269: under an ad valorem tariff the characteristics condition (8.5) is
unchanged: optimal characteristics minimise `gᵢ/f` whatever `τ`. -/
theorem equation_8_4_prime_min {Z : Type*} {d : (ι → ℝ) → ι → ℝ} {f : Z → ℝ}
    {g : ι → Z → ℝ} {τ : ℝ} {q : ι → ℝ} {z : ι → Z}
    (hmax : ∀ z' : ι → Z, ∑ i, (q i / (1 + τ) - g i (z' i) / f (z' i)) * d q i ≤
      ∑ i, (q i / (1 + τ) - g i (z i) / f (z i)) * d q i)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) : g i (z i) / f (z i) ≤ g i w / f w :=
  quality_characteristics_min (r := fun j q => q j / (1 + τ)) (κ := fun j x => g j x / f x)
    hmax hd i w

/-- Feenstra, (8.15), p. 269 (Problem 8.4): with CES demands, the prices `pᵢ = μ(gᵢ(zᵢ) + λ)`,
with `μ` the markup from (8.8)–(8.9), satisfy the first-order conditions of the Lagrangian (8.11):
its derivative in each own quality-adjusted price `qᵢ = pᵢ/f(zᵢ)` is zero. -/
theorem equation_8_15 [DecidableEq ι] {σ I μ lam Xbar : ℝ} {a p gz fz : ι → ℝ} {F : Finset ι}
    {i : ι} (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hfz : ∀ i, 0 < fz i) (hp : ∀ i, 0 < p i)
    (hI : I ≠ 0) (hμ0 : μ ≠ 0)
    (hμ : (μ - 1) / μ *
      (σ + (1 - σ) * ∑ j ∈ F, (p j / fz j) * cesDemand σ a I (fun k => p k / fz k) j / I) = 1)
    (hprice : ∀ j ∈ F, p j = μ * (gz j + lam)) :
    HasDerivAt
      (fun t => ∑ j ∈ F, (Function.update (fun k => p k / fz k) i t j - (gz j + lam) / fz j) *
        cesDemand σ a I (Function.update (fun k => p k / fz k) i t) j + lam * Xbar)
      0 (p i / fz i) := by
  have h := equation_8_10 (g := fun j => gz j + lam) hi ha hfz hp hI hμ0 hμ hprice
  simpa using h.add_const (lam * Xbar)

/-- Feenstra, p. 269: with `g₁ > g₂ > 0` and `λ > 0`, the specific increase lowers the relative
price of the dearer good: `μ'(g₁ + λ)/(μ'(g₂ + λ)) < μg₁/(μg₂)` for any markups `μ, μ' > 0`. -/
theorem ver_priceRatio_falls {g1 g2 lam μ μ' : ℝ} (h2 : 0 < g2) (h12 : g2 < g1) (hlam : 0 < lam)
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    μ' * (g1 + lam) / (μ' * (g2 + lam)) < μ * g1 / (μ * g2) := by
  rw [mul_div_mul_left _ _ hμ'.ne', mul_div_mul_left _ _ hμ.ne',
    div_lt_div_iff₀ (by linarith) h2]
  nlinarith

/-- Feenstra, "Washington apples", p. 270: with two goods and homothetic utility, relative demand
`d₁/d₂ = h(q₁/q₂)` with `h` decreasing. Holding characteristics fixed, the VER prices
`μ'(gᵢ + λ)` lower `q₁/q₂` and so raise `d₁/d₂`: demand shifts to the higher-quality good. -/
theorem ver_washingtonApples {h : ℝ → ℝ} (hh : StrictAnti h) {g1 g2 f1 f2 lam μ μ' : ℝ}
    (h2 : 0 < g2) (h12 : g2 < g1) (hlam : 0 < lam) (hμ : 0 < μ) (hμ' : 0 < μ') (hf1 : 0 < f1)
    (hf2 : 0 < f2) :
    h ((μ * g1 / f1) / (μ * g2 / f2)) < h ((μ' * (g1 + lam) / f1) / (μ' * (g2 + lam) / f2)) := by
  apply hh
  have e : ∀ x y : ℝ, (x / f1) / (y / f2) = (x / y) * (f2 / f1) := fun x y => by
    field_simp
  rw [e, e]
  exact mul_lt_mul_of_pos_right (ver_priceRatio_falls h2 h12 hlam hμ hμ') (div_pos hf2 hf1)

/-- Feenstra, p. 270: an ad valorem tariff scales both prices by `1 + τ`, leaving the relative
price, and so relative demand `h(q₁/q₂)`, unchanged. -/
theorem ver_adValorem_relative_unchanged (h : ℝ → ℝ) {q1 q2 τ : ℝ} (hτ : 1 + τ ≠ 0) :
    h ((1 + τ) * q1 / ((1 + τ) * q2)) = h (q1 / q2) := by
  rw [mul_div_mul_left _ _ hτ]

/-- Feenstra, envelope theorem, p. 270: if `m(λ) = min_z (g(z) + λ)/f(z)` is attained at `z₀` when
`λ = λ₀` (so `m(λ) ≤ (g(z₀) + λ)/f(z₀)` for all `λ`, with equality at `λ₀`) and `m` is
differentiable at `λ₀`, then `m'(λ₀) = 1/f(z₀)`: the characteristics can be held fixed. -/
theorem ver_envelope {m : ℝ → ℝ} {gz fz lam0 m' : ℝ} (hmin : ∀ lam, m lam ≤ (gz + lam) / fz)
    (heq : m lam0 = (gz + lam0) / fz) (hm : HasDerivAt m m' lam0) : m' = 1 / fz := by
  have hloc : IsLocalMin (fun lam => (gz + lam) / fz - m lam) lam0 :=
    Filter.Eventually.of_forall fun lam => by
      simp only [heq, sub_self, sub_nonneg]; exact hmin lam
  have hd : HasDerivAt (fun lam => (gz + lam) / fz - m lam) (1 / fz - m') lam0 := by
    have := ((hasDerivAt_id lam0).const_add gz).div_const fz
    exact this.sub hm
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra, (8.16), p. 270: with `qᵢ(λ) = μ(λ)·m(λ)` (from (8.15)), `m` the minimised
`(gᵢ + λ)/f` and `m'(λ₀) = 1/f(zᵢ)` (`ver_envelope`),
`d ln qᵢ/dλ = d ln μ/dλ + 1/(gᵢ + λ) = d ln μ/dλ + μ/pᵢ`, where `pᵢ = μ(gᵢ + λ)`. -/
theorem equation_8_16 {μ m : ℝ → ℝ} {gz fz lam0 μ' : ℝ} (hfz : 0 < fz) (hgl : 0 < gz + lam0)
    (hμpos : 0 < μ lam0) (hμ : HasDerivAt μ μ' lam0) (hmin : ∀ lam, m lam ≤ (gz + lam) / fz)
    (heq : m lam0 = (gz + lam0) / fz) {m' : ℝ} (hm : HasDerivAt m m' lam0) :
    HasDerivAt (fun lam => Real.log (μ lam * m lam))
      (μ' / μ lam0 + μ lam0 / (μ lam0 * (gz + lam0))) lam0 := by
  have hm' := ver_envelope hmin heq hm
  have hmpos : 0 < m lam0 := by rw [heq]; positivity
  have h := (hμ.mul hm).log (mul_pos hμpos hmpos).ne'
  convert h using 1
  rw [Pi.mul_apply, hm', heq]
  field_simp

/-- Feenstra, p. 271: the second term `μ/pᵢ` of (8.16) is smallest for the highest-priced
products. -/
theorem equation_8_16_smallest_for_highest {μ p1 p2 : ℝ} (hμ : 0 < μ) (h2 : 0 < p2)
    (h12 : p2 < p1) : μ / p1 < μ / p2 :=
  div_lt_div_of_pos_left hμ h2 h12

end Feenstra.QuotasSubsidies
