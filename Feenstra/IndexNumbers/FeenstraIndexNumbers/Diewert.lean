/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.Formulas
import FeenstraIndexNumbers.QuadraticIdentity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The quadratic unit cost and Diewert's Theorem 1

Feenstra, Appendix A, "Constant Technology", pp. 414–415: the quadratic production function
`(qᵀAq)^{1/2}`, its footnote 2, the dual unit cost `c(p) = (pᵀBp)^{1/2}`, and
**Theorem 1 (Diewert 1976)**, (A.10): the Fisher index is exact for this unit cost.

* `diewertQuadForm`, `diewertQuadraticCost` (`c(p) = (pᵀBp)^{1/2}`), `diewertShephardQuantity`
  (`q = y ∇c(p) = y Bp / c(p)`, Shephard's lemma).
* `diewertQuadraticCost_hasDerivAt_line`: `Bp / c(p)` is the gradient of `c` (so the Shephard
  quantities are the cost-minimising demands); `diewertShephard_spend`: `p·q = y c(p)`.
* `theorem_1`: Feenstra (A.10), `c(p¹)/c(p⁰) = P_F`, for every symmetric `B`.
* `diewertQuadratic_bounds_of_reverseCS`: under the reverse Cauchy–Schwarz inequality
  `(p⁰ᵀBp⁰)(p¹ᵀBp¹) ≤ (p⁰ᵀBp¹)²` (the condition for `c` to be concave between the two price
  vectors), the bounds (A.9) `P_P ≤ c(p¹)/c(p⁰) ≤ P_L` hold;
  `diewertQuadratic_reverseCS_instance`: such a `B` with positive prices and quantities.
* `diewertQuadratic_bounds_reversed_of_posSemidef`: for positive semidefinite `B` (a convex `c`)
  the bounds are reversed, `P_L ≤ c(p¹)/c(p⁰) ≤ P_P`;
  `equation_A_9_quadratic_printed_false`: so (A.9) fails for `B = I`, while (A.10) still holds.
* `footnote_2_inconsistent`, `footnote_2_printed_false`: the three conditions of footnote 2,
  p. 414, cannot hold together for a linearly homogeneous `f`;
  `footnote_2_corrected`: the choice `A = f f_qq + f_q f_qᵀ` matches `f`, `f_q` and `f_qq`.
-/

namespace Feenstra.IndexNumbers

variable {ι : Type*} [Fintype ι]

/-- The bilinear form `xᵀBy = ∑ᵢ ∑ⱼ Bᵢⱼ xᵢ yⱼ`. -/
def diewertQuadForm (B : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * x i * y j

/-- Feenstra, p. 414: the quadratic unit-cost function `c(p) = (pᵀBp)^{1/2}`. -/
noncomputable def diewertQuadraticCost (B : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  Real.sqrt (diewertQuadForm B p p)

/-- Shephard's lemma for the quadratic unit cost: the cost-minimising inputs for output `y` are
`q = y ∇c(p)`, with `∇c(p) = Bp / c(p)`. -/
noncomputable def diewertShephardQuantity (B : ι → ι → ℝ) (y : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  y * (∑ j, B i j * p j) / diewertQuadraticCost B p

/-- The bilinear form is symmetric when `B` is. -/
lemma diewertQuadForm_comm {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) (x y : ι → ℝ) :
    diewertQuadForm B x y = diewertQuadForm B y x := by
  unfold diewertQuadForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB j i]
  ring

/-- The quadratic form is twice the quadratic `translogQuadratic 0 0 B`. -/
lemma diewertQuadForm_eq_translogQuadratic (B : ι → ι → ℝ) (p : ι → ℝ) :
    diewertQuadForm B p p = 2 * translogQuadratic 0 (fun _ => 0) B p := by
  unfold diewertQuadForm translogQuadratic
  simp

/-- Spending on the Shephard quantities at prices `p'`: `p'·q = y (p'ᵀBp)/c(p)`. -/
lemma diewertShephard_sum (B : ι → ι → ℝ) (y : ℝ) (p p' : ι → ℝ) :
    ∑ i, diewertShephardQuantity B y p i * p' i =
      y * diewertQuadForm B p' p / diewertQuadraticCost B p := by
  unfold diewertShephardQuantity diewertQuadForm
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Feenstra (A.7) for the quadratic cost: at its own prices the Shephard quantities cost
`p·q = y c(p)`. -/
theorem diewertShephard_spend (B : ι → ι → ℝ) (y : ℝ) (p : ι → ℝ)
    (hp : 0 < diewertQuadForm B p p) :
    ∑ i, diewertShephardQuantity B y p i * p i = y * diewertQuadraticCost B p := by
  rw [diewertShephard_sum]
  unfold diewertQuadraticCost
  have hs : 0 < Real.sqrt (diewertQuadForm B p p) := Real.sqrt_pos.mpr hp
  rw [div_eq_iff hs.ne', mul_assoc, Real.mul_self_sqrt hp.le]

/-- Feenstra, p. 414: `∇c(p) = Bp / c(p)` is the gradient of `c(p) = (pᵀBp)^{1/2}` (symmetric
`B`, `pᵀBp > 0`): the derivative of `t ↦ c(p + te)` at `0` is `(Bp)ᵀe / c(p)`. -/
theorem diewertQuadraticCost_hasDerivAt_line {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (p e : ι → ℝ) (hp : 0 < diewertQuadForm B p p) :
    HasDerivAt (fun t : ℝ => diewertQuadraticCost B (fun k => p k + t * e k))
      ((∑ i, (∑ j, B i j * p j) * e i) / diewertQuadraticCost B p) 0 := by
  have hq := translogQuadratic_hasDerivAt_line 0 (fun _ => 0) B hB p e
  have h2 := hq.const_mul 2
  have hfun : (fun t : ℝ => diewertQuadForm B (fun k => p k + t * e k)
      (fun k => p k + t * e k)) =
      fun t => 2 * translogQuadratic 0 (fun _ => 0) B (fun k => p k + t * e k) := by
    funext t
    exact diewertQuadForm_eq_translogQuadratic B _
  have h0 : diewertQuadForm B (fun k => p k + (0 : ℝ) * e k)
      (fun k => p k + (0 : ℝ) * e k) ≠ 0 := by
    simpa using hp.ne'
  rw [← hfun] at h2
  have hs := h2.sqrt h0
  unfold diewertQuadraticCost
  convert hs using 1
  · simp only [zero_mul, add_zero]
    unfold translogQuadraticGrad
    simp only [zero_add]
    field_simp

/-- The Laspeyres index on Shephard quantities: `P_L = (p¹ᵀBp⁰)/(p⁰ᵀBp⁰)`. -/
lemma diewertShephard_laspeyres (B : ι → ι → ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (p₀ p₁ q₁ : ι → ℝ)
    (hc₀ : 0 < diewertQuadForm B p₀ p₀) :
    laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀) q₁ =
      diewertQuadForm B p₁ p₀ / diewertQuadForm B p₀ p₀ := by
  unfold laspeyres
  rw [diewertShephard_sum, diewertShephard_sum]
  have hs : 0 < diewertQuadraticCost B p₀ := Real.sqrt_pos.mpr hc₀
  field_simp

/-- The Paasche index on Shephard quantities: `P_P = (p¹ᵀBp¹)/(p⁰ᵀBp¹)`. -/
lemma diewertShephard_paasche (B : ι → ι → ℝ) {y₁ : ℝ} (hy₁ : y₁ ≠ 0) (p₀ p₁ q₀ : ι → ℝ)
    (hc₁ : 0 < diewertQuadForm B p₁ p₁) :
    paasche p₀ p₁ q₀ (diewertShephardQuantity B y₁ p₁) =
      diewertQuadForm B p₁ p₁ / diewertQuadForm B p₀ p₁ := by
  unfold paasche
  rw [diewertShephard_sum, diewertShephard_sum]
  have hs : 0 < diewertQuadraticCost B p₁ := Real.sqrt_pos.mpr hc₁
  field_simp

/-- **Theorem 1 (Diewert 1976)**, Feenstra (A.10), p. 414: if the unit cost is the quadratic
`c(p) = (pᵀBp)^{1/2}` with `B` symmetric and the observed inputs are cost-minimising,
`qᵗ = yᵗ ∇c(pᵗ)` (Shephard's lemma), then `c(p¹)/c(p⁰) = P_F(p⁰, p¹, q⁰, q¹)`. The hypothesis
`p⁰·q¹ > 0` holds when prices and quantities are strictly positive, as in the book. -/
theorem theorem_1 {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) {p₀ p₁ : ι → ℝ} {y₀ y₁ : ℝ}
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hc₀ : 0 < diewertQuadForm B p₀ p₀)
    (hc₁ : 0 < diewertQuadForm B p₁ p₁)
    (hspend : 0 < ∑ i, diewertShephardQuantity B y₁ p₁ i * p₀ i) :
    diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ =
      fisher p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) := by
  have hs₁ : 0 < diewertQuadraticCost B p₁ := Real.sqrt_pos.mpr hc₁
  have hX : 0 < diewertQuadForm B p₀ p₁ := by
    rw [diewertShephard_sum] at hspend
    have h := mul_pos hspend hs₁
    rw [div_mul_cancel₀ _ hs₁.ne'] at h
    exact pos_of_mul_pos_right h hy₁.le
  unfold fisher
  rw [diewertShephard_laspeyres B hy₀.ne' p₀ p₁ _ hc₀,
    diewertShephard_paasche B hy₁.ne' p₀ p₁ _ hc₁, diewertQuadForm_comm hB p₁ p₀]
  rw [show diewertQuadForm B p₀ p₁ / diewertQuadForm B p₀ p₀ *
      (diewertQuadForm B p₁ p₁ / diewertQuadForm B p₀ p₁) =
      diewertQuadForm B p₁ p₁ / diewertQuadForm B p₀ p₀ by field_simp]
  unfold diewertQuadraticCost
  rw [Real.sqrt_div' _ hc₀.le]

/-- Expansion of the quadratic form along a line: `(x + ty)ᵀB(x + ty)`. -/
lemma diewertQuadForm_line {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) (x y : ι → ℝ) (t : ℝ) :
    diewertQuadForm B (fun k => x k + t * y k) (fun k => x k + t * y k) =
      diewertQuadForm B y y * (t * t) + 2 * diewertQuadForm B x y * t +
        diewertQuadForm B x x := by
  have hc := diewertQuadForm_comm hB y x
  have h : diewertQuadForm B (fun k => x k + t * y k) (fun k => x k + t * y k) =
      diewertQuadForm B x x + t * diewertQuadForm B x y + t * diewertQuadForm B y x +
        t ^ 2 * diewertQuadForm B y y := by
    unfold diewertQuadForm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, hc]
  ring

/-- Cauchy–Schwarz for a positive semidefinite symmetric form:
`(xᵀBy)² ≤ (xᵀBx)(yᵀBy)`. -/
lemma diewertQuadForm_cauchySchwarz {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (hpsd : ∀ x, 0 ≤ diewertQuadForm B x x) (x y : ι → ℝ) :
    diewertQuadForm B x y ^ 2 ≤ diewertQuadForm B x x * diewertQuadForm B y y := by
  have h := discrim_le_zero (fun t => by
    rw [← diewertQuadForm_line hB x y t]
    exact hpsd _)
  unfold discrim at h
  nlinarith

/-- Feenstra (A.9) for the quadratic unit cost, corrected: if the reverse Cauchy–Schwarz
inequality `(p⁰ᵀBp⁰)(p¹ᵀBp¹) ≤ (p⁰ᵀBp¹)²` holds (which is what concavity of `c` between `p⁰`
and `p¹` requires, the case of a valid cost function), the Shephard quantities give
`P_P ≤ c(p¹)/c(p⁰) ≤ P_L`. -/
theorem diewertQuadratic_bounds_of_reverseCS {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    {p₀ p₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hc₀ : 0 < diewertQuadForm B p₀ p₀) (hc₁ : 0 < diewertQuadForm B p₁ p₁)
    (hX : 0 < diewertQuadForm B p₀ p₁)
    (hRCS : diewertQuadForm B p₀ p₀ * diewertQuadForm B p₁ p₁ ≤ diewertQuadForm B p₀ p₁ ^ 2) :
    paasche p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) ≤
        diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ∧
      diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ≤
        laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) := by
  rw [diewertShephard_laspeyres B hy₀.ne' p₀ p₁ _ hc₀,
    diewertShephard_paasche B hy₁.ne' p₀ p₁ _ hc₁, diewertQuadForm_comm hB p₁ p₀]
  unfold diewertQuadraticCost
  set X := diewertQuadForm B p₀ p₁
  have e₀ := Real.sq_sqrt hc₀.le
  have e₁ := Real.sq_sqrt hc₁.le
  set c₀ := Real.sqrt (diewertQuadForm B p₀ p₀)
  set c₁ := Real.sqrt (diewertQuadForm B p₁ p₁)
  have hs₀ : 0 < c₀ := Real.sqrt_pos.mpr hc₀
  have hs₁ : 0 < c₁ := Real.sqrt_pos.mpr hc₁
  have hcc : c₀ * c₁ ≤ X := by
    have h : (c₀ * c₁) ^ 2 ≤ X ^ 2 := by rw [mul_pow, e₀, e₁]; exact hRCS
    exact (pow_le_pow_iff_left₀ (mul_pos hs₀ hs₁).le hX.le two_ne_zero).mp h
  rw [← e₀, ← e₁]
  constructor
  · rw [div_le_div_iff₀ hX hs₀]
    nlinarith
  · rw [div_le_div_iff₀ hs₀ (pow_pos hs₀ 2)]
    nlinarith

/-- Feenstra (A.9) fails for a convex quadratic: if `B` is positive semidefinite (so that
`c(p) = (pᵀBp)^{1/2}` is a seminorm, convex rather than concave), the Shephard quantities give
the reversed bounds `P_L ≤ c(p¹)/c(p⁰) ≤ P_P`. -/
theorem diewertQuadratic_bounds_reversed_of_posSemidef {B : ι → ι → ℝ}
    (hB : ∀ i j, B i j = B j i) (hpsd : ∀ x, 0 ≤ diewertQuadForm B x x)
    {p₀ p₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hc₀ : 0 < diewertQuadForm B p₀ p₀) (hc₁ : 0 < diewertQuadForm B p₁ p₁)
    (hX : 0 < diewertQuadForm B p₀ p₁) :
    laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) ≤
        diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ∧
      diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ≤
        paasche p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) := by
  have hCS := diewertQuadForm_cauchySchwarz hB hpsd p₀ p₁
  rw [diewertShephard_laspeyres B hy₀.ne' p₀ p₁ _ hc₀,
    diewertShephard_paasche B hy₁.ne' p₀ p₁ _ hc₁, diewertQuadForm_comm hB p₁ p₀]
  unfold diewertQuadraticCost
  set X := diewertQuadForm B p₀ p₁
  have e₀ := Real.sq_sqrt hc₀.le
  have e₁ := Real.sq_sqrt hc₁.le
  set c₀ := Real.sqrt (diewertQuadForm B p₀ p₀)
  set c₁ := Real.sqrt (diewertQuadForm B p₁ p₁)
  have hs₀ : 0 < c₀ := Real.sqrt_pos.mpr hc₀
  have hs₁ : 0 < c₁ := Real.sqrt_pos.mpr hc₁
  have hcc : X ≤ c₀ * c₁ := by
    have h : X ^ 2 ≤ (c₀ * c₁) ^ 2 := by rw [mul_pow, e₀, e₁]; exact hCS
    exact (pow_le_pow_iff_left₀ hX.le (mul_pos hs₀ hs₁).le two_ne_zero).mp h
  rw [← e₀, ← e₁]
  constructor
  · rw [div_le_div_iff₀ (pow_pos hs₀ 2) hs₀]
    nlinarith
  · rw [div_le_div_iff₀ hs₀ hX]
    nlinarith

/-- The identity matrix on two goods. -/
def diewertIdentityTwo : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

/-- Feenstra, p. 414, missing hypothesis: the book offers `c(p) = (pᵀBp)^{1/2}` as a unit cost for
any symmetric (invertible) `B`, so that (A.9) would apply. This is false: for `B = I` (positive
definite), `p⁰ = (1, 2)`, `p¹ = (2, 1)`, `y⁰ = y¹ = 1`, the Shephard quantities are positive
but `P_P = 5/4 > c(p¹)/c(p⁰) = 1`. (Theorem 1, `theorem_1`, still gives `P_F = 1`.) -/
theorem equation_A_9_quadratic_printed_false :
    ¬ ∀ (B : Fin 2 → Fin 2 → ℝ), (∀ i j, B i j = B j i) → ∀ (p₀ p₁ : Fin 2 → ℝ) (y₀ y₁ : ℝ),
      (∀ i, 0 < p₀ i) → (∀ i, 0 < p₁ i) → 0 < y₀ → 0 < y₁ →
      0 < diewertQuadForm B p₀ p₀ → 0 < diewertQuadForm B p₁ p₁ →
      (∀ i, 0 < diewertShephardQuantity B y₀ p₀ i) →
      (∀ i, 0 < diewertShephardQuantity B y₁ p₁ i) →
      paasche p₀ p₁ (diewertShephardQuantity B y₀ p₀) (diewertShephardQuantity B y₁ p₁) ≤
          diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ∧
        diewertQuadraticCost B p₁ / diewertQuadraticCost B p₀ ≤
          laspeyres p₀ p₁ (diewertShephardQuantity B y₀ p₀)
            (diewertShephardQuantity B y₁ p₁) := by
  intro h
  have hB : ∀ i j, diewertIdentityTwo i j = diewertIdentityTwo j i := by
    intro i j
    unfold diewertIdentityTwo
    rcases eq_or_ne i j with hij | hij
    · simp [hij]
    · simp [hij, hij.symm]
  have q00 : diewertQuadForm diewertIdentityTwo ![1, 2] ![1, 2] = 5 := by
    simp [diewertQuadForm, diewertIdentityTwo, Fin.sum_univ_two]; norm_num
  have q11 : diewertQuadForm diewertIdentityTwo ![2, 1] ![2, 1] = 5 := by
    simp [diewertQuadForm, diewertIdentityTwo, Fin.sum_univ_two]; norm_num
  have q01 : diewertQuadForm diewertIdentityTwo ![1, 2] ![2, 1] = 4 := by
    simp [diewertQuadForm, diewertIdentityTwo, Fin.sum_univ_two]; norm_num
  have hpos : ∀ (p : Fin 2 → ℝ), (∀ i, 0 < p i) → 0 < diewertQuadForm diewertIdentityTwo p p →
      ∀ i, 0 < diewertShephardQuantity diewertIdentityTwo 1 p i := by
    intro p hp hc i
    unfold diewertShephardQuantity diewertQuadraticCost
    have hs : 0 < Real.sqrt (diewertQuadForm diewertIdentityTwo p p) := Real.sqrt_pos.mpr hc
    have hrow : ∑ j, diewertIdentityTwo i j * p j = p i := by
      unfold diewertIdentityTwo
      simp
    rw [hrow, one_mul]
    exact div_pos (hp i) hs
  have hp₀ : ∀ i, (0 : ℝ) < ![1, 2] i := by
    intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) < ![2, 1] i := by
    intro i; fin_cases i <;> norm_num
  have hc₀ : 0 < diewertQuadForm diewertIdentityTwo ![1, 2] ![1, 2] := by rw [q00]; norm_num
  have hc₁ : 0 < diewertQuadForm diewertIdentityTwo ![2, 1] ![2, 1] := by rw [q11]; norm_num
  have h1 := (h diewertIdentityTwo hB ![1, 2] ![2, 1] 1 1 hp₀ hp₁ one_pos one_pos hc₀ hc₁
    (hpos _ hp₀ hc₀) (hpos _ hp₁ hc₁)).1
  rw [diewertShephard_paasche _ one_ne_zero _ _ _ hc₁, q11, q01] at h1
  unfold diewertQuadraticCost at h1
  rw [q00, q11, div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'] at h1
  norm_num at h1

/-- The symmetric matrix `[[1, 2], [2, 1]]` (one positive and one negative eigenvalue). -/
def diewertLorentzTwo : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 2

/-- Non-vacuity of `diewertQuadratic_bounds_of_reverseCS`: with `B = [[1, 2], [2, 1]]`,
`p⁰ = (1, 1)`, `p¹ = (1, 2)` all hypotheses hold (`6 · 13 ≤ 9²`) and the Shephard quantities are
positive; hence `P_P ≤ c(p¹)/c(p⁰) ≤ P_L` there. -/
theorem diewertQuadratic_reverseCS_instance :
    (∀ i j, diewertLorentzTwo i j = diewertLorentzTwo j i) ∧
      0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] ∧
      0 < diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] ∧
      0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] ∧
      diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] *
          diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] ≤
        diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] ^ 2 ∧
      (∀ i, 0 < diewertShephardQuantity diewertLorentzTwo 1 ![1, 1] i) ∧
      (∀ i, 0 < diewertShephardQuantity diewertLorentzTwo 1 ![1, 2] i) ∧
      paasche ![1, 1] ![1, 2] (diewertShephardQuantity diewertLorentzTwo 1 ![1, 1])
          (diewertShephardQuantity diewertLorentzTwo 1 ![1, 2]) ≤
        diewertQuadraticCost diewertLorentzTwo ![1, 2] /
          diewertQuadraticCost diewertLorentzTwo ![1, 1] ∧
      diewertQuadraticCost diewertLorentzTwo ![1, 2] /
          diewertQuadraticCost diewertLorentzTwo ![1, 1] ≤
        laspeyres ![1, 1] ![1, 2] (diewertShephardQuantity diewertLorentzTwo 1 ![1, 1])
          (diewertShephardQuantity diewertLorentzTwo 1 ![1, 2]) := by
  have hB : ∀ i j, diewertLorentzTwo i j = diewertLorentzTwo j i := by
    intro i j
    unfold diewertLorentzTwo
    rcases eq_or_ne i j with hij | hij
    · simp [hij]
    · simp [hij, hij.symm]
  have q00 : diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] = 6 := by
    simp [diewertQuadForm, diewertLorentzTwo, Fin.sum_univ_two]; norm_num
  have q11 : diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] = 13 := by
    simp [diewertQuadForm, diewertLorentzTwo, Fin.sum_univ_two]; norm_num
  have q01 : diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] = 9 := by
    simp [diewertQuadForm, diewertLorentzTwo, Fin.sum_univ_two]; norm_num
  have hc₀ : 0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] := by rw [q00]; norm_num
  have hc₁ : 0 < diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] := by rw [q11]; norm_num
  have hX : 0 < diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] := by rw [q01]; norm_num
  have hR : diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 1] *
      diewertQuadForm diewertLorentzTwo ![1, 2] ![1, 2] ≤
      diewertQuadForm diewertLorentzTwo ![1, 1] ![1, 2] ^ 2 := by
    rw [q00, q11, q01]; norm_num
  have hpos : ∀ (p : Fin 2 → ℝ), (∀ i, 0 < ∑ j, diewertLorentzTwo i j * p j) →
      0 < diewertQuadForm diewertLorentzTwo p p →
      ∀ i, 0 < diewertShephardQuantity diewertLorentzTwo 1 p i := by
    intro p hp hc i
    unfold diewertShephardQuantity diewertQuadraticCost
    rw [one_mul]
    exact div_pos (hp i) (Real.sqrt_pos.mpr hc)
  have hrow₀ : ∀ i, 0 < ∑ j, diewertLorentzTwo i j * (![1, 1] : Fin 2 → ℝ) j := by
    intro i; fin_cases i <;> norm_num [diewertLorentzTwo, Fin.sum_univ_two]
  have hrow₁ : ∀ i, 0 < ∑ j, diewertLorentzTwo i j * (![1, 2] : Fin 2 → ℝ) j := by
    intro i; fin_cases i <;> norm_num [diewertLorentzTwo, Fin.sum_univ_two]
  obtain ⟨b1, b2⟩ := diewertQuadratic_bounds_of_reverseCS hB one_pos one_pos hc₀ hc₁ hX hR
  exact ⟨hB, hc₀, hc₁, hX, hR, hpos _ hrow₀ hc₀, hpos _ hrow₁ hc₁, b1, b2⟩

/-- Feenstra, footnote 2, p. 414, is inconsistent. Let `f` be linearly homogeneous with value
`v = f(q*) > 0`, gradient `g = f_q(q*)` and Hessian `H = f_qq(q*)`; Euler's theorem gives
`gᵀq* = v` and (the gradient being homogeneous of degree zero) `H q* = 0`. Then no `A` satisfies
the footnote's three conditions `(q*ᵀAq*)^{1/2} = f(q*)`, `Aq* = f_q(q*)`, `A = f_qq(q*)`. -/
theorem footnote_2_inconsistent {v : ℝ} (hv : 0 < v) {g qs : ι → ℝ} {H : ι → ι → ℝ}
    (hEuler : ∑ i, g i * qs i = v) (hEuler' : ∀ i, ∑ j, H i j * qs j = 0) :
    ¬ ∃ A : ι → ι → ℝ, Real.sqrt (diewertQuadForm A qs qs) = v ∧
      (∀ i, ∑ j, A i j * qs j = g i) ∧ A = H := by
  rintro ⟨A, -, hgrad, rfl⟩
  have hg : ∀ i, g i = 0 := fun i => (hgrad i).symm.trans (hEuler' i)
  simp only [hg, zero_mul, Finset.sum_const_zero] at hEuler
  linarith

/-- Feenstra, footnote 2, p. 414, as printed is false: for `f(q) = (q₁q₂)^{1/2}` at
`q* = (1, 1)` (value `1`, gradient `(1/2, 1/2)`, Hessian `[[-1/4, 1/4], [1/4, -1/4]]`) the
Euler relations hold but no `A` meets the three conditions. -/
theorem footnote_2_printed_false :
    ¬ ∀ (v : ℝ) (g qs : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ), 0 < v →
      ∑ i, g i * qs i = v → (∀ i, ∑ j, H i j * qs j = 0) →
      ∃ A : Fin 2 → Fin 2 → ℝ, Real.sqrt (diewertQuadForm A qs qs) = v ∧
        (∀ i, ∑ j, A i j * qs j = g i) ∧ A = H := by
  intro h
  have hE : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![1, 1] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  have hE' : ∀ i, ∑ j, (![![-1 / 4, 1 / 4], ![1 / 4, -1 / 4]] : Fin 2 → Fin 2 → ℝ) i j *
      (![1, 1] : Fin 2 → ℝ) j = 0 := by
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  exact footnote_2_inconsistent one_pos hE hE' (h _ _ _ _ one_pos hE hE')

/-- Diewert's corrected choice for footnote 2: `A = f(q*) f_qq(q*) + f_q(q*) f_q(q*)ᵀ`. -/
def diewertFootnoteMatrix (v : ℝ) (g : ι → ℝ) (H : ι → ι → ℝ) (i j : ι) : ℝ :=
  v * H i j + g i * g j

/-- Feenstra, footnote 2, p. 414, corrected: with `A = v H + g gᵀ` (`v = f(q*)`, `g = f_q(q*)`,
`H = f_qq(q*)` symmetric, Euler relations `gᵀq* = v`, `Hq* = 0`), the quadratic
`F(q) = (qᵀAq)^{1/2}` matches `f` to the second order at `q*`: `F(q*) = v`; its gradient
`Aq*/F(q*)` is `g` (and the directional derivative of `F` at `q*` along `e` is `gᵀe`); and its
Hessian `A/F − (Aq*)(Aq*)ᵀ/F³` is `H`. -/
theorem footnote_2_corrected {v : ℝ} (hv : 0 < v) {g qs : ι → ℝ} {H : ι → ι → ℝ}
    (hH : ∀ i j, H i j = H j i)
    (hEuler : ∑ i, g i * qs i = v) (hEuler' : ∀ i, ∑ j, H i j * qs j = 0) :
    diewertQuadraticCost (diewertFootnoteMatrix v g H) qs = v ∧
      (∀ i, (∑ j, diewertFootnoteMatrix v g H i j * qs j) /
        diewertQuadraticCost (diewertFootnoteMatrix v g H) qs = g i) ∧
      (∀ e : ι → ℝ, HasDerivAt
        (fun t : ℝ => diewertQuadraticCost (diewertFootnoteMatrix v g H)
          (fun k => qs k + t * e k)) (∑ i, g i * e i) 0) ∧
      (∀ i j, diewertFootnoteMatrix v g H i j /
          diewertQuadraticCost (diewertFootnoteMatrix v g H) qs -
        (∑ k, diewertFootnoteMatrix v g H i k * qs k) *
          (∑ k, diewertFootnoteMatrix v g H j k * qs k) /
          diewertQuadraticCost (diewertFootnoteMatrix v g H) qs ^ 3 = H i j) := by
  set A := diewertFootnoteMatrix v g H
  have hA : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A, diewertFootnoteMatrix, hH i j]
    ring
  have hAq : ∀ i, ∑ j, A i j * qs j = v * g i := by
    intro i
    have h : ∑ j, A i j * qs j = v * ∑ j, H i j * qs j + g i * ∑ j, g j * qs j := by
      simp only [A, diewertFootnoteMatrix, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, hEuler' i, hEuler]
    ring
  have hQ : diewertQuadForm A qs qs = v ^ 2 := by
    have h : diewertQuadForm A qs qs = ∑ i, qs i * ∑ j, A i j * qs j := by
      unfold diewertQuadForm
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    simp only [hAq]
    rw [show ∑ i, qs i * (v * g i) = v * ∑ i, g i * qs i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hEuler]
    ring
  have hc : diewertQuadraticCost A qs = v := by
    unfold diewertQuadraticCost
    rw [hQ, Real.sqrt_sq hv.le]
  refine ⟨hc, fun i => ?_, fun e => ?_, fun i j => ?_⟩
  · rw [hAq, hc]
    field_simp
  · have hd := diewertQuadraticCost_hasDerivAt_line hA qs e (by rw [hQ]; positivity)
    convert hd using 1
    rw [hc]
    simp only [hAq]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · rw [hAq, hAq, hc]
    simp only [A, diewertFootnoteMatrix]
    field_simp
    ring

end Feenstra.IndexNumbers
