/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Estimating the zero-profit conditions (Feenstra, Ch. 4, pp. 124–130)

* (4.19)–(4.20): the long-run cost function (`lrCost`) under constant returns is output times
  unit cost, `C(w, Y) = Y c(w)` (`equation_4_20`).
* (4.21): with constant returns, profit maximisation at positive output forces `p = c`
  (`equation_4_21`).
* (4.22)–(4.23): dual total factor productivity (`dualTFP`) and the rearrangement
  `Δln p = −TFP + Σθ Δln w` (`equation_4_22`, `equation_4_23`). Footnote 20: with a translog
  unit cost, Hicks-neutral shift `a₀ᵗ` and cost shares averaged over the two years (Törnqvist),
  dual TFP measures the shift exactly, `TFP = −Δa₀` (`footnote_20_tornqvist`). This rests on the
  quadratic identity (`intermediateInputsQuadraticIdentity`).
* (4.25)–(4.26): replacing industry factor-price changes by their averages leaves the
  wage-differential term `εₙ` (`wageDifferentialTerm`, `equation_4_25`).
* (4.27)–(4.28): effective TFP, `ETFP = TFP − ε = Σθ·avg − Δln p` (`equation_4_27`), satisfies
  `Δln p = −ETFP + Σθ·avg` exactly (`equation_4_28`).
* Least squares: a solution of the normal equations minimises the sum of squared residuals
  (`zeroProfit_normalEq_isLeastSquares`). When the data fit exactly and the regressors have full
  column rank, least squares returns the true coefficients (`zeroProfit_exactFit`). So (4.28)
  estimated by OLS returns the average factor-price changes, with the ETFP coefficient
  constrained to −1 (`equation_4_28_ols`) or estimated freely (`equation_4_28_ols_free`).
* p. 128: OLS on (4.24) returns the average factor-price changes iff the error (4.26) is
  orthogonal to the cost shares (`equation_4_24_ols_iff`). With shares summing to one,
  orthogonality makes the errors sum to zero, so the book's "uncorrelated" is the same condition
  (`zeroProfit_orthogonal_sum_zero`).
* (4.29)–(4.30): OLS is additive in the dependent variable (`zeroProfit_normalEq_sum`). A
  constant regressed on shares that sum to one returns that constant for every factor
  (`zeroProfit_normalEq_const`). So the second-step coefficients of the two-step decomposition
  add up to the coefficients of (4.28), the average factor-price changes
  (`equation_4_30_additivity`).
-/

namespace Feenstra.IntermediateInputs

open Matrix Pointwise

/-- Feenstra, (4.19), p. 124: the long-run cost function, the least `w · v` over input vectors
`v ≥ 0` that can produce at least `Y` with the production function `F`. -/
noncomputable def lrCost {J : ℕ} (F : (Fin J → ℝ) → ℝ) (w : Fin J → ℝ) (Y : ℝ) : ℝ :=
  sInf {c | ∃ v : Fin J → ℝ, (∀ j, 0 ≤ v j) ∧ Y ≤ F v ∧ c = ∑ j, w j * v j}

/-- Feenstra, (4.20), p. 125: if the production function is linearly homogeneous, the cost
function is output times the unit-cost function: `C(w, Y) = Y c(w)` with `c(w) = C(w, 1)`. -/
theorem equation_4_20 {J : ℕ} {F : (Fin J → ℝ) → ℝ} (hF : ∀ s : ℝ, 0 < s → ∀ v, F (s • v) = s * F v)
    (w : Fin J → ℝ) {Y : ℝ} (hY : 0 < Y) : lrCost F w Y = Y * lrCost F w 1 := by
  unfold lrCost
  have e : {c | ∃ v : Fin J → ℝ, (∀ j, 0 ≤ v j) ∧ Y ≤ F v ∧ c = ∑ j, w j * v j} =
      Y • {c | ∃ v : Fin J → ℝ, (∀ j, 0 ≤ v j) ∧ 1 ≤ F v ∧ c = ∑ j, w j * v j} := by
    ext c
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨v, hv, hFv, rfl⟩
      refine ⟨∑ j, w j * (Y⁻¹ • v) j, ⟨Y⁻¹ • v, fun j => ?_, ?_, rfl⟩, ?_⟩
      · simpa using mul_nonneg (inv_nonneg.2 hY.le) (hv j)
      · rw [hF _ (inv_pos.2 hY), le_inv_mul_iff₀ hY]; simpa using hFv
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp
    · rintro ⟨c', ⟨v, hv, hFv, rfl⟩, rfl⟩
      refine ⟨Y • v, fun j => by simpa using mul_nonneg hY.le (hv j), ?_, ?_⟩
      · rw [hF _ hY]; nlinarith
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Real.sInf_smul_of_nonneg hY.le, smul_eq_mul]

/-- Feenstra, (4.21), p. 125: with constant returns, profit is `Y(p − c)`. If a positive output
`Y > 0` maximises it over `Y' ≥ 0`, price equals unit cost, `p = c`. -/
theorem equation_4_21 {p c Y : ℝ} (hY : 0 < Y)
    (hmax : ∀ Y' : ℝ, 0 ≤ Y' → p * Y' - Y' * c ≤ p * Y - Y * c) : p = c := by
  have h0 := hmax 0 le_rfl
  have h2 := hmax (2 * Y) (by positivity)
  have a : 0 ≤ Y * (p - c) := by nlinarith
  have b : Y * (p - c) ≤ 0 := by nlinarith
  have : Y * (p - c) = 0 := le_antisymm b a
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hY.ne'
  · linarith

/-- Feenstra, (4.22), p. 125: dual total factor productivity of an industry,
`TFP = Σⱼ θⱼ Δln wⱼ − Δln p`, the share-weighted change in factor prices less the change in the
product price. -/
def dualTFP {J : ℕ} (θ dlnw : Fin J → ℝ) (dlnp : ℝ) : ℝ := ∑ j, θ j * dlnw j - dlnp

/-- Feenstra, (4.22), p. 125: productivity growth is positive exactly when factor prices rise
by more (share-weighted) than the product price. -/
theorem equation_4_22 {J : ℕ} (θ dlnw : Fin J → ℝ) (dlnp : ℝ) :
    0 < dualTFP θ dlnw dlnp ↔ dlnp < ∑ j, θ j * dlnw j := by
  unfold dualTFP; constructor <;> intro h <;> linarith

/-- Feenstra, (4.23), p. 125: `Δln p = −TFP + Σⱼ θⱼ Δln wⱼ`. -/
theorem equation_4_23 {J : ℕ} (θ dlnw : Fin J → ℝ) (dlnp : ℝ) :
    dlnp = -dualTFP θ dlnw dlnp + ∑ j, θ j * dlnw j := by
  unfold dualTFP; ring

/-- The quadratic identity behind the Törnqvist index: for `f(x) = a₀ + Σaᵢxᵢ + ½ΣΣΓᵢⱼxᵢxⱼ`
with `Γ` symmetric and gradient `gᵢ(x) = aᵢ + Σⱼ Γᵢⱼ xⱼ`,
`f(x¹) − f(x⁰) = Σᵢ ½(gᵢ(x⁰) + gᵢ(x¹))(x¹ᵢ − x⁰ᵢ)`. -/
theorem intermediateInputsQuadraticIdentity {m : ℕ} (a : Fin m → ℝ) (Γ : Fin m → Fin m → ℝ)
    (hΓ : ∀ i j, Γ i j = Γ j i) (x0 x1 : Fin m → ℝ) :
    (∑ i, a i * x1 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x1 i * x1 j) -
        (∑ i, a i * x0 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x0 i * x0 j) =
      ∑ i, 1 / 2 * ((a i + ∑ j, Γ i j * x0 j) + (a i + ∑ j, Γ i j * x1 j)) * (x1 i - x0 i) := by
  have hcross : ∑ i, ∑ j, Γ i j * x0 j * x1 i = ∑ i, ∑ j, Γ i j * x1 j * x0 i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hΓ]; ring
  have hR : ∑ i, 1 / 2 * ((a i + ∑ j, Γ i j * x0 j) + (a i + ∑ j, Γ i j * x1 j)) *
      (x1 i - x0 i) = ∑ i, a i * (x1 i - x0 i) +
        1 / 2 * ∑ i, ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) =
        (∑ j, Γ i j * x0 j + ∑ j, Γ i j * x1 j) * (x1 i - x0 i) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hL : (∑ i, a i * x1 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x1 i * x1 j) -
        (∑ i, a i * x0 i + 1 / 2 * ∑ i, ∑ j, Γ i j * x0 i * x0 j) =
      ∑ i, a i * (x1 i - x0 i) + 1 / 2 * ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) := by
    have e1 : ∑ i, a i * (x1 i - x0 i) = ∑ i, a i * x1 i - ∑ i, a i * x0 i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) =
        ∑ i, ∑ j, Γ i j * x1 i * x1 j - ∑ i, ∑ j, Γ i j * x0 i * x0 j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  have hD : ∑ i, ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) =
      ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) := by
    have : ∑ i, ∑ j, Γ i j * (x0 j + x1 j) * (x1 i - x0 i) -
        ∑ i, ∑ j, Γ i j * (x1 i * x1 j - x0 i * x0 j) =
        ∑ i, ∑ j, Γ i j * x0 j * x1 i - ∑ i, ∑ j, Γ i j * x1 j * x0 i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hcross, sub_self] at this
    linarith
  rw [hL, hR, hD]

/-- Feenstra, footnote 20, p. 125: dual TFP with Törnqvist (two-year average) cost shares
measures a Hicks-neutral technology shift exactly. Suppose the log unit cost in year `t` is the
translog `a₀ᵗ + Σaᵢuᵢ + ½ΣΣΓᵢⱼuᵢuⱼ` in log factor prices `u` (`Γ` symmetric), zero profit holds
in both years (`ln pᵗ` equals it at `uᵗ`), and the shares are `θᵢ = ½(sᵢ(u⁰) + sᵢ(u¹))` with
`sᵢ(u) = aᵢ + ΣⱼΓᵢⱼuⱼ` (Shephard). Then `TFP = −(a₀¹ − a₀⁰)`; with no technical change it is
zero. -/
theorem footnote_20_tornqvist {J : ℕ} (a00 a01 : ℝ) (a : Fin J → ℝ) (Γ : Fin J → Fin J → ℝ)
    (hΓ : ∀ i j, Γ i j = Γ j i) (u0 u1 : Fin J → ℝ) {lp0 lp1 : ℝ}
    (h0 : lp0 = a00 + (∑ i, a i * u0 i + 1 / 2 * ∑ i, ∑ j, Γ i j * u0 i * u0 j))
    (h1 : lp1 = a01 + (∑ i, a i * u1 i + 1 / 2 * ∑ i, ∑ j, Γ i j * u1 i * u1 j)) :
    dualTFP (fun i => 1 / 2 * ((a i + ∑ j, Γ i j * u0 j) + (a i + ∑ j, Γ i j * u1 j)))
      (fun i => u1 i - u0 i) (lp1 - lp0) = -(a01 - a00) := by
  unfold dualTFP
  have q := intermediateInputsQuadraticIdentity a Γ hΓ u0 u1
  rw [h0, h1]
  simp only [mul_assoc] at q ⊢
  linarith

/-- Feenstra, (4.26), p. 128: the wage-differential term
`εₙ = Σⱼ θₙⱼ (Δln wₙⱼ − avgⱼ)`, the share-weighted gap between the industry's factor-price
changes and their manufacturing averages. -/
def wageDifferentialTerm {J : ℕ} (θ dlnw avg : Fin J → ℝ) : ℝ := ∑ j, θ j * (dlnw j - avg j)

/-- Feenstra, (4.25), p. 128: (4.23) rewritten with the average factor-price changes,
`Δln p = −TFP + Σⱼ θⱼ avgⱼ + ε`, with `ε` from (4.26). -/
theorem equation_4_25 {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) :
    dlnp = -dualTFP θ dlnw dlnp + ∑ j, θ j * avg j + wageDifferentialTerm θ dlnw avg := by
  unfold dualTFP wageDifferentialTerm
  have : ∑ j, θ j * (dlnw j - avg j) = ∑ j, θ j * dlnw j - ∑ j, θ j * avg j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

/-- Feenstra, (4.27), p. 128: effective TFP, `ETFP = TFP − ε`. -/
def effectiveTFP {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) : ℝ :=
  dualTFP θ dlnw dlnp - wageDifferentialTerm θ dlnw avg

/-- Feenstra, (4.27), p. 128: `ETFP = Σⱼ θⱼ avgⱼ − Δln p`. -/
theorem equation_4_27 {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) :
    effectiveTFP θ dlnw avg dlnp = ∑ j, θ j * avg j - dlnp := by
  unfold effectiveTFP
  have := equation_4_25 θ dlnw avg dlnp
  linarith

/-- Feenstra, (4.28), p. 129: `Δln p = −ETFP + Σⱼ θⱼ avgⱼ` holds exactly: no error term. -/
theorem equation_4_28 {J : ℕ} (θ dlnw avg : Fin J → ℝ) (dlnp : ℝ) :
    dlnp = -effectiveTFP θ dlnw avg dlnp + ∑ j, θ j * avg j := by
  rw [equation_4_27]; ring

/-- The sum of squared residuals of the regression of `y` on the columns of `X` with
coefficients `b`. -/
def zeroProfitSSR {N J : ℕ} (X : Matrix (Fin N) (Fin J) ℝ) (y : Fin N → ℝ) (b : Fin J → ℝ) : ℝ :=
  (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

/-- `b` is an ordinary least squares estimate: it minimises the sum of squared residuals. -/
def IsLeastSquares {N J : ℕ} (X : Matrix (Fin N) (Fin J) ℝ) (y : Fin N → ℝ) (b : Fin J → ℝ) :
    Prop :=
  ∀ b', zeroProfitSSR X y b ≤ zeroProfitSSR X y b'

/-- `b` solves the OLS normal equations `XᵀX b = Xᵀy`. -/
def IsNormalEq {N J : ℕ} (X : Matrix (Fin N) (Fin J) ℝ) (y : Fin N → ℝ) (b : Fin J → ℝ) : Prop :=
  Xᵀ *ᵥ (X *ᵥ b) = Xᵀ *ᵥ y

/-- A sum of squares is nonnegative. -/
theorem zeroProfit_dotProduct_self_nonneg {N : ℕ} (r : Fin N → ℝ) : 0 ≤ r ⬝ᵥ r :=
  Finset.sum_nonneg fun n _ => mul_self_nonneg (r n)

/-- A solution of the normal equations is a least-squares estimate:
`SSR(b') = SSR(b) + ‖X(b' − b)‖² ≥ SSR(b)`. -/
theorem zeroProfit_normalEq_isLeastSquares {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ}
    {y : Fin N → ℝ} {b : Fin J → ℝ} (h : IsNormalEq X y b) : IsLeastSquares X y b := by
  intro b'
  unfold zeroProfitSSR
  set r := y - X *ᵥ b
  set d := b' - b
  have hr : Xᵀ *ᵥ r = 0 := by
    simp only [r, mulVec_sub]; rw [h, sub_self]
  have e : y - X *ᵥ b' = r - X *ᵥ d := by
    simp only [r, d, mulVec_sub]; abel
  have horth : r ⬝ᵥ X *ᵥ d = 0 := by
    rw [dotProduct_mulVec, ← transpose_transpose X, vecMul_transpose, hr, zero_dotProduct]
  rw [e]
  clear_value r d
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, horth, dotProduct_comm (X *ᵥ d) r,
    horth]
  have := zeroProfit_dotProduct_self_nonneg (X *ᵥ d)
  linarith

/-- Exact fit: if `y = X b̄` exactly and `X` has full column rank (`b ↦ Xb` injective), the
least-squares estimates are exactly `b̄`, and the fit is perfect (`SSR = 0`). -/
theorem zeroProfit_exactFit {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ} {y : Fin N → ℝ}
    {bbar : Fin J → ℝ} (hy : y = X *ᵥ bbar) (hX : Function.Injective X.mulVec) (b : Fin J → ℝ) :
    (IsLeastSquares X y b ↔ b = bbar) ∧ zeroProfitSSR X y bbar = 0 := by
  have h0 : zeroProfitSSR X y bbar = 0 := by
    unfold zeroProfitSSR; rw [hy, sub_self, zero_dotProduct]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, h0⟩
  · have hle := h bbar
    rw [h0] at hle
    have hz : zeroProfitSSR X y b = 0 :=
      le_antisymm hle (zeroProfit_dotProduct_self_nonneg _)
    unfold zeroProfitSSR at hz
    rw [dotProduct_self_eq_zero, sub_eq_zero, hy] at hz
    exact hX hz.symm
  · intro b'
    rw [h, h0]
    exact zeroProfit_dotProduct_self_nonneg _

/-- Feenstra, (4.28), p. 129, estimated by OLS with the coefficient on ETFP constrained to −1:
regressing `Δln pₙ + ETFPₙ` on the cost shares `θₙ` (full column rank) returns exactly the
average factor-price changes, with a perfect fit. "When we properly estimate (4.28), we end up
with an identity." -/
theorem equation_4_28_ols {N J : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ) (dlnw : Fin N → Fin J → ℝ)
    (avg : Fin J → ℝ) (dlnp : Fin N → ℝ) (hΘ : Function.Injective Θ.mulVec) (b : Fin J → ℝ) :
    (IsLeastSquares Θ (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) b ↔
        b = avg) ∧
      zeroProfitSSR Θ (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) avg = 0 := by
  have hy : (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) = Θ *ᵥ avg := by
    funext n
    rw [equation_4_27]
    simp [mulVec, dotProduct]
  exact zeroProfit_exactFit hy hΘ b

/-- Feenstra, (4.28), p. 129 and Table 4.5 columns (4)–(5), with ETFP as a free regressor:
regressing `Δln pₙ` on `(ETFPₙ, θₙ)` (full column rank) returns exactly the coefficient −1 on
ETFP and the average factor-price changes on the cost shares. -/
theorem equation_4_28_ols_free {N J : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ)
    (dlnw : Fin N → Fin J → ℝ) (avg : Fin J → ℝ) (dlnp : Fin N → ℝ)
    (hX : Function.Injective (Matrix.of fun n (j : Fin (J + 1)) =>
      (Fin.cases (effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) (fun j' => Θ n j') j : ℝ)).mulVec)
    (b : Fin (J + 1) → ℝ) :
    IsLeastSquares (Matrix.of fun n (j : Fin (J + 1)) =>
        (Fin.cases (effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) (fun j' => Θ n j') j : ℝ)) dlnp b ↔
      b = Fin.cons (-1) avg := by
  refine (zeroProfit_exactFit ?_ hX b).1
  funext n
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
    Fin.cons_zero, Fin.cases_succ, Fin.cons_succ]
  have := equation_4_28 (Θ n) (dlnw n) avg (dlnp n)
  linarith

/-- With the dependent variable `y = X b̄ + ε`, a solution `b` of the normal equations equals
`b̄` iff the error is orthogonal to the regressors, `Xᵀε = 0` (`XᵀX` invertible). -/
theorem zeroProfit_normalEq_iff {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ} {y ε : Fin N → ℝ}
    {b bbar : Fin J → ℝ} (hy : y = X *ᵥ bbar + ε) (h : IsNormalEq X y b)
    (hX : Function.Injective (Xᵀ * X).mulVec) : b = bbar ↔ Xᵀ *ᵥ ε = 0 := by
  unfold IsNormalEq at h
  rw [hy, mulVec_add] at h
  constructor
  · rintro rfl
    have := h
    rw [left_eq_add] at this
    exact this
  · intro hε
    rw [hε, add_zero, mulVec_mulVec, mulVec_mulVec] at h
    exact hX h

/-- Feenstra, p. 128: OLS on (4.24) (TFP coefficient constrained to −1: regress `Δln pₙ + TFPₙ` on
the cost shares) returns the average actual factor-price changes iff the wage-differential
errors (4.26) are orthogonal to the cost shares. -/
theorem equation_4_24_ols_iff {N J : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ)
    (dlnw : Fin N → Fin J → ℝ) (avg : Fin J → ℝ) (dlnp : Fin N → ℝ) {b : Fin J → ℝ}
    (h : IsNormalEq Θ (fun n => dlnp n + dualTFP (Θ n) (dlnw n) (dlnp n)) b)
    (hΘ : Function.Injective (Θᵀ * Θ).mulVec) :
    b = avg ↔ Θᵀ *ᵥ (fun n => wageDifferentialTerm (Θ n) (dlnw n) avg) = 0 := by
  refine zeroProfit_normalEq_iff ?_ h hΘ
  funext n
  have := equation_4_25 (Θ n) (dlnw n) avg (dlnp n)
  simp only [Pi.add_apply, mulVec, dotProduct]
  linarith

/-- Feenstra, p. 128: when each industry's cost shares sum to one, errors orthogonal to the
shares (`Θᵀε = 0`) sum to zero, so orthogonality is the same as zero sample covariance with
every share ("uncorrelated"). -/
theorem zeroProfit_orthogonal_sum_zero {N J : ℕ} {Θ : Matrix (Fin N) (Fin J) ℝ}
    (hrow : ∀ n, ∑ j, Θ n j = 1) {ε : Fin N → ℝ} (h : Θᵀ *ᵥ ε = 0) : ∑ n, ε n = 0 := by
  have h1 : ∑ j, (Θᵀ *ᵥ ε) j = 0 := by rw [h]; simp
  simp only [mulVec, dotProduct, transpose_apply] at h1
  rw [Finset.sum_comm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul, hrow n, one_mul]

/-- Feenstra, (4.29)–(4.30), p. 129: OLS is additive in the dependent variable: solutions of
the normal equations for `yᵢ` add up to a solution for `Σ yᵢ`. -/
theorem zeroProfit_normalEq_sum {N J : ℕ} {ι : Type*} {X : Matrix (Fin N) (Fin J) ℝ}
    (s : Finset ι) {y : ι → Fin N → ℝ} {b : ι → Fin J → ℝ}
    (h : ∀ i ∈ s, IsNormalEq X (y i) (b i)) : IsNormalEq X (∑ i ∈ s, y i) (∑ i ∈ s, b i) := by
  unfold IsNormalEq at *
  rw [mulVec_sum, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl h

/-- Feenstra, p. 129: when each industry's cost shares sum to one, regressing a constant `c` on
the shares returns `c` for every factor (an exact fit). -/
theorem zeroProfit_normalEq_const {N J : ℕ} {X : Matrix (Fin N) (Fin J) ℝ}
    (hrow : ∀ n, ∑ j, X n j = 1) (c : ℝ) : IsNormalEq X (fun _ => c) (fun _ => c) := by
  unfold IsNormalEq
  congr 1
  funext n
  simp [mulVec, dotProduct, ← Finset.sum_mul, hrow n]

/-- Feenstra, (4.29)–(4.30), pp. 129–130, the two-step decomposition adds up. The first step
splits `yₙ = Δln pₙ + ETFPₙ` into a constant `α₀`, the fitted pieces `α̂ₛΔzₛₙ` (`ys s`) and a
residual `u`. The second step regresses each piece on the cost shares (coefficients `bs s` and
`bu`; the constant returns `α₀`). With full column rank, the pieces' coefficients add up to the
coefficients of (4.28), which are the average factor-price changes. -/
theorem equation_4_30_additivity {N J S : ℕ} (Θ : Matrix (Fin N) (Fin J) ℝ)
    (dlnw : Fin N → Fin J → ℝ) (avg : Fin J → ℝ) (dlnp : Fin N → ℝ)
    (hrow : ∀ n, ∑ j, Θ n j = 1) (hΘ : Function.Injective (Θᵀ * Θ).mulVec) (α0 : ℝ)
    (ys : Fin S → Fin N → ℝ) (u : Fin N → ℝ)
    (hdec : (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) =
      (fun _ => α0) + ∑ s, ys s + u)
    (bs : Fin S → Fin J → ℝ) (bu : Fin J → ℝ) (hbs : ∀ s, IsNormalEq Θ (ys s) (bs s))
    (hbu : IsNormalEq Θ u bu) : (fun _ => α0) + ∑ s, bs s + bu = avg := by
  have hy : (fun n => dlnp n + effectiveTFP (Θ n) (dlnw n) avg (dlnp n)) = Θ *ᵥ avg := by
    funext n
    rw [equation_4_27]
    simp [mulVec, dotProduct]
  have h1 : IsNormalEq Θ ((fun _ => α0) + ∑ s, ys s + u) ((fun _ => α0) + ∑ s, bs s + bu) := by
    have hc := zeroProfit_normalEq_const hrow α0
    have hsum := zeroProfit_normalEq_sum Finset.univ fun s _ => hbs s
    unfold IsNormalEq at *
    simp only [mulVec_add]
    rw [hc, hsum, hbu]
  rw [← hdec, hy] at h1
  unfold IsNormalEq at h1
  rw [mulVec_mulVec, mulVec_mulVec] at h1
  exact hΘ h1

/-- Non-vacuity of the rank and adding-up hypotheses used above: with `N = J` industries whose
cost-share matrix is the identity (each industry uses one factor), the shares sum to one in each
industry and both `Θ` and `ΘᵀΘ` are injective. -/
theorem zeroProfit_hyps_instance (J : ℕ) :
    (∀ n, ∑ j, (1 : Matrix (Fin J) (Fin J) ℝ) n j = 1) ∧
      Function.Injective (1 : Matrix (Fin J) (Fin J) ℝ).mulVec ∧
      Function.Injective ((1 : Matrix (Fin J) (Fin J) ℝ)ᵀ * 1).mulVec := by
  refine ⟨fun n => by simp [Matrix.one_apply], fun x y h => ?_, fun x y h => ?_⟩
  · simpa using h
  · simpa using h

end Feenstra.IntermediateInputs
