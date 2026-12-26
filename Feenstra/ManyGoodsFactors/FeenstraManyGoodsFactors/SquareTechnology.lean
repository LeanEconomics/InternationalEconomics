/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraManyGoodsFactors.Univalence
import FeenstraManyGoodsFactors.GDPFunction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The same number of goods and factors

Feenstra, *Advanced International Trade*, Chapter 3, pp. 67–69 ("Same Number of Goods and
Factors"). Unit-cost functions `cᵢ(w)`, `i = 1, …, N`, of `N` factor prices, with
`aᵢⱼ(w) = ∂cᵢ/∂wⱼ`.

* Factor intensity reversal: proportional factor-requirement columns make `A` singular
  (`factorIntensityReversal_det_zero`), and proportionality in just two factors already makes a
  `2 × 2` principal minor vanish, violating (3.5)/(3.6) (`factorIntensityReversal_minor_zero`).
* (3.5)/(3.6) for `N = 2`: the P-matrix condition is `a₁₁ > 0`, `a₂₂ > 0`, `det A > 0`
  (`univalenceIsPMatrix_fin_two_iff`).
* **Lemma (Samuelson 1953–54; Nikaido 1972), factor price insensitivity**, p. 68:
  `factorPriceInsensitivity` (via the Gale–Nikaido theorem `univalence_galeNikaido`): if the
  Jacobian of `c` is a P-matrix at every `w ≫ 0`, the zero-profit equations (3.1) have at most one
  solution `w ≫ 0`. The printed lemma also asserts existence for every `p ≫ 0`; that is false
  (`factorPriceInsensitivity_printed_false`, a Leontief technology satisfying (3.5) and (3.6)).
* Euler's theorem for a unit-cost function (`gdp_euler`) and (3.7): GDP is `∑ⱼ wⱼ Vⱼ`
  (`equation_3_7`), with `∂²G/∂V∂V = 0` when `w` depends on `p` only
  (`equation_3_7_secondDeriv`).
* The `N × N` factor price equalization theorem (`factorPriceEqualization_square`) and the FPE
  hyper-parallelogram (`fpeSet_eq_image_box`).
* (3.10): `Y = A⁻¹ V` (`equation_3_10`).
-/

namespace Feenstra.ManyGoodsFactors

open Matrix Finset Filter Topology

/-- Feenstra, p. 67: a **factor intensity reversal** — at some factor prices the factor
requirements of two industries are proportional, `aₖ = λ aᵢ` — makes the matrix `A` singular. -/
theorem factorIntensityReversal_det_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {i k : Fin N}
    (hik : i ≠ k) (lam : ℝ) (hprop : ∀ j, A j k = lam * A j i) : A.det = 0 := by
  have hcol : A.updateCol k (lam • fun j => A j i) = A := by
    ext j l
    by_cases hl : l = k
    · subst hl
      simp [hprop]
    · simp [updateCol_ne hl]
  rw [← hcol, det_updateCol_smul]
  have : (A.updateCol k fun j => A j i).det = 0 := by
    apply det_zero_of_column_eq hik
    intro j
    simp [updateCol_ne hik]
  rw [this, mul_zero]

/-- Feenstra, p. 67: a factor intensity reversal in just two factors. If the requirements of
factors `1, 2` in industries `1, 2` are proportional, the `2 × 2` minor of (3.5)/(3.6) vanishes, so
the strict condition (3.6) fails even if `A` itself is nonsingular. -/
theorem factorIntensityReversal_minor_zero (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) (h₁ : a₂₁ = lam * a₁₁)
    (h₂ : a₂₂ = lam * a₁₂) : (!![a₁₁, a₂₁; a₁₂, a₂₂] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  rw [det_fin_two_of, h₁, h₂]
  ring

/-- Feenstra (3.5)/(3.6), p. 68, for `N = 2`: a `2 × 2` matrix is a P-matrix if and only if its
diagonal entries and its determinant are positive. -/
theorem univalenceIsPMatrix_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    univalenceIsPMatrix A ↔ 0 < A 0 0 ∧ 0 < A 1 1 ∧ 0 < A.det := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h {0}
      rw [det_fin_two] at this
      simpa [univalenceMask] using this
    · have := h {1}
      rw [det_fin_two] at this
      simpa [univalenceMask] using this
    · have := h Finset.univ
      rw [det_fin_two] at this ⊢
      simpa [univalenceMask] using this
  · rintro ⟨h0, h1, hd⟩ S
    rw [det_fin_two] at hd ⊢
    simp only [univalenceMask, of_apply]
    by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S <;>
      simp [h0S, h1S, h0, h1, hd]

/-- **Lemma (Samuelson 1953–54; Nikaido 1972): factor price insensitivity**, Feenstra p. 68, in
the Gale–Nikaido form. Let `N = M` and let the unit-cost map `c = (c₁, …, c_N)` be differentiable
at every `w ≫ 0` with Jacobian `A(w) = [∂cᵢ/∂wⱼ]` a P-matrix (all principal minors positive).
Then for any prices `p` the zero-profit conditions (3.1) `p = c(w)` have at most one solution
`w ≫ 0`, so factor prices are a function `w(p)` of goods prices alone. -/
theorem factorPriceInsensitivity {N : ℕ} {c : (Fin N → ℝ) → Fin N → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hc : ∀ w, (∀ j, 0 < w j) → HasFDerivAt c (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p w w' : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (hzp : gdpZeroProfit (fun i w => c w i) p w) (hzp' : gdpZeroProfit (fun i w => c w i) p w') :
    w = w' := by
  have hinj := univalence_galeNikaido (I := fun _ => Set.Ioi (0 : ℝ))
    (fun _ => Set.ordConnected_Ioi) (F := c) (F' := c')
    (fun x hx => hc x fun j => hx j (Set.mem_univ j))
    (fun x hx => hP x fun j => hx j (Set.mem_univ j))
  refine hinj (fun j _ => hw j) (fun j _ => hw' j) ?_
  funext i
  have h1 : p i = c w i := hzp i
  have h2 : p i = c w' i := hzp' i
  rw [← h1, ← h2]

/-- The Leontief technology `c₁(w) = w₁`, `c₂(w) = 2w₁ + w₂`: unit costs are linear with
nonnegative input coefficients (so nondecreasing, concave and homogeneous of degree one). -/
def fpiLeontief (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![w 0, 2 * w 0 + w 1]

/-- The Leontief technology's input-coefficient matrix `[aᵢⱼ] = [[1, 0], [2, 1]]` is a P-matrix and
its leading principal minors are both `1`, so (3.5) holds and (3.6) holds with `b = B = 1`. -/
theorem fpiLeontief_conditions :
    univalenceIsPMatrix (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
      (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      ∀ w, fpiLeontief w = (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by
  refine ⟨(univalenceIsPMatrix_fin_two_iff _).2 ⟨by simp, by simp, by simp [det_fin_two]⟩,
    by simp, by simp [det_fin_two], fun w => ?_⟩
  funext i
  fin_cases i <;> simp [fpiLeontief, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Correction to the Lemma (Samuelson; Nikaido)**, p. 68: the printed lemma says that under
(3.6) the equations (3.1) have a unique solution `w ≫ 0` for *all* `p ≫ 0`. Existence fails: for the
Leontief technology `fpiLeontief` (which satisfies (3.5), (3.6) and the P-matrix condition) the
prices `p = (1, 1)` are not the unit costs of any `w ≫ 0` (they would need `w₂ = -1`). Only
uniqueness (`factorPriceInsensitivity`) holds in general. -/
theorem factorPriceInsensitivity_printed_false :
    ¬ ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) → ∃ w : Fin 2 → ℝ, (∀ j, 0 < w j) ∧
      gdpZeroProfit (fun i w => fpiLeontief w i) p w := by
  intro h
  obtain ⟨w, hw, hzp⟩ := h (fun _ => 1) fun _ => one_pos
  have h0 := hzp 0
  have h1 := hzp 1
  simp [fpiLeontief] at h0 h1
  linarith [hw 1]

/-- The derivative `w ↦ A w` of the Leontief unit costs `fpiLeontief`. -/
noncomputable def fpiLeontiefDeriv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ))

/-- **Non-vacuity of the factor price insensitivity lemma.** For the Leontief technology
`fpiLeontief`, with constant derivative `w ↦ A w`, the hypotheses of `factorPriceInsensitivity`
hold: `c` is differentiable everywhere and its Jacobian is the P-matrix `A = [[1, 0], [2, 1]]`. -/
theorem factorPriceInsensitivity_instance :
    (∀ w : Fin 2 → ℝ, (∀ j, 0 < w j) → HasFDerivAt fpiLeontief fpiLeontiefDeriv w) ∧
    ∀ w : Fin 2 → ℝ, (∀ j, 0 < w j) →
      univalenceIsPMatrix (univalenceJacobian fpiLeontiefDeriv) := by
  obtain ⟨hP, -, -, hc⟩ := fpiLeontief_conditions
  refine ⟨fun w _ => ?_, fun w _ => ?_⟩
  · have : fpiLeontief = fpiLeontiefDeriv := by
      funext v
      rw [hc v]
      simp [fpiLeontiefDeriv]
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt _
  · have hJ : univalenceJacobian fpiLeontiefDeriv = !![1, 0; 2, 1] := by
      ext i j
      simp [univalenceJacobian, fpiLeontiefDeriv]
    rw [hJ]
    exact hP

/-- **Euler's theorem for a unit-cost function** (used for (3.7) and (3.8)): if `c` is homogeneous
of degree one and differentiable at `w` with gradient `a`, then `c(w) = ∑ⱼ aⱼ wⱼ`. -/
theorem gdp_euler {M : ℕ} {c : (Fin M → ℝ) → ℝ} {a w : Fin M → ℝ}
    (hhd : ∀ t : ℝ, 0 < t → c (t • w) = t * c w) (hc : HasFDerivAt c (gdpLinear a) w) :
    c w = ∑ j, a j * w j := by
  have hline : HasDerivAt (fun t : ℝ => t • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have hc1 : HasFDerivAt c (gdpLinear a) ((1 : ℝ) • w) := by simpa using hc
  have h1 : HasDerivAt (fun t : ℝ => c (t • w)) (gdpLinear a w) 1 :=
    hc1.comp_hasDerivAt (1 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => c (t • w)) (c w) 1 := by
    have h3 : HasDerivAt (fun t : ℝ => t * c w) (c w) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (c w)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact hhd t ht
  rw [h2.unique h1, gdpLinear_apply]

/-- Feenstra (3.7), p. 68: GDP is the sum of factor payments. If prices equal unit costs in Euler
form `pᵢ = ∑ⱼ aᵢⱼ wⱼ` (zero profits with constant returns, `gdp_euler`) and full employment
(3.2) holds, then `∑ᵢ pᵢ yᵢ = ∑ⱼ wⱼ Vⱼ`. -/
theorem equation_3_7 {N M : ℕ} {a : Fin N → Fin M → ℝ} {p y : Fin N → ℝ} {w V : Fin M → ℝ}
    (hzp : ∀ i, p i = ∑ j, a i j * w j) (hfe : gdpFullEmployment a y V) :
    ∑ i, p i * y i = ∑ j, w j * V j := by
  simp_rw [hzp, ← hfe _, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Feenstra (3.7), p. 68: when factor prices depend on goods prices only, `G(p, V) =
∑ⱼ wⱼ(p) Vⱼ` is linear in `V`, so `∂²G/∂Vⱼ∂Vᵢ = 0`: no diminishing returns to accumulating a
factor in the economy as a whole. -/
theorem equation_3_7_secondDeriv {M : ℕ} (w V : Fin M → ℝ) :
    fderiv ℝ (fderiv ℝ fun V' => gdpLinear w V') V = 0 := by
  have : fderiv ℝ (fun V' => gdpLinear w V') = fun _ => gdpLinear w := by
    funext V'
    exact (gdpLinear w).fderiv
  rw [this]
  exact fderiv_const_apply _

/-- Feenstra, p. 68: the **`N × N` factor price equalization theorem**. Two countries with the
same technology (unit costs `c` satisfying the hypotheses of `factorPriceInsensitivity`) facing
the same free-trade prices `p` and both producing every good (so `p = c(w) = c(w*)`) have the
same factor prices. -/
theorem factorPriceEqualization_square {N : ℕ} {c : (Fin N → ℝ) → Fin N → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hc : ∀ w, (∀ j, 0 < w j) → HasFDerivAt c (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p w wstar : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hwstar : ∀ j, 0 < wstar j)
    (hhome : ∀ i, p i = c w i) (hforeign : ∀ i, p i = c wstar i) : w = wstar :=
  factorPriceInsensitivity hc hP hw hwstar hhome hforeign

/-- Feenstra, p. 69: the **FPE set is a hyper-parallelogram**. At the equalized factor prices let
`A` (nonsingular) be the matrix of factor requirements and `Yʷ = A⁻¹Vʷ` world output. The home
endowments `V` with which both countries produce every good (`AY = V`, `AY* = Vʷ - V`,
`Y, Y* ≫ 0`) are exactly the image under `A` of the box `0 ≪ Y ≪ Yʷ`. -/
theorem fpeSet_eq_image_box {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (Yw : Fin N → ℝ) :
    {V : Fin N → ℝ | ∃ Y Ystar : Fin N → ℝ, (∀ i, 0 < Y i) ∧ (∀ i, 0 < Ystar i) ∧
        A *ᵥ Y = V ∧ A *ᵥ Ystar = A *ᵥ Yw - V} =
      (A *ᵥ ·) '' {Y | ∀ i, 0 < Y i ∧ Y i < Yw i} := by
  ext V
  constructor
  · rintro ⟨Y, Ystar, hY, hYs, rfl, hfor⟩
    have hinj : Function.Injective (A *ᵥ ·) := mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det A).2 hA)
    have hYs' : Ystar = Yw - Y := hinj (by simpa [mulVec_sub] using hfor)
    refine ⟨Y, fun i => ⟨hY i, ?_⟩, rfl⟩
    have := hYs i
    rw [hYs', Pi.sub_apply] at this
    linarith
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, Yw - Y, fun i => (hY i).1, fun i => by simp [(hY i).2], rfl, by rw [mulVec_sub]⟩

/-- Feenstra (3.10), p. 70: inverting full employment (3.2) with `A` nonsingular gives the linear
relation `Y = A⁻¹V` between outputs and endowments estimated by Harrigan (1995). -/
theorem equation_3_10 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    {Y V : Fin N → ℝ} (h : A *ᵥ Y = V) : Y = A⁻¹ *ᵥ V := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]

end Feenstra.ManyGoodsFactors
