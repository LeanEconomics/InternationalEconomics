/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraManyGoodsFactors.JonesScheinkman
import FeenstraManyGoodsFactors.SquareTechnology
import FeenstraTwoSectorModels.SolutionPaths
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Factor prices solved from the zero-profit conditions, `N = M`

`JonesScheinkman` states the Jones algebra (3.8) and the fall in a factor's real return for a given
differentiable path of factor prices. Here the zero-profit conditions `pᵢ = cᵢ(w)`, `i = 1, …, N`,
in `N` factor prices are the hypothesis (Feenstra, Chapter 3, pp. 67–70), and the derivative of `w`
is proved to exist when the matrix `A = [aᵢⱼ]` of factor requirements is nonsingular.

* `equation_3_8_solved`: a continuous path of factor prices with zero profits is differentiable
  wherever the goods prices are, with `w′ = A⁻¹ p′`, and `p̂ = θ ŵ` holds.
* `equation_3_8_solved_exists`: near `(p₀, w₀)` factor prices are a differentiable function of goods
  prices, `∂wₖ/∂pⱼ = (A⁻¹)ₖⱼ`.
* `equation_3_8_solved_continuousAt`: under the condition of factor price insensitivity (the
  Jacobian of unit costs is a P-matrix) continuity need not be assumed either.
* `weakStolperSamuelson_solved`, `jonesScheinkman_solved` and `jonesScheinkman_realReturn_solved`:
  the weak Stolper–Samuelson theorem and the Jones–Scheinkman "natural enemy" from the zero-profit
  conditions alone, without a GDP function or reciprocity (`jonesScheinkman_inverse_signs`).
* Nonsingularity is needed (`equation_3_8_solved_needs_regular`). With more factors than goods
  the zero-profit conditions do not determine `w`, and `equation_3_8` remains a statement about a
  given path.
* Instance: the Leontief economy `A = [[2, 1], [1, 2]]` (`jonesScheinkman_solved_instance`).
-/

namespace Feenstra.ManyGoodsFactors

open Matrix Finset Filter Topology Feenstra.TwoSectorModels

variable {N : ℕ}

/-- The matrix `A = [aᵢⱼ]` with nonzero determinant as an invertible linear map `w ↦ A w`. -/
noncomputable def jonesRequirementsEquiv (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det) :
    (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin'OfInv (nonsing_inv_mul A hA) (mul_nonsing_inv A hA)).toContinuousLinearEquiv

theorem jonesRequirementsEquiv_apply (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (v : Fin N → ℝ) : jonesRequirementsEquiv A hA v = A *ᵥ v :=
  Matrix.toLin'_apply A v

theorem jonesRequirementsEquiv_symm_apply (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A.det)
    (v : Fin N → ℝ) : (jonesRequirementsEquiv A hA).symm v = A⁻¹ *ᵥ v :=
  Matrix.toLin'_apply A⁻¹ v

/-- Unit costs with gradients `aᵢ` (Shephard's lemma), stacked: the derivative of `w ↦ c(w)` is
`w ↦ A w`. -/
theorem jonesRequirements_hasFDerivAt {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {w₀ : Fin N → ℝ} (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) w₀)
    (hA : IsUnit (Matrix.of a).det) :
    HasFDerivAt (fun w i => c i w)
      (jonesRequirementsEquiv (Matrix.of a) hA : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) w₀ := by
  refine (hasFDerivAt_pi.2 hc).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.coe_pi', ContinuousLinearEquiv.coe_coe,
    jonesRequirementsEquiv_apply]
  rw [gdpLinear_apply]
  rfl

/-- Feenstra (3.8), p. 69, the Jones algebra, **solved** (`N = M`). Let unit costs have gradients
`aᵢ` at `w(t)` with `A = [aᵢⱼ]` nonsingular, let goods prices be differentiable at `t`, and let
`w(s)` be factor prices, continuous at `t`, with zero profits `pᵢ(s) = cᵢ(w(s))` for `s` near `t`.
Then `w` is differentiable at `t`, `w′ = A⁻¹ p′`, and `p̂ᵢ = ∑ⱼ θᵢⱼ ŵⱼ` for every good with
`pᵢ(t) ≠ 0`, if no factor price is zero. -/
theorem equation_3_8_solved {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p w : ℝ → Fin N → ℝ} {p' : Fin N → ℝ} {t : ℝ}
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) (w t)) (hA : IsUnit (Matrix.of a).det)
    (hp : HasDerivAt p p' t) (hw : ContinuousAt w t)
    (hzp : ∀ᶠ s in 𝓝 t, gdpZeroProfit c (p s) (w s)) :
    HasDerivAt w ((Matrix.of a)⁻¹ *ᵥ p') t ∧
      ((∀ j, w t j ≠ 0) → ∀ i, p t i ≠ 0 →
        p' i / p t i = ∑ j, jonesTheta a (fun k => c k (w t)) (w t) i j *
          (((Matrix.of a)⁻¹ *ᵥ p') j / w t j)) := by
  have hC := jonesRequirements_hasFDerivAt hc hA
  have hF : HasFDerivAt (fun v : ℝ × (Fin N → ℝ) => (fun i => c i v.2) - p v.1)
      ((jonesRequirementsEquiv (Matrix.of a) hA : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) ∘L
        ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ p') ∘L ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ))
      (t, w t) :=
    (HasFDerivAt.comp (g := fun w i => c i w) (f := Prod.snd) (t, w t) hC hasFDerivAt_snd).sub
      (HasFDerivAt.comp (g := p) (f := Prod.fst) (t, w t) hp.hasFDerivAt hasFDerivAt_fst)
  have h := implicitPath_hasFDerivAt (B := jonesRequirementsEquiv (Matrix.of a) hA) hF
    (fun q => by simp) hw (hzp.mono fun s hs => by
      funext i
      simp [hs i])
  have hd : HasDerivAt w ((Matrix.of a)⁻¹ *ᵥ p') t := by
    refine h.hasDerivAt.congr_deriv ?_
    simp [jonesRequirementsEquiv_symm_apply]
  refine ⟨hd, fun hw0 i hi => ?_⟩
  have hz := hzp.self_of_nhds i
  have h1 := equation_3_8 i (hc i) hd (by rwa [← hz]) hw0
  have h2 : HasDerivAt (fun s => c i (w s)) (p' i) t :=
    (hasDerivAt_pi.1 hp i).congr_of_eventuallyEq (hzp.mono fun s hs => (hs i).symm)
  rw [h2.unique h1, hz, mul_div_cancel_left₀ _ (by rwa [← hz])]

/-- Feenstra, pp. 67–69, existence form of `equation_3_8_solved`: let unit costs be `C¹` at `w₀`
with gradients `aᵢ`, `A` nonsingular, and `p₀ = c(w₀)`. Then for all goods prices near `p₀` there
are factor prices `ω(p)` with zero profits, `ω(p₀) = w₀`, and `ω` is `C¹` at `p₀` with derivative
`A⁻¹`, so that `∂wₖ/∂pⱼ = (A⁻¹)ₖⱼ`. They are the only zero-profit factor prices near `w₀`. -/
theorem equation_3_8_solved_exists {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p₀ w₀ : Fin N → ℝ} (hC1 : ∀ i, ContDiffAt ℝ 1 (c i) w₀)
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) w₀) (hA : IsUnit (Matrix.of a).det)
    (hzp : gdpZeroProfit c p₀ w₀) :
    ∃ ω : (Fin N → ℝ) → Fin N → ℝ, ω p₀ = w₀ ∧ ContDiffAt ℝ 1 ω p₀ ∧
      (∀ᶠ p in 𝓝 p₀, gdpZeroProfit c p (ω p)) ∧
      (∀ᶠ v in 𝓝 (p₀, w₀), gdpZeroProfit c v.1 v.2 ↔ v.2 = ω v.1) ∧
      ∀ j k, HasDerivAt (fun s => ω (Function.update p₀ j s) k) ((Matrix.of a)⁻¹ k j) (p₀ j) := by
  have hC := jonesRequirements_hasFDerivAt hc hA
  have hF : HasFDerivAt (fun v : (Fin N → ℝ) × (Fin N → ℝ) => (fun i => c i v.2) - v.1)
      ((jonesRequirementsEquiv (Matrix.of a) hA : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) ∘L
        ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ) -
        ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)) (p₀, w₀) :=
    (HasFDerivAt.comp (g := fun w i => c i w) (f := Prod.snd) (p₀, w₀) hC hasFDerivAt_snd).sub
      hasFDerivAt_fst
  have hCF : ContDiffAt ℝ 1 (fun v : (Fin N → ℝ) × (Fin N → ℝ) => (fun i => c i v.2) - v.1)
      (p₀, w₀) :=
    (ContDiffAt.comp (g := fun w i => c i w) (f := Prod.snd) (p₀, w₀) (contDiffAt_pi.2 hC1)
      contDiffAt_snd).sub contDiffAt_fst
  have hiff : ∀ v : (Fin N → ℝ) × (Fin N → ℝ),
      (fun i => c i v.2) - v.1 = 0 ↔ gdpZeroProfit c v.1 v.2 := fun v => by
    rw [sub_eq_zero, funext_iff]
    exact forall_congr' fun i => eq_comm
  obtain ⟨ω, h0, h1, h2, h3, h4⟩ := implicitPath_exists
    (B := jonesRequirementsEquiv (Matrix.of a) hA) one_ne_zero hCF hF ((hiff _).2 hzp)
    (fun q => by simp)
  refine ⟨ω, h0, h1, h3.mono fun p hp => (hiff (p, ω p)).1 hp,
    h4.mono fun v hv => (hiff v).symm.trans hv, fun j k => ?_⟩
  have h5 := hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt (l := ω)
    (f := fun s => Function.update p₀ j s) (p₀ j) (by rw [Function.update_eq_self]; exact h2)
    (hasDerivAt_update p₀ j (p₀ j))) k
  refine h5.congr_deriv ?_
  simp [jonesRequirementsEquiv_symm_apply]

/-- A P-matrix Jacobian gives both hypotheses on `A`: its rows are the gradients of the unit costs,
and it is nonsingular. -/
theorem jonesRequirements_of_pMatrix {c : Fin N → (Fin N → ℝ) → ℝ}
    {L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)} {w₀ : Fin N → ℝ}
    (hd : HasFDerivAt (fun w i => c i w) L w₀) (hP : univalenceIsPMatrix (univalenceJacobian L)) :
    (∀ i, HasFDerivAt (c i) (gdpLinear (univalenceJacobian L i)) w₀) ∧
      IsUnit (Matrix.of fun i j => univalenceJacobian L i j).det := by
  refine ⟨fun i => (hasFDerivAt_pi'.1 hd i).congr_fderiv ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [gdpLinear_apply]
    exact (congrFun (univalenceJacobian_mulVec L v) i).symm
  · have h := hP Finset.univ
    have h1 : univalenceMask (univalenceJacobian L) Finset.univ = univalenceJacobian L := by
      ext i j
      simp [univalenceMask]
    rw [h1] at h
    exact h.ne'.isUnit

/-- Continuity of factor prices need not be assumed under factor price insensitivity (Feenstra,
p. 68). Let unit costs be differentiable on `w ≫ 0` with P-matrix Jacobians, and `C¹` at `w(t)`.
Then every path of positive factor prices with zero profits is continuous wherever goods prices
are. -/
theorem equation_3_8_solved_continuousAt {c : Fin N → (Fin N → ℝ) → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hd : ∀ w, (∀ j, 0 < w j) → HasFDerivAt (fun w i => c i w) (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p w : ℝ → Fin N → ℝ} {t : ℝ} (hC1 : ∀ i, ContDiffAt ℝ 1 (c i) (w t))
    (hp : ContinuousAt p t) (hpos : ∀ᶠ s in 𝓝 t, ∀ j, 0 < w s j)
    (hzp : ∀ᶠ s in 𝓝 t, gdpZeroProfit c (p s) (w s)) : ContinuousAt w t := by
  have hw0 := hpos.self_of_nhds
  obtain ⟨hc, hA⟩ := jonesRequirements_of_pMatrix (hd _ hw0) (hP _ hw0)
  obtain ⟨ω, h0, h1, h2, -⟩ := equation_3_8_solved_exists hC1 hc hA hzp.self_of_nhds
  have hω : ContinuousAt (fun s => ω (p s)) t :=
    ContinuousAt.comp (f := p) (g := ω) h1.continuousAt hp
  have hωpos : ∀ᶠ s in 𝓝 t, ∀ j, 0 < ω (p s) j := by
    refine eventually_all.2 fun j => ?_
    refine (continuousAt_pi.1 hω j).eventually (lt_mem_nhds ?_)
    simp only [h0]
    exact hw0 j
  refine hω.congr ?_
  filter_upwards [hpos, hzp, hp.eventually h2, hωpos] with s g1 g2 g3 g4
  exact factorPriceInsensitivity hd hP g4 g1 g3 g2

/-! ### Weak Stolper–Samuelson and Jones–Scheinkman -/

/-- Feenstra (3.8), p. 69 and fn 3, the weak Stolper–Samuelson theorem, **solved** (`N = M`). Under
the hypotheses of `equation_3_8_solved`, with positive factor prices, `aᵢⱼ > 0` in industries `i`
and `l`, `pᵢ(t) > 0`, `pₗ(t) ≠ 0`, `pᵢ` rising and `pₗ` stationary at `t`: factor prices are
differentiable, some factor gains in proportion more than `p̂ᵢ`, and some factor price falls. -/
theorem weakStolperSamuelson_solved {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p w : ℝ → Fin N → ℝ} {p' : Fin N → ℝ} {t : ℝ}
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) (w t)) (hA : IsUnit (Matrix.of a).det)
    (hp : HasDerivAt p p' t) (hw : ContinuousAt w t)
    (hzp : ∀ᶠ s in 𝓝 t, gdpZeroProfit c (p s) (w s)) (hw0 : ∀ j, 0 < w t j)
    (hp0 : ∀ i, 0 < p t i) (hae : ∀ i, p t i = ∑ j, a i j * w t j) {i l : Fin N}
    (hai : ∀ j, 0 < a i j) (hal : ∀ j, 0 < a l j) (hi : 0 < p' i) (hl : p' l = 0) :
    ∃ w' : Fin N → ℝ, HasDerivAt w w' t ∧ (∃ j, p' i / p t i < w' j / w t j) ∧
      ∃ k, w' k < 0 := by
  obtain ⟨hd, h38⟩ := equation_3_8_solved hc hA hp hw hzp
  have hz := hzp.self_of_nhds
  have hθ : ∀ i, (∀ j, 0 < a i j) → ∀ j,
      0 < jonesTheta a (fun k => c k (w t)) (w t) i j := fun i hi j => by
    simp only [jonesTheta]
    rw [← hz i]
    exact div_pos (mul_pos (hw0 j) (hi j)) (hp0 i)
  obtain ⟨h1, k, hk⟩ := weakStolperSamuelson_strict (phat := fun i => p' i / p t i)
    (what := fun j => ((Matrix.of a)⁻¹ *ᵥ p') j / w t j)
    (fun i => jonesTheta_sum_one ((hz i).symm.trans (hae i)) (by rw [← hz i]; exact (hp0 i).ne'))
    (fun i => h38 (fun j => (hw0 j).ne') i (hp0 i).ne') (hθ i hai) (hθ l hal)
    (div_pos hi (hp0 i)) (by simp [hl])
  refine ⟨_, hd, h1, k, ?_⟩
  rwa [div_lt_iff₀ (hw0 k), zero_mul] at hk

/-- The sign pattern of `A⁻¹` for a nonsingular `A` with positive entries and `N ≥ 2`: every row has
a positive and a negative entry. (Weak Rybczynski, p. 69: row `k` of `A⁻¹` solves (3.9) for factor
`k`.) With `∂wₖ/∂pⱼ = (A⁻¹)ₖⱼ`, each factor price rises with some goods price and falls with
another. -/
theorem jonesScheinkman_inverse_signs {a : Fin N → Fin N → ℝ} (ha : ∀ i j, 0 < a i j)
    (hN : 2 ≤ N) (hA : IsUnit (Matrix.of a).det) (k : Fin N) :
    (∃ j, 0 < (Matrix.of a)⁻¹ k j) ∧ ∃ j, (Matrix.of a)⁻¹ k j < 0 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  refine weakRybczynski ha (exists_ne k) fun j => ?_
  have h := congrFun (congrFun (nonsing_inv_mul (Matrix.of a) hA) k) j
  rw [mul_apply, one_apply] at h
  simp only [of_apply] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

/-- **Theorem (Jones and Scheinkman 1977)**, Feenstra p. 70, **solved** from the zero-profit
conditions. Let `N = M ≥ 2`, `p₀ = c(w₀)` with `w₀, p₀ ≫ 0`, unit costs with gradients `aᵢ` at `w₀`,
`aᵢⱼ > 0`, and `A` nonsingular. For each factor `k` there is a good `j`, its natural enemy, such
that along every path of zero-profit factor prices through `w₀`, continuous at `p₀ⱼ`, on which only
the price of good `j` moves: `wₖ` is differentiable with negative derivative, and so is its
real return `wₖ/pᵢ` in terms of every good `i`. -/
theorem jonesScheinkman_solved {c : Fin N → (Fin N → ℝ) → ℝ} {a : Fin N → Fin N → ℝ}
    {p₀ w₀ : Fin N → ℝ} (hN : 2 ≤ N) (hw₀ : ∀ j, 0 < w₀ j) (hp₀ : ∀ i, 0 < p₀ i)
    (hc : ∀ i, HasFDerivAt (c i) (gdpLinear (a i)) w₀) (ha : ∀ i j, 0 < a i j)
    (hA : IsUnit (Matrix.of a).det) (k : Fin N) :
    ∃ j, ∃ d < 0, ∀ w : ℝ → Fin N → ℝ, w (p₀ j) = w₀ → ContinuousAt w (p₀ j) →
      (∀ᶠ s in 𝓝 (p₀ j), gdpZeroProfit c (Function.update p₀ j s) (w s)) →
      HasDerivAt (fun s => w s k) d (p₀ j) ∧
        ∀ i, ∃ d' < 0, HasDerivAt (fun s => w s k / Function.update p₀ j s i) d' (p₀ j) := by
  obtain ⟨-, j, hj⟩ := jonesScheinkman_inverse_signs ha hN hA k
  refine ⟨j, _, hj, fun w hw0 hw hzp => ?_⟩
  have hd := (equation_3_8_solved (by rw [hw0]; exact hc) hA (hasDerivAt_update p₀ j (p₀ j)) hw
    hzp).1
  have hk : HasDerivAt (fun s => w s k) ((Matrix.of a)⁻¹ k j) (p₀ j) :=
    (hasDerivAt_pi.1 hd k).congr_deriv (by simp)
  refine ⟨hk, fun i => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := jonesScheinkman_realReturn hk hj (by simp only [hw0]; exact hw₀ k)
    (hp₀ j) (hp₀ i)
  by_cases hij : i = j
  · subst hij
    refine ⟨_, r2, ?_⟩
    simpa only [Function.update_self] using r1
  · refine ⟨_, r4, ?_⟩
    simpa only [Function.update_of_ne hij] using r3

/-- **Jones–Scheinkman, real returns**, Feenstra p. 70, **solved** without assuming that factor
prices are continuous, and with existence. Let `N ≥ 2`, let unit costs be differentiable on `w ≫ 0`
with P-matrix Jacobians (factor price insensitivity, p. 68), `C¹` at `w₀ ≫ 0` with `aᵢⱼ > 0` there,
and `p₀ = c(w₀) ≫ 0`. For each factor `k` there is a good `j` such that, as `pⱼ` alone moves from
`p₀ⱼ`: a path of positive factor prices with zero profits exists, and along every such path `wₖ`
and `wₖ/pᵢ`, for every good `i`, have negative derivatives. -/
theorem jonesScheinkman_realReturn_solved {c : Fin N → (Fin N → ℝ) → ℝ}
    {c' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hd : ∀ w, (∀ j, 0 < w j) → HasFDerivAt (fun w i => c i w) (c' w) w)
    (hP : ∀ w, (∀ j, 0 < w j) → univalenceIsPMatrix (univalenceJacobian (c' w)))
    {p₀ w₀ : Fin N → ℝ} (hN : 2 ≤ N) (hw₀ : ∀ j, 0 < w₀ j) (hp₀ : ∀ i, 0 < p₀ i)
    (hC1 : ∀ i, ContDiffAt ℝ 1 (c i) w₀) (ha : ∀ i j, 0 < univalenceJacobian (c' w₀) i j)
    (hzp : gdpZeroProfit c p₀ w₀) (k : Fin N) :
    ∃ j, ∃ d < 0,
      (∃ w : ℝ → Fin N → ℝ, w (p₀ j) = w₀ ∧
        ∀ᶠ s in 𝓝 (p₀ j), (∀ l, 0 < w s l) ∧ gdpZeroProfit c (Function.update p₀ j s) (w s)) ∧
      ∀ w : ℝ → Fin N → ℝ,
        (∀ᶠ s in 𝓝 (p₀ j), (∀ l, 0 < w s l) ∧
          gdpZeroProfit c (Function.update p₀ j s) (w s)) →
        HasDerivAt (fun s => w s k) d (p₀ j) ∧
          ∀ i, ∃ d' < 0, HasDerivAt (fun s => w s k / Function.update p₀ j s i) d' (p₀ j) := by
  obtain ⟨hc, hA⟩ := jonesRequirements_of_pMatrix (hd _ hw₀) (hP _ hw₀)
  obtain ⟨j, d, hd0, h⟩ := jonesScheinkman_solved (a := fun i j => univalenceJacobian (c' w₀) i j)
    hN hw₀ hp₀ hc ha hA k
  have hupd : ContinuousAt (fun s => Function.update p₀ j s) (p₀ j) :=
    (hasDerivAt_update p₀ j (p₀ j)).continuousAt
  refine ⟨j, d, hd0, ?_, fun w hw => ?_⟩
  · obtain ⟨ω, h0, h1, h2, -⟩ := equation_3_8_solved_exists hC1 hc hA hzp
    have h1' : ContinuousAt ω (Function.update p₀ j (p₀ j)) := by
      rw [Function.update_eq_self]; exact h1.continuousAt
    have hω : ContinuousAt (fun s => ω (Function.update p₀ j s)) (p₀ j) :=
      ContinuousAt.comp (f := fun s => Function.update p₀ j s) (g := ω) h1' hupd
    have h0' : ω (Function.update p₀ j (p₀ j)) = w₀ := by rw [Function.update_eq_self, h0]
    refine ⟨fun s => ω (Function.update p₀ j s), h0', ?_⟩
    have h2' : ∀ᶠ p in 𝓝 (Function.update p₀ j (p₀ j)), gdpZeroProfit c p (ω p) := by
      rw [Function.update_eq_self]; exact h2
    refine Filter.Eventually.and (eventually_all.2 fun l => ?_) (hupd.eventually h2')
    refine (continuousAt_pi.1 hω l).eventually (lt_mem_nhds ?_)
    simp only [h0']
    exact hw₀ l
  · have h3 := hw.self_of_nhds
    rw [Function.update_eq_self] at h3
    have h4 : w (p₀ j) = w₀ := factorPriceInsensitivity hd hP h3.1 hw₀ h3.2 hzp
    exact h w h4 (equation_3_8_solved_continuousAt hd hP (by rw [h4]; exact hC1) hupd
      (hw.mono fun s hs => hs.1) (hw.mono fun s hs => hs.2)) (hw.mono fun s hs => hs.2)

/-! ### Nonsingularity, and an instance -/

/-- Nonsingularity of `A` is needed in `equation_3_8_solved`, even with a continuous path: when two
goods use the two factors in the same proportions, `aᵢⱼ = 1`, and both prices equal `s`, the factor
prices `w = (s/2 + |s - 2|/4, s/2 - |s - 2|/4)` are positive at `s = 2` and continuous, and give
zero profits for all `s`, but are not differentiable at `s = 2`. -/
theorem equation_3_8_solved_needs_regular :
    ∃ w : ℝ → Fin 2 → ℝ, Continuous w ∧ (∀ j, 0 < w 2 j) ∧
      (∀ s, gdpZeroProfit (fun _ => gdpLinear (fun _ : Fin 2 => (1 : ℝ))) (fun _ : Fin 2 => s)
        (w s)) ∧ ¬ DifferentiableAt ℝ w 2 := by
  refine ⟨fun s => ![s / 2 + |s - 2| / 4, s / 2 - |s - 2| / 4], ?_, ?_, fun s i => ?_, fun h => ?_⟩
  · refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous fun s : ℝ => s / 2 + |s - 2| / 4
      fun_prop
    · change Continuous fun s : ℝ => s / 2 - |s - 2| / 4
      fun_prop
  · intro j
    fin_cases j <;> simp
  · change s = gdpLinear (fun _ => 1) ![s / 2 + |s - 2| / 4, s / 2 - |s - 2| / 4]
    rw [gdpLinear_apply, Fin.sum_univ_two]
    simp
  · have h0 : DifferentiableAt ℝ (fun s : ℝ => s / 2 + |s - 2| / 4) 2 := by
      simpa using differentiableAt_pi.1 h 0
    have h1 : DifferentiableAt ℝ (fun s : ℝ => |s - 2|) 2 := by
      refine ((h0.sub (differentiableAt_id.div_const 2)).mul_const 4).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp
    have h1' : DifferentiableAt ℝ (fun s : ℝ => |s - 2|) ((0 : ℝ) + 2) := by simpa using h1
    have h2 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      have := DifferentiableAt.comp (0 : ℝ) h1'
        ((differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).add_const 2)
      simpa [Function.comp_def] using this
    exact not_differentiableAt_abs_zero h2

/-- Non-vacuity of the solved Jones–Scheinkman theorem: the Leontief economy `A = [[2, 1], [1, 2]]`
with `cᵢ(w) = ∑ⱼ aᵢⱼ wⱼ`, at `w₀ = (1, 1)` and `p₀ = (3, 3)`. All hypotheses of
`jonesScheinkman_realReturn_solved` hold, so each factor has a natural enemy. -/
theorem jonesScheinkman_solved_instance (k : Fin 2) :
    ∃ j : Fin 2, ∃ d < 0,
      (∃ w : ℝ → Fin 2 → ℝ, w 3 = (fun _ => 1) ∧
        ∀ᶠ s in 𝓝 3, (∀ l, 0 < w s l) ∧
          gdpZeroProfit (fun i => gdpLinear ((!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i))
            (Function.update (fun _ => 3) j s) (w s)) ∧
      ∀ w : ℝ → Fin 2 → ℝ,
        (∀ᶠ s in 𝓝 3, (∀ l, 0 < w s l) ∧
          gdpZeroProfit (fun i => gdpLinear ((!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i))
            (Function.update (fun _ => 3) j s) (w s)) →
        HasDerivAt (fun s => w s k) d 3 ∧
          ∀ i, ∃ d' < 0,
            HasDerivAt (fun s => w s k / Function.update (fun _ => (3 : ℝ)) j s i) d' 3 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2] with hA
  have hJ : univalenceJacobian (ContinuousLinearMap.pi fun i => gdpLinear (A i)) = A := by
    ext i j
    simp [univalenceJacobian, gdpLinear_apply, Pi.single_apply]
  refine jonesScheinkman_realReturn_solved (c := fun i => gdpLinear (A i))
    (c' := fun _ => ContinuousLinearMap.pi fun i => gdpLinear (A i)) (p₀ := fun _ => 3)
    (w₀ := fun _ => 1) (fun w _ => ?_) (fun w _ => ?_) le_rfl (fun _ => one_pos)
    (fun _ => by norm_num) (fun i => (gdpLinear (A i)).contDiff.contDiffAt) ?_ ?_ k
  · exact hasFDerivAt_pi.2 fun i => (gdpLinear (A i)).hasFDerivAt
  · rw [hJ, univalenceIsPMatrix_fin_two_iff, det_fin_two]
    norm_num [hA]
  · intro i j
    rw [hJ]
    fin_cases i <;> fin_cases j <;> norm_num [hA]
  · intro i
    change (3 : ℝ) = gdpLinear (A i) (fun _ => 1)
    rw [gdpLinear_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num [hA]

end Feenstra.ManyGoodsFactors
