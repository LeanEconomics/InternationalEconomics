/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIntermediateInputs.SimpleModel

/-!
# Estimating the relative demand for skilled labour (Feenstra, Ch. 4, pp. 118–120)

* (4.14): the revenue function is `Gₙ(P) = pₙ Gₙ(1, p/pₙ)`, so real value added
  `Yₙ = Gₙ(·, 1, p/pₙ)` is homogeneous of degree zero in prices (`equation_4_14`).
* (4.15): the short-run cost function `min wL + qH` subject to an output requirement
  (`srCost`): linearly homogeneous in `(w, q)` (`equation_4_15_homogeneous`) and nondecreasing in
  output (`equation_4_15_mono`).
* (4.16): the translog cost function (`translogLnC`), its expansion along any direction of log
  prices (`translogLnC_line`) and along the equal-shift direction (`translogLnC_shift`).
* (4.17): `∂ln C/∂ln wᵢ = sᵢ = αᵢ + Σⱼ γᵢⱼ ln wⱼ + Σₖ φᵢₖ ln xₖ` (`equation_4_17`), which is the
  cost share `(∂C/∂wᵢ)(wᵢ/C)` (`equation_4_17_costShare`).
* Footnote 14: with `γ` symmetric, the translog is homogeneous of degree one in wages iff
  `Σαᵢ = 1` and `Σᵢ γᵢⱼ = Σᵢ φᵢₖ = 0` (`footnote_14`). Footnote 15: the shares then sum to one
  (`footnote_15`).
* (4.18): the first difference of (4.17) (`equation_4_18`). Once the wage terms are absorbed
  into a constant `φ₀`, the change in a share is `φ₀ + Σₖ φᵢₖ Δln xₖ` (`equation_4_18_dropWages`).
-/

namespace Feenstra.IntermediateInputs

open Filter Topology Pointwise

/-- Feenstra, (4.14), p. 118: since the revenue function is linearly homogeneous in prices
`P = (pₙ, p)`, `Gₙ(P) = pₙ Gₙ(1, p/pₙ)`. Real value added `Yₙ = Gₙ(1, p/pₙ)` is homogeneous of
degree zero in `P`. -/
theorem equation_4_14 {m : ℕ} (T : Set (Fin (m + 1) → ℝ)) (P : Fin (m + 1) → ℝ) (hP : 0 < P 0) :
    revenueFn T P = P 0 * revenueFn T ((P 0)⁻¹ • P) ∧ ((P 0)⁻¹ • P) 0 = 1 ∧
      ∀ s : ℝ, 0 < s → revenueFn T (((s • P) 0)⁻¹ • (s • P)) = revenueFn T ((P 0)⁻¹ • P) := by
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · rw [equation_4_4_homogeneous T P (inv_nonneg.2 hP.le), ← mul_assoc,
      mul_inv_cancel₀ hP.ne', one_mul]
  · simp [hP.ne']
  · congr 1
    rw [smul_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    field_simp

/-- Feenstra, (4.15), p. 118: the short-run cost function, the least `wL + qH` with which the
output requirement `Y ≤ F(L, H)` can be met; `F(L, H) = Gₙ(L, H, Kₙ, 1, p/pₙ)` with capital
fixed. -/
noncomputable def srCost (F : ℝ → ℝ → ℝ) (w q Y : ℝ) : ℝ :=
  sInf {c | ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y ≤ F L H ∧ c = w * L + q * H}

/-- Feenstra, (4.15), p. 118 (and footnote 14): the short-run cost function is linearly
homogeneous in the wages `(w, q)`. -/
theorem equation_4_15_homogeneous (F : ℝ → ℝ → ℝ) (w q Y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    srCost F (s * w) (s * q) Y = s * srCost F w q Y := by
  unfold srCost
  have e : {c | ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y ≤ F L H ∧ c = s * w * L + s * q * H} =
      s • {c | ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y ≤ F L H ∧ c = w * L + q * H} := by
    ext c
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨L, H, hL, hH, hY, rfl⟩
      exact ⟨w * L + q * H, ⟨L, H, hL, hH, hY, rfl⟩, by ring⟩
    · rintro ⟨c', ⟨L, H, hL, hH, hY, rfl⟩, rfl⟩
      exact ⟨L, H, hL, hH, hY, by ring⟩
  rw [e, Real.sInf_smul_of_nonneg hs, smul_eq_mul]

/-- Feenstra, (4.15), p. 118: at nonnegative wages the short-run cost is nondecreasing in the
required output (when the larger output is attainable). -/
theorem equation_4_15_mono (F : ℝ → ℝ → ℝ) {w q Y Y' : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hYY : Y ≤ Y') (hne : ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧ Y' ≤ F L H) :
    srCost F w q Y ≤ srCost F w q Y' := by
  unfold srCost
  obtain ⟨L, H, hL, hH, hY⟩ := hne
  refine csInf_le_csInf ⟨0, ?_⟩ ⟨w * L + q * H, L, H, hL, hH, hY, rfl⟩ ?_
  · rintro c ⟨L, H, hL, hH, _, rfl⟩
    positivity
  · rintro c ⟨L, H, hL, hH, hY', rfl⟩
    exact ⟨L, H, hL, hH, hYY.trans hY', rfl⟩

/-- Feenstra, (4.16), p. 119: the translog cost function in logs, with `u = ln w` (the `M`
optimally chosen inputs) and `v = ln x` (the `K` fixed inputs, outputs and shift variables):
`ln C = α₀ + Σαᵢuᵢ + Σβₖvₖ + ½ΣΣγᵢⱼuᵢuⱼ + ½ΣΣδₖₗvₖvₗ + ΣΣφᵢₖuᵢvₖ`. -/
noncomputable def translogLnC {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (u : Fin M → ℝ) (v : Fin K → ℝ) : ℝ :=
  α0 + ∑ i, α i * u i + ∑ k, β k * v k + 1 / 2 * ∑ i, ∑ j, γ i j * u i * u j +
    1 / 2 * ∑ k, ∑ l, δ k l * v k * v l + ∑ i, ∑ k, φ i k * u i * v k

/-- Feenstra, (4.17), p. 119: the translog share of input `i`,
`sᵢ = αᵢ + Σⱼ γᵢⱼ ln wⱼ + Σₖ φᵢₖ ln xₖ`. -/
noncomputable def translogShare {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ)
    (φ : Fin M → Fin K → ℝ) (u : Fin M → ℝ) (v : Fin K → ℝ) (i : Fin M) : ℝ :=
  α i + ∑ j, γ i j * u j + ∑ k, φ i k * v k

/-- The translog (4.16) along a line `u + s d` in log wages (with `γ` symmetric) is the
quadratic `ln C(u) + s Σᵢ dᵢ sᵢ(u) + (s²/2) ΣΣ γᵢⱼ dᵢ dⱼ`. -/
theorem translogLnC_line {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u d : Fin M → ℝ) (v : Fin K → ℝ) (s : ℝ) :
    translogLnC α0 α β γ δ φ (fun i => u i + s * d i) v = translogLnC α0 α β γ δ φ u v +
      s * ∑ i, d i * translogShare α γ φ u v i + s ^ 2 / 2 * ∑ i, ∑ j, γ i j * d i * d j := by
  unfold translogLnC translogShare
  have e1 : ∑ i, α i * (u i + s * d i) = ∑ i, α i * u i + s * ∑ i, d i * α i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs1 : ∑ i, ∑ j, γ i j * u i * d j = ∑ i, ∑ j, γ i j * d i * u j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hγ]; ring
  have e2 : ∑ i, ∑ j, γ i j * (u i + s * d i) * (u j + s * d j) =
      ∑ i, ∑ j, γ i j * u i * u j + 2 * s * ∑ i, ∑ j, γ i j * d i * u j +
        s ^ 2 * ∑ i, ∑ j, γ i j * d i * d j := by
    have : ∑ i, ∑ j, γ i j * (u i + s * d i) * (u j + s * d j) =
        ∑ i, ∑ j, γ i j * u i * u j + s * ∑ i, ∑ j, γ i j * d i * u j +
          s * ∑ i, ∑ j, γ i j * u i * d j + s ^ 2 * ∑ i, ∑ j, γ i j * d i * d j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hs1]
    ring
  have e3 : ∑ i, ∑ k, φ i k * (u i + s * d i) * v k =
      ∑ i, ∑ k, φ i k * u i * v k + s * ∑ i, ∑ k, φ i k * d i * v k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e4 : ∑ i, d i * (α i + ∑ j, γ i j * u j + ∑ k, φ i k * v k) =
      ∑ i, d i * α i + ∑ i, ∑ j, γ i j * d i * u j + ∑ i, ∑ k, φ i k * d i * v k := by
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, e3, e4]
  ring

/-- The translog (4.16) under an equal proportional change `t` in all wages (`γ` symmetric):
`ln C(u + t) = ln C(u) + t (Σαᵢ + Σⱼ uⱼ Σᵢγᵢⱼ + Σₖ vₖ Σᵢφᵢₖ) + (t²/2) ΣΣγᵢⱼ`. -/
theorem translogLnC_shift {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u : Fin M → ℝ) (v : Fin K → ℝ) (t : ℝ) :
    translogLnC α0 α β γ δ φ (fun i => u i + t) v = translogLnC α0 α β γ δ φ u v +
      t * (∑ i, α i + ∑ j, u j * ∑ i, γ i j + ∑ k, v k * ∑ i, φ i k) +
      t ^ 2 / 2 * ∑ i, ∑ j, γ i j := by
  have h := translogLnC_line α0 α β γ δ φ hγ u (fun _ => 1) v t
  simp only [mul_one, one_mul] at h
  rw [h]
  unfold translogShare
  have e : ∑ i, (α i + ∑ j, γ i j * u j + ∑ k, φ i k * v k) =
      ∑ i, α i + ∑ j, u j * ∑ i, γ i j + ∑ k, v k * ∑ i, φ i k := by
    have h1 : ∑ j, ∑ i, γ i j * u j = ∑ j, u j * ∑ i, γ i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ k, ∑ i, φ i k * v k = ∑ k, v k * ∑ i, φ i k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (f := fun i j => γ i j * u j), Finset.sum_comm (f := fun i k => φ i k * v k),
      h1, h2]
  rw [e]

/-- Feenstra, (4.17), p. 119: differentiating the translog (4.16) in `ln wᵢ` (with `γ` symmetric)
gives the share equation `∂ln C/∂ln wᵢ = sᵢ = αᵢ + Σⱼ γᵢⱼ ln wⱼ + Σₖ φᵢₖ ln xₖ`. -/
theorem equation_4_17 {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (u : Fin M → ℝ) (v : Fin K → ℝ) (i : Fin M) :
    HasDerivAt (fun t => translogLnC α0 α β γ δ φ (Function.update u i t) v)
      (translogShare α γ φ u v i) (u i) := by
  set d : Fin M → ℝ := Pi.single i 1
  have hupd : ∀ t, Function.update u i t = fun j => u j + (t - u i) * d j := by
    intro t
    funext j
    by_cases hj : j = i
    · subst hj; simp [d]
    · simp [d, hj]
  have e : (fun t => translogLnC α0 α β γ δ φ (Function.update u i t) v) = fun t =>
      translogLnC α0 α β γ δ φ u v + (t - u i) * ∑ j, d j * translogShare α γ φ u v j +
        (t - u i) ^ 2 / 2 * ∑ j, ∑ l, γ j l * d j * d l := by
    funext t
    rw [hupd t, translogLnC_line α0 α β γ δ φ hγ u d v (t - u i)]
  have hsum : ∑ j, d j * translogShare α γ φ u v j = translogShare α γ φ u v i := by
    simp [d, Pi.single_apply]
  rw [e, hsum]
  have h1 : HasDerivAt (fun t : ℝ => t - u i) 1 (u i) := (hasDerivAt_id' (u i)).sub_const _
  have h2 := ((h1.mul_const (translogShare α γ φ u v i)).const_add
    (translogLnC α0 α β γ δ φ u v)).add
    (((h1.pow 2).div_const 2).mul_const (∑ j, ∑ l, γ j l * d j * d l))
  convert h2 using 1
  simp

/-- Feenstra, p. 119: the translog share is the cost share. With `C(w) = exp(ln C(ln w, ln x))`,
`∂C/∂wᵢ = C sᵢ/wᵢ`, i.e. `(∂C/∂wᵢ)(wᵢ/C) = sᵢ`. -/
theorem equation_4_17_costShare {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) (w : Fin M → ℝ) (v : Fin K → ℝ) (i : Fin M) (hw : 0 < w i) :
    HasDerivAt (fun x => Real.exp (translogLnC α0 α β γ δ φ
        (Function.update (fun j => Real.log (w j)) i (Real.log x)) v))
      (Real.exp (translogLnC α0 α β γ δ φ (fun j => Real.log (w j)) v) *
        translogShare α γ φ (fun j => Real.log (w j)) v i / w i) (w i) := by
  have h := equation_4_17 α0 α β γ δ φ hγ (fun j => Real.log (w j)) v i
  have hc := h.comp (w i) (Real.hasDerivAt_log hw.ne')
  have he := hc.exp
  simp only [Function.comp_def, Function.update_eq_self] at he
  convert he using 1
  field_simp

/-- Feenstra, footnote 14, p. 119: with `γ` symmetric, the translog cost function (4.16) is
homogeneous of degree one in wages (`ln C(ln w + t, ln x) = ln C(ln w, ln x) + t` for all `t`,
`w`, `x`) iff `Σαᵢ = 1`, `Σᵢγᵢⱼ = 0` for every `j` and `Σᵢφᵢₖ = 0` for every `k`. -/
theorem footnote_14 {M K : ℕ} (α0 : ℝ) (α : Fin M → ℝ) (β : Fin K → ℝ)
    (γ : Fin M → Fin M → ℝ) (δ : Fin K → Fin K → ℝ) (φ : Fin M → Fin K → ℝ)
    (hγ : ∀ i j, γ i j = γ j i) :
    (∀ (u : Fin M → ℝ) (v : Fin K → ℝ) (t : ℝ),
        translogLnC α0 α β γ δ φ (fun i => u i + t) v = translogLnC α0 α β γ δ φ u v + t) ↔
      (∑ i, α i = 1 ∧ (∀ j, ∑ i, γ i j = 0) ∧ ∀ k, ∑ i, φ i k = 0) := by
  constructor
  · intro h
    have hsh := fun u v t => (h u v t).symm.trans (translogLnC_shift α0 α β γ δ φ hγ u v t)
    have h0 := fun t => hsh 0 0 t
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have a1 := h0 1
    have a2 := h0 (-1)
    have hS : ∑ i, ∑ j, γ i j = 0 := by nlinarith
    have hα : ∑ i, α i = 1 := by nlinarith
    refine ⟨hα, fun j => ?_, fun k => ?_⟩
    · have := hsh (Pi.single j 1) 0 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hS, hα,
        mul_zero, one_mul] at this
      simpa [Pi.single_apply] using this
    · have := hsh 0 (Pi.single k 1) 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hS, hα,
        mul_zero, one_mul] at this
      simpa [Pi.single_apply] using this
  · rintro ⟨hα, hγ0, hφ0⟩ u v t
    have hS : ∑ i, ∑ j, γ i j = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => hγ0 j
    rw [translogLnC_shift α0 α β γ δ φ hγ u v t, hα, hS]
    simp [hγ0, hφ0]

/-- Feenstra, footnote 15, p. 120: under the restrictions of footnote 14 the translog shares
(4.17) sum to one, so one share equation follows from the others. -/
theorem footnote_15 {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ) (φ : Fin M → Fin K → ℝ)
    (hα : ∑ i, α i = 1) (hγ0 : ∀ j, ∑ i, γ i j = 0) (hφ0 : ∀ k, ∑ i, φ i k = 0)
    (u : Fin M → ℝ) (v : Fin K → ℝ) : ∑ i, translogShare α γ φ u v i = 1 := by
  unfold translogShare
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hα,
    Finset.sum_comm (f := fun i j => γ i j * u j), Finset.sum_comm (f := fun i k => φ i k * v k)]
  simp [← Finset.sum_mul, hγ0, hφ0]

/-- Feenstra, (4.18), p. 120: between two years the translog share (4.17) changes by
`Δsᵢ = Σⱼ γᵢⱼ Δln wⱼ + Σₖ φᵢₖ Δln xₖ`. -/
theorem equation_4_18 {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ) (φ : Fin M → Fin K → ℝ)
    (u0 u1 : Fin M → ℝ) (v0 v1 : Fin K → ℝ) (i : Fin M) :
    translogShare α γ φ u1 v1 i - translogShare α γ φ u0 v0 i =
      ∑ j, γ i j * (u1 j - u0 j) + ∑ k, φ i k * (v1 k - v0 k) := by
  unfold translogShare
  have e1 : ∑ j, γ i j * (u1 j - u0 j) = ∑ j, γ i j * u1 j - ∑ j, γ i j * u0 j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ k, φ i k * (v1 k - v0 k) = ∑ k, φ i k * v1 k - ∑ k, φ i k * v0 k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  ring

/-- Feenstra, (4.18), p. 120: when the wage terms are dropped from the pooled regression
(absorbed into the constant `φ₀`), the change in the skilled-labour share is
`Δs = φ₀ + Σₖ φₖ Δln xₖ`, the fixed factors (capital, output) and structural variables. -/
theorem equation_4_18_dropWages {M K : ℕ} (α : Fin M → ℝ) (γ : Fin M → Fin M → ℝ)
    (φ : Fin M → Fin K → ℝ) (u0 u1 : Fin M → ℝ) (v0 v1 : Fin K → ℝ) (i : Fin M) {φ0 : ℝ}
    (h0 : ∑ j, γ i j * (u1 j - u0 j) = φ0) :
    translogShare α γ φ u1 v1 i - translogShare α γ φ u0 v0 i =
      φ0 + ∑ k, φ i k * (v1 k - v0 k) := by
  rw [equation_4_18, h0]

end Feenstra.IntermediateInputs
