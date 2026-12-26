/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Differentiability of solution paths

General lemmas (no economics) that turn a defining equation `F(t, p(t)) = 0` into the
differentiability of the solution path `p`, with the explicit derivative. Two kinds of result:

* `..._exists`: `F` is `Cⁿ` (`n ≠ 0`) at a solution `(t₀, p₀)` and the derivative in the unknown is
  nondegenerate. Then a path through `p₀` exists, is `Cⁿ` at `t₀`, has the stated derivative, and
  near `(t₀, p₀)` the solutions of the equation are exactly the graph of the path
  (implicit function theorem, Mathlib's `ContDiffAt.implicitFunction`).
* `..._hasFDerivAt`, `..._hasDerivAt`: a *given* path of solutions which is merely continuous at
  `t₀` is differentiable there; `F` need only be differentiable at the one point.

Contents:

* vector unknown: `implicitPath_exists`, `implicitPath_hasFDerivAt`, uniqueness
  `solutionPath_eventuallyEq`;
* scalar unknown: `scalarPath_exists`, `scalarPath_hasFDerivAt` (parameter in a normed space),
  `scalarPath_exists_real`, `scalarPath_hasDerivAt` (real parameter, ordinary partial derivatives,
  derivative `-(a / b)`);
* continuity for free when the equation is strictly monotone in the unknown:
  `scalarPath_continuousAt_of_strictMonoOn`, `scalarPath_continuousAt_of_strictAntiOn`, and with
  the derivative `scalarPath_hasDerivAt_of_strictMonoOn`, `scalarPath_hasDerivAt_of_strictAntiOn`;
* separable equations `φ(x) = s`: `separablePath_exists`, `separablePath_hasDerivAt`,
  `separablePath_hasDerivAt_of_strictMonoOn`, `separablePath_hasDerivAt_of_strictAntiOn`;
* two equations in two unknowns with Cramer's rule: `pairPath_exists`, `pairPath_hasFDerivAt`,
  `pairPath_exists_real`, `pairPath_hasDerivAt`; separable systems `φ₁(x, y) = s₁`,
  `φ₂(x, y) = s₂`: `separablePair_exists`, `separablePair_hasDerivAt`;
* linear two-by-two systems with differentiable coefficients: `linearPair_iff`,
  `linearPair_hasDerivAt`, `linearPair_exists`;
* optimisers: `extremumPath_hasDerivAt` (path of local extrema, from the second-order condition)
  and `envelopePath_hasFDerivAt`, `envelopePath_hasDerivAt` (envelope theorem for a continuous
  path of maximisers, with no differentiability of the maximiser).
-/

namespace Feenstra.TwoSectorModels

open Filter Topology Asymptotics
open scoped ContDiff

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Local uniqueness of solution paths: if near `(t₀, p₀)` the solutions are exactly the graph of
`p`, then every path of solutions that is continuous at `t₀` and passes through `p₀` agrees with
`p` near `t₀`. -/
theorem solutionPath_eventuallyEq {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    {S : T × U → Prop} {p q : T → U} {t₀ : T} {p₀ : U}
    (hiff : ∀ᶠ v in 𝓝 (t₀, p₀), S v ↔ v.2 = p v.1) (hq : ContinuousAt q t₀) (hq0 : q t₀ = p₀)
    (hS : ∀ᶠ t in 𝓝 t₀, S (t, q t)) : q =ᶠ[𝓝 t₀] p := by
  have hc : Tendsto (fun t => (t, q t)) (𝓝 t₀) (𝓝 (t₀, p₀)) := by
    rw [← hq0]; exact continuousAt_id.prodMk hq
  filter_upwards [hc.eventually hiff, hS] with t h1 h2
  exact h1.1 h2

/-- Continuous solutions are differentiable (vector unknown): if `F` is differentiable at
`(t₀, p t₀)`, its derivative in the unknown is the isomorphism `B`, and `p` is a path of solutions
of `F(t, p t) = 0` continuous at `t₀`, then `p` is differentiable at `t₀` with derivative
`-B⁻¹ ∘ ∂F/∂t`. -/
theorem implicitPath_hasFDerivAt {F : E × G → H} {F' : E × G →L[ℝ] H} {B : G ≃L[ℝ] H}
    {p : E → G} {t₀ : E} (hF : HasFDerivAt F F' (t₀, p t₀)) (hB : ∀ q, F' (0, q) = B q)
    (hp : ContinuousAt p t₀) (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) :
    HasFDerivAt p (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G)) t₀ := by
  have hc : Tendsto (fun t => (t, p t)) (𝓝 t₀) (𝓝 (t₀, p t₀)) := continuousAt_id.prodMk hp
  -- the increment of the path
  set z : E → E × G := fun t => (t, p t) - (t₀, p t₀) with hz
  set u : E → G := fun t => p t - p t₀ -
    (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G)) (t - t₀) with hu
  have h1 : (fun t => F' (z t)) =o[𝓝 t₀] z := by
    have h := hF.isLittleO.comp_tendsto hc
    refine (h.neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsol] with t ht
    simp only [Function.comp_apply, ht, hsol.self_of_nhds, sub_zero, zero_sub, neg_neg, hz]
  have hzdec : ∀ t, F' (z t) = F' (t - t₀, 0) + B (p t - p t₀) := by
    intro t
    rw [← hB, ← map_add]
    simp [hz]
  have hub : ∀ t, u t = B.symm (F' (z t)) := by
    intro t
    rw [hzdec, map_add, ContinuousLinearEquiv.symm_apply_apply]
    simp only [hu, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe]
    abel
  have h2 : u =o[𝓝 t₀] z := by
    have : u = fun t => (B.symm : H →L[ℝ] G) (F' (z t)) := funext hub
    rw [this]
    exact (ContinuousLinearMap.isBigO_comp _ _ _).trans_isLittleO h1
  have h3 : (fun t => ((0 : E), u t)) =o[𝓝 t₀] z := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)) h2
    simp [Prod.norm_def]
  have h4 : z =O[𝓝 t₀] fun t => t - t₀ := by
    refine h3.right_isBigO_sub.trans ?_
    have : (fun t => z t - ((0 : E), u t)) = fun t =>
        ((ContinuousLinearMap.id ℝ E).prod
          (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G))) (t - t₀) := by
      funext t
      simp only [hz, hu, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
      ext1
      · simp
      · simp only [Prod.snd_sub]; abel
    rw [this]
    exact ContinuousLinearMap.isBigO_comp _ _ _
  exact HasFDerivAt.of_isLittleO (h2.trans_isBigO h4)

/-- Implicit function theorem for solution paths (vector unknown): if `F` is `Cⁿ` (`n ≠ 0`) at a
solution `(t₀, p₀)` of `F = 0` and its derivative in the unknown is the isomorphism `B`, there is
a `Cⁿ` path of solutions through `p₀`, with derivative `-B⁻¹ ∘ ∂F/∂t`, and near `(t₀, p₀)` there
are no other solutions. -/
theorem implicitPath_exists [CompleteSpace E] [CompleteSpace G] [CompleteSpace H] {n : ℕ∞ω}
    (hn : n ≠ 0) {F : E × G → H} {F' : E × G →L[ℝ] H} {B : G ≃L[ℝ] H} {t₀ : E} {p₀ : G}
    (hC : ContDiffAt ℝ n F (t₀, p₀)) (hF : HasFDerivAt F F' (t₀, p₀)) (h0 : F (t₀, p₀) = 0)
    (hB : ∀ q, F' (0, q) = B q) :
    ∃ p : E → G, p t₀ = p₀ ∧ ContDiffAt ℝ n p t₀ ∧
      HasFDerivAt p (-((B.symm : H →L[ℝ] G) ∘L F' ∘L ContinuousLinearMap.inl ℝ E G)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) ∧ ∀ᶠ v in 𝓝 (t₀, p₀), F v = 0 ↔ v.2 = p v.1 := by
  have hinv : (fderiv ℝ F (t₀, p₀) ∘L ContinuousLinearMap.inr ℝ E G).IsInvertible := by
    refine ⟨B, ?_⟩
    ext q
    rw [hF.fderiv]
    simp [hB]
  have hself := hC.implicitFunction_apply_self hn hinv
  have hCp := hC.contDiffAt_implicitFunction hn hinv
  have hev := hC.eventually_apply_implicitFunction hn hinv
  simp only [h0] at hself hCp hev
  refine ⟨hC.implicitFunction hn hinv, hself, hCp, ?_, hev, ?_⟩
  · exact implicitPath_hasFDerivAt (by rw [hself]; exact hF) hB hCp.continuousAt hev
  · filter_upwards [hC.eventually_apply_eq_iff_implicitFunction hn hinv] with v hv
    rw [h0] at hv
    rw [hv, eq_comm]

/-- The isomorphism of `ℝ` given by multiplication by `b ≠ 0`, used for scalar equations. -/
noncomputable def scalarPathEquiv (b : ℝ) (hb : b ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse (b • ContinuousLinearMap.id ℝ ℝ)
    (b⁻¹ • ContinuousLinearMap.id ℝ ℝ) (fun x => by simp [hb]) (fun x => by simp [hb])

/-- The inverse of `scalarPathEquiv b` is multiplication by `b⁻¹`. -/
theorem scalarPathEquiv_symm_apply (b : ℝ) (hb : b ≠ 0) (x : ℝ) :
    (scalarPathEquiv b hb).symm x = b⁻¹ * x := rfl

/-- The derivative of a scalar function in the unknown is multiplication by `F'(0, 1)`. -/
theorem scalarPath_partial (F' : E × ℝ →L[ℝ] ℝ) (hb : F' (0, 1) ≠ 0) (q : ℝ) :
    F' (0, q) = scalarPathEquiv (F' (0, 1)) hb q := by
  have : ((0 : E), q) = q • ((0 : E), (1 : ℝ)) := by simp
  rw [this, map_smul]
  simp [scalarPathEquiv, mul_comm]

/-- The two forms of the derivative of a scalar solution path. -/
theorem scalarPath_derivative_eq (F' : E × ℝ →L[ℝ] ℝ) (hb : F' (0, 1) ≠ 0) :
    -(((scalarPathEquiv (F' (0, 1)) hb).symm : ℝ →L[ℝ] ℝ) ∘L F' ∘L
        ContinuousLinearMap.inl ℝ E ℝ) =
      -((F' (0, 1))⁻¹ • (F' ∘L ContinuousLinearMap.inl ℝ E ℝ)) := by
  ext v
  simp [scalarPathEquiv_symm_apply]

/-- Continuous solutions are differentiable (one equation, one unknown, parameter in a normed
space): if `F(t, p t) = 0` near `t₀`, `p` is continuous at `t₀`, `F` is differentiable at
`(t₀, p t₀)` and `∂F/∂p = F'(0, 1) ≠ 0`, then `p` has derivative `-(∂F/∂p)⁻¹ ∂F/∂t` at `t₀`. -/
theorem scalarPath_hasFDerivAt {F : E × ℝ → ℝ} {F' : E × ℝ →L[ℝ] ℝ} {p : E → ℝ} {t₀ : E}
    (hF : HasFDerivAt F F' (t₀, p t₀)) (hb : F' (0, 1) ≠ 0) (hp : ContinuousAt p t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) :
    HasFDerivAt p (-((F' (0, 1))⁻¹ • (F' ∘L ContinuousLinearMap.inl ℝ E ℝ))) t₀ :=
  scalarPath_derivative_eq F' hb ▸
    implicitPath_hasFDerivAt hF (scalarPath_partial F' hb) hp hsol

/-- Implicit function theorem, one equation in one unknown, parameter in a complete normed space:
a `Cⁿ` path of solutions exists through `(t₀, p₀)`, has derivative `-(∂F/∂p)⁻¹ ∂F/∂t`, and is
locally the only solution. -/
theorem scalarPath_exists [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0) {F : E × ℝ → ℝ}
    {F' : E × ℝ →L[ℝ] ℝ} {t₀ : E} {p₀ : ℝ} (hC : ContDiffAt ℝ n F (t₀, p₀))
    (hF : HasFDerivAt F F' (t₀, p₀)) (h0 : F (t₀, p₀) = 0) (hb : F' (0, 1) ≠ 0) :
    ∃ p : E → ℝ, p t₀ = p₀ ∧ ContDiffAt ℝ n p t₀ ∧
      HasFDerivAt p (-((F' (0, 1))⁻¹ • (F' ∘L ContinuousLinearMap.inl ℝ E ℝ))) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) ∧ ∀ᶠ v in 𝓝 (t₀, p₀), F v = 0 ↔ v.2 = p v.1 :=
  scalarPath_derivative_eq F' hb ▸ implicitPath_exists hn hC hF h0 (scalarPath_partial F' hb)

/-- The partial derivatives of a function of two real variables, read off its derivative. -/
theorem scalarPath_partials_eq {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {t₀ p₀ a b : ℝ}
    (hF : HasFDerivAt F F' (t₀, p₀)) (ha : HasDerivAt (fun t => F (t, p₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b p₀) : F' (1, 0) = a ∧ F' (0, 1) = b := by
  have h1 : HasDerivAt (fun t => F (t, p₀)) (F' (1, 0)) t₀ :=
    hF.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ p₀))
  have h2 : HasDerivAt (fun q => F (t₀, q)) (F' (0, 1)) p₀ :=
    hF.comp_hasDerivAt p₀ ((hasDerivAt_const p₀ t₀).prodMk (hasDerivAt_id p₀))
  exact ⟨h1.unique ha, h2.unique hb⟩

/-- Continuous solutions are differentiable, real parameter, with ordinary partial derivatives:
if `F(t, p t) = 0` near `t₀`, `p` is continuous at `t₀`, `F` is differentiable at `(t₀, p t₀)` with
`∂F/∂t = a` and `∂F/∂p = b ≠ 0`, then `p'(t₀) = -(a / b)`. -/
theorem scalarPath_hasDerivAt {F : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {t₀ a b : ℝ}
    (hF : DifferentiableAt ℝ F (t₀, p t₀)) (ha : HasDerivAt (fun t => F (t, p t₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b (p t₀)) (hb0 : b ≠ 0) (hp : ContinuousAt p t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) : HasDerivAt p (-(a / b)) t₀ := by
  obtain ⟨e1, e2⟩ := scalarPath_partials_eq hF.hasFDerivAt ha hb
  refine (scalarPath_hasFDerivAt hF.hasFDerivAt (by rwa [e2]) hp hsol).hasDerivAt.congr_deriv ?_
  simp [e1, e2, div_eq_inv_mul]

/-- Implicit function theorem, one equation in one unknown, real parameter, with ordinary partial
derivatives `∂F/∂t = a`, `∂F/∂p = b ≠ 0` at the solution `(t₀, p₀)`: a `Cⁿ` path of solutions
exists with `p'(t₀) = -(a / b)` and is locally the only solution. -/
theorem scalarPath_exists_real {n : ℕ∞ω} (hn : n ≠ 0) {F : ℝ × ℝ → ℝ} {t₀ p₀ a b : ℝ}
    (hC : ContDiffAt ℝ n F (t₀, p₀)) (h0 : F (t₀, p₀) = 0)
    (ha : HasDerivAt (fun t => F (t, p₀)) a t₀) (hb : HasDerivAt (fun q => F (t₀, q)) b p₀)
    (hb0 : b ≠ 0) :
    ∃ p : ℝ → ℝ, p t₀ = p₀ ∧ ContDiffAt ℝ n p t₀ ∧ HasDerivAt p (-(a / b)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) ∧ ∀ᶠ v in 𝓝 (t₀, p₀), F v = 0 ↔ v.2 = p v.1 := by
  have hD := hC.differentiableAt hn
  obtain ⟨-, e2⟩ := scalarPath_partials_eq hD.hasFDerivAt ha hb
  obtain ⟨p, hp0, hpC, -, hsol, hiff⟩ :=
    scalarPath_exists hn hC hD.hasFDerivAt h0 (by rwa [e2])
  subst hp0
  exact ⟨p, rfl, hpC, scalarPath_hasDerivAt hD ha hb hb0 hpC.continuousAt hsol, hsol, hiff⟩

/-- Continuity of a solution path from monotonicity: if `F(t, ·)` is strictly increasing on a
neighbourhood `D` of `p t₀` (for `t` near `t₀`), `F(·, q)` is continuous at `t₀` for `q ∈ D`, and
`p t ∈ D` solves `F(t, p t) = 0` near `t₀`, then `p` is continuous at `t₀`. -/
theorem scalarPath_continuousAt_of_strictMonoOn {T : Type*} [TopologicalSpace T] {F : T × ℝ → ℝ}
    {D : Set ℝ} {p : T → ℝ} {t₀ : T} (hD : D ∈ 𝓝 (p t₀))
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) : ContinuousAt p t₀ := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hD
  have hD0 := hmem.self_of_nhds
  have hm0 := hmono.self_of_nhds
  have h0 := hsol.self_of_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt ha hl)
    have hqD : q ∈ D := hsub ⟨(le_max_right _ _).trans_lt hq1, hq2.trans hu⟩
    have hneg : F (t₀, q) < 0 := h0 ▸ hm0 hqD hD0 hq2
    filter_upwards [(hcont q hqD).eventually (Iio_mem_nhds hneg), hmono, hmem, hsol]
      with t h1 h2 h3 h4
    refine ((le_max_left _ _).trans_lt hq1).trans ((h2.lt_iff_lt hqD h3).1 ?_)
    simp only [h4]
    exact h1
  · obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min ha hu)
    have hqD : q ∈ D := hsub ⟨hl.trans hq1, hq2.trans_le (min_le_right _ _)⟩
    have hpos : 0 < F (t₀, q) := h0 ▸ hm0 hD0 hqD hq1
    filter_upwards [(hcont q hqD).eventually (Ioi_mem_nhds hpos), hmono, hmem, hsol]
      with t h1 h2 h3 h4
    refine ((h2.lt_iff_lt h3 hqD).1 ?_).trans (hq2.trans_le (min_le_left _ _))
    simp only [h4]
    exact h1

/-- Continuity of a solution path from monotonicity, `F(t, ·)` strictly decreasing (for example
the first-order condition of a strictly concave problem). -/
theorem scalarPath_continuousAt_of_strictAntiOn {T : Type*} [TopologicalSpace T] {F : T × ℝ → ℝ}
    {D : Set ℝ} {p : T → ℝ} {t₀ : T} (hD : D ∈ 𝓝 (p t₀))
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) : ContinuousAt p t₀ :=
  scalarPath_continuousAt_of_strictMonoOn (F := fun v => -F v) hD
    (hanti.mono fun _ h => h.neg) (fun q hq => (hcont q hq).neg) hmem
    (hsol.mono fun t ht => by simp only [ht, neg_zero])

/-- Solutions of a strictly increasing equation are differentiable, with no continuity assumption
on the path: `p'(t₀) = -(a / b)`. -/
theorem scalarPath_hasDerivAt_of_strictMonoOn {F : ℝ × ℝ → ℝ} {D : Set ℝ} {p : ℝ → ℝ}
    {t₀ a b : ℝ} (hD : D ∈ 𝓝 (p t₀))
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) (hF : DifferentiableAt ℝ F (t₀, p t₀))
    (ha : HasDerivAt (fun t => F (t, p t₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b (p t₀)) (hb0 : b ≠ 0) :
    HasDerivAt p (-(a / b)) t₀ :=
  scalarPath_hasDerivAt hF ha hb hb0
    (scalarPath_continuousAt_of_strictMonoOn hD hmono hcont hmem hsol) hsol

/-- Solutions of a strictly decreasing equation are differentiable, with no continuity assumption
on the path: `p'(t₀) = -(a / b)`. -/
theorem scalarPath_hasDerivAt_of_strictAntiOn {F : ℝ × ℝ → ℝ} {D : Set ℝ} {p : ℝ → ℝ}
    {t₀ a b : ℝ} (hD : D ∈ 𝓝 (p t₀))
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (fun q => F (t, q)) D)
    (hcont : ∀ q ∈ D, ContinuousAt (fun t => F (t, q)) t₀) (hmem : ∀ᶠ t in 𝓝 t₀, p t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, p t) = 0) (hF : DifferentiableAt ℝ F (t₀, p t₀))
    (ha : HasDerivAt (fun t => F (t, p t₀)) a t₀)
    (hb : HasDerivAt (fun q => F (t₀, q)) b (p t₀)) (hb0 : b ≠ 0) :
    HasDerivAt p (-(a / b)) t₀ :=
  scalarPath_hasDerivAt hF ha hb hb0
    (scalarPath_continuousAt_of_strictAntiOn hD hanti hcont hmem hsol) hsol

/-- Separable equation `φ(x(t)) = s(t)`: a continuous solution has `x' = s' / φ'(x)`. -/
theorem separablePath_hasDerivAt {φ s x : ℝ → ℝ} {φ' s' t₀ : ℝ} (hφ : HasDerivAt φ φ' (x t₀))
    (hs : HasDerivAt s s' t₀) (hφ0 : φ' ≠ 0) (hx : ContinuousAt x t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, φ (x t) = s t) : HasDerivAt x (s' / φ') t₀ := by
  have hF : DifferentiableAt ℝ (fun v : ℝ × ℝ => φ v.2 - s v.1) (t₀, x t₀) :=
    (hφ.differentiableAt.comp (t₀, x t₀) differentiableAt_snd).sub
      (hs.differentiableAt.comp (t₀, x t₀) differentiableAt_fst)
  have h := scalarPath_hasDerivAt (F := fun v : ℝ × ℝ => φ v.2 - s v.1) hF
    (hs.const_sub (φ (x t₀))) (hφ.sub_const (s t₀)) hφ0 hx
    (hsol.mono fun t ht => by simp only [ht, sub_self])
  exact h.congr_deriv (by rw [neg_div, neg_neg])

/-- Separable equation `φ(x) = s`: if `φ` is `Cⁿ` at `x₀` with `φ'(x₀) ≠ 0`, the solution is a
`Cⁿ` function of `s` near `φ(x₀)`, with derivative `1 / φ'(x₀)`, and is locally unique. Compose it
with a differentiable `s(t)` for a parametrised right-hand side. -/
theorem separablePath_exists {n : ℕ∞ω} (hn : n ≠ 0) {φ : ℝ → ℝ} {φ' x₀ : ℝ}
    (hC : ContDiffAt ℝ n φ x₀) (hφ : HasDerivAt φ φ' x₀) (hφ0 : φ' ≠ 0) :
    ∃ x : ℝ → ℝ, x (φ x₀) = x₀ ∧ ContDiffAt ℝ n x (φ x₀) ∧ HasDerivAt x (1 / φ') (φ x₀) ∧
      (∀ᶠ s in 𝓝 (φ x₀), φ (x s) = s) ∧
      ∀ᶠ v in 𝓝 (φ x₀, x₀), φ v.2 = v.1 ↔ v.2 = x v.1 := by
  have hCF : ContDiffAt ℝ n (fun v : ℝ × ℝ => φ v.2 - v.1) (φ x₀, x₀) :=
    (ContDiffAt.comp (φ x₀, x₀) hC contDiffAt_snd).sub contDiffAt_fst
  obtain ⟨x, h0, h1, h2, h3, h4⟩ := scalarPath_exists_real hn
    (F := fun v : ℝ × ℝ => φ v.2 - v.1) hCF (sub_self _)
    ((hasDerivAt_id (φ x₀)).const_sub (φ x₀)) (hφ.sub_const (φ x₀)) hφ0
  refine ⟨x, h0, h1, h2.congr_deriv (by rw [neg_div, neg_neg]), ?_, ?_⟩
  · exact h3.mono fun s hs => sub_eq_zero.1 hs
  · exact h4.mono fun v hv => by rw [← hv, sub_eq_zero]

/-- Separable equation `φ(x(t)) = s(t)` with `φ` strictly increasing on a neighbourhood `D` of
`x t₀`: any solution path in `D` has `x' = s' / φ'(x)`; continuity of the path is not assumed. -/
theorem separablePath_hasDerivAt_of_strictMonoOn {φ s x : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ : ℝ}
    (hD : D ∈ 𝓝 (x t₀)) (hmono : StrictMonoOn φ D) (hmem : ∀ᶠ t in 𝓝 t₀, x t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, φ (x t) = s t) (hφ : HasDerivAt φ φ' (x t₀)) (hs : HasDerivAt s s' t₀)
    (hφ0 : φ' ≠ 0) : HasDerivAt x (s' / φ') t₀ := by
  refine separablePath_hasDerivAt hφ hs hφ0 ?_ hsol
  refine scalarPath_continuousAt_of_strictMonoOn (F := fun v : ℝ × ℝ => φ v.2 - s v.1) hD
    (Eventually.of_forall fun t a ha b hb hab => ?_) (fun q _ => ?_) hmem
    (hsol.mono fun t ht => by simp only [ht, sub_self])
  · exact sub_lt_sub_right (hmono ha hb hab) _
  · exact continuousAt_const.sub hs.continuousAt

/-- Separable equation `φ(x(t)) = s(t)` with `φ` strictly decreasing on a neighbourhood `D` of
`x t₀`: any solution path in `D` has `x' = s' / φ'(x)`; continuity of the path is not assumed. -/
theorem separablePath_hasDerivAt_of_strictAntiOn {φ s x : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ : ℝ}
    (hD : D ∈ 𝓝 (x t₀)) (hanti : StrictAntiOn φ D) (hmem : ∀ᶠ t in 𝓝 t₀, x t ∈ D)
    (hsol : ∀ᶠ t in 𝓝 t₀, φ (x t) = s t) (hφ : HasDerivAt φ φ' (x t₀)) (hs : HasDerivAt s s' t₀)
    (hφ0 : φ' ≠ 0) : HasDerivAt x (s' / φ') t₀ := by
  have h := separablePath_hasDerivAt_of_strictMonoOn (φ := fun q => -φ q) (s := fun t => -s t) hD
    hanti.neg hmem (hsol.mono fun t ht => by simp only [ht]) hφ.neg hs.neg (neg_ne_zero.2 hφ0)
  exact h.congr_deriv (neg_div_neg_eq _ _)

/-- The isomorphism of `ℝ²` with matrix `(a, b; c, d)`, `ad - bc ≠ 0`, used for two equations in
two unknowns; its inverse is Cramer's rule. -/
noncomputable def pairPathEquiv (a b c d : ℝ) (hD : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((a * d - b * c)⁻¹ • (d • ContinuousLinearMap.fst ℝ ℝ ℝ -
        b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((a * d - b * c)⁻¹ • (a • ContinuousLinearMap.snd ℝ ℝ ℝ -
        c • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun x => by
      have h := inv_mul_cancel₀ hD
      ext
      · simp
        linear_combination x.1 * h
      · simp
        linear_combination x.2 * h)
    (fun x => by
      have h := inv_mul_cancel₀ hD
      ext
      · simp
        linear_combination x.1 * h
      · simp
        linear_combination x.2 * h)

/-- The inverse of `pairPathEquiv` is Cramer's rule. -/
theorem pairPathEquiv_symm_apply (a b c d : ℝ) (hD : a * d - b * c ≠ 0) (x : ℝ × ℝ) :
    (pairPathEquiv a b c d hD).symm x = ((a * d - b * c)⁻¹ * (d * x.1 - b * x.2),
      (a * d - b * c)⁻¹ * (a * x.2 - c * x.1)) := rfl

/-- The derivative of a pair of functions in the two unknowns, as the matrix of partials. -/
theorem pairPath_partial (F₁' F₂' : E × ℝ × ℝ →L[ℝ] ℝ)
    (hD : F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0) ≠ 0) (q : ℝ × ℝ) :
    (F₁'.prod F₂') (0, q) = pairPathEquiv (F₁' (0, 1, 0)) (F₁' (0, 0, 1)) (F₂' (0, 1, 0))
      (F₂' (0, 0, 1)) hD q := by
  have e : ((0 : E), q) =
      q.1 • ((0 : E), (1 : ℝ), (0 : ℝ)) + q.2 • ((0 : E), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [e, map_add, map_smul, map_smul]
  ext
  · simp [pairPathEquiv, mul_comm]
  · simp [pairPathEquiv, mul_comm]

/-- Continuous solutions are differentiable (two equations, two unknowns, parameter in a normed
space). If `(x, y)` solves `F₁(t, x, y) = 0`, `F₂(t, x, y) = 0` near `t₀`, is continuous at `t₀`,
and `D = F₁ₓF₂ᵧ - F₁ᵧF₂ₓ ≠ 0` there, then `x` and `y` are differentiable at `t₀` with Cramer's
derivatives `x' = (F₁ᵧ F₂ₜ - F₂ᵧ F₁ₜ)/D`, `y' = (F₂ₓ F₁ₜ - F₁ₓ F₂ₜ)/D`. -/
theorem pairPath_hasFDerivAt {F₁ F₂ : E × ℝ × ℝ → ℝ} {F₁' F₂' : E × ℝ × ℝ →L[ℝ] ℝ}
    {x y : E → ℝ} {t₀ : E} (hF₁ : HasFDerivAt F₁ F₁' (t₀, x t₀, y t₀))
    (hF₂ : HasFDerivAt F₂ F₂' (t₀, x t₀, y t₀))
    (hD : F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0) ≠ 0)
    (hx : ContinuousAt x t₀) (hy : ContinuousAt y t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0) (h₂ : ∀ᶠ t in 𝓝 t₀, F₂ (t, x t, y t) = 0) :
    HasFDerivAt x ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₁' (0, 0, 1) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₂' (0, 0, 1) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ ∧
      HasFDerivAt y ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₂' (0, 1, 0) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₁' (0, 1, 0) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ := by
  have h := implicitPath_hasFDerivAt (F := fun v => (F₁ v, F₂ v)) (p := fun t => (x t, y t))
    (hF₁.prodMk hF₂) (pairPath_partial F₁' F₂' hD) (hx.prodMk hy)
    (by filter_upwards [h₁, h₂] with t a b; simp only [a, b]; rfl)
  constructor
  · refine (hasFDerivAt_fst.comp t₀ h).congr_fderiv ?_
    ext v
    simp [pairPathEquiv_symm_apply]
    ring
  · refine (hasFDerivAt_snd.comp t₀ h).congr_fderiv ?_
    ext v
    simp [pairPathEquiv_symm_apply]
    ring

/-- Implicit function theorem, two equations in two unknowns, parameter in a complete normed
space, with explicit determinant `D ≠ 0`: a `Cⁿ` pair of paths of solutions exists through
`(x₀, y₀)`, with Cramer's derivatives, and is locally the only solution. -/
theorem pairPath_exists [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0) {F₁ F₂ : E × ℝ × ℝ → ℝ}
    {F₁' F₂' : E × ℝ × ℝ →L[ℝ] ℝ} {t₀ : E} {x₀ y₀ : ℝ} (hC₁ : ContDiffAt ℝ n F₁ (t₀, x₀, y₀))
    (hC₂ : ContDiffAt ℝ n F₂ (t₀, x₀, y₀)) (hF₁ : HasFDerivAt F₁ F₁' (t₀, x₀, y₀))
    (hF₂ : HasFDerivAt F₂ F₂' (t₀, x₀, y₀)) (h₁ : F₁ (t₀, x₀, y₀) = 0)
    (h₂ : F₂ (t₀, x₀, y₀) = 0)
    (hD : F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0) ≠ 0) :
    ∃ x y : E → ℝ, x t₀ = x₀ ∧ y t₀ = y₀ ∧ ContDiffAt ℝ n x t₀ ∧ ContDiffAt ℝ n y t₀ ∧
      HasFDerivAt x ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₁' (0, 0, 1) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₂' (0, 0, 1) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ ∧
      HasFDerivAt y ((F₁' (0, 1, 0) * F₂' (0, 0, 1) - F₁' (0, 0, 1) * F₂' (0, 1, 0))⁻¹ •
        (F₂' (0, 1, 0) • (F₁' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)) -
          F₁' (0, 1, 0) • (F₂' ∘L ContinuousLinearMap.inl ℝ E (ℝ × ℝ)))) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0 ∧ F₂ (t, x t, y t) = 0) ∧
      ∀ᶠ v in 𝓝 (t₀, x₀, y₀), (F₁ v = 0 ∧ F₂ v = 0) ↔ v.2 = (x v.1, y v.1) := by
  obtain ⟨p, hp0, hpC, -, hsol, hiff⟩ := implicitPath_exists hn (F := fun v => (F₁ v, F₂ v))
    (hC₁.prodMk hC₂) (hF₁.prodMk hF₂) (by simp only [h₁, h₂]; rfl) (pairPath_partial F₁' F₂' hD)
  have hs : ∀ᶠ t in 𝓝 t₀, F₁ (t, (p t).1, (p t).2) = 0 ∧ F₂ (t, (p t).1, (p t).2) = 0 :=
    hsol.mono fun t ht => Prod.mk_eq_zero.1 ht
  have hx0 : (p t₀).1 = x₀ := by rw [hp0]
  have hy0 : (p t₀).2 = y₀ := by rw [hp0]
  have hxC : ContDiffAt ℝ n (fun t => (p t).1) t₀ := contDiffAt_fst.comp t₀ hpC
  have hyC : ContDiffAt ℝ n (fun t => (p t).2) t₀ := contDiffAt_snd.comp t₀ hpC
  obtain ⟨hx, hy⟩ := pairPath_hasFDerivAt (x := fun t => (p t).1) (y := fun t => (p t).2)
    (by simp only [hx0, hy0]; exact hF₁) (by simp only [hx0, hy0]; exact hF₂) hD
    hxC.continuousAt hyC.continuousAt (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
  exact ⟨fun t => (p t).1, fun t => (p t).2, hx0, hy0, hxC, hyC, hx, hy, hs,
    hiff.mono fun v hv => by rw [← Prod.mk_eq_zero]; exact hv⟩

/-- The partial derivatives of a function of three real variables, read off its derivative. -/
theorem pairPath_partials_eq {F : ℝ × ℝ × ℝ → ℝ} {F' : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t₀ x₀ y₀ a₀ a₁ a₂ : ℝ} (hF : HasFDerivAt F F' (t₀, x₀, y₀))
    (h0 : HasDerivAt (fun t => F (t, x₀, y₀)) a₀ t₀)
    (h1 : HasDerivAt (fun u => F (t₀, u, y₀)) a₁ x₀)
    (h2 : HasDerivAt (fun u => F (t₀, x₀, u)) a₂ y₀) :
    F' (1, 0, 0) = a₀ ∧ F' (0, 1, 0) = a₁ ∧ F' (0, 0, 1) = a₂ := by
  have e0 : HasDerivAt (fun t => F (t, x₀, y₀)) (F' (1, 0, 0)) t₀ :=
    hF.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (x₀, y₀)))
  have e1 : HasDerivAt (fun u => F (t₀, u, y₀)) (F' (0, 1, 0)) x₀ :=
    hF.comp_hasDerivAt x₀ ((hasDerivAt_const x₀ t₀).prodMk
      ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ y₀)))
  have e2 : HasDerivAt (fun u => F (t₀, x₀, u)) (F' (0, 0, 1)) y₀ :=
    hF.comp_hasDerivAt y₀ ((hasDerivAt_const y₀ t₀).prodMk
      ((hasDerivAt_const y₀ x₀).prodMk (hasDerivAt_id y₀)))
  exact ⟨e0.unique h0, e1.unique h1, e2.unique h2⟩

/-- Continuous solutions are differentiable, two equations in two unknowns, real parameter, with
ordinary partial derivatives: `(a₀, a₁, a₂)` those of `F₁` and `(b₀, b₁, b₂)` those of `F₂` in
`(t, x, y)`, `D = a₁b₂ - a₂b₁ ≠ 0`. Then `x' = (a₂b₀ - b₂a₀)/D` and `y' = (b₁a₀ - a₁b₀)/D`. -/
theorem pairPath_hasDerivAt {F₁ F₂ : ℝ × ℝ × ℝ → ℝ} {x y : ℝ → ℝ} {t₀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ (t₀, x t₀, y t₀)) (hF₂ : DifferentiableAt ℝ F₂ (t₀, x t₀, y t₀))
    (ha₀ : HasDerivAt (fun t => F₁ (t, x t₀, y t₀)) a₀ t₀)
    (ha₁ : HasDerivAt (fun u => F₁ (t₀, u, y t₀)) a₁ (x t₀))
    (ha₂ : HasDerivAt (fun u => F₁ (t₀, x t₀, u)) a₂ (y t₀))
    (hb₀ : HasDerivAt (fun t => F₂ (t, x t₀, y t₀)) b₀ t₀)
    (hb₁ : HasDerivAt (fun u => F₂ (t₀, u, y t₀)) b₁ (x t₀))
    (hb₂ : HasDerivAt (fun u => F₂ (t₀, x t₀, u)) b₂ (y t₀))
    (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hx : ContinuousAt x t₀) (hy : ContinuousAt y t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0) (h₂ : ∀ᶠ t in 𝓝 t₀, F₂ (t, x t, y t) = 0) :
    HasDerivAt x ((a₂ * b₀ - b₂ * a₀) / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      HasDerivAt y ((b₁ * a₀ - a₁ * b₀) / (a₁ * b₂ - a₂ * b₁)) t₀ := by
  obtain ⟨p0, p1, p2⟩ := pairPath_partials_eq hF₁.hasFDerivAt ha₀ ha₁ ha₂
  obtain ⟨q0, q1, q2⟩ := pairPath_partials_eq hF₂.hasFDerivAt hb₀ hb₁ hb₂
  obtain ⟨h3, h4⟩ := pairPath_hasFDerivAt hF₁.hasFDerivAt hF₂.hasFDerivAt
    (by rwa [p1, p2, q1, q2]) hx hy h₁ h₂
  rw [p1, p2, q1, q2] at h3 h4
  constructor
  · refine h3.hasDerivAt.congr_deriv ?_
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [show ((1 : ℝ), (0 : ℝ × ℝ)) = (1, 0, 0) from rfl, p0, q0, div_eq_inv_mul]
  · refine h4.hasDerivAt.congr_deriv ?_
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [show ((1 : ℝ), (0 : ℝ × ℝ)) = (1, 0, 0) from rfl, p0, q0, div_eq_inv_mul]

/-- Implicit function theorem, two equations in two unknowns, real parameter, with ordinary
partial derivatives (notation of `pairPath_hasDerivAt`) and `a₁b₂ - a₂b₁ ≠ 0`. -/
theorem pairPath_exists_real {n : ℕ∞ω} (hn : n ≠ 0) {F₁ F₂ : ℝ × ℝ × ℝ → ℝ}
    {t₀ x₀ y₀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (hC₁ : ContDiffAt ℝ n F₁ (t₀, x₀, y₀))
    (hC₂ : ContDiffAt ℝ n F₂ (t₀, x₀, y₀)) (h₁ : F₁ (t₀, x₀, y₀) = 0) (h₂ : F₂ (t₀, x₀, y₀) = 0)
    (ha₀ : HasDerivAt (fun t => F₁ (t, x₀, y₀)) a₀ t₀)
    (ha₁ : HasDerivAt (fun u => F₁ (t₀, u, y₀)) a₁ x₀)
    (ha₂ : HasDerivAt (fun u => F₁ (t₀, x₀, u)) a₂ y₀)
    (hb₀ : HasDerivAt (fun t => F₂ (t, x₀, y₀)) b₀ t₀)
    (hb₁ : HasDerivAt (fun u => F₂ (t₀, u, y₀)) b₁ x₀)
    (hb₂ : HasDerivAt (fun u => F₂ (t₀, x₀, u)) b₂ y₀) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ x y : ℝ → ℝ, x t₀ = x₀ ∧ y t₀ = y₀ ∧ ContDiffAt ℝ n x t₀ ∧ ContDiffAt ℝ n y t₀ ∧
      HasDerivAt x ((a₂ * b₀ - b₂ * a₀) / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      HasDerivAt y ((b₁ * a₀ - a₁ * b₀) / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, F₁ (t, x t, y t) = 0 ∧ F₂ (t, x t, y t) = 0) ∧
      ∀ᶠ v in 𝓝 (t₀, x₀, y₀), (F₁ v = 0 ∧ F₂ v = 0) ↔ v.2 = (x v.1, y v.1) := by
  have hF₁ := hC₁.differentiableAt hn
  have hF₂ := hC₂.differentiableAt hn
  obtain ⟨-, p1, p2⟩ := pairPath_partials_eq hF₁.hasFDerivAt ha₀ ha₁ ha₂
  obtain ⟨-, q1, q2⟩ := pairPath_partials_eq hF₂.hasFDerivAt hb₀ hb₁ hb₂
  obtain ⟨x, y, hx0, hy0, hxC, hyC, -, -, hsol, hiff⟩ := pairPath_exists hn hC₁ hC₂
    hF₁.hasFDerivAt hF₂.hasFDerivAt h₁ h₂ (by rwa [p1, p2, q1, q2])
  subst hx0 hy0
  obtain ⟨hx, hy⟩ := pairPath_hasDerivAt hF₁ hF₂ ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hD hxC.continuousAt
    hyC.continuousAt (hsol.mono fun _ h => h.1) (hsol.mono fun _ h => h.2)
  exact ⟨x, y, rfl, rfl, hxC, hyC, hx, hy, hsol, hiff⟩

/-- Separable system `φ₁(x, y) = s₁(t)`, `φ₂(x, y) = s₂(t)`, with gradients `(a₁, a₂)`,
`(b₁, b₂)` at the solution and `D = a₁b₂ - a₂b₁ ≠ 0`: a continuous solution path has
`x' = (b₂s₁' - a₂s₂')/D`, `y' = (a₁s₂' - b₁s₁')/D`. -/
theorem separablePair_hasDerivAt {φ₁ φ₂ : ℝ × ℝ → ℝ} {s₁ s₂ x y : ℝ → ℝ}
    {t₀ a₁ a₂ b₁ b₂ s₁' s₂' : ℝ}
    (hφ₁ : HasFDerivAt φ₁ (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t₀, y t₀))
    (hφ₂ : HasFDerivAt φ₂ (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t₀, y t₀))
    (hs₁ : HasDerivAt s₁ s₁' t₀) (hs₂ : HasDerivAt s₂ s₂' t₀) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hx : ContinuousAt x t₀) (hy : ContinuousAt y t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, φ₁ (x t, y t) = s₁ t) (h₂ : ∀ᶠ t in 𝓝 t₀, φ₂ (x t, y t) = s₂ t) :
    HasDerivAt x ((b₂ * s₁' - a₂ * s₂') / (a₁ * b₂ - a₂ * b₁)) t₀ ∧
      HasDerivAt y ((a₁ * s₂' - b₁ * s₁') / (a₁ * b₂ - a₂ * b₁)) t₀ := by
  have key : ∀ {φ : ℝ × ℝ → ℝ} {s : ℝ → ℝ} {a b s' : ℝ},
      HasFDerivAt φ (a • ContinuousLinearMap.fst ℝ ℝ ℝ +
        b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t₀, y t₀) → HasDerivAt s s' t₀ →
      DifferentiableAt ℝ (fun v : ℝ × ℝ × ℝ => φ v.2 - s v.1) (t₀, x t₀, y t₀) ∧
        HasDerivAt (fun t => φ (x t₀, y t₀) - s t) (-s') t₀ ∧
        HasDerivAt (fun u => φ (u, y t₀) - s t₀) a (x t₀) ∧
        HasDerivAt (fun u => φ (x t₀, u) - s t₀) b (y t₀) := by
    intro φ s a b s' hφ hs
    refine ⟨?_, hs.const_sub _, HasDerivAt.sub_const _ ?_, HasDerivAt.sub_const _ ?_⟩
    · exact (DifferentiableAt.comp (t₀, x t₀, y t₀) hφ.differentiableAt differentiableAt_snd).sub
        (DifferentiableAt.comp (t₀, x t₀, y t₀) hs.differentiableAt differentiableAt_fst)
    · have e : HasDerivAt (fun u : ℝ => (u, y t₀)) ((1 : ℝ), (0 : ℝ)) (x t₀) :=
        (hasDerivAt_id (x t₀)).prodMk (hasDerivAt_const (x t₀) (y t₀))
      exact (hφ.comp_hasDerivAt (x t₀) e).congr_deriv (by simp)
    · have e : HasDerivAt (fun u : ℝ => (x t₀, u)) ((0 : ℝ), (1 : ℝ)) (y t₀) :=
        (hasDerivAt_const (y t₀) (x t₀)).prodMk (hasDerivAt_id (y t₀))
      exact (hφ.comp_hasDerivAt (y t₀) e).congr_deriv (by simp)
  obtain ⟨d1, p0, p1, p2⟩ := key hφ₁ hs₁
  obtain ⟨d2, q0, q1, q2⟩ := key hφ₂ hs₂
  obtain ⟨hx', hy'⟩ := pairPath_hasDerivAt (F₁ := fun v : ℝ × ℝ × ℝ => φ₁ v.2 - s₁ v.1)
    (F₂ := fun v : ℝ × ℝ × ℝ => φ₂ v.2 - s₂ v.1) d1 d2 p0 p1 p2 q0 q1 q2 hD hx hy
    (h₁.mono fun t ht => by simp only [ht, sub_self])
    (h₂.mono fun t ht => by simp only [ht, sub_self])
  exact ⟨hx'.congr_deriv (by ring), hy'.congr_deriv (by ring)⟩

/-- Separable system `φ₁(x, y) = s₁`, `φ₂(x, y) = s₂` (inverse function theorem in two unknowns):
with gradients `(a₁, a₂)`, `(b₁, b₂)` at `(x₀, y₀)` and `D = a₁b₂ - a₂b₁ ≠ 0`, the solution is a
`Cⁿ` function `(X, Y)` of `s = (s₁, s₂)` near `s⁰ = (φ₁(x₀, y₀), φ₂(x₀, y₀))`, locally unique, with
`∂X/∂s₁ = b₂/D`, `∂X/∂s₂ = -a₂/D`, `∂Y/∂s₁ = -b₁/D`, `∂Y/∂s₂ = a₁/D`. -/
theorem separablePair_exists {n : ℕ∞ω} (hn : n ≠ 0) {φ₁ φ₂ : ℝ × ℝ → ℝ}
    {x₀ y₀ a₁ a₂ b₁ b₂ : ℝ} {s₀ : ℝ × ℝ} (hC₁ : ContDiffAt ℝ n φ₁ (x₀, y₀))
    (hC₂ : ContDiffAt ℝ n φ₂ (x₀, y₀))
    (hφ₁ : HasFDerivAt φ₁ (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hφ₂ : HasFDerivAt φ₂ (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (h₁ : φ₁ (x₀, y₀) = s₀.1) (h₂ : φ₂ (x₀, y₀) = s₀.2) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ X Y : ℝ × ℝ → ℝ, X s₀ = x₀ ∧ Y s₀ = y₀ ∧ ContDiffAt ℝ n X s₀ ∧ ContDiffAt ℝ n Y s₀ ∧
      HasFDerivAt X ((a₁ * b₂ - a₂ * b₁)⁻¹ • (b₂ • ContinuousLinearMap.fst ℝ ℝ ℝ -
        a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) s₀ ∧
      HasFDerivAt Y ((a₁ * b₂ - a₂ * b₁)⁻¹ • (a₁ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)) s₀ ∧
      (∀ᶠ s in 𝓝 s₀, φ₁ (X s, Y s) = s.1 ∧ φ₂ (X s, Y s) = s.2) ∧
      ∀ᶠ v in 𝓝 (s₀, x₀, y₀), (φ₁ v.2 = v.1.1 ∧ φ₂ v.2 = v.1.2) ↔ v.2 = (X v.1, Y v.1) := by
  have hC : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffAt ℝ n φ (x₀, y₀) →
      ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℝ × ℝ => φ v.2) (s₀, x₀, y₀) := fun h =>
    ContDiffAt.comp (s₀, x₀, y₀) h contDiffAt_snd
  have hd : ∀ {φ : ℝ × ℝ → ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ}, HasFDerivAt φ φ' (x₀, y₀) →
      HasFDerivAt (fun v : (ℝ × ℝ) × ℝ × ℝ => φ v.2)
        (φ' ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) (s₀, x₀, y₀) := fun h =>
    HasFDerivAt.comp (s₀, x₀, y₀) h hasFDerivAt_snd
  have hπ₁ : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ × ℝ => v.1.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (s₀, x₀, y₀) := hasFDerivAt_fst.comp (s₀, x₀, y₀) hasFDerivAt_fst
  have hπ₂ : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ × ℝ => v.1.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (s₀, x₀, y₀) := hasFDerivAt_snd.comp (s₀, x₀, y₀) hasFDerivAt_fst
  obtain ⟨X, Y, hX0, hY0, hXC, hYC, hX, hY, hsol, hiff⟩ := pairPath_exists hn
    (F₁ := fun v : (ℝ × ℝ) × ℝ × ℝ => φ₁ v.2 - v.1.1)
    (F₂ := fun v : (ℝ × ℝ) × ℝ × ℝ => φ₂ v.2 - v.1.2)
    ((hC hC₁).sub (by fun_prop)) ((hC hC₂).sub (by fun_prop)) ((hd hφ₁).sub hπ₁)
    ((hd hφ₂).sub hπ₂) (sub_eq_zero.2 h₁) (sub_eq_zero.2 h₂) (by simpa using hD)
  refine ⟨X, Y, hX0, hY0, hXC, hYC, hX.congr_fderiv ?_, hY.congr_fderiv ?_, ?_, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · exact hsol.mono fun s hs => ⟨sub_eq_zero.1 hs.1, sub_eq_zero.1 hs.2⟩
  · exact hiff.mono fun v hv => by rw [← hv, sub_eq_zero, sub_eq_zero]

/-- Cramer's rule for `a x + b y = u`, `c x + d y = v` with `ad - bc ≠ 0`. -/
theorem linearPair_iff {a b c d u v x y : ℝ} (hD : a * d - b * c ≠ 0) :
    (a * x + b * y = u ∧ c * x + d * y = v) ↔
      x = (d * u - b * v) / (a * d - b * c) ∧ y = (a * v - c * u) / (a * d - b * c) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> rw [eq_div_iff hD] <;> ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD] <;> ring

/-- Linear systems with differentiable data: if near `t₀` the pair `(x, y)` solves
`a x + b y = u`, `c x + d y = v`, where all six data are functions of `t` differentiable at `t₀`,
and `D = ad - bc ≠ 0` at `t₀`, then `x` and `y` are differentiable at `t₀` with
`x' = (d ũ - b ṽ)/D`, `y' = (a ṽ - c ũ)/D`, where `ũ = u' - a'x - b'y`, `ṽ = v' - c'x - d'y`. No
continuity of the solution is assumed. -/
theorem linearPair_hasDerivAt {a b c d u v x y : ℝ → ℝ} {a' b' c' d' u' v' t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) (hc : HasDerivAt c c' t₀)
    (hd : HasDerivAt d d' t₀) (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀)
    (hD : a t₀ * d t₀ - b t₀ * c t₀ ≠ 0)
    (hsol : ∀ᶠ t in 𝓝 t₀, a t * x t + b t * y t = u t ∧ c t * x t + d t * y t = v t) :
    HasDerivAt x ((d t₀ * (u' - a' * x t₀ - b' * y t₀) - b t₀ * (v' - c' * x t₀ - d' * y t₀)) /
        (a t₀ * d t₀ - b t₀ * c t₀)) t₀ ∧
      HasDerivAt y ((a t₀ * (v' - c' * x t₀ - d' * y t₀) -
        c t₀ * (u' - a' * x t₀ - b' * y t₀)) / (a t₀ * d t₀ - b t₀ * c t₀)) t₀ := by
  have hdet := (ha.mul hd).sub (hb.mul hc)
  have hne : ∀ᶠ t in 𝓝 t₀, a t * d t - b t * c t ≠ 0 :=
    hdet.continuousAt.eventually_ne hD
  have hx := ((hd.mul hu).sub (hb.mul hv)).div hdet hD
  have hy := ((ha.mul hv).sub (hc.mul hu)).div hdet hD
  obtain ⟨e1, e2⟩ := hsol.self_of_nhds
  constructor
  · refine (hx.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hsol, hne] with t h1 h2
      exact ((linearPair_iff h2).1 h1).1
    · simp only [Pi.sub_apply, Pi.mul_apply]
      rw [← e1, ← e2, div_eq_div_iff (pow_ne_zero 2 hD) hD]
      ring
  · refine (hy.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hsol, hne] with t h1 h2
      exact ((linearPair_iff h2).1 h1).2
    · simp only [Pi.sub_apply, Pi.mul_apply]
      rw [← e1, ← e2, div_eq_div_iff (pow_ne_zero 2 hD) hD]
      ring

/-- Linear systems with differentiable data and `ad - bc ≠ 0` at `t₀` have a path of solutions near
`t₀` (any two such paths agree near `t₀` by `linearPair_iff`; the derivatives are those of
`linearPair_hasDerivAt`). -/
theorem linearPair_exists {a b c d u v : ℝ → ℝ} {t₀ : ℝ} (ha : ContinuousAt a t₀)
    (hb : ContinuousAt b t₀) (hc : ContinuousAt c t₀) (hd : ContinuousAt d t₀)
    (hD : a t₀ * d t₀ - b t₀ * c t₀ ≠ 0) :
    ∃ x y : ℝ → ℝ,
      ∀ᶠ t in 𝓝 t₀, a t * x t + b t * y t = u t ∧ c t * x t + d t * y t = v t := by
  refine ⟨fun t => (d t * u t - b t * v t) / (a t * d t - b t * c t),
    fun t => (a t * v t - c t * u t) / (a t * d t - b t * c t), ?_⟩
  filter_upwards [((ha.mul hd).sub (hb.mul hc)).eventually_ne hD] with t ht
  exact (linearPair_iff ht).2 ⟨rfl, rfl⟩

/-- Paths of local extrema (maximisers or minimisers): let `x(t)` be a local extremum of
`Φ(t, ·)` for `t` near `t₀`, continuous at `t₀`, and let `g(t, q) = ∂Φ/∂q(t, q)` along the path be
differentiable at `(t₀, x t₀)` with `∂g/∂t = a` and `∂g/∂q = b ≠ 0` (the second-order condition).
Then `x'(t₀) = -(a / b)`. -/
theorem extremumPath_hasDerivAt {Φ : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t₀ a b : ℝ}
    (hext : ∀ᶠ t in 𝓝 t₀, IsLocalExtr (Φ t) (x t))
    (hΦ : ∀ᶠ t in 𝓝 t₀, HasDerivAt (Φ t) (g (t, x t)) (x t))
    (hg : DifferentiableAt ℝ g (t₀, x t₀)) (ha : HasDerivAt (fun t => g (t, x t₀)) a t₀)
    (hb : HasDerivAt (fun q => g (t₀, q)) b (x t₀)) (hb0 : b ≠ 0) (hx : ContinuousAt x t₀) :
    HasDerivAt x (-(a / b)) t₀ :=
  scalarPath_hasDerivAt hg ha hb hb0 hx
    (by filter_upwards [hext, hΦ] with t h1 h2; exact h1.hasDerivAt_eq_zero h2)

/-- Envelope theorem for a continuous path of maximisers: if near `t₀` the choice `x t` is at least
as good as `x t₀` at `t`, and `x t₀` at least as good as `x t` at `t₀`, `Φ` is strictly
differentiable at `(t₀, x t₀)` and `x` is continuous at `t₀`, then the value `Φ(t, x t)` has
derivative `∂Φ/∂t`. No differentiability of the maximiser, and no second-order condition. -/
theorem envelopePath_hasFDerivAt {Φ : E × G → ℝ} {Φ' : E × G →L[ℝ] ℝ} {x : E → G} {t₀ : E}
    (hΦ : HasStrictFDerivAt Φ Φ' (t₀, x t₀)) (hx : ContinuousAt x t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, Φ (t, x t₀) ≤ Φ (t, x t))
    (h₂ : ∀ᶠ t in 𝓝 t₀, Φ (t₀, x t) ≤ Φ (t₀, x t₀)) :
    HasFDerivAt (fun t => Φ (t, x t)) (Φ' ∘L ContinuousLinearMap.inl ℝ E G) t₀ := by
  have ho := hΦ.isLittleO
  have hc0 : Tendsto (fun t => (((t, x t₀), (t₀, x t₀)) : (E × G) × E × G)) (𝓝 t₀)
      (𝓝 ((t₀, x t₀), (t₀, x t₀))) :=
    (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
  have hc1 : Tendsto (fun t => (((t, x t), (t₀, x t)) : (E × G) × E × G)) (𝓝 t₀)
      (𝓝 ((t₀, x t₀), (t₀, x t₀))) :=
    (continuousAt_id.prodMk hx).prodMk (continuousAt_const.prodMk hx)
  refine HasFDerivAt.of_isLittleO (isLittleO_iff.2 fun ε hε => ?_)
  filter_upwards [h₁, h₂, (isLittleO_iff.1 (ho.comp_tendsto hc0) hε),
    (isLittleO_iff.1 (ho.comp_tendsto hc1) hε)] with t a1 a2 a3 a4
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    norm_nonneg, sup_of_le_left, Real.norm_eq_abs] at a3 a4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Real.norm_eq_abs]
  rw [abs_le] at a3 a4 ⊢
  constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]

/-- Envelope theorem, real parameter: with the hypotheses of `envelopePath_hasFDerivAt`, the value
`Φ(t, x t)` of a continuous path of maximisers has derivative `a = ∂Φ/∂t(t₀, x t₀)`. -/
theorem envelopePath_hasDerivAt {Φ : ℝ × G → ℝ} {Φ' : ℝ × G →L[ℝ] ℝ} {x : ℝ → G} {t₀ a : ℝ}
    (hΦ : HasStrictFDerivAt Φ Φ' (t₀, x t₀)) (ha : HasDerivAt (fun t => Φ (t, x t₀)) a t₀)
    (hx : ContinuousAt x t₀) (h₁ : ∀ᶠ t in 𝓝 t₀, Φ (t, x t₀) ≤ Φ (t, x t))
    (h₂ : ∀ᶠ t in 𝓝 t₀, Φ (t₀, x t) ≤ Φ (t₀, x t₀)) :
    HasDerivAt (fun t => Φ (t, x t)) a t₀ := by
  have e : HasDerivAt (fun t => Φ (t, x t₀)) (Φ' (1, 0)) t₀ :=
    hΦ.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (x t₀)))
  refine (envelopePath_hasFDerivAt hΦ hx h₁ h₂).hasDerivAt.congr_deriv ?_
  simpa using e.unique ha

end Feenstra.TwoSectorModels
