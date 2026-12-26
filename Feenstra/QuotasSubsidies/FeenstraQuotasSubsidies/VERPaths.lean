/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.VER
import FeenstraTariffsDumping.MonotonePaths
import Mathlib.Topology.Compactness.Compact

/-!
# The envelope theorem and the markup under a voluntary export restraint, without assumed
differentiability (Feenstra, Ch. 8, pp. 267–270)

Equation (8.16) gives the change in the quality-adjusted prices `qᵢ = μ (gᵢ(zᵢ) + λ)/f(zᵢ)` with the
shadow price `λ` of the export restraint. `VER.ver_envelope` and `VER.equation_8_16` assume that the
minimised cost `m(λ) = min_z (g(z) + λ)/f(z)` and the markup `μ(λ)` are differentiable. Here both
are derived.

* `ver_envelope_of_quality`: `m' = 1/f(z)` whenever the chosen quality `f(z(λ))` is continuous.
* `ver_quality_continuousAt`: it is continuous when the characteristics lie in a compact set, `f`
  and `g` are continuous, and all minimisers at `λ₀` have the same quality.
* `ver_envelope_solved`, `ver_envelope_exists`; `ver_envelope_needs_unique`: if two minimisers have
  different qualities, `m` has a kink.
* `verMarkup_iff`: with CES demands, the markup equation (8.8)–(8.9) of a firm selling the goods
  `F`, given the rivals' prices, is `A(λ) = B ((σ - 1)μ - σ) μ^(σ - 1)`, whose right side is
  strictly increasing for `μ > 1`; hence `verMarkup_hasDerivAt`, `verMarkup_exists`.
  `IsVERMarkup.foc`: such a markup solves the first-order conditions of (8.11).
* `equation_8_16_solved`, `equation_8_16_exists`: (8.16) from primitives, with `dμ/dλ < 0`;
  `equation_8_16_exists_example`.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology Set
open Feenstra.TariffsDumping Feenstra.TwoSectorModels

/-- The cost inclusive of the shadow price per unit of quality, `(g(z) + λ)/f(z)`, which the
characteristics minimise under the export restraint (Feenstra p. 268, after (8.11)). -/
noncomputable def verUnitCost {Z : Type*} (f g : Z → ℝ) (lam : ℝ) (z : Z) : ℝ := (g z + lam) / f z

/-- Feenstra, envelope theorem, p. 270: if `z(λ)` minimises `(g + λ)/f` on `K` for `λ` near `λ₀`,
`f > 0` on `K`, and the chosen quality `f(z(λ))` is continuous at `λ₀`, then the minimised cost is
differentiable at `λ₀` with derivative `1/f(z(λ₀))`. No smoothness of `f`, `g` or `z` is needed. -/
theorem ver_envelope_of_quality {Z : Type*} {f g : Z → ℝ} {K : Set Z} {z : ℝ → Z} {lam0 : ℝ}
    (hf : ∀ v ∈ K, 0 < f v)
    (hmin : ∀ᶠ lam in 𝓝 lam0, z lam ∈ K ∧
      ∀ v ∈ K, verUnitCost f g lam (z lam) ≤ verUnitCost f g lam v)
    (hq : ContinuousAt (fun lam => f (z lam)) lam0) :
    HasDerivAt (fun lam => verUnitCost f g lam (z lam)) (1 / f (z lam0)) lam0 := by
  obtain ⟨h0, h0min⟩ := hmin.self_of_nhds
  have hf0 := hf _ h0
  have hinv : ContinuousAt (fun lam => 1 / f (z lam)) lam0 := continuousAt_const.div hq hf0.ne'
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hmin, Metric.continuousAt_iff'.1 hinv c hc] with lam hlam hcl
  obtain ⟨h1, h1min⟩ := hlam
  have e1 := h1min _ h0
  have e2 := h0min _ h1
  have hsplit : ∀ v l, verUnitCost f g l v = verUnitCost f g lam0 v + (l - lam0) * (1 / f v) :=
    fun v l => by
      unfold verUnitCost
      ring
  rw [hsplit (z lam) lam, hsplit (z lam0) lam] at e1
  rw [Real.dist_eq] at hcl
  have hlow : (lam - lam0) * (1 / f (z lam) - 1 / f (z lam0)) ≤ verUnitCost f g lam (z lam) -
      verUnitCost f g lam0 (z lam0) - (lam - lam0) • (1 / f (z lam0)) := by
    rw [hsplit (z lam) lam, smul_eq_mul]
    linarith
  have hup : verUnitCost f g lam (z lam) - verUnitCost f g lam0 (z lam0) -
      (lam - lam0) • (1 / f (z lam0)) ≤ 0 := by
    rw [hsplit (z lam) lam, smul_eq_mul]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hup]
  have h3 : -((lam - lam0) * (1 / f (z lam) - 1 / f (z lam0))) ≤ c * |lam - lam0| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hcl.le (abs_nonneg _)
  linarith

/-- The quality of the chosen characteristics is continuous at `λ₀` if characteristics lie in a
compact set `K` on which `f > 0` and `g` are continuous, and all minimisers at `λ₀` have the same
quality (for example, if the minimiser is unique). -/
theorem ver_quality_continuousAt {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} {K : Set Z}
    {z : ℝ → Z} {lam0 : ℝ} (hK : IsCompact K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : ∀ v ∈ K, 0 < f v)
    (hmin : ∀ᶠ lam in 𝓝 lam0, z lam ∈ K ∧
      ∀ v ∈ K, verUnitCost f g lam (z lam) ≤ verUnitCost f g lam v)
    (huniq : ∀ v ∈ K, (∀ w ∈ K, verUnitCost f g lam0 v ≤ verUnitCost f g lam0 w) →
      f v = f (z lam0)) :
    ContinuousAt (fun lam => f (z lam)) lam0 := by
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro U hU
  have hmin' : ∀ᶠ lam in (U : Filter ℝ), z lam ∈ K ∧
      ∀ v ∈ K, verUnitCost f g lam (z lam) ≤ verUnitCost f g lam v := hU hmin
  have hUK : ((U.map z : Ultrafilter Z) : Filter Z) ≤ 𝓟 K := by
    rw [le_principal_iff]
    exact hmin'.mono fun lam h => h.1
  obtain ⟨w, hw, hle⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (U.map z) hUK
  have hz : Tendsto z U (𝓝[K] w) := le_inf hle hUK
  have hfz : Tendsto (fun lam => f (z lam)) U (𝓝 (f w)) := (hfc w hw).tendsto.comp hz
  have hgz : Tendsto (fun lam => g (z lam)) U (𝓝 (g w)) := (hgc w hw).tendsto.comp hz
  have hid : Tendsto (fun lam : ℝ => lam) U (𝓝 lam0) := hU
  rw [← huniq w hw fun v hv => ?_]
  · exact hfz
  · refine le_of_tendsto_of_tendsto ((hgz.add hid).div hfz (hf w hw).ne')
      ((tendsto_const_nhds.add hid).div_const (f v)) (hmin'.mono fun lam h => h.2 v hv)

/-- Feenstra, envelope theorem, p. 270, from primitives: `f > 0` and `g` continuous on a compact set
`K` of characteristics, `z(λ)` any minimisers of `(g + λ)/f` near `λ₀`, and one quality among the
minimisers at `λ₀`. Then `m(λ) = min_z (g + λ)/f` has derivative `1/f(z(λ₀))` at `λ₀`: the
characteristics can be held fixed. -/
theorem ver_envelope_solved {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} {K : Set Z}
    {z : ℝ → Z} {lam0 : ℝ} (hK : IsCompact K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : ∀ v ∈ K, 0 < f v)
    (hmin : ∀ᶠ lam in 𝓝 lam0, z lam ∈ K ∧
      ∀ v ∈ K, verUnitCost f g lam (z lam) ≤ verUnitCost f g lam v)
    (huniq : ∀ v ∈ K, (∀ w ∈ K, verUnitCost f g lam0 v ≤ verUnitCost f g lam0 w) →
      f v = f (z lam0)) :
    HasDerivAt (fun lam => verUnitCost f g lam (z lam)) (1 / f (z lam0)) lam0 :=
  ver_envelope_of_quality hf hmin (ver_quality_continuousAt hK hfc hgc hf hmin huniq)

/-- Existence for `ver_envelope_solved`: with `f > 0` and `g` continuous on the compact set `K`, and
`z₀ ∈ K` the unique minimiser at `λ₀` up to quality, minimisers `z(λ)` exist for every `λ`, with
`z(λ₀) = z₀`, and the minimised cost has derivative `1/f(z₀)`. -/
theorem ver_envelope_exists {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} {K : Set Z}
    {z0 : Z} {lam0 : ℝ} (hK : IsCompact K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : ∀ v ∈ K, 0 < f v) (hz0 : z0 ∈ K)
    (h0 : ∀ v ∈ K, verUnitCost f g lam0 z0 ≤ verUnitCost f g lam0 v)
    (huniq : ∀ v ∈ K, (∀ w ∈ K, verUnitCost f g lam0 v ≤ verUnitCost f g lam0 w) → f v = f z0) :
    ∃ z : ℝ → Z, z lam0 = z0 ∧
      (∀ lam, z lam ∈ K ∧ ∀ v ∈ K, verUnitCost f g lam (z lam) ≤ verUnitCost f g lam v) ∧
      HasDerivAt (fun lam => verUnitCost f g lam (z lam)) (1 / f z0) lam0 := by
  have hex : ∀ lam, ∃ v ∈ K, ∀ w ∈ K, verUnitCost f g lam v ≤ verUnitCost f g lam w :=
    fun lam => hK.exists_isMinOn ⟨z0, hz0⟩ ((hgc.add continuousOn_const).div hfc
      fun v hv => (hf v hv).ne')
  choose y hy using hex
  have hz : ∀ lam, Function.update y lam0 z0 lam ∈ K ∧ ∀ v ∈ K,
      verUnitCost f g lam (Function.update y lam0 z0 lam) ≤ verUnitCost f g lam v := fun lam => by
    rcases eq_or_ne lam lam0 with rfl | h
    · rw [Function.update_self]
      exact ⟨hz0, h0⟩
    · rw [Function.update_of_ne h]
      exact hy lam
  refine ⟨Function.update y lam0 z0, Function.update_self _ _ _, hz, ?_⟩
  have h := ver_envelope_solved (z := Function.update y lam0 z0) (lam0 := lam0) hK hfc hgc hf
    (Eventually.of_forall hz) (by rwa [Function.update_self])
  rwa [Function.update_self] at h

/-- The condition of `ver_envelope_solved` that all minimisers at `λ₀` have the same quality is
needed: with two possible products, `(g, f) = (1, 1)` and `(3, 2)`, both minimise `(g + λ)/f` at
`λ = 1`, and `m(λ) = min{λ + 1, (λ + 3)/2}` is not differentiable there. -/
theorem ver_envelope_needs_unique :
    ¬DifferentiableAt ℝ (fun lam : ℝ => min ((1 + lam) / 1) ((3 + lam) / 2)) 1 := by
  intro h
  have h1 := ver_envelope (gz := 1) (fz := 1) (fun lam => min_le_left _ _) (by norm_num)
    h.hasDerivAt
  have h2 := ver_envelope (gz := 3) (fz := 2) (fun lam => min_le_right _ _) (by norm_num)
    h.hasDerivAt
  rw [h1] at h2
  norm_num at h2

/-- The function `φ(μ) = ((σ - 1)μ - σ) μ^(σ - 1)` of the markup equation has derivative
`σ(σ - 1)(μ - 1) μ^(σ - 2)`, positive for `μ > 1`. -/
theorem verMarkup_fun_hasDerivAt {σ μ : ℝ} (hσ : 1 < σ) (hμ : 1 < μ) :
    HasDerivAt (fun μ => ((σ - 1) * μ - σ) * μ ^ (σ - 1))
      (σ * (σ - 1) * (μ - 1) * μ ^ (σ - 1 - 1)) μ ∧
      0 < σ * (σ - 1) * (μ - 1) * μ ^ (σ - 1 - 1) := by
  have hμ0 : 0 < μ := by linarith
  constructor
  · have h := (((hasDerivAt_id μ).const_mul (σ - 1)).sub_const σ).mul
      ((hasDerivAt_id μ).rpow_const (p := σ - 1) (Or.inl hμ0.ne'))
    refine h.congr_deriv ?_
    have e : μ ^ (σ - 1) = μ ^ (σ - 1 - 1) * μ := by
      rw [Real.rpow_sub_one hμ0.ne' (σ - 1)]
      field_simp
    simp only [id]
    rw [e]
    ring
  · have := Real.rpow_pos_of_pos hμ0 (σ - 1 - 1)
    have h1 : 0 < σ - 1 := by linarith
    have h2 : 0 < μ - 1 := by linarith
    positivity

/-- The markup equation (8.8)–(8.9) when the firm's market share is
`μ^(1 - σ) A/(μ^(1 - σ) A + B)`: for `μ > 1` it says `A = B ((σ - 1)μ - σ) μ^(σ - 1)`. -/
theorem verMarkup_iff {σ μ A B : ℝ} (hμ : 1 < μ) (hA : 0 < A) (hB : 0 ≤ B) :
    (μ - 1) / μ * (σ + (1 - σ) * (μ ^ (1 - σ) * A / (μ ^ (1 - σ) * A + B))) = 1 ↔
      A = B * (((σ - 1) * μ - σ) * μ ^ (σ - 1)) := by
  have hμ0 : 0 < μ := by linarith
  have hw : 0 < μ ^ (1 - σ) := Real.rpow_pos_of_pos hμ0 _
  have hinv : μ ^ (σ - 1) * μ ^ (1 - σ) = 1 := by
    rw [← Real.rpow_add hμ0]
    norm_num
  have hden : 0 < μ ^ (1 - σ) * A + B := by positivity
  have hv : 0 < μ ^ (σ - 1) := Real.rpow_pos_of_pos hμ0 _
  have h1 : (μ - 1) / μ * (σ + (1 - σ) * (μ ^ (1 - σ) * A / (μ ^ (1 - σ) * A + B))) - 1 =
      (B * ((σ - 1) * μ - σ) - μ ^ (1 - σ) * A) / (μ * (μ ^ (1 - σ) * A + B)) := by
    field_simp
    ring
  rw [← sub_eq_zero, h1, div_eq_zero_iff, or_iff_left (mul_pos hμ0 hden).ne', sub_eq_zero]
  constructor
  · intro h
    calc A = μ ^ (σ - 1) * μ ^ (1 - σ) * A := by rw [hinv, one_mul]
      _ = B * (((σ - 1) * μ - σ) * μ ^ (σ - 1)) := by
        rw [mul_assoc, ← h]
        ring
  · intro h
    rw [h]
    linear_combination (-(B * ((σ - 1) * μ - σ))) * hinv

/-- The markup as a function of the shadow price: let `A(λ) > 0` be differentiable at `λ₀` and
`μ(λ) > 1` solve the markup equation near `λ₀`. Then `B > 0` and `μ` is differentiable at `λ₀` with
`μ' = A'/(B σ(σ - 1)(μ - 1) μ^(σ - 2))`. Continuity of `μ` is not assumed. -/
theorem verMarkup_hasDerivAt {σ B A' lam0 : ℝ} {A μ : ℝ → ℝ} (hσ : 1 < σ) (hB : 0 ≤ B)
    (hA : HasDerivAt A A' lam0) (hA0 : 0 < A lam0)
    (hμ : ∀ᶠ lam in 𝓝 lam0, 1 < μ lam ∧ (μ lam - 1) / μ lam *
      (σ + (1 - σ) * (μ lam ^ (1 - σ) * A lam / (μ lam ^ (1 - σ) * A lam + B))) = 1) :
    0 < B ∧ HasDerivAt μ (A' / B / (σ * (σ - 1) * (μ lam0 - 1) * μ lam0 ^ (σ - 1 - 1))) lam0 := by
  have hApos : ∀ᶠ lam in 𝓝 lam0, 0 < A lam := hA.continuousAt.eventually (lt_mem_nhds hA0)
  obtain ⟨h1, he⟩ := hμ.self_of_nhds
  have he' := (verMarkup_iff h1 hA0 hB).1 he
  have hB0 : 0 < B := lt_of_le_of_ne hB fun h => by
    rw [← h, zero_mul] at he'
    exact hA0.ne' he'
  refine ⟨hB0, separablePath_hasDerivAt_of_strictMonoOn (D := Ioi 1)
    (φ := fun μ => ((σ - 1) * μ - σ) * μ ^ (σ - 1)) (s := fun lam => A lam / B)
    (isOpen_Ioi.mem_nhds h1)
    (strictMonoOn_of_hasDerivAt_pos (convex_Ioi 1) (fun m hm => (verMarkup_fun_hasDerivAt hσ hm).1)
      fun m hm => (verMarkup_fun_hasDerivAt hσ hm).2) (hμ.mono fun lam h => h.1) ?_
    (verMarkup_fun_hasDerivAt hσ h1).1 (hA.div_const B) (verMarkup_fun_hasDerivAt hσ h1).2.ne'⟩
  filter_upwards [hμ, hApos] with lam h hAl
  rw [eq_div_iff hB0.ne', mul_comm]
  exact ((verMarkup_iff h.1 hAl hB).1 h.2).symm

/-- Existence of the markup path of `verMarkup_hasDerivAt` near a markup `μ₀ > 1` that solves the
markup equation at `λ₀`, and its uniqueness among markups above one. -/
theorem verMarkup_exists {σ B A' lam0 μ0 : ℝ} {A : ℝ → ℝ} (hσ : 1 < σ) (hB : 0 ≤ B)
    (hA : HasDerivAt A A' lam0) (hA0 : 0 < A lam0) (hμ0 : 1 < μ0)
    (h0 : (μ0 - 1) / μ0 *
      (σ + (1 - σ) * (μ0 ^ (1 - σ) * A lam0 / (μ0 ^ (1 - σ) * A lam0 + B))) = 1) :
    ∃ μ : ℝ → ℝ, μ lam0 = μ0 ∧
      (∀ᶠ lam in 𝓝 lam0, 1 < μ lam ∧ (μ lam - 1) / μ lam *
        (σ + (1 - σ) * (μ lam ^ (1 - σ) * A lam / (μ lam ^ (1 - σ) * A lam + B))) = 1) ∧
      ∀ᶠ lam in 𝓝 lam0, ∀ m, 1 < m → (m - 1) / m *
        (σ + (1 - σ) * (m ^ (1 - σ) * A lam / (m ^ (1 - σ) * A lam + B))) = 1 → m = μ lam := by
  have hApos : ∀ᶠ lam in 𝓝 lam0, 0 < A lam := hA.continuousAt.eventually (lt_mem_nhds hA0)
  have h0' := (verMarkup_iff hμ0 hA0 hB).1 h0
  have hB0 : 0 < B := lt_of_le_of_ne hB fun h => by
    rw [← h, zero_mul] at h0'
    exact hA0.ne' h0'
  have hd := fun m (hm : m ∈ Ioi (1 : ℝ)) => verMarkup_fun_hasDerivAt hσ hm
  obtain ⟨μ, h1, h2, -, h4⟩ := separableMonotonePath_exists (s := fun lam => A lam / B) isOpen_Ioi
    (strictMonoOn_of_hasDerivAt_pos (convex_Ioi 1) (fun m hm => (hd m hm).1)
      fun m hm => (hd m hm).2) (fun m hm => (hd m hm).1.continuousAt.continuousWithinAt) hμ0
    (by rw [eq_div_iff hB0.ne', mul_comm]; exact h0'.symm) (hd μ0 hμ0).1 (hd μ0 hμ0).2.ne'
    (hA.div_const B)
  refine ⟨μ, h1, ?_, ?_⟩
  · filter_upwards [h2, hApos] with lam h hAl
    refine ⟨h.1, (verMarkup_iff h.1 hAl hB).2 ?_⟩
    have := h.2
    rw [eq_div_iff hB0.ne', mul_comm] at this
    exact this.symm
  · filter_upwards [h4, hApos] with lam h hAl m hm he
    refine h m hm ?_
    rw [eq_div_iff hB0.ne', mul_comm]
    exact ((verMarkup_iff hm hAl hB).1 he).symm

/-- The numerator `A(λ) = ∑_{j∈F} (aⱼ/mⱼ)^σ mⱼ` of the firm's market share falls when all its unit
costs `mⱼ` rise, for `σ > 1`. -/
theorem verShare_hasDerivAt {ι : Type*} {σ lam0 : ℝ} {a : ι → ℝ} {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    {F : Finset ι} (hσ : 1 < σ) (ha : ∀ i, 0 < a i) (hF : F.Nonempty) (hm0 : ∀ i ∈ F, 0 < m i lam0)
    (hm : ∀ i ∈ F, HasDerivAt (m i) (m' i) lam0) (hm' : ∀ i ∈ F, 0 < m' i) :
    0 < ∑ j ∈ F, (a j / m j lam0) ^ σ * m j lam0 ∧ ∃ A' < 0,
      HasDerivAt (fun lam => ∑ j ∈ F, (a j / m j lam) ^ σ * m j lam) A' lam0 := by
  have hw : ∀ i ∈ F, 0 < (a i / m i lam0) ^ σ := fun i hi =>
    Real.rpow_pos_of_pos (div_pos (ha i) (hm0 i hi)) _
  refine ⟨Finset.sum_pos (fun i hi => mul_pos (hw i hi) (hm0 i hi)) hF,
    ∑ i ∈ F, (1 - σ) * (a i / m i lam0) ^ σ * m' i, ?_, HasDerivAt.fun_sum fun i hi => ?_⟩
  · refine Finset.sum_neg (fun i hi => ?_) hF
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (hw i hi)) (hm' i hi)
  · have h1 := (ces_weight_hasDerivAt (σ := σ) (ha i) (hm0 i hi)).mul (hasDerivAt_id (m i lam0))
    refine (h1.comp lam0 (hm i hi)).congr_deriv ?_
    have := (hm0 i hi).ne'
    simp only [id]
    field_simp
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quality-adjusted prices of all goods: `μ mᵢ` for the goods `i ∈ F` of the restrained firm, with
`mᵢ = (gᵢ + λ)/f` (Feenstra (8.15), p. 269, divided by `f`), and given prices `q̄ᵢ` of the rivals'
goods. -/
def verPrices (F : Finset ι) (qr : ι → ℝ) (μ : ℝ) (m : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ F then μ * m i else qr i

/-- The markup equation of the firm, Feenstra (8.8) and (8.9), pp. 266–267: the Lerner index
`(μ - 1)/μ` times `σ + (1 - σ)`(market share of the firm) equals one, as in `equation_8_15`. -/
def IsVERMarkup (σ I : ℝ) (a : ι → ℝ) (F : Finset ι) (qr m : ι → ℝ) (μ : ℝ) : Prop :=
  1 < μ ∧ (μ - 1) / μ * (σ + (1 - σ) *
    ∑ j ∈ F, verPrices F qr μ m j * cesDemand σ a I (verPrices F qr μ m) j / I) = 1

/-- A markup that solves `IsVERMarkup` satisfies the first-order conditions of the Lagrangian (8.11)
in the firm's quality-adjusted prices (`equation_8_15`, with unit costs `mᵢ` inclusive of the shadow
price). -/
theorem IsVERMarkup.foc {σ I μ lam Xbar : ℝ} {a qr m : ι → ℝ} {F : Finset ι} {i : ι}
    (h : IsVERMarkup σ I a F qr m μ) (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hI : I ≠ 0)
    (hm : ∀ i ∈ F, 0 < m i) (hqr : ∀ i ∉ F, 0 < qr i) :
    HasDerivAt
      (fun t => ∑ j ∈ F, (Function.update (verPrices F qr μ m) i t j - m j) *
        cesDemand σ a I (Function.update (verPrices F qr μ m) i t) j + lam * Xbar)
      0 (verPrices F qr μ m i) := by
  have hμ0 : 0 < μ := by linarith [h.1]
  have hp : ∀ i, 0 < verPrices F qr μ m i := fun i => by
    unfold verPrices
    split_ifs with hi
    · exact mul_pos hμ0 (hm i hi)
    · exact hqr i hi
  have key := equation_8_15 (μ := μ) (Xbar := Xbar) (gz := fun j => m j - lam) (lam := lam)
    (fz := fun _ => 1) hi ha (fun _ => one_pos) hp hI hμ0.ne' (by simpa using h.2)
    (fun j hj => by simp [verPrices, hj])
  simpa using key

/-- The market share of the firm as a function of its common markup:
`μ^(1 - σ) A/(μ^(1 - σ) A + B)`, with `A = ∑_{j∈F} (aⱼ/mⱼ)^σ mⱼ` and `B` the same sum over the
rivals' prices. -/
theorem verPrices_share {σ I μ : ℝ} {a qr m : ι → ℝ} {F : Finset ι} (hI : I ≠ 0) (hμ : 0 < μ)
    (ha : ∀ i, 0 < a i) (hm : ∀ i ∈ F, 0 < m i) :
    ∑ j ∈ F, verPrices F qr μ m j * cesDemand σ a I (verPrices F qr μ m) j / I =
      μ ^ (1 - σ) * (∑ j ∈ F, (a j / m j) ^ σ * m j) /
        (μ ^ (1 - σ) * (∑ j ∈ F, (a j / m j) ^ σ * m j) + ∑ j ∈ Fᶜ, (a j / qr j) ^ σ * qr j) := by
  have hF : ∑ j ∈ F, (a j / verPrices F qr μ m j) ^ σ * verPrices F qr μ m j =
      μ ^ (1 - σ) * ∑ j ∈ F, (a j / m j) ^ σ * m j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [verPrices, ite_eq_left hj]
    rw [show a j / (μ * m j) = a j / m j / μ by rw [div_div, mul_comm],
      Real.div_rpow (div_pos (ha j) (hm j hj)).le hμ.le, Real.rpow_sub hμ, Real.rpow_one]
    ring
  have hFc : ∑ j ∈ Fᶜ, (a j / verPrices F qr μ m j) ^ σ * verPrices F qr μ m j =
      ∑ j ∈ Fᶜ, (a j / qr j) ^ σ * qr j :=
    Finset.sum_congr rfl fun j hj => by
      simp only [verPrices, ite_eq_right (Finset.mem_compl.1 hj)]
  have hP : cesPriceSum σ a (verPrices F qr μ m) =
      μ ^ (1 - σ) * (∑ j ∈ F, (a j / m j) ^ σ * m j) + ∑ j ∈ Fᶜ, (a j / qr j) ^ σ * qr j := by
    unfold cesPriceSum
    rw [← Finset.sum_add_sum_compl F, hF, hFc]
  rw [← hP, ← hF, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cesDemand
  field_simp

/-- Feenstra, (8.16), p. 270, from primitives and the firm's optimality conditions only. The firm
sells the goods `F`; the characteristics of good `i` lie in a compact set `Kᵢ` on which `f > 0` and
`gᵢ` are continuous; near `λ₀`, `zᵢ(λ)` minimises `(gᵢ + λ)/f`, with one quality among the
minimisers at `λ₀`; and the common markup `μ(λ) > 1` solves (8.8)–(8.9) with CES demands
(`σ > 1`), the rivals' prices and expenditure `I` held fixed. Then the markup is differentiable and
falls, `dμ/dλ < 0`, and `d ln qᵢ/dλ = d ln μ/dλ + μ/pᵢ` with `pᵢ = μ(gᵢ + λ)`. -/
theorem equation_8_16_solved {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {g : ι → Z → ℝ}
    {K : ι → Set Z} {z : ι → ℝ → Z} {μ : ℝ → ℝ} {σ I lam0 : ℝ} {a qr : ι → ℝ} {F : Finset ι}
    (hσ : 1 < σ) (hI : I ≠ 0) (ha : ∀ i, 0 < a i) (hqr : ∀ i ∉ F, 0 < qr i) (hF : F.Nonempty)
    (hK : ∀ i ∈ F, IsCompact (K i)) (hfc : ∀ i ∈ F, ContinuousOn f (K i))
    (hgc : ∀ i ∈ F, ContinuousOn (g i) (K i)) (hf : ∀ i ∈ F, ∀ v ∈ K i, 0 < f v)
    (hg : ∀ i ∈ F, ∀ v ∈ K i, 0 < g i v + lam0)
    (hmin : ∀ i ∈ F, ∀ᶠ lam in 𝓝 lam0, z i lam ∈ K i ∧
      ∀ v ∈ K i, verUnitCost f (g i) lam (z i lam) ≤ verUnitCost f (g i) lam v)
    (huniq : ∀ i ∈ F, ∀ v ∈ K i,
      (∀ w ∈ K i, verUnitCost f (g i) lam0 v ≤ verUnitCost f (g i) lam0 w) →
        f v = f (z i lam0))
    (hμ : ∀ᶠ lam in 𝓝 lam0,
      IsVERMarkup σ I a F qr (fun i => verUnitCost f (g i) lam (z i lam)) (μ lam)) :
    ∃ μ' < 0, HasDerivAt μ μ' lam0 ∧ ∀ i ∈ F,
      HasDerivAt (fun lam => Real.log (μ lam * verUnitCost f (g i) lam (z i lam)))
        (μ' / μ lam0 + μ lam0 / (μ lam0 * (g i (z i lam0) + lam0))) lam0 := by
  have hz0 : ∀ i ∈ F, z i lam0 ∈ K i := fun i hi => (hmin i hi).self_of_nhds.1
  have hf0 : ∀ i ∈ F, 0 < f (z i lam0) := fun i hi => hf i hi _ (hz0 i hi)
  have hm := fun i (hi : i ∈ F) =>
    ver_envelope_solved (hK i hi) (hfc i hi) (hgc i hi) (hf i hi) (hmin i hi) (huniq i hi)
  have hm0 : ∀ i ∈ F, 0 < verUnitCost f (g i) lam0 (z i lam0) := fun i hi =>
    div_pos (hg i hi _ (hz0 i hi)) (hf0 i hi)
  have hmpos : ∀ᶠ lam in 𝓝 lam0, ∀ i ∈ F, 0 < verUnitCost f (g i) lam (z i lam) :=
    (Finset.eventually_all F).2 fun i hi =>
      (hm i hi).continuousAt.eventually (lt_mem_nhds (hm0 i hi))
  obtain ⟨hA0, A', hA', hA⟩ := verShare_hasDerivAt
    (m := fun i lam => verUnitCost f (g i) lam (z i lam)) hσ ha hF hm0 hm
    fun i hi => one_div_pos.2 (hf0 i hi)
  have hB : 0 ≤ ∑ j ∈ Fᶜ, (a j / qr j) ^ σ * qr j := Finset.sum_nonneg fun j hj => by
    have := hqr j (Finset.mem_compl.1 hj)
    exact mul_nonneg (Real.rpow_nonneg (div_pos (ha j) this).le _) this.le
  obtain ⟨hB0, hμd⟩ := verMarkup_hasDerivAt (μ := μ) hσ hB hA hA0 (by
    filter_upwards [hμ, hmpos] with lam h hl
    refine ⟨h.1, ?_⟩
    rw [← verPrices_share hI (by linarith [h.1]) ha hl]
    exact h.2)
  have h1 := hμ.self_of_nhds.1
  refine ⟨_, div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hA' hB0)
    (verMarkup_fun_hasDerivAt hσ h1).2, hμd, fun i hi => ?_⟩
  have hμ0 : 0 < μ lam0 := by linarith
  refine ((hμd.mul (hm i hi)).log (mul_pos hμ0 (hm0 i hi)).ne').congr_deriv ?_
  have h2 := hf0 i hi
  have h3 := hg i hi _ (hz0 i hi)
  rw [Pi.mul_apply]
  unfold verUnitCost
  field_simp

/-- Feenstra, (8.16), p. 270, from the optimum at one shadow price `λ₀` only: with primitives as in
`equation_8_16_solved`, characteristics `z⁰ᵢ` that minimise `(gᵢ + λ₀)/f`, uniquely up to quality,
and a markup `μ₀ > 1` that solves (8.8)–(8.9) at `λ₀`, there are minimising characteristics
`zᵢ(λ)` for every `λ` and a markup path `μ(λ)` solving (8.8)–(8.9) near `λ₀`, and (8.16) holds with
`dμ/dλ < 0`. -/
theorem equation_8_16_exists {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {g : ι → Z → ℝ}
    {K : ι → Set Z} {z0 : ι → Z} {μ0 σ I lam0 : ℝ} {a qr : ι → ℝ} {F : Finset ι}
    (hσ : 1 < σ) (hI : I ≠ 0) (ha : ∀ i, 0 < a i) (hqr : ∀ i ∉ F, 0 < qr i) (hF : F.Nonempty)
    (hK : ∀ i ∈ F, IsCompact (K i)) (hfc : ∀ i ∈ F, ContinuousOn f (K i))
    (hgc : ∀ i ∈ F, ContinuousOn (g i) (K i)) (hf : ∀ i ∈ F, ∀ v ∈ K i, 0 < f v)
    (hg : ∀ i ∈ F, ∀ v ∈ K i, 0 < g i v + lam0)
    (hz0 : ∀ i ∈ F, z0 i ∈ K i ∧
      ∀ v ∈ K i, verUnitCost f (g i) lam0 (z0 i) ≤ verUnitCost f (g i) lam0 v)
    (huniq : ∀ i ∈ F, ∀ v ∈ K i,
      (∀ w ∈ K i, verUnitCost f (g i) lam0 v ≤ verUnitCost f (g i) lam0 w) → f v = f (z0 i))
    (hμ0 : IsVERMarkup σ I a F qr (fun i => verUnitCost f (g i) lam0 (z0 i)) μ0) :
    ∃ (z : ι → ℝ → Z) (μ : ℝ → ℝ), (∀ i ∈ F, z i lam0 = z0 i) ∧ μ lam0 = μ0 ∧
      (∀ i ∈ F, ∀ lam, z i lam ∈ K i ∧
        ∀ v ∈ K i, verUnitCost f (g i) lam (z i lam) ≤ verUnitCost f (g i) lam v) ∧
      (∀ᶠ lam in 𝓝 lam0,
        IsVERMarkup σ I a F qr (fun i => verUnitCost f (g i) lam (z i lam)) (μ lam)) ∧
      ∃ μ' < 0, HasDerivAt μ μ' lam0 ∧ ∀ i ∈ F,
        HasDerivAt (fun lam => Real.log (μ lam * verUnitCost f (g i) lam (z i lam)))
          (μ' / μ0 + μ0 / (μ0 * (g i (z0 i) + lam0))) lam0 := by
  have hex : ∀ i, ∃ y : ℝ → Z, i ∈ F → y lam0 = z0 i ∧
      (∀ lam, y lam ∈ K i ∧
        ∀ v ∈ K i, verUnitCost f (g i) lam (y lam) ≤ verUnitCost f (g i) lam v) ∧
      HasDerivAt (fun lam => verUnitCost f (g i) lam (y lam)) (1 / f (z0 i)) lam0 := fun i => by
    by_cases hi : i ∈ F
    · obtain ⟨y, h⟩ := ver_envelope_exists (hK i hi) (hfc i hi) (hgc i hi) (hf i hi) (hz0 i hi).1
        (hz0 i hi).2 (huniq i hi)
      exact ⟨y, fun _ => h⟩
    · exact ⟨fun _ => z0 i, fun h => absurd h hi⟩
  choose z hz using hex
  have hm := fun i (hi : i ∈ F) => (hz i hi).2.2
  have hm0' : ∀ i ∈ F, 0 < verUnitCost f (g i) lam0 (z0 i) := fun i hi =>
    div_pos (hg i hi _ (hz0 i hi).1) (hf i hi _ (hz0 i hi).1)
  have hm0 : ∀ i ∈ F, 0 < verUnitCost f (g i) lam0 (z i lam0) := fun i hi => by
    rw [(hz i hi).1]
    exact hm0' i hi
  have hmpos : ∀ᶠ lam in 𝓝 lam0, ∀ i ∈ F, 0 < verUnitCost f (g i) lam (z i lam) :=
    (Finset.eventually_all F).2 fun i hi =>
      (hm i hi).continuousAt.eventually (lt_mem_nhds (hm0 i hi))
  obtain ⟨hA0, A', hA', hA⟩ := verShare_hasDerivAt
    (m := fun i lam => verUnitCost f (g i) lam (z i lam)) hσ ha hF hm0 hm
    fun i hi => one_div_pos.2 (hf i hi _ (hz0 i hi).1)
  have hB : 0 ≤ ∑ j ∈ Fᶜ, (a j / qr j) ^ σ * qr j := Finset.sum_nonneg fun j hj => by
    have := hqr j (Finset.mem_compl.1 hj)
    exact mul_nonneg (Real.rpow_nonneg (div_pos (ha j) this).le _) this.le
  have hA00 : ∑ j ∈ F, (a j / verUnitCost f (g j) lam0 (z j lam0)) ^ σ *
      verUnitCost f (g j) lam0 (z j lam0) =
      ∑ j ∈ F, (a j / verUnitCost f (g j) lam0 (z0 j)) ^ σ * verUnitCost f (g j) lam0 (z0 j) :=
    Finset.sum_congr rfl fun j hj => by rw [(hz j hj).1]
  obtain ⟨μ, h1, h2, -⟩ := verMarkup_exists hσ hB hA hA0 hμ0.1 (by
    have h := hμ0.2
    rw [verPrices_share hI (by linarith [hμ0.1]) ha hm0', ← hA00] at h
    exact h)
  have hμ : ∀ᶠ lam in 𝓝 lam0,
      IsVERMarkup σ I a F qr (fun i => verUnitCost f (g i) lam (z i lam)) (μ lam) := by
    filter_upwards [h2, hmpos] with lam h hl
    refine ⟨h.1, ?_⟩
    rw [verPrices_share hI (by linarith [h.1]) ha hl]
    exact h.2
  refine ⟨z, μ, fun i hi => (hz i hi).1, h1, fun i hi => (hz i hi).2.1, hμ, ?_⟩
  obtain ⟨μ', hμ', h3, h4⟩ := equation_8_16_solved hσ hI ha hqr hF hK hfc hgc hf hg
    (fun i hi => Eventually.of_forall (hz i hi).2.1)
    (fun i hi v hv hw => by rw [(hz i hi).1]; exact huniq i hi v hv hw) hμ
  refine ⟨μ', hμ', h3, fun i hi => ?_⟩
  have h := h4 i hi
  rwa [h1, (hz i hi).1] at h

/-- An instance of `equation_8_16_exists`: two goods with `σ = 2`, `a = (1, 1)`, `I = 1`; the firm
sells good `0`, whose scalar characteristic lies in `[1/2, 2]` with `f(z) = z`, `g(z) = z²`; the
rival's price is `6`. At `λ₀ = 1` the optimum is `z = 1` with markup `μ₀ = 3`. The paths exist, the
markup falls with `λ`, and `d ln q/dλ = μ'/3 + 1/2`. -/
theorem equation_8_16_exists_example :
    ∃ z μ : ℝ → ℝ, z 1 = 1 ∧ μ 1 = 3 ∧ ∃ μ' < 0, HasDerivAt μ μ' 1 ∧
      HasDerivAt (fun lam => Real.log (μ lam * ((z lam ^ 2 + lam) / z lam)))
        (μ' / 3 + 1 / 2) 1 := by
  have hc : ∀ v ∈ Icc (1 / 2 : ℝ) 2, (0 : ℝ) < v := fun v hv => by linarith [hv.1]
  obtain ⟨z, μ, h1, h2, -, -, μ', h3, h4, h5⟩ := equation_8_16_exists (ι := Fin 2) (Z := ℝ)
    (f := fun v => v) (g := fun _ v => v ^ 2) (K := fun _ => Icc (1 / 2) 2) (z0 := fun _ => 1)
    (μ0 := 3) (σ := 2) (I := 1) (lam0 := 1) (a := fun _ => 1) (qr := fun _ => 6) (F := {0})
    (by norm_num) one_ne_zero (fun _ => one_pos) (fun _ _ => by norm_num) ⟨0, by simp⟩
    (fun _ _ => isCompact_Icc) (fun _ _ => continuousOn_id) (fun _ _ => by fun_prop)
    (fun _ _ => hc) (fun _ _ v _ => by positivity)
    (fun _ _ => ⟨by constructor <;> norm_num, fun v hv => by
      have := hc v hv
      unfold verUnitCost
      rw [div_le_div_iff₀ one_pos this]
      nlinarith [sq_nonneg (v - 1)]⟩)
    (fun _ _ v hv h => by
      have hv0 := hc v hv
      have h' := h 1 (by constructor <;> norm_num)
      unfold verUnitCost at h'
      rw [div_le_div_iff₀ hv0 one_pos] at h'
      have : (v - 1) ^ 2 ≤ 0 := by nlinarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
      linarith)
    (by
      refine ⟨by norm_num, ?_⟩
      rw [verPrices_share one_ne_zero (by norm_num) (fun _ => one_pos)
        (fun _ _ => by norm_num [verUnitCost])]
      have e : (({0} : Finset (Fin 2))ᶜ) = {1} := by decide
      rw [e, Finset.sum_singleton, Finset.sum_singleton, show (1 - 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
      norm_num [verUnitCost])
  refine ⟨z 0, μ, h1 0 (by simp), h2, μ', h3, h4, (h5 0 (by simp)).congr_deriv ?_⟩
  norm_num

end Feenstra.QuotasSubsidies
