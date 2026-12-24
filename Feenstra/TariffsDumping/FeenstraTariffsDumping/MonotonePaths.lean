/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.SolutionPaths
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Solution paths of strictly monotone equations

General lemmas (no economics) used by the equilibrium-path modules of this chapter, complementing
`FeenstraTwoSectorModels.SolutionPaths`. The equation is `F(t, q) = 0` with `F(t, ·)` strictly
monotone on a set `D t` that may move with the parameter.

* `monotonePath_continuousAt`, `antitonePath_continuousAt`: every path of solutions in `D t` is
  continuous (continuity is derived, not assumed).
* `monotonePath_exists`, `antitonePath_exists`: if `F(t, ·)` is also continuous on `D t`, a path of
  solutions exists near a given solution (intermediate value theorem) and is unique in `D t`; no
  continuous differentiability is needed.
* `separableAntitonePath_exists`, `separableMonotonePath_exists`: the separable equation
  `φ(x) = s(t)` with `φ` strictly monotone on an open set, with the derivative `s'/φ'`.
* `strictAntiOn_of_hasDerivAt_neg`, `strictMonoOn_of_hasDerivAt_pos`: monotonicity on an open
  convex set from the sign of the derivative.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- A function with a negative derivative on an open convex set is strictly decreasing there. -/
theorem strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ D, f' x < 0) : StrictAntiOn f D :=
  strictAntiOn_of_hasDerivWithinAt_neg hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => hneg x (interior_subset hx)

/-- A function with a positive derivative on an open convex set is strictly increasing there. -/
theorem strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ D, 0 < f' x) : StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => hpos x (interior_subset hx)

/-- Continuity of a solution path from monotonicity, with a domain `D t` that moves with the
parameter: if `F(t, ·)` is strictly increasing on `D t`, each `q` near `p t₀` stays in `D t` for `t`
near `t₀`, `F(·, q)` is continuous at `t₀`, and `p t ∈ D t` solves `F(t, p t) = 0`, then `p` is
continuous at `t₀`. -/
theorem monotonePath_continuousAt {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {p : ℝ → ℝ} {t₀ : ℝ}
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (F t) (D t))
    (hD : ∀ᶠ q in 𝓝 (p t₀), ∀ᶠ t in 𝓝 t₀, q ∈ D t)
    (hcont : ∀ᶠ q in 𝓝 (p t₀), ContinuousAt (fun t => F t q) t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) : ContinuousAt p t₀ := by
  have hm0 := hmono.self_of_nhds
  obtain ⟨hD0, h0⟩ := hsol.self_of_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := (((hD.and hcont).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT ha)).exists
    have hneg : F t₀ q < 0 := h0 ▸ hm0 h1.self_of_nhds hD0 h4
    filter_upwards [h2.eventually (Iio_mem_nhds hneg), hmono, h1, hsol] with t k1 k2 k3 k4
    refine h3.trans ((k2.lt_iff_lt k3 k4.1).1 ?_)
    rw [k4.2]
    exact k1
  · obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := (((hD.and hcont).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT ha)).exists
    have hpos : 0 < F t₀ q := h0 ▸ hm0 hD0 h1.self_of_nhds h3
    filter_upwards [h2.eventually (Ioi_mem_nhds hpos), hmono, h1, hsol] with t k1 k2 k3 k4
    refine ((k2.lt_iff_lt k4.1 k3).1 ?_).trans h4
    rw [k4.2]
    exact k1

/-- Continuity of a solution path, `F(t, ·)` strictly decreasing on `D t`. -/
theorem antitonePath_continuousAt {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {p : ℝ → ℝ} {t₀ : ℝ}
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (F t) (D t))
    (hD : ∀ᶠ q in 𝓝 (p t₀), ∀ᶠ t in 𝓝 t₀, q ∈ D t)
    (hcont : ∀ᶠ q in 𝓝 (p t₀), ContinuousAt (fun t => F t q) t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) : ContinuousAt p t₀ :=
  monotonePath_continuousAt (F := fun t q => -F t q) (hanti.mono fun _ h => h.neg) hD
    (hcont.mono fun _ h => h.neg) (hsol.mono fun t ht => ⟨ht.1, by simp only [ht.2, neg_zero]⟩)

/-- Existence of a solution path from the intermediate value theorem: if `F(t, ·)` is continuous and
strictly increasing on `D t`, `D` contains a neighbourhood of the solution `(t₀, p₀)`, and `F(·, q)`
is continuous at `t₀` for `q` near `p₀`, then a path of solutions through `p₀` exists near `t₀`; it
is continuous at `t₀` and near `t₀` it is the only solution in `D t`. -/
theorem monotonePath_exists {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {t₀ p₀ : ℝ}
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (F t) (D t))
    (hD : ∀ᶠ v : ℝ × ℝ in 𝓝 (t₀, p₀), v.2 ∈ D v.1)
    (hcontq : ∀ᶠ t in 𝓝 t₀, ContinuousOn (F t) (D t))
    (hcont : ∀ᶠ q in 𝓝 p₀, ContinuousAt (fun t => F t q) t₀) (h0 : F t₀ p₀ = 0) :
    ∃ p : ℝ → ℝ, p t₀ = p₀ ∧ (∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) ∧ ContinuousAt p t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D t, F t q = 0 → q = p t := by
  rw [nhds_prod_eq] at hD
  obtain ⟨T, hT, N, hN, hTN⟩ := eventually_prod_iff.1 hD
  have hD' : ∀ᶠ q in 𝓝 p₀, ∀ᶠ t in 𝓝 t₀, q ∈ D t :=
    hN.mono fun q hq => hT.mono fun t ht => hTN ht hq
  have hm0 := hmono.self_of_nhds
  have hp0 : p₀ ∈ D t₀ := hD'.self_of_nhds.self_of_nhds
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hN.and hcont)
  obtain ⟨ql, hql1, hql2⟩ := exists_between hl
  obtain ⟨qu, hqu1, hqu2⟩ := exists_between hu
  have hNl : ∀ q ∈ Icc ql qu, N q ∧ ContinuousAt (fun t => F t q) t₀ := fun q hq =>
    hsub ⟨hql1.trans_le hq.1, hq.2.trans_lt hqu2⟩
  have hle : ql ≤ qu := (hql2.trans hqu1).le
  have hl' := hNl ql (left_mem_Icc.2 hle)
  have hu' := hNl qu (right_mem_Icc.2 hle)
  have hneg : F t₀ ql < 0 := h0 ▸ hm0 (hTN hT.self_of_nhds hl'.1) hp0 hql2
  have hpos : 0 < F t₀ qu := h0 ▸ hm0 hp0 (hTN hT.self_of_nhds hu'.1) hqu1
  have hex : ∀ᶠ t in 𝓝 t₀, ∃ q, q ∈ D t ∧ F t q = 0 := by
    filter_upwards [hT, hcontq, hl'.2.eventually (Iio_mem_nhds hneg),
      hu'.2.eventually (Ioi_mem_nhds hpos)] with t k1 k2 k3 k4
    have hIcc : Icc ql qu ⊆ D t := fun q hq => hTN k1 (hNl q hq).1
    obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc hle (k2.mono hIcc) ⟨le_of_lt k3, le_of_lt k4⟩
    exact ⟨q, hIcc hq, hq0⟩
  obtain ⟨p, hp⟩ := hex.choice
  have hpt : p t₀ = p₀ := by
    obtain ⟨h1, h2⟩ := hp.self_of_nhds
    exact hm0.injOn h1 hp0 (h2.trans h0.symm)
  refine ⟨p, hpt, hp, ?_, ?_⟩
  · exact monotonePath_continuousAt hmono (hpt ▸ hD') (hpt ▸ hcont) hp
  · filter_upwards [hmono, hp] with t k1 k2 q hq hq0
    exact k1.injOn hq k2.1 (hq0.trans k2.2.symm)

/-- Existence of a solution path, `F(t, ·)` continuous and strictly decreasing on `D t` (for example
a first-order condition with the second-order condition on the relevant range). -/
theorem antitonePath_exists {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {t₀ p₀ : ℝ}
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (F t) (D t))
    (hD : ∀ᶠ v : ℝ × ℝ in 𝓝 (t₀, p₀), v.2 ∈ D v.1)
    (hcontq : ∀ᶠ t in 𝓝 t₀, ContinuousOn (F t) (D t))
    (hcont : ∀ᶠ q in 𝓝 p₀, ContinuousAt (fun t => F t q) t₀) (h0 : F t₀ p₀ = 0) :
    ∃ p : ℝ → ℝ, p t₀ = p₀ ∧ (∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) ∧ ContinuousAt p t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D t, F t q = 0 → q = p t := by
  obtain ⟨p, h1, h2, h3, h4⟩ := monotonePath_exists (F := fun t q => -F t q)
    (hanti.mono fun _ h => h.neg) hD (hcontq.mono fun _ h => h.neg)
    (hcont.mono fun _ h => h.neg) (by simp only [h0, neg_zero])
  exact ⟨p, h1, h2.mono fun t ht => ⟨ht.1, neg_eq_zero.1 ht.2⟩, h3,
    h4.mono fun t ht q hq hq0 => ht q hq (by simp only [hq0, neg_zero])⟩

/-- The separable equation `φ(x) = s(t)` with `φ` strictly decreasing and continuous on an open set
`D`, `φ' ≠ 0` at the solution `x₀ ∈ D` and `s` differentiable at `t₀`: a path of solutions through
`x₀` exists, has derivative `s'/φ'`, and is the only solution in `D`. -/
theorem separableAntitonePath_exists {φ s : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ x₀ : ℝ} (hDo : IsOpen D)
    (hanti : StrictAntiOn φ D) (hφc : ContinuousOn φ D) (hx₀ : x₀ ∈ D) (h0 : φ x₀ = s t₀)
    (hφ : HasDerivAt φ φ' x₀) (hφ0 : φ' ≠ 0) (hs : HasDerivAt s s' t₀) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ (∀ᶠ t in 𝓝 t₀, x t ∈ D ∧ φ (x t) = s t) ∧
      HasDerivAt x (s' / φ') t₀ ∧ ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D, φ q = s t → q = x t := by
  obtain ⟨x, h1, h2, h3, h4⟩ := antitonePath_exists (F := fun t q => φ q - s t)
    (D := fun _ => D) (t₀ := t₀) (p₀ := x₀)
    (Eventually.of_forall fun t a ha b hb hab => sub_lt_sub_right (hanti ha hb hab) _)
    (continuousAt_snd.eventually (hDo.mem_nhds hx₀))
    (Eventually.of_forall fun t => hφc.sub continuousOn_const)
    (Eventually.of_forall fun q => continuousAt_const.sub hs.continuousAt) (sub_eq_zero.2 h0)
  have h2' : ∀ᶠ t in 𝓝 t₀, x t ∈ D ∧ φ (x t) = s t := h2.mono fun t ht =>
    ⟨ht.1, sub_eq_zero.1 ht.2⟩
  refine ⟨x, h1, h2', ?_, h4.mono fun t ht q hq hq0 => ht q hq (sub_eq_zero.2 hq0)⟩
  exact TwoSectorModels.separablePath_hasDerivAt (h1.symm ▸ hφ) hs hφ0 h3
    (h2'.mono fun _ h => h.2)

/-- The separable equation `φ(x) = s(t)` with `φ` strictly increasing and continuous on an open set
`D` (see `separableAntitonePath_exists`). -/
theorem separableMonotonePath_exists {φ s : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ x₀ : ℝ} (hDo : IsOpen D)
    (hmono : StrictMonoOn φ D) (hφc : ContinuousOn φ D) (hx₀ : x₀ ∈ D) (h0 : φ x₀ = s t₀)
    (hφ : HasDerivAt φ φ' x₀) (hφ0 : φ' ≠ 0) (hs : HasDerivAt s s' t₀) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ (∀ᶠ t in 𝓝 t₀, x t ∈ D ∧ φ (x t) = s t) ∧
      HasDerivAt x (s' / φ') t₀ ∧ ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D, φ q = s t → q = x t := by
  obtain ⟨x, h1, h2, h3, h4⟩ := separableAntitonePath_exists (φ := fun q => -φ q)
    (s := fun t => -s t) hDo hmono.neg hφc.neg hx₀ (by simp only [h0]) hφ.neg
    (neg_ne_zero.2 hφ0) hs.neg
  exact ⟨x, h1, h2.mono fun t ht => ⟨ht.1, neg_injective ht.2⟩,
    h3.congr_deriv (neg_div_neg_eq _ _), h4.mono fun t ht q hq hq0 => ht q hq (by simp only [hq0])⟩

end Feenstra.TariffsDumping
