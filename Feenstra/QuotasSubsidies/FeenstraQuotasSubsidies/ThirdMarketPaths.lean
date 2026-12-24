/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.ThirdMarketCournot
import FeenstraTariffsDumping.MonotonePaths
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Third-market duopoly: equilibrium paths from the two first-order conditions
(Feenstra, Ch. 8, pp. 286–291)

The common engine of the Cournot and Bertrand cases. The home choice `a` and the foreign choice `b`
solve `Φ(a, b) + s X(a, b) = 0` (home first-order condition with subsidy `s`; `X = 1` under Cournot,
`X = x_p` under Bertrand) and `G(a, b) = 0` (foreign first-order condition). On open intervals
`D`, `E` of choices, `∂G/∂b < 0` is the foreign second-order condition, and the stability condition
is that the determinant `Δ` of own and cross derivatives is positive.

* `thirdMarket_stability_iff`: under both second-order conditions `Δ > 0` is the book's
  `r' r*' < 1`.
* `thirdMarket_reaction_hasDerivAt`: the foreign reaction curve is differentiable.
* `thirdMarket_equilibriumPath_hasDerivAt`: every path of equilibria in `D × E` is differentiable;
  neither its continuity nor that of the reaction curve is assumed.
* `thirdMarket_equilibriumPath_exists`: a path of equilibria exists near one given equilibrium.
* `thirdMarket_max_iff`: with the second-order condition on an open interval, the first-order
  condition characterises the maximisers on it.
* `ThirdMarketSmoothOn`: a function of two variables with given partial derivatives on `D × E`;
  `thirdMarket_smoothPath_hasDerivAt`, `thirdMarket_smoothPath_exists` restate the two path theorems
  in this form.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology Set
open Feenstra.TariffsDumping Feenstra.TwoSectorModels

/-- With both second-order conditions (`a, d < 0`), the slope form `r' r*' < 1` of stability,
`r' = -b/a`, `r*' = -c/d`, says that the determinant `ad - bc` is positive. -/
theorem thirdMarket_stability_iff {a b c d : ℝ} (ha : a < 0) (hd : d < 0) :
    -b / a * (-c / d) < 1 ↔ 0 < a * d - b * c := by
  rw [div_mul_div_comm, div_lt_one (mul_pos_of_neg_of_neg ha hd)]
  constructor <;> intro h <;> linarith

/-- The foreign reaction curve `b = r*(a)`, Feenstra pp. 286 and 289: if the foreign second-order
condition holds on `D × E` and `r*(a) ∈ E` solves the foreign first-order condition for `a ∈ D`,
then `r*' = -G_a/G_b`. Continuity of `r*` is not assumed. -/
theorem thirdMarket_reaction_hasDerivAt {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {D E : Set ℝ} {r : ℝ → ℝ} (hDo : IsOpen D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsoc : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hr : ∀ a ∈ D, r a ∈ E ∧ G (a, r a) = 0) {a : ℝ} (ha : a ∈ D) :
    HasDerivAt r (-G' (a, r a) (1, 0) / G' (a, r a) (0, 1)) a := by
  have h1 : ∀ a ∈ D, ∀ b ∈ E, HasDerivAt (fun t => G (t, b)) (G' (a, b) (1, 0)) a :=
    fun a ha b hb => (hG a ha b hb).comp_hasDerivAt (f := fun t => (t, b)) a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  have h2 : ∀ a ∈ D, ∀ b ∈ E, HasDerivAt (fun t => G (a, t)) (G' (a, b) (0, 1)) b :=
    fun a ha b hb => (hG a ha b hb).comp_hasDerivAt (f := fun t => (a, t)) b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  have hev : ∀ᶠ t in 𝓝 a, t ∈ D := hDo.mem_nhds ha
  have h := scalarPath_hasDerivAt_of_strictAntiOn (F := G) (D := E) (p := r) (t₀ := a)
    (hEo.mem_nhds (hr a ha).1)
    (hev.mono fun t ht => strictAntiOn_of_hasDerivAt_neg hEc (h2 t ht) (hsoc t ht))
    (fun b hb => (h1 a ha b hb).continuousAt) (hev.mono fun t ht => (hr t ht).1)
    (hev.mono fun t ht => (hr t ht).2) (hG a ha _ (hr a ha).1).differentiableAt
    (h1 a ha _ (hr a ha).1) (h2 a ha _ (hr a ha).1) (hsoc a ha _ (hr a ha).1).ne
  rwa [← neg_div] at h

/-- The home first-order condition along the foreign reaction curve,
`a ↦ Φ(a, r*(a)) + s X(a, r*(a))`, has derivative `Δ/G_b`. -/
theorem thirdMarket_alongReaction_hasDerivAt {Φ X : ℝ × ℝ → ℝ} {Φ' X' : ℝ × ℝ →L[ℝ] ℝ}
    {r : ℝ → ℝ} {a c d s : ℝ} (hΦ : HasFDerivAt Φ Φ' (a, r a)) (hX : HasFDerivAt X X' (a, r a))
    (hd : d ≠ 0) (hr : HasDerivAt r (-c / d) a) :
    HasDerivAt (fun t => Φ (t, r t) + s * X (t, r t))
      (((Φ' (1, 0) + s * X' (1, 0)) * d - (Φ' (0, 1) + s * X' (0, 1)) * c) / d) a := by
  have hc : HasDerivAt (fun t => (t, r t)) (1, -c / d) a := (hasDerivAt_id a).prodMk hr
  have h := (hΦ.comp_hasDerivAt a hc).add ((hX.comp_hasDerivAt a hc).const_mul s)
  refine h.congr_deriv ?_
  rw [thirdMarket_clm_apply, thirdMarket_clm_apply X']
  field_simp
  ring

/-- Equilibrium paths are differentiable. Let the foreign second-order condition `G_b < 0` hold on
`D × E`, stability `Δ(s) > 0` hold on `D × E` for `s` near `s₀`, and let the foreign firm have a
solution of its first-order condition in `E` for each `a ∈ D` (its reaction curve is defined on
`D`). If `(a(s), b(s)) ∈ D × E` solves both first-order conditions near `s₀`, then
`a' = -G_b X/Δ` and `b' = r*' a'` with `r*' = -G_a/G_b`. Continuity of the path is not assumed. -/
theorem thirdMarket_equilibriumPath_hasDerivAt {Φ X G : ℝ × ℝ → ℝ}
    {Φ' X' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {x xs : ℝ → ℝ} {s₀ : ℝ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hΦ : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt Φ (Φ' (a, b)) (a, b))
    (hX : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt X (X' (a, b)) (a, b))
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hstab : ∀ᶠ s in 𝓝 s₀, ∀ a ∈ D, ∀ b ∈ E,
      0 < (Φ' (a, b) (1, 0) + s * X' (a, b) (1, 0)) * G' (a, b) (0, 1) -
        (Φ' (a, b) (0, 1) + s * X' (a, b) (0, 1)) * G' (a, b) (1, 0))
    (hbr : ∀ a ∈ D, ∃ b ∈ E, G (a, b) = 0)
    (hfoc : ∀ᶠ s in 𝓝 s₀, (x s ∈ D ∧ xs s ∈ E) ∧
      Φ (x s, xs s) + s * X (x s, xs s) = 0 ∧ G (x s, xs s) = 0) :
    HasDerivAt x (-(G' (x s₀, xs s₀) (0, 1) * X (x s₀, xs s₀)) /
        ((Φ' (x s₀, xs s₀) (1, 0) + s₀ * X' (x s₀, xs s₀) (1, 0)) * G' (x s₀, xs s₀) (0, 1) -
          (Φ' (x s₀, xs s₀) (0, 1) + s₀ * X' (x s₀, xs s₀) (0, 1)) *
            G' (x s₀, xs s₀) (1, 0))) s₀ ∧
      HasDerivAt xs (-G' (x s₀, xs s₀) (1, 0) / G' (x s₀, xs s₀) (0, 1) *
        (-(G' (x s₀, xs s₀) (0, 1) * X (x s₀, xs s₀)) /
        ((Φ' (x s₀, xs s₀) (1, 0) + s₀ * X' (x s₀, xs s₀) (1, 0)) * G' (x s₀, xs s₀) (0, 1) -
          (Φ' (x s₀, xs s₀) (0, 1) + s₀ * X' (x s₀, xs s₀) (0, 1)) *
            G' (x s₀, xs s₀) (1, 0)))) s₀ := by
  choose! r hrE hr0 using hbr
  have hr : ∀ a ∈ D, r a ∈ E ∧ G (a, r a) = 0 := fun a ha => ⟨hrE a ha, hr0 a ha⟩
  have hrd := fun a (ha : a ∈ D) => thirdMarket_reaction_hasDerivAt hDo hEo hEc hG hsocs hr ha
  have hanti : ∀ a ∈ D, StrictAntiOn (fun t => G (a, t)) E := fun a ha =>
    strictAntiOn_of_hasDerivAt_neg hEc (fun b hb => (hG a ha b hb).comp_hasDerivAt
      (f := fun t => (a, t)) b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))) (hsocs a ha)
  have hxs : ∀ᶠ s in 𝓝 s₀, xs s = r (x s) := hfoc.mono fun s hs =>
    (hanti _ hs.1.1).injOn hs.1.2 (hrE _ hs.1.1) (hs.2.2.trans (hr0 _ hs.1.1).symm)
  have hH := fun s a (ha : a ∈ D) => thirdMarket_alongReaction_hasDerivAt (s := s)
    (hΦ a ha _ (hrE a ha)) (hX a ha _ (hrE a ha)) (hsocs a ha _ (hrE a ha)).ne (hrd a ha)
  have h0 := hfoc.self_of_nhds.1
  have hst0 := hstab.self_of_nhds _ h0.1 _ h0.2
  have hxs0 := hxs.self_of_nhds
  have hs0 := hsocs _ h0.1 _ h0.2
  rw [hxs0] at hst0 hs0
  have hdF : DifferentiableAt ℝ (fun v : ℝ × ℝ => Φ (v.2, r v.2) + v.1 * X (v.2, r v.2))
      (s₀, x s₀) := by
    have hc : HasDerivAt (fun t => (t, r t)) (1, _) (x s₀) :=
      (hasDerivAt_id (x s₀)).prodMk (hrd _ h0.1)
    have e1 : DifferentiableAt ℝ (fun t => Φ (t, r t)) (x s₀) :=
      ((hΦ _ h0.1 _ (hrE _ h0.1)).comp_hasDerivAt (x s₀) hc).differentiableAt
    have e2 : DifferentiableAt ℝ (fun t => X (t, r t)) (x s₀) :=
      ((hX _ h0.1 _ (hrE _ h0.1)).comp_hasDerivAt (x s₀) hc).differentiableAt
    have hsnd : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) (s₀, x s₀) := differentiableAt_snd
    exact (DifferentiableAt.comp (s₀, x s₀) (g := fun t => Φ (t, r t)) e1 hsnd).add
      (differentiableAt_fst.mul
        (DifferentiableAt.comp (s₀, x s₀) (g := fun t => X (t, r t)) e2 hsnd))
  have hx := scalarPath_hasDerivAt_of_strictAntiOn
    (F := fun v : ℝ × ℝ => Φ (v.2, r v.2) + v.1 * X (v.2, r v.2)) (D := D) (p := x) (t₀ := s₀)
    (a := X (x s₀, r (x s₀))) (hDo.mem_nhds h0.1)
    (hstab.mono fun s hs => strictAntiOn_of_hasDerivAt_neg hDc (hH s) fun a ha =>
      div_neg_of_pos_of_neg (hs a ha _ (hrE a ha)) (hsocs a ha _ (hrE a ha)))
    (fun a _ => continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    (hfoc.mono fun s hs => hs.1.1)
    (by
      filter_upwards [hfoc, hxs] with s hs h
      rw [← h]
      exact hs.2.1) hdF
    ((((hasDerivAt_id s₀).mul_const (X (x s₀, r (x s₀)))).const_add
      (Φ (x s₀, r (x s₀)))).congr_deriv (one_mul _)) (hH s₀ _ h0.1) (div_ne_zero hst0.ne' hs0.ne)
  have hx' : HasDerivAt x (-(G' (x s₀, xs s₀) (0, 1) * X (x s₀, xs s₀)) /
        ((Φ' (x s₀, xs s₀) (1, 0) + s₀ * X' (x s₀, xs s₀) (1, 0)) * G' (x s₀, xs s₀) (0, 1) -
          (Φ' (x s₀, xs s₀) (0, 1) + s₀ * X' (x s₀, xs s₀) (0, 1)) *
            G' (x s₀, xs s₀) (1, 0))) s₀ := by
    rw [hxs0]
    refine hx.congr_deriv ?_
    rw [div_div_eq_mul_div, ← neg_div, mul_comm]
  refine ⟨hx', ?_⟩
  have := ((hrd _ h0.1).comp s₀ hx').congr_of_eventuallyEq (f₁ := xs) hxs
  rwa [← hxs0] at this

/-- Existence of the equilibrium path near one equilibrium `(a₀, b₀) ∈ D × E` at `s₀`, from the
intermediate value theorem (no continuous differentiability). The foreign reaction curve near `a₀`
is constructed, not assumed. For some `δ > 0` the path is the only one with `|a - a₀| < δ` and
`b ∈ E`, and on that range the foreign firm has a best response to every `a`. -/
theorem thirdMarket_equilibriumPath_exists {Φ X G : ℝ × ℝ → ℝ}
    {Φ' X' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {s₀ a₀ b₀ : ℝ}
    (hDo : IsOpen D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hΦ : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt Φ (Φ' (a, b)) (a, b))
    (hX : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt X (X' (a, b)) (a, b))
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hstab : ∀ᶠ s in 𝓝 s₀, ∀ a ∈ D, ∀ b ∈ E,
      0 < (Φ' (a, b) (1, 0) + s * X' (a, b) (1, 0)) * G' (a, b) (0, 1) -
        (Φ' (a, b) (0, 1) + s * X' (a, b) (0, 1)) * G' (a, b) (1, 0))
    (ha₀ : a₀ ∈ D) (hb₀ : b₀ ∈ E) (h1 : Φ (a₀, b₀) + s₀ * X (a₀, b₀) = 0) (h2 : G (a₀, b₀) = 0) :
    ∃ δ > 0, Ioo (a₀ - δ) (a₀ + δ) ⊆ D ∧
      (∀ a ∈ Ioo (a₀ - δ) (a₀ + δ), ∃ b ∈ E, G (a, b) = 0) ∧
      ∃ x xs : ℝ → ℝ, x s₀ = a₀ ∧ xs s₀ = b₀ ∧
        (∀ᶠ s in 𝓝 s₀, (x s ∈ Ioo (a₀ - δ) (a₀ + δ) ∧ xs s ∈ E) ∧
          Φ (x s, xs s) + s * X (x s, xs s) = 0 ∧ G (x s, xs s) = 0) ∧
        ∀ᶠ s in 𝓝 s₀, ∀ a ∈ Ioo (a₀ - δ) (a₀ + δ), ∀ b ∈ E, Φ (a, b) + s * X (a, b) = 0 →
          G (a, b) = 0 → a = x s ∧ b = xs s := by
  have hev : ∀ᶠ a in 𝓝 a₀, a ∈ D := hDo.mem_nhds ha₀
  have hd2 : ∀ a ∈ D, ∀ b ∈ E, HasDerivAt (fun t => G (a, t)) (G' (a, b) (0, 1)) b :=
    fun a ha b hb => (hG a ha b hb).comp_hasDerivAt (f := fun t => (a, t)) b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  have hanti : ∀ a ∈ D, StrictAntiOn (fun t => G (a, t)) E := fun a ha =>
    strictAntiOn_of_hasDerivAt_neg hEc (hd2 a ha) (hsocs a ha)
  obtain ⟨r, hr0, hrev, -, -⟩ := antitonePath_exists (F := fun a b => G (a, b))
    (D := fun _ => E) (t₀ := a₀) (p₀ := b₀) (hev.mono hanti)
    (continuousAt_snd.eventually (hEo.mem_nhds hb₀))
    (hev.mono fun a ha b hb => (hd2 a ha b hb).continuousAt.continuousWithinAt)
    ((show ∀ᶠ b in 𝓝 b₀, b ∈ E from hEo.mem_nhds hb₀).mono fun b hb =>
      ((hG a₀ ha₀ b hb).comp_hasDerivAt (f := fun t => (t, b)) a₀
        ((hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ b))).continuousAt) h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and hrev)
  rw [Real.ball_eq_Ioo] at hball
  set D' := Ioo (a₀ - δ) (a₀ + δ) with hD'
  have hD'o : IsOpen D' := isOpen_Ioo
  have hsub : D' ⊆ D := fun a ha => (hball a ha).1
  have hr : ∀ a ∈ D', r a ∈ E ∧ G (a, r a) = 0 := fun a ha => (hball a ha).2
  have hrd := fun a (ha : a ∈ D') => thirdMarket_reaction_hasDerivAt hD'o hEo hEc
    (fun a ha => hG a (hsub ha)) (fun a ha => hsocs a (hsub ha)) hr ha
  have hH := fun s a (ha : a ∈ D') => thirdMarket_alongReaction_hasDerivAt (s := s)
    (hΦ a (hsub ha) _ (hr a ha).1) (hX a (hsub ha) _ (hr a ha).1)
    (hsocs a (hsub ha) _ (hr a ha).1).ne (hrd a ha)
  have hmem : a₀ ∈ D' := ⟨by linarith, by linarith⟩
  obtain ⟨x, hx0, hxev, -, hxu⟩ := antitonePath_exists
    (F := fun s a => Φ (a, r a) + s * X (a, r a)) (D := fun _ => D') (t₀ := s₀) (p₀ := a₀)
    (hstab.mono fun s hs => strictAntiOn_of_hasDerivAt_neg (convex_Ioo _ _) (hH s) fun a ha =>
      div_neg_of_pos_of_neg (hs a (hsub ha) _ (hr a ha).1) (hsocs a (hsub ha) _ (hr a ha).1))
    (continuousAt_snd.eventually (hD'o.mem_nhds hmem))
    (Eventually.of_forall fun s a ha => (hH s a ha).continuousAt.continuousWithinAt)
    (Eventually.of_forall fun a => continuousAt_const.add
      (continuousAt_id.mul continuousAt_const)) (by rw [hr0]; exact h1)
  refine ⟨δ, hδ, hsub, fun a ha => ⟨r a, hr a ha⟩, x, fun s => r (x s), hx0, by simp [hx0, hr0],
    ?_, ?_⟩
  · exact hxev.mono fun s hs => ⟨⟨hs.1, (hr _ hs.1).1⟩, hs.2, (hr _ hs.1).2⟩
  · refine hxu.mono fun s hs a ha b hb e1 e2 => ?_
    have hb' : b = r a := (hanti a (hsub ha)).injOn hb (hr a ha).1 (e2.trans (hr a ha).2.symm)
    subst hb'
    have := hs a ha e1
    exact ⟨this, by rw [this]⟩

/-- With the second-order condition on an open interval `I`, the first-order condition characterises
the maximisers of `f` on `I`. -/
theorem thirdMarket_max_iff {f f' f'' : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hf : ∀ a ∈ I, HasDerivAt f (f' a) a) (hf' : ∀ a ∈ I, HasDerivAt f' (f'' a) a)
    (hsoc : ∀ a ∈ I, f'' a < 0) {a : ℝ} (ha : a ∈ I) :
    (∀ b ∈ I, f b ≤ f a) ↔ f' a = 0 := by
  constructor
  · intro h
    exact IsLocalMax.hasDerivAt_eq_zero
      ((show ∀ᶠ b in 𝓝 a, b ∈ I from hIo.mem_nhds ha).mono h) (hf a ha)
  · intro h0 b hb
    have hanti := strictAntiOn_of_hasDerivAt_neg hIc hf' hsoc
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hab
        (fun t ht => (hf t (hIc.ordConnected.out ha hb ht)).continuousAt.continuousWithinAt)
        fun t ht => hf t (hIc.ordConnected.out ha hb (Ioo_subset_Icc_self ht))
      have := hanti ha (hIc.ordConnected.out ha hb (Ioo_subset_Icc_self hc)) hc.1
      rw [he, h0, div_lt_iff₀ (by linarith)] at this
      linarith
    · exact le_rfl
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hab
        (fun t ht => (hf t (hIc.ordConnected.out hb ha ht)).continuousAt.continuousWithinAt)
        fun t ht => hf t (hIc.ordConnected.out hb ha (Ioo_subset_Icc_self ht))
      have := hanti (hIc.ordConnected.out hb ha (Ioo_subset_Icc_self hc)) ha hc.2
      rw [he, h0, lt_div_iff₀ (by linarith)] at this
      linarith

/-- `f(a, b)` is differentiable on `D × E` with partial derivatives `f₁`, `f₂`. -/
def ThirdMarketSmoothOn (f f1 f2 : ℝ → ℝ → ℝ) (D E : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt (fun v : ℝ × ℝ => f v.1 v.2)
    (f1 a b • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b)

/-- Bilinear functions `k + l a + m b + n a b` are smooth in the sense of `ThirdMarketSmoothOn`. -/
theorem thirdMarketSmoothOn_bilinear (k l m n : ℝ) (D E : Set ℝ) :
    ThirdMarketSmoothOn (fun a b => k + l * a + m * b + n * a * b) (fun _ b => l + n * b)
      (fun a _ => m + n * a) D E := by
  intro a _ b _
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b))
  have h := (((hfst.const_mul l).const_add k).add (hsnd.const_mul m)).add
    ((hfst.const_mul n).mul hsnd)
  refine h.congr_fderiv ?_
  ext
  · simp
    ring
  · simp

/-- The partial derivatives of a smooth function of two variables. -/
theorem ThirdMarketSmoothOn.partials {f f1 f2 : ℝ → ℝ → ℝ} {D E : Set ℝ}
    (h : ThirdMarketSmoothOn f f1 f2 D E) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ E) :
    HasDerivAt (fun t => f t b) (f1 a b) a ∧ HasDerivAt (fun t => f a t) (f2 a b) b := by
  constructor
  · have := (h a ha b hb).comp_hasDerivAt (f := fun t => (t, b)) a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
    exact this.congr_deriv (by simp)
  · have := (h a ha b hb).comp_hasDerivAt (f := fun t => (a, t)) b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
    exact this.congr_deriv (by simp)

/-- Constants are smooth in the sense of `ThirdMarketSmoothOn`. -/
theorem thirdMarketSmoothOn_const (k : ℝ) (D E : Set ℝ) :
    ThirdMarketSmoothOn (fun _ _ => k) (fun _ _ => 0) (fun _ _ => 0) D E := by
  intro a _ b _
  exact (hasFDerivAt_const k (a, b)).congr_fderiv (by simp)

/-- `thirdMarket_equilibriumPath_hasDerivAt` with ordinary partial derivatives: writing
`Δ = (Φ₁ + s₀X₁)G₂ - (Φ₂ + s₀X₂)G₁`, the path has `a' = -G₂X/Δ` and `b' = G₁X/Δ`. -/
theorem thirdMarket_smoothPath_hasDerivAt {Φ Φ1 Φ2 X X1 X2 G G1 G2 : ℝ → ℝ → ℝ} {D E : Set ℝ}
    {x xs : ℝ → ℝ} {s₀ Δ : ℝ} (hDo : IsOpen D) (hDc : Convex ℝ D) (hEo : IsOpen E)
    (hEc : Convex ℝ E) (hΦ : ThirdMarketSmoothOn Φ Φ1 Φ2 D E) (hX : ThirdMarketSmoothOn X X1 X2 D E)
    (hG : ThirdMarketSmoothOn G G1 G2 D E) (hsocs : ∀ a ∈ D, ∀ b ∈ E, G2 a b < 0)
    (hstab : ∀ᶠ s in 𝓝 s₀, ∀ a ∈ D, ∀ b ∈ E,
      0 < (Φ1 a b + s * X1 a b) * G2 a b - (Φ2 a b + s * X2 a b) * G1 a b)
    (hbr : ∀ a ∈ D, ∃ b ∈ E, G a b = 0)
    (hfoc : ∀ᶠ s in 𝓝 s₀, (x s ∈ D ∧ xs s ∈ E) ∧
      Φ (x s) (xs s) + s * X (x s) (xs s) = 0 ∧ G (x s) (xs s) = 0)
    (hΔ : Δ = (Φ1 (x s₀) (xs s₀) + s₀ * X1 (x s₀) (xs s₀)) * G2 (x s₀) (xs s₀) -
      (Φ2 (x s₀) (xs s₀) + s₀ * X2 (x s₀) (xs s₀)) * G1 (x s₀) (xs s₀)) :
    HasDerivAt x (-(G2 (x s₀) (xs s₀) * X (x s₀) (xs s₀)) / Δ) s₀ ∧
      HasDerivAt xs (G1 (x s₀) (xs s₀) * X (x s₀) (xs s₀) / Δ) s₀ := by
  have h0 := hfoc.self_of_nhds.1
  have hg := (hsocs _ h0.1 _ h0.2).ne
  obtain ⟨h1, h2⟩ := thirdMarket_equilibriumPath_hasDerivAt
    (Φ := fun v => Φ v.1 v.2) (X := fun v => X v.1 v.2) (G := fun v => G v.1 v.2)
    (Φ' := fun v => Φ1 v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Φ2 v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (X' := fun v => X1 v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      X2 v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (G' := fun v => G1 v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      G2 v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) hDo hDc hEo hEc hΦ hX hG
    (by simpa using hsocs) (by simpa using hstab) hbr hfoc
  refine ⟨h1.congr_deriv (by simp [hΔ]), h2.congr_deriv ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [← hΔ]
  field_simp

/-- `thirdMarket_equilibriumPath_exists` with ordinary partial derivatives. -/
theorem thirdMarket_smoothPath_exists {Φ Φ1 Φ2 X X1 X2 G G1 G2 : ℝ → ℝ → ℝ} {D E : Set ℝ}
    {s₀ a₀ b₀ : ℝ} (hDo : IsOpen D) (hEo : IsOpen E)
    (hEc : Convex ℝ E) (hΦ : ThirdMarketSmoothOn Φ Φ1 Φ2 D E) (hX : ThirdMarketSmoothOn X X1 X2 D E)
    (hG : ThirdMarketSmoothOn G G1 G2 D E) (hsocs : ∀ a ∈ D, ∀ b ∈ E, G2 a b < 0)
    (hstab : ∀ᶠ s in 𝓝 s₀, ∀ a ∈ D, ∀ b ∈ E,
      0 < (Φ1 a b + s * X1 a b) * G2 a b - (Φ2 a b + s * X2 a b) * G1 a b)
    (ha₀ : a₀ ∈ D) (hb₀ : b₀ ∈ E) (h1 : Φ a₀ b₀ + s₀ * X a₀ b₀ = 0) (h2 : G a₀ b₀ = 0) :
    ∃ δ > 0, Ioo (a₀ - δ) (a₀ + δ) ⊆ D ∧
      (∀ a ∈ Ioo (a₀ - δ) (a₀ + δ), ∃ b ∈ E, G a b = 0) ∧
      ∃ x xs : ℝ → ℝ, x s₀ = a₀ ∧ xs s₀ = b₀ ∧
        (∀ᶠ s in 𝓝 s₀, (x s ∈ Ioo (a₀ - δ) (a₀ + δ) ∧ xs s ∈ E) ∧
          Φ (x s) (xs s) + s * X (x s) (xs s) = 0 ∧ G (x s) (xs s) = 0) ∧
        ∀ᶠ s in 𝓝 s₀, ∀ a ∈ Ioo (a₀ - δ) (a₀ + δ), ∀ b ∈ E, Φ a b + s * X a b = 0 →
          G a b = 0 → a = x s ∧ b = xs s :=
  thirdMarket_equilibriumPath_exists
    (Φ := fun v => Φ v.1 v.2) (X := fun v => X v.1 v.2) (G := fun v => G v.1 v.2)
    (Φ' := fun v => Φ1 v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Φ2 v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (X' := fun v => X1 v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      X2 v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (G' := fun v => G1 v.1 v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      G2 v.1 v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) hDo hEo hEc hΦ hX hG
    (by simpa using hsocs) (by simpa using hstab) ha₀ hb₀ h1 h2

/-- Restriction of `ThirdMarketSmoothOn` to a smaller set of first arguments. -/
theorem ThirdMarketSmoothOn.mono {f f1 f2 : ℝ → ℝ → ℝ} {D D' E : Set ℝ}
    (h : ThirdMarketSmoothOn f f1 f2 D E) (hD : D' ⊆ D) : ThirdMarketSmoothOn f f1 f2 D' E :=
  fun a ha b hb => h a (hD ha) b hb

/-- Derivative of `W(a(s), b(s))` along a path at a point where the partial derivative of `W` in
the home choice is zero (the home first-order condition without subsidy): only the strategic effect
through the foreign choice remains. -/
theorem thirdMarket_welfarePath_hasDerivAt {W : ℝ → ℝ → ℝ} {W2 x' xs' s₀ : ℝ} {x xs : ℝ → ℝ}
    (hW : HasFDerivAt (fun v : ℝ × ℝ => W v.1 v.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + W2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x s₀, xs s₀)) (hx : HasDerivAt x x' s₀) (hxs : HasDerivAt xs xs' s₀) :
    HasDerivAt (fun s => W (x s) (xs s)) (W2 * xs') s₀ := by
  have h := hW.comp_hasDerivAt (f := fun s => (x s, xs s)) s₀ (hx.prodMk hxs)
  exact h.congr_deriv (by simp)

end Feenstra.QuotasSubsidies
