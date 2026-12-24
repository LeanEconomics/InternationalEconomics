/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.BertrandDuopoly
import FeenstraTariffsDumping.MonotonePaths
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bertrand duopoly: equilibrium paths without assuming differentiability
(Feenstra, Ch. 7, pp. 228–233; Problems 7.6–7.8)

The comparative statics of `BertrandDuopoly` with the differentiability (and continuity) of the
reaction curves and of the equilibrium prices `(p(τ), q(τ))` proved from primitives. The primitives
are the elasticities `η*(p/q)`, `η(q/p)`, each above one and nondecreasing on an open set of price
ratios (`ElasticDemandOn`) and differentiable at the equilibrium ratio; the equilibrium condition is
that prices solve the first-order conditions (7.28a,b) near the point.

* One firm: `bertrandReaction_hasDerivAt` (rival's price and marginal cost any exogenous paths),
  `problem_7_6_a_foreign_solved`, `problem_7_6_a_home_solved`, `problem_7_6_b_solved`,
  `problem_7_7_b_solved`; in the form of marginal profits, `bertrand_reaction_slope_sign_solved`.
* Equilibrium: dividing the two first-order conditions gives one strictly monotone equation in
  `u = p/q`, `bertrand_ratio_strictMonoOn`; hence `bertrandPath_hasDerivAt` and
  `bertrandPath_exists` for any exogenous marginal-cost paths `a(t)`, `b(t)` (tariffs, subsidies,
  exchange rates). No Jacobian or stability condition has to be assumed.
* `problem_7_6_c_solved`, `bertrand_footnote_8_solved`, `bertrand_tariff_termsOfTrade_solved`,
  `equation_7_30_solved`, `bertrand_constElasticity_noTermsOfTrade_solved`, `problem_7_8_solved`.
* Welfare: `equation_7_31_solved`, `bertrand_small_tariff_gain_solved`, and
  `bertrand_small_tariff_gain_exists` from a free-trade equilibrium only. Non-falling home output is
  derived from the elasticity condition of Problem 7.7(b), and `q > C'` from (7.28b).
* `bertrand_ces_example`: demands from a constant-elasticity-of-substitution price index with
  substitution elasticity `2`; every hypothesis of the welfare result and of Problem 7.8 holds.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- An elasticity of demand `η`, as a function of the relative price of the good, that is above one
and nondecreasing on an open set `U` of positive relative prices. -/
structure ElasticDemandOn (η : ℝ → ℝ) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  pos : ∀ u ∈ U, 0 < u
  gt_one : ∀ u ∈ U, 1 < η u
  mono : MonotoneOn η U

/-- The factor `1 - 1/η` lies in `(0, 1)` when `η > 1`. -/
theorem bertrand_markup_pos {η : ℝ} (h : 1 < η) : 0 < 1 - 1 / η := by
  rw [sub_pos, div_lt_one (by linarith)]
  exact h

/-- `1 - 1/η` is nondecreasing in `η` for `η > 1`. -/
theorem bertrand_markup_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : 1 - 1 / a ≤ 1 - 1 / b := by
  have : 1 / b ≤ 1 / a := one_div_le_one_div_of_le (by linarith) hab
  linarith

/-- `u (1 - 1/η(u))` is strictly increasing on `U`. -/
theorem bertrand_marginalRevenue_strictMonoOn {η : ℝ → ℝ} {U : Set ℝ} (H : ElasticDemandOn η U) :
    StrictMonoOn (fun u => u * (1 - 1 / η u)) U := by
  intro a ha b hb hab
  have h1 := bertrand_markup_pos (H.gt_one a ha)
  have h2 := bertrand_markup_mono (H.gt_one a ha) (H.mono ha hb hab.le)
  have h3 := H.pos b hb
  simp only
  nlinarith

/-- The derivative of the markup factor `1 - 1/η(u)` is `η'/η²`. -/
theorem bertrand_markup_hasDerivAt {η : ℝ → ℝ} {e' u : ℝ} (hη : HasDerivAt η e' u)
    (h0 : η u ≠ 0) : HasDerivAt (fun u => 1 - 1 / η u) (e' / η u ^ 2) u := by
  refine ((hη.fun_inv h0).const_sub 1 |>.congr_of_eventuallyEq
    (Eventually.of_forall fun x => by simp only [one_div])).congr_deriv ?_
  ring

/-- Reaction of a Bertrand firm along exogenous differentiable paths of its rival's price `q(t)` and
of its own tariff-inclusive marginal cost `a(t)`: if `r(t)` solves `r(1 - 1/η(r/q)) = a` near `t₀`
with `r/q` in the set `U` where `η` is above one and nondecreasing, then `r` is differentiable at
`t₀`, with `r' = [a' + B r q'/q]/(A + B)`, `A = 1 - 1/η`, `B = (r/q) η'/η²`. Neither continuity nor
differentiability of `r` is assumed. -/
theorem bertrandReaction_hasDerivAt {η a q r : ℝ → ℝ} {U : Set ℝ} {t₀ a' q' e' A B : ℝ}
    (H : ElasticDemandOn η U) (ha : HasDerivAt a a' t₀) (hq : HasDerivAt q q' t₀)
    (hq0 : 0 < q t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, r t / q t ∈ U ∧ r t * (1 - 1 / η (r t / q t)) = a t)
    (hη : HasDerivAt η e' (r t₀ / q t₀)) (he : 0 ≤ e') (hA : A = 1 - 1 / η (r t₀ / q t₀))
    (hB : B = r t₀ / q t₀ * e' / η (r t₀ / q t₀) ^ 2) :
    HasDerivAt r ((a' + B * r t₀ * (q' / q t₀)) / (A + B)) t₀ := by
  have hU := hfoc.self_of_nhds.1
  have hη1 := H.gt_one _ hU
  have hη0 : η (r t₀ / q t₀) ≠ 0 := by linarith
  have hu0 := H.pos _ hU
  have hA0 : 0 < A := hA ▸ bertrand_markup_pos hη1
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hqne : ∀ᶠ t in 𝓝 t₀, q t ≠ 0 := hq.continuousAt.eventually_ne hq0.ne'
  have hφ := (hasDerivAt_id' (r t₀ / q t₀)).fun_mul (bertrand_markup_hasDerivAt hη hη0)
  have hne : 1 * (1 - 1 / η (r t₀ / q t₀)) + r t₀ / q t₀ * (e' / η (r t₀ / q t₀) ^ 2) ≠ 0 := by
    have : 1 * (1 - 1 / η (r t₀ / q t₀)) + r t₀ / q t₀ * (e' / η (r t₀ / q t₀) ^ 2) = A + B := by
      rw [hA, hB]
      ring
    rw [this]
    linarith
  have hu := TwoSectorModels.separablePath_hasDerivAt_of_strictMonoOn (x := fun t => r t / q t)
    (H.isOpen.mem_nhds hU) (bertrand_marginalRevenue_strictMonoOn H) (hfoc.mono fun _ h => h.1)
    (s := fun t => a t / q t)
    (by
      filter_upwards [hfoc] with t h
      rw [← h.2]
      ring) hφ (ha.fun_div hq hq0.ne') hne
  have hr : HasDerivAt r _ t₀ := (hu.fun_mul hq).congr_of_eventuallyEq
    (by filter_upwards [hqne] with t ht using (div_mul_cancel₀ _ ht).symm)
  have h := (bertrand_foc_hasDerivAt hr hq hη hq0.ne' hη0).unique
    (ha.congr_of_eventuallyEq (hfoc.mono fun _ h => h.2))
  refine hr.congr_deriv ?_
  generalize (_ : ℝ) * q t₀ + r t₀ / q t₀ * q' = r' at h ⊢
  rw [eq_div_iff (by linarith), ← h, hA, hB]
  have := hq0.ne'
  field_simp
  ring

/-- Feenstra, Problem 7.6(a), p. 252 (foreign reaction curve, Figure 7.6), with the
differentiability of the curve proved: `p = r*(q)` solving (7.28a) with constant marginal cost `k =
(1 + τ)c*` has elasticity `B*/(A* + B*) ∈ (0, 1)`. -/
theorem problem_7_6_a_foreign_solved {ηs r : ℝ → ℝ} {U : Set ℝ} {q₀ es' k : ℝ}
    (H : ElasticDemandOn ηs U)
    (hfoc : ∀ᶠ q in 𝓝 q₀, r q / q ∈ U ∧ r q * (1 - 1 / ηs (r q / q)) = k)
    (hηs : HasDerivAt ηs es' (r q₀ / q₀)) (hq0 : 0 < q₀) (hes : 0 < es') :
    ∃ r', HasDerivAt r r' q₀ ∧
      r' * q₀ / r q₀ = (r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) /
        ((1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) ∧
      0 < r' * q₀ / r q₀ ∧ r' * q₀ / r q₀ < 1 := by
  have hU := hfoc.self_of_nhds.1
  have hr := bertrandReaction_hasDerivAt H (hasDerivAt_const q₀ k) (hasDerivAt_id' q₀) hq0 hfoc hηs
    hes.le rfl rfl
  exact ⟨_, hr, problem_7_6_a_foreign (hfoc.mono fun _ h => h.2) hr hηs
    ((div_pos_iff_of_pos_right hq0).1 (H.pos _ hU)) hq0 (H.gt_one _ hU) hes⟩

/-- Feenstra, Problem 7.6(a), p. 252 (home reaction curve, Figure 7.6), with the differentiability
of the curve proved: `q = r(p)` solving (7.28b) with constant marginal cost `c` has elasticity
`B/(A + B) ∈ (0, 1)`. -/
theorem problem_7_6_a_home_solved {ηh r : ℝ → ℝ} {U : Set ℝ} {p₀ eh' c : ℝ}
    (H : ElasticDemandOn ηh U)
    (hfoc : ∀ᶠ p in 𝓝 p₀, r p / p ∈ U ∧ r p * (1 - 1 / ηh (r p / p)) = c)
    (hηh : HasDerivAt ηh eh' (r p₀ / p₀)) (hp0 : 0 < p₀) (heh : 0 < eh') :
    ∃ r', HasDerivAt r r' p₀ ∧
      r' * p₀ / r p₀ = (r p₀ / p₀ * eh' / ηh (r p₀ / p₀) ^ 2) /
        ((1 - 1 / ηh (r p₀ / p₀)) + r p₀ / p₀ * eh' / ηh (r p₀ / p₀) ^ 2) ∧
      0 < r' * p₀ / r p₀ ∧ r' * p₀ / r p₀ < 1 :=
  problem_7_6_a_foreign_solved H hfoc hηh hp0 heh

/-- The tariff-inclusive marginal cost `(1 + τ) c*` has derivative `c*`. -/
theorem bertrand_tariffCost_hasDerivAt (cs τ₀ : ℝ) :
    HasDerivAt (fun τ => (1 + τ) * cs) cs τ₀ := by
  simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const cs

/-- Feenstra, Problem 7.6(b), p. 252, with the differentiability of the path proved: for a fixed
home price `q`, the foreign best response `p = r*(q, τ)` has elasticity `A*/(A* + B*) ∈ (0, 1)`
with respect to `1 + τ`. -/
theorem problem_7_6_b_solved {ηs r : ℝ → ℝ} {U : Set ℝ} {q τ₀ es' cs : ℝ}
    (H : ElasticDemandOn ηs U)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, r τ / q ∈ U ∧ r τ * (1 - 1 / ηs (r τ / q)) = (1 + τ) * cs)
    (hηs : HasDerivAt ηs es' (r τ₀ / q)) (hq0 : 0 < q) (hes : 0 < es') :
    ∃ r', HasDerivAt r r' τ₀ ∧
      r' * (1 + τ₀) / r τ₀ = (1 - 1 / ηs (r τ₀ / q)) /
        ((1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2) ∧
      0 < r' * (1 + τ₀) / r τ₀ ∧ r' * (1 + τ₀) / r τ₀ < 1 := by
  have hU := hfoc.self_of_nhds.1
  have hr := bertrandReaction_hasDerivAt (q := fun _ => q) H (bertrand_tariffCost_hasDerivAt cs τ₀)
    (hasDerivAt_const τ₀ q) hq0 hfoc hηs hes.le rfl rfl
  exact ⟨_, hr, problem_7_6_b (hfoc.mono fun _ h => h.2) hr hηs
    ((div_pos_iff_of_pos_right hq0).1 (H.pos _ hU)) hq0 (H.gt_one _ hU) hes⟩

/-- Feenstra, Problem 7.7(b), p. 252, with the differentiability of the home reaction curve `q =
r(p)` proved: home output `y = d(r(p), p)` rises with the import price iff the elasticity of the
curve is below `(η - 1)/η`, iff `(q/p) η'/η < (η - 1)²`. -/
theorem problem_7_7_b_solved {ηh r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {U : Set ℝ} {p₀ eh' c yq yp : ℝ}
    (H : ElasticDemandOn ηh U)
    (hfoc : ∀ᶠ p in 𝓝 p₀, r p / p ∈ U ∧ r p * (1 - 1 / ηh (r p / p)) = c)
    (hηh : HasDerivAt ηh eh' (r p₀ / p₀)) (hp0 : 0 < p₀) (heh : 0 < eh')
    (hY : HasFDerivAt (fun w : ℝ × ℝ => Y w.1 w.2)
      (yq • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) (r p₀, p₀))
    (hY0 : 0 < Y (r p₀) p₀) (hη : -(yq * r p₀) / Y (r p₀) p₀ = ηh (r p₀ / p₀))
    (hinc : yp * p₀ / Y (r p₀) p₀ = ηh (r p₀ / p₀) - 1) :
    ∃ r', HasDerivAt r r' p₀ ∧ HasDerivAt (fun p => Y (r p) p) (yq * r' + yp) p₀ ∧
      (0 < yq * r' + yp ↔ r' * p₀ / r p₀ < (ηh (r p₀ / p₀) - 1) / ηh (r p₀ / p₀)) ∧
      (0 < yq * r' + yp ↔ r p₀ / p₀ * eh' / ηh (r p₀ / p₀) < (ηh (r p₀ / p₀) - 1) ^ 2) := by
  have hU := hfoc.self_of_nhds.1
  obtain ⟨r', hr, -⟩ := problem_7_6_a_home_solved H hfoc hηh hp0 heh
  exact ⟨r', hr, problem_7_7_b (hfoc.mono fun _ h => h.2) hr hηh
    ((div_pos_iff_of_pos_right hp0).1 (H.pos _ hU)) hp0 (H.gt_one _ hU) heh hY hY0 hη hinc⟩

/-- Feenstra, p. 230 (Figure 7.6), with the differentiability of the reaction curve proved: let the
foreign marginal profit `D(p, q)` be strictly decreasing in the own price `p` on a neighbourhood `E`
of `R(q₀)` (the second-order condition there), continuous in `q`, and differentiable at the point
with partial derivatives `D₁ < 0`, `D₂`. If `R(q) ∈ E` solves `D(R(q), q) = 0` near `q₀`, then
`R' = -D₂/D₁`, and the curve slopes up iff `D₂ > 0`. -/
theorem bertrand_reaction_slope_sign_solved {D : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {E : Set ℝ} {D₁ D₂ q₀ : ℝ}
    (hE : E ∈ 𝓝 (R q₀)) (hanti : ∀ᶠ q in 𝓝 q₀, StrictAntiOn (fun p => D p q) E)
    (hcont : ∀ p ∈ E, ContinuousAt (fun q => D p q) q₀)
    (hfoc : ∀ᶠ q in 𝓝 q₀, R q ∈ E ∧ D (R q) q = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (R q₀, q₀))
    (hsoc : D₁ < 0) : HasDerivAt R (-(D₂ / D₁)) q₀ ∧ (0 < -(D₂ / D₁) ↔ 0 < D₂) := by
  constructor
  · refine TwoSectorModels.scalarPath_hasDerivAt_of_strictAntiOn (F := fun v : ℝ × ℝ => D v.2 v.1)
      hE hanti hcont (hfoc.mono fun _ h => h.1) (hfoc.mono fun _ h => h.2) ?_ ?_ ?_ hsoc.ne
    · exact DifferentiableAt.comp (q₀, R q₀) (g := fun z : ℝ × ℝ => D z.1 z.2)
        (f := fun v : ℝ × ℝ => (v.2, v.1)) hD.differentiableAt
        (differentiableAt_snd.prodMk differentiableAt_fst)
    · have h := hD.comp_hasDerivAt (x := q₀) (f := fun q => (R q₀, q))
        ((hasDerivAt_const q₀ (R q₀)).prodMk (hasDerivAt_id' q₀))
      exact h.congr_deriv (by simp)
    · have h := hD.comp_hasDerivAt (x := R q₀) (f := fun p => (p, q₀))
        ((hasDerivAt_id' (R q₀)).prodMk (hasDerivAt_const (R q₀) q₀))
      exact h.congr_deriv (by simp)
  · rw [neg_pos, div_neg_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩) <;> linarith
    · exact fun h => Or.inl ⟨h, hsoc⟩

/-- Dividing the first-order conditions (7.28a,b): the ratio of marginal revenues
`u (1 - 1/η*(u))/(1 - 1/η(1/u))` is strictly increasing in the relative price `u = p/q`. -/
theorem bertrand_ratio_strictMonoOn {ηs ηh : ℝ → ℝ} {Us Uh : Set ℝ} (Hs : ElasticDemandOn ηs Us)
    (Hh : ElasticDemandOn ηh Uh) :
    StrictMonoOn (fun u => u * (1 - 1 / ηs u) / (1 - 1 / ηh u⁻¹)) {u | u ∈ Us ∧ u⁻¹ ∈ Uh} := by
  intro a ha b hb hab
  have h1 := bertrand_marginalRevenue_strictMonoOn Hs ha.1 hb.1 hab
  have hinv : b⁻¹ ≤ a⁻¹ := inv_anti₀ (Hs.pos _ ha.1) hab.le
  have h2 := bertrand_markup_mono (Hh.gt_one _ hb.2) (Hh.mono hb.2 ha.2 hinv)
  have h3 := bertrand_markup_pos (Hh.gt_one _ hb.2)
  have h4 := mul_pos (Hs.pos _ hb.1) (bertrand_markup_pos (Hs.gt_one _ hb.1))
  simp only at h1 ⊢
  exact div_lt_div₀ h1 h2 h4.le h3

/-- The set of relative prices `u` with `u ∈ Us` and `1/u ∈ Uh` is open. -/
theorem bertrand_ratio_isOpen {ηs ηh : ℝ → ℝ} {Us Uh : Set ℝ} (Hs : ElasticDemandOn ηs Us)
    (Hh : ElasticDemandOn ηh Uh) : IsOpen {u | u ∈ Us ∧ u⁻¹ ∈ Uh} := by
  refine isOpen_iff_mem_nhds.2 fun u hu => ?_
  exact (Hs.isOpen.eventually_mem hu.1).and
    ((continuousAt_inv₀ (Hs.pos _ hu.1).ne').eventually (Hh.isOpen.mem_nhds hu.2))

/-- The derivative of the ratio of marginal revenues of `bertrand_ratio_strictMonoOn` is positive.
-/
theorem bertrand_ratio_hasDerivAt {ηs ηh : ℝ → ℝ} {u es' eh' : ℝ} (hu : 0 < u) (hs1 : 1 < ηs u)
    (hh1 : 1 < ηh u⁻¹) (hηs : HasDerivAt ηs es' u) (hηh : HasDerivAt ηh eh' u⁻¹) (hes : 0 ≤ es')
    (heh : 0 ≤ eh') :
    ∃ g' > 0, HasDerivAt (fun u => u * (1 - 1 / ηs u) / (1 - 1 / ηh u⁻¹)) g' u := by
  have hs0 : ηs u ≠ 0 := by linarith
  have hh0 : ηh u⁻¹ ≠ 0 := by linarith
  have hAs := bertrand_markup_pos hs1
  have hAh := bertrand_markup_pos hh1
  have h1 := (hasDerivAt_id' u).fun_mul (bertrand_markup_hasDerivAt hηs hs0)
  have h2 : HasDerivAt (fun u => 1 - 1 / ηh u⁻¹) (eh' / ηh u⁻¹ ^ 2 * -(u ^ 2)⁻¹) u :=
    HasDerivAt.comp (h₂ := fun v => 1 - 1 / ηh v) u (bertrand_markup_hasDerivAt hηh hh0)
      (hasDerivAt_inv hu.ne')
  refine ⟨_, ?_, h1.fun_div h2 hAh.ne'⟩
  apply div_pos _ (by positivity)
  have h3 : 0 ≤ u * (es' / ηs u ^ 2) := by positivity
  have h4 : 0 ≤ u * (1 - 1 / ηs u) * (eh' / ηh u⁻¹ ^ 2 * (u ^ 2)⁻¹) := by positivity
  have h5 : 0 < (1 * (1 - 1 / ηs u) + u * (es' / ηs u ^ 2)) * (1 - 1 / ηh u⁻¹) :=
    mul_pos (by linarith) hAh
  linarith

/-- Bertrand equilibrium path with any exogenous differentiable marginal costs, `a(t)` for the
foreign firm (inclusive of the tariff) and `b(t)` for the home firm. If the elasticities are above
one and nondecreasing on `Us`, `Uh`, differentiable at the equilibrium ratios with derivatives
`η*', η' ≥ 0`, and prices solve (7.28a,b) near `t₀` with `p/q ∈ Us`, `q/p ∈ Uh`, then `p` and `q`
are differentiable at `t₀` with `p' = [(A + B) a' + B* (p/q) b']/Δ`, `q' = [(A* + B*) b' + B (q/p)
a']/Δ`, `Δ = A*A + A*B + B*A > 0`. Neither continuity nor differentiability of the prices is
assumed. -/
theorem bertrandPath_hasDerivAt {ηs ηh a b pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {t₀ a' b' es' eh' As Bs Ah Bh : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, (0 < qp t ∧ pp t / qp t ∈ Us ∧ qp t / pp t ∈ Uh) ∧
      pp t * (1 - 1 / ηs (pp t / qp t)) = a t ∧ qp t * (1 - 1 / ηh (qp t / pp t)) = b t)
    (hηs : HasDerivAt ηs es' (pp t₀ / qp t₀)) (hηh : HasDerivAt ηh eh' (qp t₀ / pp t₀))
    (hes : 0 ≤ es') (heh : 0 ≤ eh') (hAs : As = 1 - 1 / ηs (pp t₀ / qp t₀))
    (hBs : Bs = pp t₀ / qp t₀ * es' / ηs (pp t₀ / qp t₀) ^ 2)
    (hAh : Ah = 1 - 1 / ηh (qp t₀ / pp t₀))
    (hBh : Bh = qp t₀ / pp t₀ * eh' / ηh (qp t₀ / pp t₀) ^ 2) :
    0 < As * Ah + As * Bh + Bs * Ah ∧
      HasDerivAt pp (((Ah + Bh) * a' + Bs * (pp t₀ / qp t₀) * b') /
        (As * Ah + As * Bh + Bs * Ah)) t₀ ∧
      HasDerivAt qp (((As + Bs) * b' + Bh * (qp t₀ / pp t₀) * a') /
        (As * Ah + As * Bh + Bs * Ah)) t₀ := by
  obtain ⟨⟨hq0, hUs, hUh⟩, hfa0, hfb0⟩ := hfoc.self_of_nhds
  have hp0 : 0 < pp t₀ := (div_pos_iff_of_pos_right hq0).1 (Hs.pos _ hUs)
  have hs1 := Hs.gt_one _ hUs
  have hh1 := Hh.gt_one _ hUh
  have hs0 : ηs (pp t₀ / qp t₀) ≠ 0 := by linarith
  have hh0 : ηh (qp t₀ / pp t₀) ≠ 0 := by linarith
  have hAs0 : 0 < As := hAs ▸ bertrand_markup_pos hs1
  have hAh0 : 0 < Ah := hAh ▸ bertrand_markup_pos hh1
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  have hBh0 : 0 ≤ Bh := by rw [hBh]; positivity
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  have hb0 : 0 < b t₀ := by rw [← hfb0]; exact mul_pos hq0 (bertrand_markup_pos hh1)
  -- the relative price solves one strictly monotone equation
  have hηh' : HasDerivAt ηh eh' (pp t₀ / qp t₀)⁻¹ := by rwa [inv_div]
  obtain ⟨g', hg', hg⟩ := bertrand_ratio_hasDerivAt (Hs.pos _ hUs) hs1 (by rwa [inv_div]) hηs hηh'
    hes heh
  have hu := TwoSectorModels.separablePath_hasDerivAt_of_strictMonoOn (x := fun t => pp t / qp t)
    ((bertrand_ratio_isOpen Hs Hh).mem_nhds ⟨hUs, by rwa [inv_div]⟩)
    (bertrand_ratio_strictMonoOn Hs Hh)
    (hfoc.mono fun t h => ⟨h.1.2.1, by rw [inv_div]; exact h.1.2.2⟩) (s := fun t => a t / b t)
    (by
      filter_upwards [hfoc] with t h
      have h1 := h.1.1.ne'
      have h2 := (bertrand_markup_pos (Hh.gt_one _ h.1.2.2)).ne'
      rw [← h.2.1, ← h.2.2, inv_div]
      rw [div_eq_div_iff h2 (mul_ne_zero h1 h2)]
      field_simp) hg (ha.fun_div hb hb0.ne') hg'.ne'
  -- hence both prices are differentiable
  have hηsu := bertrand_markup_hasDerivAt hηs hs0
  obtain ⟨p', hp⟩ : ∃ p', HasDerivAt pp p' t₀ := ⟨_,
    (ha.fun_div (hηsu.comp (h := fun t => pp t / qp t) t₀ hu)
    (bertrand_markup_pos hs1).ne').congr_of_eventuallyEq (by
      filter_upwards [hfoc] with t h
      rw [← h.2.1]
      exact (mul_div_cancel_right₀ _ (bertrand_markup_pos (Hs.gt_one _ h.1.2.1)).ne').symm)⟩
  obtain ⟨q', hq⟩ : ∃ q', HasDerivAt qp q' t₀ := ⟨_,
    (hp.fun_div hu (Hs.pos _ hUs).ne').congr_of_eventuallyEq (by
      filter_upwards [hfoc] with t h
      have h1 := h.1.1.ne'
      have h2 := ((div_pos_iff_of_pos_right h.1.1).1 (Hs.pos _ h.1.2.1)).ne'
      field_simp)⟩
  have hDa := (bertrand_foc_hasDerivAt hp hq hηs hq0.ne' hs0).unique
    (ha.congr_of_eventuallyEq (hfoc.mono fun _ h => h.2.1))
  have hDb := (bertrand_foc_hasDerivAt hq hp hηh hp0.ne' hh0).unique
    (hb.congr_of_eventuallyEq (hfoc.mono fun _ h => h.2.2))
  have e1 : (As + Bs) * p' - Bs * (pp t₀ / qp t₀) * q' = a' := by
    rw [← hDa, hAs, hBs]
    field_simp
    ring
  have e2 : (Ah + Bh) * q' - Bh * (qp t₀ / pp t₀) * p' = b' := by
    rw [← hDb, hAh, hBh]
    field_simp
    ring
  have e3 : pp t₀ / qp t₀ * (qp t₀ / pp t₀) = 1 := by field_simp
  refine ⟨hΔ, hp.congr_deriv ?_, hq.congr_deriv ?_⟩
  · rw [eq_div_iff hΔ.ne', ← e1, ← e2]
    linear_combination (Bs * Bh * p') * e3
  · rw [eq_div_iff hΔ.ne', ← e1, ← e2]
    linear_combination (Bs * Bh * q') * e3

/-- Existence of the Bertrand equilibrium path of `bertrandPath_hasDerivAt` near an equilibrium
`(p₀, q₀)` at `t₀`, when the elasticities are also continuous on `Us`, `Uh`, and its uniqueness
among prices with `p/q ∈ Us`, `q/p ∈ Uh`. -/
theorem bertrandPath_exists {ηs ηh a b : ℝ → ℝ} {Us Uh : Set ℝ} {t₀ a' b' es' eh' p₀ q₀ : ℝ}
    (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh) (hcs : ContinuousOn ηs Us)
    (hch : ContinuousOn ηh Uh) (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) (hq0 : 0 < q₀)
    (hUs : p₀ / q₀ ∈ Us) (hUh : q₀ / p₀ ∈ Uh) (hfa0 : p₀ * (1 - 1 / ηs (p₀ / q₀)) = a t₀)
    (hfb0 : q₀ * (1 - 1 / ηh (q₀ / p₀)) = b t₀) (hηs : HasDerivAt ηs es' (p₀ / q₀))
    (hηh : HasDerivAt ηh eh' (q₀ / p₀)) (hes : 0 ≤ es') (heh : 0 ≤ eh') :
    ∃ pp qp : ℝ → ℝ, pp t₀ = p₀ ∧ qp t₀ = q₀ ∧
      (∀ᶠ t in 𝓝 t₀, (0 < qp t ∧ pp t / qp t ∈ Us ∧ qp t / pp t ∈ Uh) ∧
        pp t * (1 - 1 / ηs (pp t / qp t)) = a t ∧ qp t * (1 - 1 / ηh (qp t / pp t)) = b t) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ p q, 0 < q → p / q ∈ Us → q / p ∈ Uh →
        p * (1 - 1 / ηs (p / q)) = a t → q * (1 - 1 / ηh (q / p)) = b t →
        p = pp t ∧ q = qp t := by
  have hu0 := Hs.pos _ hUs
  have hs1 := Hs.gt_one _ hUs
  have hh1 := Hh.gt_one _ hUh
  have hb0 : 0 < b t₀ := by rw [← hfb0]; exact mul_pos hq0 (bertrand_markup_pos hh1)
  obtain ⟨g', hg', hg⟩ := bertrand_ratio_hasDerivAt hu0 hs1 (by rwa [inv_div]) hηs
    (by rwa [inv_div]) hes heh
  -- the ratio equation for any pair of prices
  have hratio : ∀ {p q : ℝ}, 0 < q → q / p ∈ Uh → p / q * (1 - 1 / ηs (p / q)) /
      (1 - 1 / ηh (p / q)⁻¹) =
        p * (1 - 1 / ηs (p / q)) / (q * (1 - 1 / ηh (q / p))) := by
    intro p q hq hU
    have h1 := hq.ne'
    have h2 := (bertrand_markup_pos (Hh.gt_one _ hU)).ne'
    rw [inv_div, div_eq_div_iff h2 (mul_ne_zero h1 h2)]
    field_simp
  have hcg : ContinuousOn (fun u => u * (1 - 1 / ηs u) / (1 - 1 / ηh u⁻¹))
      {u | u ∈ Us ∧ u⁻¹ ∈ Uh} := by
    have hc1 : ContinuousOn (fun u => 1 - 1 / ηs u) {u | u ∈ Us ∧ u⁻¹ ∈ Uh} :=
      continuousOn_const.sub (continuousOn_const.div (hcs.mono fun _ h => h.1) fun u hu => by
        linarith [Hs.gt_one u hu.1])
    have hc2 : ContinuousOn (fun u => 1 - 1 / ηh u⁻¹) {u | u ∈ Us ∧ u⁻¹ ∈ Uh} :=
      continuousOn_const.sub (continuousOn_const.div (hch.comp
        (continuousOn_id.inv₀ fun u hu => (Hs.pos u hu.1).ne') fun _ h => h.2) fun u hu => by
          have := Hh.gt_one _ hu.2
          linarith)
    exact (continuousOn_id.mul hc1).div hc2 fun u hu =>
      (bertrand_markup_pos (Hh.gt_one _ hu.2)).ne'
  obtain ⟨u, h1, h2, -, h4⟩ := separableMonotonePath_exists (bertrand_ratio_isOpen Hs Hh)
    (bertrand_ratio_strictMonoOn Hs Hh) hcg (x₀ := p₀ / q₀) ⟨hUs, by rwa [inv_div]⟩
    (s := fun t => a t / b t) (by simp only [hratio hq0 hUh, hfa0, hfb0]) hg hg'.ne'
    (ha.fun_div hb hb0.ne')
  have hbpos : ∀ᶠ t in 𝓝 t₀, 0 < b t := hb.continuousAt.eventually (lt_mem_nhds hb0)
  have hqt : b t₀ / (1 - 1 / ηh (u t₀)⁻¹) = q₀ := by
    rw [h1, inv_div, ← hfb0, mul_div_cancel_right₀ _ (bertrand_markup_pos hh1).ne']
  refine ⟨fun t => u t * (b t / (1 - 1 / ηh (u t)⁻¹)), fun t => b t / (1 - 1 / ηh (u t)⁻¹), ?_, hqt,
    ?_, ?_⟩
  · simp only [hqt]
    rw [h1, div_mul_cancel₀ _ hq0.ne']
  · filter_upwards [h2, hbpos] with t ht hbt
    have hu := Hs.pos _ ht.1.1
    have hA := bertrand_markup_pos (Hh.gt_one _ ht.1.2)
    have hq : 0 < b t / (1 - 1 / ηh (u t)⁻¹) := div_pos hbt hA
    have e1 : u t * (b t / (1 - 1 / ηh (u t)⁻¹)) / (b t / (1 - 1 / ηh (u t)⁻¹)) = u t :=
      mul_div_cancel_right₀ _ hq.ne'
    have e2 : b t / (1 - 1 / ηh (u t)⁻¹) / (u t * (b t / (1 - 1 / ηh (u t)⁻¹))) = (u t)⁻¹ := by
      rw [← inv_div, e1]
    simp only [e1, e2]
    refine ⟨⟨hq, ht.1.1, ht.1.2⟩, ?_, div_mul_cancel₀ _ hA.ne'⟩
    have h := ht.2
    rw [div_eq_div_iff hA.ne' hbt.ne'] at h
    rw [mul_right_comm, mul_div_assoc', div_eq_iff hA.ne']
    exact h
  · filter_upwards [h4, hbpos] with t ht hbt p q hq hU1 hU2 ha1 hb1
    have hA := bertrand_markup_pos (Hh.gt_one _ hU2)
    have e : p / q = u t := ht _ ⟨hU1, by rwa [inv_div]⟩ (by simp only [hratio hq hU2, ha1, hb1])
    have hqe : q = b t / (1 - 1 / ηh (u t)⁻¹) := by
      rw [← e, inv_div, ← hb1, mul_div_cancel_right₀ _ hA.ne']
    refine ⟨?_, hqe⟩
    rw [← hqe, ← e, div_mul_cancel₀ _ hq.ne']

/-- Feenstra, Problem 7.6(c), p. 252, from primitives and (7.28a,b) only: the equilibrium prices
are differentiable in the tariff, with `(dp/dτ)(1 + τ)/p = A*(A + B)/Δ` and `(dq/dτ)(1 + τ)/q = A*
B/Δ`. -/
theorem problem_7_6_c_solved {ηs ηh pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {τ₀ es' eh' cs c As Bs Ah Bh : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs) (hAs : As = 1 - 1 / ηs (pp τ₀ / qp τ₀))
    (hBs : Bs = pp τ₀ / qp τ₀ * es' / ηs (pp τ₀ / qp τ₀) ^ 2)
    (hAh : Ah = 1 - 1 / ηh (qp τ₀ / pp τ₀))
    (hBh : Bh = qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2) :
    ∃ p' q', HasDerivAt pp p' τ₀ ∧ HasDerivAt qp q' τ₀ ∧
      p' * (1 + τ₀) / pp τ₀ = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) ∧
      q' * (1 + τ₀) / qp τ₀ = As * Bh / (As * Ah + As * Bh + Bs * Ah) ∧
      0 < As ∧ 0 < Bs ∧ 0 < Ah ∧ 0 < Bh ∧ 0 < 1 + τ₀ := by
  obtain ⟨⟨hq0, hUs, hUh⟩, -, -⟩ := hfoc.self_of_nhds
  obtain ⟨-, hp, hq⟩ := bertrandPath_hasDerivAt Hs Hh (bertrand_tariffCost_hasDerivAt cs τ₀)
    (hasDerivAt_const τ₀ c) hfoc hηs hηh hes.le heh.le hAs hBs hAh hBh
  exact ⟨_, _, hp, hq, problem_7_6_c (hfoc.mono fun _ h => h.2.1) (hfoc.mono fun _ h => h.2.2) hp hq
    hηs hηh ((div_pos_iff_of_pos_right hq0).1 (Hs.pos _ hUs)) hq0 (Hs.gt_one _ hUs)
    (Hh.gt_one _ hUh) hes heh hcs hAs hBs hAh hBh⟩

/-- Feenstra, pp. 230–232 (Figure 7.7), from primitives and (7.28a,b) only: the ad valorem tariff is
passed through by less than one for one, `0 < (dp/dτ)(1 + τ)/p < 1`; both prices rise; the relative
price `p/q` rises; and the foreign price `p* = p/(1 + τ)` falls. -/
theorem bertrand_tariff_termsOfTrade_solved {ηs ηh pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {τ₀ es' eh' cs c : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs) :
    ∃ p' q' u' ps', HasDerivAt pp p' τ₀ ∧ HasDerivAt qp q' τ₀ ∧
      HasDerivAt (fun τ => pp τ / qp τ) u' τ₀ ∧ HasDerivAt (fun τ => pp τ / (1 + τ)) ps' τ₀ ∧
      0 < p' * (1 + τ₀) / pp τ₀ ∧ p' * (1 + τ₀) / pp τ₀ < 1 ∧ 0 < p' ∧ 0 < q' ∧ 0 < u' ∧
      ps' < 0 := by
  obtain ⟨⟨hq0, hUs, hUh⟩, -, -⟩ := hfoc.self_of_nhds
  obtain ⟨p', q', hp, hq, -⟩ := problem_7_6_c_solved Hs Hh hfoc hηs hηh hes heh hcs rfl rfl rfl rfl
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := bertrand_tariff_termsOfTrade
    (hfoc.mono fun _ h => h.2.1) (hfoc.mono fun _ h => h.2.2) hp hq hηs hηh
    ((div_pos_iff_of_pos_right hq0).1 (Hs.pos _ hUs)) hq0 (Hs.gt_one _ hUs) (Hh.gt_one _ hUh) hes
    heh hcs
  exact ⟨p', q', _, _, hp, hq, h5, h7, h1, h2, h3, h4, h6, h8⟩

/-- Feenstra, fn 8, p. 230, from primitives and (7.28a,b) only: along the equilibrium path the
pass-through elasticity is `(dp/dτ)(1 + τ)/p = 1 + (dp*/dτ)(1 + τ)/p*`, with `p* = p/(1 + τ)`, it is
below one, and `dp*/dτ < 0`. -/
theorem bertrand_footnote_8_solved {ηs ηh pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {τ₀ es' eh' cs c : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs) :
    ∃ p' ps', HasDerivAt pp p' τ₀ ∧ HasDerivAt (fun τ => pp τ / (1 + τ)) ps' τ₀ ∧
      p' * (1 + τ₀) / pp τ₀ = 1 + ps' * (1 + τ₀) / (pp τ₀ / (1 + τ₀)) ∧
      p' * (1 + τ₀) / pp τ₀ < 1 ∧ ps' < 0 := by
  obtain ⟨⟨hq0, hUs, -⟩, -, -⟩ := hfoc.self_of_nhds
  have hp0 := (div_pos_iff_of_pos_right hq0).1 (Hs.pos _ hUs)
  obtain ⟨p', q', hp, hq, -, -, -, -, -, -, hτ⟩ := problem_7_6_c_solved Hs Hh hfoc hηs hηh hes heh
    hcs rfl rfl rfl rfl
  obtain ⟨p₁, q₁, u', ps', hp₁, -, -, hps, -, h2, -, -, -, h8⟩ :=
    bertrand_tariff_termsOfTrade_solved Hs Hh hfoc hηs hηh hes heh hcs
  refine ⟨p₁, ps', hp₁, hps, ?_, h2, h8⟩
  have e := hps.unique (hp₁.fun_div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne')
  rw [e]
  have h3 := hp0.ne'
  have h4 := hτ.ne'
  field_simp
  ring

/-- Feenstra, (7.30), p. 231, from primitives and (7.28a,b) only: with `p* = p/(1 + τ)` and
`u = p/q` along the equilibrium path, `dp*/dτ = -[p* η*'/(η*(η* - 1))] du/dτ`; here only
`η*', η' ≥ 0` is needed. -/
theorem equation_7_30_solved {ηs ηh pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {τ₀ es' eh' cs c : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hes : 0 ≤ es') (heh : 0 ≤ eh') (hτ : 0 < 1 + τ₀) :
    ∃ u', HasDerivAt (fun τ => pp τ / qp τ) u' τ₀ ∧
      HasDerivAt (fun τ => pp τ / (1 + τ)) (-(pp τ₀ / (1 + τ₀) * es' /
        (ηs (pp τ₀ / qp τ₀) * (ηs (pp τ₀ / qp τ₀) - 1))) * u') τ₀ := by
  obtain ⟨⟨hq0, hUs, hUh⟩, -, -⟩ := hfoc.self_of_nhds
  obtain ⟨-, hp, hq⟩ := bertrandPath_hasDerivAt Hs Hh (bertrand_tariffCost_hasDerivAt cs τ₀)
    (hasDerivAt_const τ₀ c) hfoc hηs hηh hes heh rfl rfl rfl rfl
  have hu := hp.fun_div hq hq0.ne'
  have hps := hp.fun_div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne'
  have hτe : ∀ᶠ τ in 𝓝 τ₀, 1 + τ ≠ 0 :=
    ((hasDerivAt_id' τ₀).const_add 1).continuousAt.eventually_ne hτ.ne'
  have h := (equation_7_30 (ps := fun τ => pp τ / (1 + τ)) (u := fun τ => pp τ / qp τ) (cs := cs)
    (by filter_upwards [hfoc, hτe] with τ h1 h2 using equation_7_29 h2 h1.2.1) hps hu hηs
    (Hs.gt_one _ hUs)).2.1
  exact ⟨_, hu, h ▸ hps⟩

/-- Feenstra, p. 233, from primitives and (7.28a,b) only: if the elasticity of import demand is
locally constant to first order (`η*' = 0`), the tariff has no effect on the foreign price,
`dp*/dτ = 0`. -/
theorem bertrand_constElasticity_noTermsOfTrade_solved {ηs ηh pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {τ₀ eh' cs c : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs 0 (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (heh : 0 ≤ eh') (hτ : 0 < 1 + τ₀) : HasDerivAt (fun τ => pp τ / (1 + τ)) 0 τ₀ := by
  obtain ⟨u', -, h⟩ := equation_7_30_solved Hs Hh hfoc hηs hηh le_rfl heh hτ
  exact h.congr_deriv (by simp)

/-- Feenstra, (7.31), p. 232, from primitives and (7.28a,b) only: with import demand `d*(p, q)` and
home demand `d(q, p)` differentiable at the equilibrium prices, `x = d*(p(τ), q(τ))`,
`y = d(q(τ), p(τ))` and `p* = p/(1 + τ)` are differentiable in the tariff, and
`dW/dτ = τ p* dx/dτ - x dp*/dτ + [q - c] dy/dτ`. -/
theorem equation_7_31_solved {V Xs Y : ℝ → ℝ → ℝ} {C ηs ηh pp qp : ℝ → ℝ} {Us Uh : Set ℝ}
    {L τ₀ es' eh' cs c xp xq yq yp : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hes : 0 ≤ es') (heh : 0 ≤ eh') (hτ : 0 < 1 + τ₀)
    (hX : HasFDerivAt (fun w : ℝ × ℝ => Xs w.1 w.2)
      (xp • ContinuousLinearMap.fst ℝ ℝ ℝ + xq • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp τ₀, qp τ₀))
    (hY : HasFDerivAt (fun w : ℝ × ℝ => Y w.1 w.2)
      (yq • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) (qp τ₀, pp τ₀))
    (hC : HasDerivAt C c (Y (qp τ₀) (pp τ₀)))
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-Xs (pp τ₀) (qp τ₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Y (qp τ₀) (pp τ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp τ₀, qp τ₀)) :
    ∃ p' q' ps', HasDerivAt pp p' τ₀ ∧ HasDerivAt qp q' τ₀ ∧
      HasDerivAt (fun τ => pp τ / (1 + τ)) ps' τ₀ ∧
      HasDerivAt (fun τ => Xs (pp τ) (qp τ)) (xp * p' + xq * q') τ₀ ∧
      HasDerivAt (fun τ => Y (qp τ) (pp τ)) (yq * q' + yp * p') τ₀ ∧
      HasDerivAt (bertrandWelfare V C (fun τ => pp τ / (1 + τ)) qp (fun τ => Xs (pp τ) (qp τ))
          (fun τ => Y (qp τ) (pp τ)) L)
        (τ₀ * (pp τ₀ / (1 + τ₀)) * (xp * p' + xq * q') - Xs (pp τ₀) (qp τ₀) * ps' +
          (qp τ₀ - c) * (yq * q' + yp * p')) τ₀ := by
  obtain ⟨p', q', hp, hq⟩ : ∃ p' q', HasDerivAt pp p' τ₀ ∧ HasDerivAt qp q' τ₀ :=
    ⟨_, _, (bertrandPath_hasDerivAt Hs Hh (bertrand_tariffCost_hasDerivAt cs τ₀)
      (hasDerivAt_const τ₀ c) hfoc hηs hηh hes heh rfl rfl rfl rfl).2⟩
  have hps := hp.fun_div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne'
  have hx : HasDerivAt (fun τ => Xs (pp τ) (qp τ)) (xp * p' + xq * q') τ₀ :=
    (hX.comp_hasDerivAt (x := τ₀) (f := fun τ => (pp τ, qp τ)) (hp.prodMk hq)).congr_deriv
      (by simp)
  have hy : HasDerivAt (fun τ => Y (qp τ) (pp τ)) (yq * q' + yp * p') τ₀ :=
    (hY.comp_hasDerivAt (x := τ₀) (f := fun τ => (qp τ, pp τ)) (hq.prodMk hp)).congr_deriv
      (by simp)
  refine ⟨_, _, _, hp, hq, hps, hx, hy, equation_7_31 ?_ hps hq hx hy hC⟩
  rw [mul_div_cancel₀ _ hτ.ne']
  exact hV

/-- Feenstra, p. 232, from primitives and (7.28a,b) only: under Bertrand duopoly with constant
marginal costs, elasticities above one and rising in the own relative price (`η*', η' > 0`),
positive imports and home output, home demand satisfying `d_q q/d = -η` and `d_p p/d = η - 1`
(Problem 7.7(a)), and the elasticity condition `(q/p) η'/η ≤ (η - 1)²` of Problem 7.7(b), a small
ad valorem tariff lowers the foreign price, does not lower home output, and raises home welfare. -/
theorem bertrand_small_tariff_gain_solved {V Xs Y : ℝ → ℝ → ℝ} {C ηs ηh pp qp : ℝ → ℝ}
    {Us Uh : Set ℝ} {L es' eh' cs c xp xq yq yp : ℝ} (Hs : ElasticDemandOn ηs Us)
    (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 0, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp 0 / qp 0)) (hηh : HasDerivAt ηh eh' (qp 0 / pp 0))
    (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hX : HasFDerivAt (fun w : ℝ × ℝ => Xs w.1 w.2)
      (xp • ContinuousLinearMap.fst ℝ ℝ ℝ + xq • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp 0, qp 0))
    (hY : HasFDerivAt (fun w : ℝ × ℝ => Y w.1 w.2)
      (yq • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) (qp 0, pp 0))
    (hX0 : 0 < Xs (pp 0) (qp 0)) (hY0 : 0 < Y (qp 0) (pp 0))
    (hη : -(yq * qp 0) / Y (qp 0) (pp 0) = ηh (qp 0 / pp 0))
    (hinc : yp * pp 0 / Y (qp 0) (pp 0) = ηh (qp 0 / pp 0) - 1)
    (hcond : qp 0 / pp 0 * eh' / ηh (qp 0 / pp 0) ≤ (ηh (qp 0 / pp 0) - 1) ^ 2)
    (hC : HasDerivAt C c (Y (qp 0) (pp 0)))
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-Xs (pp 0) (qp 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Y (qp 0) (pp 0)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp 0, qp 0)) :
    (∃ ps' < 0, HasDerivAt (fun τ => pp τ / (1 + τ)) ps' 0) ∧
      (∃ y' ≥ 0, HasDerivAt (fun τ => Y (qp τ) (pp τ)) y' 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        bertrandWelfare V C (fun τ => pp τ / (1 + τ)) qp (fun τ => Xs (pp τ) (qp τ))
            (fun τ => Y (qp τ) (pp τ)) L 0 <
          bertrandWelfare V C (fun τ => pp τ / (1 + τ)) qp (fun τ => Xs (pp τ) (qp τ))
            (fun τ => Y (qp τ) (pp τ)) L τ := by
  obtain ⟨⟨hq0, hUs, hUh⟩, -, hfb0⟩ := hfoc.self_of_nhds
  have hp0 := (div_pos_iff_of_pos_right hq0).1 (Hs.pos _ hUs)
  have hh1 := Hh.gt_one _ hUh
  obtain ⟨p', q', ps', hp, hq, hps, hx, hy, hW⟩ := equation_7_31_solved (L := L) Hs Hh hfoc hηs hηh
    hes.le heh.le (by norm_num) hX hY hC hV
  obtain ⟨p₁, q₁, hp₁, hq₁, hP, hQ, hAs, hBs, hAh, hBh, -⟩ := problem_7_6_c_solved Hs Hh hfoc hηs
    hηh hes heh hcs rfl rfl rfl rfl
  obtain ⟨-, -, -, ps₁, -, -, -, hps₁, -, -, -, -, -, hneg⟩ :=
    bertrand_tariff_termsOfTrade_solved Hs Hh hfoc hηs hηh hes heh hcs
  rw [hps₁.unique hps] at hneg
  rw [hp₁.unique hp, add_zero, mul_one] at hP
  rw [hq₁.unique hq, add_zero, mul_one] at hQ
  set η := ηh (qp 0 / pp 0)
  set As := 1 - 1 / ηs (pp 0 / qp 0)
  set Bs := pp 0 / qp 0 * es' / ηs (pp 0 / qp 0) ^ 2
  have hη0 : 0 < η := by linarith
  have hΔ : 0 < As * (1 - 1 / η) + As * (qp 0 / pp 0 * eh' / η ^ 2) + Bs * (1 - 1 / η) := by
    positivity
  have hyq : yq = -η * Y (qp 0) (pp 0) / qp 0 := by
    rw [← hη]
    field_simp
  have hyp : yp = (η - 1) * Y (qp 0) (pp 0) / pp 0 := by
    rw [← hinc]
    field_simp
  have hy' : 0 ≤ yq * q' + yp * p' := by
    have e : yq * q' + yp * p' = Y (qp 0) (pp 0) * ((η - 1) * (p' / pp 0) - η * (q' / qp 0)) := by
      rw [hyq, hyp]
      ring
    rw [e, hP, hQ]
    refine mul_nonneg hY0.le ?_
    have e2 : (η - 1) * (As * ((1 - 1 / η) + qp 0 / pp 0 * eh' / η ^ 2) /
          (As * (1 - 1 / η) + As * (qp 0 / pp 0 * eh' / η ^ 2) + Bs * (1 - 1 / η))) -
        η * (As * (qp 0 / pp 0 * eh' / η ^ 2) /
          (As * (1 - 1 / η) + As * (qp 0 / pp 0 * eh' / η ^ 2) + Bs * (1 - 1 / η))) =
        As * (((η - 1) ^ 2 - qp 0 / pp 0 * eh' / η) / η) /
          (As * (1 - 1 / η) + As * (qp 0 / pp 0 * eh' / η ^ 2) + Bs * (1 - 1 / η)) := by
      generalize As * (1 - 1 / η) + As * (qp 0 / pp 0 * eh' / η ^ 2) + Bs * (1 - 1 / η) = D
      have e3 : (η - 1) * ((1 - 1 / η) + qp 0 / pp 0 * eh' / η ^ 2) -
          η * (qp 0 / pp 0 * eh' / η ^ 2) = ((η - 1) ^ 2 - qp 0 / pp 0 * eh' / η) / η := by
        field_simp
        ring
      rw [← e3]
      ring
    rw [e2]
    exact div_nonneg (mul_nonneg hAs.le (div_nonneg (by linarith) hη0.le)) hΔ.le
  refine ⟨⟨ps', hneg, hps⟩, ⟨_, hy', hy⟩, tariff_small_gain_of_deriv_pos hW ?_⟩
  have hmargin : 0 ≤ qp 0 - c := by
    rw [← hfb0]
    have : 0 ≤ qp 0 * (1 / η) := by positivity
    linarith
  have h1 : 0 < -(Xs (pp 0) (qp 0) * ps') := by nlinarith
  have h2 := mul_nonneg hmargin hy'
  linarith

/-- Feenstra, p. 232, starting from a free-trade Bertrand equilibrium `(p₀, q₀)` only: with the
primitives of `bertrand_small_tariff_gain_solved` and elasticities continuous on `Us`, `Uh`, the
path of tariff equilibria exists near free trade (and is unique with relative prices in `Us`,
`Uh`), the foreign price falls, and a small ad valorem tariff raises home welfare. -/
theorem bertrand_small_tariff_gain_exists {V Xs Y : ℝ → ℝ → ℝ} {C ηs ηh : ℝ → ℝ}
    {Us Uh : Set ℝ} {L es' eh' cs c xp xq yq yp p₀ q₀ : ℝ} (Hs : ElasticDemandOn ηs Us)
    (Hh : ElasticDemandOn ηh Uh) (hcs' : ContinuousOn ηs Us) (hch : ContinuousOn ηh Uh)
    (hq0 : 0 < q₀) (hUs : p₀ / q₀ ∈ Us) (hUh : q₀ / p₀ ∈ Uh)
    (hfa0 : p₀ * (1 - 1 / ηs (p₀ / q₀)) = cs) (hfb0 : q₀ * (1 - 1 / ηh (q₀ / p₀)) = c)
    (hηs : HasDerivAt ηs es' (p₀ / q₀)) (hηh : HasDerivAt ηh eh' (q₀ / p₀))
    (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hX : HasFDerivAt (fun w : ℝ × ℝ => Xs w.1 w.2)
      (xp • ContinuousLinearMap.fst ℝ ℝ ℝ + xq • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₀, q₀))
    (hY : HasFDerivAt (fun w : ℝ × ℝ => Y w.1 w.2)
      (yq • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) (q₀, p₀))
    (hX0 : 0 < Xs p₀ q₀) (hY0 : 0 < Y q₀ p₀) (hη : -(yq * q₀) / Y q₀ p₀ = ηh (q₀ / p₀))
    (hinc : yp * p₀ / Y q₀ p₀ = ηh (q₀ / p₀) - 1)
    (hcond : q₀ / p₀ * eh' / ηh (q₀ / p₀) ≤ (ηh (q₀ / p₀) - 1) ^ 2) (hC : HasDerivAt C c (Y q₀ p₀))
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-Xs p₀ q₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Y q₀ p₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₀, q₀)) :
    ∃ pp qp : ℝ → ℝ, pp 0 = p₀ ∧ qp 0 = q₀ ∧
      (∀ᶠ τ in 𝓝 0, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
        pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
        qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c) ∧
      (∀ᶠ τ in 𝓝 0, ∀ p q, 0 < q → p / q ∈ Us → q / p ∈ Uh →
        p * (1 - 1 / ηs (p / q)) = (1 + τ) * cs → q * (1 - 1 / ηh (q / p)) = c →
        p = pp τ ∧ q = qp τ) ∧
      (∃ ps' < 0, HasDerivAt (fun τ => pp τ / (1 + τ)) ps' 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        bertrandWelfare V C (fun τ => pp τ / (1 + τ)) qp (fun τ => Xs (pp τ) (qp τ))
            (fun τ => Y (qp τ) (pp τ)) L 0 <
          bertrandWelfare V C (fun τ => pp τ / (1 + τ)) qp (fun τ => Xs (pp τ) (qp τ))
            (fun τ => Y (qp τ) (pp τ)) L τ := by
  obtain ⟨pp, qp, h1, h2, h3, h4⟩ := bertrandPath_exists Hs Hh hcs' hch
    (bertrand_tariffCost_hasDerivAt cs 0) (hasDerivAt_const 0 c) hq0 hUs hUh
    (by rw [hfa0]; ring) hfb0 hηs hηh hes.le heh.le
  subst h1 h2
  obtain ⟨h5, -, h6⟩ := bertrand_small_tariff_gain_solved (L := L) Hs Hh h3 hηs hηh hes heh hcs
    hX hY hX0 hY0 hη hinc hcond hC hV
  exact ⟨pp, qp, rfl, rfl, h3, h4, h5, h6⟩

/-- Feenstra, Problem 7.8, p. 252, from primitives and (7.28a,b) only: with import demand
homogeneous of degree `-1` in prices (unit income elasticity) and `η* = -d*_p p/d*`, foreign
profits fall with the tariff. -/
theorem problem_7_8_solved {ηs ηh pp qp : ℝ → ℝ} {Xs : ℝ → ℝ → ℝ} {Us Uh : Set ℝ}
    {τ₀ es' eh' cs c xp xq : ℝ} (Hs : ElasticDemandOn ηs Us) (Hh : ElasticDemandOn ηh Uh)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, (0 < qp τ ∧ pp τ / qp τ ∈ Us ∧ qp τ / pp τ ∈ Uh) ∧
      pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs ∧
      qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hX : HasFDerivAt (fun w : ℝ × ℝ => Xs w.1 w.2)
      (xp • ContinuousLinearMap.fst ℝ ℝ ℝ + xq • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp τ₀, qp τ₀))
    (hXhom : ∀ μ : ℝ, 0 < μ → ∀ a b, Xs (μ * a) (μ * b) = μ⁻¹ * Xs a b)
    (hX0 : 0 < Xs (pp τ₀) (qp τ₀))
    (hη : ηs (pp τ₀ / qp τ₀) = -(xp * pp τ₀) / Xs (pp τ₀) (qp τ₀)) :
    ∃ d < 0, HasDerivAt
      (fun τ => bertrandForeignProfit Xs (fun x => cs * x) τ (pp τ) (qp τ)) d τ₀ := by
  obtain ⟨⟨hq0, hUs, hUh⟩, -, -⟩ := hfoc.self_of_nhds
  obtain ⟨p', q', hp, hq, -⟩ := problem_7_6_c_solved Hs Hh hfoc hηs hηh hes heh hcs rfl rfl rfl rfl
  obtain ⟨d, h1, h2⟩ := problem_7_8 (hfoc.mono fun _ h => h.2.1) (hfoc.mono fun _ h => h.2.2) hp hq
    hηs hηh ((div_pos_iff_of_pos_right hq0).1 (Hs.pos _ hUs)) hq0 (Hs.gt_one _ hUs)
    (Hh.gt_one _ hUh) hes heh hcs hX hXhom hX0 hη
  exact ⟨d, h2, h1⟩

/-- The elasticity `η(u) = 1 + u/(1 + u)` of a constant-elasticity-of-substitution demand with
substitution elasticity `2` and unit expenditure is above one and increasing on `u > 0`. -/
theorem elasticDemandOn_ces : ElasticDemandOn (fun u => 1 + u / (1 + u)) (Ioi 0) where
  isOpen := isOpen_Ioi
  pos := fun _ hu => hu
  gt_one := fun u hu => by
    have hu' : 0 < u := hu
    have : 0 < u / (1 + u) := by positivity
    linarith
  mono := fun a ha b hb hab => by
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have : a / (1 + a) ≤ b / (1 + b) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    simp only
    linarith

/-- The demand `d(a, b) = b/(a(a + b))` for a good of own price `a` and rival price `b`
(substitution elasticity `2`, unit expenditure) has derivatives `-1/12` and `1/36` at `a = b = 3`.
-/
theorem bertrand_cesDemand_hasFDerivAt :
    HasFDerivAt (fun w : ℝ × ℝ => w.2 / (w.1 * (w.1 + w.2)))
      ((-(1 / 12) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 36 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (3, 3) := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (3, 3) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (3, 3) :=
    hasFDerivAt_snd
  have h3 := h1.fun_mul (h1.fun_add h2)
  have h4 := (hasDerivAt_inv (show ((3 : ℝ) * (3 + 3)) ≠ 0 by norm_num)).comp_hasFDerivAt
    ((3 : ℝ), (3 : ℝ)) h3
  refine (h2.fun_mul h4).congr_fderiv ?_
  ext
  · simp
    norm_num
  · simp
    norm_num

/-- Feenstra, pp. 229–232 and Problem 7.8, a full instance: consumers with unit expenditure and
indirect utility `V(p, q) = log(1/p + 1/q)` (price index with substitution elasticity `2`), so
`d*(p, q) = q/(p(p + q))`, `d(q, p) = p/(q(p + q))` and both elasticities are `1 + u/(1 + u)`;
marginal costs `c* = c = 1` and free-trade prices `p = q = 3`. The equilibrium path exists, the
foreign price and foreign profits fall with the tariff, and a small tariff raises home welfare. -/
theorem bertrand_ces_example (L : ℝ) :
    ∃ pp qp : ℝ → ℝ, pp 0 = 3 ∧ qp 0 = 3 ∧
      (∀ᶠ τ in 𝓝 0, 0 < qp τ ∧ 0 < pp τ ∧
        pp τ * (1 - 1 / (1 + pp τ / qp τ / (1 + pp τ / qp τ))) = (1 + τ) * 1 ∧
        qp τ * (1 - 1 / (1 + qp τ / pp τ / (1 + qp τ / pp τ))) = 1) ∧
      (∃ ps' < 0, HasDerivAt (fun τ => pp τ / (1 + τ)) ps' 0) ∧
      (∃ d < 0, HasDerivAt (fun τ => bertrandForeignProfit (fun p q => q / (p * (p + q)))
        (fun x => 1 * x) τ (pp τ) (qp τ)) d 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        bertrandWelfare (fun p q => Real.log (p⁻¹ + q⁻¹)) (fun y => y) (fun τ => pp τ / (1 + τ)) qp
            (fun τ => qp τ / (pp τ * (pp τ + qp τ))) (fun τ => pp τ / (qp τ * (qp τ + pp τ))) L 0 <
          bertrandWelfare (fun p q => Real.log (p⁻¹ + q⁻¹)) (fun y => y) (fun τ => pp τ / (1 + τ))
            qp (fun τ => qp τ / (pp τ * (pp τ + qp τ))) (fun τ => pp τ / (qp τ * (qp τ + pp τ)))
            L τ := by
  have hc : ContinuousOn (fun u : ℝ => 1 + u / (1 + u)) (Ioi 0) :=
    continuousOn_const.add (continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun u hu => by
        have hu' : 0 < u := hu
        linarith)
  have hη : HasDerivAt (fun u : ℝ => 1 + u / (1 + u)) (1 / 4) (3 / 3) := by
    refine (((hasDerivAt_id' (3 / 3 : ℝ)).fun_div ((hasDerivAt_id' (3 / 3 : ℝ)).const_add 1)
      (by norm_num)).const_add 1).congr_deriv ?_
    norm_num
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (3, 3) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (3, 3) :=
    hasFDerivAt_snd
  have hV : HasFDerivAt (fun w : ℝ × ℝ => Real.log (w.1⁻¹ + w.2⁻¹))
      ((-(3 / (3 * (3 + 3))) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(3 / (3 * (3 + 3))) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (3, 3) := by
    have h3 := ((hasDerivAt_inv (show (3 : ℝ) ≠ 0 by norm_num)).comp_hasFDerivAt
      ((3 : ℝ), (3 : ℝ)) h1).fun_add ((hasDerivAt_inv (show (3 : ℝ) ≠ 0 by
        norm_num)).comp_hasFDerivAt ((3 : ℝ), (3 : ℝ)) h2)
    refine (h3.log (by norm_num)).congr_fderiv ?_
    ext
    · simp
      norm_num
    · simp
      norm_num
  obtain ⟨pp, qp, k1, k2, k3, -, k5, k6⟩ := bertrand_small_tariff_gain_exists (L := L)
    (V := fun p q => Real.log (p⁻¹ + q⁻¹)) (Xs := fun p q => q / (p * (p + q)))
    (Y := fun q p => p / (q * (q + p))) (C := fun y => y) (cs := 1) (c := 1) (p₀ := 3) (q₀ := 3)
    elasticDemandOn_ces elasticDemandOn_ces hc hc (by norm_num)
    (show (3 / 3 : ℝ) ∈ Ioi 0 by norm_num) (show (3 / 3 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
    (by norm_num) hη hη (by norm_num) (by norm_num) one_pos bertrand_cesDemand_hasFDerivAt
    bertrand_cesDemand_hasFDerivAt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (hasDerivAt_id' _) hV
  refine ⟨pp, qp, k1, k2, k3.mono fun τ h =>
    ⟨h.1.1, (div_pos_iff_of_pos_right h.1.1).1 h.1.2.1, h.2⟩, k5, ?_, k6⟩
  refine problem_7_8_solved elasticDemandOn_ces elasticDemandOn_ces k3 (by rw [k1, k2]; exact hη)
    (by rw [k1, k2]; exact hη) (by norm_num) (by norm_num) one_pos
    (by rw [k1, k2]; exact bertrand_cesDemand_hasFDerivAt) ?_ (by rw [k1, k2]; norm_num)
    (by rw [k1, k2]; norm_num)
  intro μ hμ a b
  have e : μ * a * (μ * a + μ * b) = μ * (μ * (a * (a + b))) := by ring
  rw [e, mul_div_mul_left _ _ hμ.ne', div_mul_eq_div_div_swap, inv_mul_eq_div]

end Feenstra.TariffsDumping
