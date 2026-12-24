/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.TwoCountry
import Mathlib.Analysis.Convex.Deriv

/-!
# Bagwell–Staiger: Nash versus politically optimal tariffs, reciprocity (Feenstra, Ch. 9,
pp. 316–321)

Tariff pairs are points `x = (τ, τ*) : ℝ × ℝ`; the reduced forms (9.26) are
`G̃(x) = G[p^w(x), τ]` and `G̃*(x) = G*[p^w(x), τ*]`.

* `bagwellStaigerDominates`, `bagwellStaigerEfficient`: Pareto dominance and efficiency of a tariff
  pair for the two governments.
* `bagwellStaiger_reducedForm_fderiv`: the chain rule on `ℝ × ℝ`; the reduced form has partials
  `G̃_τ = G_p ∂p^w/∂τ + G_τ` and `G̃_τ* = G_p ∂p^w/∂τ*`.
* Theorem (a), p. 317: `bagwellStaiger_a` (at a point where `G̃_τ = G̃*_τ* = 0` and the
  terms-of-trade effects `G̃_τ*`, `G̃*_τ` are nonzero, small moves along `(G̃*_τ, G̃_τ*)` raise both
  objectives), `bagwellStaiger_a_belowLeft` (with the book's signs the improving direction lowers
  both tariffs, Figure 9.3), `bagwellStaiger_a_book` (the Nash equilibrium (9.25) is not efficient
  when `G_p`, `G*_p`, `∂p^w/∂τ`, `∂p^w/∂τ*` are nonzero) and `bagwellStaiger_nash_not_tangent`.
* `bagwellStaiger_termsOfTrade_printed_false` (p. 318): the terms-of-trade effect in (9.25) is
  `G_p ∂p^w/∂τ`, not `G̃_τ` as printed (which is zero at the Nash equilibrium).
* `equation_9_27`, `equation_9_27_politicalOptimum`: the tangency condition in the book's form,
  and that it holds when `G_τ = G*_τ* = 0`.
* Theorem (b), p. 317: `bagwellStaiger_b` (the political optimum is efficient when each
  government's tariff maximises its objective at the fixed world price and `G` falls, `G*` rises,
  in `p^w`), `bagwellStaiger_politicalOptimum_isMax` and `bagwellStaiger_b_of_concave` (the first
  order condition (9.24) with concavity in the own tariff suffices), `bagwellStaiger_b_example`;
  `bagwellStaiger_b_foc_printed_false`: the first order conditions (9.24) alone, i.e. the tangency
  (9.27), do not imply efficiency.
* Reciprocity (9.28): `equation_9_28`, `bagwellStaiger_reciprocity` (reciprocal tariff changes ⇔
  unchanged world price) and `bagwellStaiger_reciprocity_gains` (Figure 9.4: tariff cuts from the
  Nash equilibrium that keep `p^w` fixed raise both objectives), with
  `bagwellStaiger_reciprocity_example`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set Feenstra.TariffsDumping

/-- Pareto dominance between tariff pairs, p. 317: `x` gives both governments at least what `y`
gives and one of them strictly more. -/
def bagwellStaigerDominates (U V : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) : Prop :=
  U y ≤ U x ∧ V y ≤ V x ∧ (U y < U x ∨ V y < V x)

/-- Efficiency of a tariff pair (on the efficiency locus EE, p. 317): no tariff pair Pareto
dominates it. -/
def bagwellStaigerEfficient (U V : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : Prop :=
  ∀ x, ¬ bagwellStaigerDominates U V x y

/-- Feenstra, (9.26), p. 317: if `G` has Fréchet derivative `LG` at `(p^w(x), x.1)` and the world
price `p^w` has Fréchet derivative `LP` at `x`, the reduced form `G̃(x) = G[p^w(x), τ]` is
differentiable with partials `G̃_τ = G_p ∂p^w/∂τ + G_τ` and `G̃_τ* = G_p ∂p^w/∂τ*`. -/
theorem bagwellStaiger_reducedForm_fderiv {G : ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ}
    {LG LP : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hG : HasFDerivAt G LG (P x, x.1)) (hP : HasFDerivAt P LP x) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => G (P y, y.1)) L x ∧
      L (1, 0) = LG (1, 0) * LP (1, 0) + LG (0, 1) ∧ L (0, 1) = LG (1, 0) * LP (0, 1) := by
  have hinner : HasFDerivAt (fun y : ℝ × ℝ => (P y, y.1))
      (LP.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) x := hP.prodMk (hasFDerivAt_fst)
  refine ⟨LG.comp (LP.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)), hG.comp x hinner, ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    rw [twoCountry_linear_apply]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    rw [twoCountry_linear_apply]
    ring

/-- Feenstra, (9.26b), p. 317: the foreign reduced form `G̃*(x) = G*[p^w(x), τ*]` has partials
`G̃*_τ = G*_p ∂p^w/∂τ` and `G̃*_τ* = G*_p ∂p^w/∂τ* + G*_τ*`. -/
theorem bagwellStaiger_reducedForm_fderiv_foreign {Gs : ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ}
    {LG LP : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hG : HasFDerivAt Gs LG (P x, x.2)) (hP : HasFDerivAt P LP x) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => Gs (P y, y.2)) L x ∧
      L (1, 0) = LG (1, 0) * LP (1, 0) ∧ L (0, 1) = LG (1, 0) * LP (0, 1) + LG (0, 1) := by
  have hinner : HasFDerivAt (fun y : ℝ × ℝ => (P y, y.2))
      (LP.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := hP.prodMk (hasFDerivAt_snd)
  refine ⟨LG.comp (LP.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)), hG.comp x hinner, ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd']
    rw [twoCountry_linear_apply]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd']
    rw [twoCountry_linear_apply]
    ring

/-- Along the ray `s ↦ x + s • v`, a function with Fréchet derivative `L` at `x` has derivative
`L v` at `s = 0`. -/
theorem bagwellStaiger_ray_deriv {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x v : ℝ × ℝ}
    (hf : HasFDerivAt f L x) : HasDerivAt (fun s : ℝ => f (x + s • v)) (L v) 0 := by
  have hc : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f L ((fun s : ℝ => x + s • v) 0) := by simpa using hf
  exact hf'.comp_hasDerivAt (f := fun s : ℝ => x + s • v) 0 hc

/-- Feenstra, Theorem (a) (Bagwell and Staiger 1999; Grossman and Helpman 1995a), p. 317. Let the
reduced forms `G̃`, `G̃*` have Fréchet derivatives `L`, `Ls` at the Nash equilibrium `N`, where
`G̃_τ = L (1, 0) = 0` and `G̃*_τ* = Ls (0, 1) = 0` (9.25), and suppose the terms-of-trade effects
`G̃_τ* = L (0, 1)` and `G̃*_τ = Ls (1, 0)` are nonzero. Then moving a little in the direction
`(G̃*_τ, G̃_τ*)` strictly raises both objectives. -/
theorem bagwellStaiger_a {Gt Gts : ℝ × ℝ → ℝ} {L Ls : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ}
    (hG : HasFDerivAt Gt L N) (hGs : HasFDerivAt Gts Ls N) (hnash : L (1, 0) = 0)
    (hnashs : Ls (0, 1) = 0) (htot : L (0, 1) ≠ 0) (htots : Ls (1, 0) ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (0 : ℝ) δ, Gt N < Gt (N + s • (Ls (1, 0), L (0, 1))) ∧
      Gts N < Gts (N + s • (Ls (1, 0), L (0, 1))) := by
  set v : ℝ × ℝ := (Ls (1, 0), L (0, 1)) with hv
  have h1 := bagwellStaiger_ray_deriv (v := v) hG
  have h2 := bagwellStaiger_ray_deriv (v := v) hGs
  have hLv : L v = L (0, 1) ^ 2 := by
    rw [hv, twoCountry_linear_apply, hnash]; ring
  have hLsv : Ls v = Ls (1, 0) ^ 2 := by
    rw [hv, twoCountry_linear_apply, hnashs]; ring
  rw [hLv] at h1
  rw [hLsv] at h2
  obtain ⟨δ1, hδ1, hW1⟩ := tariff_small_gain_of_deriv_pos h1 (by positivity)
  obtain ⟨δ2, hδ2, hW2⟩ := tariff_small_gain_of_deriv_pos h2 (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
  have hs1 : s ∈ Ioo 0 δ1 := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hs2 : s ∈ Ioo 0 δ2 := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  have e1 := hW1 s hs1
  have e2 := hW2 s hs2
  simp only [zero_smul, add_zero] at e1 e2
  exact ⟨e1, e2⟩

/-- Feenstra, Theorem (a), p. 317 and Figure 9.3: with the book's signs (`G̃_τ* < 0`: a foreign
tariff raises `p^w` and hurts home; `G̃*_τ < 0`), the improving direction of `bagwellStaiger_a`
lowers both tariffs, so the Pareto-improving region lies below and to the left of `N`; in
particular `N` is not efficient. -/
theorem bagwellStaiger_a_belowLeft {Gt Gts : ℝ × ℝ → ℝ} {L Ls : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ}
    (hG : HasFDerivAt Gt L N) (hGs : HasFDerivAt Gts Ls N) (hnash : L (1, 0) = 0)
    (hnashs : Ls (0, 1) = 0) (htot : L (0, 1) < 0) (htots : Ls (1, 0) < 0) :
    (∃ δ > (0 : ℝ), ∀ s ∈ Ioo (0 : ℝ) δ, (N + s • (Ls (1, 0), L (0, 1))).1 < N.1 ∧
      (N + s • (Ls (1, 0), L (0, 1))).2 < N.2 ∧ Gt N < Gt (N + s • (Ls (1, 0), L (0, 1))) ∧
      Gts N < Gts (N + s • (Ls (1, 0), L (0, 1)))) ∧ ¬ bagwellStaigerEfficient Gt Gts N := by
  obtain ⟨δ, hδ, h⟩ := bagwellStaiger_a hG hGs hnash hnashs htot.ne htots.ne
  have hmain : ∀ s ∈ Ioo 0 δ, (N + s • (Ls (1, 0), L (0, 1))).1 < N.1 ∧
      (N + s • (Ls (1, 0), L (0, 1))).2 < N.2 ∧ Gt N < Gt (N + s • (Ls (1, 0), L (0, 1))) ∧
      Gts N < Gts (N + s • (Ls (1, 0), L (0, 1))) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    refine ⟨?_, ?_, (h s hs).1, (h s hs).2⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith
  refine ⟨⟨δ, hδ, hmain⟩, fun hE => ?_⟩
  have hs : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨-, -, h1, h2⟩ := hmain (δ / 2) hs
  exact hE _ ⟨h1.le, h2.le, Or.inl h1⟩

/-- Feenstra, Theorem (a), p. 317: under the hypotheses of `bagwellStaiger_a` the Nash
equilibrium is not efficient. -/
theorem bagwellStaiger_a_not_efficient {Gt Gts : ℝ × ℝ → ℝ} {L Ls : ℝ × ℝ →L[ℝ] ℝ}
    {N : ℝ × ℝ} (hG : HasFDerivAt Gt L N) (hGs : HasFDerivAt Gts Ls N) (hnash : L (1, 0) = 0)
    (hnashs : Ls (0, 1) = 0) (htot : L (0, 1) ≠ 0) (htots : Ls (1, 0) ≠ 0) :
    ¬ bagwellStaigerEfficient Gt Gts N := by
  obtain ⟨δ, hδ, h⟩ := bagwellStaiger_a hG hGs hnash hnashs htot htots
  intro hE
  have hs : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := h (δ / 2) hs
  exact hE _ ⟨h1.le, h2.le, Or.inl h1⟩

/-- Feenstra, Theorem (a), p. 317, in terms of the underlying objectives. Let `G`, `G*` have
Fréchet derivatives `LG`, `LGs` at `(p^w(N), τ_N)`, `(p^w(N), τ*_N)` and `p^w` have Fréchet
derivative `LP` at `N`. If the Nash conditions (9.25) hold,
`G_p ∂p^w/∂τ + G_τ = 0` and `G*_p ∂p^w/∂τ* + G*_τ* = 0`, and terms of trade matter
(`G_p, G*_p, ∂p^w/∂τ, ∂p^w/∂τ*` nonzero), the Nash equilibrium is not efficient. -/
theorem bagwellStaiger_a_book {G Gs P : ℝ × ℝ → ℝ} {LG LGs LP : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ}
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hP : HasFDerivAt P LP N) (hnash : LG (1, 0) * LP (1, 0) + LG (0, 1) = 0)
    (hnashs : LGs (1, 0) * LP (0, 1) + LGs (0, 1) = 0) (hGp : LG (1, 0) ≠ 0)
    (hGsp : LGs (1, 0) ≠ 0) (ha : LP (1, 0) ≠ 0) (hb : LP (0, 1) ≠ 0) :
    ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) N := by
  obtain ⟨L, hL, hL1, hL2⟩ := bagwellStaiger_reducedForm_fderiv hG hP
  obtain ⟨Ls, hLs, hLs1, hLs2⟩ := bagwellStaiger_reducedForm_fderiv_foreign hGs hP
  refine bagwellStaiger_a_not_efficient hL hLs (by rw [hL1, hnash]) (by rw [hLs2, hnashs]) ?_ ?_
  · rw [hL2]; exact mul_ne_zero hGp hb
  · rw [hLs1]; exact mul_ne_zero hGsp ha

/-- Feenstra, p. 317: at the Nash equilibrium the iso-curves of `G̃` and `G̃*` are not tangent:
the cross-multiplied tangency condition `G̃_τ G̃*_τ* = G̃_τ* G̃*_τ` fails (`G̃_τ = 0` while
both terms-of-trade effects are nonzero). -/
theorem bagwellStaiger_nash_not_tangent {Gtτ Gtτs Gtsτ Gtsτs : ℝ} (hnash : Gtτ = 0)
    (htot : Gtτs ≠ 0) (htots : Gtsτ ≠ 0) :
    Gtτ * Gtsτs ≠ Gtτs * Gtsτ := by
  rw [hnash, zero_mul]
  exact (mul_ne_zero htot htots).symm

/-- Feenstra, p. 318, printed: "the terms of trade effect ... is included in (9.25) by the terms
`G̃_τ` and `G̃*_τ*`". False: at the Nash equilibrium `G̃_τ = G_p ∂p^w/∂τ + G_τ = 0`, whereas the
terms-of-trade term `G_p ∂p^w/∂τ` is nonzero when the world price responds to the tariff. The
terms of trade enter (9.25) through `G_p ∂p^w/∂τ` and `G*_p ∂p^w/∂τ*`; consequently Nash tariffs
violate the political first order condition, `G_τ ≠ 0`. -/
theorem bagwellStaiger_termsOfTrade_printed_false {Gp Gτ a : ℝ} (hnash : Gp * a + Gτ = 0)
    (hGp : Gp ≠ 0) (ha : a ≠ 0) : Gp * a + Gτ ≠ Gp * a ∧ Gτ ≠ 0 := by
  have h : Gp * a ≠ 0 := mul_ne_zero hGp ha
  refine ⟨by rw [hnash]; exact h.symm, fun h0 => h (by linarith)⟩

/-- Feenstra, (9.27), p. 318: substituting the reduced-form partials of (9.26)
(`G̃_τ = G_τ + G_p ∂p^w/∂τ`, `G̃_τ* = G_p ∂p^w/∂τ*`, `G̃*_τ = G*_p ∂p^w/∂τ`,
`G̃*_τ* = G*_τ* + G*_p ∂p^w/∂τ*`) into the tangency condition `G̃_τ/G̃_τ* = G̃*_τ/G̃*_τ*`
gives (9.27). -/
theorem equation_9_27 {Gtτ Gtτs Gtsτ Gtsτs Gp Gτ Gsp Gsτs a b : ℝ}
    (h1 : Gtτ = Gτ + Gp * a) (h2 : Gtτs = Gp * b) (h3 : Gtsτ = Gsp * a)
    (h4 : Gtsτs = Gsτs + Gsp * b) :
    Gtτ / Gtτs = Gtsτ / Gtsτs ↔ (Gτ + Gp * a) / (Gp * b) = (Gsp * a) / (Gsτs + Gsp * b) := by
  rw [h1, h2, h3, h4]

/-- Feenstra, (9.27), p. 318: at the politically optimal tariffs, `G_τ = G*_τ* = 0` (9.24), both
sides of (9.27) equal `(∂p^w/∂τ)/(∂p^w/∂τ*)`, so the tangency condition holds (given
`G_p, G*_p ≠ 0`). -/
theorem equation_9_27_politicalOptimum {Gp Gsp a b : ℝ} (hGp : Gp ≠ 0) (hGsp : Gsp ≠ 0) :
    (0 + Gp * a) / (Gp * b) = a / b ∧ (Gsp * a) / (0 + Gsp * b) = a / b := by
  constructor
  · rw [zero_add, mul_div_mul_left _ _ hGp]
  · rw [zero_add, mul_div_mul_left _ _ hGsp]

/-- Feenstra, Theorem (b) (Bagwell and Staiger 1999), p. 317: the political optimum is efficient.
Hypotheses (the substance of "politically optimal", (9.24)): at the world price `p^w_A` the home
tariff `τ_A` maximises `G(p^w_A, ·)` and the foreign tariff `τ*_A` maximises `G*(p^w_A, ·)`; and
the home objective falls, the foreign objective rises, in the world price of the home import.
Then no tariff pair Pareto dominates `A` for the reduced forms (9.26). The book's proof shows only
the tangency (9.27); see `bagwellStaiger_b_foc_printed_false`. -/
theorem bagwellStaiger_b {G Gs : ℝ → ℝ → ℝ} {P : ℝ × ℝ → ℝ} {A : ℝ × ℝ}
    (hH : ∀ τ, G (P A) τ ≤ G (P A) A.1) (hF : ∀ τs, Gs (P A) τs ≤ Gs (P A) A.2)
    (hGp : ∀ τ, StrictAnti fun p => G p τ) (hGsp : ∀ τs, StrictMono fun p => Gs p τs) :
    bagwellStaigerEfficient (fun x => G (P x) x.1) (fun x => Gs (P x) x.2) A := by
  rintro x ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  rcases lt_trichotomy (P x) (P A) with hlt | heq | hgt
  · have := hGsp x.2 hlt
    have := hF x.2
    simp only at *
    linarith
  · rw [heq] at h1 h2 h3
    have := hH x.1
    have := hF x.2
    rcases h3 with h3 | h3 <;> linarith
  · have := hGp x.1 hgt
    have := hH x.1
    simp only at *
    linarith

/-- Feenstra, (9.24), p. 316: if the objective is concave in the own tariff, the first order
condition `G_τ = 0` at `τ_A` gives a global maximum over tariffs. -/
theorem bagwellStaiger_politicalOptimum_isMax {f : ℝ → ℝ} {τA : ℝ}
    (hconc : ConcaveOn ℝ univ f) (hfoc : HasDerivAt f 0 τA) : ∀ τ, f τ ≤ f τA := by
  intro τ
  rcases lt_trichotomy τ τA with hlt | heq | hgt
  · have h := hconc.le_slope_of_hasDerivAt (mem_univ τ) (mem_univ τA) hlt hfoc
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith
  · rw [heq]
  · have h := hconc.slope_le_of_hasDerivAt (mem_univ τA) (mem_univ τ) hgt hfoc
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith

/-- Feenstra, Theorem (b), p. 317, from the first order conditions (9.24): if `G(p^w_A, ·)` and
`G*(p^w_A, ·)` are concave with `G_τ = 0` at `τ_A` and `G*_τ* = 0` at `τ*_A`, and `G` falls, `G*`
rises, in the world price, the political optimum is efficient. -/
theorem bagwellStaiger_b_of_concave {G Gs : ℝ → ℝ → ℝ} {P : ℝ × ℝ → ℝ} {A : ℝ × ℝ}
    (hconc : ConcaveOn ℝ univ (G (P A))) (hconcs : ConcaveOn ℝ univ (Gs (P A)))
    (hfoc : HasDerivAt (G (P A)) 0 A.1) (hfocs : HasDerivAt (Gs (P A)) 0 A.2)
    (hGp : ∀ τ, StrictAnti fun p => G p τ) (hGsp : ∀ τs, StrictMono fun p => Gs p τs) :
    bagwellStaigerEfficient (fun x => G (P x) x.1) (fun x => Gs (P x) x.2) A :=
  bagwellStaiger_b (bagwellStaiger_politicalOptimum_isMax hconc hfoc)
    (bagwellStaiger_politicalOptimum_isMax hconcs hfocs) hGp hGsp

/-- Feenstra, Theorem (b), p. 317: an instance. `G(p, τ) = -p - (τ - 1)²`,
`G*(p, τ*) = p - (τ* - 1)²` and `p^w(τ, τ*) = τ*/τ`; the political optimum `(1, 1)` is
efficient. -/
theorem bagwellStaiger_b_example :
    bagwellStaigerEfficient (fun x : ℝ × ℝ => -(x.2 / x.1) - (x.1 - 1) ^ 2)
      (fun x : ℝ × ℝ => x.2 / x.1 - (x.2 - 1) ^ 2) (1, 1) := by
  have h := bagwellStaiger_b (G := fun p τ => -p - (τ - 1) ^ 2)
    (Gs := fun p τs => p - (τs - 1) ^ 2) (P := fun x => x.2 / x.1) (A := (1, 1))
    (fun τ => by simp only; nlinarith [sq_nonneg (τ - 1)])
    (fun τs => by simp only; nlinarith [sq_nonneg (τs - 1)])
    (fun τ a b hab => by simp only; linarith) (fun τs a b hab => by simp only; linarith)
  exact h

/-- Feenstra, Theorem (b), p. 318, as proved in the book: the first order conditions (9.24) give
the tangency (9.27) but not efficiency. Counterexample with all the book's signs:
`G(p, τ) = -p + (τ - 1)²` and `G*(p, τ*) = p + (τ* - 1)²` (so `G_p < 0 < G*_p`),
`p^w(τ, τ*) = τ*/τ` (falling in `τ`, rising in `τ*`, as in (9.22)); at `A = (1, 1)`,
`G_τ = G*_τ* = 0`, yet `(2, 2)` raises both objectives. -/
theorem bagwellStaiger_b_foc_printed_false :
    ¬ (∀ (G Gs : ℝ → ℝ → ℝ) (P : ℝ × ℝ → ℝ) (A : ℝ × ℝ),
      HasDerivAt (G (P A)) 0 A.1 → HasDerivAt (Gs (P A)) 0 A.2 →
      (∀ τ, StrictAnti fun p => G p τ) → (∀ τs, StrictMono fun p => Gs p τs) →
      (∀ τs > 0, StrictAntiOn (fun τ => P (τ, τs)) (Ioi 0)) →
      (∀ τ > 0, StrictMonoOn (fun τs => P (τ, τs)) (Ioi 0)) →
      bagwellStaigerEfficient (fun x => G (P x) x.1) (fun x => Gs (P x) x.2) A) := by
  intro h
  have hd : HasDerivAt (fun τ : ℝ => (τ - 1) ^ 2) 0 1 := by
    have := ((hasDerivAt_id' (1 : ℝ)).sub_const 1).pow 2
    convert this using 1
    norm_num
  have hE := h (fun p τ => -p + (τ - 1) ^ 2) (fun p τs => p + (τs - 1) ^ 2)
    (fun x => x.2 / x.1) (1, 1) (by simpa using hd.const_add (-(1 / 1 : ℝ)))
    (by simpa using hd.const_add (1 / 1 : ℝ))
    (fun τ a b hab => by simp only; linarith) (fun τs a b hab => by simp only; linarith)
    (fun τs hτs a ha b hb hab => by
      simp only
      exact div_lt_div_of_pos_left hτs (mem_Ioi.1 ha) hab)
    (fun τ hτ a _ b _ hab => by
      simp only
      exact div_lt_div_of_pos_right hab hτ)
  apply hE (2, 2)
  refine ⟨?_, ?_, Or.inl ?_⟩ <;> norm_num

/-- Feenstra, (9.28), p. 319: with `m¹ ≠ 0`,
`p^{w0}(m¹ - m⁰) = p^{w1} m¹ - p^{w0} m⁰` if and only if `p^{w1} = p^{w0}`. -/
theorem equation_9_28 {pw0 pw1 m0 m1 : ℝ} (hm1 : m1 ≠ 0) :
    pw0 * (m1 - m0) = pw1 * m1 - pw0 * m0 ↔ pw1 = pw0 := by
  constructor
  · intro h
    have h' : (pw1 - pw0) * m1 = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd h0 hm1
  · intro h
    rw [h]
    ring

/-- Feenstra, (9.28), p. 319: Bagwell and Staiger's reciprocity, `p^{w0} Δm = Δm*`. With trade
balance abroad (`m*ⁱ = p^{wi} x*ⁱ`) and market clearing (`x*ⁱ = mⁱ`), tariff changes are
reciprocal if and only if they leave the world price unchanged (given `m¹ ≠ 0`). -/
theorem bagwellStaiger_reciprocity {pw0 pw1 m0 m1 xs0 xs1 ms0 ms1 : ℝ}
    (hTB0 : ms0 = pw0 * xs0) (hTB1 : ms1 = pw1 * xs1) (hx0 : xs0 = m0) (hx1 : xs1 = m1)
    (hm1 : m1 ≠ 0) : pw0 * (m1 - m0) = ms1 - ms0 ↔ pw1 = pw0 := by
  rw [hTB0, hTB1, hx0, hx1]
  exact equation_9_28 hm1

/-- Feenstra, p. 320 and Figure 9.4: reciprocal tariff cuts from the Nash equilibrium raise both
objectives. At `N`, the Nash conditions (9.25) `G_p ∂p^w/∂τ + G_τ = 0` with `G_p < 0`,
`∂p^w/∂τ < 0` force `G_τ < 0` (and likewise `G*_τ* < 0`), so with the world price held at its
Nash level (the locus PP), slightly lower tariffs raise both objectives. -/
theorem bagwellStaiger_reciprocity_gains {G Gs : ℝ → ℝ → ℝ} {P : ℝ × ℝ → ℝ} {N : ℝ × ℝ}
    {Gp Gτ Gsp Gsτs a b : ℝ} (hGτ : HasDerivAt (G (P N)) Gτ N.1)
    (hGsτs : HasDerivAt (Gs (P N)) Gsτs N.2) (hnash : Gp * a + Gτ = 0)
    (hnashs : Gsp * b + Gsτs = 0) (hGp : Gp < 0) (ha : a < 0) (hGsp : 0 < Gsp) (hb : 0 < b) :
    ∃ δ > 0, ∀ x : ℝ × ℝ, P x = P N → x.1 ∈ Ioo (N.1 - δ) N.1 → x.2 ∈ Ioo (N.2 - δ) N.2 →
      G (P N) N.1 < G (P x) x.1 ∧ Gs (P N) N.2 < Gs (P x) x.2 := by
  have hneg : Gτ < 0 := by nlinarith
  have hnegs : Gsτs < 0 := by nlinarith
  have h1 : HasDerivAt (fun s => G (P N) (N.1 - s)) (-Gτ) 0 :=
    HasDerivAt.comp_const_sub N.1 0 (by simpa using hGτ)
  have h2 : HasDerivAt (fun s => Gs (P N) (N.2 - s)) (-Gsτs) 0 :=
    HasDerivAt.comp_const_sub N.2 0 (by simpa using hGsτs)
  obtain ⟨δ1, hδ1, hW1⟩ := tariff_small_gain_of_deriv_pos h1 (by linarith)
  obtain ⟨δ2, hδ2, hW2⟩ := tariff_small_gain_of_deriv_pos h2 (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx hx1 hx2 => ?_⟩
  have hs1 : N.1 - x.1 ∈ Ioo 0 δ1 :=
    ⟨by linarith [hx1.2], by linarith [hx1.1, min_le_left δ1 δ2]⟩
  have hs2 : N.2 - x.2 ∈ Ioo 0 δ2 :=
    ⟨by linarith [hx2.2], by linarith [hx2.1, min_le_right δ1 δ2]⟩
  have e1 := hW1 _ hs1
  have e2 := hW2 _ hs2
  simp only [sub_zero, sub_sub_cancel] at e1 e2
  rw [hx]
  exact ⟨e1, e2⟩

/-- Feenstra, p. 320: an instance of `bagwellStaiger_reciprocity_gains`. With
`p^w(τ, τ*) = τ*/τ`, `G(p, τ) = -p - (τ - 1)²/4` and `G*(p, τ*) = p - (τ* - 1)²/4`, the point
`N = (2, 2)` satisfies (9.25): `∂p^w/∂τ = -1/2`, `∂p^w/∂τ* = 1/2`, `G_τ = G*_τ* = -1/2`. -/
theorem bagwellStaiger_reciprocity_example :
    HasDerivAt ((fun p τ : ℝ => -p - (τ - 1) ^ 2 / 4) ((fun x : ℝ × ℝ => x.2 / x.1) (2, 2)))
      (-1 / 2) (2, 2).1 ∧
    HasDerivAt ((fun p τs : ℝ => p - (τs - 1) ^ 2 / 4) ((fun x : ℝ × ℝ => x.2 / x.1) (2, 2)))
      (-1 / 2) (2, 2).2 ∧
    HasDerivAt (fun τ : ℝ => 2 / τ) (-1 / 2) 2 ∧ HasDerivAt (fun τs : ℝ => τs / 2) (1 / 2) 2 ∧
    (-1 : ℝ) * (-1 / 2) + (-1 / 2) = 0 ∧ (1 : ℝ) * (1 / 2) + (-1 / 2) = 0 := by
  have hsq : HasDerivAt (fun τ : ℝ => (τ - 1) ^ 2 / 4) (1 / 2) 2 := by
    have := (((hasDerivAt_id' (2 : ℝ)).sub_const 1).pow 2).div_const 4
    convert this using 1; norm_num
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · convert (hsq.const_sub (-(2 / 2 : ℝ))) using 1
    norm_num
  · convert (hsq.const_sub (2 / 2 : ℝ)) using 1
    norm_num
  · have := (hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2
    convert this using 1
    · funext τ; simp [div_eq_mul_inv]
    · norm_num
  · convert (hasDerivAt_id' (2 : ℝ)).div_const 2 using 1

end Feenstra.PoliticalEconomy
