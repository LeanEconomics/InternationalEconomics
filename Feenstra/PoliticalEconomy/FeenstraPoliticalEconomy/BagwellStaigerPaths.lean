/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.BagwellStaiger
import FeenstraPoliticalEconomy.TwoCountryPaths

/-!
# Bagwell–Staiger with the world price solved from market clearing (Feenstra, Ch. 9, pp. 316–321)

The theorems of `BagwellStaiger` on Nash tariffs and reciprocity take the world price `p^w(τ, τ*)`
as differentiable with nonzero partial derivatives. Here `p^w` is any function that clears the
market (9.21) near the Nash equilibrium, with primitives `TwoCountryMarket` (`m' < 0 < x*'`); its
derivative and the signs (9.22) come from `twoCountryPrice_hasFDerivAt`.

* (9.26): `bagwellStaiger_reducedForm_fderiv_solved`,
  `bagwellStaiger_reducedForm_fderiv_foreign_solved`.
* `bagwellStaigerNash`: each tariff is a (local) best response; `bagwellStaigerNash_foc`: this
  implies the first-order conditions (9.25).
* Theorem (a), p. 317: `bagwellStaiger_a_book_solved` (the Nash equilibrium is not efficient),
  `bagwellStaiger_a_belowLeft_solved` (with `G_p < 0 < G*_p` lowering both tariffs a little benefits
  both countries, Figure 9.3), `bagwellStaiger_a_exists` (from a single equilibrium price).
* Reciprocity, p. 320: `bagwellStaiger_reciprocity_gains_solved`: along the locus of tariffs that
  keep the world price at its Nash level, small tariff cuts benefit both countries (Figure 9.4).
* `bagwellStaiger_tariffWar_example`: a tariff war between two welfare-maximising governments with
  linear demand and supply, Nash tariffs `(2, 3/2)`, meets every hypothesis.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

variable {m m' xs xs' : ℝ → ℝ} {Q E : Set ℝ}

/-- Feenstra, (9.26a), p. 317, world price solved from (9.21): the home reduced form
`G̃(x) = G[p^w(x), τ]` is differentiable with partials `G̃_τ = G_p ∂p^w/∂τ + G_τ` and
`G̃_τ* = G_p ∂p^w/∂τ*`, where `∂p^w/∂τ`, `∂p^w/∂τ*` are those of `twoCountryPriceDeriv`. -/
theorem bagwellStaiger_reducedForm_fderiv_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G P : ℝ × ℝ → ℝ} {LG : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2)
    (hclear : ∀ᶠ y in 𝓝 x, twoCountryClears m xs Q E y (P y))
    (hG : HasFDerivAt G LG (P x, x.1)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => G (P y, y.1)) L x ∧
      L (1, 0) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (1, 0) + LG (0, 1) ∧
      L (0, 1) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (0, 1) :=
  bagwellStaiger_reducedForm_fderiv hG (twoCountryPrice_hasFDerivAt H h1 h2 hclear)

/-- Feenstra, (9.26b), p. 317, world price solved from (9.21): the foreign reduced form
`G̃*(x) = G*[p^w(x), τ*]` is differentiable with partials `G̃*_τ = G*_p ∂p^w/∂τ` and
`G̃*_τ* = G*_p ∂p^w/∂τ* + G*_τ*`. -/
theorem bagwellStaiger_reducedForm_fderiv_foreign_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {Gs P : ℝ × ℝ → ℝ} {LG : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2)
    (hclear : ∀ᶠ y in 𝓝 x, twoCountryClears m xs Q E y (P y))
    (hG : HasFDerivAt Gs LG (P x, x.2)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => Gs (P y, y.2)) L x ∧
      L (1, 0) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (1, 0) ∧
      L (0, 1) = LG (1, 0) *
        twoCountryPriceDeriv (m' (P x * x.1)) (xs' (P x / x.2)) x (P x) (0, 1) + LG (0, 1) :=
  bagwellStaiger_reducedForm_fderiv_foreign hG (twoCountryPrice_hasFDerivAt H h1 h2 hclear)

/-- Nash equilibrium in tariffs, p. 317: each country's tariff maximises its own reduced form
(9.26), given the tariff of the other. Only a local maximum is required, which every (interior) Nash
equilibrium satisfies. -/
def bagwellStaigerNash (G Gs P : ℝ × ℝ → ℝ) (N : ℝ × ℝ) : Prop :=
  IsLocalMax (fun s => G (P (s, N.2), s)) N.1 ∧ IsLocalMax (fun s => Gs (P (N.1, s), s)) N.2

/-- Feenstra, (9.25a) and (9.25b), pp. 316–317: a Nash equilibrium in tariffs satisfies the
first-order conditions `G_p ∂p^w/∂τ + G_τ = 0` and `G*_p ∂p^w/∂τ* + G*_τ* = 0`, with the world
price solved from (9.21). -/
theorem bagwellStaigerNash_foc (H : TwoCountryMarket m m' xs xs' Q E) {G Gs P : ℝ × ℝ → ℝ}
    {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) :
    LG (1, 0) * twoCountryPriceDeriv (m' (P N * N.1)) (xs' (P N / N.2)) N (P N) (1, 0) +
        LG (0, 1) = 0 ∧
      LGs (1, 0) * twoCountryPriceDeriv (m' (P N * N.1)) (xs' (P N / N.2)) N (P N) (0, 1) +
        LGs (0, 1) = 0 := by
  obtain ⟨L, hL, hL1, -⟩ := bagwellStaiger_reducedForm_fderiv_solved H h1 h2 hclear hG
  obtain ⟨Ls, hLs, -, hLs2⟩ :=
    bagwellStaiger_reducedForm_fderiv_foreign_solved H h1 h2 hclear hGs
  rw [← hL1, ← hLs2]
  exact ⟨hN.1.hasDerivAt_eq_zero (twoCountry_partial_fst hL),
    hN.2.hasDerivAt_eq_zero (twoCountry_partial_snd hLs)⟩

/-- Feenstra, Theorem (a) (Bagwell and Staiger 1999; Grossman and Helpman 1995a), p. 317, from
primitives: let `p^w(τ, τ*)` clear the market (9.21) near the Nash equilibrium `N` in tariffs, with
`m' < 0 < x*'`. If both governments care about the terms of trade at `N` (`G_p ≠ 0`, `G*_p ≠ 0`),
then `N` is not efficient. The differentiability of `p^w`, its nonzero partial derivatives and the
conditions (9.25) are all derived. -/
theorem bagwellStaiger_a_book_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G Gs P : ℝ × ℝ → ℝ} {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) (hGp : LG (1, 0) ≠ 0) (hGsp : LGs (1, 0) ≠ 0) :
    ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) N := by
  have h0 := hclear.self_of_nhds
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (H.imports_neg _ h0.1) (H.exports_pos _ h0.2.1)
    h1 h2 (twoCountryClears_pos H h1 h0)
  obtain ⟨f1, f2⟩ := bagwellStaigerNash_foc H h1 h2 hclear hG hGs hN
  exact bagwellStaiger_a_book hG hGs (twoCountryPrice_hasFDerivAt H h1 h2 hclear) f1 f2 hGp hGsp
    hs1.ne hs2.ne'

/-- Feenstra, Theorem (a), p. 317 and Figure 9.3, from primitives: with the hypotheses of
`bagwellStaiger_a_book_solved` and the book's signs (a higher world price hurts home, `G_p < 0`, and
benefits the foreign country, `G*_p > 0`), there is a direction `v` that lowers both tariffs such
that every small move from the Nash equilibrium along `v` leads to a market equilibrium with both
objectives strictly higher. -/
theorem bagwellStaiger_a_belowLeft_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G Gs P : ℝ × ℝ → ℝ} {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) (hGp : LG (1, 0) < 0) (hGsp : 0 < LGs (1, 0)) :
    ∃ v : ℝ × ℝ, v.1 < 0 ∧ v.2 < 0 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      twoCountryClears m xs Q E (N + s • v) (P (N + s • v)) ∧
      G (P N, N.1) < G (P (N + s • v), (N + s • v).1) ∧
      Gs (P N, N.2) < Gs (P (N + s • v), (N + s • v).2) := by
  have h0 := hclear.self_of_nhds
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (H.imports_neg _ h0.1) (H.exports_pos _ h0.2.1)
    h1 h2 (twoCountryClears_pos H h1 h0)
  obtain ⟨f1, f2⟩ := bagwellStaigerNash_foc H h1 h2 hclear hG hGs hN
  obtain ⟨L, hL, hL1, hL2⟩ := bagwellStaiger_reducedForm_fderiv_solved H h1 h2 hclear hG
  obtain ⟨Ls, hLs, hLs1, hLs2⟩ :=
    bagwellStaiger_reducedForm_fderiv_foreign_solved H h1 h2 hclear hGs
  have k1 : L (0, 1) < 0 := by rw [hL2]; exact mul_neg_of_neg_of_pos hGp hs2
  have k2 : Ls (1, 0) < 0 := by rw [hLs1]; exact mul_neg_of_pos_of_neg hGsp hs1
  obtain ⟨δ, hδ, h⟩ := bagwellStaiger_a hL hLs (hL1.trans f1) (hLs2.trans f2) k1.ne k2.ne
  refine ⟨(Ls (1, 0), L (0, 1)), k2, k1, ?_⟩
  have hc : ContinuousAt (fun s : ℝ => N + s • (Ls (1, 0), L (0, 1))) 0 := by fun_prop
  have hc' : ∀ᶠ s in 𝓝[>] (0 : ℝ), twoCountryClears m xs Q E (N + s • (Ls (1, 0), L (0, 1)))
      (P (N + s • (Ls (1, 0), L (0, 1)))) :=
    (hc.eventually (by simpa using hclear)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hc', Ioo_mem_nhdsGT hδ] with s hs hsδ using ⟨hs, h s hsδ⟩

/-- Feenstra, Theorem (a), p. 317, existence form: let `p₀` clear the market at the tariffs `N`
and let the Nash first-order conditions (9.25) hold there, with the partial derivatives of `p^w`
written in terms of the primitives (`twoCountryPriceDeriv`). Then near `N` there is a unique
market-clearing world price `p^w(τ, τ*)`, and with `G_p, G*_p ≠ 0` the tariffs `N` are not
efficient. -/
theorem bagwellStaiger_a_exists (H : TwoCountryMarket m m' xs xs' Q E) {G Gs : ℝ × ℝ → ℝ}
    {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} {p₀ : ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (h0 : twoCountryClears m xs Q E N p₀) (hG : HasFDerivAt G LG (p₀, N.1))
    (hGs : HasFDerivAt Gs LGs (p₀, N.2))
    (hnash : LG (1, 0) * twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (1, 0) +
      LG (0, 1) = 0)
    (hnashs : LGs (1, 0) * twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (0, 1) +
      LGs (0, 1) = 0) (hGp : LG (1, 0) ≠ 0) (hGsp : LGs (1, 0) ≠ 0) :
    ∃ P : ℝ × ℝ → ℝ, P N = p₀ ∧ (∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) ∧
      (∀ᶠ x in 𝓝 N, ∀ q, twoCountryClears m xs Q E x q → q = P x) ∧
      ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) N := by
  obtain ⟨P, hPN, hP, hu, hd, hs1, hs2⟩ := twoCountryPrice_exists H h1 h2 h0
  exact ⟨P, hPN, hP, hu, bagwellStaiger_a_book (by rwa [hPN]) (by rwa [hPN]) hd hnash hnashs hGp
    hGsp hs1.ne hs2.ne'⟩

/-- A function with a negative derivative at `a` is higher just to the left of `a`. -/
theorem bagwellStaiger_left_gain {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) (hneg : f' < 0) :
    ∀ᶠ s in 𝓝[<] a, f a < f s := by
  have h : ∀ᶠ s in 𝓝[≠] a, slope f a s < 0 := hf.tendsto_slope.eventually (Iio_mem_nhds hneg)
  filter_upwards [h.filter_mono (nhdsWithin_mono a fun s (hs : s < a) => hs.ne),
    self_mem_nhdsWithin] with s hs hsa
  have hsa : s < a := hsa
  rw [slope_def_field, div_neg_iff] at hs
  rcases hs with h | h
  · linarith [h.1]
  · linarith [h.2]

/-- Feenstra, p. 320 and Figure 9.4 (reciprocity), from primitives: at a Nash equilibrium `N` with
`G_p < 0 < G*_p`, there is a differentiable, increasing locus `τ = T(τ*)` of tariffs through `N`
at which the market still clears at the Nash world price, and small reciprocal tariff cuts along it
raise both objectives. -/
theorem bagwellStaiger_reciprocity_gains_solved (H : TwoCountryMarket m m' xs xs' Q E)
    {G Gs P : ℝ × ℝ → ℝ} {LG LGs : ℝ × ℝ →L[ℝ] ℝ} {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x))
    (hG : HasFDerivAt G LG (P N, N.1)) (hGs : HasFDerivAt Gs LGs (P N, N.2))
    (hN : bagwellStaigerNash G Gs P N) (hGp : LG (1, 0) < 0) (hGsp : 0 < LGs (1, 0)) :
    ∃ (T : ℝ → ℝ) (T' : ℝ), T N.2 = N.1 ∧ HasDerivAt T T' N.2 ∧ 0 < T' ∧
      (∀ᶠ s in 𝓝 N.2, twoCountryClears m xs Q E (T s, s) (P N)) ∧
      ∀ᶠ s in 𝓝[<] N.2, T s < N.1 ∧ s < N.2 ∧ G (P N, N.1) < G (P N, T s) ∧
        Gs (P N, N.2) < Gs (P N, s) := by
  have h0 := hclear.self_of_nhds
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (H.imports_neg _ h0.1) (H.exports_pos _ h0.2.1)
    h1 h2 (twoCountryClears_pos H h1 h0)
  obtain ⟨f1, f2⟩ := bagwellStaigerNash_foc H h1 h2 hclear hG hGs hN
  have hGτ : LG (0, 1) < 0 := by linarith [mul_pos_of_neg_of_neg hGp hs1]
  have hGsτ : LGs (0, 1) < 0 := by linarith [mul_pos hGsp hs2]
  obtain ⟨T, T', hT0, hTc, hTd, hT'⟩ := equation_9_29_exists H h1 h2 h0
  refine ⟨T, T', hT0, hTd, hT', hTc, ?_⟩
  have d1 : HasDerivAt (fun s => G (P N, T s)) (LG (0, 1) * T') N.2 := by
    have h := twoCountry_partial_snd hG
    simp only at h
    rw [← hT0] at h
    exact h.comp N.2 hTd
  have d2 : HasDerivAt (fun s => Gs (P N, s)) (LGs (0, 1)) N.2 := twoCountry_partial_snd hGs
  have d3 : HasDerivAt (fun s => -T s) (-T') N.2 := hTd.fun_neg
  filter_upwards [bagwellStaiger_left_gain d1 (mul_neg_of_neg_of_pos hGτ hT'),
    bagwellStaiger_left_gain d2 hGsτ, bagwellStaiger_left_gain d3 (neg_lt_zero.2 hT'),
    self_mem_nhdsWithin] with s e1 e2 e3 e4
  simp only [hT0] at e1 e3
  exact ⟨by linarith, e4, e1, e2⟩

/-- Non-vacuity of the solved Bagwell–Staiger theorems: a tariff war with linear demand and supply,
`m(p) = 2 - p` and `x*(p*) = p*`, so `p^w = 2τ*/(τ τ* + 1)`. The home objective is consumer surplus
`(2 - p)²/2` plus tariff revenue, the foreign objective is export revenue at world prices
`p^w x*` less the cost `x*²/2`. The Nash equilibrium is `(τ, τ*) = (2, 3/2)`, with `G_p = -2` and
`G*_p = 2/3`; it is not efficient, and small reciprocal tariff cuts benefit both countries. -/
theorem bagwellStaiger_tariffWar_example :
    ∃ G Gs P : ℝ × ℝ → ℝ,
      (G = fun v => (2 - v.1 * v.2) ^ 2 / 2 + (v.2 - 1) * v.1 * (2 - v.1 * v.2)) ∧
      (Gs = fun v => v.1 * (v.1 / v.2) - (v.1 / v.2) ^ 2 / 2) ∧
      (P = fun x => 2 * x.2 / (x.1 * x.2 + 1)) ∧ bagwellStaigerNash G Gs P (2, 3 / 2) ∧
      ¬ bagwellStaigerEfficient (fun x => G (P x, x.1)) (fun x => Gs (P x, x.2)) (2, 3 / 2) ∧
      ∃ (T : ℝ → ℝ) (T' : ℝ), T (3 / 2) = 2 ∧ HasDerivAt T T' (3 / 2) ∧ 0 < T' ∧
        ∀ᶠ s in 𝓝[<] (3 / 2 : ℝ), T s < 2 ∧ G (3 / 4, 2) < G (3 / 4, T s) ∧
          Gs (3 / 4, 3 / 2) < Gs (3 / 4, s) := by
  set G : ℝ × ℝ → ℝ := fun v => (2 - v.1 * v.2) ^ 2 / 2 + (v.2 - 1) * v.1 * (2 - v.1 * v.2)
    with hGdef
  set Gs : ℝ × ℝ → ℝ := fun v => v.1 * (v.1 / v.2) - (v.1 / v.2) ^ 2 / 2 with hGsdef
  set P : ℝ × ℝ → ℝ := fun x => 2 * x.2 / (x.1 * x.2 + 1) with hPdef
  have hPN : P (2, 3 / 2) = 3 / 4 := by simp only [hPdef]; norm_num
  have hclear : ∀ᶠ x in 𝓝 ((2, 3 / 2) : ℝ × ℝ),
      twoCountryClears (fun p => 2 - p) (fun p => p) (Ioi 0) (Ioi 0) x (P x) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      continuousAt_snd.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2))] with x k1 k2
    exact twoCountryClears_linear k1 k2
  have dG : DifferentiableAt ℝ G (P (2, 3 / 2), 2) := by simp only [hGdef]; fun_prop
  have dGs : DifferentiableAt ℝ Gs (P (2, 3 / 2), 3 / 2) := by
    have h2 : ((P (2, 3 / 2), 3 / 2) : ℝ × ℝ).2 ≠ 0 := by norm_num
    have h : DifferentiableAt ℝ (fun v : ℝ × ℝ => v.1 / v.2) (P (2, 3 / 2), 3 / 2) := by
      simp only [div_eq_mul_inv]
      exact differentiableAt_fst.mul (differentiableAt_snd.fun_inv h2)
    have h' : DifferentiableAt ℝ (fun v : ℝ × ℝ => (v.1 / v.2) ^ 2) (P (2, 3 / 2), 3 / 2) := h.pow 2
    simp only [hGsdef, div_eq_mul_inv _ (2 : ℝ)]
    exact (differentiableAt_fst.fun_mul h).fun_sub (h'.mul_const _)
  have g1 : fderiv ℝ G (P (2, 3 / 2), 2) (1, 0) = -2 := by
    refine (twoCountry_partial_fst dG.hasFDerivAt).unique ?_
    rw [hPN]
    have a1 := ((hasDerivAt_id' (3 / 4 : ℝ)).mul_const 2).const_sub 2
    have a2 := (hasDerivAt_id' (3 / 4 : ℝ)).const_mul (2 - 1)
    exact (((a1.fun_pow 2).div_const 2).fun_add (a2.fun_mul a1)).congr_deriv (by norm_num)
  have g2 : fderiv ℝ Gs (P (2, 3 / 2), 3 / 2) (1, 0) = 2 / 3 := by
    refine (twoCountry_partial_fst dGs.hasFDerivAt).unique ?_
    rw [hPN]
    have a1 := (hasDerivAt_id' (3 / 4 : ℝ)).div_const (3 / 2)
    exact (((hasDerivAt_id' (3 / 4 : ℝ)).fun_mul a1).fun_sub
      ((a1.fun_pow 2).div_const 2)).congr_deriv (by norm_num)
  have hN : bagwellStaigerNash G Gs P (2, 3 / 2) := by
    constructor
    · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with s hs
      have hs : (0 : ℝ) < s := hs
      have hD : 0 < s * (3 / 2) + 1 := by positivity
      have e : G (P (s, 3 / 2), s) = (2 + 6 * (s - 1)) / (s * (3 / 2) + 1) ^ 2 := by
        simp only [hGdef, hPdef]
        field_simp
        ring
      have e0 : G (P (2, 3 / 2), 2) = 1 / 2 := by rw [hPN]; simp only [hGdef]; norm_num
      simp only [e, e0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - 2)]
    · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)] with s hs
      have hs : (0 : ℝ) < s := hs
      have hD : 0 < 2 * s + 1 := by positivity
      have e : Gs (P (2, s), s) = (4 * s - 2) / (2 * s + 1) ^ 2 := by
        simp only [hGsdef, hPdef]
        field_simp
        ring
      have e0 : Gs (P (2, 3 / 2), 3 / 2) = 1 / 4 := by rw [hPN]; simp only [hGsdef]; norm_num
      simp only [e, e0]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - 3 / 2)]
  refine ⟨G, Gs, P, rfl, rfl, rfl, hN, ?_, ?_⟩
  · exact bagwellStaiger_a_book_solved twoCountryMarket_linear (N := (2, 3 / 2)) (by norm_num)
      (by norm_num) hclear dG.hasFDerivAt dGs.hasFDerivAt hN (by rw [g1]; norm_num)
      (by rw [g2]; norm_num)
  · obtain ⟨T, T', k1, k2, k3, -, k4⟩ := bagwellStaiger_reciprocity_gains_solved
      twoCountryMarket_linear (N := (2, 3 / 2)) (by norm_num) (by norm_num) hclear
      dG.hasFDerivAt dGs.hasFDerivAt hN (by rw [g1]; norm_num) (by rw [g2]; norm_num)
    simp only [hPN] at k4
    exact ⟨T, T', k1, k2, k3, k4.mono fun s hs => ⟨hs.1, hs.2.2.1, hs.2.2.2⟩⟩

end Feenstra.PoliticalEconomy
