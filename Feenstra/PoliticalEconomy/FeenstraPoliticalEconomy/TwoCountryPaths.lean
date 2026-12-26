/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.ProblemsP2
import FeenstraTariffsDumping.MonotonePaths

/-!
# The world price as a differentiable function of the two tariffs (Feenstra, Ch. 9, pp. 315–319)

The modules `TwoCountry` and `ProblemsP2` take the world price `p^w(τ, τ*)` as differentiable. Here
that is proved from market clearing (9.21), `m(p^w τ) = x*(p^w/τ*)`, with `m' < 0 < x*'` on open
intervals of prices. Neither continuity nor differentiability of the price is assumed, and `m`, `x*`
need only be differentiable, not `C¹`.

* `TwoCountryMarket` (the primitives), `twoCountryClears` (equilibrium at given tariffs), instance
  `twoCountryMarket_linear` (`m(p) = 2 - p`, `x*(p*) = p*`), `twoCountryClears_linear`.
* `twoCountryClears_unique`; `twoCountryPrice_exists`: near one equilibrium the price
  `p^w(τ, τ*)` exists, is the only one, and has the total derivative `twoCountryPriceDeriv`, with
  the signs (9.22) (`twoCountryPriceDeriv_signs`).
* `twoCountryPrice_hasFDerivAt`: every market-clearing `p^w(τ, τ*)` is differentiable;
  `twoCountryPrice_hasDerivAt_curve`: also along any differentiable curve of tariffs.
* (9.22): `equation_9_22_tau_solved`, `equation_9_22_tauStar_solved`, `problem_9_4_solved`,
  `problem_9_4_exists`.
* (9.25), (9.26): `equation_9_25a_solved`, `equation_9_25b_solved`, `equation_9_26_cross_solved`.
* (9.29): `equation_9_29_solved` (the locus of constant `p^w` is a differentiable curve with
  positive slope), `equation_9_29_exists`, instance `equation_9_29_exists_example`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Primitives of the two-country model (Feenstra, p. 315): on an open interval `Q` of positive
home prices import demand `m` has derivative `m' < 0`; on an open interval `E` of positive foreign
prices export supply `x*` has derivative `x*' > 0`. -/
structure TwoCountryMarket (m m' xs xs' : ℝ → ℝ) (Q E : Set ℝ) : Prop where
  isOpen_home : IsOpen Q
  convex_home : Convex ℝ Q
  home_pos : ∀ q ∈ Q, 0 < q
  isOpen_foreign : IsOpen E
  convex_foreign : Convex ℝ E
  imports : ∀ q ∈ Q, HasDerivAt m (m' q) q
  imports_neg : ∀ q ∈ Q, m' q < 0
  exports : ∀ q ∈ E, HasDerivAt xs (xs' q) q
  exports_pos : ∀ q ∈ E, 0 < xs' q

/-- Feenstra, (9.21), p. 315: the world price `q` clears the market at the tariff pair
`x = (τ, τ*)`: `m(q τ) = x*(q/τ*)`, with the home price `q τ` in `Q` and the foreign price `q/τ*`
in `E`. -/
def twoCountryClears (m xs : ℝ → ℝ) (Q E : Set ℝ) (x : ℝ × ℝ) (q : ℝ) : Prop :=
  q * x.1 ∈ Q ∧ q / x.2 ∈ E ∧ m (q * x.1) = xs (q / x.2)

variable {m m' xs xs' : ℝ → ℝ} {Q E : Set ℝ}

/-- A market-clearing world price is positive (home tariff factor `τ > 0`). -/
theorem twoCountryClears_pos (H : TwoCountryMarket m m' xs xs' Q E) {x : ℝ × ℝ} {q : ℝ}
    (h1 : 0 < x.1) (h : twoCountryClears m xs Q E x q) : 0 < q :=
  (pos_iff_pos_of_mul_pos (H.home_pos _ h.1)).2 h1

/-- Excess demand is strictly decreasing in the world price, on prices in the domain. -/
theorem twoCountryMarket_excess_lt (H : TwoCountryMarket m m' xs xs' Q E) {x : ℝ × ℝ} {p q : ℝ}
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hpQ : p * x.1 ∈ Q) (hpE : p / x.2 ∈ E) (hqQ : q * x.1 ∈ Q)
    (hqE : q / x.2 ∈ E) (hpq : p < q) :
    m (q * x.1) - xs (q / x.2) < m (p * x.1) - xs (p / x.2) := by
  have hm := TariffsDumping.strictAntiOn_of_hasDerivAt_neg H.convex_home H.imports H.imports_neg
    hpQ hqQ (mul_lt_mul_of_pos_right hpq h1)
  have hx := TariffsDumping.strictMonoOn_of_hasDerivAt_pos H.convex_foreign H.exports H.exports_pos
    hpE hqE (div_lt_div_of_pos_right hpq h2)
  linarith

/-- Feenstra, (9.21), p. 315: at given tariffs at most one world price clears the market. -/
theorem twoCountryClears_unique (H : TwoCountryMarket m m' xs xs' Q E) {x : ℝ × ℝ} {p q : ℝ}
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hp : twoCountryClears m xs Q E x p)
    (hq : twoCountryClears m xs Q E x q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · have := twoCountryMarket_excess_lt H h1 h2 hp.1 hp.2.1 hq.1 hq.2.1 h
    linarith [hp.2.2, hq.2.2]
  · exact h
  · have := twoCountryMarket_excess_lt H h1 h2 hq.1 hq.2.1 hp.1 hp.2.1 h
    linarith [hp.2.2, hq.2.2]

/-- The total derivative of the world price in `(τ, τ*)` given by implicit differentiation of
(9.21) at the price `q`, with `m' = μ` and `x*' = ξ`:
`dp^w = -μ q/(μ τ - ξ/τ*) dτ - ξ q/(τ* (μ τ τ* - ξ)) dτ*`. -/
noncomputable def twoCountryPriceDeriv (μ ξ : ℝ) (x : ℝ × ℝ) (q : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-μ * q / (μ * x.1 - ξ / x.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-ξ * q / (x.2 * (μ * x.1 * x.2 - ξ))) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The partial derivatives in `twoCountryPriceDeriv`. -/
theorem twoCountryPriceDeriv_partials (μ ξ : ℝ) (x : ℝ × ℝ) (q : ℝ) :
    twoCountryPriceDeriv μ ξ x q (1, 0) = -μ * q / (μ * x.1 - ξ / x.2) ∧
      twoCountryPriceDeriv μ ξ x q (0, 1) = -ξ * q / (x.2 * (μ * x.1 * x.2 - ξ)) := by
  constructor <;> simp [twoCountryPriceDeriv]

/-- Feenstra, (9.22), p. 315: the signs `∂p^w/∂τ < 0 < ∂p^w/∂τ*`. -/
theorem twoCountryPriceDeriv_signs {μ ξ : ℝ} {x : ℝ × ℝ} {q : ℝ} (hμ : μ < 0) (hξ : 0 < ξ)
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hq : 0 < q) :
    twoCountryPriceDeriv μ ξ x q (1, 0) < 0 ∧ 0 < twoCountryPriceDeriv μ ξ x q (0, 1) := by
  rw [(twoCountryPriceDeriv_partials μ ξ x q).1, (twoCountryPriceDeriv_partials μ ξ x q).2]
  have h3 : μ * x.1 < 0 := mul_neg_of_neg_of_pos hμ h1
  refine ⟨div_neg_of_pos_of_neg (by nlinarith) (by linarith [div_pos hξ h2]), ?_⟩
  exact div_pos_of_neg_of_neg (by nlinarith)
    (mul_neg_of_pos_of_neg h2 (by linarith [mul_neg_of_neg_of_pos h3 h2]))

/-- Near an equilibrium `(N, p₀)` there is, for tariffs close to `N`, a clearing price within any
given distance of `p₀` (intermediate value theorem). -/
theorem twoCountryPrice_near (H : TwoCountryMarket m m' xs xs' Q E) {N : ℝ × ℝ} {p₀ ε : ℝ}
    (h1 : 0 < N.1) (h2 : 0 < N.2) (h0 : twoCountryClears m xs Q E N p₀) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 N, ∃ q ∈ Ioo (p₀ - ε) (p₀ + ε), twoCountryClears m xs Q E x q := by
  have hdom : ∀ᶠ q in 𝓝 p₀, (q * N.1 ∈ Q ∧ q / N.2 ∈ E) ∧ q ∈ Ioo (p₀ - ε) (p₀ + ε) :=
    (((continuousAt_id.mul continuousAt_const).eventually (H.isOpen_home.mem_nhds h0.1)).and
      ((continuousAt_id.div_const N.2).eventually (H.isOpen_foreign.mem_nhds h0.2.1))).and
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨l, ⟨⟨hlQ, hlE⟩, hlε⟩, hl⟩ :=
    ((hdom.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio p₀))).exists
  obtain ⟨u, ⟨⟨huQ, huE⟩, huε⟩, hu⟩ :=
    ((hdom.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi p₀))).exists
  have hl : l < p₀ := hl
  have hu : p₀ < u := hu
  have hcQ : ∀ q : ℝ, ContinuousAt (fun x : ℝ × ℝ => q * x.1) N := fun q =>
    continuousAt_const.mul continuousAt_fst
  have hcE : ∀ q : ℝ, ContinuousAt (fun x : ℝ × ℝ => q / x.2) N := fun q =>
    continuousAt_const.div continuousAt_snd h2.ne'
  have hcF : ∀ q : ℝ, q * N.1 ∈ Q → q / N.2 ∈ E →
      ContinuousAt (fun x : ℝ × ℝ => m (q * x.1) - xs (q / x.2)) N := fun q ha hb =>
    (ContinuousAt.comp (f := fun x : ℝ × ℝ => q * x.1) (H.imports _ ha).continuousAt (hcQ q)).sub
      (ContinuousAt.comp (f := fun x : ℝ × ℝ => q / x.2) (H.exports _ hb).continuousAt (hcE q))
  have hFl : 0 < m (l * N.1) - xs (l / N.2) := by
    have := twoCountryMarket_excess_lt H h1 h2 hlQ hlE h0.1 h0.2.1 hl
    linarith [h0.2.2]
  have hFu : m (u * N.1) - xs (u / N.2) < 0 := by
    have := twoCountryMarket_excess_lt H h1 h2 h0.1 h0.2.1 huQ huE hu
    linarith [h0.2.2]
  filter_upwards [(hcQ l).eventually (H.isOpen_home.mem_nhds hlQ),
    (hcQ u).eventually (H.isOpen_home.mem_nhds huQ),
    (hcE l).eventually (H.isOpen_foreign.mem_nhds hlE),
    (hcE u).eventually (H.isOpen_foreign.mem_nhds huE),
    (hcF l hlQ hlE).eventually (Ioi_mem_nhds hFl), (hcF u huQ huE).eventually (Iio_mem_nhds hFu),
    continuousAt_fst.eventually (Ioi_mem_nhds h1), continuousAt_snd.eventually (Ioi_mem_nhds h2)]
    with x k1 k2 k3 k4 k5 k6 k7 k8
  have hx1 : (0 : ℝ) < x.1 := k7
  have hx2 : (0 : ℝ) < x.2 := k8
  have hQ : ∀ q ∈ Icc l u, q * x.1 ∈ Q := fun q hq => H.convex_home.ordConnected.out k1 k2
    ⟨mul_le_mul_of_nonneg_right hq.1 hx1.le, mul_le_mul_of_nonneg_right hq.2 hx1.le⟩
  have hE : ∀ q ∈ Icc l u, q / x.2 ∈ E := fun q hq => H.convex_foreign.ordConnected.out k3 k4
    ⟨div_le_div_of_nonneg_right hq.1 hx2.le, div_le_div_of_nonneg_right hq.2 hx2.le⟩
  have hc : ContinuousOn (fun q => m (q * x.1) - xs (q / x.2)) (Icc l u) := fun q hq =>
    ((ContinuousAt.comp (f := fun q => q * x.1) (H.imports _ (hQ q hq)).continuousAt
      (continuousAt_id.mul continuousAt_const)).sub
      (ContinuousAt.comp (f := fun q => q / x.2) (H.exports _ (hE q hq)).continuousAt
        (continuousAt_id.div_const x.2))).continuousWithinAt
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' (hl.trans hu).le hc
    ⟨le_of_lt k6, le_of_lt k5⟩
  exact ⟨q, ⟨hlε.1.trans_le hq.1, hq.2.trans_lt huε.2⟩, hQ q hq, hE q hq, sub_eq_zero.1 hq0⟩

/-- Every market-clearing price function is continuous. -/
theorem twoCountryPrice_continuousAt (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ × ℝ → ℝ}
    {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) : ContinuousAt P N := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [twoCountryPrice_near H h1 h2 hclear.self_of_nhds hε, hclear,
    continuousAt_fst.eventually (Ioi_mem_nhds h1), continuousAt_snd.eventually (Ioi_mem_nhds h2)]
    with x ⟨q, hq, hqc⟩ hx k1 k2
  rw [twoCountryClears_unique H k1 k2 hx hqc, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- Feenstra, (9.21)–(9.22), p. 315: every market-clearing world price `p^w(τ, τ*)` is
differentiable in the two tariffs jointly, with the derivative `twoCountryPriceDeriv`. Hypotheses:
the primitives, positive tariff factors, and market clearing near `N`. -/
theorem twoCountryPrice_hasFDerivAt (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ × ℝ → ℝ}
    {N : ℝ × ℝ} (h1 : 0 < N.1) (h2 : 0 < N.2)
    (hclear : ∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) :
    HasFDerivAt P (twoCountryPriceDeriv (m' (P N * N.1)) (xs' (P N / N.2)) N (P N)) N := by
  obtain ⟨hQ0, hE0, -⟩ := hclear.self_of_nhds
  set μ := m' (P N * N.1) with hμ
  set ξ := xs' (P N / N.2) with hξ
  have hμ0 : μ < 0 := H.imports_neg _ hQ0
  have hξ0 : 0 < ξ := H.exports_pos _ hE0
  have hq : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => v.2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    (N, P N) := hasFDerivAt_snd
  have hτ : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => v.1.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (N, P N) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have hτs : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => v.1.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (N, P N) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have hinv := (hasDerivAt_inv h2.ne').comp_hasFDerivAt (N, P N) hτs
  have hA := (H.imports _ hQ0).comp_hasFDerivAt (N, P N) (hq.mul hτ)
  have hB := (show HasDerivAt xs ξ (P N * (N.2)⁻¹) from H.exports _ hE0).comp_hasFDerivAt (N, P N)
    (hq.mul hinv)
  have hF := hA.sub hB
  have hD : μ * N.1 - ξ / N.2 < 0 := by
    linarith [mul_neg_of_neg_of_pos hμ0 h1, div_pos hξ0 h2]
  have hD' : μ * N.1 * N.2 - ξ ≠ 0 := by
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ0 h1) h2
    exact (by linarith : μ * N.1 * N.2 - ξ < 0).ne
  have h := TwoSectorModels.scalarPath_hasFDerivAt (p := P) (t₀ := N) hF ?_
    (twoCountryPrice_continuousAt H h1 h2 hclear) (hclear.mono fun x hx => ?_)
  · refine h.congr_fderiv ?_
    ext
    · simp [twoCountryPriceDeriv, ← hμ]
      field_simp
    · simp [twoCountryPriceDeriv, ← hμ]
      field_simp
  · simp only [smul_add, neg_smul, smul_neg, Function.comp_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero, smul_eq_mul,
      mul_zero, ContinuousLinearMap.coe_snd', mul_one, zero_add, neg_apply, Prod.snd_zero, neg_zero,
      ne_eq, ← hμ]
    rw [← div_eq_mul_inv]
    linarith
  · simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply]
    rw [sub_eq_zero, ← div_eq_mul_inv]
    exact hx.2.2

/-- Feenstra, (9.21)–(9.22), p. 315, existence form: from one equilibrium `p₀` at the tariffs `N`,
the world price is, near `N`, a function `p^w(τ, τ*)` of the tariffs. It clears the market, is the
only clearing price, and is differentiable at `N` with `∂p^w/∂τ < 0 < ∂p^w/∂τ*`. -/
theorem twoCountryPrice_exists (H : TwoCountryMarket m m' xs xs' Q E) {N : ℝ × ℝ} {p₀ : ℝ}
    (h1 : 0 < N.1) (h2 : 0 < N.2) (h0 : twoCountryClears m xs Q E N p₀) :
    ∃ P : ℝ × ℝ → ℝ, P N = p₀ ∧ (∀ᶠ x in 𝓝 N, twoCountryClears m xs Q E x (P x)) ∧
      (∀ᶠ x in 𝓝 N, ∀ q, twoCountryClears m xs Q E x q → q = P x) ∧
      HasFDerivAt P (twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀) N ∧
      twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (1, 0) < 0 ∧
      0 < twoCountryPriceDeriv (m' (p₀ * N.1)) (xs' (p₀ / N.2)) N p₀ (0, 1) := by
  have hex : ∀ᶠ x in 𝓝 N, ∃ q, twoCountryClears m xs Q E x q :=
    (twoCountryPrice_near H h1 h2 h0 one_pos).mono fun x ⟨q, _, hq⟩ => ⟨q, hq⟩
  obtain ⟨P, hP⟩ := hex.choice
  have hPN : P N = p₀ := twoCountryClears_unique H h1 h2 hP.self_of_nhds h0
  have hd := twoCountryPrice_hasFDerivAt H h1 h2 hP
  rw [hPN] at hd
  refine ⟨P, hPN, hP, ?_, hd, twoCountryPriceDeriv_signs (H.imports_neg _ h0.1)
    (H.exports_pos _ h0.2.1) h1 h2 (twoCountryClears_pos H h1 h0)⟩
  filter_upwards [hP, continuousAt_fst.eventually (Ioi_mem_nhds h1),
    continuousAt_snd.eventually (Ioi_mem_nhds h2)] with x hx k1 k2 q hq
  exact twoCountryClears_unique H k1 k2 hq hx

/-- The world price along a differentiable curve `c(s)` of tariff pairs: any market-clearing price
path is differentiable, with the derivative given by the chain rule. -/
theorem twoCountryPrice_hasDerivAt_curve (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ → ℝ}
    {c : ℝ → ℝ × ℝ} {s₀ : ℝ} {c' : ℝ × ℝ} (h1 : 0 < (c s₀).1) (h2 : 0 < (c s₀).2)
    (hc : HasDerivAt c c' s₀) (hclear : ∀ᶠ s in 𝓝 s₀, twoCountryClears m xs Q E (c s) (P s)) :
    HasDerivAt P (twoCountryPriceDeriv (m' (P s₀ * (c s₀).1)) (xs' (P s₀ / (c s₀).2)) (c s₀)
      (P s₀) c') s₀ := by
  obtain ⟨R, -, -, huniq, hd, -, -⟩ := twoCountryPrice_exists H h1 h2 hclear.self_of_nhds
  refine (hd.comp_hasDerivAt (x := s₀) hc).congr_of_eventuallyEq ?_
  filter_upwards [hclear, hc.continuousAt.eventually huniq] with s hs hu using hu _ hs

/-- Feenstra, (9.22), p. 315 (Problem 9.4), world price solved from (9.21): let `P(s) = p^w(s, τ*)`
clear the market near `τ`. Then `P` is differentiable, `∂p^w/∂τ = -m' p^w/(m' τ - x*'/τ*) < 0`,
and the domestic price rises, `∂p/∂τ = p^w + τ ∂p^w/∂τ > 0`. -/
theorem equation_9_22_tau_solved (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ → ℝ} {τ τs : ℝ}
    (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τ, twoCountryClears m xs Q E (s, τs) (P s)) :
    ∃ a : ℝ, HasDerivAt P a τ ∧ HasDerivAt (fun s => P s * s) (P τ + τ * a) τ ∧
      a = -m' (P τ * τ) * P τ / (m' (P τ * τ) * τ - xs' (P τ / τs) / τs) ∧ a < 0 ∧
      0 < P τ + τ * a := by
  have h := twoCountryPrice_hasDerivAt_curve H (c := fun s => (s, τs)) (c' := (1, 0)) hτ hτs
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ τs)) hclear
  obtain ⟨hQ0, hE0, -⟩ := hclear.self_of_nhds
  refine ⟨_, h, ((h.fun_mul (hasDerivAt_id' τ)).congr_deriv (by ring)), ?_⟩
  exact equation_9_22_tau (hclear.mono fun s hs => hs.2.2) h (H.imports _ hQ0) (H.exports _ hE0)
    (H.imports_neg _ hQ0) (H.exports_pos _ hE0)
    (twoCountryClears_pos H hτ hclear.self_of_nhds) hτ hτs

/-- Feenstra, (9.22), p. 315 (Problem 9.4), world price solved from (9.21): let `P(s) = p^w(τ, s)`
clear the market near `τ*`. Then `P` is differentiable,
`∂p^w/∂τ* = -x*' p^w/(τ* (m' τ τ* - x*')) > 0`, and the foreign price `p* = p^w/τ*` falls. -/
theorem equation_9_22_tauStar_solved (H : TwoCountryMarket m m' xs xs' Q E) {P : ℝ → ℝ}
    {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (τ, s) (P s)) :
    ∃ b : ℝ, HasDerivAt P b τs ∧
      HasDerivAt (fun s => P s / s) ((b * τs - P τs * 1) / τs ^ 2) τs ∧
      b = -xs' (P τs / τs) * P τs / (τs * (m' (P τs * τ) * τ * τs - xs' (P τs / τs))) ∧ 0 < b ∧
      (b * τs - P τs * 1) / τs ^ 2 < 0 := by
  have h := twoCountryPrice_hasDerivAt_curve H (c := fun s => (τ, s)) (c' := (0, 1)) hτ hτs
    ((hasDerivAt_const τs τ).prodMk (hasDerivAt_id' τs)) hclear
  obtain ⟨hQ0, hE0, -⟩ := hclear.self_of_nhds
  refine ⟨_, h, h.fun_div (hasDerivAt_id' τs) hτs.ne', ?_⟩
  exact equation_9_22_tauStar (hclear.mono fun s hs => hs.2.2) h (H.imports _ hQ0)
    (H.exports _ hE0) (H.imports_neg _ hQ0) (H.exports_pos _ hE0)
    (twoCountryClears_pos H hτ hclear.self_of_nhds) hτ hτs

/-- Feenstra, Problem 9.4, p. 336, world price solved from (9.21): if `p^w(τ, τ*)` clears the market
near the tariff pair `(τ, τ*)`, its partial derivatives exist and satisfy the four inequalities
(9.22), as do those of `p = p^w τ` and `p* = p^w/τ*`. -/
theorem problem_9_4_solved (H : TwoCountryMarket m m' xs xs' Q E) {pw : ℝ → ℝ → ℝ} {τ τs : ℝ}
    (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ x : ℝ × ℝ in 𝓝 (τ, τs), twoCountryClears m xs Q E x (pw x.1 x.2)) :
    ∃ a b : ℝ, HasDerivAt (fun s => pw s τs) a τ ∧ HasDerivAt (fun s => pw τ s) b τs ∧
      HasDerivAt (fun s => pw s τs * s) (pw τ τs + τ * a) τ ∧
      HasDerivAt (fun s => pw τ s / s) ((b * τs - pw τ τs * 1) / τs ^ 2) τs ∧
      a < 0 ∧ 0 < pw τ τs + τ * a ∧ 0 < b ∧ (b * τs - pw τ τs * 1) / τs ^ 2 < 0 := by
  have c1 : ContinuousAt (fun s : ℝ => (s, τs)) τ := continuousAt_id.prodMk continuousAt_const
  have c2 : ContinuousAt (fun s : ℝ => (τ, s)) τs := continuousAt_const.prodMk continuousAt_id
  obtain ⟨a, ha, ha', -, ha1, ha2⟩ :=
    equation_9_22_tau_solved H (P := fun s => pw s τs) hτ hτs (c1.eventually hclear)
  obtain ⟨b, hb, hb', -, hb1, hb2⟩ :=
    equation_9_22_tauStar_solved H (P := fun s => pw τ s) hτ hτs (c2.eventually hclear)
  exact ⟨a, b, ha, hb, ha', hb', ha1, ha2, hb1, hb2⟩

/-- Feenstra, Problem 9.4, p. 336, existence form: from one equilibrium `p₀` at `(τ, τ*)`, a
market-clearing `p^w(τ, τ*)` exists nearby and satisfies the inequalities (9.22). -/
theorem problem_9_4_exists (H : TwoCountryMarket m m' xs xs' Q E) {τ τs p₀ : ℝ}
    (hτ : 0 < τ) (hτs : 0 < τs) (h0 : twoCountryClears m xs Q E (τ, τs) p₀) :
    ∃ (pw : ℝ → ℝ → ℝ) (a b : ℝ), pw τ τs = p₀ ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 (τ, τs), twoCountryClears m xs Q E x (pw x.1 x.2)) ∧
      HasDerivAt (fun s => pw s τs) a τ ∧ HasDerivAt (fun s => pw τ s) b τs ∧
      a < 0 ∧ 0 < p₀ + τ * a ∧ 0 < b ∧ (b * τs - p₀ * 1) / τs ^ 2 < 0 := by
  obtain ⟨P, hP0, hP, -⟩ := twoCountryPrice_exists H (N := (τ, τs)) hτ hτs h0
  obtain ⟨a, b, ha, hb, -, -, h⟩ :=
    problem_9_4_solved H (pw := fun x y => P (x, y)) hτ hτs hP
  simp only [hP0] at h
  exact ⟨fun x y => P (x, y), a, b, hP0, hP, ha, hb, h⟩

/-- Feenstra, (9.25a) and (9.26a), pp. 316–317, world price solved from (9.21): along the
market-clearing `P(s) = p^w(s, τ*)`, the reduced form `G[p^w(τ, τ*), τ]` has derivative
`G_p ∂p^w/∂τ + G_τ`, where `∂p^w/∂τ < 0` exists. -/
theorem equation_9_25a_solved (H : TwoCountryMarket m m' xs xs' Q E) {G : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τ, twoCountryClears m xs Q E (s, τs) (P s))
    (hG : HasFDerivAt G L (P τ, τ)) :
    ∃ a : ℝ, HasDerivAt P a τ ∧ a < 0 ∧
      HasDerivAt (fun s => G (P s, s)) (L (1, 0) * a + L (0, 1)) τ := by
  obtain ⟨a, ha, -, -, ha0, -⟩ := equation_9_22_tau_solved H hτ hτs hclear
  exact ⟨a, ha, ha0, equation_9_25a hG ha⟩

/-- Feenstra, (9.25b) and (9.26b), p. 317, world price solved from (9.21): along the
market-clearing `P(s) = p^w(τ, s)`, the foreign reduced form has derivative
`G*_p ∂p^w/∂τ* + G*_τ*`, where `∂p^w/∂τ* > 0` exists. -/
theorem equation_9_25b_solved (H : TwoCountryMarket m m' xs xs' Q E) {Gs : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (τ, s) (P s))
    (hG : HasFDerivAt Gs L (P τs, τs)) :
    ∃ b : ℝ, HasDerivAt P b τs ∧ 0 < b ∧
      HasDerivAt (fun s => Gs (P s, s)) (L (1, 0) * b + L (0, 1)) τs := by
  obtain ⟨b, hb, -, -, hb0, -⟩ := equation_9_22_tauStar_solved H hτ hτs hclear
  exact ⟨b, hb, hb0, equation_9_25b hG hb⟩

/-- Feenstra, (9.26) and (9.27), pp. 317–318, world price solved from (9.21): the foreign tariff
moves the home objective only through the world price, `G̃_τ* = G_p ∂p^w/∂τ*` with
`∂p^w/∂τ* > 0`, so a foreign tariff hurts home when `G_p < 0`. -/
theorem equation_9_26_cross_solved (H : TwoCountryMarket m m' xs xs' Q E) {G : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ τs : ℝ} (hτ : 0 < τ) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (τ, s) (P s))
    (hG : HasFDerivAt G L (P τs, τ)) :
    ∃ b : ℝ, HasDerivAt P b τs ∧ 0 < b ∧ HasDerivAt (fun s => G (P s, τ)) (L (1, 0) * b) τs ∧
      (L (1, 0) < 0 → L (1, 0) * b < 0) := by
  obtain ⟨b, hb, -, -, hb0, -⟩ := equation_9_22_tauStar_solved H hτ hτs hclear
  exact ⟨b, hb, hb0, equation_9_26_cross hG hb, fun h => mul_neg_of_neg_of_pos h hb0⟩

/-- Feenstra, (9.29), p. 319, solved: let the world price stay at `π` along the tariff pairs
`(T(s), s)`, that is, `π` clears the market at each of them for `s` near `τ*`. Then the locus `T` is
differentiable with slope `dτ/dτ* = -(∂p^w/∂τ*)/(∂p^w/∂τ) > 0`. The locus is not assumed
differentiable or continuous. -/
theorem equation_9_29_solved (H : TwoCountryMarket m m' xs xs' Q E) {T : ℝ → ℝ} {π τs : ℝ}
    (hT : 0 < T τs) (hτs : 0 < τs)
    (hclear : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (T s, s) π) :
    HasDerivAt T (-(twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (0, 1) /
        twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (1, 0))) τs ∧
      0 < -(twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (0, 1) /
        twoCountryPriceDeriv (m' (π * T τs)) (xs' (π / τs)) (T τs, τs) π (1, 0)) := by
  have h0 := hclear.self_of_nhds
  have hπ : 0 < π := twoCountryClears_pos H hT h0
  have hμ := H.imports_neg _ h0.1
  have hξ := H.exports_pos _ h0.2.1
  obtain ⟨hs1, hs2⟩ := twoCountryPriceDeriv_signs (x := (T τs, τs)) hμ hξ hT hτs hπ
  refine ⟨?_, neg_pos.2 (div_neg_of_pos_of_neg hs2 hs1)⟩
  have hdiv : HasDerivAt (fun s : ℝ => π / s) (-π / τs ^ 2) τs :=
    ((hasDerivAt_const τs π).fun_div (hasDerivAt_id' τs) hτs.ne').congr_deriv (by ring)
  have hz : HasDerivAt (fun s => π * T s) (xs' (π / τs) * (-π / τs ^ 2) / m' (π * T τs)) τs :=
    TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (x := fun s => π * T s)
      (s := fun s => xs (π / s)) (H.isOpen_home.mem_nhds h0.1)
      (TariffsDumping.strictAntiOn_of_hasDerivAt_neg H.convex_home H.imports H.imports_neg)
      (hclear.mono fun s hs => hs.1) (hclear.mono fun s hs => hs.2.2) (H.imports _ h0.1)
      ((H.exports _ h0.2.1).comp τs hdiv) hμ.ne
  have hT' := hz.const_mul π⁻¹
  simp only [inv_mul_cancel_left₀ hπ.ne'] at hT'
  refine hT'.congr_deriv ?_
  rw [(twoCountryPriceDeriv_partials _ _ _ _).1, (twoCountryPriceDeriv_partials _ _ _ _).2]
  set μ := m' (π * T τs)
  set ξ := xs' (π / τs)
  have hD : μ * T τs * τs - ξ ≠ 0 := by
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ hT) hτs
    exact (by linarith : μ * T τs * τs - ξ < 0).ne
  have hμ' := hμ.ne
  have e : μ * T τs - ξ / τs = (μ * T τs * τs - ξ) / τs := by field_simp
  have hD' : τs * μ * T τs - ξ ≠ 0 := by
    have e' : τs * μ * T τs - ξ = μ * T τs * τs - ξ := by ring
    rwa [e']
  simp only [e]
  field_simp

/-- Feenstra, (9.29), p. 319, existence form: through every equilibrium `(τ₀, τ*₀, π)` there passes
a locus `τ = T(τ*)` of tariffs that keep the world price at `π`, with a positive slope. -/
theorem equation_9_29_exists (H : TwoCountryMarket m m' xs xs' Q E) {τ₀ τs π : ℝ}
    (hτ : 0 < τ₀) (hτs : 0 < τs) (h0 : twoCountryClears m xs Q E (τ₀, τs) π) :
    ∃ (T : ℝ → ℝ) (T' : ℝ), T τs = τ₀ ∧
      (∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (T s, s) π) ∧ HasDerivAt T T' τs ∧ 0 < T' := by
  have hπ : 0 < π := twoCountryClears_pos H hτ h0
  have hdiv : HasDerivAt (fun s : ℝ => π / s) (-π / τs ^ 2) τs :=
    ((hasDerivAt_const τs π).fun_div (hasDerivAt_id' τs) hτs.ne').congr_deriv (by ring)
  obtain ⟨z, hz0, hz, -, -⟩ := TariffsDumping.separableAntitonePath_exists
    (s := fun s => xs (π / s)) H.isOpen_home
    (TariffsDumping.strictAntiOn_of_hasDerivAt_neg H.convex_home H.imports H.imports_neg)
    (fun q hq => (H.imports q hq).continuousAt.continuousWithinAt) h0.1 h0.2.2
    (H.imports _ h0.1) (H.imports_neg _ h0.1).ne ((H.exports _ h0.2.1).comp τs hdiv)
  have hT0 : z τs / π = τ₀ := by rw [hz0]; field_simp
  have hc : ∀ᶠ s in 𝓝 τs, twoCountryClears m xs Q E (z s / π, s) π := by
    filter_upwards [hz, hdiv.continuousAt.eventually (H.isOpen_foreign.mem_nhds h0.2.1)]
      with s hs hE
    have e : π * (z s / π) = z s := by field_simp
    exact ⟨by simpa only [e] using hs.1, hE, by simpa only [e] using hs.2⟩
  obtain ⟨h1, h2⟩ := equation_9_29_solved H (T := fun s => z s / π) (by simpa only [hT0]) hτs hc
  exact ⟨fun s => z s / π, _, hT0, hc, h1, h2⟩

/-- An instance of `TwoCountryMarket`: `m(p) = 2 - p` and `x*(p*) = p*` on all positive prices. -/
theorem twoCountryMarket_linear :
    TwoCountryMarket (fun p => 2 - p) (fun _ => -1) (fun p => p) (fun _ => 1) (Ioi 0) (Ioi 0) where
  isOpen_home := isOpen_Ioi
  convex_home := convex_Ioi 0
  home_pos := fun _ hq => hq
  isOpen_foreign := isOpen_Ioi
  convex_foreign := convex_Ioi 0
  imports := fun q _ => (hasDerivAt_id' q).const_sub 2
  imports_neg := fun _ _ => by norm_num
  exports := fun q _ => hasDerivAt_id' q
  exports_pos := fun _ _ => one_pos

/-- In the linear economy `p^w(τ, τ*) = 2τ*/(τ τ* + 1)` clears the market at all positive
tariffs. -/
theorem twoCountryClears_linear {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    twoCountryClears (fun p => 2 - p) (fun p => p) (Ioi 0) (Ioi 0) x
      (2 * x.2 / (x.1 * x.2 + 1)) := by
  have hD : 0 < x.1 * x.2 + 1 := by positivity
  have hP : 0 < 2 * x.2 / (x.1 * x.2 + 1) := by positivity
  refine ⟨mul_pos hP h1, div_pos hP h2, ?_⟩
  simp only
  field_simp
  ring

/-- Non-vacuity of the solved theorems: in the linear economy at free trade (`τ = τ* = 1`,
`p^w = 1`) there are a differentiable world price near `(1, 1)` with the signs (9.22), and a
differentiable locus of tariffs with the world price fixed at 1, with positive slope. -/
theorem equation_9_29_exists_example :
    (∃ (pw : ℝ → ℝ → ℝ) (a b : ℝ), pw 1 1 = 1 ∧ HasDerivAt (fun s => pw s 1) a 1 ∧
      HasDerivAt (fun s => pw 1 s) b 1 ∧ a < 0 ∧ 0 < b) ∧
    ∃ (T : ℝ → ℝ) (T' : ℝ), T 1 = 1 ∧ (∀ᶠ s in 𝓝 (1 : ℝ),
      twoCountryClears (fun p => 2 - p) (fun p => p) (Ioi 0) (Ioi 0) (T s, s) 1) ∧
      HasDerivAt T T' 1 ∧ 0 < T' := by
  have h0 := twoCountryClears_linear (x := (1, 1)) one_pos one_pos
  norm_num at h0
  obtain ⟨pw, a, b, h1, -, h2, h3, h4, -, h5, -⟩ :=
    problem_9_4_exists twoCountryMarket_linear one_pos one_pos h0
  exact ⟨⟨pw, a, b, h1, h2, h3, h4, h5⟩,
    equation_9_29_exists twoCountryMarket_linear one_pos one_pos h0⟩

end Feenstra.PoliticalEconomy
