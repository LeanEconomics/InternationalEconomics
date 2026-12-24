/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.LargeCountry
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The two-country model (Feenstra, Ch. 9, pp. 315–317)

Home imports `m(p)` of the non-numeraire good, foreign exports `x*(p*)`; home applies the ad
valorem tariff `τ` (one plus the rate) so `p = p^w τ`, foreign applies `τ*` on the numeraire so its
relative price of the export good is `p* = p^w/τ*`.

* `twoCountryExcessDemand` (9.21): `m(p^w τ) - x*(p^w/τ*)`; `twoCountry_excessDemand_strictAntiOn`,
  `equation_9_21_unique` (at most one market-clearing world price when `m` falls and `x*` rises)
  and `equation_9_21_exists` (one exists by the intermediate value theorem when excess demand
  changes sign).
* `equation_9_22_tau`: differentiating market clearing in `τ`,
  `∂p^w/∂τ = -m' p^w / (m' τ - x*'/τ*) < 0 < ∂p/∂τ = p^w + τ ∂p^w/∂τ`.
* `equation_9_22_tauStar`: in `τ*`, `∂p^w/∂τ* > 0 > ∂p*/∂τ* = (τ* ∂p^w/∂τ* - p^w)/τ*²`.
* `twoCountry_example_tau`, `twoCountry_example_tauStar`: `m(p) = 2 - p`, `x*(p*) = p*`,
  `p^w = 2τ*/(ττ* + 1)` clears the market and meets every hypothesis.
* `twoCountryTariffRevenue`, `equation_9_23_revenue`: tariff revenue `(τ - 1) p^w m =
  (p - p^w) m`; `twoCountryObjective` (9.23) `G(p^w, τ) = V(p^w τ, I(p^w, τ))`.
* `twoCountry_partial_fst`, `twoCountry_partial_snd`: the partial derivatives of a function on
  `ℝ × ℝ` with Fréchet derivative `L` are `L (1, 0)` and `L (0, 1)`.
* `equation_9_25a`, `equation_9_25b`, `equation_9_26_cross`: chain rule for the reduced forms
  (9.26): `d/dτ G[p^w(τ, τ*), τ] = G_p ∂p^w/∂τ + G_τ`, the foreign analogue, and the cross
  partials `G̃_τ* = G_p ∂p^w/∂τ*`, `G̃*_τ = G*_p ∂p^w/∂τ`.
* `equation_9_29`: along a curve of tariffs keeping `p^w` constant,
  `dτ = -(∂p^w/∂τ*)/(∂p^w/∂τ) dτ*`, and the slope is positive under (9.22).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, (9.21), p. 315: excess demand for the home import good in the two-country model,
home imports `m(p^w τ)` minus foreign exports `x*(p^w/τ*)`. -/
noncomputable def twoCountryExcessDemand (m xs : ℝ → ℝ) (τ τs pw : ℝ) : ℝ :=
  m (pw * τ) - xs (pw / τs)

/-- Feenstra, (9.21), p. 315: with import demand strictly decreasing and export supply strictly
increasing in their own prices, excess demand is strictly decreasing in the world price. -/
theorem twoCountry_excessDemand_strictAntiOn {m xs : ℝ → ℝ} {τ τs : ℝ}
    (hm : StrictAntiOn m (Ioi 0)) (hx : StrictMonoOn xs (Ioi 0)) (hτ : 0 < τ) (hτs : 0 < τs) :
    StrictAntiOn (twoCountryExcessDemand m xs τ τs) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have h1 : m (b * τ) < m (a * τ) :=
    hm (mem_Ioi.2 (mul_pos ha' hτ)) (mem_Ioi.2 (mul_pos hb' hτ))
      (mul_lt_mul_of_pos_right hab hτ)
  have h2 : xs (a / τs) < xs (b / τs) :=
    hx (mem_Ioi.2 (div_pos ha' hτs)) (mem_Ioi.2 (div_pos hb' hτs))
      (div_lt_div_of_pos_right hab hτs)
  unfold twoCountryExcessDemand
  linarith

/-- Feenstra, (9.21), p. 315: market clearing `m(p^w τ) = x*(p^w/τ*)` determines the world price
uniquely (among positive prices). -/
theorem equation_9_21_unique {m xs : ℝ → ℝ} {τ τs p q : ℝ}
    (hm : StrictAntiOn m (Ioi 0)) (hx : StrictMonoOn xs (Ioi 0)) (hτ : 0 < τ) (hτs : 0 < τs)
    (hp : 0 < p) (hq : 0 < q) (hcp : m (p * τ) = xs (p / τs)) (hcq : m (q * τ) = xs (q / τs)) :
    p = q := by
  have hinj := (twoCountry_excessDemand_strictAntiOn hm hx hτ hτs).injOn
  refine hinj (mem_Ioi.2 hp) (mem_Ioi.2 hq) ?_
  simp only [twoCountryExcessDemand, hcp, hcq, sub_self]

/-- Feenstra, (9.21), p. 315: if import demand and export supply are continuous on positive
prices and excess demand is nonnegative at `a` and nonpositive at `b ≥ a > 0`, a
market-clearing world price exists in `[a, b]`. -/
theorem equation_9_21_exists {m xs : ℝ → ℝ} {τ τs a b : ℝ}
    (hm : ContinuousOn m (Ioi 0)) (hx : ContinuousOn xs (Ioi 0)) (hτ : 0 < τ) (hτs : 0 < τs)
    (ha : 0 < a) (hab : a ≤ b) (hEa : 0 ≤ twoCountryExcessDemand m xs τ τs a)
    (hEb : twoCountryExcessDemand m xs τ τs b ≤ 0) :
    ∃ pw ∈ Icc a b, m (pw * τ) = xs (pw / τs) := by
  have hcont : ContinuousOn (twoCountryExcessDemand m xs τ τs) (Icc a b) := by
    have h1 : ContinuousOn (fun pw => m (pw * τ)) (Icc a b) := by
      refine hm.comp (continuousOn_id.mul continuousOn_const) ?_
      intro y hy
      exact mem_Ioi.2 (mul_pos (lt_of_lt_of_le ha hy.1) hτ)
    have h2 : ContinuousOn (fun pw => xs (pw / τs)) (Icc a b) := by
      refine hx.comp (continuousOn_id.div_const τs) ?_
      intro y hy
      exact mem_Ioi.2 (div_pos (lt_of_lt_of_le ha hy.1) hτs)
    exact h1.sub h2
  obtain ⟨pw, hpw, hval⟩ := intermediate_value_Icc' hab hcont ⟨hEb, hEa⟩
  refine ⟨pw, hpw, ?_⟩
  unfold twoCountryExcessDemand at hval
  linarith

/-- Feenstra, (9.22), p. 315 (Problem 9.4): let `P(s) = p^w(s, τ*)` be a differentiable
solution of market clearing `m(P(s) s) = x*(P(s)/τ*)` near `τ`. With `m' < 0 < x*'` and positive
prices and tariffs, `∂p^w/∂τ = -m' p^w/(m' τ - x*'/τ*) < 0`, while the domestic price
`p = p^w τ` rises: `∂p/∂τ = p^w + τ ∂p^w/∂τ > 0`. -/
theorem equation_9_22_tau {m xs P : ℝ → ℝ} {τ τs m' x' a : ℝ}
    (hclear : ∀ᶠ s in 𝓝 τ, m (P s * s) = xs (P s / τs)) (hP : HasDerivAt P a τ)
    (hm : HasDerivAt m m' (P τ * τ)) (hx : HasDerivAt xs x' (P τ / τs))
    (hm' : m' < 0) (hx' : 0 < x') (hpw : 0 < P τ) (hτ : 0 < τ) (hτs : 0 < τs) :
    a = -m' * P τ / (m' * τ - x' / τs) ∧ a < 0 ∧ 0 < P τ + τ * a := by
  have h1 : HasDerivAt (fun s => m (P s * s)) (m' * (a * τ + P τ * 1)) τ :=
    hm.comp (h := fun s => P s * s) τ (hP.fun_mul (hasDerivAt_id' τ))
  have h2 : HasDerivAt (fun s => m (P s * s)) (x' * (a / τs)) τ :=
    (hx.comp τ (hP.div_const τs)).congr_of_eventuallyEq hclear
  have h := h1.unique h2
  have hD : m' * τ - x' / τs < 0 := by
    have : 0 < x' / τs := div_pos hx' hτs
    nlinarith
  have hxa : x' * (a / τs) = (x' / τs) * a := by ring
  rw [hxa] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hD.ne]
    linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have hl : m' * (a * τ + P τ * 1) < 0 := mul_neg_of_neg_of_pos hm' (by nlinarith)
    have hr : 0 ≤ (x' / τs) * a := mul_nonneg (div_pos hx' hτs).le hcon
    linarith
  · by_contra hcon
    rw [not_lt] at hcon
    have ha : a < 0 := by nlinarith
    have hl : 0 ≤ m' * (a * τ + P τ * 1) := mul_nonneg_of_nonpos_of_nonpos hm'.le (by linarith)
    have hr : (x' / τs) * a < 0 := mul_neg_of_pos_of_neg (div_pos hx' hτs) ha
    linarith

/-- Feenstra, (9.22), p. 315 (Problem 9.4): let `Q(s) = p^w(τ, s)` be a differentiable solution
of market clearing `m(Q(s) τ) = x*(Q(s)/s)` near `τ*`. With `m' < 0 < x*'`, the foreign tariff
raises the world price, `∂p^w/∂τ* = -x*' p^w/(τ* (m' τ τ* - x*')) > 0`, and lowers the foreign
price of its export good, `∂p*/∂τ* = (τ* ∂p^w/∂τ* - p^w)/τ*² < 0`. -/
theorem equation_9_22_tauStar {m xs Q : ℝ → ℝ} {τ τs m' x' b : ℝ}
    (hclear : ∀ᶠ s in 𝓝 τs, m (Q s * τ) = xs (Q s / s)) (hQ : HasDerivAt Q b τs)
    (hm : HasDerivAt m m' (Q τs * τ)) (hx : HasDerivAt xs x' (Q τs / τs))
    (hm' : m' < 0) (hx' : 0 < x') (hpw : 0 < Q τs) (hτ : 0 < τ) (hτs : 0 < τs) :
    b = -x' * Q τs / (τs * (m' * τ * τs - x')) ∧ 0 < b ∧ (b * τs - Q τs * 1) / τs ^ 2 < 0 := by
  have h1 : HasDerivAt (fun s => m (Q s * τ)) (m' * (b * τ)) τs :=
    hm.comp τs (hQ.mul_const τ)
  have h2 : HasDerivAt (fun s => m (Q s * τ)) (x' * ((b * τs - Q τs * 1) / τs ^ 2)) τs :=
    (hx.comp (h := fun s => Q s / s) τs
      (hQ.fun_div (hasDerivAt_id' τs) hτs.ne')).congr_of_eventuallyEq hclear
  have h := h1.unique h2
  have hs2 : 0 < τs ^ 2 := by positivity
  have h' : m' * (b * τ) * τs ^ 2 = x' * (b * τs - Q τs) := by
    rw [h]; field_simp
  have hD : m' * τ * τs - x' < 0 := by
    have := mul_pos hτ hτs
    nlinarith
  have hb : 0 < b := by
    by_contra hcon
    rw [not_lt] at hcon
    have hl : 0 ≤ m' * (b * τ) * τs ^ 2 :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hm'.le (by nlinarith)) hs2.le
    have hr : x' * (b * τs - Q τs) < 0 := mul_neg_of_pos_of_neg hx' (by nlinarith)
    linarith
  refine ⟨?_, hb, ?_⟩
  · rw [eq_div_iff (mul_neg_of_pos_of_neg hτs hD).ne]
    linarith
  · apply div_neg_of_neg_of_pos _ hs2
    by_contra hcon
    rw [not_lt] at hcon
    have hl : m' * (b * τ) * τs ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hm' (mul_pos hb hτ)) hs2
    have hr : 0 ≤ x' * (b * τs - Q τs) := mul_nonneg hx'.le (by linarith)
    linarith

/-- Feenstra, (9.21)–(9.22), pp. 315–316: an explicit two-country economy. With `m(p) = 2 - p`,
`x*(p*) = p*` and `τ* = 1`, the world price `p^w(τ, 1) = 2/(τ + 1)` clears the market near
`τ = 1`, and every hypothesis of `equation_9_22_tau` holds (`∂p^w/∂τ = -1/2`). -/
theorem twoCountry_example_tau :
    (∀ᶠ s in 𝓝 (1 : ℝ), (fun p : ℝ => 2 - p) ((fun s : ℝ => 2 / (s + 1)) s * s) =
      (fun p : ℝ => p) ((fun s : ℝ => 2 / (s + 1)) s / 1)) ∧
    HasDerivAt (fun s : ℝ => 2 / (s + 1)) (-1 / 2) 1 ∧
    HasDerivAt (fun p : ℝ => 2 - p) (-1) ((fun s : ℝ => 2 / (s + 1)) 1 * 1) ∧
    HasDerivAt (fun p : ℝ => p) 1 ((fun s : ℝ => 2 / (s + 1)) 1 / 1) ∧
    (0 : ℝ) < (fun s : ℝ => 2 / (s + 1)) 1 := by
  refine ⟨?_, ?_, ?_, hasDerivAt_id _, by norm_num⟩
  · filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    have : s + 1 ≠ 0 := by linarith
    field_simp
    ring
  · have h := ((hasDerivAt_id' (1 : ℝ)).add_const 1).inv (by norm_num)
    have h2 := h.const_mul 2
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · norm_num
  · simpa using (hasDerivAt_id' _).const_sub (2 : ℝ)

/-- Feenstra, (9.21)–(9.22), pp. 315–316: the same economy in the foreign tariff. With `τ = 1`,
`p^w(1, τ*) = 2τ*/(τ* + 1)` clears the market near `τ* = 1` and `∂p^w/∂τ* = 1/2`. -/
theorem twoCountry_example_tauStar :
    (∀ᶠ s in 𝓝 (1 : ℝ), (fun p : ℝ => 2 - p) ((fun s : ℝ => 2 * s / (s + 1)) s * 1) =
      (fun p : ℝ => p) ((fun s : ℝ => 2 * s / (s + 1)) s / s)) ∧
    HasDerivAt (fun s : ℝ => 2 * s / (s + 1)) (1 / 2) 1 ∧
    (0 : ℝ) < (fun s : ℝ => 2 * s / (s + 1)) 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    have : s + 1 ≠ 0 := by linarith
    have : s ≠ 0 := by linarith
    field_simp
    ring
  · have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).div ((hasDerivAt_id' (1 : ℝ)).add_const 1)
      (by norm_num)
    convert h using 1
    norm_num

/-- Feenstra, p. 316: ad valorem tariff revenue `T = (τ - 1) p^w [d(p) - y(p)]`. -/
def twoCountryTariffRevenue (τ pw m : ℝ) : ℝ := (τ - 1) * pw * m

/-- Feenstra, p. 316: with `p = p^w τ`, ad valorem tariff revenue equals the specific-tariff form
`(p - p^w) m` used in the median voter model. -/
theorem equation_9_23_revenue (τ pw m : ℝ) :
    twoCountryTariffRevenue τ pw m = (pw * τ - pw) * m := by
  unfold twoCountryTariffRevenue
  ring

/-- Feenstra, (9.23), p. 316: the home government's objective as a function of the world price and
its own tariff, `G(p^w, τ) = V[p^w τ, I(p^w, τ)]`. -/
def twoCountryObjective (V I : ℝ → ℝ → ℝ) (pw τ : ℝ) : ℝ := V (pw * τ) (I pw τ)

/-- The partial derivative in the first argument of a Fréchet-differentiable function on `ℝ × ℝ`
is `L (1, 0)`. -/
theorem twoCountry_partial_fst {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hf : HasFDerivAt f L x) : HasDerivAt (fun s => f (s, x.2)) (L (1, 0)) x.1 := by
  have hc : HasDerivAt (fun s : ℝ => (s, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h := hf.comp_hasDerivAt (x := x.1) hc
  exact h

/-- The partial derivative in the second argument of a Fréchet-differentiable function on
`ℝ × ℝ` is `L (0, 1)`. -/
theorem twoCountry_partial_snd {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hf : HasFDerivAt f L x) : HasDerivAt (fun s => f (x.1, s)) (L (0, 1)) x.2 := by
  have hc : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  exact hf.comp_hasDerivAt (x := x.2) hc

/-- The value of a linear map on `ℝ × ℝ` from its values on the unit vectors. -/
theorem twoCountry_linear_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have h : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Feenstra, (9.25a) and (9.26a), pp. 316–317: if `G` has Fréchet derivative `L` at
`(p^w, τ)`, with `G_p = L (1, 0)` and `G_τ = L (0, 1)`, and `s ↦ p^w(s, τ*)` has derivative
`∂p^w/∂τ` at `τ`, the reduced form `G̃(τ, τ*) = G[p^w(τ, τ*), τ]` has
`G̃_τ = G_p ∂p^w/∂τ + G_τ`. -/
theorem equation_9_25a {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {τ a : ℝ}
    (hG : HasFDerivAt G L (P τ, τ)) (hP : HasDerivAt P a τ) :
    HasDerivAt (fun s => G (P s, s)) (L (1, 0) * a + L (0, 1)) τ := by
  have hc : HasDerivAt (fun s => (P s, s)) (a, (1 : ℝ)) τ := hP.prodMk (hasDerivAt_id' τ)
  have h := hG.comp_hasDerivAt (f := fun s => (P s, s)) τ hc
  rw [twoCountry_linear_apply] at h
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.25b) and (9.26b), p. 317: the foreign analogue,
`G̃*_τ* = G*_p ∂p^w/∂τ* + G*_τ*`. -/
theorem equation_9_25b {Gs : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {Q : ℝ → ℝ} {τs b : ℝ}
    (hG : HasFDerivAt Gs L (Q τs, τs)) (hQ : HasDerivAt Q b τs) :
    HasDerivAt (fun s => Gs (Q s, s)) (L (1, 0) * b + L (0, 1)) τs :=
  equation_9_25a hG hQ

/-- Feenstra, (9.26) and (9.27), pp. 317–318: the cross partial derivatives of the reduced forms.
A tariff abroad moves the home objective only through the world price:
`G̃_τ* = G_p ∂p^w/∂τ*` (and likewise `G̃*_τ = G*_p ∂p^w/∂τ`). -/
theorem equation_9_26_cross {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {Q : ℝ → ℝ} {τ τs b : ℝ}
    (hG : HasFDerivAt G L (Q τs, τ)) (hQ : HasDerivAt Q b τs) :
    HasDerivAt (fun s => G (Q s, τ)) (L (1, 0) * b) τs := by
  have hc : HasDerivAt (fun s => (Q s, τ)) (b, (0 : ℝ)) τs := hQ.prodMk (hasDerivAt_const τs τ)
  have h := hG.comp_hasDerivAt (f := fun s => (Q s, τ)) τs hc
  rw [twoCountry_linear_apply] at h
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.29), p. 319: let `p^w` have Fréchet derivative `L` at the tariff pair, with
partials `∂p^w/∂τ = L (1, 0) ≠ 0` and `∂p^w/∂τ* = L (0, 1)`, and let `c(s) = (τ(s), τ*(s))` be a
curve of tariffs along which the world price is constant. Then
`dτ = -(∂p^w/∂τ*)/(∂p^w/∂τ) dτ*`, and under (9.22) (`∂p^w/∂τ < 0 < ∂p^w/∂τ*`) the slope
`-(∂p^w/∂τ*)/(∂p^w/∂τ)` is positive. -/
theorem equation_9_29 {pw : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {c : ℝ → ℝ × ℝ} {s0 u v : ℝ}
    (hpw : HasFDerivAt pw L (c s0)) (hc : HasDerivAt c (u, v) s0)
    (hconst : ∀ᶠ s in 𝓝 s0, pw (c s) = pw (c s0)) (ha : L (1, 0) < 0) (hb : 0 < L (0, 1)) :
    u = -(L (0, 1) / L (1, 0)) * v ∧ 0 < -(L (0, 1) / L (1, 0)) := by
  have h1 : HasDerivAt (fun s => pw (c s)) (L (u, v)) s0 := hpw.comp_hasDerivAt (x := s0) hc
  have h2 : HasDerivAt (fun s => pw (c s)) 0 s0 :=
    (hasDerivAt_const s0 (pw (c s0))).congr_of_eventuallyEq hconst
  have h := h1.unique h2
  rw [twoCountry_linear_apply] at h
  refine ⟨?_, ?_⟩
  · have hu : u = -(L (0, 1) * v) / L (1, 0) := by
      rw [eq_div_iff ha.ne]
      linarith
    rw [hu]
    ring
  · rw [neg_pos]
    exact div_neg_of_pos_of_neg hb ha

end Feenstra.PoliticalEconomy
