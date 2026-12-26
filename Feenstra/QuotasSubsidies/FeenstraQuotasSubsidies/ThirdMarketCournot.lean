/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import TIOEntryAccommodationExit.StackelbergSpenceDixit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Export subsidies with a Cournot duopoly in a third market

Feenstra, Chapter 8, "Subsidies with Imperfect Competition: Cournot Duopoly", pp. 286–288,
(8.24)–(8.28), Figures 8.8–8.9 (Brander and Spencer 1985).

A home firm selling `x` and a foreign firm selling `x*` compete in quantities in a third market,
with home inverse demand `p(x, x*)` and home cost `C(x)`; the home firm receives a specific export
subsidy `s`.

* `thirdMarketCournotProfit` (8.24)/(8.26); `equation_8_25_8_27`: the first-order condition
  `p + s + x pₓ - C' = 0` at a local profit maximum.
* `thirdMarketCournot_dx_ds`: totally differentiating (8.27) along the home reaction curve,
  `dx/ds = -1/πₓₓ > 0` (the reaction curve shifts right).
* `equation_8_28`: welfare `W = [p + s]x - C - sx = p x - C`, the un-subsidised profit.
* `thirdMarketCournot_equilibrium_dx_ds`: at the equilibrium (both firms on their reaction
  curves), `dx/ds = -1/(πₓₓ(1 - r' r*'))`, positive under the second-order condition and
  stability `r' r*' < 1` (Feenstra's "RR cuts R*R* from above").
* `thirdMarketCournot_welfare_hasDerivAt`: `dW/ds = π_{x*} r*' dx/ds` at `s = 0`.
* `branderSpencer_cournot`: part (a) of the theorem on p. 291 with the slope conditions the text
  states on pp. 286–287 (downward-sloping reaction curves, stability, `p_{x*} < 0`): a small
  subsidy raises home welfare.
* `thirdMarketCournot_optimalSubsidy_iff_stackelberg`: if every home output can be induced by
  some subsidy, a subsidy is optimal iff it induces the Stackelberg leader's output (Tirole's
  `IsStackelbergSPE`); `thirdMarketCournot_tangency`: at an interior Stackelberg point the
  iso-welfare contour is tangent to the foreign reaction curve.
* Linear instance `p = α - x - x*`, cost `cx`, `A = α - c > 0`:
  `thirdMarketCournotLin_nash` (equilibrium `x = (A + 2s)/3`, `x* = (A - s)/3`),
  `thirdMarketCournotLin_welfare`, `thirdMarketCournotLin_optimal` (`s = A/4` is optimal, welfare
  `A²/8 > A²/9`), `thirdMarketCournotLin_stackelberg`, and `branderSpencer_cournot_instance`
  (the hypotheses of `branderSpencer_cournot` hold).

The helper `thirdMarket_local_increase` turns a positive derivative into a strict local increase.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology

/-- A positive derivative at `x₀` gives a strict local increase on both sides of `x₀`. -/
theorem thirdMarket_local_increase {f : ℝ → ℝ} {f' x0 : ℝ} (hf : HasDerivAt f f' x0)
    (hpos : 0 < f') :
    ∃ ε > 0, (∀ s, x0 < s → s < x0 + ε → f x0 < f s) ∧
      (∀ s, x0 - ε < s → s < x0 → f s < f x0) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ y in 𝓝[≠] x0, 0 < slope f x0 y := ht.eventually (eventually_gt_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, h⟩ := hev
  refine ⟨ε, hε, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · have hd : dist s x0 < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have := h hd (ne_of_gt h1)
    rw [slope_def_field] at this
    have hden : 0 < s - x0 := by linarith
    have := (div_pos_iff_of_pos_right hden).1 this
    linarith
  · have hd : dist s x0 < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have := h hd (ne_of_lt h2)
    rw [slope_def_field] at this
    have hden : s - x0 < 0 := by linarith
    have := (div_pos_iff.1 this)
    rcases this with ⟨_, h3⟩ | ⟨h3, _⟩
    · linarith
    · linarith

/-- A negative derivative at `x₀` gives a strict local decrease on both sides of `x₀`. -/
theorem thirdMarket_local_decrease {f : ℝ → ℝ} {f' x0 : ℝ} (hf : HasDerivAt f f' x0)
    (hneg : f' < 0) :
    ∃ ε > 0, (∀ s, x0 < s → s < x0 + ε → f s < f x0) ∧
      (∀ s, x0 - ε < s → s < x0 → f x0 < f s) := by
  obtain ⟨ε, hε, h1, h2⟩ := thirdMarket_local_increase hf.neg (by linarith)
  refine ⟨ε, hε, fun s a b => ?_, fun s a b => ?_⟩
  · have := h1 s a b
    simp only [Pi.neg_apply] at this
    linarith
  · have := h2 s a b
    simp only [Pi.neg_apply] at this
    linarith

/-- Home profit from exports to the third market with a specific subsidy `s`, Feenstra (8.26),
p. 287: `π = [p(x, x*) + s] x - C(x)`; `s = 0` is (8.24). -/
def thirdMarketCournotProfit (p : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s x xs : ℝ) : ℝ :=
  (p x xs + s) * x - C x

/-- Home welfare, Feenstra (8.28), p. 288: subsidised profit minus the subsidy cost `s x`. -/
def thirdMarketCournotWelfare (p : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s x xs : ℝ) : ℝ :=
  thirdMarketCournotProfit p C s x xs - s * x

/-- Feenstra (8.25) and (8.27), pp. 286–287: at a local maximum of the (subsidised) profit in `x`,
`πₓ = p(x, x*) + s + x pₓ - C'(x) = 0`; `s = 0` is (8.25). -/
theorem equation_8_25_8_27 {p : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {s xs x0 px c' : ℝ}
    (hmax : IsLocalMax (fun x => thirdMarketCournotProfit p C s x xs) x0)
    (hp : HasDerivAt (fun x => p x xs) px x0) (hC : HasDerivAt C c' x0) :
    p x0 xs + s + x0 * px - c' = 0 := by
  have hd : HasDerivAt (fun x => thirdMarketCournotProfit p C s x xs)
      (px * x0 + (p x0 xs + s) * 1 - c') x0 :=
    (((hp.add_const s).mul (hasDerivAt_id x0)).sub hC)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra p. 287, `dx/ds = -1/πₓₓ > 0`: along the home reaction curve `x = r(x*, s)` (foreign
sales fixed), the first-order condition (8.27) reads `φ(x(s)) + s = 0` with `φ` the un-subsidised
marginal profit (the subsidy enters `πₓ` additively), and `πₓₓ = φ'`. Differentiating gives
`dx/ds = -1/πₓₓ`, positive under the second-order condition `πₓₓ < 0`. -/
theorem thirdMarketCournot_dx_ds {φ x : ℝ → ℝ} {s0 x' πxx : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 s0, φ (x s) + s = 0) (hx : HasDerivAt x x' s0)
    (hφ : HasDerivAt φ πxx (x s0)) (hsoc : πxx < 0) : x' = -1 / πxx ∧ 0 < x' := by
  have hg : HasDerivAt (fun s => φ (x s) + s) (πxx * x' + 1) s0 :=
    (hφ.comp s0 hx).add (hasDerivAt_id s0)
  have h0 : HasDerivAt (fun s => φ (x s) + s) 0 s0 :=
    (hasDerivAt_const s0 (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  have hx' : x' = -1 / πxx := by
    rw [eq_div_iff hsoc.ne]
    linarith
  refine ⟨hx', ?_⟩
  rw [hx']
  exact div_pos_of_neg_of_neg (by norm_num) hsoc

/-- The value of a linear map on `ℝ × ℝ` in terms of its partials. -/
theorem thirdMarket_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have h : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The equilibrium path `s ↦ (x(s), r*(x(s)))` has derivative `(x', r*' x')`. -/
theorem thirdMarket_path_hasDerivAt {x xs rs : ℝ → ℝ} {x' rs' : ℝ}
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0)) :
    HasDerivAt (fun s => (x s, xs s)) (x', rs' * x') 0 := by
  have hxs : HasDerivAt xs (rs' * x') 0 := by
    have h : xs = rs ∘ x := funext hreact
    rw [h]
    exact hrs.comp 0 hx
  exact hx.prodMk hxs

/-- Feenstra pp. 286–287, the equilibrium response to the subsidy. The home first-order
condition (8.27) is `Φ(x, x*) + s = 0` (`Φ` the un-subsidised marginal profit, with partials
`πₓₓ = Φ'(1,0)` and `π_{xx*} = Φ'(0,1)`), the foreign firm stays on its reaction curve
`x* = r*(x)`, and the home reaction slope is `r' = -π_{xx*}/πₓₓ`. Then
`dx/ds = -1/(πₓₓ(1 - r' r*'))`, which is positive when `πₓₓ < 0` and `r' r*' < 1`. -/
theorem thirdMarketCournot_equilibrium_dx_ds {Φ : ℝ × ℝ → ℝ} {Φ' : ℝ × ℝ →L[ℝ] ℝ}
    {x xs rs : ℝ → ℝ} {x' rs' : ℝ} (hfoc : ∀ᶠ s in 𝓝 0, Φ (x s, xs s) + s = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0))
    (hΦ : HasFDerivAt Φ Φ' (x 0, xs 0)) (hsoc : Φ' (1, 0) < 0)
    (hstab : -Φ' (0, 1) / Φ' (1, 0) * rs' < 1) :
    x' = -1 / (Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs')) ∧ 0 < x' := by
  have hc := thirdMarket_path_hasDerivAt hreact hx hrs
  have hg : HasDerivAt (fun s => Φ (x s, xs s) + s) (Φ' (x', rs' * x') + 1) 0 :=
    (hΦ.comp_hasDerivAt (x := 0) (f := fun s => (x s, xs s)) hc).add (hasDerivAt_id 0)
  have h0 : HasDerivAt (fun s => Φ (x s, xs s) + s) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  rw [thirdMarket_clm_apply] at he
  have hne : Φ' (1, 0) ≠ 0 := hsoc.ne
  have hbr : Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs') = Φ' (1, 0) + Φ' (0, 1) * rs' := by
    field_simp
    ring
  have hneg : Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs') < 0 :=
    mul_neg_of_neg_of_pos hsoc (by linarith)
  have hx' : x' = -1 / (Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs')) := by
    rw [eq_div_iff hneg.ne, hbr]
    linarith
  refine ⟨hx', ?_⟩
  rw [hx']
  exact div_pos_of_neg_of_neg (by norm_num) hneg

/-- Feenstra (8.28), p. 288: welfare equals the un-subsidised profit (8.24),
`[p(x, x*) + s] x - C(x) - s x = p(x, x*) x - C(x)`. -/
theorem equation_8_28 (p : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s x xs : ℝ) :
    thirdMarketCournotWelfare p C s x xs = thirdMarketCournotProfit p C 0 x xs := by
  unfold thirdMarketCournotWelfare thirdMarketCournotProfit
  ring

/-- Feenstra p. 288: along the equilibrium path, with the home first-order condition (8.25)
`πₓ = 0` holding at `s = 0`, the welfare derivative is the strategic effect alone:
`dW/ds = π_{x*} r*' dx/ds`. -/
theorem thirdMarketCournot_welfare_hasDerivAt {π : ℝ × ℝ → ℝ} {π' : ℝ × ℝ →L[ℝ] ℝ}
    {x xs rs : ℝ → ℝ} {x' rs' : ℝ} (hπ : HasFDerivAt π π' (x 0, xs 0)) (hfoc0 : π' (1, 0) = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0)) :
    HasDerivAt (fun s => π (x s, xs s)) (π' (0, 1) * rs' * x') 0 := by
  have hc := thirdMarket_path_hasDerivAt hreact hx hrs
  have h := hπ.comp_hasDerivAt (x := 0) (f := fun s => (x s, xs s)) hc
  rw [thirdMarket_clm_apply, hfoc0] at h
  have heq : π' (0, 1) * rs' * x' = x' * 0 + rs' * x' * π' (0, 1) := by ring
  rw [heq]
  exact h

/-- **Theorem (Brander and Spencer 1985), part (a)**, Feenstra p. 291, with the conditions of
pp. 286–287 that the statement omits. Cournot duopoly in a third market; `x(s)`, `x*(s)` the
equilibrium sales under subsidy `s`, the foreign firm on its reaction curve `x* = r*(x)` with
`r*' < 0` (downward sloping); the home first-order condition (8.27) `Φ(x, x*) + s = 0`, with `Φ`
the marginal un-subsidised profit (`Φ = ∂π/∂x`, so `π'(1,0) = Φ` at the free-trade point); the
second-order condition `πₓₓ < 0`; stability `r' r*' < 1`; and `π_{x*} = x p_{x*} < 0`. Then a
small subsidy raises home welfare (8.28): there is `ε > 0` with `W(0) < W(s)` for `0 < s < ε`. -/
theorem branderSpencer_cournot {p : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ}
    {Φ' π' : ℝ × ℝ →L[ℝ] ℝ} {x xs rs : ℝ → ℝ} {x' rs' : ℝ}
    (hπ : HasFDerivAt (fun v : ℝ × ℝ => p v.1 v.2 * v.1 - C v.1) π' (x 0, xs 0))
    (hpartial : π' (1, 0) = Φ (x 0, xs 0)) (hfoc : ∀ᶠ s in 𝓝 0, Φ (x s, xs s) + s = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0))
    (hΦ : HasFDerivAt Φ Φ' (x 0, xs 0)) (hsoc : Φ' (1, 0) < 0)
    (hstab : -Φ' (0, 1) / Φ' (1, 0) * rs' < 1) (hdown : rs' < 0) (hstrat : π' (0, 1) < 0) :
    0 < x' ∧ ∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare p C 0 (x 0) (xs 0) <
        thirdMarketCournotWelfare p C s (x s) (xs s) := by
  have hx' := (thirdMarketCournot_equilibrium_dx_ds hfoc hreact hx hrs hΦ hsoc hstab).2
  have hfoc0 : π' (1, 0) = 0 := by
    rw [hpartial]
    have := hfoc.self_of_nhds
    simpa using this
  have hW := thirdMarketCournot_welfare_hasDerivAt hπ hfoc0 hreact hx hrs
  have hpos : 0 < π' (0, 1) * rs' * x' := mul_pos (mul_pos_of_neg_of_neg hstrat hdown) hx'
  obtain ⟨ε, hε, h1, -⟩ := thirdMarket_local_increase hW hpos
  refine ⟨hx', ε, hε, fun s hs hsε => ?_⟩
  have := h1 s hs (by linarith)
  simp only [equation_8_28, thirdMarketCournotProfit]
  simpa using this

/-- Feenstra p. 288, "an optimal subsidy … tangent to the foreign reaction curve" (Figure 8.9),
as a global statement. Let `r*` be the foreign best response, `x(s)` the home output induced by
subsidy `s` in equilibrium, and welfare `W(s) = π(x(s), r*(x(s)))` (by (8.28), `π` is the
un-subsidised home profit). If every home output is induced by some subsidy, then `s₀` is an
optimal subsidy iff `x(s₀)` is the Stackelberg leader's output (Tirole's `IsStackelbergSPE`,
home as leader). -/
theorem thirdMarketCournot_optimalSubsidy_iff_stackelberg {π πF : ℝ → ℝ → ℝ} {rs x : ℝ → ℝ}
    (hbr : ∀ k k', πF k k' ≤ πF k (rs k)) (hsurj : Function.Surjective x) (s0 : ℝ) :
    (∀ s, π (x s) (rs (x s)) ≤ π (x s0) (rs (x s0))) ↔
      TIO.EntryAccommodationExit.IsStackelbergSPE π πF (x s0) rs := by
  constructor
  · intro h
    refine ⟨hbr, fun k => ?_⟩
    obtain ⟨s, rfl⟩ := hsurj k
    exact h s
  · rintro ⟨-, h⟩ s
    exact h (x s)

/-- Feenstra p. 288, Figure 8.9, the tangency: at an interior maximum `x̂` of the leader's
welfare along the foreign reaction curve, `L(x) = π(x, r*(x))`, the first-order condition is
`πₓ + π_{x*} r*' = 0`, so the slope of the iso-welfare contour, `-πₓ/π_{x*}`, equals the slope
`r*'` of the foreign reaction curve. -/
theorem thirdMarketCournot_tangency {π : ℝ × ℝ → ℝ} {π' : ℝ × ℝ →L[ℝ] ℝ} {rs : ℝ → ℝ}
    {xh rs' : ℝ} (hmax : IsLocalMax (fun x => π (x, rs x)) xh)
    (hπ : HasFDerivAt π π' (xh, rs xh)) (hrs : HasDerivAt rs rs' xh) (hne : π' (0, 1) ≠ 0) :
    π' (1, 0) + π' (0, 1) * rs' = 0 ∧ -π' (1, 0) / π' (0, 1) = rs' := by
  have hc : HasDerivAt (fun x => (x, rs x)) (1, rs') xh := (hasDerivAt_id xh).prodMk hrs
  have h := hπ.comp_hasDerivAt (x := xh) (f := fun x => (x, rs x)) hc
  have h0 := hmax.hasDerivAt_eq_zero h
  rw [thirdMarket_clm_apply] at h0
  have h1 : π' (1, 0) + π' (0, 1) * rs' = 0 := by linarith
  refine ⟨h1, ?_⟩
  field_simp
  linarith

/-- Linear third-market demand `p(x, x*) = α - x - x*`. -/
def thirdMarketCournotLinP (α : ℝ) (x xs : ℝ) : ℝ := α - x - xs

/-- Linear instance, Nash equilibrium with subsidy `s` (`A = α - c`): `x = (A + 2s)/3` maximises
home subsidised profit against `x* = (A - s)/3`, which maximises foreign profit
`(α - x - x* - c)x*` against `x`. -/
theorem thirdMarketCournotLin_nash (α c s : ℝ) :
    (∀ y, thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s y
        ((α - c - s) / 3) ≤
      thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s
        ((α - c + 2 * s) / 3) ((α - c - s) / 3)) ∧
      ∀ y, (thirdMarketCournotLinP α ((α - c + 2 * s) / 3) y - c) * y ≤
        (thirdMarketCournotLinP α ((α - c + 2 * s) / 3) ((α - c - s) / 3) - c) *
          ((α - c - s) / 3) := by
  unfold thirdMarketCournotProfit thirdMarketCournotLinP
  refine ⟨fun y => ?_, fun y => ?_⟩
  · nlinarith [sq_nonneg (y - (α - c + 2 * s) / 3)]
  · nlinarith [sq_nonneg (y - (α - c - s) / 3)]

/-- Linear instance, welfare (8.28) at the equilibrium: `W(s) = (A - s)(A + 2s)/9`. -/
theorem thirdMarketCournotLin_welfare (α c s : ℝ) :
    thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
        ((α - c + 2 * s) / 3) ((α - c - s) / 3) = (α - c - s) * (α - c + 2 * s) / 9 := by
  unfold thirdMarketCournotWelfare thirdMarketCournotProfit thirdMarketCournotLinP
  ring

/-- Linear instance: the subsidy `s = A/4` is optimal, with welfare `A²/8`, above the free-trade
welfare `A²/9` when `A ≠ 0`. -/
theorem thirdMarketCournotLin_optimal {A : ℝ} (hA : A ≠ 0) :
    (∀ s, (A - s) * (A + 2 * s) / 9 ≤ (A - A / 4) * (A + 2 * (A / 4)) / 9) ∧
      (A - A / 4) * (A + 2 * (A / 4)) / 9 = A ^ 2 / 8 ∧
      (A - 0) * (A + 2 * 0) / 9 < A ^ 2 / 8 := by
  refine ⟨fun s => by nlinarith [sq_nonneg (A - 4 * s)], by ring, ?_⟩
  have := pow_pos (abs_pos.2 hA) 2
  rw [sq_abs] at this
  nlinarith

/-- Linear instance, the optimal subsidy is the Stackelberg point: with profits
`π(x, x*) = (A - x - x*)x`, `π*(x, x*) = (A - x - x*)x*` and foreign best response
`r*(x) = (A - x)/2`, home output `x(A/4) = A/2` is the Stackelberg leader's output. -/
theorem thirdMarketCournotLin_stackelberg (A : ℝ) :
    TIO.EntryAccommodationExit.IsStackelbergSPE (fun x xs => (A - x - xs) * x)
      (fun x xs => (A - x - xs) * xs) ((A + 2 * (A / 4)) / 3) (fun x => (A - x) / 2) ∧
      (A + 2 * (A / 4)) / 3 = A / 2 := by
  refine ⟨⟨fun k k' => ?_, fun k => ?_⟩, by ring⟩
  · nlinarith [sq_nonneg (k' - (A - k) / 2)]
  · nlinarith [sq_nonneg (k - A / 2)]

/-- The hypotheses of `branderSpencer_cournot` hold in the linear instance with `A = α - c > 0`:
`x(s) = (A + 2s)/3`, `x*(s) = (A - s)/3 = r*(x(s))`, `Φ(x, x*) = A - 2x - x*`. -/
theorem branderSpencer_cournot_instance {α c : ℝ} (hA : 0 < α - c) :
    0 < (2 : ℝ) / 3 ∧ ∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) 0
          ((α - c + 2 * 0) / 3) ((α - c - 0) / 3) <
        thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
          ((α - c + 2 * s) / 3) ((α - c - s) / 3) := by
  set A := α - c with hAdef
  have hx : HasDerivAt (fun s : ℝ => (A + 2 * s) / 3) (2 / 3) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add A).div_const 3
    simpa using this
  have hrs : HasDerivAt (fun x : ℝ => (A - x) / 2) (-1 / 2) ((A + 2 * 0) / 3) := by
    have := ((hasDerivAt_id ((A + 2 * 0) / 3)).const_sub A).div_const 2
    simpa [neg_div] using this
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((A + 2 * 0) / 3, (A - 0) / 3))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((A + 2 * 0) / 3, (A - 0) / 3))
  have hΦ : HasFDerivAt (fun v : ℝ × ℝ => A - 2 * v.1 - v.2)
      (-(2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((A + 2 * 0) / 3, (A - 0) / 3) := by
    have := ((hasFDerivAt_const A _).sub (hfst.const_smul (2 : ℝ))).sub hsnd
    convert this using 1
    ext <;> simp
  have hπ : HasFDerivAt (fun v : ℝ × ℝ => thirdMarketCournotLinP α v.1 v.2 * v.1 - c * v.1)
      (((A - 2 * ((A + 2 * 0) / 3) - (A - 0) / 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        ((A + 2 * 0) / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((A + 2 * 0) / 3, (A - 0) / 3) := by
    have hlin : HasFDerivAt (fun v : ℝ × ℝ => A - v.1 - v.2)
        (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((A + 2 * 0) / 3, (A - 0) / 3) := by
      have := ((hasFDerivAt_const A _).sub hfst).sub hsnd
      convert this using 1
      ext <;> simp
    have h := hlin.mul hfst
    convert h using 1
    · funext v
      simp only [Pi.mul_apply, thirdMarketCournotLinP, hAdef]
      ring
    · ext
      · simp
        ring
      · simp
  have key := branderSpencer_cournot (p := thirdMarketCournotLinP α) (C := fun q => c * q)
    (Φ := fun v : ℝ × ℝ => A - 2 * v.1 - v.2) (x := fun s => (A + 2 * s) / 3)
    (xs := fun s => (A - s) / 3) (rs := fun x => (A - x) / 2) hπ
    (by simp) (Eventually.of_forall (fun s => by ring)) (fun s => by ring) hx hrs hΦ
    (by simp) (by simp; norm_num) (by norm_num)
    (by simp; linarith)
  exact key
end Feenstra.QuotasSubsidies
