/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraMultinationals.RauchTrindade

/-!
# Rauch and Trindade (2003): the elasticity of relative wages, solved from (11.16)

`rauchTrindade_d_deriv` bounds the derivative of `ln(w/w*)` in `ln(L*/L)` assuming that it exists.
Here the derivative is proved to exist, and computed, from the equilibrium condition (11.16) alone.

* The left side of (11.16) has elasticity
  `E(x) = γ + 1 + γ u (1 + u/(1 + H))/(u + 2k - 1) > γ + 1` in `x = w/w*` at every point of its
  domain, where `u = x^{-γ}` (`rauchTrindadeLHS_log_hasDerivAt`, `rauchTrindadeLHSElasticity_gt`).
* Theorem (d), derivative form: every solution `x(R)` of (11.16) is differentiable, with
  `d ln x/d ln R = 1/E(x) ∈ (0, 1/(1 + γ))` (`rauchTrindade_d_deriv_solved`). At the corner
  `R = L*/L = 1` the model is defined only for `R ≥ 1`, and the derivative is one-sided; it equals
  `1/(γ + 1 + γ/k)` (`rauchTrindadeElasticity_one`). Existence of the solution path:
  `rauchTrindade_d_deriv_solved_exists`. For equilibria `(w, w*)`:
  `rauchTrindade_d_equilibrium_solved`.
* The elasticity is strictly increasing in `k` (`rauchTrindade_d_elasticity_strictMono_k`) and
  tends to `0` as `k → 0` (`rauchTrindade_d_elasticity_limit`, with the bound
  `rauchTrindadeElasticity_le`).
* A worked instance: `rauchTrindade_d_deriv_solved_instance`.
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology

/-- The elasticity `E(x)` of the left side of (11.16) in `x = w/w*`, with `u = x^{-γ}`:
`E = γ + 1 + γ u (1 + u/(1 + H(u)))/(u + 2k - 1)`. -/
noncomputable def rauchTrindadeLHSElasticity (γ k x : ℝ) : ℝ :=
  γ + 1 + γ * x ^ (-γ) * (1 + x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ)))) /
    (x ^ (-γ) + 2 * k - 1)

/-- The elasticity of the relative wage `w/w*` in the relative endowment `L*/L`, at the relative
wage `x`: the reciprocal of `rauchTrindadeLHSElasticity`. -/
noncomputable def rauchTrindadeElasticity (γ k x : ℝ) : ℝ := (rauchTrindadeLHSElasticity γ k x)⁻¹

/-- The left side of (11.16) is more than unit elastic: `E(x) > γ + 1` on the domain. -/
theorem rauchTrindadeLHSElasticity_gt {γ k x : ℝ} (hγ : 0 < γ) (h : rauchTrindadeDomain γ k x) :
    γ + 1 < rauchTrindadeLHSElasticity γ k x := by
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ h
  have hH := rauchTrindadeH_nonneg hu0 hu1 h.2
  have hm := h.2
  unfold rauchTrindadeLHSElasticity
  have : 0 < γ * x ^ (-γ) * (1 + x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ)))) /
    (x ^ (-γ) + 2 * k - 1) := by positivity
  linarith

/-- The derivative of `H(u) = (1 - u)(3 + u)/(2(u + 2k - 1))`:
`H'(u) = -(1 + u + H(u))/(u + 2k - 1)`. -/
theorem rauchTrindadeH_hasDerivAt {k u : ℝ} (hD : u + 2 * k - 1 ≠ 0) :
    HasDerivAt (rauchTrindadeH k) (-(1 + u + rauchTrindadeH k u) / (u + 2 * k - 1)) u := by
  have hN : HasDerivAt (fun v : ℝ => (1 - v) * (3 + v)) (-1 * (3 + u) + (1 - u) * 1) u :=
    ((hasDerivAt_id u).const_sub 1).mul ((hasDerivAt_id u).const_add 3)
  have hM : HasDerivAt (fun v : ℝ => 2 * (v + 2 * k - 1)) (2 * 1) u :=
    (((hasDerivAt_id u).add_const (2 * k)).sub_const 1).const_mul 2
  have h := hN.div hM (mul_ne_zero two_ne_zero hD)
  refine h.congr_deriv ?_
  unfold rauchTrindadeH
  field_simp
  ring

/-- Feenstra, (11.16), p. 404: on the domain, `ln LHS` is differentiable in `ln x` with derivative
`E(x)`. The derivative is two-sided, also at the corner `x = 1`. -/
theorem rauchTrindadeLHS_log_hasDerivAt {γ k x : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (h : rauchTrindadeDomain γ k x) :
    HasDerivAt (fun y => Real.log (rauchTrindadeLHS γ k (Real.exp y)))
      (rauchTrindadeLHSElasticity γ k x) (Real.log x) := by
  have hx := rauchTrindadeDomain_pos h
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ h
  have hH := rauchTrindadeH_nonneg hu0 hu1 h.2
  have hm := h.2
  have hexp : ∀ y : ℝ, Real.exp y ^ (-γ) = Real.exp (-γ * y) := fun y => by
    rw [← Real.exp_mul, mul_comm]
  have hux : Real.exp (-γ * Real.log x) = x ^ (-γ) := by rw [← hexp, Real.exp_log hx]
  have hu : HasDerivAt (fun y : ℝ => Real.exp (-γ * y)) (x ^ (-γ) * (-γ)) (Real.log x) := by
    have := ((hasDerivAt_id (Real.log x)).const_mul (-γ)).exp
    rw [id, hux] at this
    simpa using this
  have hHd : HasDerivAt (fun y : ℝ => 1 + rauchTrindadeH k (Real.exp (-γ * y)))
      (-(1 + x ^ (-γ) + rauchTrindadeH k (x ^ (-γ))) / (x ^ (-γ) + 2 * k - 1) *
        (x ^ (-γ) * (-γ))) (Real.log x) := by
    have h1 : HasDerivAt (rauchTrindadeH k)
        (-(1 + x ^ (-γ) + rauchTrindadeH k (x ^ (-γ))) / (x ^ (-γ) + 2 * k - 1))
        (Real.exp (-γ * Real.log x)) := by
      rw [hux]; exact rauchTrindadeH_hasDerivAt hm.ne'
    exact (h1.comp (Real.log x) hu).const_add 1
  have hne : 1 + rauchTrindadeH k (Real.exp (-γ * Real.log x)) ≠ 0 := by rw [hux]; positivity
  have hsum := ((hasDerivAt_id (Real.log x)).const_mul (γ + 1)).add (hHd.log hne)
  have hev1 : ∀ᶠ y in 𝓝 (Real.log x), 0 < Real.exp (-γ * y) + 2 * k - 1 := by
    refine ((hu.continuousAt.add_const (2 * k)).sub_const 1).eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hux]; exact hm
  have hev2 : ∀ᶠ y in 𝓝 (Real.log x), 0 < 1 + rauchTrindadeH k (Real.exp (-γ * y)) := by
    refine hHd.continuousAt.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [hux]; positivity
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev1, hev2] with y h1 h2
    rw [rauchTrindadeLHS_eq hk.ne' (by rw [hexp]; exact h1.ne'), hexp,
      Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos y) _).ne' h2.ne',
      Real.log_rpow (Real.exp_pos y), Real.log_exp]
    rfl
  · rw [hux]
    unfold rauchTrindadeLHSElasticity
    have : 1 + rauchTrindadeH k (x ^ (-γ)) ≠ 0 := by positivity
    have := hm.ne'
    field_simp
    ring

/-- Feenstra, Theorem (Rauch and Trindade 2003) (d), p. 404, derivative form with the derivative
proved to exist: if `xs(R)` solves (11.16) for every `R ≥ 1`, then for every `s₀ ≥ 0` the function
`s ↦ ln xs(e^s)` has at `s₀`, along `s ≥ 0`, the derivative `ε = 1/E(xs(e^{s₀}))`, and
`0 < ε < 1/(1 + γ)`. For `s₀ > 0` this is an ordinary two-sided derivative; at `s₀ = 0` (`L* = L`)
it is one-sided, since the model has `L* ≥ L`. Neither continuity nor differentiability of `xs` is
assumed. -/
theorem rauchTrindade_d_deriv_solved {γ k s₀ : ℝ} (hγ : 0 < γ) (hk : 0 < k) {xs : ℝ → ℝ}
    (hxs : ∀ R, 1 ≤ R → rauchTrindadeDomain γ k (xs R) ∧ rauchTrindadeLHS γ k (xs R) = R)
    (hs₀ : 0 ≤ s₀) :
    HasDerivWithinAt (fun s => Real.log (xs (Real.exp s)))
        (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) (Ici 0) s₀ ∧
      (0 < s₀ → HasDerivAt (fun s => Real.log (xs (Real.exp s)))
        (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) s₀) ∧
      0 < rauchTrindadeElasticity γ k (xs (Real.exp s₀)) ∧
      rauchTrindadeElasticity γ k (xs (Real.exp s₀)) < 1 / (1 + γ) := by
  have hR : ∀ s, 0 ≤ s → 1 ≤ Real.exp s := fun s hs => Real.one_le_exp hs
  have hdom := (hxs _ (hR s₀ hs₀)).1
  have hE := rauchTrindadeLHSElasticity_gt hγ hdom
  have hE0 : 0 < rauchTrindadeLHSElasticity γ k (xs (Real.exp s₀)) := by linarith
  -- continuity from the arc bound of part (d)
  have hlip : ∀ s ∈ Ici (0 : ℝ),
      dist (Real.log (xs (Real.exp s))) (Real.log (xs (Real.exp s₀))) ≤
        1 / (1 + γ) * dist s s₀ := by
    intro s hs
    have key : ∀ a b, 0 ≤ a → a ≤ b →
        |Real.log (xs (Real.exp b)) - Real.log (xs (Real.exp a))| ≤ 1 / (1 + γ) * |b - a| := by
      intro a b ha hab
      obtain ⟨d1, d2⟩ := rauchTrindade_d hγ hk (Real.exp_le_exp.2 hab) (hxs _ (hR a ha))
        (hxs _ (hR b (ha.trans hab)))
      rw [Real.log_exp, Real.log_exp] at d2
      rw [abs_of_nonneg d1, abs_of_nonneg (sub_nonneg.2 hab)]
      calc _ ≤ (b - a) / (1 + γ) := d2
        _ = 1 / (1 + γ) * (b - a) := by ring
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s₀ s with h | h
    · exact key s₀ s hs₀ h
    · rw [abs_sub_comm, abs_sub_comm s]
      exact key s s₀ hs h
  have hcont : ContinuousWithinAt (fun s => Real.log (xs (Real.exp s))) (Ici 0) s₀ := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) (eventually_mem_nhdsWithin.mono hlip) ?_)
    have : Tendsto (fun s : ℝ => 1 / (1 + γ) * dist s s₀) (𝓝 s₀) (𝓝 (1 / (1 + γ) * 0)) :=
      ((tendsto_iff_dist_tendsto_zero.1 tendsto_id)).const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinv : ∀ s ∈ Ici (0 : ℝ),
      Real.log (rauchTrindadeLHS γ k (Real.exp (Real.log (xs (Real.exp s))))) = s := by
    intro s hs
    obtain ⟨h1, h2⟩ := hxs _ (hR s hs)
    rw [Real.exp_log (rauchTrindadeDomain_pos h1), h2, Real.log_exp]
  have hφ := rauchTrindadeLHS_log_hasDerivAt hγ hk hdom
  have hW : HasDerivWithinAt (fun s => Real.log (xs (Real.exp s)))
      (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) (Ici 0) s₀ := by
    have h := HasFDerivWithinAt.of_local_left_inverse (s := Ici (0 : ℝ)) (t := univ) (a := s₀)
      (f := fun y => Real.log (rauchTrindadeLHS γ k (Real.exp y)))
      (g := fun s => Real.log (xs (Real.exp s)))
      (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hE0.ne'))
      (by rw [nhdsWithin_univ]; exact hcont) hφ.hasFDerivAt.hasFDerivWithinAt hs₀
      (eventually_mem_nhdsWithin.mono hinv)
    refine h.hasDerivWithinAt.congr_deriv ?_
    simp [rauchTrindadeElasticity]
  refine ⟨hW, fun h0 => hW.hasDerivAt (Ici_mem_nhds h0), inv_pos.2 hE0, ?_⟩
  rw [rauchTrindadeElasticity, one_div]
  exact inv_strictAnti₀ (by linarith) (by linarith)

/-- Feenstra, Theorem (a) and (d), p. 404, existence form: (11.16) has a solution path `xs(R)`,
`R = L*/L ≥ 1`, unique by `rauchTrindade_a_ratio`, and `ln xs` is differentiable in `ln R` with
derivative in `(0, 1/(1 + γ))` at every `R ≥ 1` (one-sided at `R = 1`). -/
theorem rauchTrindade_d_deriv_solved_exists {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    ∃ xs : ℝ → ℝ,
      (∀ R, 1 ≤ R → rauchTrindadeDomain γ k (xs R) ∧ rauchTrindadeLHS γ k (xs R) = R) ∧
      ∀ s₀, 0 ≤ s₀ → HasDerivWithinAt (fun s => Real.log (xs (Real.exp s)))
          (rauchTrindadeElasticity γ k (xs (Real.exp s₀))) (Ici 0) s₀ ∧
        0 < rauchTrindadeElasticity γ k (xs (Real.exp s₀)) ∧
        rauchTrindadeElasticity γ k (xs (Real.exp s₀)) < 1 / (1 + γ) := by
  have hex : ∀ R, ∃ x, 1 ≤ R → rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = R := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨x, hx, -⟩ := rauchTrindade_a_ratio hγ hk hR
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose xs hxs using hex
  refine ⟨xs, hxs, fun s₀ hs₀ => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := rauchTrindade_d_deriv_solved hγ hk hxs hs₀
  exact ⟨h1, h3, h4⟩

/-- Feenstra, Theorem (d), p. 404, for the equilibrium wages: let `(w(s), w*(s))` be equilibria of
(11.14)–(11.15) at endowments with `ln(L*(s)/L(s)) = s`, for `s ≥ 0`. Then `ln(w/w*)` is
differentiable in `s` along `s ≥ 0`, with derivative in `(0, 1/(1 + γ))`. -/
theorem rauchTrindade_d_equilibrium_solved {b γ k s₀ : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    {L Ls w ws : ℝ → ℝ} (hL : ∀ s, 0 ≤ s → 0 < L s) (hLs : ∀ s, 0 ≤ s → Ls s = L s * Real.exp s)
    (heq : ∀ s, 0 ≤ s → rauchTrindadeEquilibrium b γ k (L s) (Ls s) (w s) (ws s))
    (hs₀ : 0 ≤ s₀) :
    ∃ ε, HasDerivWithinAt (fun s => Real.log (w s / ws s)) ε (Ici 0) s₀ ∧
      0 < ε ∧ ε < 1 / (1 + γ) := by
  have hxs : ∀ R, 1 ≤ R → rauchTrindadeDomain γ k (w (Real.log R) / ws (Real.log R)) ∧
      rauchTrindadeLHS γ k (w (Real.log R) / ws (Real.log R)) = R := by
    intro R hR
    have h0 : 0 ≤ Real.log R := Real.log_nonneg hR
    refine ⟨(heq _ h0).2.2.1, ?_⟩
    rw [equation_11_16 hk (hL _ h0) (heq _ h0), hLs _ h0, Real.exp_log (by linarith)]
    field_simp [(hL _ h0).ne']
  obtain ⟨h1, -, h3, h4⟩ := rauchTrindade_d_deriv_solved hγ hk hxs hs₀
  refine ⟨_, ?_, h3, h4⟩
  simpa only [Real.log_exp] using h1

/-! ### The elasticity as a function of `k` -/

/-- At `L* = L` (so `w = w*`) the elasticity of the relative wage is `1/(γ + 1 + γ/k)`. -/
theorem rauchTrindadeElasticity_one {γ k : ℝ} (hk : 0 < k) :
    rauchTrindadeElasticity γ k 1 = 1 / (γ + 1 + γ / k) := by
  unfold rauchTrindadeElasticity rauchTrindadeLHSElasticity rauchTrindadeH
  have h1 : 1 + 2 * k - 1 = 2 * k := by ring
  have h2 : γ * 1 * (1 + 1) / (2 * k) = γ / k := by field_simp; ring
  rw [Real.one_rpow, h1, sub_self, zero_mul, zero_div, add_zero, div_one, h2, one_div]

/-- On the solutions of (11.16) at `L*/L = R`, the elasticity `E(x)` of the left side depends on `k`
only through `x`: with `v = x^{-(γ+1)}`, it equals
`γ + 1 + 2γ (R v - 1 + x^{-γ} - x/R)/((1 - x^{-γ})(3 + x^{-γ}))`, for `x > 1`. -/
theorem rauchTrindadeLHSElasticity_eq {γ k R x : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hx1 : 1 < x)
    (h : rauchTrindadeDomain γ k x) (hR : rauchTrindadeLHS γ k x = R) :
    rauchTrindadeLHSElasticity γ k x = γ + 1 + 2 * γ * x ^ (-γ) *
      (R * x ^ (-(γ + 1)) - 1 + x ^ (-γ) - x / R) / ((1 - x ^ (-γ)) * (3 + x ^ (-γ))) := by
  have hx := rauchTrindadeDomain_pos h
  have hu0 := (rauchTrindadeDomain_u hγ h).1
  have hu1 := rauchTrindade_u_lt_one hγ hx1
  have hm := h.2
  have hH := rauchTrindadeH_pos hu0 hu1 hm
  rw [rauchTrindadeLHS_eq_of_domain hk h] at hR
  have hX : 0 < x ^ (γ + 1) := Real.rpow_pos_of_pos hx _
  have hXu := rauchTrindade_X_mul_u (γ := γ) hx
  have hHdef : rauchTrindadeH k (x ^ (-γ)) * (2 * (x ^ (-γ) + 2 * k - 1)) =
      (1 - x ^ (-γ)) * (3 + x ^ (-γ)) := by
    unfold rauchTrindadeH
    field_simp
  have hv : R * x ^ (-(γ + 1)) = 1 + rauchTrindadeH k (x ^ (-γ)) := by
    rw [Real.rpow_neg hx.le, ← hR]
    field_simp
  have hxR : x / R = x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ))) := by
    rw [← hR, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(1 + rauchTrindadeH k (x ^ (-γ))) * hXu
  unfold rauchTrindadeLHSElasticity
  rw [hv, hxR, ← hHdef]
  generalize rauchTrindadeH k (x ^ (-γ)) = H at hH
  generalize x ^ (-γ) = u at *
  have := hm.ne'
  field_simp
  ring

/-- Feenstra, Theorem (Rauch and Trindade 2003) (d), p. 404: the elasticity of `w/w*` in `L*/L` is
strictly increasing in `k`. For `k₁ < k₂` and solutions `x₁`, `x₂` of (11.16) at the same
`L*/L = R ≥ 1`, the elasticity at `(k₁, x₁)` is smaller than at `(k₂, x₂)`. By
`rauchTrindade_d_deriv_solved` these are the derivatives `d ln(w/w*)/d ln(L*/L)`. -/
theorem rauchTrindade_d_elasticity_strictMono_k {γ k₁ k₂ R x₁ x₂ : ℝ} (hγ : 0 < γ) (hk₁ : 0 < k₁)
    (hk : k₁ < k₂) (hR : 1 ≤ R)
    (h₁ : rauchTrindadeDomain γ k₁ x₁ ∧ rauchTrindadeLHS γ k₁ x₁ = R)
    (h₂ : rauchTrindadeDomain γ k₂ x₂ ∧ rauchTrindadeLHS γ k₂ x₂ = R) :
    rauchTrindadeElasticity γ k₁ x₁ < rauchTrindadeElasticity γ k₂ x₂ := by
  have hk₂ : 0 < k₂ := hk₁.trans hk
  unfold rauchTrindadeElasticity
  refine inv_strictAnti₀ (by linarith [rauchTrindadeLHSElasticity_gt hγ h₂.1]) ?_
  rcases hR.eq_or_lt with rfl | hR1
  · -- at `R = 1` both solutions are `x = 1`
    have hone : ∀ {k x}, 0 < k → rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = 1 →
        x = 1 := by
      intro k x hk0 hx
      refine (rauchTrindadeLHS_strictMonoOn hγ hk0).injOn hx.1 ⟨le_rfl, ?_⟩
        (hx.2.trans (rauchTrindadeLHS_one γ k).symm)
      rw [Real.one_rpow]; linarith
    rw [hone hk₁ h₁, hone hk₂ h₂]
    have e : ∀ k, 0 < k → rauchTrindadeLHSElasticity γ k 1 = γ + 1 + γ / k := by
      intro k hk0
      have := rauchTrindadeElasticity_one (γ := γ) hk0
      rwa [rauchTrindadeElasticity, one_div, inv_inj] at this
    rw [e _ hk₁, e _ hk₂]
    have := div_lt_div_of_pos_left hγ hk₁ hk
    linarith
  · have hx : x₁ < x₂ := rauchTrindade_c_ratio hγ hk₁ hk hR1 h₁ h₂
    have h1 : 1 < x₁ := by
      refine lt_of_le_of_ne h₁.1.1 fun h => ?_
      rw [← h, rauchTrindadeLHS_one] at h₁
      linarith [h₁.2]
    have h2 : 1 < x₂ := h1.trans hx
    rw [rauchTrindadeLHSElasticity_eq hγ hk₁ h1 h₁.1 h₁.2,
      rauchTrindadeLHSElasticity_eq hγ hk₂ h2 h₂.1 h₂.2]
    have hu := rauchTrindade_u_strictAnti hγ (by linarith) hx
    have hv : x₂ ^ (-(γ + 1)) < x₁ ^ (-(γ + 1)) :=
      rauchTrindade_u_strictAnti (by linarith) (by linarith) hx
    have hu1 := rauchTrindade_u_lt_one hγ h1
    have hu2 : 0 < x₂ ^ (-γ) := Real.rpow_pos_of_pos (by linarith) _
    have hR0 : 0 < R := by linarith
    have hxR : x₁ / R < x₂ / R := div_lt_div_of_pos_right hx hR0
    have hRv : R * x₂ ^ (-(γ + 1)) < R * x₁ ^ (-(γ + 1)) := mul_lt_mul_of_pos_left hv hR0
    -- the bracket is positive at `x₂`, since the elasticity exceeds `γ + 1`
    have hB2 : 0 < R * x₂ ^ (-(γ + 1)) - 1 + x₂ ^ (-γ) - x₂ / R := by
      have h := rauchTrindadeLHSElasticity_gt hγ h₂.1
      rw [rauchTrindadeLHSElasticity_eq hγ hk₂ h2 h₂.1 h₂.2] at h
      have hden : 0 < (1 - x₂ ^ (-γ)) * (3 + x₂ ^ (-γ)) := mul_pos (by linarith) (by linarith)
      have h' := (lt_div_iff₀ hden).1 (show 0 < 2 * γ * x₂ ^ (-γ) *
        (R * x₂ ^ (-(γ + 1)) - 1 + x₂ ^ (-γ) - x₂ / R) /
          ((1 - x₂ ^ (-γ)) * (3 + x₂ ^ (-γ))) by linarith)
      rw [zero_mul] at h'
      exact pos_of_mul_pos_right h' (by positivity)
    generalize x₁ ^ (-γ) = u₁ at *
    generalize x₂ ^ (-γ) = u₂ at *
    have hnum : 2 * γ * u₂ * (R * x₂ ^ (-(γ + 1)) - 1 + u₂ - x₂ / R) <
        2 * γ * u₁ * (R * x₁ ^ (-(γ + 1)) - 1 + u₁ - x₁ / R) :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left hu (by positivity)) (by linarith) (by positivity) hB2.le
    have hden1 : 0 < (1 - u₁) * (3 + u₁) := mul_pos (by linarith) (by linarith)
    have hden : (1 - u₁) * (3 + u₁) < (1 - u₂) * (3 + u₂) := by nlinarith
    have := div_lt_div₀ hnum hden.le (by linarith [mul_pos (mul_pos (mul_pos two_pos hγ) hu2) hB2])
      hden1
    linarith

/-- For `k < 1/2`, the elasticity of `w/w*` in `L*/L` at a solution of (11.16) with `L*/L = R` is
at most `2kR/(γ(1 - 2k))`. -/
theorem rauchTrindadeElasticity_le {γ k R x : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hk2 : k < 1 / 2)
    (h : rauchTrindadeDomain γ k x) (hR : rauchTrindadeLHS γ k x = R) :
    rauchTrindadeElasticity γ k x ≤ 2 * k * R / (γ * (1 - 2 * k)) := by
  have hx := rauchTrindadeDomain_pos h
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ h
  have hm := h.2
  have hH := rauchTrindadeH_nonneg hu0 hu1 hm
  have hR1 : 1 ≤ R := by
    rw [← hR, rauchTrindadeLHS_eq_of_domain hk h]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h.1 (by linarith)) (by linarith)
  have hc : 0 < 1 - 2 * k := by linarith
  have hlow : γ * (1 - 2 * k) / (2 * k * R) ≤ rauchTrindadeLHSElasticity γ k x := by
    have h1 : γ * (1 - 2 * k) / (2 * k * R) ≤ γ * (1 - 2 * k) / (2 * k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h2 : γ * (1 - 2 * k) / (2 * k) ≤ γ * x ^ (-γ) *
        (1 + x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ)))) / (x ^ (-γ) + 2 * k - 1) := by
      refine div_le_div₀ (by positivity) ?_ hm (by linarith)
      have h3 : γ * (1 - 2 * k) ≤ γ * x ^ (-γ) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
      have h4 : 0 ≤ x ^ (-γ) / (1 + rauchTrindadeH k (x ^ (-γ))) := by positivity
      nlinarith [mul_nonneg (mul_pos hγ hu0).le h4]
    unfold rauchTrindadeLHSElasticity
    linarith
  unfold rauchTrindadeElasticity
  rw [← inv_div]
  exact inv_anti₀ (by positivity) hlow

/-- Feenstra, Theorem (d), limit, p. 404, derivative form: for fixed `L*/L = R` the elasticity of
`w/w*` in `L*/L` tends to `0` as `k → 0⁺` along the solutions of (11.16). -/
theorem rauchTrindade_d_elasticity_limit {γ R : ℝ} (hγ : 0 < γ) {xs : ℝ → ℝ}
    (hxs : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs k) ∧ rauchTrindadeLHS γ k (xs k) = R) :
    Tendsto (fun k => rauchTrindadeElasticity γ k (xs k)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun k : ℝ => 2 * k * R / (γ * (1 - 2 * k))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ => 2 * k * R / (γ * (1 - 2 * k))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hγ.ne')
    have := hc.tendsto
    simp only [mul_zero, zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ k < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk using hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hxs] with k hk
    exact inv_nonneg.2 (by linarith [rauchTrindadeLHSElasticity_gt hγ hk.1])
  · filter_upwards [hxs, hsmall] with k hk hk'
    exact rauchTrindadeElasticity_le hγ hk'.1 hk'.2 hk.1 hk.2

/-- Non-vacuity of the solved theorem, at the corner: with `γ = 1`, `k = 1` the relative wage
solving (11.16) exists for all `L*/L ≥ 1`, and at `L* = L` its one-sided elasticity is
`1/3 < 1/2`. -/
theorem rauchTrindade_d_deriv_solved_instance :
    ∃ xs : ℝ → ℝ, (∀ R, 1 ≤ R → rauchTrindadeDomain 1 1 (xs R) ∧
        rauchTrindadeLHS 1 1 (xs R) = R) ∧
      HasDerivWithinAt (fun s => Real.log (xs (Real.exp s))) (1 / 3) (Ici 0) 0 := by
  obtain ⟨xs, hxs, hd⟩ := rauchTrindade_d_deriv_solved_exists one_pos one_pos
  refine ⟨xs, hxs, ((hd 0 le_rfl).1).congr_deriv ?_⟩
  have h1 := hxs 1 le_rfl
  have hx : xs 1 = 1 := by
    refine (rauchTrindadeLHS_strictMonoOn one_pos one_pos).injOn h1.1 ⟨le_rfl, ?_⟩
      (h1.2.trans (rauchTrindadeLHS_one 1 1).symm)
    rw [Real.one_rpow]; norm_num
  rw [Real.exp_zero, hx, rauchTrindadeElasticity_one one_pos]
  norm_num

end Feenstra.Multinationals
