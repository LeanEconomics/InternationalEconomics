/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.ThirdMarketPaths

/-!
# Export subsidies under Cournot duopoly: equilibrium paths without assuming differentiability
(Feenstra, Ch. 8, pp. 286–288 and the theorem of p. 291, part (a))

The results of `ThirdMarketCournot` with the differentiability of the equilibrium path
`(x(s), x*(s))` and of the foreign reaction curve `r*` proved. The foreign reaction curve is no
longer a primitive: the foreign first-order condition is.

* In terms of marginal profits `Φ` (home) and `G` (foreign): `thirdMarketCournot_dx_ds_solved`,
  `thirdMarketCournot_dx_ds_exists`, `thirdMarketCournot_equilibrium_dx_ds_solved`,
  `thirdMarket_path_hasDerivAt_solved`, `thirdMarketCournot_welfare_hasDerivAt_solved`,
  `thirdMarketCournot_tangency_solved`.
* In terms of inverse demands and costs: `ThirdMarketCournot` (the data), its `Regular` conditions
  (smoothness, second-order conditions, stability on a range `D × E` of sales) and
  `ThirdMarketCournot.IsNash` (each firm maximises profit); `ThirdMarketCournot.isNash_iff` says
  that Nash equilibria are the solutions of the two first-order conditions.
* `branderSpencer_cournot_solved`: along any path of Nash equilibria a small subsidy raises home
  welfare. `branderSpencer_cournot_exists`: the same from one free-trade Nash equilibrium.
* Instances: `branderSpencer_cournot_solved_example` (linear demand, constant marginal cost) and
  `branderSpencer_cournot_exists_example` (cubic costs, `dx/ds = 4/15`, `dx*/ds = -1/15`).
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology Set
open Feenstra.TariffsDumping Feenstra.TwoSectorModels

/-- Feenstra p. 287, `dx/ds = -1/πₓₓ > 0`, with the differentiability of the path proved: if the
second-order condition `φ' < 0` holds on the open interval `D` and `x(s) ∈ D` solves
`φ(x) + s = 0` near `s₀`, then `x` is differentiable at `s₀`. -/
theorem thirdMarketCournot_dx_ds_solved {φ φ' x : ℝ → ℝ} {D : Set ℝ} {s0 : ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hφ : ∀ a ∈ D, HasDerivAt φ (φ' a) a) (hsoc : ∀ a ∈ D, φ' a < 0)
    (hfoc : ∀ᶠ s in 𝓝 s0, x s ∈ D ∧ φ (x s) + s = 0) :
    HasDerivAt x (-1 / φ' (x s0)) s0 ∧ 0 < -1 / φ' (x s0) := by
  have h0 := hfoc.self_of_nhds.1
  refine ⟨separablePath_hasDerivAt_of_strictAntiOn (s := fun s => -s) (hDo.mem_nhds h0)
    (strictAntiOn_of_hasDerivAt_neg hDc hφ hsoc) (hfoc.mono fun s hs => hs.1)
    (hfoc.mono fun s hs => by linarith [hs.2]) (hφ _ h0) (hasDerivAt_neg s0) (hsoc _ h0).ne,
    div_pos_of_neg_of_neg (by norm_num) (hsoc _ h0)⟩

/-- Existence of the path of `thirdMarketCournot_dx_ds_solved` near a best response `x₀` at `s₀`,
and its uniqueness in `D`. -/
theorem thirdMarketCournot_dx_ds_exists {φ φ' : ℝ → ℝ} {D : Set ℝ} {s0 x0 : ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hφ : ∀ a ∈ D, HasDerivAt φ (φ' a) a) (hsoc : ∀ a ∈ D, φ' a < 0)
    (hx0 : x0 ∈ D) (h0 : φ x0 + s0 = 0) :
    ∃ x : ℝ → ℝ, x s0 = x0 ∧ (∀ᶠ s in 𝓝 s0, x s ∈ D ∧ φ (x s) + s = 0) ∧
      HasDerivAt x (-1 / φ' x0) s0 ∧ ∀ᶠ s in 𝓝 s0, ∀ a ∈ D, φ a + s = 0 → a = x s := by
  obtain ⟨x, h1, h2, h3, h4⟩ := separableAntitonePath_exists (s := fun s => -s) hDo
    (strictAntiOn_of_hasDerivAt_neg hDc hφ hsoc)
    (fun a ha => (hφ a ha).continuousAt.continuousWithinAt) hx0 (by linarith) (hφ _ hx0)
    (hsoc _ hx0).ne (hasDerivAt_neg s0)
  exact ⟨x, h1, h2.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩, h3,
    h4.mono fun s hs a ha he => hs a ha (by linarith)⟩

/-- Feenstra pp. 286–287, the equilibrium response to the subsidy, with the differentiability of
the path and of the foreign reaction curve proved. On open intervals `D`, `E` of sales let both
second-order conditions and stability `r' r*' < 1` hold, where `r' = -Φ_{x*}/Φ_x` and
`r*' = -G_x/G_{x*}`, and let the foreign firm have a best response in `E` to each `x ∈ D`. If
`(x(s), x*(s)) ∈ D × E` solves `Φ + s = 0` (8.27) and the foreign first-order condition `G = 0` near
`s = 0`, then `dx/ds = -1/(πₓₓ(1 - r' r*')) > 0` and `dx*/ds = r*' dx/ds`. -/
theorem thirdMarketCournot_equilibrium_dx_ds_solved {Φ G : ℝ × ℝ → ℝ}
    {Φ' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {x xs : ℝ → ℝ} {rs' x' : ℝ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hΦ : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt Φ (Φ' (a, b)) (a, b))
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsoc : ∀ a ∈ D, ∀ b ∈ E, Φ' (a, b) (1, 0) < 0)
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hstab : ∀ a ∈ D, ∀ b ∈ E, -Φ' (a, b) (0, 1) / Φ' (a, b) (1, 0) *
      (-G' (a, b) (1, 0) / G' (a, b) (0, 1)) < 1)
    (hbr : ∀ a ∈ D, ∃ b ∈ E, G (a, b) = 0)
    (hfoc : ∀ᶠ s in 𝓝 0, (x s ∈ D ∧ xs s ∈ E) ∧ Φ (x s, xs s) + s = 0 ∧ G (x s, xs s) = 0)
    (hrs' : rs' = -G' (x 0, xs 0) (1, 0) / G' (x 0, xs 0) (0, 1))
    (hx' : x' = -1 / (Φ' (x 0, xs 0) (1, 0) *
      (1 - -Φ' (x 0, xs 0) (0, 1) / Φ' (x 0, xs 0) (1, 0) * rs'))) :
    HasDerivAt x x' 0 ∧ 0 < x' ∧ HasDerivAt xs (rs' * x') 0 := by
  have h0 := hfoc.self_of_nhds.1
  have ha := hsoc _ h0.1 _ h0.2
  have hd := hsocs _ h0.1 _ h0.2
  have hst := hstab _ h0.1 _ h0.2
  obtain ⟨h1, h2⟩ := thirdMarket_equilibriumPath_hasDerivAt (X := fun _ => 1)
    (X' := fun _ => 0) hDo hDc hEo hEc hΦ (fun a _ b _ => hasFDerivAt_const 1 (a, b)) hG hsocs
    (Eventually.of_forall fun s a ha b hb => by
      simpa using (thirdMarket_stability_iff (hsoc a ha b hb) (hsocs a ha b hb)).1
        (hstab a ha b hb)) hbr (by simpa using hfoc)
  have hΔ := (thirdMarket_stability_iff ha hd).1 hst
  rw [← hrs'] at hst h2
  have he : -(G' (x 0, xs 0) (0, 1) * 1) / ((Φ' (x 0, xs 0) (1, 0) + 0 *
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0)) * G' (x 0, xs 0) (0, 1) - (Φ' (x 0, xs 0) (0, 1) + 0 *
      (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 1)) * G' (x 0, xs 0) (1, 0)) = x' := by
    have hb : Φ' (x 0, xs 0) (1, 0) * (1 - -Φ' (x 0, xs 0) (0, 1) / Φ' (x 0, xs 0) (1, 0) * rs') =
        (Φ' (x 0, xs 0) (1, 0) * G' (x 0, xs 0) (0, 1) -
          Φ' (x 0, xs 0) (0, 1) * G' (x 0, xs 0) (1, 0)) / G' (x 0, xs 0) (0, 1) := by
      rw [hrs']
      have := ha.ne
      have := hd.ne
      field_simp
    rw [hx', hb, div_div_eq_mul_div]
    simp
  rw [he] at h1 h2
  refine ⟨h1, ?_, h2⟩
  rw [hx']
  exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos ha (by linarith))

/-- The equilibrium path `s ↦ (x(s), x*(s))` has derivative `(x', r*' x')`, with the
differentiability of the path and of the reaction curve proved
(hypotheses of `thirdMarketCournot_equilibrium_dx_ds_solved`). -/
theorem thirdMarket_path_hasDerivAt_solved {Φ G : ℝ × ℝ → ℝ}
    {Φ' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {x xs : ℝ → ℝ} {rs' x' : ℝ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hΦ : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt Φ (Φ' (a, b)) (a, b))
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsoc : ∀ a ∈ D, ∀ b ∈ E, Φ' (a, b) (1, 0) < 0)
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hstab : ∀ a ∈ D, ∀ b ∈ E, -Φ' (a, b) (0, 1) / Φ' (a, b) (1, 0) *
      (-G' (a, b) (1, 0) / G' (a, b) (0, 1)) < 1)
    (hbr : ∀ a ∈ D, ∃ b ∈ E, G (a, b) = 0)
    (hfoc : ∀ᶠ s in 𝓝 0, (x s ∈ D ∧ xs s ∈ E) ∧ Φ (x s, xs s) + s = 0 ∧ G (x s, xs s) = 0)
    (hrs' : rs' = -G' (x 0, xs 0) (1, 0) / G' (x 0, xs 0) (0, 1))
    (hx' : x' = -1 / (Φ' (x 0, xs 0) (1, 0) *
      (1 - -Φ' (x 0, xs 0) (0, 1) / Φ' (x 0, xs 0) (1, 0) * rs'))) :
    HasDerivAt (fun s => (x s, xs s)) (x', rs' * x') 0 := by
  obtain ⟨h1, -, h2⟩ := thirdMarketCournot_equilibrium_dx_ds_solved hDo hDc hEo hEc hΦ hG hsoc
    hsocs hstab hbr hfoc hrs' hx'
  exact h1.prodMk h2

/-- Feenstra p. 288, `dW/ds = π_{x*} r*' dx/ds` at `s = 0`, with the differentiability of the path
and of the reaction curve proved. The home first-order condition at `s = 0` is
`π_x = Φ(x(0), x*(0)) = 0`. -/
theorem thirdMarketCournot_welfare_hasDerivAt_solved {π Φ G : ℝ × ℝ → ℝ} {π' : ℝ × ℝ →L[ℝ] ℝ}
    {Φ' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {x xs : ℝ → ℝ} {rs' x' : ℝ}
    (hπ : HasFDerivAt π π' (x 0, xs 0)) (hpartial : π' (1, 0) = Φ (x 0, xs 0))
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hΦ : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt Φ (Φ' (a, b)) (a, b))
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsoc : ∀ a ∈ D, ∀ b ∈ E, Φ' (a, b) (1, 0) < 0)
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hstab : ∀ a ∈ D, ∀ b ∈ E, -Φ' (a, b) (0, 1) / Φ' (a, b) (1, 0) *
      (-G' (a, b) (1, 0) / G' (a, b) (0, 1)) < 1)
    (hbr : ∀ a ∈ D, ∃ b ∈ E, G (a, b) = 0)
    (hfoc : ∀ᶠ s in 𝓝 0, (x s ∈ D ∧ xs s ∈ E) ∧ Φ (x s, xs s) + s = 0 ∧ G (x s, xs s) = 0)
    (hrs' : rs' = -G' (x 0, xs 0) (1, 0) / G' (x 0, xs 0) (0, 1))
    (hx' : x' = -1 / (Φ' (x 0, xs 0) (1, 0) *
      (1 - -Φ' (x 0, xs 0) (0, 1) / Φ' (x 0, xs 0) (1, 0) * rs'))) :
    HasDerivAt (fun s => π (x s, xs s)) (π' (0, 1) * rs' * x') 0 := by
  have hc := thirdMarket_path_hasDerivAt_solved hDo hDc hEo hEc hΦ hG hsoc hsocs hstab hbr hfoc
    hrs' hx'
  have h := hπ.comp_hasDerivAt (x := 0) (f := fun s => (x s, xs s)) hc
  have h0 : π' (1, 0) = 0 := by
    rw [hpartial]
    simpa using hfoc.self_of_nhds.2.1
  refine h.congr_deriv ?_
  rw [thirdMarket_clm_apply, h0]
  ring

/-- Feenstra p. 288, Figure 8.9, the tangency at the optimal subsidy, with the differentiability of
the foreign reaction curve proved: `r*(x) ∈ E` solves the foreign first-order condition `G = 0` for
`x ∈ D`, the foreign second-order condition holds on `D × E`, and `x̂ ∈ D` is a local maximum of
the leader's welfare `π(x, r*(x))`. Then the slope `-π_x/π_{x*}` of the iso-welfare contour equals
the slope `-G_x/G_{x*}` of the foreign reaction curve. -/
theorem thirdMarketCournot_tangency_solved {π G : ℝ × ℝ → ℝ} {π' : ℝ × ℝ →L[ℝ] ℝ}
    {G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {rs : ℝ → ℝ} {xh : ℝ} (hDo : IsOpen D)
    (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hrs : ∀ a ∈ D, rs a ∈ E ∧ G (a, rs a) = 0) (hxh : xh ∈ D)
    (hmax : IsLocalMax (fun x => π (x, rs x)) xh) (hπ : HasFDerivAt π π' (xh, rs xh))
    (hne : π' (0, 1) ≠ 0) :
    HasDerivAt rs (-G' (xh, rs xh) (1, 0) / G' (xh, rs xh) (0, 1)) xh ∧
      -π' (1, 0) / π' (0, 1) = -G' (xh, rs xh) (1, 0) / G' (xh, rs xh) (0, 1) := by
  have h := thirdMarket_reaction_hasDerivAt hDo hEo hEc hG hsocs hrs hxh
  exact ⟨h, (thirdMarketCournot_tangency hmax hπ h hne).2⟩

/-- Data of the Cournot duopoly in a third market, Feenstra pp. 286–287: home inverse demand
`p(x, x*)` with partial derivatives `p1 = pₓ`, `p2 = p_{x*}`, `p11 = pₓₓ`, `p12 = p_{xx*}`; foreign
inverse demand `ps = p*(x, x*)` with partials `ps1`, `ps2` and `ps21`, `ps22` those of `ps2`; costs
with first and second derivatives; and open ranges `D`, `E` of home and foreign sales. -/
structure ThirdMarketCournot where
  p : ℝ → ℝ → ℝ
  p1 : ℝ → ℝ → ℝ
  p2 : ℝ → ℝ → ℝ
  p11 : ℝ → ℝ → ℝ
  p12 : ℝ → ℝ → ℝ
  C : ℝ → ℝ
  dC : ℝ → ℝ
  d2C : ℝ → ℝ
  ps : ℝ → ℝ → ℝ
  ps1 : ℝ → ℝ → ℝ
  ps2 : ℝ → ℝ → ℝ
  ps21 : ℝ → ℝ → ℝ
  ps22 : ℝ → ℝ → ℝ
  Cs : ℝ → ℝ
  dCs : ℝ → ℝ
  d2Cs : ℝ → ℝ
  D : Set ℝ
  E : Set ℝ

/-- Home marginal profit without subsidy, the left side of (8.25): `p + x pₓ - C'(x)`. -/
def ThirdMarketCournot.homeMarginal (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  M.p x xs + x * M.p1 x xs - M.dC x

/-- `πₓₓ = 2pₓ + x pₓₓ - C''`, Feenstra p. 286. -/
def ThirdMarketCournot.homeOwn (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  2 * M.p1 x xs + x * M.p11 x xs - M.d2C x

/-- `π_{xx*} = p_{x*} + x p_{xx*}`. -/
def ThirdMarketCournot.homeCross (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  M.p2 x xs + x * M.p12 x xs

/-- Foreign profit `p*(x, x*) x* - C*(x*)`. -/
def ThirdMarketCournot.foreignProfit (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  M.ps x xs * xs - M.Cs xs

/-- Foreign marginal profit `p* + x* p*_{x*} - C*'(x*)`. -/
def ThirdMarketCournot.foreignMarginal (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  M.ps x xs + xs * M.ps2 x xs - M.dCs xs

/-- `π*_{x*x*} = 2p*_{x*} + x* p*_{x*x*} - C*''`. -/
def ThirdMarketCournot.foreignOwn (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  2 * M.ps2 x xs + xs * M.ps22 x xs - M.d2Cs xs

/-- `π*_{x*x} = p*_x + x* p*_{x*x}`; negative iff the foreign reaction curve slopes down. -/
def ThirdMarketCournot.foreignCross (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  M.ps1 x xs + xs * M.ps21 x xs

/-- The determinant `πₓₓ π*_{x*x*} - π_{xx*} π*_{x*x}`; it is positive iff `r' r*' < 1` (the home
reaction curve cuts the foreign one from above, Feenstra p. 286), by `thirdMarket_stability_iff`. -/
def ThirdMarketCournot.stability (M : ThirdMarketCournot) (x xs : ℝ) : ℝ :=
  M.homeOwn x xs * M.foreignOwn x xs - M.homeCross x xs * M.foreignCross x xs

/-- Smoothness of demands and costs, both second-order conditions, and stability, on the range
`D × E` of sales. -/
structure ThirdMarketCournot.Regular (M : ThirdMarketCournot) : Prop where
  isOpen_home : IsOpen M.D
  convex_home : Convex ℝ M.D
  isOpen_foreign : IsOpen M.E
  convex_foreign : Convex ℝ M.E
  demand : ThirdMarketSmoothOn M.p M.p1 M.p2 M.D M.E
  demand_own : ThirdMarketSmoothOn M.p1 M.p11 M.p12 M.D M.E
  demands : ThirdMarketSmoothOn M.ps M.ps1 M.ps2 M.D M.E
  demands_own : ThirdMarketSmoothOn M.ps2 M.ps21 M.ps22 M.D M.E
  cost : ∀ a ∈ M.D, HasDerivAt M.C (M.dC a) a
  cost2 : ∀ a ∈ M.D, HasDerivAt M.dC (M.d2C a) a
  costs : ∀ b ∈ M.E, HasDerivAt M.Cs (M.dCs b) b
  costs2 : ∀ b ∈ M.E, HasDerivAt M.dCs (M.d2Cs b) b
  soc : ∀ a ∈ M.D, ∀ b ∈ M.E, M.homeOwn a b < 0
  socs : ∀ a ∈ M.D, ∀ b ∈ M.E, M.foreignOwn a b < 0
  stable : ∀ a ∈ M.D, ∀ b ∈ M.E, 0 < M.stability a b

/-- Cournot–Nash equilibrium with export subsidy `s`, on the ranges `D`, `E` of sales: each firm's
sales maximise its profit given the other's (home profit is (8.26)). -/
def ThirdMarketCournot.IsNash (M : ThirdMarketCournot) (s x xs : ℝ) : Prop :=
  (x ∈ M.D ∧ xs ∈ M.E) ∧
    (∀ a ∈ M.D, thirdMarketCournotProfit M.p M.C s a xs ≤ thirdMarketCournotProfit M.p M.C s x xs) ∧
    ∀ b ∈ M.E, M.foreignProfit x b ≤ M.foreignProfit x xs

/-- The home marginal profit is differentiable with partials `πₓₓ`, `π_{xx*}`. -/
theorem ThirdMarketCournot.Regular.home_smooth {M : ThirdMarketCournot} (H : M.Regular) :
    ThirdMarketSmoothOn M.homeMarginal M.homeOwn M.homeCross M.D M.E := by
  intro a ha b hb
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b))
  have h := ((H.demand a ha b hb).add (hfst.mul (H.demand_own a ha b hb))).sub
    ((H.cost2 a ha).comp_hasFDerivAt (a, b) hfst)
  refine h.congr_fderiv ?_
  ext
  · simp [ThirdMarketCournot.homeOwn]
    ring
  · simp [ThirdMarketCournot.homeCross]

/-- The foreign marginal profit is differentiable with partials `π*_{x*x}`, `π*_{x*x*}`. -/
theorem ThirdMarketCournot.Regular.foreign_smooth {M : ThirdMarketCournot} (H : M.Regular) :
    ThirdMarketSmoothOn M.foreignMarginal M.foreignCross M.foreignOwn M.D M.E := by
  intro a ha b hb
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b))
  have h := ((H.demands a ha b hb).add (hsnd.mul (H.demands_own a ha b hb))).sub
    ((H.costs2 b hb).comp_hasFDerivAt (a, b) hsnd)
  refine h.congr_fderiv ?_
  ext
  · simp [ThirdMarketCournot.foreignCross]
  · simp [ThirdMarketCournot.foreignOwn]
    ring

/-- The foreign firm's best responses in `E` are the solutions of its first-order condition. -/
theorem ThirdMarketCournot.Regular.foreign_max_iff {M : ThirdMarketCournot} (H : M.Regular)
    {x xs : ℝ} (hx : x ∈ M.D) (hxs : xs ∈ M.E) :
    (∀ b ∈ M.E, M.foreignProfit x b ≤ M.foreignProfit x xs) ↔ M.foreignMarginal x xs = 0 := by
  refine thirdMarket_max_iff (f' := fun b => M.foreignMarginal x b)
    (f'' := fun b => M.foreignOwn x b) H.isOpen_foreign H.convex_foreign (fun b hb => ?_)
    (fun b hb => (H.foreign_smooth.partials hx hb).2) (fun b hb => H.socs x hx b hb) hxs
  have h := ((H.demands.partials hx hb).2.mul (hasDerivAt_id b)).sub (H.costs b hb)
  refine h.congr_deriv ?_
  simp only [id, ThirdMarketCournot.foreignMarginal]
  ring

/-- Feenstra (8.27), p. 287, and its foreign counterpart: under the second-order conditions the
Nash equilibria are the solutions of the two first-order conditions
`p + s + x pₓ - C' = 0` and `p* + x* p*_{x*} - C*' = 0`. -/
theorem ThirdMarketCournot.isNash_iff {M : ThirdMarketCournot} (H : M.Regular) {s x xs : ℝ} :
    M.IsNash s x xs ↔ (x ∈ M.D ∧ xs ∈ M.E) ∧ M.homeMarginal x xs + s = 0 ∧
      M.foreignMarginal x xs = 0 := by
  refine and_congr_right fun ⟨hx, hxs⟩ => and_congr ?_ (H.foreign_max_iff hx hxs)
  refine thirdMarket_max_iff (f' := fun a => M.homeMarginal a xs + s)
    (f'' := fun a => M.homeOwn a xs) H.isOpen_home H.convex_home (fun a ha => ?_)
    (fun a ha => (H.home_smooth.partials ha hxs).1.add_const s) (fun a ha => H.soc a ha xs hxs) hx
  have h := (((H.demand.partials ha hxs).1.add_const s).mul (hasDerivAt_id a)).sub (H.cost a ha)
  refine h.congr_deriv ?_
  simp only [id, ThirdMarketCournot.homeMarginal]
  ring

/-- Welfare (8.28) as a function of `(x, x*)`: its partials are the home marginal profit and
`x p_{x*}`. -/
theorem ThirdMarketCournot.Regular.welfare_hasFDerivAt {M : ThirdMarketCournot} (H : M.Regular)
    {x xs : ℝ} (hx : x ∈ M.D) (hxs : xs ∈ M.E) :
    HasFDerivAt (fun v : ℝ × ℝ => thirdMarketCournotProfit M.p M.C 0 v.1 v.2)
      (M.homeMarginal x xs • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (x * M.p2 x xs) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, xs) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, xs))
  have h := (((H.demand x hx xs hxs).add_const 0).mul hfst).sub
    ((H.cost x hx).comp_hasFDerivAt (x, xs) hfst)
  refine h.congr_fderiv ?_
  ext
  · simp [ThirdMarketCournot.homeMarginal]
  · simp

/-- **Theorem (Brander and Spencer 1985), part (a)**, Feenstra p. 291, from primitives and
equilibrium only. Let demands and costs satisfy the second-order conditions and stability on the
range `D × E` of sales (`ThirdMarketCournot.Regular`), let the foreign firm have a best response in
`E` to every `x ∈ D`, and let `(x(s), x*(s))` be a Nash equilibrium for each subsidy `s` near `0`.
If at free trade `x > 0`, `p_{x*} < 0` and the foreign reaction curve slopes down
(`p*_x + x* p*_{x*x} < 0`), then `x` rises and `x*` falls with the subsidy, and a small subsidy
raises home welfare (8.28). Neither continuity nor differentiability of the path or of the reaction
curves is assumed. -/
theorem branderSpencer_cournot_solved {M : ThirdMarketCournot} (H : M.Regular) {x xs : ℝ → ℝ}
    (hbr : ∀ a ∈ M.D, ∃ b ∈ M.E, ∀ b' ∈ M.E, M.foreignProfit a b' ≤ M.foreignProfit a b)
    (hN : ∀ᶠ s in 𝓝 0, M.IsNash s (x s) (xs s)) (hx0 : 0 < x 0) (hp2 : M.p2 (x 0) (xs 0) < 0)
    (hdown : M.foreignCross (x 0) (xs 0) < 0) :
    (HasDerivAt x (-M.foreignOwn (x 0) (xs 0) / M.stability (x 0) (xs 0)) 0 ∧
        0 < -M.foreignOwn (x 0) (xs 0) / M.stability (x 0) (xs 0)) ∧
      (HasDerivAt xs (M.foreignCross (x 0) (xs 0) / M.stability (x 0) (xs 0)) 0 ∧
        M.foreignCross (x 0) (xs 0) / M.stability (x 0) (xs 0) < 0) ∧
      ∃ ε > 0, ∀ s, 0 < s → s < ε →
        thirdMarketCournotWelfare M.p M.C 0 (x 0) (xs 0) <
          thirdMarketCournotWelfare M.p M.C s (x s) (xs s) := by
  have hfoc := hN.mono fun s hs => (ThirdMarketCournot.isNash_iff H).1 hs
  obtain ⟨⟨hD, hE⟩, h0, -⟩ := hfoc.self_of_nhds
  have hst := H.stable _ hD _ hE
  have hso := H.socs _ hD _ hE
  obtain ⟨h1, h2⟩ := thirdMarket_smoothPath_hasDerivAt (s₀ := 0)
    (Δ := M.stability (x 0) (xs 0)) H.isOpen_home
    H.convex_home H.isOpen_foreign H.convex_foreign H.home_smooth
    (thirdMarketSmoothOn_const 1 M.D M.E) H.foreign_smooth H.socs
    (Eventually.of_forall fun s a ha b hb => by
      simpa [ThirdMarketCournot.stability] using H.stable a ha b hb)
    (fun a ha => by
      obtain ⟨b, hb, h⟩ := hbr a ha
      exact ⟨b, hb, (H.foreign_max_iff ha hb).1 h⟩)
    (by simpa using hfoc) (by simp [ThirdMarketCournot.stability])
  rw [mul_one] at h1 h2
  have hneg : M.foreignCross (x 0) (xs 0) / M.stability (x 0) (xs 0) < 0 :=
    div_neg_of_neg_of_pos hdown hst
  refine ⟨⟨h1, div_pos (by linarith) hst⟩, ⟨h2, hneg⟩, ?_⟩
  have hW := H.welfare_hasFDerivAt hD hE
  rw [add_zero] at h0
  rw [h0] at hW
  obtain ⟨ε, hε, h3, -⟩ := thirdMarket_local_increase
    (thirdMarket_welfarePath_hasDerivAt hW h1 h2)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx0 hp2) hneg)
  refine ⟨ε, hε, fun s hs hsε => ?_⟩
  rw [equation_8_28, equation_8_28]
  exact h3 s hs (by linarith)

/-- **Theorem (Brander and Spencer 1985), part (a)**, Feenstra p. 291, from one free-trade Nash
equilibrium `(x₀, x₀*)` only: with demands and costs as in `branderSpencer_cournot_solved` (the
foreign best responses need not be assumed to exist), a path of Nash equilibria exists for
subsidies near `0`, it is the only one with home sales within `δ` of `x₀`, home sales rise, foreign
sales fall, and a small subsidy raises home welfare. -/
theorem branderSpencer_cournot_exists {M : ThirdMarketCournot} (H : M.Regular) {x0 xs0 : ℝ}
    (h0 : M.IsNash 0 x0 xs0) (hx0 : 0 < x0) (hp2 : M.p2 x0 xs0 < 0)
    (hdown : M.foreignCross x0 xs0 < 0) :
    ∃ x xs : ℝ → ℝ, x 0 = x0 ∧ xs 0 = xs0 ∧ (∀ᶠ s in 𝓝 0, M.IsNash s (x s) (xs s)) ∧
      (∃ δ > 0, ∀ᶠ s in 𝓝 0, ∀ a b, |a - x0| < δ → M.IsNash s a b → a = x s ∧ b = xs s) ∧
      (HasDerivAt x (-M.foreignOwn x0 xs0 / M.stability x0 xs0) 0 ∧
        0 < -M.foreignOwn x0 xs0 / M.stability x0 xs0) ∧
      (HasDerivAt xs (M.foreignCross x0 xs0 / M.stability x0 xs0) 0 ∧
        M.foreignCross x0 xs0 / M.stability x0 xs0 < 0) ∧
      ∃ ε > 0, ∀ s, 0 < s → s < ε →
        thirdMarketCournotWelfare M.p M.C 0 (x 0) (xs 0) <
          thirdMarketCournotWelfare M.p M.C s (x s) (xs s) := by
  obtain ⟨⟨hD, hE⟩, e1, e2⟩ := (ThirdMarketCournot.isNash_iff H).1 h0
  have hstab : ∀ᶠ s : ℝ in 𝓝 0, ∀ a ∈ M.D, ∀ b ∈ M.E,
      0 < (M.homeOwn a b + s * 0) * M.foreignOwn a b -
        (M.homeCross a b + s * 0) * M.foreignCross a b :=
    Eventually.of_forall fun s a ha b hb => by
      simpa [ThirdMarketCournot.stability] using H.stable a ha b hb
  obtain ⟨δ, hδ, hsub, hbr, x, xs, hx, hxs, hfoc, huniq⟩ := thirdMarket_smoothPath_exists
    (s₀ := 0) H.isOpen_home H.isOpen_foreign H.convex_foreign H.home_smooth
    (thirdMarketSmoothOn_const 1 M.D M.E) H.foreign_smooth H.socs hstab hD hE (by simpa using e1) e2
  set M' : ThirdMarketCournot := { M with D := Ioo (x0 - δ) (x0 + δ) } with hM'
  have H' : M'.Regular :=
    { isOpen_home := isOpen_Ioo
      convex_home := convex_Ioo _ _
      isOpen_foreign := H.isOpen_foreign
      convex_foreign := H.convex_foreign
      demand := H.demand.mono hsub
      demand_own := H.demand_own.mono hsub
      demands := H.demands.mono hsub
      demands_own := H.demands_own.mono hsub
      cost := fun a ha => H.cost a (hsub ha)
      cost2 := fun a ha => H.cost2 a (hsub ha)
      costs := H.costs
      costs2 := H.costs2
      soc := fun a ha => H.soc a (hsub ha)
      socs := fun a ha => H.socs a (hsub ha)
      stable := fun a ha => H.stable a (hsub ha) }
  have key := branderSpencer_cournot_solved H' (x := x) (xs := xs)
    (fun a ha => by
      obtain ⟨b, hb, h⟩ := hbr a ha
      exact ⟨b, hb, (H'.foreign_max_iff ha hb).2 h⟩)
    (hfoc.mono fun s hs => (ThirdMarketCournot.isNash_iff H').2
      ⟨hs.1, (by simpa using hs.2.1 : M.homeMarginal (x s) (xs s) + s = 0), hs.2.2⟩)
    (by rwa [hx]) (by rwa [hx, hxs]) (by rwa [hx, hxs])
  have hN : ∀ᶠ s in 𝓝 0, M.IsNash s (x s) (xs s) := hfoc.mono fun s hs =>
    (ThirdMarketCournot.isNash_iff H).2 ⟨⟨hsub hs.1.1, hs.1.2⟩, by simpa using hs.2.1, hs.2.2⟩
  refine ⟨x, xs, hx, hxs, hN, ⟨δ, hδ, huniq.mono fun s hs a b ha hab => ?_⟩, ?_⟩
  · obtain ⟨⟨-, hb⟩, e3, e4⟩ := (ThirdMarketCournot.isNash_iff H).1 hab
    rw [abs_lt] at ha
    exact hs a ⟨by linarith, by linarith⟩ b hb (by simpa using e3) e4
  · rw [hx, hxs] at key
    rw [hx, hxs]
    exact key

/-- The linear model `p = p* = α - x - x*` with marginal cost `c` in both countries, on sales in
`(0, α - c)`. -/
def thirdMarketCournotLinModel (α c : ℝ) : ThirdMarketCournot where
  p := thirdMarketCournotLinP α
  p1 := fun _ _ => -1
  p2 := fun _ _ => -1
  p11 := fun _ _ => 0
  p12 := fun _ _ => 0
  C := fun q => c * q
  dC := fun _ => c
  d2C := fun _ => 0
  ps := thirdMarketCournotLinP α
  ps1 := fun _ _ => -1
  ps2 := fun _ _ => -1
  ps21 := fun _ _ => 0
  ps22 := fun _ _ => 0
  Cs := fun q => c * q
  dCs := fun _ => c
  d2Cs := fun _ => 0
  D := Ioo 0 (α - c)
  E := Ioo 0 (α - c)

/-- The linear inverse demand is smooth, with both partial derivatives `-1`. -/
theorem thirdMarketCournotLinP_smooth (α : ℝ) (D E : Set ℝ) :
    ThirdMarketSmoothOn (thirdMarketCournotLinP α) (fun _ _ => -1) (fun _ _ => -1) D E := by
  intro a ha b hb
  have h := thirdMarketSmoothOn_bilinear α (-1) (-1) 0 D E a ha b hb
  refine (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  simp only [thirdMarketCournotLinP]
  ring

/-- The linear model satisfies all conditions of `ThirdMarketCournot.Regular`. -/
theorem thirdMarketCournotLinModel_regular (α c : ℝ) :
    (thirdMarketCournotLinModel α c).Regular where
  isOpen_home := isOpen_Ioo
  convex_home := convex_Ioo _ _
  isOpen_foreign := isOpen_Ioo
  convex_foreign := convex_Ioo _ _
  demand := thirdMarketCournotLinP_smooth α _ _
  demand_own := thirdMarketSmoothOn_const _ _ _
  demands := thirdMarketCournotLinP_smooth α _ _
  demands_own := thirdMarketSmoothOn_const _ _ _
  cost := fun a _ => ((hasDerivAt_id a).const_mul c).congr_deriv (mul_one c)
  cost2 := fun a _ => hasDerivAt_const a c
  costs := fun a _ => ((hasDerivAt_id a).const_mul c).congr_deriv (mul_one c)
  costs2 := fun a _ => hasDerivAt_const a c
  soc := fun a _ b _ => by norm_num [ThirdMarketCournot.homeOwn, thirdMarketCournotLinModel]
  socs := fun a _ b _ => by norm_num [ThirdMarketCournot.foreignOwn, thirdMarketCournotLinModel]
  stable := fun a _ b _ => by
    norm_num [ThirdMarketCournot.stability, ThirdMarketCournot.homeOwn,
      ThirdMarketCournot.foreignOwn, ThirdMarketCournot.homeCross, ThirdMarketCournot.foreignCross,
      thirdMarketCournotLinModel]

/-- An instance of `branderSpencer_cournot_solved`: in the linear model with `α > c`, for any path
of Nash equilibria, `dx/ds = 2/3`, `dx*/ds = -1/3` and a small subsidy raises home welfare. That
there is such a path is part of the statement: `x = (α - c + 2s)/3`, `x* = (α - c - s)/3`. -/
theorem branderSpencer_cournot_solved_example {α c : ℝ} (hA : 0 < α - c) :
    (∀ᶠ s in 𝓝 0, (thirdMarketCournotLinModel α c).IsNash s ((α - c + 2 * s) / 3)
        ((α - c - s) / 3)) ∧
      ∀ x xs : ℝ → ℝ, (∀ᶠ s in 𝓝 0, (thirdMarketCournotLinModel α c).IsNash s (x s) (xs s)) →
        HasDerivAt x (2 / 3) 0 ∧ HasDerivAt xs (-1 / 3) 0 ∧ ∃ ε > 0, ∀ s, 0 < s → s < ε →
          thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) 0 (x 0) (xs 0) <
            thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
              (x s) (xs s) := by
  have H := thirdMarketCournotLinModel_regular α c
  refine ⟨?_, fun x xs hN => ?_⟩
  · filter_upwards [Ioo_mem_nhds (show -((α - c) / 2) < 0 by linarith)
      (show 0 < (α - c) / 2 by linarith)] with s hs
    refine (ThirdMarketCournot.isNash_iff H).2 ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith [hs.2]
    · linarith [hs.1]
    · simp only [ThirdMarketCournot.homeMarginal, thirdMarketCournotLinModel,
        thirdMarketCournotLinP]
      ring
    · simp only [ThirdMarketCournot.foreignMarginal, thirdMarketCournotLinModel,
        thirdMarketCournotLinP]
      ring
  · have hD := hN.self_of_nhds.1.1
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3⟩ := branderSpencer_cournot_solved H
      (fun a ha => ⟨(α - c - a) / 2, ⟨by linarith [ha.2], by linarith [ha.1]⟩,
        (H.foreign_max_iff ha ⟨by linarith [ha.2], by linarith [ha.1]⟩).2 (by
          simp only [ThirdMarketCournot.foreignMarginal, thirdMarketCournotLinModel,
            thirdMarketCournotLinP]
          ring)⟩) hN hD.1 (by norm_num [thirdMarketCournotLinModel])
      (by norm_num [ThirdMarketCournot.foreignCross, thirdMarketCournotLinModel])
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_, h3⟩ <;>
    norm_num [ThirdMarketCournot.stability, ThirdMarketCournot.homeOwn,
      ThirdMarketCournot.foreignOwn, ThirdMarketCournot.homeCross, ThirdMarketCournot.foreignCross,
      thirdMarketCournotLinModel]

/-- A nonlinear model: `p = p* = 4 - x - x*` and costs `q³/3` in both countries, on positive
sales. -/
noncomputable def thirdMarketCournotCubicModel : ThirdMarketCournot where
  p := thirdMarketCournotLinP 4
  p1 := fun _ _ => -1
  p2 := fun _ _ => -1
  p11 := fun _ _ => 0
  p12 := fun _ _ => 0
  C := fun q => q ^ 3 / 3
  dC := fun q => q ^ 2
  d2C := fun q => 2 * q
  ps := thirdMarketCournotLinP 4
  ps1 := fun _ _ => -1
  ps2 := fun _ _ => -1
  ps21 := fun _ _ => 0
  ps22 := fun _ _ => 0
  Cs := fun q => q ^ 3 / 3
  dCs := fun q => q ^ 2
  d2Cs := fun q => 2 * q
  D := Ioi 0
  E := Ioi 0

/-- The derivatives of the cost `q³/3`. -/
theorem thirdMarket_cubicCost_hasDerivAt (a : ℝ) :
    HasDerivAt (fun q : ℝ => q ^ 3 / 3) (a ^ 2) a ∧
      HasDerivAt (fun q : ℝ => q ^ 2) (2 * a) a := by
  constructor
  · refine ((hasDerivAt_pow 3 a).div_const 3).congr_deriv ?_
    norm_num
  · refine (hasDerivAt_pow 2 a).congr_deriv ?_
    norm_num

/-- The nonlinear model satisfies all conditions of `ThirdMarketCournot.Regular`. -/
theorem thirdMarketCournotCubicModel_regular : thirdMarketCournotCubicModel.Regular where
  isOpen_home := isOpen_Ioi
  convex_home := convex_Ioi _
  isOpen_foreign := isOpen_Ioi
  convex_foreign := convex_Ioi _
  demand := thirdMarketCournotLinP_smooth 4 _ _
  demand_own := thirdMarketSmoothOn_const _ _ _
  demands := thirdMarketCournotLinP_smooth 4 _ _
  demands_own := thirdMarketSmoothOn_const _ _ _
  cost := fun a _ => (thirdMarket_cubicCost_hasDerivAt a).1
  cost2 := fun a _ => (thirdMarket_cubicCost_hasDerivAt a).2
  costs := fun a _ => (thirdMarket_cubicCost_hasDerivAt a).1
  costs2 := fun a _ => (thirdMarket_cubicCost_hasDerivAt a).2
  soc := fun a ha b _ => by
    have : (0 : ℝ) < a := ha
    simp only [ThirdMarketCournot.homeOwn, thirdMarketCournotCubicModel]
    linarith
  socs := fun a _ b hb => by
    have : (0 : ℝ) < b := hb
    simp only [ThirdMarketCournot.foreignOwn, thirdMarketCournotCubicModel]
    linarith
  stable := fun a ha b hb => by
    have h1 : (0 : ℝ) < a := ha
    have h2 : (0 : ℝ) < b := hb
    simp only [ThirdMarketCournot.stability, ThirdMarketCournot.homeOwn,
      ThirdMarketCournot.foreignOwn, ThirdMarketCournot.homeCross, ThirdMarketCournot.foreignCross,
      thirdMarketCournotCubicModel]
    nlinarith [mul_pos h1 h2]

/-- `x = x* = 1` is a free-trade Nash equilibrium of the nonlinear model. -/
theorem thirdMarketCournotCubicModel_nash : thirdMarketCournotCubicModel.IsNash 0 1 1 :=
  (ThirdMarketCournot.isNash_iff thirdMarketCournotCubicModel_regular).2
    ⟨⟨show (0 : ℝ) < 1 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
      by norm_num [ThirdMarketCournot.homeMarginal, thirdMarketCournotCubicModel,
        thirdMarketCournotLinP],
      by norm_num [ThirdMarketCournot.foreignMarginal, thirdMarketCournotCubicModel,
        thirdMarketCournotLinP]⟩

/-- An instance of `branderSpencer_cournot_exists` with nonlinear first-order conditions: demands
`4 - x - x*`, costs `q³/3`, free-trade equilibrium `x = x* = 1`. The equilibrium path exists,
`dx/ds = 4/15`, `dx*/ds = -1/15`, and a small subsidy raises home welfare. -/
theorem branderSpencer_cournot_exists_example :
    ∃ x xs : ℝ → ℝ, x 0 = 1 ∧ xs 0 = 1 ∧
      (∀ᶠ s in 𝓝 0, thirdMarketCournotCubicModel.IsNash s (x s) (xs s)) ∧
      HasDerivAt x (4 / 15) 0 ∧ HasDerivAt xs (-1 / 15) 0 ∧ ∃ ε > 0, ∀ s, 0 < s → s < ε →
        thirdMarketCournotWelfare (thirdMarketCournotLinP 4) (fun q => q ^ 3 / 3) 0 (x 0) (xs 0) <
          thirdMarketCournotWelfare (thirdMarketCournotLinP 4) (fun q => q ^ 3 / 3) s
            (x s) (xs s) := by
  obtain ⟨x, xs, hx, hxs, hN, -, ⟨h1, -⟩, ⟨h2, -⟩, h3⟩ := branderSpencer_cournot_exists
    thirdMarketCournotCubicModel_regular thirdMarketCournotCubicModel_nash one_pos
    (by norm_num [thirdMarketCournotCubicModel])
    (by norm_num [ThirdMarketCournot.foreignCross, thirdMarketCournotCubicModel])
  refine ⟨x, xs, hx, hxs, hN, h1.congr_deriv ?_, h2.congr_deriv ?_, h3⟩ <;>
  norm_num [ThirdMarketCournot.stability, ThirdMarketCournot.homeOwn,
    ThirdMarketCournot.foreignOwn, ThirdMarketCournot.homeCross, ThirdMarketCournot.foreignCross,
    thirdMarketCournotCubicModel]

end Feenstra.QuotasSubsidies
