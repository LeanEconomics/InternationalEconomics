/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.ThirdMarketBertrand
import FeenstraQuotasSubsidies.ThirdMarketCournotPaths

/-!
# Export subsidies under Bertrand duopoly: equilibrium paths without assuming differentiability
(Feenstra, Ch. 8, pp. 289–291 and the theorem of p. 291)

The results of `ThirdMarketBertrand` with the differentiability of the equilibrium prices
`(p(s), p*(s))` and of the foreign reaction curve `p* = r*(p)` proved; the foreign first-order
condition replaces the reaction curve as the primitive.

* In terms of marginal profits: `equation_8_31_solved`, `equation_8_31_exists`,
  `thirdMarketBertrand_equilibrium_dp_ds_solved`.
* In terms of demands and costs: `ThirdMarketBertrand` (the data), its `Regular` conditions
  (smoothness, second-order conditions, stability on a range `D × E` of prices) and
  `ThirdMarketBertrand.IsNash`; `ThirdMarketBertrand.isNash_iff` characterises Nash equilibria by
  the two first-order conditions (8.30).
* `eatonGrossman_bertrand_solved`: along any path of Nash equilibria a small subsidy lowers home
  welfare and a small export tax raises it. `eatonGrossman_bertrand_exists`: the same from one
  free-trade Nash equilibrium. `p > C'` is derived from (8.30), not assumed.
* `branderSpencerEatonGrossman_solved`, `branderSpencerEatonGrossman_exists`: parts (a) and (b).
* Instances: `eatonGrossman_bertrand_solved_example` (linear demand, constant marginal cost),
  `eatonGrossman_bertrand_exists_example` (cubic costs, `dp/ds = -16/55`) and
  `branderSpencerEatonGrossman_exists_example`.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology Set
open Feenstra.TariffsDumping Feenstra.TwoSectorModels

/-- Feenstra (8.31), p. 290, `dp/ds = -x_p/π_pp < 0`, with the differentiability of the path proved:
if the second-order condition `φ' + s ψ' < 0` holds on the open interval `D` for `s` near `s₀`, and
`p(s) ∈ D` solves `φ(p) + s ψ(p) = 0` (`ψ = x_p`) near `s₀`, then `p` is differentiable at `s₀`. -/
theorem equation_8_31_solved {φ φ' ψ ψ' p : ℝ → ℝ} {D : Set ℝ} {s0 : ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hφ : ∀ a ∈ D, HasDerivAt φ (φ' a) a) (hψ : ∀ a ∈ D, HasDerivAt ψ (ψ' a) a)
    (hsoc : ∀ᶠ s in 𝓝 s0, ∀ a ∈ D, φ' a + s * ψ' a < 0)
    (hfoc : ∀ᶠ s in 𝓝 s0, p s ∈ D ∧ φ (p s) + s * ψ (p s) = 0) (hxp : ψ (p s0) < 0) :
    HasDerivAt p (-ψ (p s0) / (φ' (p s0) + s0 * ψ' (p s0))) s0 ∧
      -ψ (p s0) / (φ' (p s0) + s0 * ψ' (p s0)) < 0 := by
  have h0 := hfoc.self_of_nhds.1
  have hs := hsoc.self_of_nhds _ h0
  have hH : ∀ s, ∀ a ∈ D, HasDerivAt (fun a => φ a + s * ψ a) (φ' a + s * ψ' a) a :=
    fun s a ha => (hφ a ha).add ((hψ a ha).const_mul s)
  have hsnd : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) (s0, p s0) := differentiableAt_snd
  have h := scalarPath_hasDerivAt_of_strictAntiOn
    (F := fun v : ℝ × ℝ => φ v.2 + v.1 * ψ v.2) (D := D) (p := p) (t₀ := s0) (a := ψ (p s0))
    (hDo.mem_nhds h0)
    (hsoc.mono fun s hs => strictAntiOn_of_hasDerivAt_neg hDc (hH s) hs)
    (fun a _ => continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    (hfoc.mono fun s hs => hs.1) (hfoc.mono fun s hs => hs.2)
    ((DifferentiableAt.comp (s0, p s0) (g := φ) (hφ _ h0).differentiableAt hsnd).add
      (differentiableAt_fst.mul
        (DifferentiableAt.comp (s0, p s0) (g := ψ) (hψ _ h0).differentiableAt hsnd)))
    ((((hasDerivAt_id s0).mul_const (ψ (p s0))).const_add (φ (p s0))).congr_deriv (one_mul _))
    (hH s0 _ h0) hs.ne
  rw [← neg_div] at h
  exact ⟨h, div_neg_of_pos_of_neg (by linarith) hs⟩

/-- Existence of the path of `equation_8_31_solved` near a best response `p₀` at `s₀`, and its
uniqueness in `D`. -/
theorem equation_8_31_exists {φ φ' ψ ψ' : ℝ → ℝ} {D : Set ℝ} {s0 p0 : ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hφ : ∀ a ∈ D, HasDerivAt φ (φ' a) a) (hψ : ∀ a ∈ D, HasDerivAt ψ (ψ' a) a)
    (hsoc : ∀ᶠ s in 𝓝 s0, ∀ a ∈ D, φ' a + s * ψ' a < 0) (hp0 : p0 ∈ D)
    (h0 : φ p0 + s0 * ψ p0 = 0) (hxp : ψ p0 < 0) :
    ∃ p : ℝ → ℝ, p s0 = p0 ∧ (∀ᶠ s in 𝓝 s0, p s ∈ D ∧ φ (p s) + s * ψ (p s) = 0) ∧
      HasDerivAt p (-ψ p0 / (φ' p0 + s0 * ψ' p0)) s0 ∧
      ∀ᶠ s in 𝓝 s0, ∀ a ∈ D, φ a + s * ψ a = 0 → a = p s := by
  have hH : ∀ s, ∀ a ∈ D, HasDerivAt (fun a => φ a + s * ψ a) (φ' a + s * ψ' a) a :=
    fun s a ha => (hφ a ha).add ((hψ a ha).const_mul s)
  obtain ⟨p, h1, h2, -, h4⟩ := antitonePath_exists (F := fun s a => φ a + s * ψ a)
    (D := fun _ => D) (t₀ := s0) (p₀ := p0)
    (hsoc.mono fun s hs => strictAntiOn_of_hasDerivAt_neg hDc (hH s) hs)
    (continuousAt_snd.eventually (hDo.mem_nhds hp0))
    (Eventually.of_forall fun s a ha => (hH s a ha).continuousAt.continuousWithinAt)
    (Eventually.of_forall fun a => continuousAt_const.add
      (continuousAt_id.mul continuousAt_const)) h0
  have h := (equation_8_31_solved hDo hDc hφ hψ hsoc h2 (by rwa [h1])).1
  rw [h1] at h
  exact ⟨p, h1, h2, h, h4⟩

/-- Feenstra pp. 289–290, the equilibrium response of the home price to the subsidy, with the
differentiability of the path and of the foreign reaction curve proved. On open intervals `D`, `E`
of prices let the foreign second-order condition hold, the home one hold at `s = 0`, the determinant
`Δ(s)` of the two first-order conditions be positive for `s` near `0` (stability, `r' r*' < 1`), and
let the foreign firm have a best response in `E` to each `p ∈ D`. If `(p(s), p*(s)) ∈ D × E` solves
(8.30), `Ψ + s x_p = 0`, and the foreign first-order condition `G = 0` near `s = 0`, then
`dp/ds = -x_p/(π_pp(1 - r' r*')) < 0` and `dp*/ds = r*' dp/ds`, with `r*' = -G_p/G_{p*}`. -/
theorem thirdMarketBertrand_equilibrium_dp_ds_solved {Ψ X G : ℝ × ℝ → ℝ}
    {Ψ' X' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {D E : Set ℝ} {p ps : ℝ → ℝ} {rs' p' : ℝ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hΨ : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt Ψ (Ψ' (a, b)) (a, b))
    (hX : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt X (X' (a, b)) (a, b))
    (hG : ∀ a ∈ D, ∀ b ∈ E, HasFDerivAt G (G' (a, b)) (a, b))
    (hsoc : ∀ a ∈ D, ∀ b ∈ E, Ψ' (a, b) (1, 0) < 0)
    (hsocs : ∀ a ∈ D, ∀ b ∈ E, G' (a, b) (0, 1) < 0)
    (hstab : ∀ᶠ s in 𝓝 0, ∀ a ∈ D, ∀ b ∈ E,
      0 < (Ψ' (a, b) (1, 0) + s * X' (a, b) (1, 0)) * G' (a, b) (0, 1) -
        (Ψ' (a, b) (0, 1) + s * X' (a, b) (0, 1)) * G' (a, b) (1, 0))
    (hbr : ∀ a ∈ D, ∃ b ∈ E, G (a, b) = 0)
    (hfoc : ∀ᶠ s in 𝓝 0, (p s ∈ D ∧ ps s ∈ E) ∧
      Ψ (p s, ps s) + s * X (p s, ps s) = 0 ∧ G (p s, ps s) = 0)
    (hxp : X (p 0, ps 0) < 0)
    (hrs' : rs' = -G' (p 0, ps 0) (1, 0) / G' (p 0, ps 0) (0, 1))
    (hp' : p' = -X (p 0, ps 0) / (Ψ' (p 0, ps 0) (1, 0) *
      (1 - -Ψ' (p 0, ps 0) (0, 1) / Ψ' (p 0, ps 0) (1, 0) * rs'))) :
    HasDerivAt p p' 0 ∧ p' < 0 ∧ HasDerivAt ps (rs' * p') 0 ∧
      -Ψ' (p 0, ps 0) (0, 1) / Ψ' (p 0, ps 0) (1, 0) * rs' < 1 := by
  have h0 := hfoc.self_of_nhds.1
  have ha := hsoc _ h0.1 _ h0.2
  have hd := hsocs _ h0.1 _ h0.2
  have hΔ := hstab.self_of_nhds _ h0.1 _ h0.2
  obtain ⟨h1, h2⟩ := thirdMarket_equilibriumPath_hasDerivAt hDo hDc hEo hEc hΨ hX hG hsocs
    hstab hbr hfoc
  simp only [zero_mul, add_zero] at hΔ h1 h2
  have hst := (thirdMarket_stability_iff ha hd).2 hΔ
  rw [← hrs'] at hst h2
  have he : -(G' (p 0, ps 0) (0, 1) * X (p 0, ps 0)) / (Ψ' (p 0, ps 0) (1, 0) *
      G' (p 0, ps 0) (0, 1) - Ψ' (p 0, ps 0) (0, 1) * G' (p 0, ps 0) (1, 0)) = p' := by
    have hb : Ψ' (p 0, ps 0) (1, 0) * (1 - -Ψ' (p 0, ps 0) (0, 1) / Ψ' (p 0, ps 0) (1, 0) * rs') =
        (Ψ' (p 0, ps 0) (1, 0) * G' (p 0, ps 0) (0, 1) -
          Ψ' (p 0, ps 0) (0, 1) * G' (p 0, ps 0) (1, 0)) / G' (p 0, ps 0) (0, 1) := by
      rw [hrs']
      have := ha.ne
      have := hd.ne
      field_simp
    rw [hp', hb, div_div_eq_mul_div]
    ring
  rw [he] at h1 h2
  refine ⟨h1, ?_, h2, hst⟩
  rw [hp']
  exact div_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos ha (by linarith))

/-- Data of the Bertrand duopoly in a third market, Feenstra p. 289: home demand `x(p, p*)` with
partial derivatives `x1 = x_p`, `x2 = x_{p*}`, `x11`, `x12` those of `x_p`; foreign demand
`xs = x*(p, p*)` with partials `xs1`, `xs2` and `xs21`, `xs22` those of `xs2 = x*_{p*}`; costs with
first and second derivatives; and open ranges `D`, `E` of home and foreign prices. -/
structure ThirdMarketBertrand where
  x : ℝ → ℝ → ℝ
  x1 : ℝ → ℝ → ℝ
  x2 : ℝ → ℝ → ℝ
  x11 : ℝ → ℝ → ℝ
  x12 : ℝ → ℝ → ℝ
  C : ℝ → ℝ
  dC : ℝ → ℝ
  d2C : ℝ → ℝ
  xs : ℝ → ℝ → ℝ
  xs1 : ℝ → ℝ → ℝ
  xs2 : ℝ → ℝ → ℝ
  xs21 : ℝ → ℝ → ℝ
  xs22 : ℝ → ℝ → ℝ
  Cs : ℝ → ℝ
  dCs : ℝ → ℝ
  d2Cs : ℝ → ℝ
  D : Set ℝ
  E : Set ℝ

/-- Home marginal profit, the left side of (8.30): `x + (p + s) x_p - C'(x) x_p`. -/
def ThirdMarketBertrand.homeMarginal (M : ThirdMarketBertrand) (s p ps : ℝ) : ℝ :=
  M.x p ps + (p + s - M.dC (M.x p ps)) * M.x1 p ps

/-- `π_pp = 2x_p + (p + s - C') x_pp - C'' x_p²`. -/
def ThirdMarketBertrand.homeOwn (M : ThirdMarketBertrand) (s p ps : ℝ) : ℝ :=
  2 * M.x1 p ps + (p + s - M.dC (M.x p ps)) * M.x11 p ps - M.d2C (M.x p ps) * M.x1 p ps ^ 2

/-- `π_{pp*} = x_{p*} + (p + s - C') x_{pp*} - C'' x_p x_{p*}`. -/
def ThirdMarketBertrand.homeCross (M : ThirdMarketBertrand) (s p ps : ℝ) : ℝ :=
  M.x2 p ps + (p + s - M.dC (M.x p ps)) * M.x12 p ps - M.d2C (M.x p ps) * M.x1 p ps * M.x2 p ps

/-- Foreign profit `p* x* - C*(x*)`. -/
def ThirdMarketBertrand.foreignProfit (M : ThirdMarketBertrand) (p ps : ℝ) : ℝ :=
  ps * M.xs p ps - M.Cs (M.xs p ps)

/-- Foreign marginal profit `x* + (p* - C*'(x*)) x*_{p*}`. -/
def ThirdMarketBertrand.foreignMarginal (M : ThirdMarketBertrand) (p ps : ℝ) : ℝ :=
  M.xs p ps + (ps - M.dCs (M.xs p ps)) * M.xs2 p ps

/-- `π*_{p*p*} = 2x*_{p*} + (p* - C*') x*_{p*p*} - C*'' x*_{p*}²`. -/
def ThirdMarketBertrand.foreignOwn (M : ThirdMarketBertrand) (p ps : ℝ) : ℝ :=
  2 * M.xs2 p ps + (ps - M.dCs (M.xs p ps)) * M.xs22 p ps - M.d2Cs (M.xs p ps) * M.xs2 p ps ^ 2

/-- `π*_{p*p} = x*_p + (p* - C*') x*_{p*p} - C*'' x*_p x*_{p*}`; positive iff the foreign reaction
curve slopes up. -/
def ThirdMarketBertrand.foreignCross (M : ThirdMarketBertrand) (p ps : ℝ) : ℝ :=
  M.xs1 p ps + (ps - M.dCs (M.xs p ps)) * M.xs21 p ps -
    M.d2Cs (M.xs p ps) * M.xs1 p ps * M.xs2 p ps

/-- The determinant `π_pp π*_{p*p*} - π_{pp*} π*_{p*p}`; it is positive iff `r' r*' < 1`, by
`thirdMarket_stability_iff`, which follows from the elasticity conditions of Feenstra p. 289
(`thirdMarketBertrand_stability_of_elasticities`). -/
def ThirdMarketBertrand.stability (M : ThirdMarketBertrand) (s p ps : ℝ) : ℝ :=
  M.homeOwn s p ps * M.foreignOwn p ps - M.homeCross s p ps * M.foreignCross p ps

/-- Smoothness of demands and costs, both second-order conditions, and stability, on the range
`D × E` of prices; those that involve the subsidy hold for `s` near `0`. -/
structure ThirdMarketBertrand.Regular (M : ThirdMarketBertrand) : Prop where
  isOpen_home : IsOpen M.D
  convex_home : Convex ℝ M.D
  isOpen_foreign : IsOpen M.E
  convex_foreign : Convex ℝ M.E
  demand : ThirdMarketSmoothOn M.x M.x1 M.x2 M.D M.E
  demand_own : ThirdMarketSmoothOn M.x1 M.x11 M.x12 M.D M.E
  demands : ThirdMarketSmoothOn M.xs M.xs1 M.xs2 M.D M.E
  demands_own : ThirdMarketSmoothOn M.xs2 M.xs21 M.xs22 M.D M.E
  cost : ∀ a ∈ M.D, ∀ b ∈ M.E, HasDerivAt M.C (M.dC (M.x a b)) (M.x a b)
  cost2 : ∀ a ∈ M.D, ∀ b ∈ M.E, HasDerivAt M.dC (M.d2C (M.x a b)) (M.x a b)
  costs : ∀ a ∈ M.D, ∀ b ∈ M.E, HasDerivAt M.Cs (M.dCs (M.xs a b)) (M.xs a b)
  costs2 : ∀ a ∈ M.D, ∀ b ∈ M.E, HasDerivAt M.dCs (M.d2Cs (M.xs a b)) (M.xs a b)
  soc : ∀ᶠ s in 𝓝 0, ∀ a ∈ M.D, ∀ b ∈ M.E, M.homeOwn s a b < 0
  socs : ∀ a ∈ M.D, ∀ b ∈ M.E, M.foreignOwn a b < 0
  stable : ∀ᶠ s in 𝓝 0, ∀ a ∈ M.D, ∀ b ∈ M.E, 0 < M.stability s a b

/-- Bertrand–Nash equilibrium with export subsidy `s`, on the ranges `D`, `E` of prices: each firm's
price maximises its profit given the other's (home profit is (8.29)). -/
def ThirdMarketBertrand.IsNash (M : ThirdMarketBertrand) (s p ps : ℝ) : Prop :=
  (p ∈ M.D ∧ ps ∈ M.E) ∧
    (∀ a ∈ M.D,
      thirdMarketBertrandProfit M.x M.C s a ps ≤ thirdMarketBertrandProfit M.x M.C s p ps) ∧
    ∀ b ∈ M.E, M.foreignProfit p b ≤ M.foreignProfit p ps

/-- The home marginal profit is differentiable with partials `π_pp`, `π_{pp*}`. -/
theorem ThirdMarketBertrand.Regular.home_smooth {M : ThirdMarketBertrand} (H : M.Regular) (s : ℝ) :
    ThirdMarketSmoothOn (M.homeMarginal s) (M.homeOwn s) (M.homeCross s) M.D M.E := by
  intro a ha b hb
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b))
  have hc := (H.cost2 a ha b hb).comp_hasFDerivAt (a, b) (H.demand a ha b hb)
  have h := (H.demand a ha b hb).add
    (((hfst.add_const s).sub hc).mul (H.demand_own a ha b hb))
  refine h.congr_fderiv ?_
  ext
  · simp [ThirdMarketBertrand.homeOwn]
    ring
  · simp [ThirdMarketBertrand.homeCross]
    ring

/-- The foreign marginal profit is differentiable with partials `π*_{p*p}`, `π*_{p*p*}`. -/
theorem ThirdMarketBertrand.Regular.foreign_smooth {M : ThirdMarketBertrand} (H : M.Regular) :
    ThirdMarketSmoothOn M.foreignMarginal M.foreignCross M.foreignOwn M.D M.E := by
  intro a ha b hb
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a, b))
  have hc := (H.costs2 a ha b hb).comp_hasFDerivAt (a, b) (H.demands a ha b hb)
  have h := (H.demands a ha b hb).add ((hsnd.sub hc).mul (H.demands_own a ha b hb))
  refine h.congr_fderiv ?_
  ext
  · simp [ThirdMarketBertrand.foreignCross]
    ring
  · simp [ThirdMarketBertrand.foreignOwn]
    ring

/-- The foreign firm's best responses in `E` are the solutions of its first-order condition. -/
theorem ThirdMarketBertrand.Regular.foreign_max_iff {M : ThirdMarketBertrand} (H : M.Regular)
    {p ps : ℝ} (hp : p ∈ M.D) (hps : ps ∈ M.E) :
    (∀ b ∈ M.E, M.foreignProfit p b ≤ M.foreignProfit p ps) ↔ M.foreignMarginal p ps = 0 := by
  refine thirdMarket_max_iff (f' := fun b => M.foreignMarginal p b)
    (f'' := fun b => M.foreignOwn p b) H.isOpen_foreign H.convex_foreign (fun b hb => ?_)
    (fun b hb => (H.foreign_smooth.partials hp hb).2) (fun b hb => H.socs p hp b hb) hps
  have hd := (H.demands.partials hp hb).2
  have h := ((hasDerivAt_id b).mul hd).sub ((H.costs p hp b hb).comp b hd)
  refine h.congr_deriv ?_
  simp only [id, ThirdMarketBertrand.foreignMarginal]
  ring

/-- Feenstra (8.30), p. 289, and its foreign counterpart: for a subsidy `s` at which the home
second-order condition holds, the Nash equilibria are the solutions of the two first-order
conditions. -/
theorem ThirdMarketBertrand.isNash_iff {M : ThirdMarketBertrand} (H : M.Regular) {s p ps : ℝ}
    (hsoc : ∀ a ∈ M.D, ∀ b ∈ M.E, M.homeOwn s a b < 0) :
    M.IsNash s p ps ↔ (p ∈ M.D ∧ ps ∈ M.E) ∧ M.homeMarginal s p ps = 0 ∧
      M.foreignMarginal p ps = 0 := by
  refine and_congr_right fun ⟨hp, hps⟩ => and_congr ?_ (H.foreign_max_iff hp hps)
  refine thirdMarket_max_iff (f' := fun a => M.homeMarginal s a ps)
    (f'' := fun a => M.homeOwn s a ps) H.isOpen_home H.convex_home (fun a ha => ?_)
    (fun a ha => ((H.home_smooth s).partials ha hps).1) (fun a ha => hsoc a ha ps hps) hp
  have hd := (H.demand.partials ha hps).1
  have h := (((hasDerivAt_id a).add_const s).mul hd).sub ((H.cost a ha ps hps).comp a hd)
  refine h.congr_deriv ?_
  simp only [id, ThirdMarketBertrand.homeMarginal]
  ring

/-- Welfare (8.32) as a function of `(p, p*)`: its partials are the home marginal profit at `s = 0`
and `(p - C') x_{p*}`. -/
theorem ThirdMarketBertrand.Regular.welfare_hasFDerivAt {M : ThirdMarketBertrand} (H : M.Regular)
    {p ps : ℝ} (hp : p ∈ M.D) (hps : ps ∈ M.E) :
    HasFDerivAt (fun v : ℝ × ℝ => thirdMarketBertrandProfit M.x M.C 0 v.1 v.2)
      (M.homeMarginal 0 p ps • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p - M.dC (M.x p ps)) * M.x2 p ps) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, ps) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (p, ps))
  have hd := H.demand p hp ps hps
  have h := ((hfst.add_const 0).mul hd).sub
    ((H.cost p hp ps hps).comp_hasFDerivAt (p, ps) hd)
  refine h.congr_fderiv ?_
  ext
  · simp [ThirdMarketBertrand.homeMarginal]
    ring
  · simp
    ring

/-- The home first-order condition is linear in the subsidy: `π_p(s) = π_p(0) + s x_p`. -/
theorem ThirdMarketBertrand.homeMarginal_eq (M : ThirdMarketBertrand) (s p ps : ℝ) :
    M.homeMarginal s p ps = M.homeMarginal 0 p ps + s * M.x1 p ps := by
  unfold ThirdMarketBertrand.homeMarginal
  ring

/-- The stability determinant written with the derivatives of `π_p(0)` and of `x_p`. -/
theorem ThirdMarketBertrand.stability_eq (M : ThirdMarketBertrand) (s p ps : ℝ) :
    M.stability s p ps = (M.homeOwn 0 p ps + s * M.x11 p ps) * M.foreignOwn p ps -
      (M.homeCross 0 p ps + s * M.x12 p ps) * M.foreignCross p ps := by
  unfold ThirdMarketBertrand.stability ThirdMarketBertrand.homeOwn ThirdMarketBertrand.homeCross
  ring

/-- **Theorem (Eaton and Grossman 1986), part (b)**, Feenstra p. 291, from primitives and
equilibrium only. Let demands and costs satisfy the second-order conditions and stability on the
range `D × E` of prices (`ThirdMarketBertrand.Regular`), let the foreign firm have a best response
in `E` to every `p ∈ D`, and let `(p(s), p*(s))` be a Nash equilibrium for each subsidy `s` near
`0`. If at free trade home sales are positive, `x_p < 0 < x_{p*}` and the foreign reaction curve
slopes up, then both prices fall with the subsidy, a small subsidy lowers home welfare (8.32) and a
small export tax raises it. Neither continuity nor differentiability of the path or of the reaction
curves is assumed, and `p > C'` is derived. -/
theorem eatonGrossman_bertrand_solved {M : ThirdMarketBertrand} (H : M.Regular) {p ps : ℝ → ℝ}
    (hbr : ∀ a ∈ M.D, ∃ b ∈ M.E, ∀ b' ∈ M.E, M.foreignProfit a b' ≤ M.foreignProfit a b)
    (hN : ∀ᶠ s in 𝓝 0, M.IsNash s (p s) (ps s)) (hx0 : 0 < M.x (p 0) (ps 0))
    (hx1 : M.x1 (p 0) (ps 0) < 0) (hx2 : 0 < M.x2 (p 0) (ps 0))
    (hup : 0 < M.foreignCross (p 0) (ps 0)) :
    (HasDerivAt p (-(M.foreignOwn (p 0) (ps 0) * M.x1 (p 0) (ps 0)) /
          M.stability 0 (p 0) (ps 0)) 0 ∧
        -(M.foreignOwn (p 0) (ps 0) * M.x1 (p 0) (ps 0)) / M.stability 0 (p 0) (ps 0) < 0) ∧
      (HasDerivAt ps (M.foreignCross (p 0) (ps 0) * M.x1 (p 0) (ps 0) /
          M.stability 0 (p 0) (ps 0)) 0 ∧
        M.foreignCross (p 0) (ps 0) * M.x1 (p 0) (ps 0) / M.stability 0 (p 0) (ps 0) < 0) ∧
      ∃ ε > 0,
        (∀ s, 0 < s → s < ε → thirdMarketBertrandWelfare M.x M.C s (p s) (ps s) <
          thirdMarketBertrandWelfare M.x M.C 0 (p 0) (ps 0)) ∧
        (∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare M.x M.C 0 (p 0) (ps 0) <
          thirdMarketBertrandWelfare M.x M.C s (p s) (ps s)) := by
  have hfoc : ∀ᶠ s in 𝓝 0, (p s ∈ M.D ∧ ps s ∈ M.E) ∧
      M.homeMarginal 0 (p s) (ps s) + s * M.x1 (p s) (ps s) = 0 ∧
      M.foreignMarginal (p s) (ps s) = 0 := by
    filter_upwards [hN, H.soc] with s hs hsoc
    rw [← ThirdMarketBertrand.homeMarginal_eq]
    exact (ThirdMarketBertrand.isNash_iff H hsoc).1 hs
  obtain ⟨⟨hD, hE⟩, h0, -⟩ := hfoc.self_of_nhds
  rw [zero_mul, add_zero] at h0
  have hst := H.stable.self_of_nhds _ hD _ hE
  have hso := H.socs _ hD _ hE
  obtain ⟨h1, h2⟩ := thirdMarket_smoothPath_hasDerivAt (s₀ := 0)
    (Δ := M.stability 0 (p 0) (ps 0)) H.isOpen_home
    H.convex_home H.isOpen_foreign H.convex_foreign (H.home_smooth 0)
    H.demand_own H.foreign_smooth H.socs
    (H.stable.mono fun s hs a ha b hb => by
      rw [← ThirdMarketBertrand.stability_eq]
      exact hs a ha b hb)
    (fun a ha => by
      obtain ⟨b, hb, h⟩ := hbr a ha
      exact ⟨b, hb, (H.foreign_max_iff ha hb).1 h⟩)
    hfoc (M.stability_eq 0 (p 0) (ps 0))
  have hneg : M.foreignCross (p 0) (ps 0) * M.x1 (p 0) (ps 0) / M.stability 0 (p 0) (ps 0) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hup hx1) hst
  have hneg' : -(M.foreignOwn (p 0) (ps 0) * M.x1 (p 0) (ps 0)) / M.stability 0 (p 0) (ps 0) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos_of_neg_of_neg hso hx1)) hst
  refine ⟨⟨h1, hneg'⟩, ⟨h2, hneg⟩, ?_⟩
  have hmarkup : 0 < p 0 - M.dC (M.x (p 0) (ps 0)) := by
    unfold ThirdMarketBertrand.homeMarginal at h0
    rw [add_zero] at h0
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hx1.le
    linarith
  have hW := H.welfare_hasFDerivAt hD hE
  rw [h0] at hW
  obtain ⟨ε, hε, h3, h4⟩ := thirdMarket_local_decrease
    (thirdMarket_welfarePath_hasDerivAt hW h1 h2)
    (mul_neg_of_pos_of_neg (mul_pos hmarkup hx2) hneg)
  refine ⟨ε, hε, fun s hs hsε => ?_, fun s hs hs0 => ?_⟩
  · rw [equation_8_32, equation_8_32]
    exact h3 s hs (by linarith)
  · rw [equation_8_32, equation_8_32]
    exact h4 s (by linarith) hs0

/-- **Theorem (Eaton and Grossman 1986), part (b)**, Feenstra p. 291, from one free-trade Nash
equilibrium `(p₀, p₀*)` only: with demands and costs as in `eatonGrossman_bertrand_solved` (the
foreign best responses need not be assumed to exist), a path of Nash equilibria exists for
subsidies near `0`, it is the only one with home prices within `δ` of `p₀`, both prices fall with
the subsidy, a small subsidy lowers home welfare and a small export tax raises it. -/
theorem eatonGrossman_bertrand_exists {M : ThirdMarketBertrand} (H : M.Regular) {p0 ps0 : ℝ}
    (h0 : M.IsNash 0 p0 ps0) (hx0 : 0 < M.x p0 ps0) (hx1 : M.x1 p0 ps0 < 0)
    (hx2 : 0 < M.x2 p0 ps0) (hup : 0 < M.foreignCross p0 ps0) :
    ∃ p ps : ℝ → ℝ, p 0 = p0 ∧ ps 0 = ps0 ∧ (∀ᶠ s in 𝓝 0, M.IsNash s (p s) (ps s)) ∧
      (∃ δ > 0, ∀ᶠ s in 𝓝 0, ∀ a b, |a - p0| < δ → M.IsNash s a b → a = p s ∧ b = ps s) ∧
      (HasDerivAt p (-(M.foreignOwn p0 ps0 * M.x1 p0 ps0) / M.stability 0 p0 ps0) 0 ∧
        -(M.foreignOwn p0 ps0 * M.x1 p0 ps0) / M.stability 0 p0 ps0 < 0) ∧
      (HasDerivAt ps (M.foreignCross p0 ps0 * M.x1 p0 ps0 / M.stability 0 p0 ps0) 0 ∧
        M.foreignCross p0 ps0 * M.x1 p0 ps0 / M.stability 0 p0 ps0 < 0) ∧
      ∃ ε > 0,
        (∀ s, 0 < s → s < ε → thirdMarketBertrandWelfare M.x M.C s (p s) (ps s) <
          thirdMarketBertrandWelfare M.x M.C 0 (p 0) (ps 0)) ∧
        (∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare M.x M.C 0 (p 0) (ps 0) <
          thirdMarketBertrandWelfare M.x M.C s (p s) (ps s)) := by
  obtain ⟨⟨hD, hE⟩, e1, e2⟩ := (ThirdMarketBertrand.isNash_iff H H.soc.self_of_nhds).1 h0
  obtain ⟨δ, hδ, hsub, hbr, p, ps, hp, hps, hfoc, huniq⟩ := thirdMarket_smoothPath_exists
    (s₀ := 0) H.isOpen_home H.isOpen_foreign H.convex_foreign (H.home_smooth 0)
    H.demand_own H.foreign_smooth H.socs
    (H.stable.mono fun s hs a ha b hb => by
      rw [← ThirdMarketBertrand.stability_eq]
      exact hs a ha b hb) hD hE (by simpa using e1) e2
  set M' : ThirdMarketBertrand := { M with D := Ioo (p0 - δ) (p0 + δ) } with hM'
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
      costs := fun a ha => H.costs a (hsub ha)
      costs2 := fun a ha => H.costs2 a (hsub ha)
      soc := H.soc.mono fun s hs a ha => hs a (hsub ha)
      socs := fun a ha => H.socs a (hsub ha)
      stable := H.stable.mono fun s hs a ha => hs a (hsub ha) }
  have key := eatonGrossman_bertrand_solved H' (p := p) (ps := ps)
    (fun a ha => by
      obtain ⟨b, hb, h⟩ := hbr a ha
      exact ⟨b, hb, (H'.foreign_max_iff ha hb).2 h⟩)
    (by
      filter_upwards [hfoc, H'.soc] with s hs hsoc
      exact (ThirdMarketBertrand.isNash_iff H' hsoc).2
        ⟨hs.1, (M.homeMarginal_eq s _ _).trans hs.2.1, hs.2.2⟩)
    (by rwa [hp, hps]) (by rwa [hp, hps]) (by rwa [hp, hps]) (by rwa [hp, hps])
  have hN : ∀ᶠ s in 𝓝 0, M.IsNash s (p s) (ps s) := by
    filter_upwards [hfoc, H.soc] with s hs hsoc
    exact (ThirdMarketBertrand.isNash_iff H hsoc).2
      ⟨⟨hsub hs.1.1, hs.1.2⟩, (M.homeMarginal_eq s _ _).trans hs.2.1, hs.2.2⟩
  refine ⟨p, ps, hp, hps, hN, ⟨δ, hδ, ?_⟩, ?_⟩
  · filter_upwards [huniq, H.soc] with s hs hsoc a b ha hab
    obtain ⟨⟨-, hb⟩, e3, e4⟩ := (ThirdMarketBertrand.isNash_iff H hsoc).1 hab
    rw [abs_lt] at ha
    exact hs a ⟨by linarith, by linarith⟩ b hb ((M.homeMarginal_eq s _ _).symm.trans e3) e4
  · rw [hp, hps] at key
    rw [hp, hps]
    exact key

/-- **Theorem (Brander and Spencer 1985; Eaton and Grossman 1986)**, Feenstra p. 291, from
primitives and equilibrium only. (a) For any path of Cournot–Nash equilibria under export subsidies,
with the second-order conditions, stability, `p_{x*} < 0` and a downward-sloping foreign reaction
curve, a small export subsidy raises home welfare. (b) For any path of Bertrand–Nash equilibria,
with the second-order conditions, stability, `x_p < 0 < x_{p*}` and an upward-sloping foreign
reaction curve, a small export tax raises home welfare. No path or reaction curve is assumed
continuous or differentiable. -/
theorem branderSpencerEatonGrossman_solved
    -- Cournot
    {M : ThirdMarketCournot} (H : M.Regular) {x xs : ℝ → ℝ}
    (hbr : ∀ a ∈ M.D, ∃ b ∈ M.E, ∀ b' ∈ M.E, M.foreignProfit a b' ≤ M.foreignProfit a b)
    (hN : ∀ᶠ s in 𝓝 0, M.IsNash s (x s) (xs s)) (hx0 : 0 < x 0) (hp2 : M.p2 (x 0) (xs 0) < 0)
    (hdown : M.foreignCross (x 0) (xs 0) < 0)
    -- Bertrand
    {B : ThirdMarketBertrand} (HB : B.Regular) {p ps : ℝ → ℝ}
    (hbrB : ∀ a ∈ B.D, ∃ b ∈ B.E, ∀ b' ∈ B.E, B.foreignProfit a b' ≤ B.foreignProfit a b)
    (hNB : ∀ᶠ s in 𝓝 0, B.IsNash s (p s) (ps s)) (hxB : 0 < B.x (p 0) (ps 0))
    (hx1 : B.x1 (p 0) (ps 0) < 0) (hx2 : 0 < B.x2 (p 0) (ps 0))
    (hup : 0 < B.foreignCross (p 0) (ps 0)) :
    (∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare M.p M.C 0 (x 0) (xs 0) <
        thirdMarketCournotWelfare M.p M.C s (x s) (xs s)) ∧
    (∃ ε > 0, ∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare B.x B.C 0 (p 0) (ps 0) <
        thirdMarketBertrandWelfare B.x B.C s (p s) (ps s)) := by
  obtain ⟨-, -, ε, hε, -, h⟩ := eatonGrossman_bertrand_solved HB hbrB hNB hxB hx1 hx2 hup
  exact ⟨(branderSpencer_cournot_solved H hbr hN hx0 hp2 hdown).2.2, ε, hε, h⟩

/-- **Theorem (Brander and Spencer 1985; Eaton and Grossman 1986)**, Feenstra p. 291, from one
free-trade equilibrium in each case. (a) Through a free-trade Cournot–Nash equilibrium there is a
path of Nash equilibria along which a small export subsidy raises home welfare. (b) Through a
free-trade Bertrand–Nash equilibrium there is a path of Nash equilibria along which a small export
tax raises home welfare. -/
theorem branderSpencerEatonGrossman_exists
    -- Cournot
    {M : ThirdMarketCournot} (H : M.Regular) {x0 xs0 : ℝ} (h0 : M.IsNash 0 x0 xs0)
    (hx0 : 0 < x0) (hp2 : M.p2 x0 xs0 < 0) (hdown : M.foreignCross x0 xs0 < 0)
    -- Bertrand
    {B : ThirdMarketBertrand} (HB : B.Regular) {p0 ps0 : ℝ} (h0B : B.IsNash 0 p0 ps0)
    (hxB : 0 < B.x p0 ps0) (hx1 : B.x1 p0 ps0 < 0) (hx2 : 0 < B.x2 p0 ps0)
    (hup : 0 < B.foreignCross p0 ps0) :
    (∃ x xs : ℝ → ℝ, x 0 = x0 ∧ xs 0 = xs0 ∧ (∀ᶠ s in 𝓝 0, M.IsNash s (x s) (xs s)) ∧
      ∃ ε > 0, ∀ s, 0 < s → s < ε → thirdMarketCournotWelfare M.p M.C 0 (x 0) (xs 0) <
        thirdMarketCournotWelfare M.p M.C s (x s) (xs s)) ∧
    (∃ p ps : ℝ → ℝ, p 0 = p0 ∧ ps 0 = ps0 ∧ (∀ᶠ s in 𝓝 0, B.IsNash s (p s) (ps s)) ∧
      ∃ ε > 0, ∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare B.x B.C 0 (p 0) (ps 0) <
        thirdMarketBertrandWelfare B.x B.C s (p s) (ps s)) := by
  obtain ⟨x, xs, hx, hxs, hN, -, -, -, h⟩ := branderSpencer_cournot_exists H h0 hx0 hp2 hdown
  obtain ⟨p, ps, hp, hps, hNB, -, -, -, ε, hε, -, hB⟩ :=
    eatonGrossman_bertrand_exists HB h0B hxB hx1 hx2 hup
  exact ⟨⟨x, xs, hx, hxs, hN, h⟩, p, ps, hp, hps, hNB, ε, hε, hB⟩

/-- The linear model with demands `x = a - p + d p*`, `x* = a - p* + d p` and marginal cost `c` in
both countries, on prices above `c`. -/
def thirdMarketBertrandLinModel (a c d : ℝ) : ThirdMarketBertrand where
  x := thirdMarketBertrandLinX a d
  x1 := fun _ _ => -1
  x2 := fun _ _ => d
  x11 := fun _ _ => 0
  x12 := fun _ _ => 0
  C := fun q => c * q
  dC := fun _ => c
  d2C := fun _ => 0
  xs := fun p ps => thirdMarketBertrandLinX a d ps p
  xs1 := fun _ _ => d
  xs2 := fun _ _ => -1
  xs21 := fun _ _ => 0
  xs22 := fun _ _ => 0
  Cs := fun q => c * q
  dCs := fun _ => c
  d2Cs := fun _ => 0
  D := Ioi c
  E := Ioi c

/-- The linear demands are smooth. -/
theorem thirdMarketBertrandLinX_smooth (a d : ℝ) (D E : Set ℝ) :
    ThirdMarketSmoothOn (thirdMarketBertrandLinX a d) (fun _ _ => -1) (fun _ _ => d) D E ∧
      ThirdMarketSmoothOn (fun p ps => thirdMarketBertrandLinX a d ps p) (fun _ _ => d)
        (fun _ _ => -1) D E := by
  constructor <;> intro u hu v hv
  · have h := thirdMarketSmoothOn_bilinear a (-1) d 0 D E u hu v hv
    refine (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [thirdMarketBertrandLinX]
    ring
  · have h := thirdMarketSmoothOn_bilinear a d (-1) 0 D E u hu v hv
    refine (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [thirdMarketBertrandLinX]
    ring

/-- For `0 < d < 1` the linear model satisfies all conditions of `ThirdMarketBertrand.Regular`. -/
theorem thirdMarketBertrandLinModel_regular {a c d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (thirdMarketBertrandLinModel a c d).Regular where
  isOpen_home := isOpen_Ioi
  convex_home := convex_Ioi _
  isOpen_foreign := isOpen_Ioi
  convex_foreign := convex_Ioi _
  demand := (thirdMarketBertrandLinX_smooth a d _ _).1
  demand_own := thirdMarketSmoothOn_const _ _ _
  demands := (thirdMarketBertrandLinX_smooth a d _ _).2
  demands_own := thirdMarketSmoothOn_const _ _ _
  cost := fun _ _ _ _ => ((hasDerivAt_id _).const_mul c).congr_deriv (mul_one c)
  cost2 := fun _ _ _ _ => hasDerivAt_const _ c
  costs := fun _ _ _ _ => ((hasDerivAt_id _).const_mul c).congr_deriv (mul_one c)
  costs2 := fun _ _ _ _ => hasDerivAt_const _ c
  soc := Eventually.of_forall fun s u _ v _ => by
    norm_num [ThirdMarketBertrand.homeOwn, thirdMarketBertrandLinModel]
  socs := fun u _ v _ => by
    norm_num [ThirdMarketBertrand.foreignOwn, thirdMarketBertrandLinModel]
  stable := Eventually.of_forall fun s u _ v _ => by
    simp only [ThirdMarketBertrand.stability, ThirdMarketBertrand.homeOwn,
      ThirdMarketBertrand.foreignOwn, ThirdMarketBertrand.homeCross,
      ThirdMarketBertrand.foreignCross, thirdMarketBertrandLinModel]
    nlinarith

/-- An instance of `eatonGrossman_bertrand_solved`: in the linear model with `0 < d < 1` and
`0 ≤ c < a`, for any path of Nash equilibria, `dp/ds = -2/(4 - d²)`, a small subsidy lowers home
welfare and a small export tax raises it. That there is such a path is part of the statement:
`p = ((2 + d)(a + c) - 2s)/(4 - d²)`, `p* = (a + c + d p)/2`. -/
theorem eatonGrossman_bertrand_solved_example {a c d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hc : 0 ≤ c)
    (hca : c < a) :
    (∀ᶠ s in 𝓝 0, (thirdMarketBertrandLinModel a c d).IsNash s
        (((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2))
        ((a + c + d * (((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2))) / 2)) ∧
      ∀ p ps : ℝ → ℝ, (∀ᶠ s in 𝓝 0, (thirdMarketBertrandLinModel a c d).IsNash s (p s) (ps s)) →
        HasDerivAt p (-2 / (4 - d ^ 2)) 0 ∧ ∃ ε > 0,
          (∀ s, 0 < s → s < ε →
            thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) s
                (p s) (ps s) <
              thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) 0
                (p 0) (ps 0)) ∧
          (∀ s, -ε < s → s < 0 →
            thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) 0
                (p 0) (ps 0) <
              thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) s
                (p s) (ps s)) := by
  have H := thirdMarketBertrandLinModel_regular (a := a) (c := c) hd0 hd1
  have h4 : 0 < 4 - d ^ 2 := by nlinarith
  have hbr : ∀ u, c < u → c < (a + c + d * u) / 2 := fun u hu => by
    nlinarith [mul_pos hd0 (lt_of_le_of_lt hc hu)]
  refine ⟨?_, fun p ps hN => ?_⟩
  · have hcont : ContinuousAt (fun s : ℝ => ((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2)) 0 := by
      fun_prop
    have hp0 : c < ((2 + d) * (a + c) - 2 * 0) / (4 - d ^ 2) := by
      rw [lt_div_iff₀ h4]
      nlinarith [mul_pos hd0 hd0]
    filter_upwards [hcont.eventually (lt_mem_nhds hp0), H.soc] with s hs hsoc
    refine (ThirdMarketBertrand.isNash_iff H hsoc).2 ⟨⟨hs, hbr _ hs⟩, ?_, ?_⟩
    · simp only [ThirdMarketBertrand.homeMarginal, thirdMarketBertrandLinModel,
        thirdMarketBertrandLinX]
      have := h4.ne'
      field_simp
      ring
    · simp only [ThirdMarketBertrand.foreignMarginal, thirdMarketBertrandLinModel,
        thirdMarketBertrandLinX]
      ring
  · obtain ⟨⟨hD, hE⟩, e1, -⟩ :=
      (ThirdMarketBertrand.isNash_iff H H.soc.self_of_nhds).1 hN.self_of_nhds
    have hD' : c < p 0 := hD
    obtain ⟨⟨h1, -⟩, -, h3⟩ := eatonGrossman_bertrand_solved H
      (fun u hu => ⟨(a + c + d * u) / 2, hbr u hu, (H.foreign_max_iff hu (hbr u hu)).2 (by
        simp only [ThirdMarketBertrand.foreignMarginal, thirdMarketBertrandLinModel,
          thirdMarketBertrandLinX]
        ring)⟩) hN
      (by
        simp only [ThirdMarketBertrand.homeMarginal, thirdMarketBertrandLinModel] at e1 ⊢
        linarith)
      (by norm_num [thirdMarketBertrandLinModel]) hd0
      (by simpa [ThirdMarketBertrand.foreignCross, thirdMarketBertrandLinModel] using hd0)
    refine ⟨h1.congr_deriv ?_, h3⟩
    simp only [ThirdMarketBertrand.stability, ThirdMarketBertrand.homeOwn,
      ThirdMarketBertrand.foreignOwn, ThirdMarketBertrand.homeCross,
      ThirdMarketBertrand.foreignCross, thirdMarketBertrandLinModel]
    congr 1 <;> ring

/-- A nonlinear model: demands `x = 2 - p + p*/2`, `x* = 2 - p* + p/2` and costs `q³/3` in both
countries, on prices in `(1, 5/2)`, where both demands are positive. -/
noncomputable def thirdMarketBertrandCubicModel : ThirdMarketBertrand where
  x := thirdMarketBertrandLinX 2 (1 / 2)
  x1 := fun _ _ => -1
  x2 := fun _ _ => 1 / 2
  x11 := fun _ _ => 0
  x12 := fun _ _ => 0
  C := fun q => q ^ 3 / 3
  dC := fun q => q ^ 2
  d2C := fun q => 2 * q
  xs := fun p ps => thirdMarketBertrandLinX 2 (1 / 2) ps p
  xs1 := fun _ _ => 1 / 2
  xs2 := fun _ _ => -1
  xs21 := fun _ _ => 0
  xs22 := fun _ _ => 0
  Cs := fun q => q ^ 3 / 3
  dCs := fun q => q ^ 2
  d2Cs := fun q => 2 * q
  D := Ioo 1 (5 / 2)
  E := Ioo 1 (5 / 2)

/-- The nonlinear model satisfies all conditions of `ThirdMarketBertrand.Regular`. -/
theorem thirdMarketBertrandCubicModel_regular : thirdMarketBertrandCubicModel.Regular where
  isOpen_home := isOpen_Ioo
  convex_home := convex_Ioo _ _
  isOpen_foreign := isOpen_Ioo
  convex_foreign := convex_Ioo _ _
  demand := (thirdMarketBertrandLinX_smooth 2 (1 / 2) _ _).1
  demand_own := thirdMarketSmoothOn_const _ _ _
  demands := (thirdMarketBertrandLinX_smooth 2 (1 / 2) _ _).2
  demands_own := thirdMarketSmoothOn_const _ _ _
  cost := fun _ _ _ _ => (thirdMarket_cubicCost_hasDerivAt _).1
  cost2 := fun _ _ _ _ => (thirdMarket_cubicCost_hasDerivAt _).2
  costs := fun _ _ _ _ => (thirdMarket_cubicCost_hasDerivAt _).1
  costs2 := fun _ _ _ _ => (thirdMarket_cubicCost_hasDerivAt _).2
  soc := Eventually.of_forall fun s u hu v hv => by
    have h1 : 1 < v := hv.1
    have h2 : u < 5 / 2 := hu.2
    simp only [ThirdMarketBertrand.homeOwn, thirdMarketBertrandCubicModel, thirdMarketBertrandLinX]
    linarith
  socs := fun u hu v hv => by
    have h1 : 1 < u := hu.1
    have h2 : v < 5 / 2 := hv.2
    simp only [ThirdMarketBertrand.foreignOwn, thirdMarketBertrandCubicModel,
      thirdMarketBertrandLinX]
    linarith
  stable := Eventually.of_forall fun s u hu v hv => by
    have h1 : 0 < 2 - u + 1 / 2 * v := by linarith [hu.2, hv.1]
    have h2 : 0 < 2 - v + 1 / 2 * u := by linarith [hv.2, hu.1]
    simp only [ThirdMarketBertrand.stability, ThirdMarketBertrand.homeOwn,
      ThirdMarketBertrand.foreignOwn, ThirdMarketBertrand.homeCross,
      ThirdMarketBertrand.foreignCross, thirdMarketBertrandCubicModel, thirdMarketBertrandLinX]
    nlinarith [mul_pos h1 h2]

/-- `p = p* = 2` is a free-trade Nash equilibrium of the nonlinear model. -/
theorem thirdMarketBertrandCubicModel_nash : thirdMarketBertrandCubicModel.IsNash 0 2 2 := by
  have H := thirdMarketBertrandCubicModel_regular
  refine (ThirdMarketBertrand.isNash_iff H H.soc.self_of_nhds).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (2 : ℝ) ∈ Ioo 1 (5 / 2)
    constructor <;> norm_num
  · change (2 : ℝ) ∈ Ioo 1 (5 / 2)
    constructor <;> norm_num
  · norm_num [ThirdMarketBertrand.homeMarginal, thirdMarketBertrandCubicModel,
      thirdMarketBertrandLinX]
  · norm_num [ThirdMarketBertrand.foreignMarginal, thirdMarketBertrandCubicModel,
      thirdMarketBertrandLinX]

/-- An instance of `eatonGrossman_bertrand_exists` with nonlinear first-order conditions: demands
`2 - p + p*/2`, costs `q³/3`, free-trade equilibrium `p = p* = 2`. The equilibrium path exists,
`dp/ds = -16/55`, `dp*/ds = -6/55`, and a small export tax raises home welfare. -/
theorem eatonGrossman_bertrand_exists_example :
    ∃ p ps : ℝ → ℝ, p 0 = 2 ∧ ps 0 = 2 ∧
      (∀ᶠ s in 𝓝 0, thirdMarketBertrandCubicModel.IsNash s (p s) (ps s)) ∧
      HasDerivAt p (-16 / 55) 0 ∧ HasDerivAt ps (-6 / 55) 0 ∧ ∃ ε > 0, ∀ s, -ε < s → s < 0 →
        thirdMarketBertrandWelfare (thirdMarketBertrandLinX 2 (1 / 2)) (fun q => q ^ 3 / 3) 0
            (p 0) (ps 0) <
          thirdMarketBertrandWelfare (thirdMarketBertrandLinX 2 (1 / 2)) (fun q => q ^ 3 / 3) s
            (p s) (ps s) := by
  obtain ⟨p, ps, hp, hps, hN, -, ⟨h1, -⟩, ⟨h2, -⟩, ε, hε, -, h3⟩ := eatonGrossman_bertrand_exists
    thirdMarketBertrandCubicModel_regular thirdMarketBertrandCubicModel_nash
    (by norm_num [thirdMarketBertrandCubicModel, thirdMarketBertrandLinX])
    (by norm_num [thirdMarketBertrandCubicModel])
    (by norm_num [thirdMarketBertrandCubicModel])
    (by norm_num [ThirdMarketBertrand.foreignCross, thirdMarketBertrandCubicModel,
      thirdMarketBertrandLinX])
  refine ⟨p, ps, hp, hps, hN, h1.congr_deriv ?_, h2.congr_deriv ?_, ε, hε, h3⟩ <;>
  norm_num [ThirdMarketBertrand.stability, ThirdMarketBertrand.homeOwn,
    ThirdMarketBertrand.foreignOwn, ThirdMarketBertrand.homeCross, ThirdMarketBertrand.foreignCross,
    thirdMarketBertrandCubicModel, thirdMarketBertrandLinX]

/-- An instance of `branderSpencerEatonGrossman_exists`, with the nonlinear Cournot and Bertrand
models: all hypotheses of the theorem of p. 291 hold together. -/
theorem branderSpencerEatonGrossman_exists_example :
    (∃ x xs : ℝ → ℝ, x 0 = 1 ∧ xs 0 = 1 ∧
      (∀ᶠ s in 𝓝 0, thirdMarketCournotCubicModel.IsNash s (x s) (xs s)) ∧
      ∃ ε > 0, ∀ s, 0 < s → s < ε →
        thirdMarketCournotWelfare (thirdMarketCournotLinP 4) (fun q => q ^ 3 / 3) 0 (x 0) (xs 0) <
          thirdMarketCournotWelfare (thirdMarketCournotLinP 4) (fun q => q ^ 3 / 3) s
            (x s) (xs s)) ∧
    (∃ p ps : ℝ → ℝ, p 0 = 2 ∧ ps 0 = 2 ∧
      (∀ᶠ s in 𝓝 0, thirdMarketBertrandCubicModel.IsNash s (p s) (ps s)) ∧
      ∃ ε > 0, ∀ s, -ε < s → s < 0 →
        thirdMarketBertrandWelfare (thirdMarketBertrandLinX 2 (1 / 2)) (fun q => q ^ 3 / 3) 0
            (p 0) (ps 0) <
          thirdMarketBertrandWelfare (thirdMarketBertrandLinX 2 (1 / 2)) (fun q => q ^ 3 / 3) s
            (p s) (ps s)) :=
  branderSpencerEatonGrossman_exists thirdMarketCournotCubicModel_regular
    thirdMarketCournotCubicModel_nash one_pos
    (by norm_num [thirdMarketCournotCubicModel])
    (by norm_num [ThirdMarketCournot.foreignCross, thirdMarketCournotCubicModel])
    thirdMarketBertrandCubicModel_regular thirdMarketBertrandCubicModel_nash
    (by norm_num [thirdMarketBertrandCubicModel, thirdMarketBertrandLinX])
    (by norm_num [thirdMarketBertrandCubicModel])
    (by norm_num [thirdMarketBertrandCubicModel])
    (by norm_num [ThirdMarketBertrand.foreignCross, thirdMarketBertrandCubicModel,
      thirdMarketBertrandLinX])

end Feenstra.QuotasSubsidies
