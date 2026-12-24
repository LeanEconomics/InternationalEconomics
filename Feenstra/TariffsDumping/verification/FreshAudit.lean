import MWGCompetitiveMarkets.QuasilinearModel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import FeenstraTwoSectorModels.SolutionPaths
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Social welfare with quasi-linear utility (Feenstra, Ch. 7, pp. 213–215)

Each consumer `h` has utility `c₀ʰ + Uʰ(cʰ)` and budget `c₀ʰ + p·cʰ = Iʰ`. Social welfare (7.1) is
`W(p, I) = ∑ₕ [Iʰ - p dʰ(p) + Uʰ(dʰ(p))]`.

* `problem_7_1`, `problem_7_1_income_free`: the optimal non-numeraire bundle maximises
  `U(c) - p·c`, so it does not depend on income (fn 1); `problem_7_1_quasilinear` is the
  one-good version for MWG's quasilinear consumer `QLConsumer`, whose demand is
  `QLConsumer.demand p`.
* `tariffSocialWelfare` is (7.1); `equation_7_1_consumer`, `equation_7_1`: by the envelope
  theorem `∂W/∂p = -∑ₕ dʰ(p)` (exact derivative, `HasDerivAt`), given the first-order condition
  `Uʰ'(dʰ(p)) = p`; `equation_7_1_quasilinear` proves it for MWG quasilinear consumers with interior
  demands. `tariffSocialWelfare_eq` splits `W(p, I) = I + V(p)`.
* `tariffWelfare` is the welfare of the tariff-ridden economy (7.2),
  `W[p, L + t m + p y - C(y)] = V(p) + L + t m + p y - C(y)`; `equation_7_2` identifies it with
  (7.1) at the income `L + t m + p y - C(y)`.
* `equation_7_3` (first line of (7.3)) differentiates (7.2) along differentiable paths of the
  domestic price `p(t)`, imports `m(t)` and output `y(t)` (consumption `d = m + y`);
  `equation_7_3_second`, `equation_7_3_third` are the second and third lines, and
  `equation_7_3_tariff` is the derivative in the form of the third line when `p = p* + t`:
  `dW/dt = t m' - m dp*/dt + (p - C'(y)) y'`. Here `m'` is the total derivative `dm/dt`,
  which the book writes `(dm/dp)(dp/dt)`.
-/

namespace Feenstra.TariffsDumping

open MWG.CompetitiveMarkets Filter Topology

/-- Feenstra, Problem 7.1, p. 251 (and fn 1, p. 213): with quasi-linear utility `c₀ + U(c)` and
budget `c₀ + e(c) = I` (`e(c) = p·c` is spending on the non-numeraire goods, `c` ranging over a set
`S` of bundles and `c₀` unrestricted), the bundle `(I - e(c*), c*)` is optimal if and only if `c*`
maximises `U(c) - e(c)` on `S`. -/
theorem problem_7_1 {E : Type*} (S : Set E) (U e : E → ℝ) (I : ℝ) (cstar : E) :
    (∀ c ∈ S, U c - e c ≤ U cstar - e cstar) ↔
      ∀ c₀ : ℝ, ∀ c ∈ S, c₀ + e c = I → c₀ + U c ≤ (I - e cstar) + U cstar := by
  constructor
  · intro h c₀ c hc hb
    have := h c hc
    linarith
  · intro h c hc
    have := h (I - e c) c hc (by ring)
    linarith

/-- Feenstra, Problem 7.1, p. 251: the optimal demand for the non-numeraire goods does not depend
on income: a bundle optimal at income `I` stays optimal at every income `I'` (the numeraire takes
up the difference). -/
theorem problem_7_1_income_free {E : Type*} (S : Set E) (U e : E → ℝ) (I I' : ℝ) (cstar : E)
    (h : ∀ c₀ : ℝ, ∀ c ∈ S, c₀ + e c = I → c₀ + U c ≤ (I - e cstar) + U cstar) :
    ∀ c₀ : ℝ, ∀ c ∈ S, c₀ + e c = I' → c₀ + U c ≤ (I' - e cstar) + U cstar :=
  (problem_7_1 S U e I' cstar).1 ((problem_7_1 S U e I cstar).2 h)

/-- Feenstra, Problem 7.1, p. 251, for one non-numeraire good and MWG's quasilinear consumer
(`φ` increasing and strictly concave): at every income `I` and price `p > 0` the optimum is
`c = d(p)` (MWG's `QLConsumer.demand p`, which does not involve `I`) and `c₀ = I - p d(p)`. -/
theorem problem_7_1_quasilinear (C : QLConsumer) {p : ℝ} (hp : 0 < p) (I : ℝ) :
    ∀ c₀ c : ℝ, 0 ≤ c → c₀ + p * c = I →
      c₀ + C.φ c ≤ (I - p * C.demand p) + C.φ (C.demand p) := by
  intro c₀ c hc hb
  have := C.demand_max hp c hc
  linarith

/-- Feenstra, social welfare (7.1), p. 213: `W(p, I) = ∑ₕ [Iʰ - p dʰ(p) + Uʰ(dʰ(p))]`. -/
def tariffSocialWelfare {ι : Type*} [Fintype ι] (I : ι → ℝ) (d U : ι → ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ h, (I h - p * d h p + U h (d h p))

/-- Feenstra, (7.1), p. 213: social welfare is total income plus consumer surplus
`V(p) = ∑ₕ [Uʰ(dʰ(p)) - p dʰ(p)]` (the sum of the last two terms). -/
theorem tariffSocialWelfare_eq {ι : Type*} [Fintype ι] (I : ι → ℝ) (d U : ι → ℝ → ℝ) (p : ℝ) :
    tariffSocialWelfare I d U p = ∑ h, I h + ∑ h, (U h (d h p) - p * d h p) := by
  unfold tariffSocialWelfare
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- Feenstra, envelope theorem below (7.1), p. 214, one consumer: if demand `d` is differentiable
at `p` and `U'(d(p)) = p` (the first-order condition), then the consumer's indirect utility
`I - p d(p) + U(d(p))` has derivative `-d(p)` in `p`. -/
theorem equation_7_1_consumer {d U : ℝ → ℝ} {I p d' : ℝ} (hd : HasDerivAt d d' p)
    (hU : HasDerivAt U p (d p)) :
    HasDerivAt (fun q => I - q * d q + U (d q)) (-d p) p := by
  have h := ((hasDerivAt_const p I).fun_sub ((hasDerivAt_id p).fun_mul hd)).fun_add (hU.comp p hd)
  convert h using 1
  · funext s
    simp only [id, Function.comp_apply]
  · simp only [id]
    ring

/-- Feenstra, envelope theorem below (7.1), p. 214: `∂W/∂p = -∑ₕ dʰ(p) = -d(p)`, given each
consumer's first-order condition `Uʰ'(dʰ(p)) = p`. -/
theorem equation_7_1 {ι : Type*} [Fintype ι] (I : ι → ℝ) (d U : ι → ℝ → ℝ) {p : ℝ}
    (d' : ι → ℝ) (hd : ∀ h, HasDerivAt (d h) (d' h) p) (hU : ∀ h, HasDerivAt (U h) p (d h p)) :
    HasDerivAt (tariffSocialWelfare I d U) (-∑ h, d h p) p := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun h _ => equation_7_1_consumer (I := I h) (hd h) (hU h))
  rw [← Finset.sum_neg_distrib]
  exact hs

/-- Feenstra, envelope theorem below (7.1), p. 214, for MWG quasilinear consumers: at a price
`0 < p` below every consumer's choke price `φₕ'(0)`, `∂W/∂p = -∑ₕ dʰ(p)`. -/
theorem equation_7_1_quasilinear {ι : Type*} [Fintype ι] (C : ι → QLConsumer) (I : ι → ℝ)
    {p : ℝ} (hp : 0 < p) (hlt : ∀ h, p < (C h).dφ 0) :
    HasDerivAt (tariffSocialWelfare I (fun h => (C h).demand) (fun h => (C h).φ))
      (-∑ h, (C h).demand p) p := by
  refine equation_7_1 I _ _ _ (fun h => (C h).demand_hasDerivAt hp (hlt h)) fun h => ?_
  have hpos : 0 < (C h).demand p := ((C h).demand_pos_iff hp).2 (hlt h)
  have hw := (C h).hasDeriv _ (Set.mem_Ici.2 hpos.le)
  rw [(C h).dφ_demand hp hpos] at hw
  exact hw.hasDerivAt (Ici_mem_nhds hpos)

/-- Feenstra, social welfare with a tariff (7.2), p. 214: with quasi-linear welfare
`W(p, I) = I + V(p)` (`V` is consumer surplus), labour income `L`, tariff revenue `t m(t)` and
industry profits `p y - C(y)`, `W(t) = V(p(t)) + L + t m(t) + p(t) y(t) - C(y(t))`. -/
def tariffWelfare (V C p m y : ℝ → ℝ) (L t : ℝ) : ℝ :=
  V (p t) + (L + t * m t + (p t * y t - C (y t)))

/-- Feenstra, (7.2), p. 214: `tariffWelfare` is the social welfare (7.1) at the domestic price
`p(t)` when the consumers' incomes add up to `L + t m + p y - C(y)`. -/
theorem equation_7_2 {ι : Type*} [Fintype ι] (I : ι → ℝ) (d U : ι → ℝ → ℝ) (C p m y : ℝ → ℝ)
    (L t : ℝ) (hI : ∑ h, I h = L + t * m t + (p t * y t - C (y t))) :
    tariffWelfare (fun q => ∑ h, (U h (d h q) - q * d h q)) C p m y L t =
      tariffSocialWelfare I d U (p t) := by
  rw [tariffSocialWelfare_eq, hI, tariffWelfare, add_comm]

/-- Feenstra, (7.3), first line, p. 215: along differentiable paths `p(t)`, `m(t)`, `y(t)`, with
`V'(p) = -d(p)` and consumption `d = m + y`,
`dW/dt = -d(p) p' + m + (t m' + y p') + [p - C'(y)] y'`. -/
theorem equation_7_3 {V C p m y : ℝ → ℝ} {L t p' m' y' c' : ℝ}
    (hV : HasDerivAt V (-(m t + y t)) (p t)) (hp : HasDerivAt p p' t)
    (hm : HasDerivAt m m' t) (hy : HasDerivAt y y' t) (hC : HasDerivAt C c' (y t)) :
    HasDerivAt (tariffWelfare V C p m y L)
      (-(m t + y t) * p' + m t + (t * m' + y t * p') + (p t - c') * y') t := by
  have h := (hV.comp t hp).fun_add ((((hasDerivAt_const t L).fun_add
    ((hasDerivAt_id t).fun_mul hm)).fun_add
    ((hp.fun_mul hy).fun_sub (hC.comp t hy))))
  unfold tariffWelfare
  convert h using 1
  · funext s
    simp only [id, Function.comp_apply]
  · simp only [id]
    ring

/-- Feenstra, (7.3), second line, p. 215: with `d = m + y` the first line equals
`m (1 - p') + t m' + [p - C'(y)] y'`. -/
theorem equation_7_3_second (m y t p' m' y' p c' : ℝ) :
    -(m + y) * p' + m + (t * m' + y * p') + (p - c') * y' =
      m * (1 - p') + t * m' + (p - c') * y' := by
  ring

/-- Feenstra, (7.3), third line, p. 215: with `p = p* + t`, `1 - p' = -dp*/dt`, so the change in
welfare is `t m' - m dp*/dt + [p - C'(y)] y'` (efficiency cost, terms of trade, price–cost
margin). -/
theorem equation_7_3_third (m t p' ps' m' y' p c' : ℝ) (h : p' = ps' + 1) :
    m * (1 - p') + t * m' + (p - c') * y' = t * m' - m * ps' + (p - c') * y' := by
  rw [h]
  ring

/-- Feenstra, (7.3), p. 215, in the form of its third line: when the domestic price is
`p(t) = p*(t) + t` along a differentiable path of the world price `p*`,
`dW/dt = t m' - m dp*/dt + [p - C'(y)] y'`. -/
theorem equation_7_3_tariff {V C ps m y : ℝ → ℝ} {L t ps' m' y' c' : ℝ}
    (hV : HasDerivAt V (-(m t + y t)) (ps t + t)) (hps : HasDerivAt ps ps' t)
    (hm : HasDerivAt m m' t) (hy : HasDerivAt y y' t) (hC : HasDerivAt C c' (y t)) :
    HasDerivAt (tariffWelfare V C (fun s => ps s + s) m y L)
      (t * m' - m t * ps' + (ps t + t - c') * y') t := by
  have h := equation_7_3 (L := L) (p := fun s => ps s + s) hV (hps.add (hasDerivAt_id t)) hm hy hC
  convert h using 1
  ring

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Perfect competition, small country (Feenstra, Ch. 7, pp. 215–218)

The world price `p*` is fixed, the domestic price is `p = p* + t`, domestic supply `y = S(p)`
satisfies price = marginal cost `C'(S(p)) = p`, imports are `m = M(p) = d(p) - S(p)` and
`V'(p) = -d(p)` (the envelope result (7.1)). `smallCountryWelfare` is (7.2) in this setting.

* `equation_7_4`: `dW/dt = t M'(p* + t)` (exact derivative); `equation_7_4_prime`: `dW/dt = 0` at
  `t = 0`.
* `smallCountry_supply_deriv`: from `C'(S(p)) = p`, `S'(p) = 1/C''`, so
  `dm/dp = d'(p) - 1/C''` (`smallCountry_dm_dp`), negative when `d' < 0 < C''`
  (`smallCountry_dm_dp_neg`).
* `equation_7_5`: `d²W/dt²` at `t = 0` equals `dm/dp < 0` (`HasDerivAt` of `deriv W`), assuming
  only that `dm/dp` is continuous at `p*`.
* `smallCountry_unique_critical`, `smallCountry_globalMax`: with `dm/dp < 0` at every price, `t = 0`
  is the only critical point and a strict global maximum: the optimal tariff is zero.
  `smallCountry_globalMax_of_local_slope_false`: the sign of `dm/dp` at `t = 0` alone is not
  enough.
* `equation_7_6`: the second-order Taylor approximation (7.6)–(7.7) with an explicit `o(t²)`
  remainder; `equation_7_7`: for linear import demand it is exact,
  `W(t) - W(0) = ½ t² dm/dp = ½ Δp Δm < 0`; `equation_7_7_prime` and `equation_7_7_prime_example`
  (10% tariff, elasticity 2 ⇒ 1% of import spending).
* `figure_7_1_areas`: `-(a + b + c + d) + a + c = -(b + d)`.
* `smallCountry_example`: an explicit economy satisfying every hypothesis.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- A shift of the argument: if `f` has derivative `f'` at `a + x`, then `s ↦ f(a + s)` has
derivative `f'` at `x`. -/
theorem smallCountry_hasDerivAt_shift {f : ℝ → ℝ} {f' a x : ℝ} (h : HasDerivAt f f' (a + x)) :
    HasDerivAt (fun s => f (a + s)) f' x := by
  have h2 := h.comp x ((hasDerivAt_id' x).const_add a)
  rw [mul_one] at h2
  exact h2

/-- Feenstra, welfare (7.2), p. 214, for a small country under perfect competition (p. 215): the
domestic price is `p* + t`, supply `S(p* + t)` and imports `d(p* + t) - S(p* + t)`. -/
def smallCountryWelfare (V C d S : ℝ → ℝ) (L pstar t : ℝ) : ℝ :=
  tariffWelfare V C (fun s => pstar + s) (fun s => d (pstar + s) - S (pstar + s))
    (fun s => S (pstar + s)) L t

/-- Feenstra, (7.4), p. 216: for a small country under perfect competition,
`dW/dt = t (dm/dp)` with `dm/dp = d'(p) - S'(p)` at `p = p* + t`. -/
theorem equation_7_4 {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ} (hV : ∀ q, HasDerivAt V (-d q) q)
    (hd : ∀ q, HasDerivAt d (d' q) q) (hS : ∀ q, HasDerivAt S (S' q) q)
    (hC : ∀ y, HasDerivAt C (dC y) y) (hfoc : ∀ q, dC (S q) = q) (t : ℝ) :
    HasDerivAt (smallCountryWelfare V C d S L pstar)
      (t * (d' (pstar + t) - S' (pstar + t))) t := by
  have hm : HasDerivAt (fun s => d (pstar + s) - S (pstar + s))
      (d' (pstar + t) - S' (pstar + t)) t :=
    (smallCountry_hasDerivAt_shift (hd _)).fun_sub (smallCountry_hasDerivAt_shift (hS _))
  have hV' : HasDerivAt V
      (-((d (pstar + t) - S (pstar + t)) + S (pstar + t))) ((fun _ => pstar) t + t) := by
    simpa using hV (pstar + t)
  have h := equation_7_3_tariff (L := L) (C := C) hV' (hasDerivAt_const t pstar) hm
    (smallCountry_hasDerivAt_shift (hS _)) (hC _)
  rw [hfoc] at h
  unfold smallCountryWelfare
  convert h using 1
  ring

/-- Feenstra, (7.4′), p. 216: social welfare has a critical point at free trade. -/
theorem equation_7_4_prime {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) :
    HasDerivAt (smallCountryWelfare V C d S L pstar) 0 0 := by
  simpa using equation_7_4 (L := L) (pstar := pstar) hV hd hS hC hfoc 0

/-- Feenstra, p. 216 (below (7.5)): differentiating price = marginal cost, `C'(S(p)) = p`, gives
`S'(p) = 1/C''(S(p))`. -/
theorem smallCountry_supply_deriv {S dC : ℝ → ℝ} {q s' c'' : ℝ} (hS : HasDerivAt S s' q)
    (hdC : HasDerivAt dC c'' (S q)) (hfoc : ∀ᶠ r in 𝓝 q, dC (S r) = r) (hc : c'' ≠ 0) :
    s' = 1 / c'' := by
  have h1 : HasDerivAt (dC ∘ S) (c'' * s') q := hdC.comp q hS
  have h2 : HasDerivAt (dC ∘ S) 1 q := (hasDerivAt_id' q).congr_of_eventuallyEq hfoc
  have h := h1.unique h2
  field_simp
  linarith

/-- Feenstra, p. 216 (below (7.5)): `dm/dp = d'(p) - 1/C''`. -/
theorem smallCountry_dm_dp {d S dC : ℝ → ℝ} {q d' s' c'' : ℝ} (hS : HasDerivAt S s' q)
    (hdC : HasDerivAt dC c'' (S q)) (hfoc : ∀ᶠ r in 𝓝 q, dC (S r) = r) (hc : c'' ≠ 0)
    (hd : HasDerivAt d d' q) :
    HasDerivAt (fun r => d r - S r) (d' - 1 / c'') q := by
  rw [← smallCountry_supply_deriv hS hdC hfoc hc]
  exact hd.fun_sub hS

/-- Feenstra, p. 216 (below (7.5)): `dm/dp = d' - 1/C'' < 0` when `d' < 0` (concave utility) and
`C'' > 0` (the second-order condition). -/
theorem smallCountry_dm_dp_neg {d' c'' : ℝ} (hd : d' < 0) (hc : 0 < c'') : d' - 1 / c'' < 0 := by
  have : 0 < 1 / c'' := by positivity
  linarith

/-- If `g` is continuous at `0`, then `t ↦ t g(t)` has derivative `g(0)` at `0`. -/
theorem smallCountry_hasDerivAt_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]

/-- Feenstra, (7.5), p. 216: the second derivative of welfare at `t = 0` is `dm/dp` at `p*`
(assuming `dm/dp = d' - S'` is continuous at `p*`); it is negative by
`smallCountry_dm_dp_neg`. -/
theorem equation_7_5 {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) (hcont : ContinuousAt (fun q => d' q - S' q) pstar) :
    HasDerivAt (deriv (smallCountryWelfare V C d S L pstar)) (d' pstar - S' pstar) 0 := by
  have hderiv : deriv (smallCountryWelfare V C d S L pstar) =
      fun t => t * (d' (pstar + t) - S' (pstar + t)) :=
    funext fun t => (equation_7_4 (L := L) hV hd hS hC hfoc t).deriv
  rw [hderiv]
  have hg : ContinuousAt (fun t => d' (pstar + t) - S' (pstar + t)) 0 := by
    have hadd : ContinuousAt (fun t : ℝ => pstar + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    exact ContinuousAt.comp (g := fun q => d' q - S' q) (by simpa using hcont) hadd
  simpa using smallCountry_hasDerivAt_mul_zero hg

/-- Feenstra, p. 216: with `dm/dp < 0` at every price, `t = 0` is the only tariff at which (7.4)
vanishes. -/
theorem smallCountry_unique_critical {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) (hneg : ∀ q, d' q - S' q < 0) (t : ℝ) :
    deriv (smallCountryWelfare V C d S L pstar) t = 0 ↔ t = 0 := by
  rw [(equation_7_4 (L := L) (pstar := pstar) hV hd hS hC hfoc t).deriv]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (hneg _).ne
  · intro h
    rw [h, zero_mul]

/-- A function whose derivative is `t g(t)` with `g < 0` everywhere has a strict global maximum
at `0`. -/
theorem smallCountry_globalMax_of_deriv {W g : ℝ → ℝ} (hW : ∀ t, HasDerivAt W (t * g t) t)
    (hg : ∀ t, g t < 0) (t : ℝ) (ht : t ≠ 0) : W t < W 0 := by
  have hcont : Continuous W := continuous_iff_continuousAt.2 fun s => (hW s).continuousAt
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hmono : StrictMonoOn W (Iic 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0) hcont.continuousOn
        (fun s _ => (hW s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Iic] at hs
      exact mul_pos_of_neg_of_neg hs (hg s)
    exact hmono (mem_Iic.2 hlt.le) (mem_Iic.2 le_rfl) hlt
  · have hanti : StrictAntiOn W (Ici 0) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hcont.continuousOn
        (fun s _ => (hW s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      exact mul_neg_of_pos_of_neg hs (hg s)
    exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hgt.le) hgt

/-- Feenstra, p. 216: the optimal tariff for a small country is zero: with `dm/dp < 0` at every
price, free trade is a strict global maximum of welfare. -/
theorem smallCountry_globalMax {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) (hneg : ∀ q, d' q - S' q < 0) (t : ℝ) (ht : t ≠ 0) :
    smallCountryWelfare V C d S L pstar t < smallCountryWelfare V C d S L pstar 0 :=
  smallCountry_globalMax_of_deriv (g := fun s => d' (pstar + s) - S' (pstar + s))
    (equation_7_4 (L := L) hV hd hS hC hfoc) (fun _ => hneg _) t ht

/-- Feenstra, p. 216: the global-maximum argument needs `dm/dp < 0` at every tariff, not only at
`t = 0`: here `dW/dt = t g(t)` with `g(0) = -1 < 0`, yet `W(2) > W(0)`. -/
theorem smallCountry_globalMax_of_local_slope_false :
    ¬ ∀ W g : ℝ → ℝ, (∀ t, HasDerivAt W (t * g t) t) → g 0 < 0 → ∀ t, t ≠ 0 → W t < W 0 := by
  intro h
  have hW : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 4 / 4 - s ^ 2 / 2) (t * (t ^ 2 - 1)) t := by
    intro t
    have := ((hasDerivAt_pow 4 t).div_const 4).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    convert this using 1
    push_cast
    ring
  have := h _ _ hW (by norm_num) 2 (by norm_num)
  norm_num at this

/-- Feenstra, (7.6)–(7.7), p. 216: the second-order Taylor approximation of welfare around free
trade. If `dW/dt = t g(t)` (as in (7.4), `g(t) = dm/dp` at `p* + t`) and `g` is continuous at `0`,
then `W(t) - W(0) = ½ t² g(0) + o(t²)`. -/
theorem equation_7_6 {W g : ℝ → ℝ} (hW : ∀ t, HasDerivAt W (t * g t) t)
    (hg : ContinuousAt g 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, |t| < δ → |W t - W 0 - g 0 * t ^ 2 / 2| ≤ ε * t ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hh : ∀ s, HasDerivAt (fun r => W r - g 0 * (r * r) / 2) (s * g s - g 0 * s) s := by
    intro s
    have := (hW s).fun_sub (((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul (g 0)
      |>.div_const 2)
    convert this using 1
    ring
  have bound : ∀ s ∈ uIcc 0 t, ‖s * g s - g 0 * s‖ ≤ ε * |t| := by
    intro s hs
    have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    have hgs : |g s - g 0| < ε := by
      have := hball (x := s) (by simpa [Real.dist_eq] using hst.trans_lt ht)
      simpa [Real.dist_eq] using this
    rw [Real.norm_eq_abs, show s * g s - g 0 * s = s * (g s - g 0) by ring, abs_mul]
    calc |s| * |g s - g 0| ≤ |t| * ε :=
          mul_le_mul hst hgs.le (abs_nonneg _) (abs_nonneg _)
      _ = ε * |t| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hh s).hasDerivWithinAt) bound (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_zero, mul_zero, zero_div] at hmvt
  have he : W t - g 0 * (t * t) / 2 - W 0 = W t - W 0 - g 0 * t ^ 2 / 2 := by ring
  rw [he] at hmvt
  calc |W t - W 0 - g 0 * t ^ 2 / 2| ≤ ε * |t| * |t| := hmvt
    _ = ε * t ^ 2 := by rw [mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg t)]

/-- Feenstra, (7.7), p. 216, exact for linear import demand: if `dW/dt = t k` with constant
`k = dm/dp` (imports `M(p* + t) = M(p*) + k t`), then `W(t) - W(0) = ½ t² k = ½ Δp Δm`, negative
for `t ≠ 0` when `k < 0`. -/
theorem equation_7_7 {W M : ℝ → ℝ} {k pstar : ℝ} (hW : ∀ t, HasDerivAt W (t * k) t)
    (hM : ∀ q, M q = M pstar + k * (q - pstar)) (t : ℝ) :
    W t - W 0 = t ^ 2 * k / 2 ∧ t ^ 2 * k / 2 = t * (M (pstar + t) - M pstar) / 2 ∧
      (k < 0 → t ≠ 0 → W t - W 0 < 0) := by
  have hh : ∀ s, HasDerivAt (fun r => W r - k * (r * r) / 2) 0 s := by
    intro s
    have := (hW s).fun_sub (((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul k
      |>.div_const 2)
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0
  have h1 : W t - W 0 = t ^ 2 * k / 2 := by
    simp only [mul_zero, zero_div, sub_zero] at hconst
    linarith
  refine ⟨h1, by rw [hM (pstar + t)]; ring, fun hk ht => ?_⟩
  rw [h1]
  have : 0 < t ^ 2 := by positivity
  nlinarith

/-- Feenstra, (7.7′), p. 217: the deadweight loss relative to import spending,
`(½ t² dm/dp)/(p m) = ½ (t/p)² (dm/dp)(p/m)`. -/
theorem equation_7_7_prime (t p m k : ℝ) (hp : p ≠ 0) (hm : m ≠ 0) :
    (t ^ 2 * k / 2) / (p * m) = (t / p) ^ 2 * (k * (p / m)) / 2 := by
  field_simp

/-- Feenstra, p. 217: a 10% tariff with an import demand elasticity of 2 gives a deadweight loss
of 1% of import spending. -/
theorem equation_7_7_prime_example : (1 / 10 : ℝ) ^ 2 * (-2) / 2 = -(1 / 100) := by
  norm_num

/-- Feenstra, Figure 7.1, p. 217: the consumer surplus loss `-(a + b + c + d)`, producer surplus
gain `a` and tariff revenue `c` sum to minus the deadweight loss `b + d`. -/
theorem figure_7_1_areas (a b c d : ℝ) : -(a + b + c + d) + a + c = -(b + d) := by
  ring

/-- Feenstra, pp. 215–216, an instance: demand `d(p) = 10 - p` (consumer surplus
`V(p) = p²/2 - 10p`), costs `C(y) = y²/2` (supply `S(p) = p`), so `dm/dp = -2`; every hypothesis of
`smallCountry_globalMax` holds and free trade is the strict global optimum. -/
theorem smallCountry_example (L pstar t : ℝ) (ht : t ≠ 0) :
    smallCountryWelfare (fun q => q ^ 2 / 2 - 10 * q) (fun y => y ^ 2 / 2) (fun q => 10 - q)
        (fun q => q) L pstar t <
      smallCountryWelfare (fun q => q ^ 2 / 2 - 10 * q) (fun y => y ^ 2 / 2) (fun q => 10 - q)
        (fun q => q) L pstar 0 := by
  refine smallCountry_globalMax (d' := fun _ => -1) (S' := fun _ => 1) (dC := fun y => y)
    (fun q => ?_) (fun q => ?_) (fun q => hasDerivAt_id' q) (fun y => ?_) (fun _ => rfl)
    (fun _ => by norm_num) t ht
  · have := ((hasDerivAt_pow 2 q).div_const 2).fun_sub ((hasDerivAt_id' q).const_mul 10)
    convert this using 1
    push_cast
    ring
  · simpa using (hasDerivAt_id' q).const_sub 10
  · have := (hasDerivAt_pow 2 y).div_const 2
    convert this using 1
    push_cast
    ring

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Perfect competition, large country (Feenstra, Ch. 7, pp. 218–220)

The world price `p*(t)` now moves with the tariff along a differentiable path, `p = p* + t`, and
domestic supply, demand and imports `m = M(p) = d(p) - S(p)` are as in the small country.
`largeCountryWelfare` is (7.2) in this setting.

* `equation_7_8`: `dW/dt = t (dm/dp)(dp/dt) - m dp*/dt` (exact derivative).
* `largeCountry_foreignPrice_deriv`: with market clearing `M(p* + t) = X(p*)` (foreign export
  supply `X`), `dp*/dt = M'/(X' - M')`, and `dm/dt = dx/dt`; `largeCountry_foreignPrice_falls`:
  with `M' < 0 < X'`, `dp*/dt < 0` and `0 < dp/dt < 1` (Figure 7.2).
* `equation_7_9`: `dW/dt = -m dp*/dt > 0` at `t = 0`; `tariff_small_gain_of_deriv_pos` and
  `largeCountry_small_tariff_gain`: a small tariff raises welfare.
* `equation_7_10`, `equation_7_11` (`t*/p* = 1/ε*ₓ`, the inverse foreign export-supply elasticity),
  `equation_7_12` (the optimal tariff from the import-demand elasticity and pass-through), and
  `largeCountry_optimalTariff_pos`; `largeCountry_passThrough_lt_one_iff`
  (`dp/dt < 1 ⇔ dp*/dt < 0`).
* `figure_7_2_areas`: `-(a + b + c + d) + a + (c + e) = e - (b + d)`.
* `largeCountry_example`: an explicit economy (`d = 10 - p`, `S(p) = p`, `X(p*) = p*`) satisfying
  every hypothesis, where a small tariff raises welfare.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, welfare (7.2), p. 214, for a large country under perfect competition (p. 218): the
domestic price is `p*(t) + t`, supply `S(p)` and imports `d(p) - S(p)`. -/
def largeCountryWelfare (V C d S pstar : ℝ → ℝ) (L t : ℝ) : ℝ :=
  tariffWelfare V C (fun s => pstar s + s) (fun s => d (pstar s + s) - S (pstar s + s))
    (fun s => S (pstar s + s)) L t

/-- Feenstra, (7.8), p. 218: for a large country under perfect competition,
`dW/dt = t (dm/dp)(dp/dt) - m dp*/dt`, with `dp/dt = dp*/dt + 1`. -/
theorem equation_7_8 {V C d S d' S' dC pstar : ℝ → ℝ} {L t q : ℝ}
    (hV : ∀ r, HasDerivAt V (-d r) r) (hd : ∀ r, HasDerivAt d (d' r) r)
    (hS : ∀ r, HasDerivAt S (S' r) r) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ r, dC (S r) = r) (hps : HasDerivAt pstar q t) :
    HasDerivAt (largeCountryWelfare V C d S pstar L)
      (t * (d' (pstar t + t) - S' (pstar t + t)) * (q + 1) -
        (d (pstar t + t) - S (pstar t + t)) * q) t := by
  have hp : HasDerivAt (fun s => pstar s + s) (q + 1) t := hps.fun_add (hasDerivAt_id' t)
  have hy : HasDerivAt (fun s => S (pstar s + s)) (S' (pstar t + t) * (q + 1)) t :=
    (hS _).comp t hp
  have hm : HasDerivAt (fun s => d (pstar s + s) - S (pstar s + s))
      (d' (pstar t + t) * (q + 1) - S' (pstar t + t) * (q + 1)) t :=
    ((hd _).comp t hp).fun_sub hy
  have hV' : HasDerivAt V
      (-((d (pstar t + t) - S (pstar t + t)) + S (pstar t + t))) (pstar t + t) := by
    simpa using hV (pstar t + t)
  have h := equation_7_3_tariff (L := L) (C := C) hV' hps hm hy (hC _)
  rw [hfoc] at h
  unfold largeCountryWelfare
  convert h using 1
  ring

/-- Feenstra, p. 218 and Figure 7.2: differentiating market clearing `M(p* + t) = X(p*)` (home
imports equal foreign exports) along a differentiable path of `p*` gives
`(dm/dp)(dp/dt) = dx/dt` and `dp*/dt = M'/(X' - M')`. -/
theorem largeCountry_foreignPrice_deriv {M X pstar : ℝ → ℝ} {t M' X' q : ℝ}
    (hclear : ∀ᶠ s in 𝓝 t, M (pstar s + s) = X (pstar s))
    (hM : HasDerivAt M M' (pstar t + t)) (hX : HasDerivAt X X' (pstar t))
    (hps : HasDerivAt pstar q t) (hne : X' - M' ≠ 0) :
    M' * (q + 1) = X' * q ∧ q = M' / (X' - M') := by
  have h1 : HasDerivAt (fun s => M (pstar s + s)) (M' * (q + 1)) t :=
    hM.comp (h := fun s => pstar s + s) t (hps.fun_add (hasDerivAt_id' t))
  have h2 : HasDerivAt (fun s => M (pstar s + s)) (X' * q) t :=
    (hX.comp t hps).congr_of_eventuallyEq hclear
  have h := h1.unique h2
  refine ⟨h, ?_⟩
  field_simp
  linarith

/-- Feenstra, p. 218 and Figure 7.2: with downward-sloping import demand `M' < 0` and
upward-sloping foreign export supply `X' > 0`, the tariff lowers the world price,
`dp*/dt < 0`, and raises the domestic price by less than the tariff, `0 < dp/dt < 1`. -/
theorem largeCountry_foreignPrice_falls {M' X' q : ℝ} (hM : M' < 0) (hX : 0 < X')
    (hq : q = M' / (X' - M')) : q < 0 ∧ 0 < q + 1 ∧ q + 1 < 1 := by
  have hD : 0 < X' - M' := by linarith
  have hq1 : q + 1 = X' / (X' - M') := by rw [hq]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]; exact div_neg_of_neg_of_pos hM hD
  · rw [hq1]; exact div_pos hX hD
  · rw [hq1, div_lt_one hD]; linarith

/-- Feenstra, (7.9), p. 219: at free trade the derivative (7.8) is `-m dp*/dt`, positive when the
tariff lowers the world price. -/
theorem equation_7_9 (k q m : ℝ) (hm : 0 < m) (hq : q < 0) :
    (0 : ℝ) * k * (q + 1) - m * q = -m * q ∧ 0 < -m * q := by
  refine ⟨by ring, ?_⟩
  nlinarith

/-- If welfare has a positive derivative at `t = 0`, then every sufficiently small positive tariff
raises welfare. -/
theorem tariff_small_gain_of_deriv_pos {W : ℝ → ℝ} {w : ℝ} (hW : HasDerivAt W w 0)
    (hw : 0 < w) : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, W 0 < W t := by
  have hev := hW.tendsto_slope_zero_right.eventually_const_lt hw
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u, hu, fun t ht => ?_⟩
  have h : 0 < t⁻¹ • (W (0 + t) - W 0) := hsub ht
  simp only [zero_add, smul_eq_mul] at h
  by_contra hcon
  have hcon := not_lt.1 hcon
  have : t⁻¹ * (W t - W 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (by linarith)
  linarith

/-- Feenstra, (7.9), p. 219: for a large country, if the tariff lowers the world price
(`dp*/dt < 0`) and imports are positive at free trade, a small tariff raises welfare. -/
theorem largeCountry_small_tariff_gain {V C d S d' S' dC pstar : ℝ → ℝ} {L q : ℝ}
    (hV : ∀ r, HasDerivAt V (-d r) r) (hd : ∀ r, HasDerivAt d (d' r) r)
    (hS : ∀ r, HasDerivAt S (S' r) r) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ r, dC (S r) = r) (hps : HasDerivAt pstar q 0) (hq : q < 0)
    (hm : 0 < d (pstar 0 + 0) - S (pstar 0 + 0)) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      largeCountryWelfare V C d S pstar L 0 < largeCountryWelfare V C d S pstar L t := by
  have h := equation_7_8 (L := L) hV hd hS hC hfoc hps
  refine tariff_small_gain_of_deriv_pos h ?_
  rw [(equation_7_9 _ q _ hm hq).1]
  exact (equation_7_9 (d' (pstar 0 + 0) - S' (pstar 0 + 0)) q _ hm hq).2

/-- Feenstra, (7.10), p. 219: at an optimal tariff `t*` the derivative (7.8) vanishes, so
`t*/p* = (dp*/dt · m/p*) / ((dm/dp)(dp/dt))`. -/
theorem equation_7_10 {t pstar k p' q m : ℝ} (hfoc : t * k * p' - m * q = 0) (hps : pstar ≠ 0)
    (hkp : k * p' ≠ 0) : t / pstar = (q * m / pstar) / (k * p') := by
  obtain ⟨hk, hp'⟩ := mul_ne_zero_iff.1 hkp
  field_simp
  linarith

/-- Feenstra, (7.11), p. 220: with `m = x` and `(dm/dp)(dp/dt) = dx/dt = (dx/dp*)(dp*/dt)`, the
optimal tariff is the inverse of the foreign export-supply elasticity,
`t*/p* = (dp*/dt · x/p*)/(dx/dt) = 1/((dx/dp*)(p*/x))`. -/
theorem equation_7_11 {t pstar k p' q x X' : ℝ} (hfoc : t * k * p' - x * q = 0)
    (hdx : k * p' = X' * q) (hps : pstar ≠ 0) (hX : X' ≠ 0) (hq : q ≠ 0) (hx : x ≠ 0) :
    t / pstar = (q * x / pstar) / (X' * q) ∧ t / pstar = 1 / (X' * (pstar / x)) := by
  have hkp : k * p' ≠ 0 := by rw [hdx]; exact mul_ne_zero hX hq
  have h1 := equation_7_10 hfoc hps hkp
  rw [hdx] at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp

/-- Feenstra, (7.12), p. 220: the optimal tariff equals the inverse import-demand elasticity times
the ratio of foreign to domestic price changes,
`t*/p = ((dm/dp)(p/m))⁻¹ (dp*/dt)/(dp/dt)`. -/
theorem equation_7_12 {t p k p' q m : ℝ} (hfoc : t * k * p' - m * q = 0) (hp : p ≠ 0)
    (hk : k ≠ 0) (hp' : p' ≠ 0) : t / p = (k * (p / m))⁻¹ * (q / p') := by
  field_simp
  linarith

/-- Feenstra, p. 220 (below (7.12)): with a negative import-demand elasticity and `dp/dt > 0`,
the optimal tariff (7.12) is positive when `dp*/dt < 0`. -/
theorem largeCountry_optimalTariff_pos {p k p' q m : ℝ} (hp : 0 < p) (hm : 0 < m) (hk : k < 0)
    (hp' : 0 < p') (hq : q < 0) : 0 < (k * (p / m))⁻¹ * (q / p') := by
  have h1 : k * (p / m) < 0 := mul_neg_of_neg_of_pos hk (div_pos hp hm)
  exact mul_pos_of_neg_of_neg (inv_lt_zero.2 h1) (div_neg_of_neg_of_pos hq hp')

/-- Feenstra, p. 220 (and p. 221): with `p = p* + t`, pass-through below one, `dp/dt < 1`, is the
same as a terms-of-trade gain, `dp*/dt < 0`. -/
theorem largeCountry_passThrough_lt_one_iff {p' q : ℝ} (h : p' = q + 1) : p' < 1 ↔ q < 0 := by
  rw [h]
  constructor <;> intro h <;> linarith

/-- Feenstra, Figure 7.2, p. 219: consumer surplus loss `-(a + b + c + d)`, producer surplus
gain `a` and tariff revenue `c + e` sum to the terms-of-trade gain `e` less the deadweight loss
`b + d`. -/
theorem figure_7_2_areas (a b c d e : ℝ) : -(a + b + c + d) + a + (c + e) = e - (b + d) := by
  ring

/-- Feenstra, pp. 218–219, an instance: demand `d(p) = 10 - p` (consumer surplus
`V(p) = p²/2 - 10p`), costs `C(y) = y²/2` (supply `S(p) = p`), foreign export supply
`X(p*) = p*`. Market clearing `10 - 2(p* + t) = p*` gives `p*(t) = (10 - 2t)/3`, so
`dp*/dt = -2/3`, and a small tariff raises welfare. -/
theorem largeCountry_example (L : ℝ) :
    (∀ s : ℝ, (10 - 2 * ((10 - 2 * s) / 3 + s)) = (10 - 2 * s) / 3) ∧
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      largeCountryWelfare (fun r => r ^ 2 / 2 - 10 * r) (fun y => y ^ 2 / 2) (fun r => 10 - r)
          (fun r => r) (fun s => (10 - 2 * s) / 3) L 0 <
        largeCountryWelfare (fun r => r ^ 2 / 2 - 10 * r) (fun y => y ^ 2 / 2) (fun r => 10 - r)
          (fun r => r) (fun s => (10 - 2 * s) / 3) L t := by
  refine ⟨fun s => by ring, ?_⟩
  have hps : HasDerivAt (fun s : ℝ => (10 - 2 * s) / 3) (-2 / 3) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 10).div_const 3
    convert this using 1
    ring
  refine largeCountry_small_tariff_gain (d' := fun _ => -1) (S' := fun _ => 1)
    (dC := fun y => y) (fun r => ?_) (fun r => ?_) (fun r => hasDerivAt_id' r) (fun y => ?_)
    (fun _ => rfl) hps (by norm_num) (by norm_num)
  · have := ((hasDerivAt_pow 2 r).div_const 2).fun_sub ((hasDerivAt_id' r).const_mul 10)
    convert this using 1
    push_cast
    ring
  · simpa using (hasDerivAt_id' r).const_sub 10
  · have := (hasDerivAt_pow 2 y).div_const 2
    convert this using 1
    push_cast
    ring

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Tariffs against a foreign monopolist (Feenstra, Ch. 7, pp. 221–224)

A foreign monopolist sells `x` in the home market with inverse demand `p(x)` (derivatives `dP`,
`d2P`) and costs `C*(x)` (derivatives `dCs`, `d2Cs`). Comparative statics are exact derivatives
along a differentiable path `x(t)` of solutions of the first-order condition (an implicit-function
argument in one variable, with the second-order condition as hypothesis).

Specific tariff:
* `foreignMonopolyProfit` (7.13); `equation_7_14` (first-order condition), `equation_7_14_second`
  (`π*'' = 2p' + xp'' - C*''`).
* `equation_7_15`: `dx/dt = 1/π*'' < 0`; `equation_7_16`: `dp/dt = p'/π*'' > 0`;
  `equation_7_17`: `dp/dt < 1 ⇔ p' > π*''`, and `dp*/dt < 0 ⇔ dp/dt < 1`;
  `equation_7_17_prime`: with `C*'' = 0`, `⇔ p' + xp'' < 0`; `foreignMonopoly_concave_demand`
  (linear or concave demand satisfies (7.17′)).
* `foreignMonopoly_constElasticity_hasDerivAt`, `foreignMonopoly_constElasticity`: with constant
  elasticity `η = 1/k > 1`, `p(x) = A x^(-k)`, marginal revenue `(1 - k) p` is flatter than demand,
  (7.17′) fails and the pass-through is `1/(1 - k) > 1`, so `dp*/dt > 0` (an import subsidy is
  optimal).
* `foreignMonopolyWelfare`, `foreignMonopoly_welfare_deriv`: `dW/dt = t dx/dt - x dp*/dt`;
  `figure_7_3_areas`; `branderSpencer_a`: Brander–Spencer theorem (a), p. 223, with the instance
  `branderSpencer_a_example`.

Ad valorem tariff:
* `foreignMonopolyAdValoremProfit` (7.18), `equation_7_18`; `foreignMonopolyElasticity`
  `η = -p/(x p')`; `equation_7_19`, `equation_7_19_prime`; `equation_7_19_printed_false`: with the
  elasticity as printed, `η = p/(x p')`, (7.19) is false (sign misprint).
* `foreignMonopoly_adValorem_dx`: `dx/dτ < 0`, `dp/dτ > 0`; `equation_7_20`:
  `dp*/dτ = -η' C*' (dx/dτ)/(η - 1)²` and `dp*/dτ < 0 ⇔ η' < 0`.
* `adValoremWelfare`, `adValoremWelfare_deriv`, `branderSpencer_b`: Brander–Spencer theorem (b),
  p. 223, with the instance `branderSpencer_b_example`.

* `problem_7_2`, `problem_7_2_welfare_max`: linear demand `p = a - bx`, constant marginal cost
  `c`: pass-through `1/2`, and the optimal specific tariff (7.12) is `(a - c)/3`, a global
  maximum of welfare.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, foreign profits (7.13), p. 221: `π*(x) = x[p(x) - t] - C*(x)`. -/
def foreignMonopolyProfit (P Cs : ℝ → ℝ) (t x : ℝ) : ℝ := x * (P x - t) - Cs x

/-- Feenstra, (7.14), p. 221: `π*'(x) = p(x) + x p'(x) - [C*'(x) + t]`. -/
theorem equation_7_14 {P Cs : ℝ → ℝ} {t x p' c' : ℝ} (hP : HasDerivAt P p' x)
    (hC : HasDerivAt Cs c' x) :
    HasDerivAt (foreignMonopolyProfit P Cs t) (P x + x * p' - (c' + t)) x := by
  have h := ((hasDerivAt_id' x).fun_mul (hP.sub_const t)).fun_sub hC
  unfold foreignMonopolyProfit
  convert h using 1
  ring

/-- Feenstra, second-order condition below (7.15), p. 221: the derivative of the first-order
condition (7.14) in `x` is `π*''(x) = 2p'(x) + x p''(x) - C*''(x)`. -/
theorem equation_7_14_second {P dP dCs : ℝ → ℝ} {t x p'' c'' : ℝ} (hP : HasDerivAt P (dP x) x)
    (hdP : HasDerivAt dP p'' x) (hdC : HasDerivAt dCs c'' x) :
    HasDerivAt (fun x => P x + x * dP x - (dCs x + t)) (2 * dP x + x * p'' - c'') x := by
  have h := (hP.fun_add ((hasDerivAt_id' x).fun_mul hdP)).fun_sub (hdC.add_const t)
  convert h using 1
  ring

/-- Feenstra, (7.15), p. 221: along a differentiable path `x(t)` of solutions of (7.14), with the
second-order condition `π*'' < 0`, `dx/dt = 1/π*'' < 0`. -/
theorem equation_7_15 {P dP dCs xp : ℝ → ℝ} {t₀ x' p'' c'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s) = 0)
    (hx : HasDerivAt xp x' t₀) (hP : HasDerivAt P (dP (xp t₀)) (xp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀)) (hdC : HasDerivAt dCs c'' (xp t₀))
    (hsoc : 2 * dP (xp t₀) + xp t₀ * p'' - c'' < 0) :
    x' = 1 / (2 * dP (xp t₀) + xp t₀ * p'' - c'') ∧ x' < 0 := by
  set π2 := 2 * dP (xp t₀) + xp t₀ * p'' - c''
  have hF := equation_7_14_second (t := 0) hP hdP hdC
  have hG : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s))
      (π2 * x' - 1) t₀ := by
    have := (hF.comp t₀ hx).fun_sub (hasDerivAt_id' t₀)
    convert this using 1
    · funext s
      simp only [Function.comp_apply]
      ring
  have hz : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfoc
  have h := hG.unique hz
  have hx' : x' = 1 / π2 := by
    rw [eq_div_iff hsoc.ne]
    linarith
  refine ⟨hx', ?_⟩
  rw [hx']
  exact one_div_neg.2 hsoc

/-- Feenstra, (7.16), p. 221: the import price `p(x(t))` rises with the tariff,
`dp/dt = p'(x)/π*''(x) > 0`. -/
theorem equation_7_16 {P dP dCs xp : ℝ → ℝ} {t₀ x' p'' c'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s) = 0)
    (hx : HasDerivAt xp x' t₀) (hP : HasDerivAt P (dP (xp t₀)) (xp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀)) (hdC : HasDerivAt dCs c'' (xp t₀))
    (hsoc : 2 * dP (xp t₀) + xp t₀ * p'' - c'' < 0) (hslope : dP (xp t₀) < 0) :
    HasDerivAt (fun s => P (xp s)) (dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * p'' - c'')) t₀ ∧
      0 < dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * p'' - c'') := by
  obtain ⟨hx', -⟩ := equation_7_15 hfoc hx hP hdP hdC hsoc
  refine ⟨?_, div_pos_of_neg_of_neg hslope hsoc⟩
  have := hP.comp t₀ hx
  rw [hx', mul_one_div] at this
  exact this

/-- Feenstra, (7.17), p. 221: with `π*'' < 0`, the pass-through `p'/π*''` is below one if and only
if `p' > π*''`; and since `p* = p - t`, `dp*/dt < 0` if and only if `dp/dt < 1`. -/
theorem equation_7_17 {p' π2 : ℝ} (hsoc : π2 < 0) :
    (p' / π2 < 1 ↔ π2 < p') ∧ (p' / π2 - 1 < 0 ↔ p' / π2 < 1) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  rw [div_lt_one_of_neg hsoc]

/-- Feenstra, (7.17′), p. 222: with constant marginal cost (`C*'' = 0`), `p' > π*'' = 2p' + xp''`
if and only if `p' + x p'' < 0`: marginal revenue is steeper than demand. -/
theorem equation_7_17_prime (p' p'' x : ℝ) : 2 * p' + x * p'' - 0 < p' ↔ p' + x * p'' < 0 := by
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 222: (7.17′) holds for linear or concave demand curves. -/
theorem foreignMonopoly_concave_demand {p' p'' x : ℝ} (hp : p' < 0) (hpp : p'' ≤ 0)
    (hx : 0 ≤ x) : p' + x * p'' < 0 := by
  nlinarith

/-- Derivatives of the constant-elasticity inverse demand `p(x) = A x^(-k)` (elasticity
`η = 1/k`) at `x > 0`. -/
theorem foreignMonopoly_constElasticity_hasDerivAt (A k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => A * x ^ (-k)) (-k * A * x ^ (-k - 1)) x ∧
      HasDerivAt (fun x => -k * A * x ^ (-k - 1)) (k * (k + 1) * A * x ^ (-k - 2)) x := by
  constructor
  · have := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hx.ne')).const_mul A
    convert this using 1
    ring
  · have := (Real.hasDerivAt_rpow_const (p := -k - 1) (Or.inl hx.ne')).const_mul (-k * A)
    rw [show -k - 1 - 1 = -k - 2 by ring] at this
    convert this using 1
    ring

/-- Feenstra, pp. 222–223: with constant elasticity `η = 1/k > 1` (`p = A x^(-k)`, `0 < k < 1`),
marginal revenue is `(1 - k) p`, so `-mr' = -(1 - k) p' < -p'`: marginal revenue is flatter than
demand; (7.17′) fails (`p' + x p'' > 0`) although the second-order condition holds, and the
pass-through is `1/(1 - k) > 1`, so the foreign price rises with the tariff. -/
theorem foreignMonopoly_constElasticity {A k x : ℝ} (hA : 0 < A) (hk0 : 0 < k) (hk1 : k < 1)
    (hx : 0 < x) :
    A * x ^ (-k) + x * (-k * A * x ^ (-k - 1)) = (1 - k) * (A * x ^ (-k)) ∧
      -((1 - k) * (-k * A * x ^ (-k - 1))) < -(-k * A * x ^ (-k - 1)) ∧
      0 < -k * A * x ^ (-k - 1) + x * (k * (k + 1) * A * x ^ (-k - 2)) ∧
      2 * (-k * A * x ^ (-k - 1)) + x * (k * (k + 1) * A * x ^ (-k - 2)) < 0 ∧
      (-k * A * x ^ (-k - 1)) / (2 * (-k * A * x ^ (-k - 1)) +
        x * (k * (k + 1) * A * x ^ (-k - 2))) = 1 / (1 - k) ∧ 1 < 1 / (1 - k) := by
  have e1 : x * x ^ (-k - 1) = x ^ (-k) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    ring_nf
  have e2 : x * x ^ (-k - 2) = x ^ (-k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    ring_nf
  have hpos : 0 < x ^ (-k - 1) := Real.rpow_pos_of_pos hx _
  have h2 : x * (k * (k + 1) * A * x ^ (-k - 2)) = k * (k + 1) * A * x ^ (-k - 1) := by
    rw [← e2]
    ring
  have hden : 2 * (-k * A * x ^ (-k - 1)) + x * (k * (k + 1) * A * x ^ (-k - 2)) =
      k * (k - 1) * A * x ^ (-k - 1) := by
    rw [h2]
    ring
  have hkA : 0 < k * A * x ^ (-k - 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : x * (-k * A * x ^ (-k - 1)) = -k * A * (x * x ^ (-k - 1)) := by ring
    rw [this, e1]
    ring
  · nlinarith
  · rw [h2]
    nlinarith
  · rw [hden]
    have : 0 < 1 - k := by linarith
    nlinarith
  · rw [hden]
    have hk1' : 1 - k ≠ 0 := by linarith
    have hne : k * (k - 1) * A * x ^ (-k - 1) ≠ 0 := by
      have : k * (k - 1) * A * x ^ (-k - 1) = (k - 1) * (k * A * x ^ (-k - 1)) := by ring
      rw [this]
      exact mul_ne_zero (by linarith) hkA.ne'
    rw [div_eq_div_iff hne hk1']
    ring
  · rw [lt_one_div (by norm_num) (by linarith)]
    linarith

/-- Feenstra, welfare (7.2), p. 214, under foreign monopoly: imports `x(t)`, import price
`p(x(t))`, no domestic industry. -/
def foreignMonopolyWelfare (V P xp : ℝ → ℝ) (L t : ℝ) : ℝ :=
  tariffWelfare V (fun _ => 0) (fun s => P (xp s)) xp (fun _ => 0) L t

/-- Feenstra, (7.3) and (7.8), pp. 215–218, under foreign monopoly: with `V'(p) = -x` (home
consumption equals imports), `dW/dt = t dx/dt - x dp*/dt`, where `dp*/dt = dp/dt - 1`. -/
theorem foreignMonopoly_welfare_deriv {V P xp : ℝ → ℝ} {L t x' p' : ℝ}
    (hV : HasDerivAt V (-xp t) (P (xp t))) (hx : HasDerivAt xp x' t)
    (hP : HasDerivAt P p' (xp t)) :
    HasDerivAt (foreignMonopolyWelfare V P xp L) (t * x' - xp t * (p' * x' - 1)) t := by
  have hV' : HasDerivAt V (-(xp t + (fun _ => (0 : ℝ)) t)) ((fun s => P (xp s)) t) := by
    simpa using hV
  have h := equation_7_3 (L := L) (C := fun _ => 0) hV' (hP.comp t hx) hx (hasDerivAt_const t 0)
    (hasDerivAt_const _ 0)
  unfold foreignMonopolyWelfare
  convert h using 1
  · exact rfl
  · ring

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223: against a foreign monopolist with
constant marginal cost `c`, if marginal revenue is steeper than demand (`p' + x p'' < 0`, (7.17′))
then a specific tariff improves the terms of trade (`dp*/dt < 0`) and a small tariff raises home
welfare. -/
theorem branderSpencer_a {V P dP xp : ℝ → ℝ} {L c x' p'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 0, P (xp s) + xp s * dP (xp s) - (c + s) = 0)
    (hx : HasDerivAt xp x' 0) (hP : HasDerivAt P (dP (xp 0)) (xp 0))
    (hdP : HasDerivAt dP p'' (xp 0)) (hslope : dP (xp 0) < 0)
    (hmr : dP (xp 0) + xp 0 * p'' < 0) (hx0 : 0 < xp 0)
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    dP (xp 0) * x' - 1 < 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare V P xp L 0 < foreignMonopolyWelfare V P xp L t := by
  have hsoc : 2 * dP (xp 0) + xp 0 * p'' - 0 < 0 := by linarith
  obtain ⟨hx', -⟩ := equation_7_15 (dCs := fun _ => c) hfoc hx hP hdP (hasDerivAt_const _ c) hsoc
  have hpt : dP (xp 0) * x' < 1 := by
    rw [hx', ← div_eq_mul_one_div]
    exact (equation_7_17 hsoc).1.2 (by linarith)
  have hq : dP (xp 0) * x' - 1 < 0 := by linarith
  refine ⟨hq, tariff_small_gain_of_deriv_pos (foreignMonopoly_welfare_deriv (L := L) hV hx hP) ?_⟩
  simp only [zero_mul, zero_sub]
  nlinarith

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, an instance: inverse demand
`p(x) = 10 - x` (consumer surplus `V(p) = (10 - p)²/2`), marginal cost `2`, sales
`x(t) = (8 - t)/2`; every hypothesis of `branderSpencer_a` holds. -/
theorem branderSpencer_a_example (L : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - x) (fun t => (8 - t) / 2)
          L 0 <
        foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - x)
          (fun t => (8 - t) / 2) L t := by
  have hP : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 10 - x) (-1) x := fun x => by
    simpa using (hasDerivAt_id' x).const_sub 10
  have hx : HasDerivAt (fun t : ℝ => (8 - t) / 2) (-1 / 2) 0 := by
    simpa [neg_div] using ((hasDerivAt_id' (0 : ℝ)).const_sub 8).div_const 2
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-((8 - 0) / 2)) (10 - (8 - 0) / 2) := by
    have := (((hasDerivAt_id' (10 - (8 - 0) / 2 : ℝ)).const_sub 10).pow 2).div_const 2
    convert this using 1
    norm_num
  exact (branderSpencer_a (dP := fun _ => -1) (c := 2) (p'' := 0)
    (Eventually.of_forall fun s => by ring) hx (hP _) (hasDerivAt_const _ _) (by norm_num)
    (by norm_num) (by norm_num) hV).2

/-- Feenstra, Figure 7.3, p. 222: the consumer surplus loss `-(c + d)` and the tariff revenue
`c + e` sum to `e - d`. -/
theorem figure_7_3_areas (c d e : ℝ) : -(c + d) + (c + e) = e - d := by
  ring

/-- Feenstra, foreign profits under an ad valorem tariff (7.18), p. 223:
`π*(x) = x p(x)/(1 + τ) - C*(x)`. -/
noncomputable def foreignMonopolyAdValoremProfit (P Cs : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  x * P x / (1 + τ) - Cs x

/-- Feenstra, first-order condition for (7.18), p. 223: `π*' = (p + x p')/(1 + τ) - C*'`. -/
theorem equation_7_18 {P Cs : ℝ → ℝ} {τ x p' c' : ℝ} (hP : HasDerivAt P p' x)
    (hC : HasDerivAt Cs c' x) :
    HasDerivAt (foreignMonopolyAdValoremProfit P Cs τ) ((P x + x * p') / (1 + τ) - c') x := by
  have h := (((hasDerivAt_id' x).fun_mul hP).div_const (1 + τ)).fun_sub hC
  unfold foreignMonopolyAdValoremProfit
  convert h using 1
  ring

/-- Feenstra, the elasticity of demand used in (7.19), p. 223, with the sign that makes (7.19)
true: `η(x) = -(dx/dp)(p/x) = -p/(x p'(x))`. -/
noncomputable def foreignMonopolyElasticity (p x p' : ℝ) : ℝ := -p / (x * p')

/-- Feenstra, (7.19), p. 223: with `η = -p/(x p')`, marginal revenue is `p + x p' = p(1 - 1/η)`,
so the first-order condition `p + x p' = (1 + τ) C*'` reads `p(1 - 1/η) = (1 + τ) C*'`. -/
theorem equation_7_19 {p x p' τ c : ℝ} (hp : p ≠ 0) :
    p * (1 - 1 / foreignMonopolyElasticity p x p') = p + x * p' ∧
      (p + x * p' = (1 + τ) * c ↔
        p * (1 - 1 / foreignMonopolyElasticity p x p') = (1 + τ) * c) := by
  have h : p * (1 - 1 / foreignMonopolyElasticity p x p') = p + x * p' := by
    unfold foreignMonopolyElasticity
    rw [one_div_div]
    field_simp
    ring
  exact ⟨h, by rw [h]⟩

/-- Feenstra, p. 223, misprint: with the elasticity as printed, `η = (dx/dp)(p/x) = p/(x p')`
(without the minus sign), (7.19) `p(1 - 1/η) = p + x p'` is false: at `p = x = 1`, `p' = -1` the
left side is `2` and the right side `0`. -/
theorem equation_7_19_printed_false :
    ¬ ∀ p x p' : ℝ, p ≠ 0 → x * p' ≠ 0 → p * (1 - 1 / (p / (x * p'))) = p + x * p' := by
  intro h
  have := h 1 1 (-1) one_ne_zero (by norm_num)
  norm_num at this

/-- Feenstra, (7.19′), p. 223: from (7.19), the price received by the exporter is
`p* = p/(1 + τ) = [η/(η - 1)] C*'`. -/
theorem equation_7_19_prime {p τ c η : ℝ} (hτ : 1 + τ ≠ 0) (hη0 : η ≠ 0) (hη1 : η - 1 ≠ 0)
    (hfoc : p * (1 - 1 / η) = (1 + τ) * c) : p / (1 + τ) = η / (η - 1) * c := by
  have h1 : p * (η - 1) = (1 + τ) * c * η := by
    rw [← hfoc]
    field_simp
  field_simp
  linarith

/-- Feenstra, p. 223 (above (7.19′)): under an ad valorem tariff with constant marginal cost
`c > 0` and downward-sloping marginal revenue `2p' + x p'' < 0` (the second-order condition),
along a differentiable path of solutions of `p + x p' = (1 + τ) c`,
`dx/dτ = c/(2p' + xp'') < 0`, and `dp/dτ = p' dx/dτ > 0` when `p' < 0`. -/
theorem foreignMonopoly_adValorem_dx {P dP xp : ℝ → ℝ} {τ₀ x' p'' c : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 τ₀, P (xp s) + xp s * dP (xp s) - (1 + s) * c = 0)
    (hx : HasDerivAt xp x' τ₀) (hP : HasDerivAt P (dP (xp τ₀)) (xp τ₀))
    (hdP : HasDerivAt dP p'' (xp τ₀)) (hmr : 2 * dP (xp τ₀) + xp τ₀ * p'' < 0) (hc : 0 < c)
    (hslope : dP (xp τ₀) < 0) :
    x' = c / (2 * dP (xp τ₀) + xp τ₀ * p'') ∧ x' < 0 ∧ 0 < dP (xp τ₀) * x' := by
  have hF := equation_7_14_second (t := 0) (dCs := fun _ => 0) hP hdP (hasDerivAt_const _ 0)
  have hG : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (1 + s) * c)
      ((2 * dP (xp τ₀) + xp τ₀ * p'' - 0) * x' - c) τ₀ := by
    have := (hF.comp τ₀ hx).fun_sub (((hasDerivAt_id' τ₀).const_add 1).mul_const c)
    convert this using 1
    · funext s
      simp only [Function.comp_apply]
      ring
    · ring
  have hz : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (1 + s) * c) 0 τ₀ :=
    (hasDerivAt_const τ₀ (0 : ℝ)).congr_of_eventuallyEq hfoc
  have h := hG.unique hz
  have hx' : x' = c / (2 * dP (xp τ₀) + xp τ₀ * p'') := by
    rw [eq_div_iff hmr.ne]
    linear_combination h
  have hneg : x' < 0 := by rw [hx']; exact div_neg_of_pos_of_neg hc hmr
  exact ⟨hx', hneg, mul_pos_of_neg_of_neg hslope hneg⟩

/-- Feenstra, (7.20), p. 223: with constant marginal cost `c`, if `p*(τ) = c η/(η - 1)` along the
path `x(τ)` ((7.19′)), then `dp*/dτ = [η'/(η - 1) - η η'/(η - 1)²] c dx/dτ
= -η' c (dx/dτ)/(η - 1)²`. -/
theorem equation_7_20 {pstar η xp : ℝ → ℝ} {τ₀ x' η' c : ℝ}
    (hps : ∀ᶠ s in 𝓝 τ₀, pstar s = c * (η (xp s) / (η (xp s) - 1)))
    (hx : HasDerivAt xp x' τ₀) (hη : HasDerivAt η η' (xp τ₀)) (hη1 : η (xp τ₀) - 1 ≠ 0) :
    HasDerivAt pstar (-(η' * x') * c / (η (xp τ₀) - 1) ^ 2) τ₀ ∧
      (η' / (η (xp τ₀) - 1) - η (xp τ₀) * η' / (η (xp τ₀) - 1) ^ 2) * x' * c =
        -(η' * x') * c / (η (xp τ₀) - 1) ^ 2 := by
  have hcomp := hη.comp τ₀ hx
  have hq := ((hcomp.fun_div (hcomp.sub_const 1) hη1).const_mul c)
  simp only [Function.comp_apply] at hq
  constructor
  · refine HasDerivAt.congr_of_eventuallyEq ?_ hps
    convert hq using 1
    field_simp
    ring
  · field_simp
    ring

/-- Feenstra, p. 223 (below (7.20)): since `dx/dτ < 0` and `c > 0`, the ad valorem tariff lowers
the foreign price, `dp*/dτ < 0`, if and only if `η'(x) < 0`. -/
theorem equation_7_20_sign {η1 x' η' c : ℝ} (hx : x' < 0) (hc : 0 < c) (hη1 : η1 - 1 ≠ 0) :
    -(η' * x') * c / (η1 - 1) ^ 2 < 0 ↔ η' < 0 := by
  have hsq : 0 < (η1 - 1) ^ 2 := by positivity
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · linarith
    · by_contra hcon
      have h3 : η' * x' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hx.le
      nlinarith
  · intro h
    right
    have : 0 < η' * x' := mul_pos_of_neg_of_neg h hx
    exact ⟨by nlinarith, hsq⟩

/-- Feenstra, welfare (7.2), p. 214, under an ad valorem tariff on a foreign monopolist: the import
price is `p = (1 + τ) p*(τ)` and tariff revenue is `τ p* x`. -/
def adValoremWelfare (V pstar xp : ℝ → ℝ) (L τ : ℝ) : ℝ :=
  V ((1 + τ) * pstar τ) + (L + τ * pstar τ * xp τ)

/-- Feenstra, p. 223: with `V'(p) = -x`, at free trade `dW/dτ = -x dp*/dτ`. -/
theorem adValoremWelfare_deriv {V pstar xp : ℝ → ℝ} {L q x' : ℝ}
    (hV : HasDerivAt V (-xp 0) ((1 + 0) * pstar 0)) (hps : HasDerivAt pstar q 0)
    (hx : HasDerivAt xp x' 0) :
    HasDerivAt (adValoremWelfare V pstar xp L) (-xp 0 * q) 0 := by
  have hp : HasDerivAt (fun τ => (1 + τ) * pstar τ) (1 * pstar 0 + (1 + 0) * q) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_mul hps
  have h := (hV.comp (h := fun τ => (1 + τ) * pstar τ) 0 hp).fun_add
    ((hasDerivAt_const (0 : ℝ) L).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_mul hps).fun_mul hx))
  unfold adValoremWelfare
  convert h using 1
  · funext τ
    simp only [Function.comp_apply]
  · ring

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223: against a foreign monopolist with
constant marginal cost `c > 0`, if the elasticity of demand rises as imports fall (`η'(x) < 0`),
then a small ad valorem tariff lowers the foreign price (`dp*/dτ < 0`) and raises home welfare.
The path `x(τ)` solves the first-order condition (7.19) with downward-sloping marginal revenue,
and `p*(τ) = c η/(η - 1)` is (7.19′). -/
theorem branderSpencer_b {V P dP xp pstar η : ℝ → ℝ} {L c x' p'' η' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 0, P (xp s) + xp s * dP (xp s) - (1 + s) * c = 0)
    (hx : HasDerivAt xp x' 0) (hP : HasDerivAt P (dP (xp 0)) (xp 0))
    (hdP : HasDerivAt dP p'' (xp 0)) (hmr : 2 * dP (xp 0) + xp 0 * p'' < 0) (hc : 0 < c)
    (hslope : dP (xp 0) < 0)
    (hps : ∀ᶠ s in 𝓝 0, pstar s = c * (η (xp s) / (η (xp s) - 1)))
    (hη : HasDerivAt η η' (xp 0)) (hη1 : η (xp 0) - 1 ≠ 0) (hηd : η' < 0) (hx0 : 0 < xp 0)
    (hV : HasDerivAt V (-xp 0) ((1 + 0) * pstar 0)) :
    -(η' * x') * c / (η (xp 0) - 1) ^ 2 < 0 ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        adValoremWelfare V pstar xp L 0 < adValoremWelfare V pstar xp L τ := by
  obtain ⟨-, hxneg, -⟩ := foreignMonopoly_adValorem_dx hfoc hx hP hdP hmr hc hslope
  have hq := (equation_7_20_sign hxneg hc hη1).2 hηd
  refine ⟨hq, tariff_small_gain_of_deriv_pos
    (adValoremWelfare_deriv (L := L) hV (equation_7_20 hps hx hη hη1).1 hx) ?_⟩
  nlinarith

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, an instance: inverse demand
`p(x) = 10 - x` (elasticity `η(x) = (10 - x)/x`, decreasing), consumer surplus
`V(p) = (10 - p)²/2`, marginal cost `2`, sales `x(τ) = 4 - τ` solving `p + xp' = (1 + τ) 2`, and
`p*(τ) = 2η/(η - 1)`; every hypothesis of `branderSpencer_b` holds. -/
theorem branderSpencer_b_example (L : ℝ) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
      adValoremWelfare (fun p => (10 - p) ^ 2 / 2)
          (fun s => 2 * ((10 - (4 - s)) / (4 - s) / ((10 - (4 - s)) / (4 - s) - 1)))
          (fun s => 4 - s) L 0 <
        adValoremWelfare (fun p => (10 - p) ^ 2 / 2)
          (fun s => 2 * ((10 - (4 - s)) / (4 - s) / ((10 - (4 - s)) / (4 - s) - 1)))
          (fun s => 4 - s) L τ := by
  have hP : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 10 - x) (-1) x := fun x => by
    simpa using (hasDerivAt_id' x).const_sub 10
  have hx : HasDerivAt (fun s : ℝ => 4 - s) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 4
  have hη : HasDerivAt (fun x : ℝ => (10 - x) / x) (-5 / 8) (4 - 0) := by
    have := ((hasDerivAt_id' (4 - 0 : ℝ)).const_sub 10).fun_div (hasDerivAt_id' (4 - 0 : ℝ))
      (by norm_num)
    convert this using 1
    norm_num
  have hpt : (1 + 0) * (2 * ((10 - (4 - 0)) / (4 - 0) / ((10 - (4 - 0)) / (4 - 0) - 1)) : ℝ) =
      10 - 4 := by norm_num
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-(4 - 0))
      ((1 + 0) * (2 * ((10 - (4 - 0)) / (4 - 0) / ((10 - (4 - 0)) / (4 - 0) - 1)))) := by
    rw [hpt]
    have := (((hasDerivAt_id' (10 - 4 : ℝ)).const_sub 10).pow 2).div_const 2
    convert this using 1
    norm_num
  exact (branderSpencer_b (dP := fun _ => -1) (c := 2) (p'' := 0)
    (η := fun x => (10 - x) / x) (Eventually.of_forall fun s => by ring) hx (hP _)
    (hasDerivAt_const _ _) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => rfl) hη (by norm_num) (by norm_num) (by norm_num) hV).2

/-- Feenstra, Problem 7.2, p. 251: a foreign monopolist facing linear inverse demand
`p(x) = a - bx` with constant marginal cost `c`. Sales `x(t) = (a - c - t)/(2b)` solve the
first-order condition (7.14); the pass-through (7.16) is `dp/dt = (-b)/(2(-b)) = 1/2`
(`dp*/dt = -1/2`); and the optimal-tariff condition from (7.8)/(7.12),
`t (dm/dp)(dp/dt) = m dp*/dt` with `dm/dp = -1/b`, holds if and only if `t = (a - c)/3`. -/
theorem problem_7_2 {a b c : ℝ} (hb : 0 < b) (t : ℝ) :
    (a - b * ((a - c - t) / (2 * b))) + (a - c - t) / (2 * b) * (-b) - (c + t) = 0 ∧
      (-b) / (2 * (-b) + (a - c - t) / (2 * b) * 0 - 0) = 1 / 2 ∧
      (t * (-1 / b) * (1 / 2) - (a - c - t) / (2 * b) * (-1 / 2) = 0 ↔ t = (a - c) / 3) := by
  have hb' : b ≠ 0 := hb.ne'
  refine ⟨by field_simp; ring, by field_simp; ring, ?_⟩
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Feenstra, Problem 7.2, p. 251: home welfare (consumer surplus `b x²/2` plus tariff revenue
`t x`, with `x(t) = (a - c - t)/(2b)`) is maximised at `t* = (a - c)/3`. -/
theorem problem_7_2_welfare_max {a b c : ℝ} (hb : 0 < b) (t : ℝ) :
    b * ((a - c - t) / (2 * b)) ^ 2 / 2 + t * ((a - c - t) / (2 * b)) ≤
      b * ((a - c - (a - c) / 3) / (2 * b)) ^ 2 / 2 + (a - c) / 3 *
        ((a - c - (a - c) / 3) / (2 * b)) := by
  have hb' : b ≠ 0 := hb.ne'
  have key : b * ((a - c - (a - c) / 3) / (2 * b)) ^ 2 / 2 + (a - c) / 3 *
        ((a - c - (a - c) / 3) / (2 * b)) -
      (b * ((a - c - t) / (2 * b)) ^ 2 / 2 + t * ((a - c - t) / (2 * b))) =
      3 * (t - (a - c) / 3) ^ 2 / (8 * b) := by
    field_simp
    ring
  have : 0 ≤ 3 * (t - (a - c) / 3) ^ 2 / (8 * b) := by positivity
  linarith

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Tariffs under Cournot duopoly (Feenstra, Ch. 7, pp. 224–228)

A foreign firm sells `x` and a home firm `y` in the home market, `z = x + y`, inverse demand
`p(z)` (derivatives `dP`, `d2P`), costs `C*(x)` and `C(y)`. Comparative statics are exact
derivatives along differentiable paths of solutions of the first-order conditions; the 2 × 2
system is solved by hand, with the second-order and stability conditions as hypotheses.

* `cournotForeignProfit`, `cournotHomeProfit` (7.21a,b); `equation_7_22a`, `equation_7_22b` (the
  first-order conditions); `cournotTariff_partials` (`π*ₓₓ`, `π*ₓᵧ`, `π_yy`, `π_yx`).
* `problem_7_3_foreign`, `problem_7_3_home`: reaction-curve slopes `r*' = -π*ₓᵧ/π*ₓₓ`,
  `r' = -π_yx/π_yy`, negative iff `p' + x p'' < 0`, resp. `p' + y p'' < 0`;
  `cournotTariff_stability_iff`: stability `π*ₓₓπ_yy - π*ₓᵧπ_yx > 0` ⇔ the home curve cuts the
  foreign curve from above.
* `cournotTariff_reaction_shift`: holding `y`, `dx/dt = 1/π*ₓₓ < 0`, from the foreign condition
  (7.22a) (the book cites (7.22b)).
* `cournotTariff_totalDiff`, `cournotTariff_comparativeStatics`: the totally differentiated
  system and `dx/dt = π_yy/Δ < 0`, `dy/dt = -π_yx/Δ`; `problem_7_4_a`: `dy/dt > 0` iff
  `p' + y p'' < 0`; `problem_7_4_a_constMC`: with constant marginal costs
  `dz/dt = 1/(3p' + zp'')` and `dy/dt = -(p' + yp'')(dz/dt)/p'`.
* `equation_7_23` (summed first-order conditions), `equation_7_24a`, `equation_7_24b`,
  `equation_7_25` (`dp/dt < 1 ⇔ 2p' + zp'' < 0`), `cournotTariff_constElasticity`.
* `cournotTariff_perceivedMR`, `cournotTariff_perceivedMR_weaker`: `p' + y p'' < 0` says the home
  firm's perceived marginal revenue `p + y p'` is steeper than demand (the book says "foreign
  firm"), and it follows from (7.17′) at `z`.
* `cournotWelfare`, `equation_7_3_prime`; `cournotTariff_small_tariff_gain`: with constant
  marginal costs, (7.25) and `p' + yp'' < 0`, a small tariff raises welfare (terms of trade and
  efficiency gains), with the linear-demand instance `cournotTariff_example`;
  `problem_7_4_b`: home profits rise, `dπ/dt = y p' dx/dt > 0`;
  `cournotTariff_lastTerm_sign_example`: the efficiency term can be negative while home profits
  rise.
* `freeEntryWelfare`, `equation_7_26`, `freeEntry_small_tariff_iff` (a small tariff raises welfare
  iff `dp/dt < m/d(p)`), `freeEntry_passThrough_lt_one_not_sufficient`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, foreign profits (7.21a), p. 224: `π* = x[p(x + y) - t] - C*(x)`. -/
def cournotForeignProfit (P Cs : ℝ → ℝ) (t x y : ℝ) : ℝ := x * (P (x + y) - t) - Cs x

/-- Feenstra, home profits (7.21b), p. 224: `π = y p(x + y) - C(y)`. -/
def cournotHomeProfit (P C : ℝ → ℝ) (x y : ℝ) : ℝ := y * P (x + y) - C y

/-- Feenstra, (7.22a), p. 224: `π*ₓ = p(z) + x p'(z) - [C*'(x) + t]`. -/
theorem equation_7_22a {P Cs : ℝ → ℝ} {t x y p' c' : ℝ} (hP : HasDerivAt P p' (x + y))
    (hC : HasDerivAt Cs c' x) :
    HasDerivAt (fun x => cournotForeignProfit P Cs t x y) (P (x + y) + x * p' - (c' + t)) x := by
  have hPx : HasDerivAt (fun x => P (x + y)) p' x := by
    have := hP.comp x ((hasDerivAt_id' x).add_const y)
    rwa [mul_one] at this
  have h := ((hasDerivAt_id' x).fun_mul (hPx.sub_const t)).fun_sub hC
  unfold cournotForeignProfit
  convert h using 1
  ring

/-- Feenstra, (7.22b), p. 224: `π_y = p(z) + y p'(z) - C'(y)`. -/
theorem equation_7_22b {P C : ℝ → ℝ} {x y p' c' : ℝ} (hP : HasDerivAt P p' (x + y))
    (hC : HasDerivAt C c' y) :
    HasDerivAt (fun y => cournotHomeProfit P C x y) (P (x + y) + y * p' - c') y := by
  have hPy : HasDerivAt (fun y => P (x + y)) p' y := smallCountry_hasDerivAt_shift hP
  have h := ((hasDerivAt_id' y).fun_mul hPy).fun_sub hC
  unfold cournotHomeProfit
  convert h using 1
  ring

/-- Feenstra, second-order and cross partials below (7.22), p. 224: differentiating the
first-order conditions, `π*ₓₓ = 2p' + xp'' - C*''`, `π*ₓᵧ = p' + xp''`,
`π_yy = 2p' + yp'' - C''` and `π_yx = p' + yp''` (all at `z = x + y`). -/
theorem cournotTariff_partials {P dP dCs dC : ℝ → ℝ} {t x y p'' cs'' c'' : ℝ}
    (hP : HasDerivAt P (dP (x + y)) (x + y)) (hdP : HasDerivAt dP p'' (x + y))
    (hdCs : HasDerivAt dCs cs'' x) (hdC : HasDerivAt dC c'' y) :
    HasDerivAt (fun x => P (x + y) + x * dP (x + y) - (dCs x + t))
        (2 * dP (x + y) + x * p'' - cs'') x ∧
      HasDerivAt (fun y => P (x + y) + x * dP (x + y) - (dCs x + t)) (dP (x + y) + x * p'') y ∧
      HasDerivAt (fun y => P (x + y) + y * dP (x + y) - dC y)
        (2 * dP (x + y) + y * p'' - c'') y ∧
      HasDerivAt (fun x => P (x + y) + y * dP (x + y) - dC y) (dP (x + y) + y * p'') x := by
  have hPx : HasDerivAt (fun x => P (x + y)) (dP (x + y)) x := by
    have := hP.comp x ((hasDerivAt_id' x).add_const y)
    rwa [mul_one] at this
  have hdPx : HasDerivAt (fun x => dP (x + y)) p'' x := by
    have := hdP.comp x ((hasDerivAt_id' x).add_const y)
    rwa [mul_one] at this
  have hPy : HasDerivAt (fun y => P (x + y)) (dP (x + y)) y := smallCountry_hasDerivAt_shift hP
  have hdPy : HasDerivAt (fun y => dP (x + y)) p'' y := smallCountry_hasDerivAt_shift hdP
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hPx.fun_add ((hasDerivAt_id' x).fun_mul hdPx)).fun_sub (hdCs.add_const t)
    convert this using 1
    ring
  · have := (hPy.fun_add (hdPy.const_mul x)).sub_const (dCs x + t)
    convert this using 1
  · have := (hPy.fun_add ((hasDerivAt_id' y).fun_mul hdPy)).fun_sub hdC
    convert this using 1
    ring
  · have := (hPx.fun_add (hdPx.const_mul y)).sub_const (dC y)
    convert this using 1

/-- Feenstra, Problem 7.3, p. 251 (foreign reaction curve, Figure 7.4): along a differentiable
reaction curve `x = r*(y)` solving (7.22a), `r*' = -π*ₓᵧ/π*ₓₓ`; with `π*ₓₓ < 0` it slopes down iff
`p' + x p'' < 0`. -/
theorem problem_7_3_foreign {P dP dCs r : ℝ → ℝ} {t y₀ r' p'' cs'' : ℝ}
    (hfoc : ∀ᶠ y in 𝓝 y₀, P (r y + y) + r y * dP (r y + y) - (dCs (r y) + t) = 0)
    (hr : HasDerivAt r r' y₀) (hP : HasDerivAt P (dP (r y₀ + y₀)) (r y₀ + y₀))
    (hdP : HasDerivAt dP p'' (r y₀ + y₀)) (hdCs : HasDerivAt dCs cs'' (r y₀))
    (hsoc : 2 * dP (r y₀ + y₀) + r y₀ * p'' - cs'' < 0) :
    r' = -(dP (r y₀ + y₀) + r y₀ * p'') / (2 * dP (r y₀ + y₀) + r y₀ * p'' - cs'') ∧
      (r' < 0 ↔ dP (r y₀ + y₀) + r y₀ * p'' < 0) := by
  have hz : HasDerivAt (fun y => r y + y) (r' + 1) y₀ := hr.fun_add (hasDerivAt_id' y₀)
  have hG : HasDerivAt (fun y => P (r y + y) + r y * dP (r y + y) - (dCs (r y) + t))
      (dP (r y₀ + y₀) * (r' + 1) + (r' * dP (r y₀ + y₀) + r y₀ * (p'' * (r' + 1))) -
        (cs'' * r' + 0)) y₀ :=
    ((hP.comp (h := fun y => r y + y) y₀ hz).fun_add
      (hr.fun_mul (hdP.comp (h := fun y => r y + y) y₀ hz))).fun_sub
      ((hdCs.comp y₀ hr).add (hasDerivAt_const y₀ t))
  have h := hG.unique ((hasDerivAt_const y₀ (0 : ℝ)).congr_of_eventuallyEq hfoc)
  have hr' : r' = -(dP (r y₀ + y₀) + r y₀ * p'') / (2 * dP (r y₀ + y₀) + r y₀ * p'' - cs'') := by
    rw [eq_div_iff hsoc.ne]
    linear_combination h
  refine ⟨hr', ?_⟩
  rw [hr', div_neg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hsoc⟩

/-- Feenstra, Problem 7.3, p. 251 (home reaction curve, Figure 7.4): along a differentiable
reaction curve `y = r(x)` solving (7.22b), `r' = -π_yx/π_yy`; with `π_yy < 0` it slopes down iff
`p' + y p'' < 0`. -/
theorem problem_7_3_home {P dP dC r : ℝ → ℝ} {x₀ r' p'' c'' : ℝ}
    (hfoc : ∀ᶠ x in 𝓝 x₀, P (x + r x) + r x * dP (x + r x) - dC (r x) = 0)
    (hr : HasDerivAt r r' x₀) (hP : HasDerivAt P (dP (x₀ + r x₀)) (x₀ + r x₀))
    (hdP : HasDerivAt dP p'' (x₀ + r x₀)) (hdC : HasDerivAt dC c'' (r x₀))
    (hsoc : 2 * dP (x₀ + r x₀) + r x₀ * p'' - c'' < 0) :
    r' = -(dP (x₀ + r x₀) + r x₀ * p'') / (2 * dP (x₀ + r x₀) + r x₀ * p'' - c'') ∧
      (r' < 0 ↔ dP (x₀ + r x₀) + r x₀ * p'' < 0) := by
  have hz : HasDerivAt (fun x => x + r x) (1 + r') x₀ := (hasDerivAt_id' x₀).fun_add hr
  have hG : HasDerivAt (fun x => P (x + r x) + r x * dP (x + r x) - dC (r x))
      (dP (x₀ + r x₀) * (1 + r') + (r' * dP (x₀ + r x₀) + r x₀ * (p'' * (1 + r'))) -
        c'' * r') x₀ :=
    ((hP.comp (h := fun x => x + r x) x₀ hz).fun_add
      (hr.fun_mul (hdP.comp (h := fun x => x + r x) x₀ hz))).fun_sub (hdC.comp x₀ hr)
  have h := hG.unique ((hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq hfoc)
  have hr' : r' = -(dP (x₀ + r x₀) + r x₀ * p'') / (2 * dP (x₀ + r x₀) + r x₀ * p'' - c'') := by
    rw [eq_div_iff hsoc.ne]
    linear_combination h
  refine ⟨hr', ?_⟩
  rw [hr', div_neg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hsoc⟩

/-- Feenstra, stability condition, pp. 224–225 (Figure 7.4): with the second-order conditions,
`π*ₓₓπ_yy - π*ₓᵧπ_yx > 0` if and only if the product of the reaction-curve slopes is below one;
when the home curve slopes down this says that, in the `(y, x)` plane, the home curve
(slope `1/r'`) is steeper than the foreign curve (slope `r*'`): it cuts it from above. -/
theorem cournotTariff_stability_iff {sxx sxy syy syx rs' rh' : ℝ} (hsxx : sxx < 0) (hsyy : syy < 0)
    (hrs : rs' = -sxy / sxx) (hrh : rh' = -syx / syy) (hneg : rh' < 0) :
    (0 < sxx * syy - sxy * syx ↔ rs' * rh' < 1) ∧ (rs' * rh' < 1 ↔ 1 / rh' < rs') := by
  have hpos : 0 < sxx * syy := mul_pos_of_neg_of_neg hsxx hsyy
  have hprod : rs' * rh' = (sxy * syx) / (sxx * syy) := by
    rw [hrs, hrh]
    field_simp
  constructor
  · rw [hprod, div_lt_one hpos]
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff_of_neg hneg]

/-- Feenstra, p. 225 (Figure 7.5): holding home sales `y` fixed, the tariff shifts the foreign
reaction curve down, `dx/dt = 1/π*ₓₓ < 0`. This comes from the foreign first-order condition
(7.22a); the book cites (7.22b). -/
theorem cournotTariff_reaction_shift {P dP dCs xp : ℝ → ℝ} {y t₀ x' p'' cs'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, P (xp s + y) + xp s * dP (xp s + y) - (dCs (xp s) + s) = 0)
    (hx : HasDerivAt xp x' t₀) (hP : HasDerivAt P (dP (xp t₀ + y)) (xp t₀ + y))
    (hdP : HasDerivAt dP p'' (xp t₀ + y)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hsoc : 2 * dP (xp t₀ + y) + xp t₀ * p'' - cs'' < 0) :
    x' = 1 / (2 * dP (xp t₀ + y) + xp t₀ * p'' - cs'') ∧ x' < 0 := by
  have hP' : HasDerivAt (fun x => P (x + y)) (dP (xp t₀ + y)) (xp t₀) := by
    have := hP.comp (xp t₀) ((hasDerivAt_id' (xp t₀)).add_const y)
    rwa [mul_one] at this
  have hdP' : HasDerivAt (fun x => dP (x + y)) p'' (xp t₀) := by
    have := hdP.comp (xp t₀) ((hasDerivAt_id' (xp t₀)).add_const y)
    rwa [mul_one] at this
  exact equation_7_15 (P := fun x => P (x + y)) (dP := fun x => dP (x + y)) hfoc hx hP' hdP' hdCs
    hsoc

/-- Feenstra, p. 225: totally differentiating the first-order conditions (7.22a,b) along a
differentiable equilibrium path `(x(t), y(t))` gives
`π*ₓₓ dx/dt + π*ₓᵧ dy/dt - 1 = 0` and `π_yx dx/dt + π_yy dy/dt = 0`. -/
theorem cournotTariff_totalDiff {P dP dCs dC xp yp : ℝ → ℝ} {t₀ x' y' p'' cs'' c'' : ℝ}
    (hfa : ∀ᶠ s in 𝓝 t₀,
      P (xp s + yp s) + xp s * dP (xp s + yp s) - (dCs (xp s) + s) = 0)
    (hfb : ∀ᶠ s in 𝓝 t₀, P (xp s + yp s) + yp s * dP (xp s + yp s) - dC (yp s) = 0)
    (hx : HasDerivAt xp x' t₀) (hy : HasDerivAt yp y' t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hdC : HasDerivAt dC c'' (yp t₀)) :
    (2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') * x' +
        (dP (xp t₀ + yp t₀) + xp t₀ * p'') * y' - 1 = 0 ∧
      (dP (xp t₀ + yp t₀) + yp t₀ * p'') * x' +
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') * y' = 0 := by
  have hz : HasDerivAt (fun s => xp s + yp s) (x' + y') t₀ := hx.fun_add hy
  have hPz := hP.comp t₀ hz
  have hdPz := hdP.comp t₀ hz
  have hGa : HasDerivAt
      (fun s => P (xp s + yp s) + xp s * dP (xp s + yp s) - (dCs (xp s) + s))
      (dP (xp t₀ + yp t₀) * (x' + y') + (x' * dP (xp t₀ + yp t₀) + xp t₀ * (p'' * (x' + y'))) -
        (cs'' * x' + 1)) t₀ :=
    (hPz.fun_add (hx.fun_mul hdPz)).fun_sub ((hdCs.comp t₀ hx).fun_add (hasDerivAt_id' t₀))
  have hGb : HasDerivAt
      (fun s => P (xp s + yp s) + yp s * dP (xp s + yp s) - dC (yp s))
      (dP (xp t₀ + yp t₀) * (x' + y') + (y' * dP (xp t₀ + yp t₀) + yp t₀ * (p'' * (x' + y'))) -
        c'' * y') t₀ :=
    (hPz.fun_add (hy.fun_mul hdPz)).fun_sub (hdC.comp t₀ hy)
  have ha := hGa.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfa)
  have hb := hGb.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfb)
  exact ⟨by linear_combination ha, by linear_combination hb⟩

/-- Feenstra, pp. 225–226: solving the totally differentiated system with
`Δ = π*ₓₓπ_yy - π*ₓᵧπ_yx ≠ 0`: `dx/dt = π_yy/Δ` and `dy/dt = -π_yx/Δ`; with `π_yy < 0 < Δ`,
foreign sales fall. -/
theorem cournotTariff_comparativeStatics {sxx sxy syx syy x' y' : ℝ}
    (ha : sxx * x' + sxy * y' - 1 = 0) (hb : syx * x' + syy * y' = 0)
    (hΔ : sxx * syy - sxy * syx ≠ 0) :
    x' = syy / (sxx * syy - sxy * syx) ∧ y' = -syx / (sxx * syy - sxy * syx) ∧
      (syy < 0 → 0 < sxx * syy - sxy * syx → x' < 0) := by
  have hx : x' = syy / (sxx * syy - sxy * syx) := by
    rw [eq_div_iff hΔ]
    linear_combination syy * ha - sxy * hb
  refine ⟨hx, ?_, fun hs hpos => by rw [hx]; exact div_neg_of_neg_of_pos hs hpos⟩
  rw [eq_div_iff hΔ]
  linear_combination sxx * hb - syx * ha

/-- Feenstra, Problem 7.4(a), p. 251 (and fn 4, p. 227): with stability `Δ > 0`, home sales rise
with the tariff, `dy/dt = -π_yx/Δ > 0`, if and only if `π_yx = p' + y p'' < 0`. -/
theorem problem_7_4_a {syx Δ y' : ℝ} (hy : y' = -syx / Δ) (hΔ : 0 < Δ) : 0 < y' ↔ syx < 0 := by
  rw [hy, div_pos_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hΔ⟩

/-- Feenstra, Problem 7.4(a), p. 251, and (7.24a), p. 225, with constant marginal costs
(`C*'' = C'' = 0`): `Δ = p'(3p' + zp'')`, total sales move by `dz/dt = 1/(3p' + zp'')`, and
`dy/dt = -(p' + y p'') (dz/dt)/p'`. -/
theorem problem_7_4_a_constMC {p' p'' x y x' y' : ℝ}
    (ha : (2 * p' + x * p'' - 0) * x' + (p' + x * p'') * y' - 1 = 0)
    (hb : (p' + y * p'') * x' + (2 * p' + y * p'' - 0) * y' = 0) (hp : p' ≠ 0)
    (h3 : 3 * p' + (x + y) * p'' ≠ 0) :
    (2 * p' + x * p'' - 0) * (2 * p' + y * p'' - 0) - (p' + x * p'') * (p' + y * p'') =
        p' * (3 * p' + (x + y) * p'') ∧
      x' + y' = 1 / (3 * p' + (x + y) * p'') ∧
      y' = -(p' + y * p'') * (x' + y') / p' := by
  have hΔ : (2 * p' + x * p'' - 0) * (2 * p' + y * p'' - 0) - (p' + x * p'') * (p' + y * p'') =
      p' * (3 * p' + (x + y) * p'') := by ring
  have hΔ0 : p' * (3 * p' + (x + y) * p'') ≠ 0 := mul_ne_zero hp h3
  obtain ⟨hx, hy, -⟩ := cournotTariff_comparativeStatics ha hb (by rw [hΔ]; exact hΔ0)
  rw [hΔ] at hx hy
  have hz : x' + y' = 1 / (3 * p' + (x + y) * p'') := by
    rw [hx, hy]
    field_simp
    ring
  refine ⟨hΔ, hz, ?_⟩
  rw [hz, hy]
  field_simp

/-- Feenstra, (7.23), p. 225: adding the first-order conditions (7.22a,b),
`2p(z) + z p'(z) = C'(y) + [C*'(x) + t]`. -/
theorem equation_7_23 {p p' x y cs' c' t : ℝ} (ha : p + x * p' - (cs' + t) = 0)
    (hb : p + y * p' - c' = 0) : 2 * p + (x + y) * p' = c' + (cs' + t) := by
  linarith

/-- Feenstra, (7.24a), p. 225: with constant marginal costs `c`, `c*`, differentiating the summed
condition (7.23) along a differentiable path `z(t)` gives `dz/dt = 1/(3p' + zp'')`. -/
theorem equation_7_24a {P dP zp : ℝ → ℝ} {t₀ z' p'' c cs : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, 2 * P (zp s) + zp s * dP (zp s) - (c + (cs + s)) = 0)
    (hz : HasDerivAt zp z' t₀) (hP : HasDerivAt P (dP (zp t₀)) (zp t₀))
    (hdP : HasDerivAt dP p'' (zp t₀)) (h3 : 3 * dP (zp t₀) + zp t₀ * p'' ≠ 0) :
    z' = 1 / (3 * dP (zp t₀) + zp t₀ * p'') := by
  have hG : HasDerivAt (fun s => 2 * P (zp s) + zp s * dP (zp s) - (c + (cs + s)))
      (2 * (dP (zp t₀) * z') + (z' * dP (zp t₀) + zp t₀ * (p'' * z')) - 1) t₀ := by
    have := (((hP.comp t₀ hz).const_mul 2).fun_add (hz.fun_mul (hdP.comp t₀ hz))).fun_sub
      ((hasDerivAt_id' t₀).const_add (c + cs))
    convert this using 1
    · funext s
      simp only [Function.comp_apply]
      ring
    · rfl
  have h := hG.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfoc)
  rw [eq_div_iff h3]
  linear_combination h

/-- Feenstra, (7.24b), p. 226: the import price moves by `dp/dt = p'/(3p' + zp'')`. -/
theorem equation_7_24b {P dP zp : ℝ → ℝ} {t₀ z' p'' c cs : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, 2 * P (zp s) + zp s * dP (zp s) - (c + (cs + s)) = 0)
    (hz : HasDerivAt zp z' t₀) (hP : HasDerivAt P (dP (zp t₀)) (zp t₀))
    (hdP : HasDerivAt dP p'' (zp t₀)) (h3 : 3 * dP (zp t₀) + zp t₀ * p'' ≠ 0) :
    HasDerivAt (fun s => P (zp s)) (dP (zp t₀) / (3 * dP (zp t₀) + zp t₀ * p'')) t₀ := by
  have := hP.comp t₀ hz
  rw [equation_7_24a hfoc hz hP hdP h3, mul_one_div] at this
  exact this

/-- Feenstra, (7.25), p. 226: when `3p' + zp'' < 0`, the pass-through `p'/(3p' + zp'')` is below
one if and only if `2p' + zp'' < 0` (industry marginal revenue slopes down). -/
theorem equation_7_25 {p' p'' z : ℝ} (h3 : 3 * p' + z * p'' < 0) :
    p' / (3 * p' + z * p'') < 1 ↔ 2 * p' + z * p'' < 0 := by
  rw [div_lt_one_of_neg h3]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 226: the constant-elasticity demand `p(z) = A z^(-k)` (`η = 1/k > 1`) satisfies
(7.25), `2p' + zp'' < 0`, and `3p' + zp'' < 0`; marginal revenue `(1 - k) p` slopes down. -/
theorem cournotTariff_constElasticity {A k z : ℝ} (hA : 0 < A) (hk0 : 0 < k) (hk1 : k < 1)
    (hz : 0 < z) :
    2 * (-k * A * z ^ (-k - 1)) + z * (k * (k + 1) * A * z ^ (-k - 2)) < 0 ∧
      3 * (-k * A * z ^ (-k - 1)) + z * (k * (k + 1) * A * z ^ (-k - 2)) < 0 ∧
      (1 - k) * (-k * A * z ^ (-k - 1)) < 0 := by
  have e2 : z * z ^ (-k - 2) = z ^ (-k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hz.ne']
    ring_nf
  have hpos : 0 < z ^ (-k - 1) := Real.rpow_pos_of_pos hz _
  have h2 : z * (k * (k + 1) * A * z ^ (-k - 2)) = k * (k + 1) * A * z ^ (-k - 1) := by
    rw [← e2]
    ring
  have hkA : 0 < k * A * z ^ (-k - 1) := by positivity
  have hk1' : 0 < 1 - k := by linarith
  rw [h2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Feenstra, p. 227: `p' + y p'' < 0` says that the "perceived" marginal revenue
`p(z) + y p'(z)` of the home firm (whose sales are `y`; the book says "foreign firm"), whose slope
in `y` is `2p' + yp''`, is steeper than demand. -/
theorem cournotTariff_perceivedMR (p' p'' y : ℝ) : 2 * p' + y * p'' < p' ↔ p' + y * p'' < 0 := by
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 227: the condition `p' + y p'' < 0` is weaker than (7.17′) at total sales `z`:
`p' < 0`, `p' + z p'' < 0` and `0 ≤ y ≤ z` imply it. -/
theorem cournotTariff_perceivedMR_weaker {p' p'' y z : ℝ} (hp : p' < 0) (hz : p' + z * p'' < 0)
    (hy0 : 0 ≤ y) (hyz : y ≤ z) : p' + y * p'' < 0 := by
  rcases le_or_gt p'' 0 with h | h
  · nlinarith
  · nlinarith

/-- Feenstra, welfare (7.2), p. 214, under Cournot duopoly: imports are foreign sales `x(t)`,
domestic output `y(t)`, and the price `p(x(t) + y(t))`. -/
def cournotWelfare (V C P xp yp : ℝ → ℝ) (L t : ℝ) : ℝ :=
  tariffWelfare V C (fun s => P (xp s + yp s)) xp yp L t

/-- Feenstra, (7.3′), p. 227: with `V'(p) = -(x + y)`,
`dW/dt = t dx/dt - x dp*/dt + [p - C'(y)] dy/dt`, where `dp*/dt = dp/dt - 1` and
`dp/dt = p'(z)(dx/dt + dy/dt)`. -/
theorem equation_7_3_prime {V C P xp yp : ℝ → ℝ} {L t x' y' p' c' : ℝ}
    (hV : HasDerivAt V (-(xp t + yp t)) (P (xp t + yp t))) (hx : HasDerivAt xp x' t)
    (hy : HasDerivAt yp y' t) (hP : HasDerivAt P p' (xp t + yp t)) (hC : HasDerivAt C c' (yp t)) :
    HasDerivAt (cournotWelfare V C P xp yp L)
      (t * x' - xp t * (p' * (x' + y') - 1) + (P (xp t + yp t) - c') * y') t := by
  have h := equation_7_3 (L := L) (p := fun s => P (xp s + yp s)) hV
    (hP.comp (h := fun s => xp s + yp s) t (hx.fun_add hy)) hx hy hC
  unfold cournotWelfare
  convert h using 1
  ring

/-- Feenstra, pp. 226–227: under Cournot duopoly with constant marginal costs `c`, `c*`, if
industry marginal revenue slopes down (7.25) and `p' + y p'' < 0`, then along a differentiable
equilibrium path a small tariff improves the terms of trade (`dp/dt < 1`), raises home output
(`dy/dt > 0`) and raises home welfare. -/
theorem cournotTariff_small_tariff_gain {V C P dP xp yp : ℝ → ℝ} {L c cs x' y' p'' : ℝ}
    (hfa : ∀ᶠ s in 𝓝 0, P (xp s + yp s) + xp s * dP (xp s + yp s) - (cs + s) = 0)
    (hfb : ∀ᶠ s in 𝓝 0, P (xp s + yp s) + yp s * dP (xp s + yp s) - c = 0)
    (hx : HasDerivAt xp x' 0) (hy : HasDerivAt yp y' 0)
    (hP : HasDerivAt P (dP (xp 0 + yp 0)) (xp 0 + yp 0))
    (hdP : HasDerivAt dP p'' (xp 0 + yp 0)) (hC : HasDerivAt C c (yp 0))
    (hV : HasDerivAt V (-(xp 0 + yp 0)) (P (xp 0 + yp 0)))
    (hslope : dP (xp 0 + yp 0) < 0) (h725 : 2 * dP (xp 0 + yp 0) + (xp 0 + yp 0) * p'' < 0)
    (hmr : dP (xp 0 + yp 0) + yp 0 * p'' < 0) (hx0 : 0 < xp 0) (hy0 : 0 < yp 0) :
    dP (xp 0 + yp 0) * (x' + y') < 1 ∧ 0 < y' ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, cournotWelfare V C P xp yp L 0 < cournotWelfare V C P xp yp L t := by
  set p' := dP (xp 0 + yp 0)
  obtain ⟨ha, hb⟩ := cournotTariff_totalDiff (dCs := fun _ => cs) (dC := fun _ => c)
    (by simpa using hfa) hfb hx hy hP hdP (hasDerivAt_const _ cs) (hasDerivAt_const _ c)
  have h3 : 3 * p' + (xp 0 + yp 0) * p'' < 0 := by linarith
  obtain ⟨hΔ, hz, hyform⟩ := problem_7_4_a_constMC ha hb hslope.ne h3.ne
  have hΔpos : 0 < (2 * p' + xp 0 * p'' - 0) * (2 * p' + yp 0 * p'' - 0) -
      (p' + xp 0 * p'') * (p' + yp 0 * p'') := by
    rw [hΔ]
    exact mul_pos_of_neg_of_neg hslope h3
  obtain ⟨-, hy', -⟩ := cournotTariff_comparativeStatics ha hb hΔpos.ne'
  have hypos : 0 < y' := (problem_7_4_a hy' hΔpos).2 hmr
  have hpt : p' * (x' + y') < 1 := by
    rw [hz, mul_one_div]
    exact (equation_7_25 h3).2 h725
  refine ⟨hpt, hypos, tariff_small_gain_of_deriv_pos
    (equation_7_3_prime (L := L) hV hx hy hP hC) ?_⟩
  have hmargin : P (xp 0 + yp 0) - c = -(yp 0 * p') := by
    have := hfb.self_of_nhds
    linarith
  rw [hmargin]
  have h1 : 0 < -(xp 0 * (p' * (x' + y') - 1)) := by nlinarith
  have h2 : 0 < -(yp 0 * p') * y' := by
    have : 0 < -(yp 0 * p') := by nlinarith
    exact mul_pos this hypos
  nlinarith

/-- Feenstra, pp. 226–227, an instance of `cournotTariff_small_tariff_gain`: inverse demand
`p(z) = 10 - z` (consumer surplus `V(p) = (10 - p)²/2`), marginal costs `1` for both firms, and
the Cournot equilibrium `x(t) = (9 - 2t)/3`, `y(t) = (9 + t)/3`. -/
theorem cournotTariff_example (L : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - z)
          (fun s => (9 - 2 * s) / 3) (fun s => (9 + s) / 3) L 0 <
        cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - z)
          (fun s => (9 - 2 * s) / 3) (fun s => (9 + s) / 3) L t := by
  have hP : ∀ z : ℝ, HasDerivAt (fun z : ℝ => 10 - z) (-1) z := fun z => by
    simpa using (hasDerivAt_id' z).const_sub 10
  have hx : HasDerivAt (fun s : ℝ => (9 - 2 * s) / 3) (-2 / 3) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 9).div_const 3
    convert this using 1
    ring
  have hy : HasDerivAt (fun s : ℝ => (9 + s) / 3) (1 / 3) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add 9).div_const 3
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2)
      (-((9 - 2 * 0) / 3 + (9 + 0) / 3)) (10 - ((9 - 2 * 0) / 3 + (9 + 0) / 3)) := by
    have := (((hasDerivAt_id' (10 - ((9 - 2 * 0) / 3 + (9 + 0) / 3) : ℝ)).const_sub 10).pow
      2).div_const 2
    convert this using 1
    norm_num
  exact (cournotTariff_small_tariff_gain (dP := fun _ => -1) (c := 1) (cs := 1) (p'' := 0)
    (Eventually.of_forall fun s => by ring) (Eventually.of_forall fun s => by ring) hx hy
    (hP _) (hasDerivAt_const _ _) (hasDerivAt_id' _) hV (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2

/-- Feenstra, Problem 7.4(b), p. 251 (and p. 227): along a differentiable equilibrium path, with
the home first-order condition holding at `t₀`, home profits `y p(x + y) - C(y)` change by
`dπ/dt = y p'(z) dx/dt`, positive when `y > 0`, `p' < 0` and `dx/dt < 0`. -/
theorem problem_7_4_b {P C xp yp : ℝ → ℝ} {t₀ x' y' p' c' : ℝ} (hx : HasDerivAt xp x' t₀)
    (hy : HasDerivAt yp y' t₀) (hP : HasDerivAt P p' (xp t₀ + yp t₀))
    (hC : HasDerivAt C c' (yp t₀)) (hfoc : P (xp t₀ + yp t₀) + yp t₀ * p' - c' = 0) :
    HasDerivAt (fun s => cournotHomeProfit P C (xp s) (yp s)) (yp t₀ * p' * x') t₀ ∧
      (0 < yp t₀ → p' < 0 → x' < 0 → 0 < yp t₀ * p' * x') := by
  have h := (hy.fun_mul (hP.comp (h := fun s => xp s + yp s) t₀ (hx.fun_add hy))).fun_sub
    (hC.comp t₀ hy)
  refine ⟨?_, fun hy0 hp hx' => ?_⟩
  · have hv : yp t₀ * p' * x' = y' * P (xp t₀ + yp t₀) + yp t₀ * (p' * (x' + y')) - c' * y' := by
      linear_combination (-y') * hfoc
    rw [hv]
    exact h
  · have : yp t₀ * p' < 0 := mul_neg_of_pos_of_neg hy0 hp
    nlinarith

/-- Feenstra, p. 227 (and fn 5): there is no direct link between the sign of the efficiency term
`[p - C'] dy/dt` of (7.3′) and the change in home profits. With constant marginal costs,
`p' = -1`, `p'' = 3/2`, `x = 1/10`, `y = 1`, both second-order conditions and stability hold,
home output falls (`dy/dt = -π_yx/Δ < 0`), yet home profits rise (`y p' dx/dt > 0`). -/
theorem cournotTariff_lastTerm_sign_example :
    ∃ p' p'' x y : ℝ, 0 < x ∧ 0 < y ∧ 2 * p' + x * p'' < 0 ∧ 2 * p' + y * p'' < 0 ∧
      0 < (2 * p' + x * p'') * (2 * p' + y * p'') - (p' + x * p'') * (p' + y * p'') ∧
      -(p' + y * p'') / ((2 * p' + x * p'') * (2 * p' + y * p'') - (p' + x * p'') * (p' + y * p''))
        < 0 ∧
      0 < y * p' * ((2 * p' + y * p'') /
        ((2 * p' + x * p'') * (2 * p' + y * p'') - (p' + x * p'') * (p' + y * p''))) :=
  ⟨-1, 3 / 2, 1 / 10, 1, by norm_num⟩

/-- Feenstra, welfare with free entry of home firms, p. 228: with zero profits,
`W = V(p(t)) + L + t m(t)`. -/
def freeEntryWelfare (V p m : ℝ → ℝ) (L t : ℝ) : ℝ := V (p t) + (L + t * m t)

/-- Feenstra, (7.26), p. 228: with `V'(p) = -d(p)`, `dW/dt = -d(p) dp/dt + m + t dm/dt`. -/
theorem equation_7_26 {V p m : ℝ → ℝ} {L t D p' m' : ℝ} (hV : HasDerivAt V (-D) (p t))
    (hp : HasDerivAt p p' t) (hm : HasDerivAt m m' t) :
    HasDerivAt (freeEntryWelfare V p m L) (-D * p' + m t + t * m') t := by
  have h := (hV.comp t hp).fun_add ((hasDerivAt_const t L).fun_add ((hasDerivAt_id' t).fun_mul hm))
  unfold freeEntryWelfare
  convert h using 1
  · funext s
    simp only [Function.comp_apply]
  · ring

/-- Feenstra, p. 228: with free entry, at `t = 0` the derivative (7.26) is positive (a small
tariff raises welfare) if and only if the pass-through is below the import share,
`dp/dt < m/d(p)`. -/
theorem freeEntry_small_tariff_iff {D p' m m' : ℝ} (hD : 0 < D) :
    0 < -D * p' + m + 0 * m' ↔ p' < m / D := by
  rw [lt_div_iff₀ hD]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 228: with free entry, a terms-of-trade gain (`dp/dt < 1`) is not enough: with
import share `m/d = 1/2` and pass-through `3/4`, the derivative (7.26) at free trade is
negative. -/
theorem freeEntry_passThrough_lt_one_not_sufficient :
    ∃ D p' m : ℝ, 0 < m ∧ m < D ∧ p' < 1 ∧ -D * p' + m + 0 * 0 < 0 :=
  ⟨1, 3 / 4, 1 / 2, by norm_num⟩

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Homogeneous demands and Bertrand elasticities (Feenstra, Ch. 7, Problems 7.5 and 7.7(a))

Bertrand competition in Feenstra (pp. 228–233) uses demand functions `d(p, q, I)` that are
homogeneous of degree zero in prices and expenditure. This module proves the properties of
their elasticities that the text uses.

* `problem_7_5_a`: the derivative (Fréchet derivative) of a function homogeneous of degree `α`
  is homogeneous of degree `α - 1`; `bertrand_euler`: Euler's relation `f'(v) v = α f(v)`.
* `bertrandOwnElasticity`: `η(p, q, I) = -q d_q / d`, with `d_q` the partial derivative in the
  second coordinate; `problem_7_5_b_partial`: `d_q` is homogeneous of degree `-1`;
  `problem_7_5_b`: `η` is homogeneous of degree zero.
* `problem_7_5_c`: with unit income elasticity, `d(p, q, I) = φ(p, q) I`: the income elasticity
  is one, `η` does not depend on `I` (`problem_7_5_c_income_free`), and `η` is a function of
  `q/p` alone.
* `problem_7_7_a`: `d_q q + d_p p + d_I I = 0`, and with unit income elasticity
  `d_p p/d = η - 1`.
* `bertrand_demand_example`: `d(p, q, I) = I e^{-q/p}/q` is homogeneous of degree zero with
  unit income elasticity (an instance of the hypotheses).
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, Problem 7.5(a), p. 252: if `f(λ v) = λ^α f(v)` for all `λ > 0` and `f` has
derivative `f'` at `v`, then `f` has derivative `λ^(α - 1) f'` at `λ v`: the first derivative is
homogeneous of degree `α - 1`. -/
theorem problem_7_5_a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {v : E} {α lam : ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, f (μ • w) = μ ^ α * f w) (hf : HasFDerivAt f f' v)
    (hlam : 0 < lam) : HasFDerivAt f (lam ^ (α - 1) • f') (lam • v) := by
  have heq : f = fun w => lam ^ α * f (lam⁻¹ • w) := by
    funext w
    rw [← hhom lam hlam, smul_inv_smul₀ hlam.ne']
  have hlin : HasFDerivAt (fun w : E => lam⁻¹ • w) (lam⁻¹ • ContinuousLinearMap.id ℝ E)
      (lam • v) := (hasFDerivAt_id (lam • v)).const_smul lam⁻¹
  have hf' : HasFDerivAt f f' (lam⁻¹ • lam • v) := by
    rwa [inv_smul_smul₀ hlam.ne']
  have hc := (hf'.comp (lam • v) hlin).const_mul (lam ^ α)
  have hD : lam ^ α • f'.comp (lam⁻¹ • ContinuousLinearMap.id ℝ E) = lam ^ (α - 1) • f' := by
    ext w
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
    rw [Real.rpow_sub_one hlam.ne']
    field_simp
  rw [heq, ← hD]
  exact hc

/-- Euler's relation for homogeneous functions (used in Problems 7.5 and 7.7, pp. 252–253): if
`f(λ v) = λ^α f(v)` for all `λ > 0` and `f` has derivative `f'` at `v`, then
`f'(v) = α f(v)`. -/
theorem bertrand_euler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {v : E} {α : ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, f (μ • w) = μ ^ α * f w) (hf : HasFDerivAt f f' v) :
    f' v = α * f v := by
  have hs : HasDerivAt (fun μ : ℝ => μ • v) ((1 : ℝ) • v) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const v
  have hf1 : HasFDerivAt f f' ((1 : ℝ) • v) := by rwa [one_smul]
  have h1 : HasDerivAt (fun μ : ℝ => f (μ • v)) (f' ((1 : ℝ) • v)) 1 :=
    hf1.comp_hasDerivAt (1 : ℝ) hs
  have h2 : HasDerivAt (fun μ : ℝ => μ ^ α * f v) (α * (1 : ℝ) ^ (α - 1) * f v) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const (f v)
  have heq : (fun μ : ℝ => f (μ • v)) =ᶠ[𝓝 1] fun μ => μ ^ α * f v := by
    filter_upwards [lt_mem_nhds one_pos] with μ hμ using hhom μ hμ v
  have h := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa using h

/-- Feenstra, the elasticity in Problem 7.5(b), p. 252: for demand `d(p, q, I)`,
`η(p, q, I) = -q d_q(p, q, I)/d(p, q, I)`, where `d_q` is the derivative of `s ↦ d(p, s, I)`
at `q`. -/
noncomputable def bertrandOwnElasticity (d : ℝ × ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  -(v.2.1 * deriv (fun s => d (v.1, s, v.2.2)) v.2.1) / d v

/-- Feenstra, Problem 7.5(b), p. 252 (first part): if `d` is homogeneous of degree zero in
`(p, q, I)`, its partial derivative `d_q` is homogeneous of degree minus one:
`d_q(λ v) = λ⁻¹ d_q(v)`. -/
theorem problem_7_5_b_partial {d : ℝ × ℝ × ℝ → ℝ} (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w)
    (v : ℝ × ℝ × ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (fun s => d ((lam • v).1, s, (lam • v).2.2)) (lam • v).2.1 =
      lam⁻¹ * deriv (fun s => d (v.1, s, v.2.2)) v.2.1 := by
  have hsec : (fun s => d ((lam • v).1, s, (lam • v).2.2)) =
      fun s => (fun r => d (v.1, r, v.2.2)) (lam⁻¹ * s) := by
    funext s
    rw [← hhom lam⁻¹ (inv_pos.2 hlam)]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    rw [inv_mul_cancel_left₀ hlam.ne', inv_mul_cancel_left₀ hlam.ne']
  rw [hsec, deriv_comp_mul_left (f := fun r => d (v.1, r, v.2.2)) (c := lam⁻¹)]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  rw [inv_mul_cancel_left₀ hlam.ne']

/-- Feenstra, Problem 7.5(b), p. 252: if `d` is homogeneous of degree zero in `(p, q, I)`, the
elasticity `η = -q d_q/d` is homogeneous of degree zero. -/
theorem problem_7_5_b {d : ℝ × ℝ × ℝ → ℝ} (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w)
    (v : ℝ × ℝ × ℝ) {lam : ℝ} (hlam : 0 < lam) :
    bertrandOwnElasticity d (lam • v) = bertrandOwnElasticity d v := by
  unfold bertrandOwnElasticity
  rw [problem_7_5_b_partial hhom v hlam, hhom lam hlam v]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hlam.ne', one_mul]

/-- Feenstra, Problem 7.5(c), p. 252 (first part): if demand is `d(p, q, I) = φ(p, q) I`, the
elasticity `η` does not depend on expenditure `I ≠ 0`: it equals `-q φ_q/φ`. -/
theorem problem_7_5_c_income_free {d : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hd : ∀ w, d w = φ (w.1, w.2.1) * w.2.2) (p q : ℝ) {I : ℝ} (hI : I ≠ 0) :
    bertrandOwnElasticity d (p, q, I) =
      -(q * deriv (fun s => φ (p, s)) q) / φ (p, q) := by
  unfold bertrandOwnElasticity
  simp only [hd]
  rw [deriv_mul_const_field, ← mul_assoc, neg_div, neg_div, mul_div_mul_right _ _ hI]

/-- Feenstra, Problem 7.5(c), p. 252: with unit income elasticity, `d(p, q, I) = φ(p, q) I`,
(i) the income elasticity `(∂d/∂I)(I/d)` is one; and if moreover `d` is homogeneous of degree
zero, (ii) `η(p, q, I)` is a function of `q/p` alone (for `p > 0`, `I ≠ 0`). -/
theorem problem_7_5_c {d : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hd : ∀ w, d w = φ (w.1, w.2.1) * w.2.2) (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w) :
    (∀ p q I : ℝ, φ (p, q) ≠ 0 → I ≠ 0 → deriv (fun J => d (p, q, J)) I * I / d (p, q, I) = 1) ∧
      ∃ g : ℝ → ℝ, ∀ p q I : ℝ, 0 < p → I ≠ 0 → bertrandOwnElasticity d (p, q, I) = g (q / p) := by
  refine ⟨fun p q I hφ hI => ?_,
    ⟨fun r => bertrandOwnElasticity d (1, r, 1), fun p q I hp hI => ?_⟩⟩
  · simp only [hd]
    rw [deriv_const_mul_field', deriv_id'']
    field_simp
  · have hv : ((p, q, I) : ℝ × ℝ × ℝ) = p • ((1 : ℝ), q / p, I / p) := by
      simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
    rw [hv, problem_7_5_b hhom _ hp, problem_7_5_c_income_free hd 1 (q / p)
      (div_ne_zero hI hp.ne')]
    exact (problem_7_5_c_income_free hd 1 (q / p) one_ne_zero).symm

/-- Feenstra, Problem 7.7(a), p. 252: for home demand `d(q, p, I)` homogeneous of degree zero
with derivative `D` at `v = (q, p, I)` and partial derivatives `d_q = D(1,0,0)`,
`d_p = D(0,1,0)`, `d_I = D(0,0,1)`: `d_q q + d_p p + d_I I = 0`; with unit income elasticity
`d_I I/d = 1` and `η = -d_q q/d`, `d_p p/d = η - 1`. -/
theorem problem_7_7_a {d : ℝ × ℝ × ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {q p I : ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = d w) (hD : HasFDerivAt d D (q, p, I)) :
    D (1, 0, 0) * q + D (0, 1, 0) * p + D (0, 0, 1) * I = 0 ∧
      (d (q, p, I) ≠ 0 → D (0, 0, 1) * I / d (q, p, I) = 1 →
        D (0, 1, 0) * p / d (q, p, I) = -(D (1, 0, 0) * q) / d (q, p, I) - 1) := by
  have hhom' : ∀ μ : ℝ, 0 < μ → ∀ w, d (μ • w) = μ ^ (0 : ℝ) * d w := fun μ hμ w => by
    rw [Real.rpow_zero, one_mul, hhom μ hμ w]
  have he := bertrand_euler hhom' hD
  have hsplit : ((q, p, I) : ℝ × ℝ × ℝ) =
      q • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + p • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        I • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul] at he
  simp only [smul_eq_mul, zero_mul] at he
  have h1 : D (1, 0, 0) * q + D (0, 1, 0) * p + D (0, 0, 1) * I = 0 := by linarith
  refine ⟨h1, fun hd0 hinc => ?_⟩
  have hI' : D (0, 0, 1) * I = d (q, p, I) := by
    rw [div_eq_one_iff_eq hd0] at hinc
    exact hinc
  field_simp
  linarith

/-- Feenstra, an instance of the demand hypotheses of Problems 7.5–7.7 (pp. 252–253):
`d(p, q, I) = I e^{-q/p}/q` is homogeneous of degree zero in `(p, q, I)` and of the unit-income
form `φ(p, q) I` with `φ(p, q) = e^{-q/p}/q`. -/
theorem bertrand_demand_example :
    (∀ μ : ℝ, 0 < μ → ∀ w : ℝ × ℝ × ℝ,
      (fun v : ℝ × ℝ × ℝ => v.2.2 * Real.exp (-(v.2.1 / v.1)) / v.2.1) (μ • w) =
        (fun v : ℝ × ℝ × ℝ => v.2.2 * Real.exp (-(v.2.1 / v.1)) / v.2.1) w) ∧
      ∀ w : ℝ × ℝ × ℝ, w.2.2 * Real.exp (-(w.2.1 / w.1)) / w.2.1 =
        (fun r : ℝ × ℝ => Real.exp (-(r.2 / r.1)) / r.2) (w.1, w.2.1) * w.2.2 := by
  refine ⟨fun μ hμ w => ?_, fun w => by ring⟩
  obtain ⟨p, q, I⟩ := w
  simp only [Prod.smul_mk, smul_eq_mul]
  rw [mul_div_mul_left _ _ hμ.ne', mul_assoc, mul_div_mul_left _ _ hμ.ne']

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Tariffs under Bertrand duopoly (Feenstra, Ch. 7, pp. 228–233; Problems 7.6–7.8)

The import price (tariff inclusive) is `p = (1 + τ) p*`, the domestic price is `q`, and the
elasticities are functions of relative prices, `η*(p/q)` and `η(q/p)` (Problem 7.5). Marginal
costs `c*`, `c` are constant. Comparative statics are exact derivatives along differentiable
paths of solutions of the first-order conditions (7.28), solved by hand.

Throughout, `A* = 1 - 1/η*`, `B* = (p/q) η*'/η*²`, `A = 1 - 1/η`, `B = (q/p) η'/η²`;
`η*' > 0`, `η' > 0` make `B*, B > 0`.

* `bertrandForeignProfit`, `bertrandHomeProfit` (7.27a,b); `equation_7_28a`, `equation_7_28b`:
  the first-order conditions in elasticity form.
* `bertrand_stability_iff`: stability `π_qq π*_pp - π_qp π*_pq > 0` ⇔ the product of the
  reaction-curve slopes is below one; `bertrand_stability_printed_false`: the printed condition
  `π_qq π*_pp - π_qp π*_pp > 0` does not give this.
* `bertrand_reaction_slope_sign`: a reaction curve slopes up iff `π*_pq > 0` (from Tirole's
  `claim_introII_e`).
* `bertrand_foc_hasDerivAt`: derivative of `a (1 - 1/η(a/b))` along paths.
* `problem_7_6_a_foreign`, `problem_7_6_a_home`: the reaction curves slope up with elasticities
  `B*/(A* + B*)`, `B/(A + B)` in `(0, 1)`; `problem_7_6_b`: the elasticity of `r*` with respect
  to `1 + τ` is `A*/(A* + B*) ∈ (0, 1)`.
* `problem_7_6_c`: along the equilibrium path, `(dp/dτ)(1 + τ)/p = A*(A + B)/Δ` and
  `(dq/dτ)(1 + τ)/q = A* B/Δ`, `Δ = A*A + A*B + B*A`.
* `bertrand_footnote_8`; `bertrand_tariff_termsOfTrade`: pass-through below one, both prices
  rise, `p/q` rises (Figure 7.7) and `dp*/dτ < 0`; `bertrand_tariff_example`: an explicit
  equilibrium path (`η*(u) = 1 + u`, `η(v) = 1 + v`) satisfying all hypotheses.
* `equation_7_29`, `equation_7_30`; `bertrand_constElasticity_noTermsOfTrade`.
* `bertrandWelfare`, `equation_7_31`, `bertrand_small_tariff_gain`.
* `bertrand_footnote_9`, `problem_7_7_b`: home output rises along the home reaction curve iff
  its elasticity is below `(η - 1)/η`, iff `(q/p) η'/η < (η - 1)²`.
* `problem_7_8`: foreign profits fall with the tariff.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, foreign profits (7.27a), p. 229: with import demand `d*(p, q)` (expenditure held
fixed and suppressed), `π* = p d*(p, q)/(1 + τ) - C*[d*(p, q)]`. -/
noncomputable def bertrandForeignProfit (Xs : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ) (τ p q : ℝ) : ℝ :=
  p * Xs p q / (1 + τ) - Cs (Xs p q)

/-- Feenstra, home profits (7.27b), p. 229: `π = q d(p, q) - C[d(p, q)]`. -/
def bertrandHomeProfit (Y : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (p q : ℝ) : ℝ := q * Y p q - C (Y p q)

/-- Feenstra, (7.28a), p. 229: `π*_p = (d* + p d*_p)/(1 + τ) - C*' d*_p`, and (with `d* ≠ 0`,
`d*_p ≠ 0`, `p ≠ 0`, `1 + τ ≠ 0`) `π*_p = 0` iff `p(1 - 1/η*) = (1 + τ) C*'`, where
`η* = -d*_p p/d*`. -/
theorem equation_7_28a {Xs : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {τ p q xp c' : ℝ}
    (hX : HasDerivAt (fun p => Xs p q) xp p) (hC : HasDerivAt Cs c' (Xs p q)) :
    HasDerivAt (fun p => bertrandForeignProfit Xs Cs τ p q)
        ((Xs p q + p * xp) / (1 + τ) - c' * xp) p ∧
      (p ≠ 0 → Xs p q ≠ 0 → xp ≠ 0 → 1 + τ ≠ 0 →
        ((Xs p q + p * xp) / (1 + τ) - c' * xp = 0 ↔
          p * (1 - 1 / (-(xp * p) / Xs p q)) = (1 + τ) * c')) := by
  refine ⟨?_, fun hp0 hx hxp hτ => ?_⟩
  · have h := (((hasDerivAt_id' p).fun_mul hX).div_const (1 + τ)).fun_sub (hC.comp p hX)
    unfold bertrandForeignProfit
    convert h using 1
    · rfl
    · ring
  · have hp : p * (1 - 1 / (-(xp * p) / Xs p q)) = p + Xs p q / xp := by
      field_simp
      ring
    rw [hp, sub_eq_zero, div_eq_iff hτ]
    constructor <;> intro h
    · field_simp
      linear_combination h
    · field_simp at h
      linear_combination h

/-- Feenstra, (7.28b), p. 229: `π_q = d + q d_q - C' d_q`, and (with `d ≠ 0`, `d_q ≠ 0`, `q ≠ 0`)
`π_q = 0` iff `q(1 - 1/η) = C'`, where `η = -d_q q/d`. -/
theorem equation_7_28b {Y : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {p q yq c' : ℝ}
    (hY : HasDerivAt (fun q => Y p q) yq q) (hC : HasDerivAt C c' (Y p q)) :
    HasDerivAt (fun q => bertrandHomeProfit Y C p q) (Y p q + q * yq - c' * yq) q ∧
      (q ≠ 0 → Y p q ≠ 0 → yq ≠ 0 →
        (Y p q + q * yq - c' * yq = 0 ↔ q * (1 - 1 / (-(yq * q) / Y p q)) = c')) := by
  refine ⟨?_, fun hq0 hy hyq => ?_⟩
  · have h := ((hasDerivAt_id' q).fun_mul hY).fun_sub (hC.comp q hY)
    unfold bertrandHomeProfit
    convert h using 1
    · rfl
    · ring
  · have hq : q * (1 - 1 / (-(yq * q) / Y p q)) = q + Y p q / yq := by
      field_simp
      ring
    rw [hq]
    constructor <;> intro h
    · field_simp
      linear_combination h
    · field_simp at h
      linear_combination h

/-- Feenstra, stability condition, p. 229 (corrected): with the second-order conditions
`π*_pp < 0`, `π_qq < 0` and reaction-curve slopes `r*' = -π*_pq/π*_pp`, `r' = -π_qp/π_qq`,
`π_qq π*_pp - π_qp π*_pq > 0` if and only if `r*' r' < 1`. -/
theorem bertrand_stability_iff {spp spq sqq sqp rs' rh' : ℝ} (hspp : spp < 0) (hsqq : sqq < 0)
    (hrs : rs' = -spq / spp) (hrh : rh' = -sqp / sqq) :
    0 < sqq * spp - sqp * spq ↔ rs' * rh' < 1 := by
  have hpos : 0 < sqq * spp := mul_pos_of_neg_of_neg hsqq hspp
  have hprod : rs' * rh' = (sqp * spq) / (sqq * spp) := by
    rw [hrs, hrh]
    field_simp
  rw [hprod, div_lt_one hpos]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 229: the stability condition as printed, `π_qq π*_pp - π_qp π*_pp > 0` (with
`π*_pp` where the cross partial `π*_pq` belongs), does not imply stability: with
`π*_pp = π_qq = -1`, `π_qp = 1/2`, `π*_pq = 3`, the printed expression is `3/2 > 0` but
`π_qq π*_pp - π_qp π*_pq = -1/2` and the slopes multiply to `3/2 > 1`. -/
theorem bertrand_stability_printed_false :
    ¬ ∀ spp spq sqq sqp : ℝ, spp < 0 → sqq < 0 → 0 < sqq * spp - sqp * spp →
      0 < sqq * spp - sqp * spq := by
  intro h
  have := h (-1) 3 (-1) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Feenstra, p. 230 (Figure 7.6), in general form from Tirole's sign rule for reaction
functions (`TIO.ShortRunPriceCompetition.claim_introII_e`): if the foreign marginal profit
`π*_p(p, q)` vanishes along the reaction curve `p = r*(q)` and `π*_pp < 0`, the reaction curve
slopes up if and only if `π*_pq > 0` (prices are strategic complements). -/
theorem bertrand_reaction_slope_sign {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' q : ℝ}
    (hfoc : ∀ q, D (R q) q = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R q) q • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R q) q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R q, q))
    (hR : HasDerivAt R R' q) (hsoc : D₁₁ (R q) q < 0) : 0 < R' ↔ 0 < D₁₂ (R q) q :=
  (TIO.ShortRunPriceCompetition.claim_introII_e hfoc hD hR hsoc).2.1

/-- Feenstra, fn 8, p. 230: with `p = (1 + τ) p*(τ)`, `dp/dτ = p* + (1 + τ) dp*/dτ`, so
`(dp/dτ)(1 + τ)/p = 1 + (dp*/dτ)(1 + τ)/p*`; hence a pass-through below one gives
`dp*/dτ < 0`. -/
theorem bertrand_footnote_8 {ps : ℝ → ℝ} {τ ps' : ℝ} (hps : HasDerivAt ps ps' τ)
    (hps0 : 0 < ps τ) (hτ : 0 < 1 + τ) :
    HasDerivAt (fun s => (1 + s) * ps s) (ps τ + (1 + τ) * ps') τ ∧
      (ps τ + (1 + τ) * ps') * (1 + τ) / ((1 + τ) * ps τ) = 1 + ps' * (1 + τ) / ps τ ∧
      ((ps τ + (1 + τ) * ps') * (1 + τ) / ((1 + τ) * ps τ) < 1 → ps' < 0) := by
  have hid : (ps τ + (1 + τ) * ps') * (1 + τ) / ((1 + τ) * ps τ) = 1 + ps' * (1 + τ) / ps τ := by
    field_simp
  refine ⟨?_, hid, fun h => ?_⟩
  · have := ((hasDerivAt_id' τ).const_add 1).fun_mul hps
    convert this using 1
    ring
  · rw [hid] at h
    have : ps' * (1 + τ) / ps τ < 0 := by linarith
    rw [div_neg_iff] at this
    rcases this with ⟨-, h2⟩ | ⟨h1, -⟩
    · linarith
    · nlinarith

/-- The derivative of `a (1 - 1/η(a/b))` (the left side of (7.28a,b)) along differentiable
paths `a(s)`, `b(s)`, with `u = a/b`:
`a'(1 - 1/η(u)) + a (η'/η²) (a'b - ab')/b²`. -/
theorem bertrand_foc_hasDerivAt {η a b : ℝ → ℝ} {s₀ a' b' e' : ℝ} (ha : HasDerivAt a a' s₀)
    (hb : HasDerivAt b b' s₀) (hη : HasDerivAt η e' (a s₀ / b s₀)) (hb0 : b s₀ ≠ 0)
    (hη0 : η (a s₀ / b s₀) ≠ 0) :
    HasDerivAt (fun s => a s * (1 - 1 / η (a s / b s)))
      (a' * (1 - 1 / η (a s₀ / b s₀)) +
        a s₀ * (e' / η (a s₀ / b s₀) ^ 2) * ((a' * b s₀ - a s₀ * b') / b s₀ ^ 2)) s₀ := by
  have hu : HasDerivAt (fun s => a s / b s) ((a' * b s₀ - a s₀ * b') / b s₀ ^ 2) s₀ :=
    ha.div hb hb0
  have hinv := (hη.comp s₀ hu).inv hη0
  have h := ha.fun_mul ((hasDerivAt_const s₀ (1 : ℝ)).fun_sub hinv)
  convert h using 1
  · funext s
    simp [one_div]
  · simp only [Function.comp_apply, Pi.inv_apply, one_div]
    ring

/-- Feenstra, Problem 7.6(a), p. 252 (foreign reaction curve, Figure 7.6): along a
differentiable reaction curve `p = r*(q)` solving (7.28a) with constant marginal cost
(`p(1 - 1/η*(p/q)) = k`, `k = (1 + τ)c*` fixed), its elasticity is
`(dp/dq)(q/p) = B*/(A* + B*)`, which lies in `(0, 1)` when `η* > 1` and `η*' > 0`: the curve
slopes up, with a dampened response. -/
theorem problem_7_6_a_foreign {ηs r : ℝ → ℝ} {q₀ r' es' k : ℝ}
    (hfoc : ∀ᶠ q in 𝓝 q₀, r q * (1 - 1 / ηs (r q / q)) = k)
    (hr : HasDerivAt r r' q₀) (hηs : HasDerivAt ηs es' (r q₀ / q₀))
    (hr0 : 0 < r q₀) (hq0 : 0 < q₀) (hs1 : 1 < ηs (r q₀ / q₀)) (hes : 0 < es') :
    r' * q₀ / r q₀ = (r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) /
        ((1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) ∧
      0 < r' * q₀ / r q₀ ∧ r' * q₀ / r q₀ < 1 := by
  have hη0 : ηs (r q₀ / q₀) ≠ 0 := by linarith
  have hD := bertrand_foc_hasDerivAt (b := fun q => q) hr (hasDerivAt_id' q₀) hηs hq0.ne' hη0
  have h := hD.unique ((hasDerivAt_const q₀ k).congr_of_eventuallyEq hfoc)
  have hA : 0 < 1 - 1 / ηs (r q₀ / q₀) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hs1
  have hB : 0 < r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2 := by positivity
  have he : r' * q₀ / r q₀ * ((1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) =
      r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2 := by
    field_simp
    field_simp at h
    linear_combination h
  have hsum : 0 < (1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2 := by linarith
  have hval := (eq_div_iff hsum.ne').2 he
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    positivity
  · rw [hval, div_lt_one hsum]
    linarith

/-- Feenstra, Problem 7.6(a), p. 252 (home reaction curve, Figure 7.6): along a differentiable
reaction curve `q = r(p)` solving (7.28b) with constant marginal cost
(`q(1 - 1/η(q/p)) = c`), its elasticity is `(dq/dp)(p/q) = B/(A + B) ∈ (0, 1)` when `η > 1`
and `η' > 0`. -/
theorem problem_7_6_a_home {ηh r : ℝ → ℝ} {p₀ r' eh' c : ℝ}
    (hfoc : ∀ᶠ p in 𝓝 p₀, r p * (1 - 1 / ηh (r p / p)) = c)
    (hr : HasDerivAt r r' p₀) (hηh : HasDerivAt ηh eh' (r p₀ / p₀))
    (hr0 : 0 < r p₀) (hp0 : 0 < p₀) (hh1 : 1 < ηh (r p₀ / p₀)) (heh : 0 < eh') :
    r' * p₀ / r p₀ = (r p₀ / p₀ * eh' / ηh (r p₀ / p₀) ^ 2) /
        ((1 - 1 / ηh (r p₀ / p₀)) + r p₀ / p₀ * eh' / ηh (r p₀ / p₀) ^ 2) ∧
      0 < r' * p₀ / r p₀ ∧ r' * p₀ / r p₀ < 1 :=
  problem_7_6_a_foreign hfoc hr hηh hr0 hp0 hh1 heh

/-- Feenstra, Problem 7.6(b), p. 252 (and p. 230): holding `q` fixed, along a differentiable
path `p = r*(q, τ)` solving (7.28a) with constant marginal cost `c* > 0`, the elasticity of
the foreign reaction curve with respect to `1 + τ` is
`(dp/dτ)(1 + τ)/p = A*/(A* + B*) ∈ (0, 1)`: the tariff shifts the foreign reaction curve
rightward, by less than the tariff. -/
theorem problem_7_6_b {ηs r : ℝ → ℝ} {q τ₀ r' es' cs : ℝ}
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, r τ * (1 - 1 / ηs (r τ / q)) = (1 + τ) * cs)
    (hr : HasDerivAt r r' τ₀) (hηs : HasDerivAt ηs es' (r τ₀ / q))
    (hr0 : 0 < r τ₀) (hq0 : 0 < q) (hs1 : 1 < ηs (r τ₀ / q)) (hes : 0 < es') :
    r' * (1 + τ₀) / r τ₀ = (1 - 1 / ηs (r τ₀ / q)) /
        ((1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2) ∧
      0 < r' * (1 + τ₀) / r τ₀ ∧ r' * (1 + τ₀) / r τ₀ < 1 := by
  have hη0 : ηs (r τ₀ / q) ≠ 0 := by linarith
  have hD := bertrand_foc_hasDerivAt (b := fun _ => q) hr (hasDerivAt_const τ₀ q) hηs hq0.ne' hη0
  have hR : HasDerivAt (fun τ => (1 + τ) * cs) cs τ₀ := by
    simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const cs
  have h := hD.unique (hR.congr_of_eventuallyEq hfoc)
  have h0 := hfoc.self_of_nhds
  have hA : 0 < 1 - 1 / ηs (r τ₀ / q) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hs1
  have hB : 0 < r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2 := by positivity
  have hτ : 1 + τ₀ ≠ 0 := by
    intro hτ
    rw [hτ, zero_mul] at h0
    have : 0 < r τ₀ * (1 - 1 / ηs (r τ₀ / q)) := mul_pos hr0 hA
    linarith
  have hcs : cs = r τ₀ * (1 - 1 / ηs (r τ₀ / q)) / (1 + τ₀) := by
    rw [h0]
    field_simp
  have he : r' * (1 + τ₀) / r τ₀ * ((1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2) =
      1 - 1 / ηs (r τ₀ / q) := by
    rw [hcs] at h
    field_simp
    field_simp at h
    apply mul_left_cancel₀ hq0.ne'
    linear_combination h
  have hsum : 0 < (1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2 := by linarith
  have hval := (eq_div_iff hsum.ne').2 he
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    positivity
  · rw [hval, div_lt_one hsum]
    linarith

/-- The linear system behind Problem 7.6(c), in proportional changes `P = (dp/dτ)(1 + τ)/p`,
`Q = (dq/dτ)(1 + τ)/q`: `A* P + B*(P - Q) = A*` and `A Q + B(Q - P) = 0` give
`P = A*(A + B)/Δ` and `Q = A* B/Δ`, `Δ = A*A + A*B + B*A`. -/
theorem bertrand_hat_solution {As Bs Ah Bh P Q : ℝ} (hF : As * P + Bs * (P - Q) = As)
    (hH : Ah * Q + Bh * (Q - P) = 0) (hΔ : As * Ah + As * Bh + Bs * Ah ≠ 0) :
    P = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) ∧
      Q = As * Bh / (As * Ah + As * Bh + Bs * Ah) := by
  constructor
  · rw [eq_div_iff hΔ]
    linear_combination (Ah + Bh) * hF + Bs * hH
  · rw [eq_div_iff hΔ]
    linear_combination Bh * hF + (As + Bs) * hH

/-- Feenstra, Problem 7.6(c), p. 252 (and pp. 230–232, Figure 7.7): along a differentiable
Bertrand equilibrium path `(p(τ), q(τ))` solving (7.28a,b) with constant marginal costs
`c* > 0`, `c`, and elasticities `η*(p/q) > 1`, `η(q/p) > 1` with `η*' > 0`, `η' > 0`:
`(dp/dτ)(1 + τ)/p = A*(A + B)/Δ` and `(dq/dτ)(1 + τ)/q = A* B/Δ`, `Δ = A*A + A*B + B*A`. -/
theorem problem_7_6_c {ηs ηh pp qp : ℝ → ℝ} {τ₀ p' q' es' eh' cs c As Bs Ah Bh : ℝ}
    (hfa : ∀ᶠ τ in 𝓝 τ₀, pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs)
    (hfb : ∀ᶠ τ in 𝓝 τ₀, qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hp : HasDerivAt pp p' τ₀) (hq : HasDerivAt qp q' τ₀)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hp0 : 0 < pp τ₀) (hq0 : 0 < qp τ₀) (hs1 : 1 < ηs (pp τ₀ / qp τ₀))
    (hh1 : 1 < ηh (qp τ₀ / pp τ₀)) (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hAs : As = 1 - 1 / ηs (pp τ₀ / qp τ₀))
    (hBs : Bs = pp τ₀ / qp τ₀ * es' / ηs (pp τ₀ / qp τ₀) ^ 2)
    (hAh : Ah = 1 - 1 / ηh (qp τ₀ / pp τ₀))
    (hBh : Bh = qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2) :
    p' * (1 + τ₀) / pp τ₀ = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) ∧
      q' * (1 + τ₀) / qp τ₀ = As * Bh / (As * Ah + As * Bh + Bs * Ah) ∧
      0 < As ∧ 0 < Bs ∧ 0 < Ah ∧ 0 < Bh ∧ 0 < 1 + τ₀ := by
  have hs0 : ηs (pp τ₀ / qp τ₀) ≠ 0 := by linarith
  have hh0 : ηh (qp τ₀ / pp τ₀) ≠ 0 := by linarith
  have hDa := bertrand_foc_hasDerivAt hp hq hηs hq0.ne' hs0
  have hDb := bertrand_foc_hasDerivAt hq hp hηh hp0.ne' hh0
  have hR : HasDerivAt (fun τ => (1 + τ) * cs) cs τ₀ := by
    simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const cs
  have hF := hDa.unique (hR.congr_of_eventuallyEq hfa)
  have hH := hDb.unique ((hasDerivAt_const τ₀ c).congr_of_eventuallyEq hfb)
  have hfoc := hfa.self_of_nhds
  have hAs0 : 0 < As := by
    rw [hAs, sub_pos, div_lt_one (by linarith)]
    exact hs1
  have hAh0 : 0 < Ah := by
    rw [hAh, sub_pos, div_lt_one (by linarith)]
    exact hh1
  have hBs0 : 0 < Bs := by rw [hBs]; positivity
  have hBh0 : 0 < Bh := by rw [hBh]; positivity
  have hτ : 0 < 1 + τ₀ := by
    have : 0 < pp τ₀ * (1 - 1 / ηs (pp τ₀ / qp τ₀)) := mul_pos hp0 (hAs ▸ hAs0)
    rw [hfoc] at this
    exact pos_of_mul_pos_left this hcs.le
  have hcsv : cs = pp τ₀ * (1 - 1 / ηs (pp τ₀ / qp τ₀)) / (1 + τ₀) := by
    rw [hfoc]
    field_simp
  have hF' : As * (p' * (1 + τ₀) / pp τ₀) +
      Bs * (p' * (1 + τ₀) / pp τ₀ - q' * (1 + τ₀) / qp τ₀) = As := by
    rw [hcsv] at hF
    subst hAs hBs
    field_simp
    field_simp at hF
    linear_combination hF
  have hH' : Ah * (q' * (1 + τ₀) / qp τ₀) +
      Bh * (q' * (1 + τ₀) / qp τ₀ - p' * (1 + τ₀) / pp τ₀) = 0 := by
    subst hAh hBh
    field_simp
    field_simp at hH
    linear_combination (1 + τ₀) * hH
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  obtain ⟨h1, h2⟩ := bertrand_hat_solution hF' hH' hΔ.ne'
  exact ⟨h1, h2, hAs0, hBs0, hAh0, hBh0, hτ⟩

/-- Feenstra, pp. 230–232 (Figure 7.7, with fn 8): under the hypotheses of `problem_7_6_c`, the
pass-through of the ad valorem tariff is below one, `0 < (dp/dτ)(1 + τ)/p < 1`; both prices
rise; the relative price `p/q` of the importable rises (point D lies below the ray through B);
and the net-of-tariff foreign price `p* = p/(1 + τ)` falls (a terms-of-trade gain). -/
theorem bertrand_tariff_termsOfTrade {ηs ηh pp qp : ℝ → ℝ} {τ₀ p' q' es' eh' cs c : ℝ}
    (hfa : ∀ᶠ τ in 𝓝 τ₀, pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs)
    (hfb : ∀ᶠ τ in 𝓝 τ₀, qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hp : HasDerivAt pp p' τ₀) (hq : HasDerivAt qp q' τ₀)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hp0 : 0 < pp τ₀) (hq0 : 0 < qp τ₀) (hs1 : 1 < ηs (pp τ₀ / qp τ₀))
    (hh1 : 1 < ηh (qp τ₀ / pp τ₀)) (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs) :
    (0 < p' * (1 + τ₀) / pp τ₀ ∧ p' * (1 + τ₀) / pp τ₀ < 1) ∧ 0 < p' ∧ 0 < q' ∧
      HasDerivAt (fun τ => pp τ / qp τ) ((p' * qp τ₀ - pp τ₀ * q') / qp τ₀ ^ 2) τ₀ ∧
      0 < (p' * qp τ₀ - pp τ₀ * q') / qp τ₀ ^ 2 ∧
      HasDerivAt (fun τ => pp τ / (1 + τ)) ((p' * (1 + τ₀) - pp τ₀ * 1) / (1 + τ₀) ^ 2) τ₀ ∧
      (p' * (1 + τ₀) - pp τ₀ * 1) / (1 + τ₀) ^ 2 < 0 := by
  obtain ⟨hP, hQ, hAs, hBs, hAh, hBh, hτ⟩ := problem_7_6_c hfa hfb hp hq hηs hηh hp0 hq0 hs1 hh1
    hes heh hcs rfl rfl rfl rfl
  set As := 1 - 1 / ηs (pp τ₀ / qp τ₀)
  set Bs := pp τ₀ / qp τ₀ * es' / ηs (pp τ₀ / qp τ₀) ^ 2
  set Ah := 1 - 1 / ηh (qp τ₀ / pp τ₀)
  set Bh := qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  have hP0 : 0 < p' * (1 + τ₀) / pp τ₀ := by rw [hP]; positivity
  have hP1 : p' * (1 + τ₀) / pp τ₀ < 1 := by
    rw [hP, div_lt_one hΔ]
    nlinarith [mul_pos hBs hAh]
  have hQ0 : 0 < q' * (1 + τ₀) / qp τ₀ := by rw [hQ]; positivity
  have hPQ : q' * (1 + τ₀) / qp τ₀ < p' * (1 + τ₀) / pp τ₀ := by
    rw [hP, hQ, div_lt_div_iff_of_pos_right hΔ]
    nlinarith [mul_pos hAs hAh]
  have hp' : 0 < p' := by
    have := mul_pos hP0 hp0
    rw [div_mul_cancel₀ _ hp0.ne'] at this
    exact pos_of_mul_pos_left this hτ.le
  have hq' : 0 < q' := by
    have := mul_pos hQ0 hq0
    rw [div_mul_cancel₀ _ hq0.ne'] at this
    exact pos_of_mul_pos_left this hτ.le
  have hrel : 0 < (p' * qp τ₀ - pp τ₀ * q') / qp τ₀ ^ 2 := by
    apply div_pos _ (by positivity)
    rw [div_lt_div_iff₀ hq0 hp0] at hPQ
    nlinarith
  have hps : (p' * (1 + τ₀) - pp τ₀ * 1) / (1 + τ₀) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    rw [div_lt_one hp0] at hP1
    linarith
  refine ⟨⟨hP0, hP1⟩, hp', hq', hp.div hq hq0.ne', hrel, ?_, hps⟩
  exact hp.div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne'

/-- Feenstra, (7.29), p. 231: dividing (7.28a) by `1 + τ`, the net-of-tariff price
`p* = p/(1 + τ)` satisfies `p*(1 - 1/η*) = C*'`. -/
theorem equation_7_29 {p τ η cs : ℝ} (hτ : 1 + τ ≠ 0) (h : p * (1 - 1 / η) = (1 + τ) * cs) :
    p / (1 + τ) * (1 - 1 / η) = cs := by
  rw [div_mul_eq_mul_div, h]
  field_simp

/-- Feenstra, (7.30), p. 231: totally differentiating (7.29) with constant marginal cost along
differentiable paths `p*(τ)` and `u(τ) = p/q`:
`(dp*/dτ)(1 - 1/η*) + p*(η*'/η*²) du/dτ = 0`, so
`dp*/dτ = -[p* η*'/(η*(η* - 1))] du/dτ`, negative when `η*' > 0` and `p/q` rises. -/
theorem equation_7_30 {ηs ps u : ℝ → ℝ} {τ₀ ps' u' es' cs : ℝ}
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, ps τ * (1 - 1 / ηs (u τ)) = cs)
    (hps : HasDerivAt ps ps' τ₀) (hu : HasDerivAt u u' τ₀) (hηs : HasDerivAt ηs es' (u τ₀))
    (hs1 : 1 < ηs (u τ₀)) :
    ps' * (1 - 1 / ηs (u τ₀)) + ps τ₀ * (es' / ηs (u τ₀) ^ 2) * u' = 0 ∧
      ps' = -(ps τ₀ * es' / (ηs (u τ₀) * (ηs (u τ₀) - 1))) * u' ∧
      (0 < ps τ₀ → 0 < es' → 0 < u' → ps' < 0) := by
  have hη0 : ηs (u τ₀) ≠ 0 := by linarith
  have hη1 : ηs (u τ₀) - 1 ≠ 0 := by linarith
  have hinv := (hηs.comp τ₀ hu).inv hη0
  have hD := hps.fun_mul ((hasDerivAt_const τ₀ (1 : ℝ)).fun_sub hinv)
  have h := hD.unique ((hasDerivAt_const τ₀ cs).congr_of_eventuallyEq
    (by filter_upwards [hfoc] with τ h; simpa [one_div] using h))
  simp only [Function.comp_apply, Pi.inv_apply, zero_sub, neg_div, neg_neg] at h
  have h1 : ps' * (1 - 1 / ηs (u τ₀)) + ps τ₀ * (es' / ηs (u τ₀) ^ 2) * u' = 0 := by
    rw [← h, one_div]
    ring
  have h2 : ps' = -(ps τ₀ * es' / (ηs (u τ₀) * (ηs (u τ₀) - 1))) * u' := by
    field_simp
    field_simp at h1
    linear_combination h1
  refine ⟨h1, h2, fun hp he hu' => ?_⟩
  rw [h2]
  have : 0 < ps τ₀ * es' / (ηs (u τ₀) * (ηs (u τ₀) - 1)) := by
    apply div_pos (mul_pos hp he)
    apply mul_pos <;> linarith
  nlinarith

/-- Feenstra, p. 233: with a constant elasticity of import demand (`η*' = 0`), (7.30) gives
`dp*/dτ = 0`: no terms-of-trade gain. -/
theorem bertrand_constElasticity_noTermsOfTrade {ηs ps u : ℝ → ℝ} {τ₀ ps' u' cs : ℝ}
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, ps τ * (1 - 1 / ηs (u τ)) = cs)
    (hps : HasDerivAt ps ps' τ₀) (hu : HasDerivAt u u' τ₀) (hηs : HasDerivAt ηs 0 (u τ₀))
    (hs1 : 1 < ηs (u τ₀)) : ps' = 0 := by
  have := (equation_7_30 hfoc hps hu hηs hs1).2.1
  simpa using this

/-- Feenstra, welfare under Bertrand duopoly, p. 232: `W[p, q, L + τ p* x + q y - C(y)]` with
quasi-linear form `V(p, q) + L + τ p* x + q y - C(y)` (`V` is consumer surplus), import price
`p = (1 + τ) p*(τ)`, domestic price `q(τ)`, imports `x(τ)` and home output `y(τ)`. -/
def bertrandWelfare (V : ℝ → ℝ → ℝ) (C ps qp xp yp : ℝ → ℝ) (L τ : ℝ) : ℝ :=
  V ((1 + τ) * ps τ) (qp τ) + (L + τ * ps τ * xp τ + (qp τ * yp τ - C (yp τ)))

/-- Feenstra, (7.31), p. 232: with `∂V/∂p = -x`, `∂V/∂q = -y`,
`dW/dτ = τ p* dx/dτ - x dp*/dτ + [q - C'(y)] dy/dτ`. -/
theorem equation_7_31 {V : ℝ → ℝ → ℝ} {C ps qp xp yp : ℝ → ℝ} {L τ ps' q' x' y' c' : ℝ}
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-xp τ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-yp τ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 + τ) * ps τ, qp τ))
    (hps : HasDerivAt ps ps' τ) (hq : HasDerivAt qp q' τ) (hx : HasDerivAt xp x' τ)
    (hy : HasDerivAt yp y' τ) (hC : HasDerivAt C c' (yp τ)) :
    HasDerivAt (bertrandWelfare V C ps qp xp yp L)
      (τ * ps τ * x' - xp τ * ps' + (qp τ - c') * y') τ := by
  have hpp : HasDerivAt (fun s => (1 + s) * ps s) (1 * ps τ + (1 + τ) * ps') τ :=
    ((hasDerivAt_id' τ).const_add 1).fun_mul hps
  have hg := hV.comp_hasDerivAt (x := τ) (f := fun s => ((1 + s) * ps s, qp s)) (hpp.prodMk hq)
  have h := hg.fun_add ((((hasDerivAt_const τ L).fun_add
    (((hasDerivAt_id' τ).fun_mul hps).fun_mul hx)).fun_add
    ((hq.fun_mul hy).fun_sub (hC.comp τ hy))))
  unfold bertrandWelfare
  refine h.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Feenstra, p. 232: at free trade the first term of (7.31) vanishes; with positive imports, a
terms-of-trade gain (`dp*/dτ < 0`, `bertrand_tariff_termsOfTrade`), a price–cost margin
`q ≥ C'(y)` and non-falling home output, a small tariff raises welfare. -/
theorem bertrand_small_tariff_gain {V : ℝ → ℝ → ℝ} {C ps qp xp yp : ℝ → ℝ}
    {L ps' q' x' y' c' : ℝ}
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-xp 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-yp 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 + 0) * ps 0, qp 0))
    (hps : HasDerivAt ps ps' 0) (hq : HasDerivAt qp q' 0) (hx : HasDerivAt xp x' 0)
    (hy : HasDerivAt yp y' 0) (hC : HasDerivAt C c' (yp 0)) (hx0 : 0 < xp 0) (hps' : ps' < 0)
    (hmargin : c' ≤ qp 0) (hy' : 0 ≤ y') :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
      bertrandWelfare V C ps qp xp yp L 0 < bertrandWelfare V C ps qp xp yp L τ := by
  refine tariff_small_gain_of_deriv_pos (equation_7_31 hV hps hq hx hy hC) ?_
  have h1 : 0 < -(xp 0 * ps') := by nlinarith
  have h2 : 0 ≤ (qp 0 - c') * y' := mul_nonneg (by linarith) hy'
  nlinarith

/-- Feenstra, pp. 229–232, an instance of `bertrand_tariff_termsOfTrade`: with elasticities
`η*(u) = 1 + u` and `η(v) = 1 + v` (generated, for example, by the unit-income demands
`d* = I e^{-p/q}/p`, `d = I e^{-q/p}/q`) and marginal costs `c* = c = 1`, the Bertrand
equilibrium path is `q(τ) = 1 + √(1 + τ)`, `p(τ) = √(1 + τ)(1 + √(1 + τ))`; at free trade the
pass-through is `3/4 < 1` and `dp*/dτ = -1/2 < 0`. -/
theorem bertrand_tariff_example :
    (∀ᶠ τ in 𝓝 (0 : ℝ), √(1 + τ) * (1 + √(1 + τ)) *
        (1 - 1 / (1 + √(1 + τ) * (1 + √(1 + τ)) / (1 + √(1 + τ)))) = (1 + τ) * 1) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), (1 + √(1 + τ)) *
        (1 - 1 / (1 + (1 + √(1 + τ)) / (√(1 + τ) * (1 + √(1 + τ))))) = 1) ∧
      HasDerivAt (fun τ => √(1 + τ) * (1 + √(1 + τ))) (3 / 2) 0 ∧
      HasDerivAt (fun τ => 1 + √(1 + τ)) (1 / 2) 0 ∧
      (3 / 2 : ℝ) * (1 + 0) / (√(1 + 0) * (1 + √(1 + 0))) < 1 ∧
      HasDerivAt (fun τ => √(1 + τ) * (1 + √(1 + τ)) / (1 + τ))
        ((3 / 2 * (1 + 0) - √(1 + 0) * (1 + √(1 + 0)) * 1) / (1 + 0) ^ 2) 0 ∧
      (3 / 2 * (1 + 0) - √(1 + 0) * (1 + √(1 + 0)) * 1) / (1 + 0) ^ 2 < (0 : ℝ) := by
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), -1 < τ := lt_mem_nhds (by norm_num)
  have hfa : ∀ᶠ τ in 𝓝 (0 : ℝ), √(1 + τ) * (1 + √(1 + τ)) *
      (1 - 1 / (1 + √(1 + τ) * (1 + √(1 + τ)) / (1 + √(1 + τ)))) = (1 + τ) * 1 := by
    filter_upwards [hev] with τ hτ
    have hs : 0 < √(1 + τ) := Real.sqrt_pos.2 (by linarith)
    have hsq : √(1 + τ) ^ 2 = 1 + τ := Real.sq_sqrt (by linarith)
    field_simp
    linear_combination hsq
  have hfb : ∀ᶠ τ in 𝓝 (0 : ℝ), (1 + √(1 + τ)) *
      (1 - 1 / (1 + (1 + √(1 + τ)) / (√(1 + τ) * (1 + √(1 + τ))))) = 1 := by
    filter_upwards [hev] with τ hτ
    have hs : 0 < √(1 + τ) := Real.sqrt_pos.2 (by linarith)
    field_simp
    ring
  have hs : HasDerivAt (fun τ : ℝ => √(1 + τ)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_sqrt (show (1 + 0 : ℝ) ≠ 0 by norm_num)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add 1)
    exact h.congr_deriv (by simp)
  have hq : HasDerivAt (fun τ : ℝ => 1 + √(1 + τ)) (1 / 2) 0 := hs.const_add 1
  have hp : HasDerivAt (fun τ : ℝ => √(1 + τ) * (1 + √(1 + τ))) (3 / 2) 0 := by
    exact (hs.fun_mul hq).congr_deriv (by norm_num)
  have h1 : (1 : ℝ) < 1 + √(1 + 0) * (1 + √(1 + 0)) / (1 + √(1 + 0)) := by simp
  have h2 : (1 : ℝ) < 1 + (1 + √(1 + 0)) / (√(1 + 0) * (1 + √(1 + 0))) := by simp
  obtain ⟨⟨-, hpt⟩, -, -, -, -, hps, hps'⟩ := bertrand_tariff_termsOfTrade (ηs := fun u => 1 + u)
    (ηh := fun v => 1 + v) (cs := 1) hfa hfb hp hq
    ((hasDerivAt_id' _).const_add 1) ((hasDerivAt_id' _).const_add 1) (by simp) (by simp) h1 h2
    one_pos one_pos one_pos
  exact ⟨hfa, hfb, hp, hq, hpt, hps, hps'⟩

/-- Feenstra, fn 9 and p. 232 (Problem 7.7(b)): with `d_q q/d = -η` and `d_p p/d = η - 1`
(Problem 7.7(a)), along the home reaction curve `q = r(p)` home output `y = d(r(p), p)` rises
with `p` iff the reaction-curve elasticity `e = r' p/q` is below `(η - 1)/η`. -/
theorem bertrand_footnote_9 {yq yp r' p q y η : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : 0 < y)
    (hη0 : 0 < η) (hyq : yq * q / y = -η) (hyp : yp * p / y = η - 1) :
    0 < yq * r' + yp ↔ r' * p / q < (η - 1) / η := by
  have hyq' : yq = -η * y / q := by
    field_simp
    field_simp at hyq
    linarith
  have hyp' : yp = (η - 1) * y / p := by
    field_simp at hyp ⊢
    linarith
  rw [hyq', hyp', lt_div_iff₀ hη0]
  have hkey : -η * y / q * r' + (η - 1) * y / p = y / p * ((η - 1) - r' * p / q * η) := by
    field_simp
    ring
  rw [hkey]
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 (by positivity)
    nlinarith [div_pos hy hp]
  · intro h
    apply mul_pos (by positivity)
    linarith

/-- Feenstra, Problem 7.7(b), p. 252: along a differentiable home reaction curve `q = r(p)`
solving (7.28b) with constant marginal cost, with `η(q/p) > 1`, `η' > 0`, demand
`y = d(q, p)` with partial derivatives `d_q`, `d_p`, `η = -d_q q/d` and `d_p p/d = η - 1`
(Problem 7.7(a)): `dy/dp = d_q r' + d_p`, positive iff `e < (η - 1)/η` (fn 9), iff
`(q/p) η'/η < (η - 1)²`. -/
theorem problem_7_7_b {ηh r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {p₀ r' eh' c yq yp : ℝ}
    (hfoc : ∀ᶠ p in 𝓝 p₀, r p * (1 - 1 / ηh (r p / p)) = c)
    (hr : HasDerivAt r r' p₀) (hηh : HasDerivAt ηh eh' (r p₀ / p₀))
    (hr0 : 0 < r p₀) (hp0 : 0 < p₀) (hh1 : 1 < ηh (r p₀ / p₀)) (heh : 0 < eh')
    (hY : HasFDerivAt (fun w : ℝ × ℝ => Y w.1 w.2)
      (yq • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) (r p₀, p₀))
    (hY0 : 0 < Y (r p₀) p₀) (hη : -(yq * r p₀) / Y (r p₀) p₀ = ηh (r p₀ / p₀))
    (hinc : yp * p₀ / Y (r p₀) p₀ = ηh (r p₀ / p₀) - 1) :
    HasDerivAt (fun p => Y (r p) p) (yq * r' + yp) p₀ ∧
      (0 < yq * r' + yp ↔ r' * p₀ / r p₀ < (ηh (r p₀ / p₀) - 1) / ηh (r p₀ / p₀)) ∧
      (0 < yq * r' + yp ↔ r p₀ / p₀ * eh' / ηh (r p₀ / p₀) < (ηh (r p₀ / p₀) - 1) ^ 2) := by
  have hd : HasDerivAt (fun p => Y (r p) p) (yq * r' + yp) p₀ := by
    have h := hY.comp_hasDerivAt (x := p₀) (f := fun p => (r p, p)) (hr.prodMk (hasDerivAt_id' p₀))
    exact h.congr_deriv (by simp)
  have hη0 : 0 < ηh (r p₀ / p₀) := by linarith
  have hyq : yq * r p₀ / Y (r p₀) p₀ = -ηh (r p₀ / p₀) := by
    rw [← hη, neg_div, neg_neg]
  have h9 := bertrand_footnote_9 (r' := r') hp0 hr0 hY0 hη0 hyq hinc
  refine ⟨hd, h9, ?_⟩
  rw [h9, (problem_7_6_a_home hfoc hr hηh hr0 hp0 hh1 heh).1]
  set η := ηh (r p₀ / p₀)
  set X := r p₀ / p₀ * eh'
  have hX : 0 < X := by positivity
  have hη1 : 0 < η - 1 := by linarith
  have he : X / η ^ 2 / ((1 - 1 / η) + X / η ^ 2) = X / (η * (η - 1) + X) := by
    field_simp
  have hden : 0 < η * (η - 1) + X := by positivity
  rw [he, div_lt_div_iff₀ hden hη0, div_lt_iff₀ hη0]
  constructor <;> intro h <;> nlinarith

/-- Feenstra, Problem 7.8, p. 252: under the hypotheses of `problem_7_6_c`, with import demand
`d*(p, q)` (expenditure fixed) homogeneous of degree `-1` in prices (unit income elasticity),
`η* = -d*_p p/d*` and constant marginal cost `c*`, foreign profits
`π* = p d*/(1 + τ) - c* d*` fall along the equilibrium path: by the envelope theorem
`dπ*/dτ = [p d*/(1 + τ)²] (A* (dq/dτ)(1 + τ)/q - 1) < 0`. -/
theorem problem_7_8 {ηs ηh pp qp : ℝ → ℝ} {Xs : ℝ → ℝ → ℝ} {τ₀ p' q' es' eh' cs c xp xq : ℝ}
    (hfa : ∀ᶠ τ in 𝓝 τ₀, pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs)
    (hfb : ∀ᶠ τ in 𝓝 τ₀, qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hp : HasDerivAt pp p' τ₀) (hq : HasDerivAt qp q' τ₀)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hp0 : 0 < pp τ₀) (hq0 : 0 < qp τ₀) (hs1 : 1 < ηs (pp τ₀ / qp τ₀))
    (hh1 : 1 < ηh (qp τ₀ / pp τ₀)) (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hX : HasFDerivAt (fun w : ℝ × ℝ => Xs w.1 w.2)
      (xp • ContinuousLinearMap.fst ℝ ℝ ℝ + xq • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp τ₀, qp τ₀))
    (hXhom : ∀ μ : ℝ, 0 < μ → ∀ a b, Xs (μ * a) (μ * b) = μ⁻¹ * Xs a b)
    (hX0 : 0 < Xs (pp τ₀) (qp τ₀))
    (hη : ηs (pp τ₀ / qp τ₀) = -(xp * pp τ₀) / Xs (pp τ₀) (qp τ₀)) :
    ∃ d, HasDerivAt (fun τ => bertrandForeignProfit Xs (fun x => cs * x) τ (pp τ) (qp τ)) d τ₀ ∧
      d < 0 := by
  obtain ⟨hP, hQ, hAs, hBs, hAh, hBh, hτ⟩ := problem_7_6_c hfa hfb hp hq hηs hηh hp0 hq0 hs1 hh1
    hes heh hcs rfl rfl rfl rfl
  set η := ηs (pp τ₀ / qp τ₀)
  set As := 1 - 1 / η with hAsdef
  set Bs := pp τ₀ / qp τ₀ * es' / η ^ 2
  set Ah := 1 - 1 / ηh (qp τ₀ / pp τ₀)
  set Bh := qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2
  set X := Xs (pp τ₀) (qp τ₀)
  -- the derivative of imports along the path
  have hXp : HasDerivAt (fun τ => Xs (pp τ) (qp τ)) (xp * p' + xq * q') τ₀ := by
    have h := hX.comp_hasDerivAt (x := τ₀) (f := fun τ => (pp τ, qp τ)) (hp.prodMk hq)
    exact h.congr_deriv (by simp)
  have hD := ((hp.fun_mul hXp).div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne').fun_sub
    (hXp.const_mul cs)
  refine ⟨_, hD, ?_⟩
  -- Euler's relation for `d*` (degree `-1`) and the elasticity
  have hhom : ∀ μ : ℝ, 0 < μ → ∀ w : ℝ × ℝ,
      (fun w : ℝ × ℝ => Xs w.1 w.2) (μ • w) = μ ^ (-1 : ℝ) * (fun w : ℝ × ℝ => Xs w.1 w.2) w := by
    intro μ hμ w
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.rpow_neg_one]
    exact hXhom μ hμ w.1 w.2
  have he := bertrand_euler hhom hX
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at he
  have hη0 : 0 < η := by linarith
  have hxp : xp = -(η * X) / pp τ₀ := by
    rw [hη]
    field_simp
  have hxq : xq = (η - 1) * X / qp τ₀ := by
    rw [hxp] at he
    field_simp
    field_simp at he
    linear_combination he
  have hcsv : cs = pp τ₀ * As / (1 + τ₀) := by
    rw [hfa.self_of_nhds]
    field_simp
  have hp' : p' = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) * pp τ₀ / (1 + τ₀) := by
    rw [← hP]
    field_simp
  have hq' : q' = As * Bh / (As * Ah + As * Bh + Bs * Ah) * qp τ₀ / (1 + τ₀) := by
    rw [← hQ]
    field_simp
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  have hkey : ((p' * X + pp τ₀ * (xp * p' + xq * q')) * (1 + τ₀) - pp τ₀ * X * 1) /
        (1 + τ₀) ^ 2 - cs * (xp * p' + xq * q') =
      pp τ₀ * X / (1 + τ₀) ^ 2 * (As * (As * Bh / (As * Ah + As * Bh + Bs * Ah)) - 1) := by
    rw [hcsv, hxp, hxq, hp', hq', hAsdef]
    field_simp
    ring
  rw [hkey]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hAs1 : As < 1 := by
    rw [hAsdef, sub_lt_self_iff]
    positivity
  rw [sub_neg, ← mul_div_assoc, div_lt_one hΔ]
  nlinarith [mul_pos hAs hAh, mul_pos hBs hAh, mul_pos (mul_pos hAs hBh) (sub_pos.2 hAs1)]

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Tariffs on Japanese trucks and motorcycles: the pricing equation (Feenstra, Ch. 7, pp. 235–237)

The foreign exporter's first-order condition (7.32) is `p(1 - 1/η*(p, q, I)) = (1 + τ) e c*`,
with `η*` homogeneous of degree zero in `(p, q, I)`. Only the formal content is proved here;
the regressions of Table 7.2 are not formalised.

* `trucksPricingFOC`, `equation_7_32` ((7.28a) with marginal cost `e c*` in home currency).
* `equation_7_33`: the solution `p = φ[(1 + τ) e c*, q, I]` is homogeneous of degree one in its
  arguments; `equation_7_33_product`: `τ`, `e`, `c*` enter only through `(1 + τ) e c*`;
  `trucks_price_income_free`: if `η*` does not depend on `I`, neither does `φ`;
  `trucks_constElasticity_example`: an instance (constant elasticity `σ > 1`).
* `trucksPriceFn` (the log-linear specification of `φ`), `trucks_log_priceFn`;
  `trucksLogPrice` (the right side of (7.34)), `equation_7_34`: with the expected exchange rate a
  weighted geometric average of lagged spot rates (weights summing to one), the log-linear
  `φ` is (7.34) with `β_i = b w_i` and `β = b`.
* `equation_7_35a`: `Σ β_i = β` (symmetric pass-through); `equation_7_35b`: `φ` is
  homogeneous of degree one iff `b + Σ γ_j + δ = 1`; `trucks_income_free_delta_zero`: if `φ`
  does not depend on income then `δ = 0`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, the pricing condition (7.32), p. 236: the import price `p` satisfies
`p(1 - 1/η*(p, q, I)) = k`, where `k = (1 + τ) e c*`. -/
def trucksPricingFOC (ηs : ℝ → ℝ → ℝ → ℝ) (k p q I : ℝ) : Prop := p * (1 - 1 / ηs p q I) = k

/-- Feenstra, (7.32), p. 236: (7.28a) with marginal cost `e c*` (foreign cost `c*` converted at
the expected exchange rate `e`) is the pricing condition at `k = (1 + τ) e c*`. -/
theorem equation_7_32 (ηs : ℝ → ℝ → ℝ → ℝ) (τ e cs p q I : ℝ) :
    p * (1 - 1 / ηs p q I) = (1 + τ) * (e * cs) ↔ trucksPricingFOC ηs ((1 + τ) * e * cs) p q I := by
  rw [trucksPricingFOC, mul_assoc]

/-- Feenstra, (7.33), p. 236: if `η*` is homogeneous of degree zero in `(p, q, I)` and
`φ(k, q, I)` is the unique solution of the pricing condition, then `φ` is homogeneous of degree
one: `φ(λk, λq, λI) = λ φ(k, q, I)` for `λ > 0`. -/
theorem equation_7_33 {ηs φ : ℝ → ℝ → ℝ → ℝ}
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ p q I, ηs (μ * p) (μ * q) (μ * I) = ηs p q I)
    (hsol : ∀ k q I, trucksPricingFOC ηs k (φ k q I) q I)
    (huniq : ∀ k q I p, trucksPricingFOC ηs k p q I → p = φ k q I) :
    ∀ μ : ℝ, 0 < μ → ∀ k q I, φ (μ * k) (μ * q) (μ * I) = μ * φ k q I := by
  intro μ hμ k q I
  refine (huniq (μ * k) (μ * q) (μ * I) (μ * φ k q I) ?_).symm
  have h := hsol k q I
  unfold trucksPricingFOC at h ⊢
  rw [hhom μ hμ, mul_assoc, h]

/-- Feenstra, p. 236: the tariff, the exchange rate and foreign marginal cost enter the pricing
equation only through their product `(1 + τ) e c*`. -/
theorem equation_7_33_product (φ : ℝ → ℝ → ℝ → ℝ) {τ e cs τ' e' cs' : ℝ} (q I : ℝ)
    (h : (1 + τ) * e * cs = (1 + τ') * e' * cs') :
    φ ((1 + τ) * e * cs) q I = φ ((1 + τ') * e' * cs') q I := by
  rw [h]

/-- Feenstra, p. 237: if the import-demand elasticity does not depend on income (unit income
elasticity), neither does the solution `φ` of the pricing condition. -/
theorem trucks_price_income_free {ηs φ : ℝ → ℝ → ℝ → ℝ}
    (hinc : ∀ p q I I', ηs p q I = ηs p q I')
    (hsol : ∀ k q I, trucksPricingFOC ηs k (φ k q I) q I)
    (huniq : ∀ k q I p, trucksPricingFOC ηs k p q I → p = φ k q I) (k q I I' : ℝ) :
    φ k q I = φ k q I' := by
  apply huniq
  have h := hsol k q I
  unfold trucksPricingFOC at h ⊢
  rw [← hinc]
  exact h

/-- An instance of the hypotheses of `equation_7_33`: with a constant elasticity `σ > 1`, the
pricing condition has the unique solution `φ(k, q, I) = σ k/(σ - 1)`. -/
theorem trucks_constElasticity_example {σ : ℝ} (hσ : 1 < σ) :
    (∀ μ : ℝ, 0 < μ → ∀ p q I : ℝ,
      (fun _ _ _ => σ : ℝ → ℝ → ℝ → ℝ) (μ * p) (μ * q) (μ * I) =
        (fun _ _ _ => σ : ℝ → ℝ → ℝ → ℝ) p q I) ∧
      (∀ k q I : ℝ, trucksPricingFOC (fun _ _ _ => σ) k (σ * k / (σ - 1)) q I) ∧
      ∀ k q I p : ℝ, trucksPricingFOC (fun _ _ _ => σ) k p q I → p = σ * k / (σ - 1) := by
  have hσ0 : σ ≠ 0 := by positivity
  have hσ1 : σ - 1 ≠ 0 := by linarith
  refine ⟨fun _ _ _ _ _ => rfl, fun k q I => ?_, fun k q I p h => ?_⟩
  · unfold trucksPricingFOC
    field_simp
  · unfold trucksPricingFOC at h
    rw [← h]
    field_simp

/-- Feenstra, the log-linear specification of `φ` behind (7.34), p. 236:
`φ(k, q, I) = e^a k^b ∏_j q_j^{γ_j} I^δ`. -/
noncomputable def trucksPriceFn (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ) (k : ℝ) (q : Fin M → ℝ)
    (I : ℝ) : ℝ :=
  Real.exp a * k ^ b * (∏ j, q j ^ γ j) * I ^ δ

/-- Feenstra, p. 236: for positive arguments,
`ln φ = a + b ln k + Σ_j γ_j ln q_j + δ ln I`. -/
theorem trucks_log_priceFn (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ) {k I : ℝ} {q : Fin M → ℝ}
    (hk : 0 < k) (hq : ∀ j, 0 < q j) (hI : 0 < I) :
    Real.log (trucksPriceFn a b δ γ k q I) =
      a + b * Real.log k + ∑ j, γ j * Real.log (q j) + δ * Real.log I := by
  have hprod : 0 < ∏ j, q j ^ γ j := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hq j) _
  unfold trucksPriceFn
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hI _).ne',
    Real.log_mul (by positivity) hprod.ne', Real.log_mul (by positivity)
      (Real.rpow_pos_of_pos hk _).ne', Real.log_exp, Real.log_rpow hk, Real.log_rpow hI,
    Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hq j) _).ne')]
  simp only [Real.log_rpow (hq _)]

/-- Feenstra, the right side of (7.34), p. 236, without the time trend: with `lncs = ln c*_t`,
`lns i = ln s_{t-i}`, `lnτ = ln(1 + τ_t)`, `lnq j = ln q_{jt}`, `lnI = ln I_t`,
`α + Σ_i β_i ln(c* s_{t-i}) + β ln(1 + τ) + Σ_j γ_j ln q_j + δ ln I`. -/
def trucksLogPrice (α : ℝ) {L M : ℕ} (β : Fin (L + 1) → ℝ) (βτ : ℝ) (γ : Fin M → ℝ) (δ : ℝ)
    (lncs : ℝ) (lns : Fin (L + 1) → ℝ) (lnτ : ℝ) (lnq : Fin M → ℝ) (lnI : ℝ) : ℝ :=
  α + ∑ i, β i * (lncs + lns i) + βτ * lnτ + ∑ j, γ j * lnq j + δ * lnI

/-- Feenstra, (7.34), p. 236: if `ln p = a + b ln k + Σ γ_j ln q_j + δ ln I` with
`k = (1 + τ) e c*` and the expected exchange rate a weighted geometric average of lagged spot
rates, `ln e = Σ_i w_i ln s_{t-i}` with `Σ_i w_i = 1`, then `ln p` is the regression (7.34)
with coefficients `β_i = b w_i` and `β = b`. -/
theorem equation_7_34 (a b δ : ℝ) {L M : ℕ} (w : Fin (L + 1) → ℝ) (hw : ∑ i, w i = 1)
    (γ : Fin M → ℝ) (lncs lnτ lnI : ℝ) (lns : Fin (L + 1) → ℝ) (lnq : Fin M → ℝ) :
    a + b * (lnτ + ∑ i, w i * lns i + lncs) + ∑ j, γ j * lnq j + δ * lnI =
      trucksLogPrice a (fun i => b * w i) b γ δ lncs lns lnτ lnq lnI := by
  unfold trucksLogPrice
  have hs : ∑ i, b * w i * (lncs + lns i) = b * lncs + b * ∑ i, w i * lns i := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw]
    simp only [mul_assoc, mul_one]
    rw [Finset.mul_sum]
  rw [hs]
  ring

/-- Feenstra, (7.35a), p. 237: in the specification of `equation_7_34` the exchange-rate
coefficients sum to the tariff coefficient, `Σ_i β_i = β` (symmetric pass-through of the
exchange rate and the tariff). -/
theorem equation_7_35a {L : ℕ} (b : ℝ) (w : Fin (L + 1) → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i, b * w i = b := by
  rw [← Finset.mul_sum, hw, mul_one]

/-- Feenstra, (7.35b), p. 237: the log-linear `φ` is homogeneous of degree one in `(k, q, I)`
(on positive arguments) if and only if `b + Σ_j γ_j + δ = 1`; with `b = Σ_i β_i` (7.35a) this
is `Σ_i β_i + Σ_j γ_j + δ = 1`. -/
theorem equation_7_35b (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ) :
    (∀ μ : ℝ, 0 < μ → ∀ k : ℝ, 0 < k → ∀ q : Fin M → ℝ, (∀ j, 0 < q j) → ∀ I : ℝ, 0 < I →
      trucksPriceFn a b δ γ (μ * k) (fun j => μ * q j) (μ * I) =
        μ * trucksPriceFn a b δ γ k q I) ↔ b + ∑ j, γ j + δ = 1 := by
  have hscale : ∀ μ : ℝ, 0 < μ → ∀ k : ℝ, 0 < k → ∀ q : Fin M → ℝ, (∀ j, 0 < q j) →
      ∀ I : ℝ, 0 < I → trucksPriceFn a b δ γ (μ * k) (fun j => μ * q j) (μ * I) =
        μ ^ (b + ∑ j, γ j + δ) * trucksPriceFn a b δ γ k q I := by
    intro μ hμ k hk q hq I hI
    unfold trucksPriceFn
    rw [Real.mul_rpow hμ.le hk.le, Real.mul_rpow hμ.le hI.le, Real.rpow_add hμ, Real.rpow_add hμ,
      Real.rpow_sum_of_pos hμ]
    simp only [Real.mul_rpow hμ.le (hq _).le, Finset.prod_mul_distrib]
    ring
  constructor
  · intro h
    have h1 := h (Real.exp 1) (Real.exp_pos 1) 1 one_pos (fun _ => 1) (fun _ => one_pos) 1 one_pos
    rw [hscale _ (Real.exp_pos 1) 1 one_pos _ (fun _ => one_pos) 1 one_pos] at h1
    have hf : 0 < trucksPriceFn a b δ γ 1 (fun _ => 1) 1 := by
      unfold trucksPriceFn
      simp [Real.exp_pos]
    have h2 := mul_right_cancel₀ hf.ne' h1
    rw [Real.exp_one_rpow] at h2
    exact Real.exp_injective h2
  · intro h μ hμ k hk q hq I hI
    rw [hscale μ hμ k hk q hq I hI, h, Real.rpow_one]

/-- Feenstra, p. 237: if the price `φ` does not depend on income (unit income elasticity), the
income coefficient is `δ = 0`. -/
theorem trucks_income_free_delta_zero (a b δ : ℝ) {M : ℕ} (γ : Fin M → ℝ)
    (h : ∀ I : ℝ, 0 < I →
      trucksPriceFn a b δ γ 1 (fun _ => 1) I = trucksPriceFn a b δ γ 1 (fun _ => 1) 1) :
    δ = 0 := by
  have h1 := h (Real.exp 1) (Real.exp_pos 1)
  unfold trucksPriceFn at h1
  simp only [Real.one_rpow, Finset.prod_const_one, mul_one, Real.exp_one_rpow] at h1
  have h2 : Real.exp a * (Real.exp δ - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (Real.exp_pos a).ne'
  · simpa using (sub_eq_zero.1 h3)

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Reciprocal dumping (Feenstra, Ch. 7, pp. 241–246)

`N` home and `N*` foreign Cournot firms with common marginal cost `c` sell a homogeneous good
in both markets; exports bear iceberg costs `T > 1` (marginal delivered cost `cT`). Home sales
of a home firm are `y`, its exports `y*`; a foreign firm sells `x` in the home market and `x*`
at home; `z`, `z*` are total sales and `p(z)`, `p*(z*)` the prices.

* `reciprocalDumpingProfit` (7.36); `equation_7_37a`, `equation_7_37b` (first-order
  conditions); `reciprocalDumpingElasticity` `η = -p/(z p')`; `equation_7_38` (and the same
  identity for (7.39)): `p + y p' = c ⇔ p(1 - (y/z)/η) = c`;
  `equation_7_38_printed_false`: with the printed elasticity `η = z/(p'(z) p)` the identity
  fails; `reciprocalDumping_share`: shares `y/z = η(1 - c/p)`.
* `equation_7_40`, `equation_7_40_prime` (matrix form), `equation_7_41` (and
  `equation_7_41_matrix`, the 2 × 2 inverse); `reciprocalDumping_local_gt_import`,
  `reciprocalDumping_D_pos` (`D > 0`); `equation_7_42a`, `equation_7_42b`.
* `reciprocalDumping_weinstein`: **Theorem (Weinstein 1992; Feenstra, Markusen and Rose
  1998)**, with the instance `reciprocalDumping_example`; `reciprocalDumping_equal_prices`
  (Brander–Krugman, equal c.i.f. prices); `reciprocalDumping_unilateral`.
* `reciprocalDumping_footnote_19`; `reciprocalDumping_freeEntry_welfare` (with free entry,
  welfare `W(p, L)` rises iff the price falls).
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, (7.36), p. 242: a home firm selling `y` at home and `y*` abroad, when the other
firms sell `Z` at home and `Zs` abroad, earns
`π = [p(y + Z) - c] y + [p*(y* + Zs) - cT] y* - α`. -/
def reciprocalDumpingProfit (P Ps : ℝ → ℝ) (c T α Z Zs y ys : ℝ) : ℝ :=
  (P (y + Z) - c) * y + (Ps (ys + Zs) - c * T) * ys - α

/-- Feenstra, (7.37a), p. 242: `π_y = p(z) + y p'(z) - c`. -/
theorem equation_7_37a {P Ps : ℝ → ℝ} {c T α Z Zs y ys p' : ℝ} (hP : HasDerivAt P p' (y + Z)) :
    HasDerivAt (fun y => reciprocalDumpingProfit P Ps c T α Z Zs y ys) (P (y + Z) + y * p' - c)
      y := by
  have hPy : HasDerivAt (fun y => P (y + Z)) p' y := by
    have := hP.comp y ((hasDerivAt_id' y).add_const Z)
    rwa [mul_one] at this
  have h := ((hPy.sub_const c).fun_mul (hasDerivAt_id' y)).add_const
    ((Ps (ys + Zs) - c * T) * ys) |>.sub_const α
  unfold reciprocalDumpingProfit
  refine h.congr_deriv ?_
  ring

/-- Feenstra, (7.37b), p. 242: `π_{y*} = p*(z*) + y* p*'(z*) - cT`. -/
theorem equation_7_37b {P Ps : ℝ → ℝ} {c T α Z Zs y ys ps' : ℝ}
    (hPs : HasDerivAt Ps ps' (ys + Zs)) :
    HasDerivAt (fun ys => reciprocalDumpingProfit P Ps c T α Z Zs y ys)
      (Ps (ys + Zs) + ys * ps' - c * T) ys := by
  have hPy : HasDerivAt (fun ys => Ps (ys + Zs)) ps' ys := by
    have := hPs.comp ys ((hasDerivAt_id' ys).add_const Zs)
    rwa [mul_one] at this
  have h := (((hPy.sub_const (c * T)).fun_mul (hasDerivAt_id' ys)).const_add
    ((P (y + Z) - c) * y)).sub_const α
  unfold reciprocalDumpingProfit
  refine h.congr_deriv ?_
  ring

/-- Feenstra, the demand elasticity below (7.38), p. 243, corrected: `η = -p/(z p'(z))`. -/
noncomputable def reciprocalDumpingElasticity (p z p' : ℝ) : ℝ := -p / (z * p')

/-- Feenstra, (7.38), p. 243 (and (7.39), the same identity for the foreign firms' sales `x`,
`x*`): with `η = -p/(z p')`, `p ≠ 0`, `z ≠ 0`, the condition `p + y p' = k` is
`p(1 - (y/z)/η) = k`. -/
theorem equation_7_38 {p z p' y k : ℝ} (hp : p ≠ 0) (hz : z ≠ 0) :
    p + y * p' = k ↔ p * (1 - (y / z) / reciprocalDumpingElasticity p z p') = k := by
  unfold reciprocalDumpingElasticity
  have h : p * (1 - (y / z) / (-p / (z * p'))) = p + y * p' := by
    rcases eq_or_ne p' 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  rw [h]

/-- Feenstra, p. 243: with the elasticity as printed, `η = z/(p'(z) p)`, the identity of
`equation_7_38` fails: for `p = 1`, `p' = -1`, `y = 1/2`, `z = 1`, `p + y p' = 1/2` but
`p(1 - (y/z)/η) = 3/2`. -/
theorem equation_7_38_printed_false :
    ¬ ∀ p z p' y k : ℝ, p ≠ 0 → z ≠ 0 →
      (p + y * p' = k ↔ p * (1 - (y / z) / (z / (p' * p))) = k) := by
  intro h
  have := (h 1 1 (-1) (1 / 2) (1 / 2) one_ne_zero one_ne_zero).1 (by norm_num)
  norm_num at this

/-- Feenstra, (7.38)–(7.39), p. 243: a market share solving `p(1 - s/η) = k` is
`s = η(1 - k/p)` (`p ≠ 0`, `η ≠ 0`). -/
theorem reciprocalDumping_share {p s η k : ℝ} (hp : p ≠ 0) (hη : η ≠ 0)
    (h : p * (1 - s / η) = k) : s = η * (1 - k / p) := by
  rw [← h]
  field_simp
  ring

/-- Feenstra, (7.40), p. 243: adding up sales in each market, `N y + N* x = z` and
`N y* + N* x* = z*` give `N(y/z) + N*(x/z) = 1` and `N(y*/z*) + N*(x*/z*) = 1`. -/
theorem equation_7_40 {N Ns y x z ys xs zs : ℝ} (hz : z ≠ 0) (hzs : zs ≠ 0)
    (h : N * y + Ns * x = z) (hs : N * ys + Ns * xs = zs) :
    N * (y / z) + Ns * (x / z) = 1 ∧ N * (ys / zs) + Ns * (xs / zs) = 1 := by
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- Feenstra, (7.40′), p. 243: the share system in matrix form,
`(N, N*) [[y/z, y*/z*], [x/z, x*/z*]] = (1, 1)`. -/
theorem equation_7_40_prime (N Ns a b c d : ℝ) :
    Matrix.vecMul ![N, Ns] !![a, b; c, d] = ![1, 1] ↔ N * a + Ns * c = 1 ∧ N * b + Ns * d = 1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact ⟨by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h0,
      by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1]

/-- Feenstra, (7.41), p. 243: if `D = (y/z)(x*/z*) - (y*/z*)(x/z) ≠ 0`, the share system
(7.40) is solved by `N = (x*/z* - x/z)/D` and `N* = (y/z - y*/z*)/D` (shares written
`a = y/z`, `b = y*/z*`, `c = x/z`, `d = x*/z*`). -/
theorem equation_7_41 {N Ns a b c d : ℝ} (h0 : N * a + Ns * c = 1) (h1 : N * b + Ns * d = 1)
    (hD : a * d - b * c ≠ 0) : N = (d - c) / (a * d - b * c) ∧ Ns = (a - b) / (a * d - b * c) := by
  constructor
  · rw [eq_div_iff hD]
    linear_combination d * h0 - c * h1
  · rw [eq_div_iff hD]
    linear_combination a * h1 - b * h0

/-- Feenstra, (7.41), p. 243, in matrix form: with `D ≠ 0`,
`(N, N*) = (1, 1) M⁻¹` and `M⁻¹ = D⁻¹ [[x*/z*, -y*/z*], [-x/z, y/z]]`. -/
theorem equation_7_41_matrix {N Ns a b c d : ℝ} (hD : a * d - b * c ≠ 0)
    (h : Matrix.vecMul ![N, Ns] !![a, b; c, d] = ![1, 1]) :
    (!![a, b; c, d])⁻¹ = (a * d - b * c)⁻¹ • !![d, -b; -c, a] ∧
      Matrix.vecMul ![1, 1] (!![a, b; c, d])⁻¹ = ![N, Ns] := by
  have hdet : (!![a, b; c, d]).det = a * d - b * c := Matrix.det_fin_two_of a b c d
  refine ⟨?_, ?_⟩
  · rw [Matrix.inv_def, hdet, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv']
  · have hu : IsUnit (!![a, b; c, d]).det := by
      rw [hdet]
      exact Ne.isUnit hD
    rw [← h, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]

/-- Feenstra, p. 243: from the first-order conditions (7.38)–(7.39), with equal marginal costs
`c > 0`, transport costs `T > 1`, `η > 0` and `p > 0`, local sales exceed imports:
`η(1 - c/p) > η(1 - cT/p)`. -/
theorem reciprocalDumping_local_gt_import {η c T p : ℝ} (hη : 0 < η) (hc : 0 < c) (hT : 1 < T)
    (hp : 0 < p) : η * (1 - c * T / p) < η * (1 - c / p) := by
  apply mul_lt_mul_of_pos_left _ hη
  have : c / p < c * T / p := div_lt_div_of_pos_right (by nlinarith) hp
  linarith

/-- Feenstra, p. 243: if local sales exceed imports in each market (`y/z > x/z ≥ 0` and
`x*/z* > y*/z* ≥ 0`), the determinant `D = (y/z)(x*/z*) - (y*/z*)(x/z)` is positive. -/
theorem reciprocalDumping_D_pos {a b c d : ℝ} (hac : c < a) (hc : 0 ≤ c) (hbd : b < d)
    (hb : 0 ≤ b) : 0 < a * d - b * c := by
  nlinarith [mul_le_mul_of_nonneg_right hbd.le hc,
    mul_lt_mul_of_pos_right hac (by linarith : 0 < d)]

/-- Feenstra, (7.42a), p. 244: with equal elasticities `η = η*` and the shares of
(7.38)–(7.39), `N = (η/D)(cT/p - c/p*)`, positive iff `p/T < p*` (when `D, η, c > 0`). -/
theorem equation_7_42a {η c T p ps D : ℝ} (hD : 0 < D) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (hp : 0 < p) (hps : 0 < ps) :
    (η * (1 - c / ps) - η * (1 - c * T / p)) / D = η / D * (c * T / p - c / ps) ∧
      (0 < η / D * (c * T / p - c / ps) ↔ p / T < ps) := by
  refine ⟨by ring, ?_⟩
  rw [mul_pos_iff_of_pos_left (div_pos hη hD), sub_pos, div_lt_div_iff₀ hps hp,
    div_lt_iff₀ hT]
  constructor <;> intro h <;> nlinarith

/-- Feenstra, (7.42b), p. 244: `N* = (η/D)(cT/p* - c/p)`, positive iff `p*/T < p`. -/
theorem equation_7_42b {η c T p ps D : ℝ} (hD : 0 < D) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (hp : 0 < p) (hps : 0 < ps) :
    (η * (1 - c / p) - η * (1 - c * T / ps)) / D = η / D * (c * T / ps - c / p) ∧
      (0 < η / D * (c * T / ps - c / p) ↔ ps / T < p) :=
  equation_7_42a hD hη hc hT hps hp

/-- Feenstra, **Theorem (Weinstein 1992; Feenstra, Markusen and Rose 1998)**, p. 244: with equal
demand elasticities `η = η* > 0` and equal marginal costs `c > 0` across countries, transport
costs `T > 1`, market shares given by the first-order conditions (7.38)–(7.39), firms in both
countries selling in both markets (`x/z, y*/z* ≥ 0`), and positive numbers of firms `N, N*`
solving (7.40), reciprocal dumping occurs: `p/T < p*` and `p*/T < p`. -/
theorem reciprocalDumping_weinstein {η c T p ps N Ns sy sx sxs sys : ℝ} (hη : 0 < η)
    (hc : 0 < c) (hT : 1 < T) (hp : 0 < p) (hps : 0 < ps)
    (hsy : sy = η * (1 - c / p)) (hsx : sx = η * (1 - c * T / p))
    (hsxs : sxs = η * (1 - c / ps)) (hsys : sys = η * (1 - c * T / ps))
    (hsx0 : 0 ≤ sx) (hsys0 : 0 ≤ sys) (h0 : N * sy + Ns * sx = 1) (h1 : N * sys + Ns * sxs = 1)
    (hN : 0 < N) (hNs : 0 < Ns) : p / T < ps ∧ ps / T < p := by
  have hD : 0 < sy * sxs - sys * sx := by
    apply reciprocalDumping_D_pos _ hsx0 _ hsys0
    · rw [hsx, hsy]; exact reciprocalDumping_local_gt_import hη hc hT hp
    · rw [hsys, hsxs]; exact reciprocalDumping_local_gt_import hη hc hT hps
  obtain ⟨hNv, hNsv⟩ := equation_7_41 h0 h1 hD.ne'
  have hT0 : 0 < T := by linarith
  constructor
  · rw [← (equation_7_42a hD hη hc hT0 hp hps).2, ← (equation_7_42a hD hη hc hT0 hp hps).1,
      ← hsxs, ← hsx, ← hNv]
    exact hN
  · rw [← (equation_7_42b hD hη hc hT0 hp hps).2, ← (equation_7_42b hD hη hc hT0 hp hps).1,
      ← hsy, ← hsys, ← hNsv]
    exact hNs

/-- An instance of `reciprocalDumping_weinstein`: `η = 3`, `c = 1`, `T = 6/5`, `p = 3/2`,
`p* = 7/5`; the shares are `y/z = 1`, `x/z = 3/5`, `x*/z* = 6/7`, `y*/z* = 3/7`, and (7.40) is
solved by `N = 3/7`, `N* = 20/21`. -/
theorem reciprocalDumping_example :
    (1 : ℝ) = 3 * (1 - 1 / (3 / 2)) ∧ (3 / 5 : ℝ) = 3 * (1 - 1 * (6 / 5) / (3 / 2)) ∧
      (6 / 7 : ℝ) = 3 * (1 - 1 / (7 / 5)) ∧ (3 / 7 : ℝ) = 3 * (1 - 1 * (6 / 5) / (7 / 5)) ∧
      (3 / 7 : ℝ) * 1 + 20 / 21 * (3 / 5) = 1 ∧ (3 / 7 : ℝ) * (3 / 7) + 20 / 21 * (6 / 7) = 1 ∧
      (3 / 2 : ℝ) / (6 / 5) < 7 / 5 ∧ (7 / 5 : ℝ) / (6 / 5) < 3 / 2 := by
  norm_num

/-- Feenstra, p. 242 (Brander and Krugman 1983): if c.i.f. prices are equal, `p = p* > 0`, and
`T > 1`, reciprocal dumping occurs. -/
theorem reciprocalDumping_equal_prices {p ps T : ℝ} (h : p = ps) (hp : 0 < p) (hT : 1 < T) :
    p / T < ps ∧ ps / T < p := by
  subst h
  have : p / T < p := div_lt_self hp hT
  exact ⟨this, this⟩

/-- Feenstra, p. 244 (Weinstein 1992): when foreign entry drives `p/T` down to `p*` (so
`N = 0` by (7.42a)), the foreign firms still dump in the home market, `p*/T < p`. -/
theorem reciprocalDumping_unilateral {η c T p ps D : ℝ} (hps : 0 < ps) (hT : 1 < T)
    (h : p / T = ps) : η / D * (c * T / p - c / ps) = 0 ∧ ps / T < p := by
  have hT0 : 0 < T := by linarith
  have hp : p = T * ps := by
    field_simp at h
    linarith
  constructor
  · rw [hp]
    field_simp
    ring
  · rw [hp, div_lt_iff₀ hT0]
    nlinarith [mul_pos (mul_pos (sub_pos.2 hT) (by linarith : (0 : ℝ) < T + 1)) hps]

/-- Feenstra, fn 19, p. 245: the monopoly price `p₀ = cη/(η - 1)` (from `p(1 - 1/η) = c`)
exceeds the cost of exporting `cT` iff `η/(η - 1) > T`, iff `η < T/(T - 1)`. -/
theorem reciprocalDumping_footnote_19 {c η T p : ℝ} (hc : 0 < c) (hη : 1 < η) (hT : 1 < T)
    (hmon : p * (1 - 1 / η) = c) :
    p = c * η / (η - 1) ∧ (c * T < p ↔ T < η / (η - 1)) ∧ (T < η / (η - 1) ↔ η < T / (T - 1)) := by
  have hη0 : η ≠ 0 := by positivity
  have hη1 : 0 < η - 1 := by linarith
  have hT1 : 0 < T - 1 := by linarith
  have hpv : p = c * η / (η - 1) := by
    rw [← hmon]
    field_simp
  refine ⟨hpv, ?_, ?_⟩
  · rw [hpv, mul_div_assoc, mul_lt_mul_iff_right₀ hc]
  · rw [lt_div_iff₀ hη1, lt_div_iff₀ hT1]
    constructor <;> intro h <;> linarith

/-- Feenstra, p. 246 (Brander and Krugman 1983): with free entry (zero profits) and no tariff,
welfare is `W(p, L) = V(p) + L` with `V'(p) = -d(p) < 0`, so going from autarky price `p₀` to
the free-trade price `p₁` raises welfare if and only if the price falls. -/
theorem reciprocalDumping_freeEntry_welfare {V d : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-d q) q)
    (hd : ∀ q, 0 < d q) (L p₀ p₁ : ℝ) : V p₀ + L < V p₁ + L ↔ p₁ < p₀ := by
  have hanti : StrictAnti V := strictAnti_of_deriv_neg fun q => by
    rw [(hV q).deriv]
    linarith [hd q]
  rw [add_lt_add_iff_right]
  exact hanti.lt_iff_gt

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The impact of antidumping duties (Feenstra, Ch. 7, pp. 246–249; Problem 7.9)

The importing country's Department of Commerce compares the exporter's f.o.b. price `p₁/T`
with its home price `p*`; the duty factor is `1 + τ = p*/(f.o.b. price)`.

* `antidumpingDuty`; `antidumping_lessThanFairValue`: dumping `p₁/T < p*` gives a duty
  `1 + τ₂ = p*/(p₁/T) > 1`.
* `antidumping_initial_investigation_loss`: with no tariff revenue and free entry, welfare is
  `W(p, L) = V(p) + L`, and any rise in the import price lowers it.
* `antidumping_continuation`: the review duty `1 + τ₃ = p*/[p₂/(T(1 + τ₂))]` equals
  `(1 + τ₂)[p*/(p₂/T)]`, and is `1 + τ₂` when `p* = p₂/T`.
* `equation_7_43`: no dumping in the review iff `p₂ ≥ p* T(1 + τ₂)`, which exceeds
  `p₁(1 + τ₂)`; `antidumping_overshifting`: avoiding the continued duty needs
  `p₂/p₁ > 1 + τ₂`.
* `antidumping_passThrough_gt_one`: pass-through above one means `dp*/dt > 0`;
  `antidumping_freeEntry_loss`: with free entry, (7.26) is negative at free trade, so a small
  duty lowers welfare.
* `antidumpingThreatObjective` (7.44), `problem_7_9_foc`, `problem_7_9_marginal_profit`,
  `problem_7_9_price_rises`, `problem_7_9_equilibrium`, `problem_7_9_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, p. 247: the antidumping duty factor `1 + τ = p*/(f.o.b. price)`. -/
noncomputable def antidumpingDuty (pstar pfob : ℝ) : ℝ := pstar / pfob

/-- Feenstra, p. 247: pricing at "less than fair value", `p₁/T < p*` (with `p₁, T > 0`), gives a
period-2 duty factor `1 + τ₂ = p*/(p₁/T) > 1`. -/
theorem antidumping_lessThanFairValue {p₁ T pstar : ℝ} (hp : 0 < p₁) (hT : 0 < T)
    (h : p₁ / T < pstar) : 1 < antidumpingDuty pstar (p₁ / T) := by
  unfold antidumpingDuty
  rw [one_lt_div (by positivity)]
  exact h

/-- Feenstra, p. 247 (initial investigation): with free entry of home firms and no tariff
revenue, welfare is `W(p, L) = V(p) + L` with `V'(p) = -d(p) < 0`, so a rise in the import price
`p₁ < p₁'` lowers welfare. -/
theorem antidumping_initial_investigation_loss {V d : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-d q) q)
    (hd : ∀ q, 0 < d q) (L : ℝ) {p₁ p₁' : ℝ} (h : p₁ < p₁') : V p₁' + L < V p₁ + L :=
  (reciprocalDumping_freeEntry_welfare hV hd L p₁' p₁).2 h

/-- Feenstra, p. 248 (continuing investigations): the duty after an administrative review,
`1 + τ₃ = p*/[p₂/(T(1 + τ₂))]`, equals `(1 + τ₂)[p*/(p₂/T)]`; in particular, if `p* = p₂/T`
(no evidence of dumping before the duty), `1 + τ₃ = 1 + τ₂`. -/
theorem antidumping_continuation {pstar p₂ T τ₂ : ℝ} (hp : p₂ ≠ 0) (hT : T ≠ 0)
    (hτ : 1 + τ₂ ≠ 0) :
    antidumpingDuty pstar (p₂ / (T * (1 + τ₂))) = (1 + τ₂) * antidumpingDuty pstar (p₂ / T) ∧
      (pstar = p₂ / T → antidumpingDuty pstar (p₂ / (T * (1 + τ₂))) = 1 + τ₂) := by
  have h1 : antidumpingDuty pstar (p₂ / (T * (1 + τ₂))) =
      (1 + τ₂) * antidumpingDuty pstar (p₂ / T) := by
    unfold antidumpingDuty
    field_simp
  refine ⟨h1, fun h => ?_⟩
  rw [h1, h]
  unfold antidumpingDuty
  rw [div_self (div_ne_zero hp hT), mul_one]

/-- Feenstra, (7.43), p. 248: with `T > 0`, `1 + τ₂ > 0`, a charge of dumping is avoided in the
review iff `p₂/[T(1 + τ₂)] ≥ p*`, iff `p₂ ≥ p* T(1 + τ₂)`; and since dumping occurred in period
1 (`p₁/T < p*`), `p* T(1 + τ₂) > p₁(1 + τ₂)`. -/
theorem equation_7_43 {p₁ p₂ pstar T τ₂ : ℝ} (hT : 0 < T) (hτ : 0 < 1 + τ₂)
    (hdump : p₁ / T < pstar) :
    (pstar ≤ p₂ / (T * (1 + τ₂)) ↔ pstar * T * (1 + τ₂) ≤ p₂) ∧
      p₁ * (1 + τ₂) < pstar * T * (1 + τ₂) := by
  constructor
  · rw [le_div_iff₀ (by positivity), mul_assoc]
  · rw [div_lt_iff₀ hT] at hdump
    exact mul_lt_mul_of_pos_right (by linarith) hτ

/-- Feenstra, p. 248: to avoid continuing duties the import price must rise by more than the
duty, `p₂/p₁ > 1 + τ₂` (more than complete pass-through). -/
theorem antidumping_overshifting {p₁ p₂ pstar T τ₂ : ℝ} (hp : 0 < p₁) (hT : 0 < T)
    (hτ : 0 < 1 + τ₂) (hdump : p₁ / T < pstar) (hok : pstar ≤ p₂ / (T * (1 + τ₂))) :
    1 + τ₂ < p₂ / p₁ := by
  obtain ⟨h1, h2⟩ := equation_7_43 hT hτ hdump
  rw [lt_div_iff₀ hp]
  linarith [h1.1 hok]

/-- Feenstra, p. 249: with a specific duty, `p = p* + t`, so `dp/dt = dp*/dt + 1`, and a
pass-through above one means `dp*/dt > 0`: a terms-of-trade loss. -/
theorem antidumping_passThrough_gt_one {p' q : ℝ} (h : p' = q + 1) : 1 < p' ↔ 0 < q := by
  constructor <;> intro h' <;> linarith

/-- Feenstra, p. 249: with free entry the welfare criterion is (7.26); when imports do not
exceed consumption (`0 ≤ m ≤ d(p)`, `d(p) > 0`) and the pass-through of the duty exceeds one,
`dp/dt > 1 ≥ m/d(p)`, the derivative of welfare at free trade is negative and a small duty
lowers welfare. -/
theorem antidumping_freeEntry_loss {V p m : ℝ → ℝ} {L D p' m' : ℝ}
    (hV : HasDerivAt V (-D) (p 0)) (hp : HasDerivAt p p' 0) (hm : HasDerivAt m m' 0)
    (hD : 0 < D) (hm0 : m 0 ≤ D) (hpt : 1 < p') :
    -D * p' + m 0 + 0 * m' < 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, freeEntryWelfare V p m L t < freeEntryWelfare V p m L 0 := by
  have hneg : -D * p' + m 0 + 0 * m' < 0 := by nlinarith
  refine ⟨hneg, ?_⟩
  obtain ⟨δ, hδ, h⟩ := tariff_small_gain_of_deriv_pos (equation_7_26 (L := L) hV hp hm).neg
    (by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have := h t ht
  simp only [Pi.neg_apply] at this
  linarith

/-- Feenstra, the exporter's period-1 problem (7.44), p. 253: with period-1 profits `P₁(p₁)`
(given the home price `q₁`), period-2 profits `P₂(τ₂)` under the duty, `P₂⁰` without it,
discount factor `δ` and probability `θ` of the duty `1 + τ₂ = p*/p₁`, the objective is
`P₁(p₁) + δ[θ P₂(p*/p₁ - 1) + (1 - θ) P₂⁰]`. -/
noncomputable def antidumpingThreatObjective (P₁ P₂ : ℝ → ℝ) (δ θ pstar P₂₀ p₁ : ℝ) : ℝ :=
  P₁ p₁ + δ * (θ * P₂ (pstar / p₁ - 1) + (1 - θ) * P₂₀)

/-- Feenstra, Problem 7.9, p. 253 (first-order condition of the foreign firm): the derivative
of (7.44) is `P₁'(p₁) + δθ P₂'(τ₂)(-p*/p₁²)`. -/
theorem problem_7_9_foc {P₁ P₂ : ℝ → ℝ} {δ θ pstar P₂₀ p₁ π₁' π₂' : ℝ} (hp : p₁ ≠ 0)
    (h₁ : HasDerivAt P₁ π₁' p₁) (h₂ : HasDerivAt P₂ π₂' (pstar / p₁ - 1)) :
    HasDerivAt (antidumpingThreatObjective P₁ P₂ δ θ pstar P₂₀)
      (π₁' + δ * θ * π₂' * (-pstar / p₁ ^ 2)) p₁ := by
  have hτ : HasDerivAt (fun p => pstar / p - 1) (-pstar / p₁ ^ 2) p₁ := by
    have := ((hasDerivAt_id' p₁).inv hp).const_mul pstar
    convert this.sub_const 1 using 1
    · funext p
      simp [div_eq_mul_inv]
    · ring
  have h := h₁.fun_add ((((h₂.comp p₁ hτ).const_mul θ).add_const ((1 - θ) * P₂₀)).const_mul δ)
  unfold antidumpingThreatObjective
  refine h.congr_deriv ?_
  ring

/-- Feenstra, Problem 7.9, p. 253: at the exporter's optimum (the derivative of (7.44) is zero),
if the threat is effective (`δθ > 0`), duties lower period-2 profits (`P₂' < 0`, Problem 7.8)
and `p* > 0`, then period-1 marginal profit is negative: `P₁'(p₁) < 0`. -/
theorem problem_7_9_marginal_profit {δ θ pstar p₁ π₁' π₂' : ℝ} (hδθ : 0 < δ * θ)
    (hπ₂ : π₂' < 0) (hps : 0 < pstar) (hp : p₁ ≠ 0)
    (hcrit : π₁' + δ * θ * π₂' * (-pstar / p₁ ^ 2) = 0) : π₁' < 0 := by
  have hsq : 0 < p₁ ^ 2 := by positivity
  have : 0 < δ * θ * π₂' * (-pstar / p₁ ^ 2) := by
    apply mul_pos_of_neg_of_neg
    · exact mul_neg_of_pos_of_neg hδθ hπ₂
    · exact div_neg_of_neg_of_pos (by linarith) hsq
  linarith

/-- Feenstra, Problem 7.9, p. 253 (holding `q₁` fixed): if period-1 marginal profit `P₁'` is
strictly decreasing (strict concavity), the static best response `p̄` has `P₁'(p̄) = 0`, and at
the threatened optimum `P₁'(p₁) < 0`, then `p₁ > p̄`: the threatened duty raises the period-1
price. -/
theorem problem_7_9_price_rises {dP₁ : ℝ → ℝ} (hanti : StrictAnti dP₁) {pbar p₁ : ℝ}
    (hbar : dP₁ pbar = 0) (h : dP₁ p₁ < 0) : pbar < p₁ := by
  by_contra hle
  have := hanti.antitone (not_lt.1 hle)
  linarith

/-- Feenstra, Problem 7.9, p. 253 (Bertrand equilibrium): totally differentiating the two
first-order conditions in `(p₁, q₁)` with respect to the threat `δθ`, with the home firm's
second derivative negative, a positive cross partial in the home condition (prices are
strategic complements: the home reaction curve slopes up), stability `Δ > 0` and a positive
shift `b = -P₂' p*/p₁² > 0` of the foreign condition, both prices rise. -/
theorem problem_7_9_equilibrium {a11 a12 a21 a22 b dp dq : ℝ} (h22 : a22 < 0)
    (h21 : 0 < a21) (hΔ : 0 < a11 * a22 - a12 * a21) (hb : 0 < b)
    (ha : a11 * dp + a12 * dq + b = 0) (hh : a21 * dp + a22 * dq = 0) : 0 < dp ∧ 0 < dq := by
  have hdp : dp = -(b * a22) / (a11 * a22 - a12 * a21) := by
    rw [eq_div_iff hΔ.ne']
    linear_combination a22 * ha - a12 * hh
  have hdp0 : 0 < dp := by
    rw [hdp]
    apply div_pos _ hΔ
    nlinarith
  refine ⟨hdp0, ?_⟩
  have : a22 * dq = -(a21 * dp) := by linarith
  nlinarith

/-- An instance of Problem 7.9: `P₁(p) = -(p - 2)²` (static best response `p̄ = 2`),
`P₂(τ) = -τ`, `δ = θ = 1`, `p* = 4`: the objective `-(p - 2)² - (4/p - 1)` has zero derivative
at the root `p₁ ∈ (2, 3)` of `p²(p - 2) = 2`, where `P₁'(p₁) < 0` and `p₁ > 2`. -/
theorem problem_7_9_example :
    ∃ p₁ : ℝ, 2 < p₁ ∧ p₁ < 3 ∧
      HasDerivAt (antidumpingThreatObjective (fun p => -(p - 2) ^ 2) (fun τ => -τ) 1 1 4 0) 0 p₁ ∧
      -2 * (p₁ - 2) < 0 := by
  have hcont : ContinuousOn (fun p : ℝ => p ^ 2 * (p - 2)) (Icc 2 3) := by fun_prop
  obtain ⟨p₁, ⟨h2, h3⟩, hval⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont
    (show (2 : ℝ) ∈ Icc ((fun p : ℝ => p ^ 2 * (p - 2)) 2) ((fun p : ℝ => p ^ 2 * (p - 2)) 3) by
      norm_num)
  simp only at hval
  have hp2 : 2 < p₁ := by
    rcases h2.lt_or_eq with h | h
    · exact h
    · subst h
      norm_num at hval
  have hp3 : p₁ < 3 := by
    rcases h3.lt_or_eq with h | h
    · exact h
    · subst h
      norm_num at hval
  have hp0 : p₁ ≠ 0 := by positivity
  refine ⟨p₁, hp2, hp3, ?_, by linarith⟩
  have h₁ : HasDerivAt (fun p : ℝ => -(p - 2) ^ 2) (-(2 * (p₁ - 2))) p₁ := by
    have := (((hasDerivAt_id' p₁).sub_const 2).pow 2).neg
    refine this.congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun τ : ℝ => -τ) (-1) (4 / p₁ - 1) := (hasDerivAt_id' _).neg
  refine (problem_7_9_foc hp0 h₁ h₂).congr_deriv ?_
  field_simp
  linear_combination (-2) * hval

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Solution paths of strictly monotone equations

General lemmas (no economics) used by the equilibrium-path modules of this chapter, complementing
`FeenstraTwoSectorModels.SolutionPaths`. The equation is `F(t, q) = 0` with `F(t, ·)` strictly
monotone on a set `D t` that may move with the parameter.

* `monotonePath_continuousAt`, `antitonePath_continuousAt`: every path of solutions in `D t` is
  continuous (continuity is derived, not assumed).
* `monotonePath_exists`, `antitonePath_exists`: if `F(t, ·)` is also continuous on `D t`, a path of
  solutions exists near a given solution (intermediate value theorem) and is unique in `D t`; no
  continuous differentiability is needed.
* `separableAntitonePath_exists`, `separableMonotonePath_exists`: the separable equation
  `φ(x) = s(t)` with `φ` strictly monotone on an open set, with the derivative `s'/φ'`.
* `strictAntiOn_of_hasDerivAt_neg`, `strictMonoOn_of_hasDerivAt_pos`: monotonicity on an open
  convex set from the sign of the derivative.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- A function with a negative derivative on an open convex set is strictly decreasing there. -/
theorem strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ D, f' x < 0) : StrictAntiOn f D :=
  strictAntiOn_of_hasDerivWithinAt_neg hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => hneg x (interior_subset hx)

/-- A function with a positive derivative on an open convex set is strictly increasing there. -/
theorem strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ D, 0 < f' x) : StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => hpos x (interior_subset hx)

/-- Continuity of a solution path from monotonicity, with a domain `D t` that moves with the
parameter: if `F(t, ·)` is strictly increasing on `D t`, each `q` near `p t₀` stays in `D t` for `t`
near `t₀`, `F(·, q)` is continuous at `t₀`, and `p t ∈ D t` solves `F(t, p t) = 0`, then `p` is
continuous at `t₀`. -/
theorem monotonePath_continuousAt {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {p : ℝ → ℝ} {t₀ : ℝ}
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (F t) (D t))
    (hD : ∀ᶠ q in 𝓝 (p t₀), ∀ᶠ t in 𝓝 t₀, q ∈ D t)
    (hcont : ∀ᶠ q in 𝓝 (p t₀), ContinuousAt (fun t => F t q) t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) : ContinuousAt p t₀ := by
  have hm0 := hmono.self_of_nhds
  obtain ⟨hD0, h0⟩ := hsol.self_of_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := (((hD.and hcont).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT ha)).exists
    have hneg : F t₀ q < 0 := h0 ▸ hm0 h1.self_of_nhds hD0 h4
    filter_upwards [h2.eventually (Iio_mem_nhds hneg), hmono, h1, hsol] with t k1 k2 k3 k4
    refine h3.trans ((k2.lt_iff_lt k3 k4.1).1 ?_)
    rw [k4.2]
    exact k1
  · obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := (((hD.and hcont).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT ha)).exists
    have hpos : 0 < F t₀ q := h0 ▸ hm0 hD0 h1.self_of_nhds h3
    filter_upwards [h2.eventually (Ioi_mem_nhds hpos), hmono, h1, hsol] with t k1 k2 k3 k4
    refine ((k2.lt_iff_lt k4.1 k3).1 ?_).trans h4
    rw [k4.2]
    exact k1

/-- Continuity of a solution path, `F(t, ·)` strictly decreasing on `D t`. -/
theorem antitonePath_continuousAt {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {p : ℝ → ℝ} {t₀ : ℝ}
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (F t) (D t))
    (hD : ∀ᶠ q in 𝓝 (p t₀), ∀ᶠ t in 𝓝 t₀, q ∈ D t)
    (hcont : ∀ᶠ q in 𝓝 (p t₀), ContinuousAt (fun t => F t q) t₀)
    (hsol : ∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) : ContinuousAt p t₀ :=
  monotonePath_continuousAt (F := fun t q => -F t q) (hanti.mono fun _ h => h.neg) hD
    (hcont.mono fun _ h => h.neg) (hsol.mono fun t ht => ⟨ht.1, by simp only [ht.2, neg_zero]⟩)

/-- Existence of a solution path from the intermediate value theorem: if `F(t, ·)` is continuous and
strictly increasing on `D t`, `D` contains a neighbourhood of the solution `(t₀, p₀)`, and `F(·, q)`
is continuous at `t₀` for `q` near `p₀`, then a path of solutions through `p₀` exists near `t₀`; it
is continuous at `t₀` and near `t₀` it is the only solution in `D t`. -/
theorem monotonePath_exists {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {t₀ p₀ : ℝ}
    (hmono : ∀ᶠ t in 𝓝 t₀, StrictMonoOn (F t) (D t))
    (hD : ∀ᶠ v : ℝ × ℝ in 𝓝 (t₀, p₀), v.2 ∈ D v.1)
    (hcontq : ∀ᶠ t in 𝓝 t₀, ContinuousOn (F t) (D t))
    (hcont : ∀ᶠ q in 𝓝 p₀, ContinuousAt (fun t => F t q) t₀) (h0 : F t₀ p₀ = 0) :
    ∃ p : ℝ → ℝ, p t₀ = p₀ ∧ (∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) ∧ ContinuousAt p t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D t, F t q = 0 → q = p t := by
  rw [nhds_prod_eq] at hD
  obtain ⟨T, hT, N, hN, hTN⟩ := eventually_prod_iff.1 hD
  have hD' : ∀ᶠ q in 𝓝 p₀, ∀ᶠ t in 𝓝 t₀, q ∈ D t :=
    hN.mono fun q hq => hT.mono fun t ht => hTN ht hq
  have hm0 := hmono.self_of_nhds
  have hp0 : p₀ ∈ D t₀ := hD'.self_of_nhds.self_of_nhds
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hN.and hcont)
  obtain ⟨ql, hql1, hql2⟩ := exists_between hl
  obtain ⟨qu, hqu1, hqu2⟩ := exists_between hu
  have hNl : ∀ q ∈ Icc ql qu, N q ∧ ContinuousAt (fun t => F t q) t₀ := fun q hq =>
    hsub ⟨hql1.trans_le hq.1, hq.2.trans_lt hqu2⟩
  have hle : ql ≤ qu := (hql2.trans hqu1).le
  have hl' := hNl ql (left_mem_Icc.2 hle)
  have hu' := hNl qu (right_mem_Icc.2 hle)
  have hneg : F t₀ ql < 0 := h0 ▸ hm0 (hTN hT.self_of_nhds hl'.1) hp0 hql2
  have hpos : 0 < F t₀ qu := h0 ▸ hm0 hp0 (hTN hT.self_of_nhds hu'.1) hqu1
  have hex : ∀ᶠ t in 𝓝 t₀, ∃ q, q ∈ D t ∧ F t q = 0 := by
    filter_upwards [hT, hcontq, hl'.2.eventually (Iio_mem_nhds hneg),
      hu'.2.eventually (Ioi_mem_nhds hpos)] with t k1 k2 k3 k4
    have hIcc : Icc ql qu ⊆ D t := fun q hq => hTN k1 (hNl q hq).1
    obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc hle (k2.mono hIcc) ⟨le_of_lt k3, le_of_lt k4⟩
    exact ⟨q, hIcc hq, hq0⟩
  obtain ⟨p, hp⟩ := hex.choice
  have hpt : p t₀ = p₀ := by
    obtain ⟨h1, h2⟩ := hp.self_of_nhds
    exact hm0.injOn h1 hp0 (h2.trans h0.symm)
  refine ⟨p, hpt, hp, ?_, ?_⟩
  · exact monotonePath_continuousAt hmono (hpt ▸ hD') (hpt ▸ hcont) hp
  · filter_upwards [hmono, hp] with t k1 k2 q hq hq0
    exact k1.injOn hq k2.1 (hq0.trans k2.2.symm)

/-- Existence of a solution path, `F(t, ·)` continuous and strictly decreasing on `D t` (for example
a first-order condition with the second-order condition on the relevant range). -/
theorem antitonePath_exists {F : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {t₀ p₀ : ℝ}
    (hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn (F t) (D t))
    (hD : ∀ᶠ v : ℝ × ℝ in 𝓝 (t₀, p₀), v.2 ∈ D v.1)
    (hcontq : ∀ᶠ t in 𝓝 t₀, ContinuousOn (F t) (D t))
    (hcont : ∀ᶠ q in 𝓝 p₀, ContinuousAt (fun t => F t q) t₀) (h0 : F t₀ p₀ = 0) :
    ∃ p : ℝ → ℝ, p t₀ = p₀ ∧ (∀ᶠ t in 𝓝 t₀, p t ∈ D t ∧ F t (p t) = 0) ∧ ContinuousAt p t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D t, F t q = 0 → q = p t := by
  obtain ⟨p, h1, h2, h3, h4⟩ := monotonePath_exists (F := fun t q => -F t q)
    (hanti.mono fun _ h => h.neg) hD (hcontq.mono fun _ h => h.neg)
    (hcont.mono fun _ h => h.neg) (by simp only [h0, neg_zero])
  exact ⟨p, h1, h2.mono fun t ht => ⟨ht.1, neg_eq_zero.1 ht.2⟩, h3,
    h4.mono fun t ht q hq hq0 => ht q hq (by simp only [hq0, neg_zero])⟩

/-- The separable equation `φ(x) = s(t)` with `φ` strictly decreasing and continuous on an open set
`D`, `φ' ≠ 0` at the solution `x₀ ∈ D` and `s` differentiable at `t₀`: a path of solutions through
`x₀` exists, has derivative `s'/φ'`, and is the only solution in `D`. -/
theorem separableAntitonePath_exists {φ s : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ x₀ : ℝ} (hDo : IsOpen D)
    (hanti : StrictAntiOn φ D) (hφc : ContinuousOn φ D) (hx₀ : x₀ ∈ D) (h0 : φ x₀ = s t₀)
    (hφ : HasDerivAt φ φ' x₀) (hφ0 : φ' ≠ 0) (hs : HasDerivAt s s' t₀) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ (∀ᶠ t in 𝓝 t₀, x t ∈ D ∧ φ (x t) = s t) ∧
      HasDerivAt x (s' / φ') t₀ ∧ ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D, φ q = s t → q = x t := by
  obtain ⟨x, h1, h2, h3, h4⟩ := antitonePath_exists (F := fun t q => φ q - s t)
    (D := fun _ => D) (t₀ := t₀) (p₀ := x₀)
    (Eventually.of_forall fun t a ha b hb hab => sub_lt_sub_right (hanti ha hb hab) _)
    (continuousAt_snd.eventually (hDo.mem_nhds hx₀))
    (Eventually.of_forall fun t => hφc.sub continuousOn_const)
    (Eventually.of_forall fun q => continuousAt_const.sub hs.continuousAt) (sub_eq_zero.2 h0)
  have h2' : ∀ᶠ t in 𝓝 t₀, x t ∈ D ∧ φ (x t) = s t := h2.mono fun t ht =>
    ⟨ht.1, sub_eq_zero.1 ht.2⟩
  refine ⟨x, h1, h2', ?_, h4.mono fun t ht q hq hq0 => ht q hq (sub_eq_zero.2 hq0)⟩
  exact TwoSectorModels.separablePath_hasDerivAt (h1.symm ▸ hφ) hs hφ0 h3
    (h2'.mono fun _ h => h.2)

/-- The separable equation `φ(x) = s(t)` with `φ` strictly increasing and continuous on an open set
`D` (see `separableAntitonePath_exists`). -/
theorem separableMonotonePath_exists {φ s : ℝ → ℝ} {D : Set ℝ} {φ' s' t₀ x₀ : ℝ} (hDo : IsOpen D)
    (hmono : StrictMonoOn φ D) (hφc : ContinuousOn φ D) (hx₀ : x₀ ∈ D) (h0 : φ x₀ = s t₀)
    (hφ : HasDerivAt φ φ' x₀) (hφ0 : φ' ≠ 0) (hs : HasDerivAt s s' t₀) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ (∀ᶠ t in 𝓝 t₀, x t ∈ D ∧ φ (x t) = s t) ∧
      HasDerivAt x (s' / φ') t₀ ∧ ∀ᶠ t in 𝓝 t₀, ∀ q ∈ D, φ q = s t → q = x t := by
  obtain ⟨x, h1, h2, h3, h4⟩ := separableAntitonePath_exists (φ := fun q => -φ q)
    (s := fun t => -s t) hDo hmono.neg hφc.neg hx₀ (by simp only [h0]) hφ.neg
    (neg_ne_zero.2 hφ0) hs.neg
  exact ⟨x, h1, h2.mono fun t ht => ⟨ht.1, neg_injective ht.2⟩,
    h3.congr_deriv (neg_div_neg_eq _ _), h4.mono fun t ht q hq hq0 => ht q hq (by simp only [hq0])⟩

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Foreign monopoly: equilibrium paths without assuming differentiability (Feenstra, pp. 221–224)

The results of `ForeignMonopoly` along solution paths of the first-order condition, with the
differentiability (and even the continuity) of the path proved from primitives. The primitives are
the inverse demand `P` with derivatives `dP`, `d2P` on an open interval `D` of sales
(`SmoothDemandOn`), marginal cost `dCs` with derivative `d2Cs`, and the second-order condition
`2p' + xp'' - C*'' < 0` on `D`; the equilibrium condition is that sales `x(t) ∈ D` solve the
first-order condition for `t` near `t₀`. No continuity of `d2P` is used.

* Reusable, any exogenous specific shifter `s(t)` of marginal cost (tariff, minus a subsidy, an
  exchange rate): `monopoly_marginalProfit_strictAntiOn`, `monopolyPath_foc_of_isLocalMax` (profit
  maximisers solve the first-order condition), `monopolyPath_hasDerivAt`
  (`x' = s'/(2p' + xp'' - C*'')`), `monopolyPath_exists` (existence and uniqueness in `D`).
* Specific tariff: `equation_7_15_solved`, `equation_7_16_solved`,
  `foreignMonopoly_welfare_deriv_solved`; `branderSpencer_a_solved`, and `branderSpencer_a_exists`
  from a free-trade equilibrium only. `equation_7_15_solved_atPoint_false`: with the second-order
  condition only at the equilibrium itself, a path of solutions of the first-order condition can
  jump, so the condition on `D` (or continuity) cannot be dropped.
* Ad valorem tariff: `foreignMonopoly_adValorem_dx_solved`, `equation_7_20_solved`,
  `adValoremWelfare_deriv_solved`, `branderSpencer_b_solved`, `branderSpencer_b_exists`; here the
  elasticity is `η(x) = -p(x)/(x p'(x))`, the foreign price is `p(x(τ))/(1 + τ)`, and `η > 1`,
  `p > 0` and (7.19′) are derived.
* Instances: `smoothDemandOn_linear`, `smoothDemandOn_constElasticity`,
  `branderSpencer_a_exists_example`, `branderSpencer_b_exists_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Twice differentiable inverse demand on an open interval (open convex set) `D` of quantities:
`P' = dP` and `dP' = d2P` on `D`; `d2P` need not be continuous. -/
structure SmoothDemandOn (P dP d2P : ℝ → ℝ) (D : Set ℝ) : Prop where
  isOpen : IsOpen D
  convex : Convex ℝ D
  hasDeriv : ∀ z ∈ D, HasDerivAt P (dP z) z
  hasDeriv2 : ∀ z ∈ D, HasDerivAt dP (d2P z) z

/-- Linear inverse demand `a - bz` is an instance of `SmoothDemandOn` on any open interval. -/
theorem smoothDemandOn_linear (a b : ℝ) {D : Set ℝ} (hDo : IsOpen D) (hDc : Convex ℝ D) :
    SmoothDemandOn (fun z => a - b * z) (fun _ => -b) (fun _ => 0) D where
  isOpen := hDo
  convex := hDc
  hasDeriv := fun z _ => by simpa using ((hasDerivAt_id' z).const_mul b).const_sub a
  hasDeriv2 := fun z _ => hasDerivAt_const z _

/-- Constant-elasticity inverse demand `A z^(-k)` is an instance of `SmoothDemandOn` on `z > 0`. -/
theorem smoothDemandOn_constElasticity (A k : ℝ) :
    SmoothDemandOn (fun x => A * x ^ (-k)) (fun x => -k * A * x ^ (-k - 1))
      (fun x => k * (k + 1) * A * x ^ (-k - 2)) (Ioi 0) where
  isOpen := isOpen_Ioi
  convex := convex_Ioi 0
  hasDeriv := fun _ hx => (foreignMonopoly_constElasticity_hasDerivAt A k hx).1
  hasDeriv2 := fun _ hx => (foreignMonopoly_constElasticity_hasDerivAt A k hx).2

/-- The derivative of `p(x) + x p'(x) - C*'(x)` is `2p' + xp'' - C*''`. -/
theorem monopoly_marginalProfit_hasDerivAt {P dP d2P dCs d2Cs : ℝ → ℝ} {D : Set ℝ} {x : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x) (hx : x ∈ D) :
    HasDerivAt (fun x => P x + x * dP x - dCs x) (2 * dP x + x * d2P x - d2Cs x) x := by
  have h := equation_7_14_second (t := 0) (hP.hasDeriv x hx) (hP.hasDeriv2 x hx) (hdC x hx)
  simpa only [add_zero] using h

/-- The second-order condition on an interval `D` makes marginal profit strictly decreasing. -/
theorem monopoly_marginalProfit_strictAntiOn {P dP d2P dCs d2Cs : ℝ → ℝ} {D : Set ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0) :
    StrictAntiOn (fun x => P x + x * dP x - dCs x) D :=
  strictAntiOn_of_hasDerivAt_neg hP.convex
    (fun _ hx => monopoly_marginalProfit_hasDerivAt hP hdC hx) hsoc

/-- Feenstra, (7.14), p. 221: a local maximiser of the monopolist's profits (7.13) solves the
first-order condition; so the equilibrium condition below holds for paths of profit maximisers. -/
theorem monopolyPath_foc_of_isLocalMax {P dP d2P Cs dCs : ℝ → ℝ} {D : Set ℝ} {t x : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hC : ∀ x ∈ D, HasDerivAt Cs (dCs x) x) (hx : x ∈ D)
    (hmax : IsLocalMax (foreignMonopolyProfit P Cs t) x) :
    P x + x * dP x - (dCs x + t) = 0 :=
  hmax.hasDerivAt_eq_zero (equation_7_14 (hP.hasDeriv x hx) (hC x hx))

/-- Equilibrium path of a monopolist whose marginal cost is `C*'(x) + s(t)`, `s` any exogenous
differentiable path: if the second-order condition holds on the open interval `D` and sales
`x(t) ∈ D` solve the first-order condition for `t` near `t₀`, then `x` is differentiable at `t₀` and
`x' = s'/(2p' + xp'' - C*'')`. Neither continuity nor differentiability of `x` is assumed. -/
theorem monopolyPath_hasDerivAt {P dP d2P dCs d2Cs s xp : ℝ → ℝ} {D : Set ℝ} {t₀ s' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0) (hs : HasDerivAt s s' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + s t) = 0) :
    HasDerivAt xp (s' / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀))) t₀ := by
  have hx := hfoc.self_of_nhds.1
  exact TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (hP.isOpen.mem_nhds hx)
    (monopoly_marginalProfit_strictAntiOn hP hdC hsoc) (hfoc.mono fun _ h => h.1)
    (hfoc.mono fun t h => by linarith [h.2]) (monopoly_marginalProfit_hasDerivAt hP hdC hx) hs
    (hsoc _ hx).ne

/-- Existence of the equilibrium path of `monopolyPath_hasDerivAt` near an equilibrium `x₀ ∈ D` at
`t₀`, and its uniqueness in `D`. -/
theorem monopolyPath_exists {P dP d2P dCs d2Cs s : ℝ → ℝ} {D : Set ℝ} {t₀ s' x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0) (hs : HasDerivAt s s' t₀)
    (hx₀ : x₀ ∈ D) (h0 : P x₀ + x₀ * dP x₀ - (dCs x₀ + s t₀) = 0) :
    ∃ xp : ℝ → ℝ, xp t₀ = x₀ ∧
      (∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + s t) = 0) ∧
      HasDerivAt xp (s' / (2 * dP x₀ + x₀ * d2P x₀ - d2Cs x₀)) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x ∈ D, P x + x * dP x - (dCs x + s t) = 0 → x = xp t := by
  obtain ⟨xp, h1, h2, h3, h4⟩ := separableAntitonePath_exists hP.isOpen
    (monopoly_marginalProfit_strictAntiOn hP hdC hsoc)
    (fun x hx => (monopoly_marginalProfit_hasDerivAt hP hdC hx).continuousAt.continuousWithinAt)
    hx₀ (s := s) (by linarith) (monopoly_marginalProfit_hasDerivAt hP hdC hx₀) (hsoc _ hx₀).ne hs
  exact ⟨xp, h1, h2.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩, h3,
    h4.mono fun t ht x hx hx0 => ht x hx (by linarith)⟩

/-- Feenstra, (7.15), p. 221, with the path's differentiability proved: under the second-order
condition on `D`, sales solving (7.14) near `t₀` satisfy `dx/dt = 1/π*'' < 0`. -/
theorem equation_7_15_solved {P dP d2P dCs d2Cs xp : ℝ → ℝ} {D : Set ℝ} {t₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + t) = 0) :
    HasDerivAt xp (1 / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀))) t₀ ∧
      1 / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) < 0 :=
  ⟨monopolyPath_hasDerivAt hP hdC hsoc (hasDerivAt_id' t₀) hfoc,
    one_div_neg.2 (hsoc _ hfoc.self_of_nhds.1)⟩

/-- Feenstra, (7.16), p. 221, with the path's differentiability proved: the import price rises,
`dp/dt = p'/π*'' > 0`. -/
theorem equation_7_16_solved {P dP d2P dCs d2Cs xp : ℝ → ℝ} {D : Set ℝ} {t₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + t) = 0)
    (hslope : dP (xp t₀) < 0) :
    HasDerivAt (fun t => P (xp t))
        (dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀))) t₀ ∧
      0 < dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) := by
  have hx := hfoc.self_of_nhds.1
  exact equation_7_16 (hfoc.mono fun _ h => h.2) (equation_7_15_solved hP hdC hsoc hfoc).1
    (hP.hasDeriv _ hx) (hP.hasDeriv2 _ hx) (hdC _ hx) (hsoc _ hx) hslope

/-- Feenstra, (7.3) and (7.8), pp. 215–218, under foreign monopoly, with the path's
differentiability proved: `dW/dt = t/π*'' - x (p'/π*'' - 1)`. -/
theorem foreignMonopoly_welfare_deriv_solved {V P dP d2P dCs d2Cs xp : ℝ → ℝ} {D : Set ℝ}
    {L t₀ : ℝ} (hP : SmoothDemandOn P dP d2P D) (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (dCs (xp t) + t) = 0)
    (hV : HasDerivAt V (-xp t₀) (P (xp t₀))) :
    HasDerivAt (foreignMonopolyWelfare V P xp L)
      (t₀ / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) -
        xp t₀ * (dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * d2P (xp t₀) - d2Cs (xp t₀)) - 1)) t₀ := by
  refine (foreignMonopoly_welfare_deriv (L := L) hV (equation_7_15_solved hP hdC hsoc hfoc).1
    (hP.hasDeriv _ hfoc.self_of_nhds.1)).congr_deriv ?_
  ring

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, from primitives and the equilibrium
condition only: against a foreign monopolist with constant marginal cost `c`, second-order condition
`2p' + xp'' < 0` on `D`, if marginal revenue is steeper than demand at free trade
(`p' + x p'' < 0`), a specific tariff lowers the foreign price `p(x(t)) - t` and a small tariff
raises home welfare. -/
theorem branderSpencer_a_solved {V P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {L c : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ t in 𝓝 0, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (c + t) = 0)
    (hmr : dP (xp 0) + xp 0 * d2P (xp 0) < 0) (hx0 : 0 < xp 0)
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    (∃ q < 0, HasDerivAt (fun t => P (xp t) - t) q 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare V P xp L 0 < foreignMonopolyWelfare V P xp L t := by
  have hdC : ∀ x ∈ D, HasDerivAt (fun _ => c) ((fun _ => (0 : ℝ)) x) x := fun x _ =>
    hasDerivAt_const x c
  have hsoc' : ∀ x ∈ D, 2 * dP x + x * d2P x - (fun _ => (0 : ℝ)) x < 0 := fun x hx => by
    simpa using hsoc x hx
  have hD0 := hfoc.self_of_nhds.1
  have hs0 := hsoc' _ hD0
  have hx := (equation_7_15_solved (t₀ := 0) hP hdC hsoc' hfoc).1
  have hpt := (equation_7_17 (p' := dP (xp 0)) hs0).1.2 (by simp only; linarith)
  have hq : dP (xp 0) / (2 * dP (xp 0) + xp 0 * d2P (xp 0) - 0) - 1 < 0 := by simpa using hpt
  refine ⟨⟨_, hq, ?_⟩, tariff_small_gain_of_deriv_pos
    (foreignMonopoly_welfare_deriv_solved (L := L) hP hdC hsoc' hfoc hV) ?_⟩
  · refine (((hP.hasDeriv _ hD0).comp 0 hx).fun_sub (hasDerivAt_id' 0)).congr_deriv ?_
    ring
  · rw [zero_div, zero_sub]
    nlinarith

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, starting from a free-trade
equilibrium `x₀ > 0` only: the path of tariff equilibria exists near free trade (and is unique in
`D`), the foreign price falls and a small tariff raises home welfare. -/
theorem branderSpencer_a_exists {V P dP d2P : ℝ → ℝ} {D : Set ℝ} {L c x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hsoc : ∀ x ∈ D, 2 * dP x + x * d2P x < 0) (hx₀ : x₀ ∈ D)
    (h0 : P x₀ + x₀ * dP x₀ = c) (hmr : dP x₀ + x₀ * d2P x₀ < 0) (hpos : 0 < x₀)
    (hV : HasDerivAt V (-x₀) (P x₀)) :
    ∃ xp : ℝ → ℝ, xp 0 = x₀ ∧
      (∀ᶠ t in 𝓝 0, xp t ∈ D ∧ P (xp t) + xp t * dP (xp t) - (c + t) = 0) ∧
      (∀ᶠ t in 𝓝 0, ∀ x ∈ D, P x + x * dP x - (c + t) = 0 → x = xp t) ∧
      (∃ q < 0, HasDerivAt (fun t => P (xp t) - t) q 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare V P xp L 0 < foreignMonopolyWelfare V P xp L t := by
  obtain ⟨xp, h1, h2, -, h4⟩ := monopolyPath_exists (dCs := fun _ => c) (d2Cs := fun _ => 0)
    (s := fun t => t) (t₀ := 0) hP (fun x _ => hasDerivAt_const x c)
    (fun x hx => by simpa using hsoc x hx) (hasDerivAt_id' 0) hx₀ (by linarith)
  subst h1
  obtain ⟨h5, h6⟩ := branderSpencer_a_solved (L := L) hP hsoc h2 hmr hpos hV
  exact ⟨xp, rfl, h2, h4, h5, h6⟩

/-- Feenstra, (7.15), p. 221: the second-order condition at the equilibrium itself is not enough for
a path of solutions of the first-order condition to be differentiable, because the path may jump to
another solution. Here `p(x) = 7/2 - (3/2)x + x²/3`, `C*' = 3/2`, so (7.14) reads
`(x - 1)(x - 2) = t`; the path that is `1` at `t = 0` and `3/2 + √(1/4 + t)` elsewhere solves it,
and `p' < 0` and `π*'' = -1 < 0` hold at `x = 1`. So the condition on an interval containing the
path (or continuity of the path) is needed in `equation_7_15_solved`. -/
theorem equation_7_15_solved_atPoint_false :
    ¬ ∀ P dP d2P xp : ℝ → ℝ, ∀ c : ℝ, (∀ x, HasDerivAt P (dP x) x) →
      (∀ x, HasDerivAt dP (d2P x) x) →
      (∀ᶠ t in 𝓝 0, P (xp t) + xp t * dP (xp t) - (c + t) = 0) → dP (xp 0) < 0 →
      2 * dP (xp 0) + xp 0 * d2P (xp 0) < 0 → DifferentiableAt ℝ xp 0 := by
  intro h
  have hd := h (fun x => 7 / 2 - 3 / 2 * x + x ^ 2 / 3) (fun x => -(3 / 2) + 2 * x / 3)
    (fun _ => 2 / 3) (fun t => if t = 0 then 1 else 3 / 2 + √(1 / 4 + t)) (3 / 2) ?_ ?_ ?_
    (by norm_num) (by norm_num)
  · have hc := hd.continuousAt
    have h1 : Tendsto (fun t : ℝ => if t = 0 then (1 : ℝ) else 3 / 2 + √(1 / 4 + t)) (𝓝[≠] 0)
        (𝓝 1) := by
      simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (if t = 0 then (1 : ℝ) else 3 / 2 + √(1 / 4 + t)) < 3 / 2 :=
      h1.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    have h4' : t ≠ 0 := h4
    rw [ite_eq_right h4'] at h3
    linarith [Real.sqrt_nonneg (1 / 4 + t)]
  · intro x
    refine ((((hasDerivAt_id' x).const_mul (3 / 2)).const_sub (7 / 2)).fun_add
      ((hasDerivAt_pow 2 x).div_const 3)).congr_deriv ?_
    push_cast
    ring
  · intro x
    refine ((((hasDerivAt_id' x).const_mul 2).div_const 3).const_add (-(3 / 2))).congr_deriv ?_
    ring
  · filter_upwards [lt_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)] with t ht
    by_cases ht0 : t = 0
    · simp only [ht0, ite_true]
      norm_num
    · simp only [ht0, ite_false]
      have hsq : √(1 / 4 + t) ^ 2 = 1 / 4 + t := Real.sq_sqrt (by linarith)
      linear_combination hsq

/-- Feenstra, p. 223 (above (7.19′)), with the path's differentiability proved: under an ad valorem
tariff with constant marginal cost `c > 0` and downward-sloping marginal revenue on `D`,
`dx/dτ = c/(2p' + xp'') < 0`, and `dp/dτ = p' dx/dτ > 0` when `p' < 0`. -/
theorem foreignMonopoly_adValorem_dx_solved {P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {τ₀ c : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hslope : dP (xp τ₀) < 0) :
    HasDerivAt xp (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀))) τ₀ ∧
      c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)) < 0 ∧
      HasDerivAt (fun τ => P (xp τ))
        (dP (xp τ₀) * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)))) τ₀ ∧
      0 < dP (xp τ₀) * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀))) := by
  have hs : HasDerivAt (fun τ : ℝ => (1 + τ) * c) c τ₀ := by
    simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const c
  have hx := monopolyPath_hasDerivAt (dCs := fun _ => 0) (d2Cs := fun _ => 0) hP
    (fun x _ => hasDerivAt_const x 0) (fun x hx => by simpa using hmr x hx) hs
    (hfoc.mono fun t ht => ⟨ht.1, by simpa using ht.2⟩)
  simp only [sub_zero] at hx
  have hD0 := hfoc.self_of_nhds.1
  have hneg := div_neg_of_pos_of_neg hc (hmr _ hD0)
  exact ⟨hx, hneg, (hP.hasDeriv _ hD0).comp τ₀ hx, mul_pos_of_neg_of_neg hslope hneg⟩

/-- Under (7.18) with `c > 0`, `1 + τ > 0`, `x > 0` and `p' < 0`, the price is positive, demand is
elastic (`η > 1`) and the foreign price is `p/(1 + τ) = c η/(η - 1)`, (7.19′). -/
theorem monopoly_adValorem_elasticity {p x p' τ c : ℝ} (hx : 0 < x) (hp' : p' < 0) (hc : 0 < c)
    (hτ : 0 < 1 + τ) (hfoc : p + x * p' - (1 + τ) * c = 0) :
    0 < p ∧ 1 < foreignMonopolyElasticity p x p' ∧
      p / (1 + τ) = c * (foreignMonopolyElasticity p x p' /
        (foreignMonopolyElasticity p x p' - 1)) := by
  have hxp : x * p' < 0 := mul_neg_of_pos_of_neg hx hp'
  have hτc : 0 < (1 + τ) * c := mul_pos hτ hc
  have hp : 0 < p := by linarith
  have hη : 1 < foreignMonopolyElasticity p x p' := by
    unfold foreignMonopolyElasticity
    rw [lt_div_iff_of_neg hxp]
    linarith
  refine ⟨hp, hη, ?_⟩
  rw [mul_comm c]
  exact equation_7_19_prime hτ.ne' (by linarith) (by linarith)
    ((equation_7_19 hp.ne').2.1 (by linarith))

/-- Feenstra, (7.20), p. 223, with the path's differentiability and (7.19′) proved: with constant
marginal cost `c > 0`, `p*(τ) = p(x(τ))/(1 + τ)` and `η(x) = -p(x)/(x p'(x))`,
`dp*/dτ = -η' (dx/dτ) c/(η - 1)²` with `dx/dτ = c/(2p' + xp'')`, and `dp*/dτ < 0` iff `η' < 0`. -/
theorem equation_7_20_solved {P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {τ₀ c η' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hτ : 0 < 1 + τ₀) (hx0 : 0 < xp τ₀) (hslope : dP (xp τ₀) < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' (xp τ₀)) :
    HasDerivAt (fun τ => P (xp τ) / (1 + τ))
        (-(η' * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)))) * c /
          (foreignMonopolyElasticity (P (xp τ₀)) (xp τ₀) (dP (xp τ₀)) - 1) ^ 2) τ₀ ∧
      (-(η' * (c / (2 * dP (xp τ₀) + xp τ₀ * d2P (xp τ₀)))) * c /
          (foreignMonopolyElasticity (P (xp τ₀)) (xp τ₀) (dP (xp τ₀)) - 1) ^ 2 < 0 ↔ η' < 0) := by
  obtain ⟨hx, hneg, -, -⟩ := foreignMonopoly_adValorem_dx_solved hP hmr hfoc hc hslope
  have hD0 := hfoc.self_of_nhds.1
  have hη1 := (monopoly_adValorem_elasticity hx0 hslope hc hτ hfoc.self_of_nhds.2).2.1
  have hη1' : foreignMonopolyElasticity (P (xp τ₀)) (xp τ₀) (dP (xp τ₀)) - 1 ≠ 0 := by linarith
  have hps : ∀ᶠ s in 𝓝 τ₀, P (xp s) / (1 + s) =
      c * (foreignMonopolyElasticity (P (xp s)) (xp s) (dP (xp s)) /
        (foreignMonopolyElasticity (P (xp s)) (xp s) (dP (xp s)) - 1)) := by
    filter_upwards [hfoc, hx.continuousAt.eventually (lt_mem_nhds hx0),
      ((hP.hasDeriv2 _ hD0).continuousAt.comp hx.continuousAt).eventually (Iio_mem_nhds hslope),
      (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hτ)] with s k1 k2 k3 k4
    exact (monopoly_adValorem_elasticity k2 k3 hc k4 k1.2).2.2
  exact ⟨(equation_7_20 hps hx hη hη1').1, equation_7_20_sign hneg hc hη1'⟩

/-- Feenstra, p. 223, with the path's differentiability proved: at free trade the derivative of
welfare under an ad valorem tariff is `-x dp*/dτ`, with `dp*/dτ` from (7.20). -/
theorem adValoremWelfare_deriv_solved {V P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {L c η' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 0, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hx0 : 0 < xp 0) (hslope : dP (xp 0) < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' (xp 0))
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    HasDerivAt (adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L)
      (-xp 0 * (-(η' * (c / (2 * dP (xp 0) + xp 0 * d2P (xp 0)))) * c /
        (foreignMonopolyElasticity (P (xp 0)) (xp 0) (dP (xp 0)) - 1) ^ 2)) 0 :=
  adValoremWelfare_deriv (by simpa using hV)
    (equation_7_20_solved hP hmr hfoc hc (by norm_num) hx0 hslope hη).1
    (foreignMonopoly_adValorem_dx_solved hP hmr hfoc hc hslope).1

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, from primitives and the equilibrium
condition only: with constant marginal cost `c > 0`, downward-sloping demand and marginal revenue,
and an elasticity `η(x) = -p/(x p')` that rises as imports fall (`η' < 0`), an ad valorem tariff
lowers the foreign price `p* = p/(1 + τ)` and a small tariff raises home welfare. -/
theorem branderSpencer_b_solved {V P dP d2P xp : ℝ → ℝ} {D : Set ℝ} {L c η' : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0)
    (hfoc : ∀ᶠ τ in 𝓝 0, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) (hc : 0 < c)
    (hx0 : 0 < xp 0) (hslope : dP (xp 0) < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' (xp 0)) (hηd : η' < 0)
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    (∃ q < 0, HasDerivAt (fun τ => P (xp τ) / (1 + τ)) q 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L 0 <
        adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L τ := by
  obtain ⟨h1, h2⟩ := equation_7_20_solved hP hmr hfoc hc (by norm_num) hx0 hslope hη
  refine ⟨⟨_, h2.2 hηd, h1⟩, tariff_small_gain_of_deriv_pos
    (adValoremWelfare_deriv_solved hP hmr hfoc hc hx0 hslope hη hV) ?_⟩
  exact mul_pos_of_neg_of_neg (by linarith) (h2.2 hηd)

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, starting from a free-trade
equilibrium `x₀ > 0` only: the path of tariff equilibria exists near free trade. -/
theorem branderSpencer_b_exists {V P dP d2P : ℝ → ℝ} {D : Set ℝ} {L c η' x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P D) (hmr : ∀ x ∈ D, 2 * dP x + x * d2P x < 0) (hx₀ : x₀ ∈ D)
    (h0 : P x₀ + x₀ * dP x₀ = c) (hc : 0 < c) (hpos : 0 < x₀) (hslope : dP x₀ < 0)
    (hη : HasDerivAt (fun x => foreignMonopolyElasticity (P x) x (dP x)) η' x₀) (hηd : η' < 0)
    (hV : HasDerivAt V (-x₀) (P x₀)) :
    ∃ xp : ℝ → ℝ, xp 0 = x₀ ∧
      (∀ᶠ τ in 𝓝 0, xp τ ∈ D ∧ P (xp τ) + xp τ * dP (xp τ) - (1 + τ) * c = 0) ∧
      (∀ᶠ τ in 𝓝 0, ∀ x ∈ D, P x + x * dP x - (1 + τ) * c = 0 → x = xp τ) ∧
      (∃ q < 0, HasDerivAt (fun τ => P (xp τ) / (1 + τ)) q 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L 0 <
        adValoremWelfare V (fun τ => P (xp τ) / (1 + τ)) xp L τ := by
  have hs : HasDerivAt (fun τ : ℝ => (1 + τ) * c) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const c
  obtain ⟨xp, h1, h2, -, h4⟩ := monopolyPath_exists (dCs := fun _ => 0) (d2Cs := fun _ => 0)
    hP (fun x _ => hasDerivAt_const x 0) (fun x hx => by simpa using hmr x hx) hs hx₀
    (by linarith)
  simp only [zero_add] at h2 h4
  subst h1
  obtain ⟨h5, h6⟩ := branderSpencer_b_solved (L := L) hP hmr h2 hc hpos hslope hη hηd hV
  exact ⟨xp, rfl, h2, h4, h5, h6⟩

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, an instance of
`branderSpencer_a_exists`: demand `p(x) = 10 - x`, consumer surplus `V(p) = (10 - p)²/2`, marginal
cost `2`, free-trade sales `4`. -/
theorem branderSpencer_a_exists_example (L : ℝ) :
    ∃ xp : ℝ → ℝ, xp 0 = 4 ∧
      (∀ᶠ t in 𝓝 0, 0 < xp t ∧ 10 - 1 * xp t + xp t * (-1) - (2 + t) = 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - 1 * x) xp L 0 <
          foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - 1 * x) xp L t := by
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-4) (10 - 1 * 4) := by
    refine ((((hasDerivAt_id' (10 - 1 * 4 : ℝ)).const_sub 10).pow 2).div_const 2).congr_deriv ?_
    norm_num
  obtain ⟨xp, h1, h2, -, -, h5⟩ := branderSpencer_a_exists (L := L) (c := 2)
    (smoothDemandOn_linear 10 1 isOpen_Ioi (convex_Ioi 0)) (fun x _ => by norm_num)
    (show (4 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (by norm_num) (by norm_num) hV
  exact ⟨xp, h1, h2, h5⟩

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, an instance of
`branderSpencer_b_exists`: demand `p(x) = 10 - x` (elasticity `(10 - x)/x`, decreasing), marginal
cost `2`, free-trade sales `4`. -/
theorem branderSpencer_b_exists_example (L : ℝ) :
    ∃ xp : ℝ → ℝ, xp 0 = 4 ∧
      (∀ᶠ τ in 𝓝 0, 0 < xp τ ∧ 10 - 1 * xp τ + xp τ * (-1) - (1 + τ) * 2 = 0) ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        adValoremWelfare (fun p => (10 - p) ^ 2 / 2) (fun τ => (10 - 1 * xp τ) / (1 + τ)) xp L 0 <
          adValoremWelfare (fun p => (10 - p) ^ 2 / 2) (fun τ => (10 - 1 * xp τ) / (1 + τ)) xp L
            τ := by
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-4) (10 - 1 * 4) := by
    refine ((((hasDerivAt_id' (10 - 1 * 4 : ℝ)).const_sub 10).pow 2).div_const 2).congr_deriv ?_
    norm_num
  have hη : HasDerivAt (fun x : ℝ => foreignMonopolyElasticity (10 - 1 * x) x (-1)) (-5 / 8) 4 := by
    unfold foreignMonopolyElasticity
    refine ((((hasDerivAt_id' (4 : ℝ)).const_mul 1).const_sub 10).fun_neg.fun_div
      ((hasDerivAt_id' (4 : ℝ)).mul_const (-1)) (by norm_num)).congr_deriv ?_
    norm_num
  obtain ⟨xp, h1, h2, -, -, h5⟩ := branderSpencer_b_exists (L := L) (c := 2)
    (smoothDemandOn_linear 10 1 isOpen_Ioi (convex_Ioi 0)) (fun x _ => by norm_num)
    (show (4 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη
    (by norm_num) hV
  exact ⟨xp, h1, h2, h5⟩

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Small and large country: supply and world prices without assuming differentiability
(Feenstra, Ch. 7, pp. 215–220)

The results of `SmallCountry` and `LargeCountry` with the differentiability (and continuity) of the
supply function `S(p)` and of the world price `p*(t)` proved from primitives.

* `CompetitiveHome`: demand `d` and consumer surplus `V` (`V' = -d`) on an open interval `Q` of
  prices, a cost function with `C'' > 0` on an open interval `D` of outputs, and supply `S(p) ∈ D`
  with price equal to marginal cost, `C'(S(p)) = p`, on `Q`. Nothing is assumed about `S` beyond
  this equation. Instance: `competitiveHome_example`.
* Supply: `competitiveSupply_hasDerivAt` (`S' = 1/C''`, local form), `competitiveSupply_exists`,
  `smallCountry_supply_deriv_solved`, `smallCountry_dm_dp_solved`.
* Small country: `equation_7_4_solved`, `equation_7_4_prime_solved`, `equation_7_5_solved`,
  `smallCountry_unique_critical_solved`, `smallCountry_globalMax_solved` (the optimal tariff is
  zero), with the instance `smallCountry_solved_example`. All hold for tariffs that keep the price
  in `Q`, for example `Q = (0, ∞)`; `Q = ℝ` gives the statements of `SmallCountry`.
* Large country: `largeCountryPath_hasDerivAt`, `largeCountryPath_exists` (reusable: any
  exogenous wedge `s(t)` in `M(p* + s(t)) = X(p*)`), `largeCountry_foreignPrice_deriv_solved`,
  `equation_7_8_solved`, `largeCountry_small_tariff_gain_solved`, and
  `largeCountry_small_tariff_gain_exists` from a free-trade equilibrium only, with the instance
  `largeCountry_solved_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Primitives of a competitive home economy (Feenstra, pp. 213–216) on an open interval `Q` of
prices and an open interval `D` of outputs: demand `d` with derivative `d'`, consumer surplus `V`
with `V' = -d` (7.1), costs `C` with `C' = dC`, `C'' = d2C > 0`, and supply `S` defined by
`C'(S(p)) = p`. -/
structure CompetitiveHome (V C d d' dC d2C S : ℝ → ℝ) (Q D : Set ℝ) : Prop where
  isOpen_prices : IsOpen Q
  convex_prices : Convex ℝ Q
  isOpen_outputs : IsOpen D
  convex_outputs : Convex ℝ D
  surplus : ∀ q ∈ Q, HasDerivAt V (-d q) q
  demand : ∀ q ∈ Q, HasDerivAt d (d' q) q
  cost : ∀ y ∈ D, HasDerivAt C (dC y) y
  marginalCost : ∀ y ∈ D, HasDerivAt dC (d2C y) y
  marginalCost_pos : ∀ y ∈ D, 0 < d2C y
  supply_mem : ∀ q ∈ Q, S q ∈ D
  supply_foc : ∀ q ∈ Q, dC (S q) = q

/-- An instance of `CompetitiveHome` on positive prices and outputs: demand `d(p) = 2/p`, consumer
surplus `V(p) = -2 log p`, costs `C(y) = y²/2`, supply `S(p) = p`. -/
theorem competitiveHome_example :
    CompetitiveHome (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
      (fun q => 2 * -(q ^ 2)⁻¹) (fun y => y) (fun _ => 1) (fun q => q) (Ioi 0) (Ioi 0) where
  isOpen_prices := isOpen_Ioi
  convex_prices := convex_Ioi 0
  isOpen_outputs := isOpen_Ioi
  convex_outputs := convex_Ioi 0
  surplus := fun q hq =>
    ((Real.hasDerivAt_log (ne_of_gt hq)).const_mul (-2)).congr_deriv (by ring)
  demand := fun q hq => (hasDerivAt_inv (ne_of_gt hq)).const_mul 2
  cost := fun y _ => ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by push_cast; ring)
  marginalCost := fun y _ => hasDerivAt_id' y
  marginalCost_pos := fun _ _ => one_pos
  supply_mem := fun _ hq => hq
  supply_foc := fun _ _ => rfl

/-- Feenstra, p. 216 (below (7.5)): price equal to marginal cost near `q`, `C'(S(r)) = r` with
`C'' > 0` on an open interval `D` containing the outputs, makes supply differentiable with
`S'(q) = 1/C''(S(q))`; neither continuity nor differentiability of `S` is assumed. -/
theorem competitiveSupply_hasDerivAt {S dC d2C : ℝ → ℝ} {D : Set ℝ} {q : ℝ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hdC : ∀ y ∈ D, HasDerivAt dC (d2C y) y) (hpos : ∀ y ∈ D, 0 < d2C y)
    (hS : ∀ᶠ r in 𝓝 q, S r ∈ D ∧ dC (S r) = r) : HasDerivAt S (1 / d2C (S q)) q := by
  have hq := hS.self_of_nhds.1
  exact TwoSectorModels.separablePath_hasDerivAt_of_strictMonoOn (hDo.mem_nhds hq)
    (strictMonoOn_of_hasDerivAt_pos hDc hdC hpos) (hS.mono fun _ h => h.1)
    (hS.mono fun _ h => h.2) (hdC _ hq) (hasDerivAt_id' q) (hpos _ hq).ne'

/-- Existence and uniqueness of the supply function: if `C'' > 0` on `D` and marginal cost takes
every price in `Q` on `D`, there is a supply function on `Q` with price equal to marginal cost, and
any two agree on `Q`. -/
theorem competitiveSupply_exists {dC d2C : ℝ → ℝ} {Q D : Set ℝ} (hDc : Convex ℝ D)
    (hdC : ∀ y ∈ D, HasDerivAt dC (d2C y) y) (hpos : ∀ y ∈ D, 0 < d2C y) (hQ : Q ⊆ dC '' D) :
    ∃ S : ℝ → ℝ, (∀ q ∈ Q, S q ∈ D ∧ dC (S q) = q) ∧
      ∀ S₁ : ℝ → ℝ, (∀ q ∈ Q, S₁ q ∈ D ∧ dC (S₁ q) = q) → EqOn S₁ S Q := by
  refine ⟨Function.invFunOn dC D, fun q hq => Function.invFunOn_pos (hQ hq), fun S₁ h₁ q hq => ?_⟩
  have h := Function.invFunOn_pos (hQ hq)
  exact (strictMonoOn_of_hasDerivAt_pos hDc hdC hpos).injOn (h₁ q hq).1 h.1
    ((h₁ q hq).2.trans h.2.symm)

/-- Feenstra, p. 216 (below (7.5)), with the differentiability of supply proved: `S'(p) = 1/C''`. -/
theorem smallCountry_supply_deriv_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {q : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hq : q ∈ Q) :
    HasDerivAt S (1 / d2C (S q)) q :=
  competitiveSupply_hasDerivAt H.isOpen_outputs H.convex_outputs H.marginalCost H.marginalCost_pos
    (Filter.mem_of_superset (H.isOpen_prices.mem_nhds hq) fun r hr =>
      ⟨H.supply_mem r hr, H.supply_foc r hr⟩)

/-- Feenstra, p. 216 (below (7.5)), with the differentiability of supply proved: import demand
`M = d - S` has slope `dm/dp = d'(p) - 1/C''`, negative when `d'(p) ≤ 0`. -/
theorem smallCountry_dm_dp_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {q : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hq : q ∈ Q) :
    HasDerivAt (fun r => d r - S r) (d' q - 1 / d2C (S q)) q ∧
      (d' q ≤ 0 → d' q - 1 / d2C (S q) < 0) := by
  refine ⟨(H.demand q hq).fun_sub (smallCountry_supply_deriv_solved H hq), fun hd => ?_⟩
  have := one_div_pos.2 (H.marginalCost_pos _ (H.supply_mem q hq))
  linarith

/-- Feenstra, (7.8), p. 218, at one tariff `t` and with the differentiability of supply proved: if
the world price has derivative `q` at `t` and the domestic price `p*(t) + t` lies in `Q`, then
`dW/dt = t (dm/dp)(dp/dt) - m dp*/dt` with `dm/dp = d' - 1/C''`. -/
theorem largeCountry_welfare_hasDerivAt {V C d d' dC d2C S pstar : ℝ → ℝ} {Q D : Set ℝ} {L t q : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (ht : pstar t + t ∈ Q)
    (hps : HasDerivAt pstar q t) :
    HasDerivAt (largeCountryWelfare V C d S pstar L)
      (t * (d' (pstar t + t) - 1 / d2C (S (pstar t + t))) * (q + 1) -
        (d (pstar t + t) - S (pstar t + t)) * q) t := by
  have hp : HasDerivAt (fun s => pstar s + s) (q + 1) t := hps.fun_add (hasDerivAt_id' t)
  have hy : HasDerivAt (fun s => S (pstar s + s)) (1 / d2C (S (pstar t + t)) * (q + 1)) t :=
    (smallCountry_supply_deriv_solved H ht).comp (h := fun s => pstar s + s) t hp
  have hm : HasDerivAt (fun s => d (pstar s + s) - S (pstar s + s))
      ((d' (pstar t + t) - 1 / d2C (S (pstar t + t))) * (q + 1)) t :=
    (smallCountry_dm_dp_solved H ht).1.comp (h := fun s => pstar s + s) t hp
  have hV' : HasDerivAt V
      (-((d (pstar t + t) - S (pstar t + t)) + S (pstar t + t))) (pstar t + t) := by
    simpa using H.surplus _ ht
  have h := equation_7_3_tariff (L := L) hV' hps hm hy (H.cost _ (H.supply_mem _ ht))
  rw [H.supply_foc _ ht] at h
  unfold largeCountryWelfare
  refine h.congr_deriv ?_
  ring

/-- Feenstra, (7.4), p. 216, with the differentiability of supply proved: at every tariff that keeps
the price in `Q`, `dW/dt = t (dm/dp)`, `dm/dp = d'(p) - 1/C''(S(p))`, `p = p* + t`. -/
theorem equation_7_4_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar t : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (ht : pstar + t ∈ Q) :
    HasDerivAt (smallCountryWelfare V C d S L pstar)
      (t * (d' (pstar + t) - 1 / d2C (S (pstar + t)))) t := by
  have h := largeCountry_welfare_hasDerivAt (L := L) H ht (hasDerivAt_const t pstar)
  exact h.congr_deriv (by ring)

/-- Feenstra, (7.4′), p. 216, with the differentiability of supply proved: free trade is a critical
point of welfare. -/
theorem equation_7_4_prime_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hp : pstar ∈ Q) :
    HasDerivAt (smallCountryWelfare V C d S L pstar) 0 0 := by
  simpa using equation_7_4_solved (L := L) (pstar := pstar) (t := 0) H (by simpa using hp)

/-- Feenstra, (7.5), p. 216, with the differentiability of supply proved: if `d'` is continuous at
`p*` and `C''` at `S(p*)`, the second derivative of welfare at free trade is
`dm/dp = d'(p*) - 1/C''`, negative when `d'(p*) ≤ 0`. -/
theorem equation_7_5_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hp : pstar ∈ Q) (hd'c : ContinuousAt d' pstar)
    (hd2C : ContinuousAt d2C (S pstar)) :
    HasDerivAt (deriv (smallCountryWelfare V C d S L pstar)) (d' pstar - 1 / d2C (S pstar)) 0 ∧
      (d' pstar ≤ 0 → d' pstar - 1 / d2C (S pstar) < 0) := by
  refine ⟨?_, (smallCountry_dm_dp_solved H hp).2⟩
  have hadd : ContinuousAt (fun t : ℝ => pstar + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), pstar + t ∈ Q :=
    hadd.eventually (by simpa using H.isOpen_prices.mem_nhds hp)
  have hne : d2C (S pstar) ≠ 0 := (H.marginalCost_pos _ (H.supply_mem _ hp)).ne'
  have hg : ContinuousAt (fun q => d' q - 1 / d2C (S q)) pstar :=
    hd'c.sub (continuousAt_const.div (ContinuousAt.comp (g := d2C) hd2C
      (smallCountry_supply_deriv_solved H hp).continuousAt) hne)
  have hg' : ContinuousAt (fun t => d' (pstar + t) - 1 / d2C (S (pstar + t))) 0 :=
    ContinuousAt.comp (g := fun q => d' q - 1 / d2C (S q)) (by simpa using hg) hadd
  have h := smallCountry_hasDerivAt_mul_zero hg'
  simp only [add_zero] at h
  exact h.congr_of_eventuallyEq
    (hev.mono fun t ht => (equation_7_4_solved (L := L) H ht).deriv)

/-- Feenstra, p. 216, from primitives and price = marginal cost only: with `d' ≤ 0`, `t = 0` is the
only critical point of welfare among the tariffs that keep the price in `Q`. -/
theorem smallCountry_unique_critical_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ}
    {L pstar t : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D) (hd' : ∀ q ∈ Q, d' q ≤ 0)
    (ht : pstar + t ∈ Q) :
    deriv (smallCountryWelfare V C d S L pstar) t = 0 ↔ t = 0 := by
  rw [(equation_7_4_solved (L := L) H ht).deriv, mul_eq_zero, or_iff_left]
  exact ((smallCountry_dm_dp_solved H ht).2 (hd' _ ht)).ne

/-- A function whose derivative is `t g(t)` with `g < 0` on a convex set `T` containing `0` has a
strict maximum over `T` at `0`. -/
theorem smallCountry_globalMaxOn_of_deriv {W g : ℝ → ℝ} {T : Set ℝ} (hT : Convex ℝ T)
    (h0 : (0 : ℝ) ∈ T) (hW : ∀ t ∈ T, HasDerivAt W (t * g t) t) (hg : ∀ t ∈ T, g t < 0) {t : ℝ}
    (htT : t ∈ T) (ht : t ≠ 0) : W t < W 0 := by
  have hc : ∀ s ∈ T, ContinuousAt W s := fun s hs => (hW s hs).continuousAt
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hmono : StrictMonoOn W (T ∩ Iic 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (hT.inter (convex_Iic 0))
        (fun s hs => (hc s hs.1).continuousWithinAt)
        (fun s hs => (hW s (interior_subset hs).1).hasDerivWithinAt) fun s hs => ?_
      have hs0 : s < 0 := by
        have := interior_mono inter_subset_right hs
        rwa [interior_Iic] at this
      exact mul_pos_of_neg_of_neg hs0 (hg s (interior_subset hs).1)
    exact hmono ⟨htT, hlt.le⟩ ⟨h0, mem_Iic.2 le_rfl⟩ hlt
  · have hanti : StrictAntiOn W (T ∩ Ici 0) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (hT.inter (convex_Ici 0))
        (fun s hs => (hc s hs.1).continuousWithinAt)
        (fun s hs => (hW s (interior_subset hs).1).hasDerivWithinAt) fun s hs => ?_
      have hs0 : 0 < s := by
        have := interior_mono inter_subset_right hs
        rwa [interior_Ici] at this
      exact mul_neg_of_pos_of_neg hs0 (hg s (interior_subset hs).1)
    exact hanti ⟨h0, mem_Ici.2 le_rfl⟩ ⟨htT, hgt.le⟩ hgt

/-- Feenstra, p. 216, from primitives and price = marginal cost only: the optimal tariff for a small
country is zero. With `d' ≤ 0` and `C'' > 0`, free trade gives strictly higher welfare than any
other tariff (or import subsidy) that keeps the price in `Q`. -/
theorem smallCountry_globalMax_solved {V C d d' dC d2C S : ℝ → ℝ} {Q D : Set ℝ} {L pstar t : ℝ}
    (H : CompetitiveHome V C d d' dC d2C S Q D) (hd' : ∀ q ∈ Q, d' q ≤ 0) (hp : pstar ∈ Q)
    (htQ : pstar + t ∈ Q) (ht : t ≠ 0) :
    smallCountryWelfare V C d S L pstar t < smallCountryWelfare V C d S L pstar 0 := by
  refine smallCountry_globalMaxOn_of_deriv (T := (fun s => pstar + s) ⁻¹' Q)
    (g := fun s => d' (pstar + s) - 1 / d2C (S (pstar + s)))
    (H.convex_prices.translate_preimage_right _) (by simpa using hp)
    (fun s hs => equation_7_4_solved H hs)
    (fun s hs => (smallCountry_dm_dp_solved H hs).2 (hd' _ hs)) htQ ht

/-- Feenstra, p. 216, an instance of `smallCountry_globalMax_solved` on positive prices: demand
`2/p`, consumer surplus `-2 log p`, costs `y²/2`; any tariff `t ≠ 0` with `p* + t > 0` lowers
welfare. -/
theorem smallCountry_solved_example {L pstar t : ℝ} (hp : 0 < pstar) (htQ : 0 < pstar + t)
    (ht : t ≠ 0) :
    smallCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
        (fun q => q) L pstar t <
      smallCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
        (fun q => q) L pstar 0 :=
  smallCountry_globalMax_solved competitiveHome_example
    (fun q _ => by have : 0 ≤ (q ^ 2)⁻¹ := by positivity
                   linarith) hp htQ ht

/-- The excess supply `X(r) - M(r + w)` in the market for imports is strictly increasing in the
world price `r` where `r ∈ E` and `r + w ∈ Q`, when `X' > 0` on `E` and `M' ≤ 0` on `Q`. -/
theorem largeCountry_excessSupply_strictMonoOn {M M' X X' : ℝ → ℝ} {Q E : Set ℝ} (hQc : Convex ℝ Q)
    (hEc : Convex ℝ E) (hM : ∀ r ∈ Q, HasDerivAt M (M' r) r) (hM' : ∀ r ∈ Q, M' r ≤ 0)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (w : ℝ) :
    StrictMonoOn (fun r => X r - M (r + w)) {r | r ∈ E ∧ r + w ∈ Q} := by
  have h1 := strictMonoOn_of_hasDerivAt_pos hEc hX hX'
  have h2 : AntitoneOn M Q := antitoneOn_of_hasDerivWithinAt_nonpos hQc
    (fun x hx => (hM x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hM x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => hM' x (interior_subset hx)
  intro a ha b hb hab
  have := h1 ha.1 hb.1 hab
  have := h2 ha.2 hb.2 (show a + w ≤ b + w by linarith)
  simp only
  linarith

/-- Equilibrium world price with an exogenous wedge `s(t)` between the domestic and the world price
(a specific tariff when `s(t) = t`): if home import demand `M` slopes down on the open interval `Q`,
foreign export supply `X` slopes up on the open interval `E`, and `p*(t) ∈ E` clears the market,
`M(p*(t) + s(t)) = X(p*(t))` with `p*(t) + s(t) ∈ Q`, for `t` near `t₀`, then `p*` is differentiable
and `dp*/dt = M' s'/(X' - M')`. Neither continuity nor differentiability of `p*` is assumed. -/
theorem largeCountryPath_hasDerivAt {M M' X X' s pstar : ℝ → ℝ} {Q E : Set ℝ} {t₀ s' : ℝ}
    (hQo : IsOpen Q) (hQc : Convex ℝ Q) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hM : ∀ r ∈ Q, HasDerivAt M (M' r) r) (hM' : ∀ r ∈ Q, M' r ≤ 0)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (hs : HasDerivAt s s' t₀)
    (hclear : ∀ᶠ t in 𝓝 t₀,
      (pstar t ∈ E ∧ pstar t + s t ∈ Q) ∧ M (pstar t + s t) = X (pstar t)) :
    HasDerivAt pstar (M' (pstar t₀ + s t₀) * s' /
      (X' (pstar t₀) - M' (pstar t₀ + s t₀))) t₀ := by
  obtain ⟨⟨hE0, hQ0⟩, -⟩ := hclear.self_of_nhds
  have hsol : ∀ᶠ t in 𝓝 t₀, pstar t ∈ {r | r ∈ E ∧ r + s t ∈ Q} ∧
      X (pstar t) - M (pstar t + s t) = 0 :=
    hclear.mono fun t ht => ⟨ht.1, by rw [ht.2, sub_self]⟩
  have hnear : ∀ᶠ r in 𝓝 (pstar t₀), r ∈ E ∧ r + s t₀ ∈ Q :=
    (hEo.eventually_mem hE0).and ((continuousAt_id.add continuousAt_const).eventually
      (hQo.mem_nhds hQ0))
  have hc : ContinuousAt pstar t₀ := by
    refine monotonePath_continuousAt (F := fun t r => X r - M (r + s t))
      (D := fun t => {r | r ∈ E ∧ r + s t ∈ Q})
      (Eventually.of_forall fun t =>
        largeCountry_excessSupply_strictMonoOn hQc hEc hM hM' hX hX' (s t)) ?_ ?_ hsol
    · filter_upwards [hnear] with r hr
      filter_upwards [(continuousAt_const.add hs.continuousAt).eventually (hQo.mem_nhds hr.2)]
        with t ht using ⟨hr.1, ht⟩
    · filter_upwards [hnear] with r hr
      exact continuousAt_const.sub (ContinuousAt.comp (g := M) (hM _ hr.2).continuousAt
        (continuousAt_const.add hs.continuousAt))
  have hXd := hX _ hE0
  have hMd := hM _ hQ0
  have h := TwoSectorModels.scalarPath_hasDerivAt (p := pstar)
    (F := fun v : ℝ × ℝ => X v.2 - M (v.2 + s v.1)) (a := -(M' (pstar t₀ + s t₀) * s'))
    (b := X' (pstar t₀) - M' (pstar t₀ + s t₀)) ?_ ?_ ?_ ?_ hc (hsol.mono fun _ h => h.2)
  · exact h.congr_deriv (by rw [neg_div, neg_neg])
  · refine (hXd.differentiableAt.comp (t₀, pstar t₀) differentiableAt_snd).sub ?_
    exact DifferentiableAt.comp (t₀, pstar t₀) (g := M) (f := fun v : ℝ × ℝ => v.2 + s v.1)
      hMd.differentiableAt (differentiableAt_snd.add
        (hs.differentiableAt.comp (t₀, pstar t₀) differentiableAt_fst))
  · exact (hMd.comp (h := fun t => pstar t₀ + s t) t₀ (hs.const_add _)).const_sub (X (pstar t₀))
  · have h2 := hMd.comp (h := fun r => r + s t₀) (pstar t₀) ((hasDerivAt_id' _).add_const _)
    rw [mul_one] at h2
    exact hXd.fun_sub h2
  · have := hX' _ hE0
    have := hM' _ hQ0
    linarith

/-- Existence of the equilibrium world price of `largeCountryPath_hasDerivAt` near an equilibrium
`p₀` at `t₀`, and its uniqueness among the prices in `E` that keep the domestic price in `Q`. -/
theorem largeCountryPath_exists {M M' X X' s : ℝ → ℝ} {Q E : Set ℝ} {t₀ s' p₀ : ℝ}
    (hQo : IsOpen Q) (hQc : Convex ℝ Q) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hM : ∀ r ∈ Q, HasDerivAt M (M' r) r) (hM' : ∀ r ∈ Q, M' r ≤ 0)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (hs : HasDerivAt s s' t₀)
    (hE0 : p₀ ∈ E) (hQ0 : p₀ + s t₀ ∈ Q) (h0 : M (p₀ + s t₀) = X p₀) :
    ∃ pstar : ℝ → ℝ, pstar t₀ = p₀ ∧
      (∀ᶠ t in 𝓝 t₀, (pstar t ∈ E ∧ pstar t + s t ∈ Q) ∧ M (pstar t + s t) = X (pstar t)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ r, r ∈ E → r + s t ∈ Q → M (r + s t) = X r → r = pstar t := by
  have hnear : ∀ᶠ r in 𝓝 p₀, r ∈ E ∧ r + s t₀ ∈ Q :=
    (hEo.eventually_mem hE0).and ((continuousAt_id.add continuousAt_const).eventually
      (hQo.mem_nhds hQ0))
  obtain ⟨p, h1, h2, -, h4⟩ := monotonePath_exists (F := fun t r => X r - M (r + s t))
    (D := fun t => {r | r ∈ E ∧ r + s t ∈ Q}) (t₀ := t₀) (p₀ := p₀)
    (Eventually.of_forall fun t =>
      largeCountry_excessSupply_strictMonoOn hQc hEc hM hM' hX hX' (s t))
    ((continuousAt_snd.eventually (hEo.mem_nhds hE0)).and
      ((continuousAt_snd.add (ContinuousAt.comp (x := (t₀, p₀)) (g := s) hs.continuousAt
        continuousAt_fst)).eventually (hQo.mem_nhds hQ0)))
    (Eventually.of_forall fun t r hr => (ContinuousAt.sub (hX r hr.1).continuousAt
      (ContinuousAt.comp (g := M) (hM _ hr.2).continuousAt
        (continuousAt_id.add continuousAt_const))).continuousWithinAt)
    (by
      filter_upwards [hnear] with r hr
      exact continuousAt_const.sub (ContinuousAt.comp (g := M) (hM _ hr.2).continuousAt
        (continuousAt_const.add hs.continuousAt)))
    (by rw [h0, sub_self])
  exact ⟨p, h1, h2.mono fun t ht => ⟨ht.1, (sub_eq_zero.1 ht.2).symm⟩,
    h4.mono fun t ht r hr1 hr2 hr3 => ht r ⟨hr1, hr2⟩ (by rw [hr3, sub_self])⟩

/-- Feenstra, p. 218 and Figure 7.2, from primitives and market clearing only: with home demand
sloping down, `C'' > 0` and foreign export supply sloping up, the tariff lowers the world price,
`dp*/dt = M'/(X' - M') < 0` with `M' = d' - 1/C''`, and raises the domestic price by less than the
tariff, `0 < dp/dt < 1`. -/
theorem largeCountry_foreignPrice_deriv_solved {V C d d' dC d2C S X X' pstar : ℝ → ℝ}
    {Q D E : Set ℝ} {t₀ : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r)
    (hclear : ∀ᶠ t in 𝓝 t₀, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
      d (pstar t + t) - S (pstar t + t) = X (pstar t)) :
    ∃ q, q = (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀))) /
          (X' (pstar t₀) - (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀)))) ∧
      HasDerivAt pstar q t₀ ∧ q < 0 ∧ 0 < q + 1 ∧ q + 1 < 1 := by
  obtain ⟨⟨hE0, hQ0⟩, -⟩ := hclear.self_of_nhds
  have hneg : ∀ r ∈ Q, d' r - 1 / d2C (S r) < 0 := fun r hr =>
    (smallCountry_dm_dp_solved H hr).2 (hd' r hr)
  have h := largeCountryPath_hasDerivAt (M := fun r => d r - S r)
    (M' := fun r => d' r - 1 / d2C (S r)) (s := fun t => t) H.isOpen_prices H.convex_prices hEo
    hEc (fun r hr => (smallCountry_dm_dp_solved H hr).1) (fun r hr => (hneg r hr).le) hX hX'
    (hasDerivAt_id' t₀) hclear
  simp only [mul_one] at h
  exact ⟨_, rfl, h, largeCountry_foreignPrice_falls (hneg _ hQ0) (hX' _ hE0) rfl⟩

/-- Feenstra, (7.8), p. 218, from primitives and market clearing only:
`dW/dt = t (dm/dp)(dp/dt) - m dp*/dt` with `dm/dp = M' = d' - 1/C''` and
`dp*/dt = M'/(X' - M')`, `dp/dt = 1 + dp*/dt`. -/
theorem equation_7_8_solved {V C d d' dC d2C S X X' pstar : ℝ → ℝ}
    {Q D E : Set ℝ} {L t₀ : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r)
    (hclear : ∀ᶠ t in 𝓝 t₀, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
      d (pstar t + t) - S (pstar t + t) = X (pstar t)) :
    ∃ q, q = (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀))) /
          (X' (pstar t₀) - (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀)))) ∧
      HasDerivAt (largeCountryWelfare V C d S pstar L)
        (t₀ * (d' (pstar t₀ + t₀) - 1 / d2C (S (pstar t₀ + t₀))) * (q + 1) -
          (d (pstar t₀ + t₀) - S (pstar t₀ + t₀)) * q) t₀ := by
  obtain ⟨q, hq, hps, -⟩ := largeCountry_foreignPrice_deriv_solved H hd' hEo hEc hX hX' hclear
  exact ⟨q, hq, largeCountry_welfare_hasDerivAt H hclear.self_of_nhds.1.2 hps⟩

/-- Feenstra, (7.9), p. 219, from primitives and market clearing only: for a large country with
positive imports at free trade, a small tariff lowers the world price and raises welfare. -/
theorem largeCountry_small_tariff_gain_solved {V C d d' dC d2C S X X' pstar : ℝ → ℝ}
    {Q D E : Set ℝ} {L : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r)
    (hclear : ∀ᶠ t in 𝓝 0, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
      d (pstar t + t) - S (pstar t + t) = X (pstar t)) (hm : 0 < X (pstar 0)) :
    (∃ q < 0, HasDerivAt pstar q 0) ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      largeCountryWelfare V C d S pstar L 0 < largeCountryWelfare V C d S pstar L t := by
  obtain ⟨q, -, hps, hq, -⟩ := largeCountry_foreignPrice_deriv_solved H hd' hEo hEc hX hX' hclear
  obtain ⟨⟨-, hQ0⟩, hc0⟩ := hclear.self_of_nhds
  refine ⟨⟨q, hq, hps⟩, tariff_small_gain_of_deriv_pos
    (largeCountry_welfare_hasDerivAt (L := L) H hQ0 hps) ?_⟩
  rw [hc0]
  nlinarith

/-- Feenstra, (7.9), p. 219, starting from a free-trade equilibrium `p₀` only: the equilibrium world
price exists for tariffs near zero (and is unique), falls with the tariff, and a small tariff raises
welfare. -/
theorem largeCountry_small_tariff_gain_exists {V C d d' dC d2C S X X' : ℝ → ℝ}
    {Q D E : Set ℝ} {L p₀ : ℝ} (H : CompetitiveHome V C d d' dC d2C S Q D)
    (hd' : ∀ q ∈ Q, d' q ≤ 0) (hEo : IsOpen E) (hEc : Convex ℝ E)
    (hX : ∀ r ∈ E, HasDerivAt X (X' r) r) (hX' : ∀ r ∈ E, 0 < X' r) (hE0 : p₀ ∈ E) (hQ0 : p₀ ∈ Q)
    (h0 : d p₀ - S p₀ = X p₀) (hm : 0 < X p₀) :
    ∃ pstar : ℝ → ℝ, pstar 0 = p₀ ∧
      (∀ᶠ t in 𝓝 0, (pstar t ∈ E ∧ pstar t + t ∈ Q) ∧
        d (pstar t + t) - S (pstar t + t) = X (pstar t)) ∧
      (∀ᶠ t in 𝓝 0, ∀ r, r ∈ E → r + t ∈ Q → d (r + t) - S (r + t) = X r → r = pstar t) ∧
      (∃ q < 0, HasDerivAt pstar q 0) ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        largeCountryWelfare V C d S pstar L 0 < largeCountryWelfare V C d S pstar L t := by
  obtain ⟨p, h1, h2, h3⟩ := largeCountryPath_exists (M := fun r => d r - S r)
    (M' := fun r => d' r - 1 / d2C (S r)) (s := fun t => t) (t₀ := 0) H.isOpen_prices
    H.convex_prices hEo hEc (fun r hr => (smallCountry_dm_dp_solved H hr).1)
    (fun r hr => ((smallCountry_dm_dp_solved H hr).2 (hd' r hr)).le) hX hX' (hasDerivAt_id' 0) hE0
    (by simpa using hQ0) (by simpa using h0)
  subst h1
  obtain ⟨h4, h5⟩ := largeCountry_small_tariff_gain_solved (L := L) H hd' hEo hEc hX hX' h2 hm
  exact ⟨p, rfl, h2, h3, h4, h5⟩

/-- Feenstra, pp. 218–219, an instance of `largeCountry_small_tariff_gain_exists`: demand `2/p`,
costs `y²/2` (supply `S(p) = p`) and foreign export supply `X(p*) = p*`; the free-trade price is
`1`. -/
theorem largeCountry_solved_example (L : ℝ) :
    ∃ pstar : ℝ → ℝ, pstar 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, 0 < pstar t ∧ 2 * (pstar t + t)⁻¹ - (pstar t + t) = pstar t) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        largeCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
            (fun q => q) pstar L 0 <
          largeCountryWelfare (fun q => -2 * Real.log q) (fun y => y ^ 2 / 2) (fun q => 2 * q⁻¹)
            (fun q => q) pstar L t := by
  obtain ⟨p, h1, h2, -, -, h5⟩ := largeCountry_small_tariff_gain_exists (L := L) (p₀ := 1)
    competitiveHome_example
    (fun q _ => by have : 0 ≤ (q ^ 2)⁻¹ := by positivity
                   linarith) isOpen_Ioi (convex_Ioi 0) (X := fun r => r) (X' := fun _ => 1)
    (fun r _ => hasDerivAt_id' r) (fun _ _ => one_pos) (show (1 : ℝ) ∈ Ioi 0 by simp)
    (show (1 : ℝ) ∈ Ioi 0 by simp) (by norm_num) one_pos
  exact ⟨p, h1, h2.mono fun t ht => ⟨ht.1.1, ht.2⟩, h5⟩

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Cournot duopoly: equilibrium paths without assuming differentiability
(Feenstra, Ch. 7, pp. 224–227)

The comparative statics of `CournotDuopoly` with the differentiability of the reaction curves and of
the equilibrium path `(x(t), y(t))` proved from primitives. Marginal costs may carry any exogenous
differentiable shifters `s₁(t)`, `s₂(t)` (tariffs, or minus subsidies), so that the results can be
reused for export subsidies.

* One firm, given its rival's sales `y(t)`: `cournotReaction_hasDerivAt`, `cournotReaction_exists`;
  `problem_7_3_foreign_solved`, `problem_7_3_home_solved`, `cournotTariff_reaction_shift_solved`.
  Continuity of the reaction curve is derived from the second-order condition.
* Constant marginal costs: `cournotIndustry_hasDerivAt` (total sales), `equation_7_24a_solved`,
  `equation_7_24b_solved`, `cournotConstMC_hasDerivAt`, `cournotConstMC_exists`,
  `problem_7_4_b_constMC_solved`, and the welfare results `cournotTariff_small_tariff_gain_solved`
  and `cournotTariff_small_tariff_gain_exists` (from a free-trade equilibrium only). Continuity of
  the path is derived: total sales solve a strictly monotone equation.
* General costs: `cournotPath_hasDerivAt`, `cournotPath_exists` (implicit function theorem),
  `cournotTariff_totalDiff_solved`, `cournotTariff_totalDiff_exists`, `equation_7_3_prime_solved`,
  `problem_7_4_b_solved`. Here a *given* path is assumed continuous at `t₀` (not differentiable);
  the existence theorem supplies such a path and shows that it is locally the only equilibrium.
* Instances: `cournotTariff_small_tariff_gain_exists_example`,
  `cournotTariff_totalDiff_exists_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- For given rival sales `y`, the second-order condition makes a Cournot firm's marginal profit
strictly decreasing in its own sales `x`, where `x ∈ D` and `x + y ∈ Z`. -/
theorem cournotReaction_strictAntiOn {P dP d2P dCs d2Cs : ℝ → ℝ} {Z D : Set ℝ} {y k : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, x + y ∈ Z → 2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0) :
    StrictAntiOn (fun x => P (x + y) + x * dP (x + y) - (dCs x + k)) {x | x ∈ D ∧ x + y ∈ Z} :=
  strictAntiOn_of_hasDerivAt_neg (hDc.inter (hP.convex.translate_preimage_left y))
    (fun x hx => (cournotTariff_partials (dC := fun _ => 0) (y := y) (hP.hasDeriv _ hx.2)
      (hP.hasDeriv2 _ hx.2) (hdC x hx.1) (hasDerivAt_const _ 0)).1)
    fun x hx => hsoc x hx.1 hx.2

/-- Best response of a Cournot firm along exogenous differentiable paths of its rival's sales
`y(t)` and of a marginal-cost shifter `s(t)`: if the second-order condition holds for own sales in
the open interval `D` and rival sales near `y(t₀)`, and `x(t) ∈ D` solves the first-order condition
near `t₀`, then `x' = [s' - (p' + x p'') y']/(2p' + x p'' - C*'')`. Neither continuity nor
differentiability of `x` is assumed. -/
theorem cournotReaction_hasDerivAt {P dP d2P dCs d2Cs s xp yp : ℝ → ℝ} {Z D : Set ℝ} {t₀ s' y' : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ᶠ y in 𝓝 (yp t₀), ∀ x ∈ D, x + y ∈ Z →
      2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hs : HasDerivAt s s' t₀) (hy : HasDerivAt yp y' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, (xp t ∈ D ∧ xp t + yp t ∈ Z) ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s t) = 0) :
    HasDerivAt xp ((s' - (dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀)) * y') /
      (2 * dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀) - d2Cs (xp t₀))) t₀ := by
  obtain ⟨⟨hD0, hZ0⟩, -⟩ := hfoc.self_of_nhds
  have hnear : ∀ᶠ x in 𝓝 (xp t₀), x ∈ D ∧ x + yp t₀ ∈ Z :=
    (hDo.eventually_mem hD0).and ((continuousAt_id.add continuousAt_const).eventually
      (hP.isOpen.mem_nhds hZ0))
  have hc : ContinuousAt xp t₀ := by
    refine antitonePath_continuousAt
      (F := fun t x => P (x + yp t) + x * dP (x + yp t) - (dCs x + s t))
      (D := fun t => {x | x ∈ D ∧ x + yp t ∈ Z}) ?_ ?_ ?_ hfoc
    · filter_upwards [hy.continuousAt.eventually hsoc] with t ht
      exact cournotReaction_strictAntiOn hP hDc hdC ht
    · filter_upwards [hnear] with x hx
      filter_upwards [(continuousAt_const.add hy.continuousAt).eventually
        (hP.isOpen.mem_nhds hx.2)] with t ht using ⟨hx.1, ht⟩
    · filter_upwards [hnear] with x hx
      have h : ContinuousAt (fun t => x + yp t) t₀ := continuousAt_const.add hy.continuousAt
      have h1 : ContinuousAt (fun t => P (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv _ hx.2).continuousAt h
      have h2 : ContinuousAt (fun t => dP (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv2 _ hx.2).continuousAt h
      exact (h1.add (continuousAt_const.mul h2)).sub (continuousAt_const.add hs.continuousAt)
  have hPd := hP.hasDeriv _ hZ0
  have hdPd := hP.hasDeriv2 _ hZ0
  have hz : DifferentiableAt ℝ (fun v : ℝ × ℝ => v.2 + yp v.1) (t₀, xp t₀) :=
    differentiableAt_snd.add (hy.differentiableAt.comp (t₀, xp t₀) differentiableAt_fst)
  have hyc : HasDerivAt (fun t => xp t₀ + yp t) y' t₀ := hy.const_add _
  have h := TwoSectorModels.scalarPath_hasDerivAt (p := xp)
    (F := fun v : ℝ × ℝ => P (v.2 + yp v.1) + v.2 * dP (v.2 + yp v.1) - (dCs v.2 + s v.1))
    (a := (dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀)) * y' - s')
    (b := 2 * dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀) - d2Cs (xp t₀)) ?_ ?_ ?_
    (hsoc.self_of_nhds _ hD0 hZ0).ne hc (hfoc.mono fun _ h => h.2)
  · exact h.congr_deriv (by rw [← neg_div, neg_sub])
  · exact ((DifferentiableAt.comp (t₀, xp t₀) (g := P) hPd.differentiableAt hz).add
      (differentiableAt_snd.mul (DifferentiableAt.comp (t₀, xp t₀) (g := dP)
        hdPd.differentiableAt hz))).sub
      (((hdC _ hD0).differentiableAt.comp (t₀, xp t₀) differentiableAt_snd).add
        (hs.differentiableAt.comp (t₀, xp t₀) differentiableAt_fst))
  · refine (((hPd.comp (h := fun t => xp t₀ + yp t) t₀ hyc).fun_add
      ((hdPd.comp (h := fun t => xp t₀ + yp t) t₀ hyc).const_mul (xp t₀))).fun_sub
      (hs.const_add (dCs (xp t₀)))).congr_deriv ?_
    ring
  · exact (cournotTariff_partials (dC := fun _ => 0) (t := s t₀) hPd hdPd (hdC _ hD0)
      (hasDerivAt_const _ 0)).1

/-- Existence of the best response path of `cournotReaction_hasDerivAt` near a best response `x₀` at
`t₀`, and its uniqueness among own sales in `D` with total sales in `Z`. -/
theorem cournotReaction_exists {P dP d2P dCs d2Cs s yp : ℝ → ℝ} {Z D : Set ℝ} {t₀ s' y' x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ᶠ y in 𝓝 (yp t₀), ∀ x ∈ D, x + y ∈ Z →
      2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hs : HasDerivAt s s' t₀) (hy : HasDerivAt yp y' t₀) (hD0 : x₀ ∈ D) (hZ0 : x₀ + yp t₀ ∈ Z)
    (h0 : P (x₀ + yp t₀) + x₀ * dP (x₀ + yp t₀) - (dCs x₀ + s t₀) = 0) :
    ∃ xp : ℝ → ℝ, xp t₀ = x₀ ∧
      (∀ᶠ t in 𝓝 t₀, (xp t ∈ D ∧ xp t + yp t ∈ Z) ∧
        P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s t) = 0) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x, x ∈ D → x + yp t ∈ Z →
        P (x + yp t) + x * dP (x + yp t) - (dCs x + s t) = 0 → x = xp t := by
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ D ∧ x + yp t₀ ∈ Z :=
    (hDo.eventually_mem hD0).and ((continuousAt_id.add continuousAt_const).eventually
      (hP.isOpen.mem_nhds hZ0))
  have hanti : ∀ᶠ t in 𝓝 t₀, StrictAntiOn
      (fun x => P (x + yp t) + x * dP (x + yp t) - (dCs x + s t)) {x | x ∈ D ∧ x + yp t ∈ Z} := by
    filter_upwards [hy.continuousAt.eventually hsoc] with t ht
    exact cournotReaction_strictAntiOn hP hDc hdC ht
  obtain ⟨xp, h1, h2, -, h4⟩ := antitonePath_exists
    (F := fun t x => P (x + yp t) + x * dP (x + yp t) - (dCs x + s t))
    (D := fun t => {x | x ∈ D ∧ x + yp t ∈ Z}) (t₀ := t₀) (p₀ := x₀) hanti
    ((continuousAt_snd.eventually (hDo.mem_nhds hD0)).and
      ((continuousAt_snd.add (ContinuousAt.comp (x := (t₀, x₀)) (g := yp) hy.continuousAt
        continuousAt_fst)).eventually (hP.isOpen.mem_nhds hZ0)))
    (Eventually.of_forall fun t x hx => (cournotTariff_partials (dC := fun _ => 0) (t := s t)
      (hP.hasDeriv _ hx.2) (hP.hasDeriv2 _ hx.2) (hdC x hx.1)
      (hasDerivAt_const _ 0)).1.continuousAt.continuousWithinAt)
    (by
      filter_upwards [hnear] with x hx
      have h : ContinuousAt (fun t => x + yp t) t₀ := continuousAt_const.add hy.continuousAt
      have h1 : ContinuousAt (fun t => P (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv _ hx.2).continuousAt h
      have h2 : ContinuousAt (fun t => dP (x + yp t)) t₀ :=
        ContinuousAt.comp (f := fun t => x + yp t) (hP.hasDeriv2 _ hx.2).continuousAt h
      exact (h1.add (continuousAt_const.mul h2)).sub (continuousAt_const.add hs.continuousAt)) h0
  exact ⟨xp, h1, h2, h4.mono fun t ht x hx1 hx2 hx3 => ht x ⟨hx1, hx2⟩ hx3⟩

/-- The slope `-π*ₓᵧ/π*ₓₓ` of a reaction curve is negative iff `π*ₓᵧ < 0`, when `π*ₓₓ < 0`. -/
theorem cournotReaction_slope_neg_iff {sxy sxx : ℝ} (hsxx : sxx < 0) :
    -sxy / sxx < 0 ↔ sxy < 0 := by
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩) <;> linarith
  · exact fun h => Or.inl ⟨neg_pos.2 h, hsxx⟩

/-- Feenstra, Problem 7.3, p. 251 (foreign reaction curve, Figure 7.4), with the differentiability
of the curve proved: if the second-order condition holds for own sales in `D` and rival sales near
`y₀`, the reaction curve `x = r*(y) ∈ D` solving (7.22a) has slope `r*' = -π*ₓᵧ/π*ₓₓ`, negative iff
`p' + x p'' < 0`. -/
theorem problem_7_3_foreign_solved {P dP d2P dCs d2Cs r : ℝ → ℝ} {Z D : Set ℝ} {t y₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ D, x + y ∈ Z → 2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hfoc : ∀ᶠ y in 𝓝 y₀, (r y ∈ D ∧ r y + y ∈ Z) ∧
      P (r y + y) + r y * dP (r y + y) - (dCs (r y) + t) = 0) :
    HasDerivAt r (-(dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀)) /
        (2 * dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀) - d2Cs (r y₀))) y₀ ∧
      (-(dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀)) /
        (2 * dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀) - d2Cs (r y₀)) < 0 ↔
          dP (r y₀ + y₀) + r y₀ * d2P (r y₀ + y₀) < 0) := by
  obtain ⟨⟨hD0, hZ0⟩, -⟩ := hfoc.self_of_nhds
  have h := cournotReaction_hasDerivAt (yp := fun y => y) (s := fun _ => t) hP hDo hDc hdC hsoc
    (hasDerivAt_const y₀ t) (hasDerivAt_id' y₀) hfoc
  exact ⟨h.congr_deriv (by rw [zero_sub, mul_one]),
    cournotReaction_slope_neg_iff (hsoc.self_of_nhds _ hD0 hZ0)⟩

/-- Feenstra, Problem 7.3, p. 251 (home reaction curve, Figure 7.4), with the differentiability of
the curve proved: `y = r(x)` solving (7.22b) has slope `r' = -π_yx/π_yy`, negative iff
`p' + y p'' < 0`. -/
theorem problem_7_3_home_solved {P dP d2P dC d2C r : ℝ → ℝ} {Z D : Set ℝ} {x₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ y ∈ D, HasDerivAt dC (d2C y) y)
    (hsoc : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ D, x + y ∈ Z → 2 * dP (x + y) + y * d2P (x + y) - d2C y < 0)
    (hfoc : ∀ᶠ x in 𝓝 x₀, (r x ∈ D ∧ x + r x ∈ Z) ∧
      P (x + r x) + r x * dP (x + r x) - dC (r x) = 0) :
    HasDerivAt r (-(dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀)) /
        (2 * dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀) - d2C (r x₀))) x₀ ∧
      (-(dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀)) /
        (2 * dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀) - d2C (r x₀)) < 0 ↔
          dP (x₀ + r x₀) + r x₀ * d2P (x₀ + r x₀) < 0) := by
  have h := problem_7_3_foreign_solved (t := 0) (y₀ := x₀) (r := r) hP hDo hDc hdC
    (hsoc.mono fun x h y hy hz => by rw [add_comm y x] at hz ⊢; exact h y hy hz)
    (hfoc.mono fun x h => by rw [add_comm (r x) x, add_zero]; exact h)
  rwa [add_comm (r x₀) x₀] at h

/-- Feenstra, p. 225 (Figure 7.5), with the differentiability of the path proved: for fixed home
sales `y`, the tariff lowers foreign sales, `dx/dt = 1/π*ₓₓ < 0`. -/
theorem cournotTariff_reaction_shift_solved {P dP d2P dCs d2Cs xp : ℝ → ℝ} {Z D : Set ℝ} {y t₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hdC : ∀ x ∈ D, HasDerivAt dCs (d2Cs x) x)
    (hsoc : ∀ x ∈ D, x + y ∈ Z → 2 * dP (x + y) + x * d2P (x + y) - d2Cs x < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, (xp t ∈ D ∧ xp t + y ∈ Z) ∧
      P (xp t + y) + xp t * dP (xp t + y) - (dCs (xp t) + t) = 0) :
    HasDerivAt xp (1 / (2 * dP (xp t₀ + y) + xp t₀ * d2P (xp t₀ + y) - d2Cs (xp t₀))) t₀ ∧
      1 / (2 * dP (xp t₀ + y) + xp t₀ * d2P (xp t₀ + y) - d2Cs (xp t₀)) < 0 := by
  obtain ⟨⟨hD0, hZ0⟩, -⟩ := hfoc.self_of_nhds
  -- the residual demand `x ↦ p(x + y)` of the foreign firm
  have hPy : SmoothDemandOn (fun x => P (x + y)) (fun x => dP (x + y)) (fun x => d2P (x + y))
      {x | x ∈ D ∧ x + y ∈ Z} :=
    { isOpen := hDo.inter (hP.isOpen.preimage (continuous_id.add continuous_const))
      convex := hDc.inter (hP.convex.translate_preimage_left y)
      hasDeriv := fun x hx => by
        have := (hP.hasDeriv _ hx.2).comp x ((hasDerivAt_id' x).add_const y)
        rwa [mul_one] at this
      hasDeriv2 := fun x hx => by
        have := (hP.hasDeriv2 _ hx.2).comp x ((hasDerivAt_id' x).add_const y)
        rwa [mul_one] at this }
  exact equation_7_15_solved hPy (fun x hx => hdC x hx.1) (fun x hx => hsoc x hx.1 hx.2) hfoc

/-- Total sales with constant marginal costs whose sum is any exogenous differentiable path `K(t)`:
if industry marginal revenue satisfies `3p' + zp'' < 0` on the open interval `Z` and `z(t) ∈ Z`
solves the summed first-order condition (7.23), `2p(z) + z p'(z) = K(t)`, then
`dz/dt = K'/(3p' + zp'')`. Neither continuity nor differentiability of `z` is assumed. -/
theorem cournotIndustry_hasDerivAt {P dP d2P K zp : ℝ → ℝ} {Z : Set ℝ} {t₀ K' : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hK : HasDerivAt K K' t₀)
    (hfoc : ∀ᶠ t in 𝓝 t₀, zp t ∈ Z ∧ 2 * P (zp t) + zp t * dP (zp t) = K t) :
    HasDerivAt zp (K' / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀))) t₀ := by
  have hd : ∀ z ∈ Z, HasDerivAt (fun z => 2 * P z + z * dP z) (3 * dP z + z * d2P z) z :=
    fun z hz => (((hP.hasDeriv z hz).const_mul 2).fun_add
      ((hasDerivAt_id' z).fun_mul (hP.hasDeriv2 z hz))).congr_deriv (by ring)
  have hz := hfoc.self_of_nhds.1
  exact TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (hP.isOpen.mem_nhds hz)
    (strictAntiOn_of_hasDerivAt_neg hP.convex hd h3) (hfoc.mono fun _ h => h.1)
    (hfoc.mono fun _ h => h.2) (hd _ hz) hK (h3 _ hz).ne

/-- Feenstra, (7.24a), p. 225, with the differentiability of total sales proved: with constant
marginal costs, `dz/dt = 1/(3p' + zp'') < 0`. -/
theorem equation_7_24a_solved {P dP d2P zp : ℝ → ℝ} {Z : Set ℝ} {t₀ c cs : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, zp t ∈ Z ∧ 2 * P (zp t) + zp t * dP (zp t) - (c + (cs + t)) = 0) :
    HasDerivAt zp (1 / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀))) t₀ ∧
      1 / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀)) < 0 :=
  ⟨cournotIndustry_hasDerivAt hP h3 (((hasDerivAt_id' t₀).const_add cs).const_add c)
    (hfoc.mono fun _ h => ⟨h.1, sub_eq_zero.1 h.2⟩), one_div_neg.2 (h3 _ hfoc.self_of_nhds.1)⟩

/-- Feenstra, (7.24b) and (7.25), p. 226, with the differentiability of total sales proved: the
import price moves by `dp/dt = p'/(3p' + zp'')`, which is below one iff `2p' + zp'' < 0`. -/
theorem equation_7_24b_solved {P dP d2P zp : ℝ → ℝ} {Z : Set ℝ} {t₀ c cs : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, zp t ∈ Z ∧ 2 * P (zp t) + zp t * dP (zp t) - (c + (cs + t)) = 0) :
    HasDerivAt (fun t => P (zp t)) (dP (zp t₀) / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀))) t₀ ∧
      (dP (zp t₀) / (3 * dP (zp t₀) + zp t₀ * d2P (zp t₀)) < 1 ↔
        2 * dP (zp t₀) + zp t₀ * d2P (zp t₀) < 0) := by
  have hz := hfoc.self_of_nhds.1
  exact ⟨equation_7_24b (hfoc.mono fun _ h => h.2) (equation_7_24a_solved hP h3 hfoc).1
    (hP.hasDeriv _ hz) (hP.hasDeriv2 _ hz) (h3 _ hz).ne, equation_7_25 (h3 _ hz)⟩

/-- Cournot equilibrium path with constant marginal costs that are any exogenous differentiable
paths, `k*(t)` for the foreign firm and `k(t)` for the home firm (including tariffs or minus
subsidies): if `3p' + zp'' < 0` on the open interval `Z`, `p' < 0` at the equilibrium, total sales
lie in `Z` and both first-order conditions hold near `t₀`, then, with `z' = (k*' + k')/(3p' +
zp'')`, `x' = [k*' - (p' + xp'') z']/p'` and `y' = [k' - (p' + yp'') z']/p'`. Neither continuity
nor differentiability of `x`, `y` is assumed. -/
theorem cournotConstMC_hasDerivAt {P dP d2P ks kh xp yp : ℝ → ℝ} {Z : Set ℝ} {t₀ ks' kh' : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hks : HasDerivAt ks ks' t₀) (hkh : HasDerivAt kh kh' t₀) (hslope : dP (xp t₀ + yp t₀) < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t + yp t ∈ Z ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - ks t = 0 ∧
      P (xp t + yp t) + yp t * dP (xp t + yp t) - kh t = 0) :
    ∃ z', z' = (ks' + kh') / (3 * dP (xp t₀ + yp t₀) + (xp t₀ + yp t₀) * d2P (xp t₀ + yp t₀)) ∧
      HasDerivAt (fun t => xp t + yp t) z' t₀ ∧
      HasDerivAt xp ((ks' - (dP (xp t₀ + yp t₀) + xp t₀ * d2P (xp t₀ + yp t₀)) * z') /
        dP (xp t₀ + yp t₀)) t₀ ∧
      HasDerivAt yp ((kh' - (dP (xp t₀ + yp t₀) + yp t₀ * d2P (xp t₀ + yp t₀)) * z') /
        dP (xp t₀ + yp t₀)) t₀ := by
  obtain ⟨hZ0, -, -⟩ := hfoc.self_of_nhds
  have hz := cournotIndustry_hasDerivAt (zp := fun t => xp t + yp t) hP h3 (hks.fun_add hkh)
    (hfoc.mono fun t h => ⟨h.1, by linear_combination h.2.1 + h.2.2⟩)
  set z' := (ks' + kh') / (3 * dP (xp t₀ + yp t₀) + (xp t₀ + yp t₀) * d2P (xp t₀ + yp t₀))
  have hPz : HasDerivAt (fun t => P (xp t + yp t)) (dP (xp t₀ + yp t₀) * z') t₀ :=
    (hP.hasDeriv _ hZ0).comp (h := fun t => xp t + yp t) t₀ hz
  have hdPz : HasDerivAt (fun t => dP (xp t + yp t)) (d2P (xp t₀ + yp t₀) * z') t₀ :=
    (hP.hasDeriv2 _ hZ0).comp (h := fun t => xp t + yp t) t₀ hz
  have hne : ∀ᶠ t in 𝓝 t₀, dP (xp t + yp t) ≠ 0 := hdPz.continuousAt.eventually_ne hslope.ne
  -- one firm's sales, `w = (k - p(z))/p'(z)`
  have key : ∀ {w k : ℝ → ℝ} {k' : ℝ}, HasDerivAt k k' t₀ →
      (∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + w t * dP (xp t + yp t) - k t = 0) →
      HasDerivAt w ((k' - (dP (xp t₀ + yp t₀) + w t₀ * d2P (xp t₀ + yp t₀)) * z') /
        dP (xp t₀ + yp t₀)) t₀ := by
    intro w k k' hk hw
    have h := (hk.fun_sub hPz).fun_div hdPz hslope.ne
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hw, hne] with t h1 h2
      rw [eq_div_iff h2]
      linarith
    · have h0 : k t₀ - P (xp t₀ + yp t₀) = w t₀ * dP (xp t₀ + yp t₀) := by
        linarith [hw.self_of_nhds]
      rw [h0]
      have := hslope.ne
      field_simp
      ring
  exact ⟨z', rfl, hz, key hks (hfoc.mono fun _ h => h.2.1), key hkh (hfoc.mono fun _ h => h.2.2)⟩

/-- Existence of the Cournot equilibrium path of `cournotConstMC_hasDerivAt` near an equilibrium
`(x₀, y₀)` at `t₀`, and its uniqueness among pairs with total sales in `Z`. Only the
differentiability of `p'` is used, not its continuous differentiability. -/
theorem cournotConstMC_exists {P dP d2P ks kh : ℝ → ℝ} {Z : Set ℝ} {t₀ ks' kh' x₀ y₀ : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0)
    (hslope : ∀ z ∈ Z, dP z < 0) (hks : HasDerivAt ks ks' t₀) (hkh : HasDerivAt kh kh' t₀)
    (hZ0 : x₀ + y₀ ∈ Z) (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) - ks t₀ = 0)
    (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) - kh t₀ = 0) :
    ∃ xp yp : ℝ → ℝ, xp t₀ = x₀ ∧ yp t₀ = y₀ ∧
      (∀ᶠ t in 𝓝 t₀, xp t + yp t ∈ Z ∧
        P (xp t + yp t) + xp t * dP (xp t + yp t) - ks t = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - kh t = 0) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x y, x + y ∈ Z → P (x + y) + x * dP (x + y) - ks t = 0 →
        P (x + y) + y * dP (x + y) - kh t = 0 → x = xp t ∧ y = yp t := by
  have hd : ∀ z ∈ Z, HasDerivAt (fun z => 2 * P z + z * dP z) (3 * dP z + z * d2P z) z :=
    fun z hz => (((hP.hasDeriv z hz).const_mul 2).fun_add
      ((hasDerivAt_id' z).fun_mul (hP.hasDeriv2 z hz))).congr_deriv (by ring)
  obtain ⟨zp, h1, h2, -, h4⟩ := separableAntitonePath_exists hP.isOpen
    (strictAntiOn_of_hasDerivAt_neg hP.convex hd h3)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt) hZ0 (s := fun t => ks t + kh t)
    (by linear_combination ha + hb) (hd _ hZ0) (h3 _ hZ0).ne (hks.fun_add hkh)
  have hsum : ∀ t, zp t - (kh t - P (zp t)) / dP (zp t) + (kh t - P (zp t)) / dP (zp t) = zp t :=
    fun t => by ring
  have hy0 : (kh t₀ - P (zp t₀)) / dP (zp t₀) = y₀ := by
    rw [h1, div_eq_iff (hslope _ hZ0).ne]
    linarith
  refine ⟨fun t => zp t - (kh t - P (zp t)) / dP (zp t), fun t => (kh t - P (zp t)) / dP (zp t),
    ?_, hy0, ?_, ?_⟩
  · simp only [hy0]
    rw [h1, add_sub_cancel_right]
  · filter_upwards [h2] with t ht
    have hne := (hslope _ ht.1).ne
    have hy : (kh t - P (zp t)) / dP (zp t) * dP (zp t) = kh t - P (zp t) :=
      div_mul_cancel₀ _ hne
    simp only [hsum]
    refine ⟨ht.1, ?_, ?_⟩
    · linear_combination ht.2 - hy
    · linear_combination hy
  · filter_upwards [h4] with t ht x y hz hx hy
    have e : x + y = zp t := ht _ hz (by linear_combination hx + hy)
    have hne := (hslope _ hz).ne
    rw [← e]
    have hy' : y = (kh t - P (x + y)) / dP (x + y) := by
      rw [eq_div_iff hne]
      linarith
    exact ⟨by rw [← hy']; ring, hy'⟩

/-- Feenstra, pp. 226–227, from primitives and the first-order conditions only: under Cournot
duopoly with constant marginal costs `c`, `c*`, demand and industry marginal revenue sloping down on
the range `Z` of total sales (`p' < 0`, `2p' + zp'' < 0`, (7.25)), and `p' + y p'' < 0` at free
trade, the tariff lowers the foreign price `p - t`, raises home sales, and a small tariff raises
home welfare. -/
theorem cournotTariff_small_tariff_gain_solved {V C P dP d2P xp yp : ℝ → ℝ} {Z : Set ℝ}
    {L c cs : ℝ} (hP : SmoothDemandOn P dP d2P Z) (hslope : ∀ z ∈ Z, dP z < 0)
    (h725 : ∀ z ∈ Z, 2 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 0, xp t + yp t ∈ Z ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (cs + t) = 0 ∧
      P (xp t + yp t) + yp t * dP (xp t + yp t) - c = 0)
    (hC : HasDerivAt C c (yp 0)) (hV : HasDerivAt V (-(xp 0 + yp 0)) (P (xp 0 + yp 0)))
    (hmr : dP (xp 0 + yp 0) + yp 0 * d2P (xp 0 + yp 0) < 0) (hx0 : 0 < xp 0) (hy0 : 0 < yp 0) :
    (∃ q < 0, HasDerivAt (fun t => P (xp t + yp t) - t) q 0) ∧ (∃ y' > 0, HasDerivAt yp y' 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, cournotWelfare V C P xp yp L 0 < cournotWelfare V C P xp yp L t := by
  have hZ0 := hfoc.self_of_nhds.1
  obtain ⟨z', -, -, hx, hy⟩ := cournotConstMC_hasDerivAt (ks := fun t => cs + t) (kh := fun _ => c)
    hP (fun z hz => by linarith [hslope z hz, h725 z hz]) ((hasDerivAt_id' (0 : ℝ)).const_add cs)
    (hasDerivAt_const 0 c) (hslope _ hZ0) hfoc
  obtain ⟨h1, h2, h3⟩ := cournotTariff_small_tariff_gain (L := L) (hfoc.mono fun _ h => h.2.1)
    (hfoc.mono fun _ h => h.2.2) hx hy (hP.hasDeriv _ hZ0) (hP.hasDeriv2 _ hZ0) hC hV
    (hslope _ hZ0) (h725 _ hZ0) hmr hx0 hy0
  exact ⟨⟨_, sub_neg.2 h1, ((hP.hasDeriv _ hZ0).comp (h := fun t => xp t + yp t) 0
    (hx.fun_add hy)).fun_sub (hasDerivAt_id' 0)⟩, ⟨_, h2, hy⟩, h3⟩

/-- Feenstra, pp. 226–227, starting from a free-trade Cournot equilibrium `x₀, y₀ > 0` only: the
path of tariff equilibria exists near free trade (and is unique with total sales in `Z`), the
foreign price falls, home sales rise, and a small tariff raises home welfare. -/
theorem cournotTariff_small_tariff_gain_exists {V C P dP d2P : ℝ → ℝ} {Z : Set ℝ}
    {L c cs x₀ y₀ : ℝ} (hP : SmoothDemandOn P dP d2P Z) (hslope : ∀ z ∈ Z, dP z < 0)
    (h725 : ∀ z ∈ Z, 2 * dP z + z * d2P z < 0) (hZ0 : x₀ + y₀ ∈ Z)
    (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) = cs) (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) = c)
    (hC : HasDerivAt C c y₀) (hV : HasDerivAt V (-(x₀ + y₀)) (P (x₀ + y₀)))
    (hmr : dP (x₀ + y₀) + y₀ * d2P (x₀ + y₀) < 0) (hx0 : 0 < x₀) (hy0 : 0 < y₀) :
    ∃ xp yp : ℝ → ℝ, xp 0 = x₀ ∧ yp 0 = y₀ ∧
      (∀ᶠ t in 𝓝 0, xp t + yp t ∈ Z ∧
        P (xp t + yp t) + xp t * dP (xp t + yp t) - (cs + t) = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - c = 0) ∧
      (∀ᶠ t in 𝓝 0, ∀ x y, x + y ∈ Z → P (x + y) + x * dP (x + y) - (cs + t) = 0 →
        P (x + y) + y * dP (x + y) - c = 0 → x = xp t ∧ y = yp t) ∧
      (∃ q < 0, HasDerivAt (fun t => P (xp t + yp t) - t) q 0) ∧ (∃ y' > 0, HasDerivAt yp y' 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, cournotWelfare V C P xp yp L 0 < cournotWelfare V C P xp yp L t := by
  obtain ⟨xp, yp, h1, h2, h3, h4⟩ := cournotConstMC_exists (t₀ := 0) (ks := fun t => cs + t)
    (kh := fun _ => c) hP (fun z hz => by linarith [hslope z hz, h725 z hz]) hslope
    ((hasDerivAt_id' (0 : ℝ)).const_add cs) (hasDerivAt_const 0 c) hZ0 (by linarith)
    (by linarith)
  subst h1 h2
  obtain ⟨h5, h6, h7⟩ := cournotTariff_small_tariff_gain_solved (L := L) hP hslope h725 h3 hC hV
    hmr hx0 hy0
  exact ⟨xp, yp, rfl, rfl, h3, h4, h5, h6, h7⟩

/-- Feenstra, Problem 7.4(b), p. 251, with constant marginal costs, from primitives and the
first-order conditions only: under the demand conditions of `cournotTariff_small_tariff_gain_solved`
(at any tariff `t₀`) and `y > 0`, home profits `y p - C(y)` rise with the tariff. -/
theorem problem_7_4_b_constMC_solved {C P dP d2P xp yp : ℝ → ℝ} {Z : Set ℝ} {t₀ c cs : ℝ}
    (hP : SmoothDemandOn P dP d2P Z) (hslope : ∀ z ∈ Z, dP z < 0)
    (h725 : ∀ z ∈ Z, 2 * dP z + z * d2P z < 0)
    (hfoc : ∀ᶠ t in 𝓝 t₀, xp t + yp t ∈ Z ∧
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (cs + t) = 0 ∧
      P (xp t + yp t) + yp t * dP (xp t + yp t) - c = 0)
    (hC : HasDerivAt C c (yp t₀)) (hmr : dP (xp t₀ + yp t₀) + yp t₀ * d2P (xp t₀ + yp t₀) < 0)
    (hy0 : 0 < yp t₀) :
    ∃ v > 0, HasDerivAt (fun t => cournotHomeProfit P C (xp t) (yp t)) v t₀ := by
  obtain ⟨hZ0, -, hb0⟩ := hfoc.self_of_nhds
  have h3 : ∀ z ∈ Z, 3 * dP z + z * d2P z < 0 := fun z hz => by linarith [hslope z hz, h725 z hz]
  obtain ⟨z', hz', -, hx, hy⟩ := cournotConstMC_hasDerivAt (ks := fun t => cs + t)
    (kh := fun _ => c) hP h3 ((hasDerivAt_id' t₀).const_add cs)
    (hasDerivAt_const t₀ c) (hslope _ hZ0) hfoc
  obtain ⟨h1, h2⟩ := problem_7_4_b hx hy (hP.hasDeriv _ hZ0) hC hb0
  refine ⟨_, h2 hy0 (hslope _ hZ0) ?_, h1⟩
  have hs := hslope _ hZ0
  have h3' := h3 _ hZ0
  set p' := dP (xp t₀ + yp t₀)
  set p'' := d2P (xp t₀ + yp t₀)
  refine div_neg_of_pos_of_neg ?_ hs
  have e : 1 - (p' + xp t₀ * p'') * z' =
      (2 * p' + yp t₀ * p'') / (3 * p' + (xp t₀ + yp t₀) * p'') := by
    rw [hz', add_zero, eq_div_iff h3'.ne, sub_mul, mul_one_div, div_mul_cancel₀ _ h3'.ne]
    ring
  rw [e]
  exact div_pos_of_neg_of_neg (by linarith) h3'

/-- The first-order conditions (7.22a,b) as functions of `(x, y)`: their derivatives have the
entries `π*ₓₓ`, `π*ₓᵧ` and `π_yx`, `π_yy` of `cournotTariff_partials`. -/
theorem cournot_marginalProfit_hasFDerivAt {P dP dCs dC : ℝ → ℝ} {x y p'' cs'' c'' : ℝ}
    (hP : HasDerivAt P (dP (x + y)) (x + y)) (hdP : HasDerivAt dP p'' (x + y))
    (hdCs : HasDerivAt dCs cs'' x) (hdC : HasDerivAt dC c'' y) :
    HasFDerivAt (fun v : ℝ × ℝ => P (v.1 + v.2) + v.1 * dP (v.1 + v.2) - dCs v.1)
        ((2 * dP (x + y) + x * p'' - cs'') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (dP (x + y) + x * p'') • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) ∧
      HasFDerivAt (fun v : ℝ × ℝ => P (v.1 + v.2) + v.2 * dP (v.1 + v.2) - dC v.2)
        ((dP (x + y) + y * p'') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * dP (x + y) + y * p'' - c'') • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  have hz := h1.fun_add h2
  have hPz := hP.comp_hasFDerivAt (x, y) hz
  have hdPz := hdP.comp_hasFDerivAt (x, y) hz
  constructor
  · refine ((hPz.fun_add (h1.fun_mul hdPz)).fun_sub
      (hdCs.comp_hasFDerivAt (x, y) h1)).congr_fderiv ?_
    ext
    · simp
      ring
    · simp
  · refine ((hPz.fun_add (h2.fun_mul hdPz)).fun_sub
      (hdC.comp_hasFDerivAt (x, y) h2)).congr_fderiv ?_
    ext
    · simp
    · simp
      ring

/-- Cournot equilibrium path with general costs and exogenous differentiable shifters `s₁(t)`,
`s₂(t)` of the foreign and home marginal cost: if the path `(x(t), y(t))` is continuous at `t₀`,
solves both first-order conditions near `t₀`, and `Δ = π*ₓₓπ_yy - π*ₓᵧπ_yx ≠ 0`, then it is
differentiable at `t₀` with `x' = (π_yy s₁' - π*ₓᵧ s₂')/Δ` and `y' = (π*ₓₓ s₂' - π_yx s₁')/Δ`. -/
theorem cournotPath_hasDerivAt {P dP dCs dC s₁ s₂ xp yp : ℝ → ℝ} {t₀ s₁' s₂' p'' cs'' c'' : ℝ}
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hdC : HasDerivAt dC c'' (yp t₀)) (hs₁ : HasDerivAt s₁ s₁' t₀) (hs₂ : HasDerivAt s₂ s₂' t₀)
    (hΔ : (2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') *
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') -
      (dP (xp t₀ + yp t₀) + xp t₀ * p'') * (dP (xp t₀ + yp t₀) + yp t₀ * p'') ≠ 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hfa : ∀ᶠ t in 𝓝 t₀,
      P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s₁ t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀,
      P (xp t + yp t) + yp t * dP (xp t + yp t) - (dC (yp t) + s₂ t) = 0) :
    HasDerivAt xp (((2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') * s₁' -
        (dP (xp t₀ + yp t₀) + xp t₀ * p'') * s₂') /
      ((2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') *
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') -
      (dP (xp t₀ + yp t₀) + xp t₀ * p'') * (dP (xp t₀ + yp t₀) + yp t₀ * p''))) t₀ ∧
    HasDerivAt yp (((2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') * s₂' -
        (dP (xp t₀ + yp t₀) + yp t₀ * p'') * s₁') /
      ((2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') *
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') -
      (dP (xp t₀ + yp t₀) + xp t₀ * p'') * (dP (xp t₀ + yp t₀) + yp t₀ * p''))) t₀ := by
  obtain ⟨h1, h2⟩ := cournot_marginalProfit_hasFDerivAt hP hdP hdCs hdC
  exact TwoSectorModels.separablePair_hasDerivAt h1 h2 hs₁ hs₂ hΔ hx hy
    (hfa.mono fun t h => by linear_combination h) (hfb.mono fun t h => by linear_combination h)

/-- Existence of the Cournot equilibrium path with general costs (implicit function theorem): if
`p`, `p'`, `C*'`, `C'` are continuously differentiable at an equilibrium `(x₀, y₀)` at `t₀` with `Δ
≠ 0`, there is a path of equilibria through `(x₀, y₀)`, differentiable at `t₀` with the derivatives
of `cournotPath_hasDerivAt`, and near `(t₀, x₀, y₀)` there are no other equilibria. The shifters
need only be differentiable at `t₀`. -/
theorem cournotPath_exists {P dP dCs dC s₁ s₂ : ℝ → ℝ} {t₀ s₁' s₂' p'' cs'' c'' x₀ y₀ : ℝ}
    (hPC : ContDiffAt ℝ 1 P (x₀ + y₀)) (hdPC : ContDiffAt ℝ 1 dP (x₀ + y₀))
    (hdCsC : ContDiffAt ℝ 1 dCs x₀) (hdCC : ContDiffAt ℝ 1 dC y₀)
    (hP : HasDerivAt P (dP (x₀ + y₀)) (x₀ + y₀)) (hdP : HasDerivAt dP p'' (x₀ + y₀))
    (hdCs : HasDerivAt dCs cs'' x₀) (hdC : HasDerivAt dC c'' y₀)
    (hs₁ : HasDerivAt s₁ s₁' t₀) (hs₂ : HasDerivAt s₂ s₂' t₀)
    (hΔ : (2 * dP (x₀ + y₀) + x₀ * p'' - cs'') * (2 * dP (x₀ + y₀) + y₀ * p'' - c'') -
      (dP (x₀ + y₀) + x₀ * p'') * (dP (x₀ + y₀) + y₀ * p'') ≠ 0)
    (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) - (dCs x₀ + s₁ t₀) = 0)
    (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) - (dC y₀ + s₂ t₀) = 0) :
    ∃ xp yp : ℝ → ℝ, xp t₀ = x₀ ∧ yp t₀ = y₀ ∧ ContinuousAt xp t₀ ∧ ContinuousAt yp t₀ ∧
      (∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + s₁ t) = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - (dC (yp t) + s₂ t) = 0) ∧
      ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (t₀, x₀, y₀),
        (P (v.2.1 + v.2.2) + v.2.1 * dP (v.2.1 + v.2.2) - (dCs v.2.1 + s₁ v.1) = 0 ∧
          P (v.2.1 + v.2.2) + v.2.2 * dP (v.2.1 + v.2.2) - (dC v.2.2 + s₂ v.1) = 0) ↔
        v.2 = (xp v.1, yp v.1) := by
  obtain ⟨h1, h2⟩ := cournot_marginalProfit_hasFDerivAt hP hdP hdCs hdC
  have hz : ContDiffAt ℝ 1 (fun v : ℝ × ℝ => v.1 + v.2) (x₀, y₀) :=
    contDiffAt_fst.add contDiffAt_snd
  have hPz := ContDiffAt.comp (x₀, y₀) (g := P) hPC hz
  have hdPz := ContDiffAt.comp (x₀, y₀) (g := dP) hdPC hz
  obtain ⟨X, Y, hX0, hY0, hXC, hYC, -, -, hsol, hiff⟩ := TwoSectorModels.separablePair_exists
    one_ne_zero (s₀ := (s₁ t₀, s₂ t₀))
    (φ₁ := fun v : ℝ × ℝ => P (v.1 + v.2) + v.1 * dP (v.1 + v.2) - dCs v.1)
    (φ₂ := fun v : ℝ × ℝ => P (v.1 + v.2) + v.2 * dP (v.1 + v.2) - dC v.2)
    ((hPz.add (contDiffAt_fst.mul hdPz)).sub (ContDiffAt.comp (x₀, y₀) (g := dCs) hdCsC
      contDiffAt_fst))
    ((hPz.add (contDiffAt_snd.mul hdPz)).sub (ContDiffAt.comp (x₀, y₀) (g := dC) hdCC
      contDiffAt_snd)) h1 h2 (by linear_combination ha) (by linear_combination hb) hΔ
  have hs : ContinuousAt (fun t => (s₁ t, s₂ t)) t₀ := hs₁.continuousAt.prodMk hs₂.continuousAt
  refine ⟨fun t => X (s₁ t, s₂ t), fun t => Y (s₁ t, s₂ t), hX0, hY0,
    ContinuousAt.comp (g := X) hXC.continuousAt hs, ContinuousAt.comp (g := Y) hYC.continuousAt hs,
    ?_, ?_⟩
  · filter_upwards [hs.eventually hsol] with t ht
    exact ⟨by linear_combination ht.1, by linear_combination ht.2⟩
  · have hc : ContinuousAt (fun v : ℝ × ℝ × ℝ => ((s₁ v.1, s₂ v.1), v.2)) (t₀, x₀, y₀) :=
      (ContinuousAt.comp (g := fun t => (s₁ t, s₂ t)) hs continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [hc.eventually hiff] with v hv
    rw [← hv]
    constructor
    · rintro ⟨k1, k2⟩
      exact ⟨by linear_combination k1, by linear_combination k2⟩
    · rintro ⟨k1, k2⟩
      exact ⟨by linear_combination k1, by linear_combination k2⟩

/-- Feenstra, p. 225 (movement from C to D) and Problem 7.4(a), with general costs and the path's
differentiability proved: along a continuous path of Cournot equilibria with `π_yy < 0` and
stability `Δ > 0`, `dx/dt = π_yy/Δ < 0`, and `dy/dt = -π_yx/Δ` is positive iff `p' + y p'' < 0`. -/
theorem cournotTariff_totalDiff_solved {P dP dCs dC xp yp : ℝ → ℝ}
    {t₀ p'' cs'' c'' sxx sxy syx syy : ℝ}
    (hfa : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hdC : HasDerivAt dC c'' (yp t₀))
    (hsxx : sxx = 2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'')
    (hsxy : sxy = dP (xp t₀ + yp t₀) + xp t₀ * p'')
    (hsyx : syx = dP (xp t₀ + yp t₀) + yp t₀ * p'')
    (hsyy : syy = 2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') (hsoc : syy < 0)
    (hΔ : 0 < sxx * syy - sxy * syx) :
    HasDerivAt xp (syy / (sxx * syy - sxy * syx)) t₀ ∧ syy / (sxx * syy - sxy * syx) < 0 ∧
      HasDerivAt yp (-syx / (sxx * syy - sxy * syx)) t₀ ∧
      (0 < -syx / (sxx * syy - sxy * syx) ↔ syx < 0) := by
  have h := cournotPath_hasDerivAt (s₁ := fun t => t) (s₂ := fun _ => 0) hP hdP hdCs hdC
    (hasDerivAt_id' t₀) (hasDerivAt_const t₀ 0)
    (by rw [← hsxx, ← hsxy, ← hsyx, ← hsyy]; exact hΔ.ne') hx hy hfa
    (hfb.mono fun t h => by linear_combination h)
  rw [← hsxx, ← hsxy, ← hsyx, ← hsyy] at h
  exact ⟨h.1.congr_deriv (by ring), div_neg_of_neg_of_pos hsoc hΔ, h.2.congr_deriv (by ring),
    problem_7_4_a rfl hΔ⟩

/-- Feenstra, p. 225, starting from one Cournot equilibrium `(x₀, y₀)` at the tariff `t₀`, general
costs: with `p`, `p'`, `C*'`, `C'` continuously differentiable there, `π_yy < 0` and stability
`Δ > 0`, a path of equilibria exists near `t₀`, is locally unique, and has the comparative statics
of `cournotTariff_totalDiff_solved`. -/
theorem cournotTariff_totalDiff_exists {P dP dCs dC : ℝ → ℝ}
    {t₀ p'' cs'' c'' x₀ y₀ sxx sxy syx syy : ℝ}
    (hPC : ContDiffAt ℝ 1 P (x₀ + y₀)) (hdPC : ContDiffAt ℝ 1 dP (x₀ + y₀))
    (hdCsC : ContDiffAt ℝ 1 dCs x₀) (hdCC : ContDiffAt ℝ 1 dC y₀)
    (hP : HasDerivAt P (dP (x₀ + y₀)) (x₀ + y₀)) (hdP : HasDerivAt dP p'' (x₀ + y₀))
    (hdCs : HasDerivAt dCs cs'' x₀) (hdC : HasDerivAt dC c'' y₀)
    (ha : P (x₀ + y₀) + x₀ * dP (x₀ + y₀) - (dCs x₀ + t₀) = 0)
    (hb : P (x₀ + y₀) + y₀ * dP (x₀ + y₀) - dC y₀ = 0)
    (hsxx : sxx = 2 * dP (x₀ + y₀) + x₀ * p'' - cs'') (hsxy : sxy = dP (x₀ + y₀) + x₀ * p'')
    (hsyx : syx = dP (x₀ + y₀) + y₀ * p'') (hsyy : syy = 2 * dP (x₀ + y₀) + y₀ * p'' - c'')
    (hsoc : syy < 0) (hΔ : 0 < sxx * syy - sxy * syx) :
    ∃ xp yp : ℝ → ℝ, xp t₀ = x₀ ∧ yp t₀ = y₀ ∧
      (∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0 ∧
        P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0) ∧
      (∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (t₀, x₀, y₀),
        (P (v.2.1 + v.2.2) + v.2.1 * dP (v.2.1 + v.2.2) - (dCs v.2.1 + v.1) = 0 ∧
          P (v.2.1 + v.2.2) + v.2.2 * dP (v.2.1 + v.2.2) - dC v.2.2 = 0) ↔
        v.2 = (xp v.1, yp v.1)) ∧
      HasDerivAt xp (syy / (sxx * syy - sxy * syx)) t₀ ∧ syy / (sxx * syy - sxy * syx) < 0 ∧
      HasDerivAt yp (-syx / (sxx * syy - sxy * syx)) t₀ := by
  obtain ⟨xp, yp, h1, h2, h3, h4, h5, h6⟩ := cournotPath_exists (s₁ := fun t => t)
    (s₂ := fun _ => 0) hPC hdPC hdCsC hdCC hP hdP hdCs hdC (hasDerivAt_id' t₀)
    (hasDerivAt_const t₀ 0) (by rw [← hsxx, ← hsxy, ← hsyx, ← hsyy]; exact hΔ.ne') ha
    (by linear_combination hb)
  simp only [add_zero] at h5 h6
  subst h1 h2
  obtain ⟨k1, k2, k3, -⟩ := cournotTariff_totalDiff_solved (h5.mono fun _ h => h.1)
    (h5.mono fun _ h => h.2) h3 h4 hP hdP hdCs hdC hsxx hsxy hsyx hsyy hsoc hΔ
  exact ⟨xp, yp, rfl, rfl, h5, h6, k1, k2, k3⟩

/-- Feenstra, (7.3′), p. 227, with general costs and the path's differentiability proved: along a
continuous path of Cournot equilibria with `Δ > 0`, `π_yy < 0`,
`dW/dt = t x' - x (p'(x' + y') - 1) + [p - C'(y)] y'` with `x' = π_yy/Δ`, `y' = -π_yx/Δ`. -/
theorem equation_7_3_prime_solved {V C P dP dCs dC xp yp : ℝ → ℝ}
    {L t₀ p'' cs'' c'' sxx sxy syx syy : ℝ}
    (hfa : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hC : HasDerivAt C (dC (yp t₀)) (yp t₀)) (hdC : HasDerivAt dC c'' (yp t₀))
    (hV : HasDerivAt V (-(xp t₀ + yp t₀)) (P (xp t₀ + yp t₀)))
    (hsxx : sxx = 2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'')
    (hsxy : sxy = dP (xp t₀ + yp t₀) + xp t₀ * p'')
    (hsyx : syx = dP (xp t₀ + yp t₀) + yp t₀ * p'')
    (hsyy : syy = 2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') (hsoc : syy < 0)
    (hΔ : 0 < sxx * syy - sxy * syx) :
    HasDerivAt (cournotWelfare V C P xp yp L)
      (t₀ * (syy / (sxx * syy - sxy * syx)) -
        xp t₀ * (dP (xp t₀ + yp t₀) * (syy / (sxx * syy - sxy * syx) +
          -syx / (sxx * syy - sxy * syx)) - 1) +
        (P (xp t₀ + yp t₀) - dC (yp t₀)) * (-syx / (sxx * syy - sxy * syx))) t₀ := by
  obtain ⟨h1, -, h2, -⟩ := cournotTariff_totalDiff_solved hfa hfb hx hy hP hdP hdCs hdC hsxx hsxy
    hsyx hsyy hsoc hΔ
  exact equation_7_3_prime hV h1 h2 hP hC

/-- Feenstra, Problem 7.4(b), p. 251 (and p. 227), with general costs and the path's
differentiability proved: along a continuous path of Cournot equilibria with `π_yy < 0`, stability
`Δ > 0`, `y > 0` and `p' < 0`, home profits rise, `dπ/dt = y p' π_yy/Δ > 0`. -/
theorem problem_7_4_b_solved {C P dP dCs dC xp yp : ℝ → ℝ}
    {t₀ p'' cs'' c'' sxx sxy syx syy : ℝ}
    (hfa : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + xp t * dP (xp t + yp t) - (dCs (xp t) + t) = 0)
    (hfb : ∀ᶠ t in 𝓝 t₀, P (xp t + yp t) + yp t * dP (xp t + yp t) - dC (yp t) = 0)
    (hx : ContinuousAt xp t₀) (hy : ContinuousAt yp t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hC : HasDerivAt C (dC (yp t₀)) (yp t₀)) (hdC : HasDerivAt dC c'' (yp t₀))
    (hsxx : sxx = 2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'')
    (hsxy : sxy = dP (xp t₀ + yp t₀) + xp t₀ * p'')
    (hsyx : syx = dP (xp t₀ + yp t₀) + yp t₀ * p'')
    (hsyy : syy = 2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') (hsoc : syy < 0)
    (hΔ : 0 < sxx * syy - sxy * syx) (hy0 : 0 < yp t₀) (hslope : dP (xp t₀ + yp t₀) < 0) :
    HasDerivAt (fun t => cournotHomeProfit P C (xp t) (yp t))
        (yp t₀ * dP (xp t₀ + yp t₀) * (syy / (sxx * syy - sxy * syx))) t₀ ∧
      0 < yp t₀ * dP (xp t₀ + yp t₀) * (syy / (sxx * syy - sxy * syx)) := by
  obtain ⟨h1, h2, h3, -⟩ := cournotTariff_totalDiff_solved hfa hfb hx hy hP hdP hdCs hdC hsxx hsxy
    hsyx hsyy hsoc hΔ
  obtain ⟨k1, k2⟩ := problem_7_4_b h1 h3 hP hC hfb.self_of_nhds
  exact ⟨k1, k2 hy0 hslope h2⟩

/-- Feenstra, pp. 226–227, an instance of `cournotTariff_small_tariff_gain_exists`: inverse demand
`p(z) = 10 - z` on `z > 0`, marginal costs `1`, free-trade equilibrium `x = y = 3`. -/
theorem cournotTariff_small_tariff_gain_exists_example (L : ℝ) :
    ∃ xp yp : ℝ → ℝ, xp 0 = 3 ∧ yp 0 = 3 ∧
      (∀ᶠ t in 𝓝 0, 0 < xp t + yp t ∧
        10 - 1 * (xp t + yp t) + xp t * (-1) - (1 + t) = 0 ∧
        10 - 1 * (xp t + yp t) + yp t * (-1) - 1 = 0) ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - 1 * z) xp yp L 0 <
          cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - 1 * z) xp yp L
            t := by
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-(3 + 3)) (10 - 1 * (3 + 3)) := by
    refine ((((hasDerivAt_id' (10 - 1 * (3 + 3) : ℝ)).const_sub 10).pow 2).div_const
      2).congr_deriv ?_
    norm_num
  obtain ⟨xp, yp, h1, h2, h3, -, -, -, h4⟩ := cournotTariff_small_tariff_gain_exists (L := L)
    (C := fun y => y) (c := 1) (cs := 1) (smoothDemandOn_linear 10 1 isOpen_Ioi (convex_Ioi 0))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (show (3 + 3 : ℝ) ∈ Ioi 0 by norm_num)
    (by norm_num) (by norm_num) (hasDerivAt_id' _) hV (by norm_num) (by norm_num) (by norm_num)
  exact ⟨xp, yp, h1, h2, h3, h4⟩

/-- Feenstra, p. 225, an instance of `cournotTariff_totalDiff_exists` with increasing marginal
costs: inverse demand `p(z) = 10 - z`, costs `x²/2` and `y²/2`, free-trade equilibrium `x = y =
5/2`; the responses to the tariff are `dx/dt = -3/8` and `dy/dt = 1/8`. -/
theorem cournotTariff_totalDiff_exists_example :
    ∃ xp yp : ℝ → ℝ, xp 0 = 5 / 2 ∧ yp 0 = 5 / 2 ∧
      (∀ᶠ t in 𝓝 0, 10 - (xp t + yp t) + xp t * (-1) - (xp t + t) = 0 ∧
        10 - (xp t + yp t) + yp t * (-1) - yp t = 0) ∧
      HasDerivAt xp (-3 / 8) 0 ∧ HasDerivAt yp (1 / 8) 0 := by
  obtain ⟨xp, yp, h1, h2, h3, -, h4, -, h5⟩ := cournotTariff_totalDiff_exists (t₀ := 0)
    (P := fun z => 10 - z) (dP := fun _ => -1) (dCs := fun x => x) (dC := fun y => y)
    (x₀ := 5 / 2) (y₀ := 5 / 2) (p'' := 0) (cs'' := 1) (c'' := 1) (sxx := -3) (sxy := -1)
    (syx := -1) (syy := -3) (contDiffAt_const.sub contDiffAt_id) contDiffAt_const contDiffAt_id
    contDiffAt_id ((hasDerivAt_id' _).const_sub 10) (hasDerivAt_const _ _) (hasDerivAt_id' _)
    (hasDerivAt_id' _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨xp, yp, h1, h2, h3, h4.congr_deriv (by norm_num), h5.congr_deriv (by norm_num)⟩

end Feenstra.TariffsDumping

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Feenstra.TariffsDumping.problem_7_1
#print axioms Feenstra.TariffsDumping.problem_7_1_income_free
#print axioms Feenstra.TariffsDumping.problem_7_1_quasilinear
#print axioms Feenstra.TariffsDumping.tariffSocialWelfare
#print axioms Feenstra.TariffsDumping.tariffSocialWelfare_eq
#print axioms Feenstra.TariffsDumping.equation_7_1_consumer
#print axioms Feenstra.TariffsDumping.equation_7_1
#print axioms Feenstra.TariffsDumping.equation_7_1_quasilinear
#print axioms Feenstra.TariffsDumping.tariffWelfare
#print axioms Feenstra.TariffsDumping.equation_7_2
#print axioms Feenstra.TariffsDumping.equation_7_3
#print axioms Feenstra.TariffsDumping.equation_7_3_second
#print axioms Feenstra.TariffsDumping.equation_7_3_third
#print axioms Feenstra.TariffsDumping.equation_7_3_tariff
#print axioms Feenstra.TariffsDumping.smallCountry_hasDerivAt_shift
#print axioms Feenstra.TariffsDumping.smallCountryWelfare
#print axioms Feenstra.TariffsDumping.equation_7_4
#print axioms Feenstra.TariffsDumping.equation_7_4_prime
#print axioms Feenstra.TariffsDumping.smallCountry_supply_deriv
#print axioms Feenstra.TariffsDumping.smallCountry_dm_dp
#print axioms Feenstra.TariffsDumping.smallCountry_dm_dp_neg
#print axioms Feenstra.TariffsDumping.smallCountry_hasDerivAt_mul_zero
#print axioms Feenstra.TariffsDumping.equation_7_5
#print axioms Feenstra.TariffsDumping.smallCountry_unique_critical
#print axioms Feenstra.TariffsDumping.smallCountry_globalMax_of_deriv
#print axioms Feenstra.TariffsDumping.smallCountry_globalMax
#print axioms Feenstra.TariffsDumping.smallCountry_globalMax_of_local_slope_false
#print axioms Feenstra.TariffsDumping.equation_7_6
#print axioms Feenstra.TariffsDumping.equation_7_7
#print axioms Feenstra.TariffsDumping.equation_7_7_prime
#print axioms Feenstra.TariffsDumping.equation_7_7_prime_example
#print axioms Feenstra.TariffsDumping.figure_7_1_areas
#print axioms Feenstra.TariffsDumping.smallCountry_example
#print axioms Feenstra.TariffsDumping.largeCountryWelfare
#print axioms Feenstra.TariffsDumping.equation_7_8
#print axioms Feenstra.TariffsDumping.largeCountry_foreignPrice_deriv
#print axioms Feenstra.TariffsDumping.largeCountry_foreignPrice_falls
#print axioms Feenstra.TariffsDumping.equation_7_9
#print axioms Feenstra.TariffsDumping.tariff_small_gain_of_deriv_pos
#print axioms Feenstra.TariffsDumping.largeCountry_small_tariff_gain
#print axioms Feenstra.TariffsDumping.equation_7_10
#print axioms Feenstra.TariffsDumping.equation_7_11
#print axioms Feenstra.TariffsDumping.equation_7_12
#print axioms Feenstra.TariffsDumping.largeCountry_optimalTariff_pos
#print axioms Feenstra.TariffsDumping.largeCountry_passThrough_lt_one_iff
#print axioms Feenstra.TariffsDumping.figure_7_2_areas
#print axioms Feenstra.TariffsDumping.largeCountry_example
#print axioms Feenstra.TariffsDumping.foreignMonopolyProfit
#print axioms Feenstra.TariffsDumping.equation_7_14
#print axioms Feenstra.TariffsDumping.equation_7_14_second
#print axioms Feenstra.TariffsDumping.equation_7_15
#print axioms Feenstra.TariffsDumping.equation_7_16
#print axioms Feenstra.TariffsDumping.equation_7_17
#print axioms Feenstra.TariffsDumping.equation_7_17_prime
#print axioms Feenstra.TariffsDumping.foreignMonopoly_concave_demand
#print axioms Feenstra.TariffsDumping.foreignMonopoly_constElasticity_hasDerivAt
#print axioms Feenstra.TariffsDumping.foreignMonopoly_constElasticity
#print axioms Feenstra.TariffsDumping.foreignMonopolyWelfare
#print axioms Feenstra.TariffsDumping.foreignMonopoly_welfare_deriv
#print axioms Feenstra.TariffsDumping.branderSpencer_a
#print axioms Feenstra.TariffsDumping.branderSpencer_a_example
#print axioms Feenstra.TariffsDumping.figure_7_3_areas
#print axioms Feenstra.TariffsDumping.foreignMonopolyAdValoremProfit
#print axioms Feenstra.TariffsDumping.equation_7_18
#print axioms Feenstra.TariffsDumping.foreignMonopolyElasticity
#print axioms Feenstra.TariffsDumping.equation_7_19
#print axioms Feenstra.TariffsDumping.equation_7_19_printed_false
#print axioms Feenstra.TariffsDumping.equation_7_19_prime
#print axioms Feenstra.TariffsDumping.foreignMonopoly_adValorem_dx
#print axioms Feenstra.TariffsDumping.equation_7_20
#print axioms Feenstra.TariffsDumping.equation_7_20_sign
#print axioms Feenstra.TariffsDumping.adValoremWelfare
#print axioms Feenstra.TariffsDumping.adValoremWelfare_deriv
#print axioms Feenstra.TariffsDumping.branderSpencer_b
#print axioms Feenstra.TariffsDumping.branderSpencer_b_example
#print axioms Feenstra.TariffsDumping.problem_7_2
#print axioms Feenstra.TariffsDumping.problem_7_2_welfare_max
#print axioms Feenstra.TariffsDumping.cournotForeignProfit
#print axioms Feenstra.TariffsDumping.cournotHomeProfit
#print axioms Feenstra.TariffsDumping.equation_7_22a
#print axioms Feenstra.TariffsDumping.equation_7_22b
#print axioms Feenstra.TariffsDumping.cournotTariff_partials
#print axioms Feenstra.TariffsDumping.problem_7_3_foreign
#print axioms Feenstra.TariffsDumping.problem_7_3_home
#print axioms Feenstra.TariffsDumping.cournotTariff_stability_iff
#print axioms Feenstra.TariffsDumping.cournotTariff_reaction_shift
#print axioms Feenstra.TariffsDumping.cournotTariff_totalDiff
#print axioms Feenstra.TariffsDumping.cournotTariff_comparativeStatics
#print axioms Feenstra.TariffsDumping.problem_7_4_a
#print axioms Feenstra.TariffsDumping.problem_7_4_a_constMC
#print axioms Feenstra.TariffsDumping.equation_7_23
#print axioms Feenstra.TariffsDumping.equation_7_24a
#print axioms Feenstra.TariffsDumping.equation_7_24b
#print axioms Feenstra.TariffsDumping.equation_7_25
#print axioms Feenstra.TariffsDumping.cournotTariff_constElasticity
#print axioms Feenstra.TariffsDumping.cournotTariff_perceivedMR
#print axioms Feenstra.TariffsDumping.cournotTariff_perceivedMR_weaker
#print axioms Feenstra.TariffsDumping.cournotWelfare
#print axioms Feenstra.TariffsDumping.equation_7_3_prime
#print axioms Feenstra.TariffsDumping.cournotTariff_small_tariff_gain
#print axioms Feenstra.TariffsDumping.cournotTariff_example
#print axioms Feenstra.TariffsDumping.problem_7_4_b
#print axioms Feenstra.TariffsDumping.cournotTariff_lastTerm_sign_example
#print axioms Feenstra.TariffsDumping.freeEntryWelfare
#print axioms Feenstra.TariffsDumping.equation_7_26
#print axioms Feenstra.TariffsDumping.freeEntry_small_tariff_iff
#print axioms Feenstra.TariffsDumping.freeEntry_passThrough_lt_one_not_sufficient
#print axioms Feenstra.TariffsDumping.problem_7_5_a
#print axioms Feenstra.TariffsDumping.bertrand_euler
#print axioms Feenstra.TariffsDumping.bertrandOwnElasticity
#print axioms Feenstra.TariffsDumping.problem_7_5_b_partial
#print axioms Feenstra.TariffsDumping.problem_7_5_b
#print axioms Feenstra.TariffsDumping.problem_7_5_c_income_free
#print axioms Feenstra.TariffsDumping.problem_7_5_c
#print axioms Feenstra.TariffsDumping.problem_7_7_a
#print axioms Feenstra.TariffsDumping.bertrand_demand_example
#print axioms Feenstra.TariffsDumping.bertrandForeignProfit
#print axioms Feenstra.TariffsDumping.bertrandHomeProfit
#print axioms Feenstra.TariffsDumping.equation_7_28a
#print axioms Feenstra.TariffsDumping.equation_7_28b
#print axioms Feenstra.TariffsDumping.bertrand_stability_iff
#print axioms Feenstra.TariffsDumping.bertrand_stability_printed_false
#print axioms Feenstra.TariffsDumping.bertrand_reaction_slope_sign
#print axioms Feenstra.TariffsDumping.bertrand_footnote_8
#print axioms Feenstra.TariffsDumping.bertrand_foc_hasDerivAt
#print axioms Feenstra.TariffsDumping.problem_7_6_a_foreign
#print axioms Feenstra.TariffsDumping.problem_7_6_a_home
#print axioms Feenstra.TariffsDumping.problem_7_6_b
#print axioms Feenstra.TariffsDumping.bertrand_hat_solution
#print axioms Feenstra.TariffsDumping.problem_7_6_c
#print axioms Feenstra.TariffsDumping.bertrand_tariff_termsOfTrade
#print axioms Feenstra.TariffsDumping.equation_7_29
#print axioms Feenstra.TariffsDumping.equation_7_30
#print axioms Feenstra.TariffsDumping.bertrand_constElasticity_noTermsOfTrade
#print axioms Feenstra.TariffsDumping.bertrandWelfare
#print axioms Feenstra.TariffsDumping.equation_7_31
#print axioms Feenstra.TariffsDumping.bertrand_small_tariff_gain
#print axioms Feenstra.TariffsDumping.bertrand_tariff_example
#print axioms Feenstra.TariffsDumping.bertrand_footnote_9
#print axioms Feenstra.TariffsDumping.problem_7_7_b
#print axioms Feenstra.TariffsDumping.problem_7_8
#print axioms Feenstra.TariffsDumping.trucksPricingFOC
#print axioms Feenstra.TariffsDumping.equation_7_32
#print axioms Feenstra.TariffsDumping.equation_7_33
#print axioms Feenstra.TariffsDumping.equation_7_33_product
#print axioms Feenstra.TariffsDumping.trucks_price_income_free
#print axioms Feenstra.TariffsDumping.trucks_constElasticity_example
#print axioms Feenstra.TariffsDumping.trucksPriceFn
#print axioms Feenstra.TariffsDumping.trucks_log_priceFn
#print axioms Feenstra.TariffsDumping.trucksLogPrice
#print axioms Feenstra.TariffsDumping.equation_7_34
#print axioms Feenstra.TariffsDumping.equation_7_35a
#print axioms Feenstra.TariffsDumping.equation_7_35b
#print axioms Feenstra.TariffsDumping.trucks_income_free_delta_zero
#print axioms Feenstra.TariffsDumping.reciprocalDumpingProfit
#print axioms Feenstra.TariffsDumping.equation_7_37a
#print axioms Feenstra.TariffsDumping.equation_7_37b
#print axioms Feenstra.TariffsDumping.reciprocalDumpingElasticity
#print axioms Feenstra.TariffsDumping.equation_7_38
#print axioms Feenstra.TariffsDumping.equation_7_38_printed_false
#print axioms Feenstra.TariffsDumping.reciprocalDumping_share
#print axioms Feenstra.TariffsDumping.equation_7_40
#print axioms Feenstra.TariffsDumping.equation_7_40_prime
#print axioms Feenstra.TariffsDumping.equation_7_41
#print axioms Feenstra.TariffsDumping.equation_7_41_matrix
#print axioms Feenstra.TariffsDumping.reciprocalDumping_local_gt_import
#print axioms Feenstra.TariffsDumping.reciprocalDumping_D_pos
#print axioms Feenstra.TariffsDumping.equation_7_42a
#print axioms Feenstra.TariffsDumping.equation_7_42b
#print axioms Feenstra.TariffsDumping.reciprocalDumping_weinstein
#print axioms Feenstra.TariffsDumping.reciprocalDumping_example
#print axioms Feenstra.TariffsDumping.reciprocalDumping_equal_prices
#print axioms Feenstra.TariffsDumping.reciprocalDumping_unilateral
#print axioms Feenstra.TariffsDumping.reciprocalDumping_footnote_19
#print axioms Feenstra.TariffsDumping.reciprocalDumping_freeEntry_welfare
#print axioms Feenstra.TariffsDumping.antidumpingDuty
#print axioms Feenstra.TariffsDumping.antidumping_lessThanFairValue
#print axioms Feenstra.TariffsDumping.antidumping_initial_investigation_loss
#print axioms Feenstra.TariffsDumping.antidumping_continuation
#print axioms Feenstra.TariffsDumping.equation_7_43
#print axioms Feenstra.TariffsDumping.antidumping_overshifting
#print axioms Feenstra.TariffsDumping.antidumping_passThrough_gt_one
#print axioms Feenstra.TariffsDumping.antidumping_freeEntry_loss
#print axioms Feenstra.TariffsDumping.antidumpingThreatObjective
#print axioms Feenstra.TariffsDumping.problem_7_9_foc
#print axioms Feenstra.TariffsDumping.problem_7_9_marginal_profit
#print axioms Feenstra.TariffsDumping.problem_7_9_price_rises
#print axioms Feenstra.TariffsDumping.problem_7_9_equilibrium
#print axioms Feenstra.TariffsDumping.problem_7_9_example
#print axioms Feenstra.TariffsDumping.strictAntiOn_of_hasDerivAt_neg
#print axioms Feenstra.TariffsDumping.strictMonoOn_of_hasDerivAt_pos
#print axioms Feenstra.TariffsDumping.monotonePath_continuousAt
#print axioms Feenstra.TariffsDumping.antitonePath_continuousAt
#print axioms Feenstra.TariffsDumping.monotonePath_exists
#print axioms Feenstra.TariffsDumping.antitonePath_exists
#print axioms Feenstra.TariffsDumping.separableAntitonePath_exists
#print axioms Feenstra.TariffsDumping.separableMonotonePath_exists
#print axioms Feenstra.TariffsDumping.SmoothDemandOn
#print axioms Feenstra.TariffsDumping.SmoothDemandOn.mk
#print axioms Feenstra.TariffsDumping.SmoothDemandOn.isOpen
#print axioms Feenstra.TariffsDumping.SmoothDemandOn.convex
#print axioms Feenstra.TariffsDumping.SmoothDemandOn.hasDeriv
#print axioms Feenstra.TariffsDumping.SmoothDemandOn.hasDeriv2
#print axioms Feenstra.TariffsDumping.smoothDemandOn_linear
#print axioms Feenstra.TariffsDumping.smoothDemandOn_constElasticity
#print axioms Feenstra.TariffsDumping.monopoly_marginalProfit_hasDerivAt
#print axioms Feenstra.TariffsDumping.monopoly_marginalProfit_strictAntiOn
#print axioms Feenstra.TariffsDumping.monopolyPath_foc_of_isLocalMax
#print axioms Feenstra.TariffsDumping.monopolyPath_hasDerivAt
#print axioms Feenstra.TariffsDumping.monopolyPath_exists
#print axioms Feenstra.TariffsDumping.equation_7_15_solved
#print axioms Feenstra.TariffsDumping.equation_7_16_solved
#print axioms Feenstra.TariffsDumping.foreignMonopoly_welfare_deriv_solved
#print axioms Feenstra.TariffsDumping.branderSpencer_a_solved
#print axioms Feenstra.TariffsDumping.branderSpencer_a_exists
#print axioms Feenstra.TariffsDumping.equation_7_15_solved_atPoint_false
#print axioms Feenstra.TariffsDumping.foreignMonopoly_adValorem_dx_solved
#print axioms Feenstra.TariffsDumping.monopoly_adValorem_elasticity
#print axioms Feenstra.TariffsDumping.equation_7_20_solved
#print axioms Feenstra.TariffsDumping.adValoremWelfare_deriv_solved
#print axioms Feenstra.TariffsDumping.branderSpencer_b_solved
#print axioms Feenstra.TariffsDumping.branderSpencer_b_exists
#print axioms Feenstra.TariffsDumping.branderSpencer_a_exists_example
#print axioms Feenstra.TariffsDumping.branderSpencer_b_exists_example
#print axioms Feenstra.TariffsDumping.CompetitiveHome
#print axioms Feenstra.TariffsDumping.CompetitiveHome.mk
#print axioms Feenstra.TariffsDumping.CompetitiveHome.isOpen_prices
#print axioms Feenstra.TariffsDumping.CompetitiveHome.convex_prices
#print axioms Feenstra.TariffsDumping.CompetitiveHome.isOpen_outputs
#print axioms Feenstra.TariffsDumping.CompetitiveHome.convex_outputs
#print axioms Feenstra.TariffsDumping.CompetitiveHome.surplus
#print axioms Feenstra.TariffsDumping.CompetitiveHome.demand
#print axioms Feenstra.TariffsDumping.CompetitiveHome.cost
#print axioms Feenstra.TariffsDumping.CompetitiveHome.marginalCost
#print axioms Feenstra.TariffsDumping.CompetitiveHome.marginalCost_pos
#print axioms Feenstra.TariffsDumping.CompetitiveHome.supply_mem
#print axioms Feenstra.TariffsDumping.CompetitiveHome.supply_foc
#print axioms Feenstra.TariffsDumping.competitiveHome_example
#print axioms Feenstra.TariffsDumping.competitiveSupply_hasDerivAt
#print axioms Feenstra.TariffsDumping.competitiveSupply_exists
#print axioms Feenstra.TariffsDumping.smallCountry_supply_deriv_solved
#print axioms Feenstra.TariffsDumping.smallCountry_dm_dp_solved
#print axioms Feenstra.TariffsDumping.largeCountry_welfare_hasDerivAt
#print axioms Feenstra.TariffsDumping.equation_7_4_solved
#print axioms Feenstra.TariffsDumping.equation_7_4_prime_solved
#print axioms Feenstra.TariffsDumping.equation_7_5_solved
#print axioms Feenstra.TariffsDumping.smallCountry_unique_critical_solved
#print axioms Feenstra.TariffsDumping.smallCountry_globalMaxOn_of_deriv
#print axioms Feenstra.TariffsDumping.smallCountry_globalMax_solved
#print axioms Feenstra.TariffsDumping.smallCountry_solved_example
#print axioms Feenstra.TariffsDumping.largeCountry_excessSupply_strictMonoOn
#print axioms Feenstra.TariffsDumping.largeCountryPath_hasDerivAt
#print axioms Feenstra.TariffsDumping.largeCountryPath_exists
#print axioms Feenstra.TariffsDumping.largeCountry_foreignPrice_deriv_solved
#print axioms Feenstra.TariffsDumping.equation_7_8_solved
#print axioms Feenstra.TariffsDumping.largeCountry_small_tariff_gain_solved
#print axioms Feenstra.TariffsDumping.largeCountry_small_tariff_gain_exists
#print axioms Feenstra.TariffsDumping.largeCountry_solved_example
#print axioms Feenstra.TariffsDumping.cournotReaction_strictAntiOn
#print axioms Feenstra.TariffsDumping.cournotReaction_hasDerivAt
#print axioms Feenstra.TariffsDumping.cournotReaction_exists
#print axioms Feenstra.TariffsDumping.cournotReaction_slope_neg_iff
#print axioms Feenstra.TariffsDumping.problem_7_3_foreign_solved
#print axioms Feenstra.TariffsDumping.problem_7_3_home_solved
#print axioms Feenstra.TariffsDumping.cournotTariff_reaction_shift_solved
#print axioms Feenstra.TariffsDumping.cournotIndustry_hasDerivAt
#print axioms Feenstra.TariffsDumping.equation_7_24a_solved
#print axioms Feenstra.TariffsDumping.equation_7_24b_solved
#print axioms Feenstra.TariffsDumping.cournotConstMC_hasDerivAt
#print axioms Feenstra.TariffsDumping.cournotConstMC_exists
#print axioms Feenstra.TariffsDumping.cournotTariff_small_tariff_gain_solved
#print axioms Feenstra.TariffsDumping.cournotTariff_small_tariff_gain_exists
#print axioms Feenstra.TariffsDumping.problem_7_4_b_constMC_solved
#print axioms Feenstra.TariffsDumping.cournot_marginalProfit_hasFDerivAt
#print axioms Feenstra.TariffsDumping.cournotPath_hasDerivAt
#print axioms Feenstra.TariffsDumping.cournotPath_exists
#print axioms Feenstra.TariffsDumping.cournotTariff_totalDiff_solved
#print axioms Feenstra.TariffsDumping.cournotTariff_totalDiff_exists
#print axioms Feenstra.TariffsDumping.equation_7_3_prime_solved
#print axioms Feenstra.TariffsDumping.problem_7_4_b_solved
#print axioms Feenstra.TariffsDumping.cournotTariff_small_tariff_gain_exists_example
#print axioms Feenstra.TariffsDumping.cournotTariff_totalDiff_exists_example
#print axioms Feenstra.TariffsDumping.ElasticDemandOn
#print axioms Feenstra.TariffsDumping.ElasticDemandOn.mk
#print axioms Feenstra.TariffsDumping.ElasticDemandOn.isOpen
#print axioms Feenstra.TariffsDumping.ElasticDemandOn.pos
#print axioms Feenstra.TariffsDumping.ElasticDemandOn.gt_one
#print axioms Feenstra.TariffsDumping.ElasticDemandOn.mono
#print axioms Feenstra.TariffsDumping.bertrand_markup_pos
#print axioms Feenstra.TariffsDumping.bertrand_markup_mono
#print axioms Feenstra.TariffsDumping.bertrand_marginalRevenue_strictMonoOn
#print axioms Feenstra.TariffsDumping.bertrand_markup_hasDerivAt
#print axioms Feenstra.TariffsDumping.bertrandReaction_hasDerivAt
#print axioms Feenstra.TariffsDumping.problem_7_6_a_foreign_solved
#print axioms Feenstra.TariffsDumping.problem_7_6_a_home_solved
#print axioms Feenstra.TariffsDumping.bertrand_tariffCost_hasDerivAt
#print axioms Feenstra.TariffsDumping.problem_7_6_b_solved
#print axioms Feenstra.TariffsDumping.problem_7_7_b_solved
#print axioms Feenstra.TariffsDumping.bertrand_reaction_slope_sign_solved
#print axioms Feenstra.TariffsDumping.bertrand_ratio_strictMonoOn
#print axioms Feenstra.TariffsDumping.bertrand_ratio_isOpen
#print axioms Feenstra.TariffsDumping.bertrand_ratio_hasDerivAt
#print axioms Feenstra.TariffsDumping.bertrandPath_hasDerivAt
#print axioms Feenstra.TariffsDumping.bertrandPath_exists
#print axioms Feenstra.TariffsDumping.problem_7_6_c_solved
#print axioms Feenstra.TariffsDumping.bertrand_tariff_termsOfTrade_solved
#print axioms Feenstra.TariffsDumping.bertrand_footnote_8_solved
#print axioms Feenstra.TariffsDumping.equation_7_30_solved
#print axioms Feenstra.TariffsDumping.bertrand_constElasticity_noTermsOfTrade_solved
#print axioms Feenstra.TariffsDumping.equation_7_31_solved
#print axioms Feenstra.TariffsDumping.bertrand_small_tariff_gain_solved
#print axioms Feenstra.TariffsDumping.bertrand_small_tariff_gain_exists
#print axioms Feenstra.TariffsDumping.problem_7_8_solved
#print axioms Feenstra.TariffsDumping.elasticDemandOn_ces
#print axioms Feenstra.TariffsDumping.bertrand_cesDemand_hasFDerivAt
#print axioms Feenstra.TariffsDumping.bertrand_ces_example
