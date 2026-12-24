import MWGCompetitiveMarkets.QuasilinearModel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
