/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MWGCompetitiveMarkets.QuasilinearModel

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
