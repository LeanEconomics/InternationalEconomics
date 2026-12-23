/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGainsFromTrade.LumpSumTransfers

/-!
# Partial reform of tariffs (Feenstra, Chapter 6, pp. 188–191)

Domestic prices are `p = p* + t` (world prices plus trade taxes); imports are `m = c − y`. The
economy moves from the initial situation `(p⁰, w⁰)` (restricted trade, possibly autarky) to
`(p¹, w¹)`, with transfers (6.8) `Rʰ = (p¹ − p⁰)·cʰ⁰ − (w¹ − w⁰)·vʰ⁰ + t⁰·m⁰/H`.

Main results:
* `equation_6_9`: the initial bundles remain affordable.
* `equation_6_10_identity`: `t¹·m¹ − ∑ Rʰ = [(p⁰·y⁰ − w⁰·v⁰) − (p¹·y⁰ − w¹·v⁰)]
  + (p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)`; `equation_6_10`: the budget is at least
  `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)`; `equation_6_10_eq`: equality when `(y⁰, v⁰)` is still
  profit-maximising.
* `grinolsWong_juKrishna`: the Grinols–Wong / Ju–Krishna theorem, with instance
  `grinolsWong_juKrishna_instance` (an initial situation with trade, `m⁰ ≠ 0`, so `p⁰` is not an
  autarky price: the book's "autarky" in (6.6) should read "initial").
* `grinolsWong_corollary_a`, `samuelsonKemp_freeTradeBeatsAutarky`: corollary (a);
  `grinolsWong_corollary_b`, `freeTradeBeatsRestrictedTrade_small`: corollary (b).
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

/-- Feenstra, (6.8), p. 189: the transfer `(p¹ − p⁰)·cʰ⁰ − (w¹ − w⁰)·vʰ⁰ + s`, where
`s = t⁰·m⁰/H` is each household's share of initial tariff revenue. -/
def tariffReformTransfer (p1 p0 : ι → ℝ) (w1 w0 : κ → ℝ) (s : ℝ) (c : ι → ℝ) (v : κ → ℝ) : ℝ :=
  (p1 - p0) ⬝ᵥ c - (w1 - w0) ⬝ᵥ v + s

/-- Feenstra, (6.9), p. 190: under (6.8) the initial bundle satisfies the new budget (6.7)
`p¹·cʰ⁰ ≤ w¹·vʰ⁰ + Rʰ` exactly when it satisfies the initial budget (6.6)
`p⁰·cʰ⁰ ≤ w⁰·vʰ⁰ + t⁰·m⁰/H`. -/
theorem equation_6_9 (p1 p0 : ι → ℝ) (w1 w0 : κ → ℝ) (s : ℝ) (c : ι → ℝ) (v : κ → ℝ) :
    p1 ⬝ᵥ c ≤ w1 ⬝ᵥ v + tariffReformTransfer p1 p0 w1 w0 s c v ↔ p0 ⬝ᵥ c ≤ w0 ⬝ᵥ v + s := by
  simp only [tariffReformTransfer, sub_dotProduct]
  constructor <;> intro h <;> linarith

theorem tariffReform_sum_transfer [Nonempty η] (p1 p0 : ι → ℝ) (w1 w0 : κ → ℝ) (r : ℝ)
    (c : η → ι → ℝ) (v : η → κ → ℝ) :
    ∑ h, tariffReformTransfer p1 p0 w1 w0 (r / Fintype.card η) (c h) (v h) =
      (p1 - p0) ⬝ᵥ ∑ h, c h - (w1 - w0) ⬝ᵥ ∑ h, v h + r := by
  have hH : (Fintype.card η : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [tariffReformTransfer, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    gains_sum_dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ r hH]

/-- Feenstra, (6.10), p. 190, the identity: with `p⁰ = p*⁰ + t⁰`, `p¹ = p*¹ + t¹`, `∑ cʰ⁰ = c⁰`,
`∑ vʰ⁰ = v⁰` and `m⁰ = c⁰ − y⁰`, the budget surplus `t¹·m¹ − ∑ Rʰ` equals
`[(p⁰·y⁰ − w⁰·v⁰) − (p¹·y⁰ − w¹·v⁰)] + (p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)`. -/
theorem equation_6_10_identity [Nonempty η] {ps0 ps1 t0 t1 p0 p1 c0 y0 m0 m1 : ι → ℝ}
    {w0 w1 v0 : κ → ℝ} {ch : η → ι → ℝ} {vh : η → κ → ℝ} (hp0 : p0 = ps0 + t0)
    (hp1 : p1 = ps1 + t1) (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0) :
    t1 ⬝ᵥ m1 - ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) =
      (gainsProfit p0 w0 y0 v0 - gainsProfit p1 w1 y0 v0) + (ps0 - ps1) ⬝ᵥ m0 +
        t1 ⬝ᵥ (m1 - m0) := by
  rw [tariffReform_sum_transfer, hc, hv]
  subst hp0 hp1 hm0
  simp only [gainsProfit, sub_dotProduct, add_dotProduct, dotProduct_sub]
  ring

/-- Feenstra, (6.10), p. 190: with zero initial profits and constant returns (so that
`p¹·y⁰ − w¹·v⁰ ≤ p¹·y¹ − w¹·v¹ = 0`), the budget surplus is at least
`(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)`. -/
theorem equation_6_10 [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ} {ch : η → ι → ℝ}
    {vh : η → κ → ℝ} (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T)
    (hz0 : gainsProfit p0 w0 y0 v0 = 0) (hmax1 : gainsProfitMax T p1 w1 y1 v1)
    (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1) (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0)
    (hm0 : m0 = c0 - y0) :
    (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) ≤
      t1 ⬝ᵥ m1 -
        ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) := by
  rw [equation_6_10_identity hp0 hp1 hc hv hm0, hz0]
  linarith [gains_profit_le_zero hT hmax1 h0]

/-- Feenstra, (6.10), p. 190: the bound is attained when the initial production point is also
profit-maximising at the new prices (no production gains). -/
theorem equation_6_10_eq [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 m0 m1 : ι → ℝ} {w0 w1 v0 : κ → ℝ} {ch : η → ι → ℝ}
    {vh : η → κ → ℝ} (hT : gainsConeTech T) (hz0 : gainsProfit p0 w0 y0 v0 = 0)
    (hmax : gainsProfitMax T p1 w1 y0 v0) (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1)
    (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0) :
    t1 ⬝ᵥ m1 - ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) =
      (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) := by
  rw [equation_6_10_identity hp0 hp1 hc hv hm0, hz0, gains_profit_zero_of_cone hT hmax]
  ring

/-- Feenstra, Theorem (Grinols and Wong 1991; Ju and Krishna 2000a), pp. 189–190: with the
transfers (6.8), if `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰) ≥ 0`, every household choosing optimally after
the reform is at least as well off as initially, and the government budget
`t¹·m¹ − ∑ Rʰ` is nonnegative. (In (6.6) `p⁰, w⁰` are the initial prices; the book's "autarky"
there is copied from (6.1).) -/
theorem grinolsWong_juKrishna [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ}
    {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ch c1 : η → ι → ℝ} {vh v1h : η → κ → ℝ}
    (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T) (hz0 : gainsProfit p0 w0 y0 v0 = 0)
    (hmax1 : gainsProfitMax T p1 w1 y1 v1) (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1)
    (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0)
    (hbud : ∀ h, p0 ⬝ᵥ ch h ≤ w0 ⬝ᵥ vh h + t0 ⬝ᵥ m0 / Fintype.card η)
    (hopt : ∀ h, gainsIsOptimal (u h) p1 w1
      (tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h)) (c1 h) (v1h h))
    (hcond : 0 ≤ (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0)) :
    (∀ h, u h (ch h) (vh h) ≤ u h (c1 h) (v1h h)) ∧
      0 ≤ t1 ⬝ᵥ m1 -
        ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) :=
  ⟨fun h => (hopt h).2 _ _ ((equation_6_9 p1 p0 w1 w0 _ _ _).2 (hbud h)),
    hcond.trans (equation_6_10 hT h0 hz0 hmax1 hp0 hp1 hc hv hm0)⟩

/-- Feenstra, Corollary (a), p. 191: starting from autarky (`m⁰ = 0`), a move to trade with taxes
and subsidies harms no one provided `t¹·m¹ ≥ 0` (Ohyama's self-financing tariffs: "some trade is
better than no trade"). -/
theorem grinolsWong_corollary_a [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ}
    {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ch c1 : η → ι → ℝ} {vh v1h : η → κ → ℝ}
    (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T) (hz0 : gainsProfit p0 w0 y0 v0 = 0)
    (hmax1 : gainsProfitMax T p1 w1 y1 v1) (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1)
    (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0) (haut : m0 = 0)
    (hbud : ∀ h, p0 ⬝ᵥ ch h ≤ w0 ⬝ᵥ vh h + t0 ⬝ᵥ m0 / Fintype.card η)
    (hopt : ∀ h, gainsIsOptimal (u h) p1 w1
      (tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h)) (c1 h) (v1h h))
    (hrev : 0 ≤ t1 ⬝ᵥ m1) :
    (∀ h, u h (ch h) (vh h) ≤ u h (c1 h) (v1h h)) ∧
      0 ≤ t1 ⬝ᵥ m1 -
        ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) := by
  refine grinolsWong_juKrishna hT h0 hz0 hmax1 hp0 hp1 hc hv hm0 hbud hopt ?_
  rw [haut, dotProduct_zero, sub_zero, zero_add]
  exact hrev

/-- Feenstra, p. 191 (Samuelson 1962; Kemp 1962): free trade (`t¹ = 0`) is better than autarky. -/
theorem samuelsonKemp_freeTradeBeatsAutarky [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ}
    {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ch c1 : η → ι → ℝ} {vh v1h : η → κ → ℝ}
    (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T) (hz0 : gainsProfit p0 w0 y0 v0 = 0)
    (hmax1 : gainsProfitMax T p1 w1 y1 v1) (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + 0)
    (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0) (haut : m0 = 0)
    (hbud : ∀ h, p0 ⬝ᵥ ch h ≤ w0 ⬝ᵥ vh h + t0 ⬝ᵥ m0 / Fintype.card η)
    (hopt : ∀ h, gainsIsOptimal (u h) p1 w1
      (tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h)) (c1 h) (v1h h)) :
    (∀ h, u h (ch h) (vh h) ≤ u h (c1 h) (v1h h)) ∧
      0 ≤ (0 : ι → ℝ) ⬝ᵥ m1 -
        ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) :=
  grinolsWong_corollary_a hT h0 hz0 hmax1 hp0 hp1 hc hv hm0 haut hbud hopt
    (by rw [zero_dotProduct])

/-- Feenstra, Corollary (b), p. 191: for a small country with constant world prices
`p*⁰ = p*¹`, a change in tariffs harms no one provided `t¹·(m¹ − m⁰) ≥ 0`. -/
theorem grinolsWong_corollary_b [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ}
    {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ch c1 : η → ι → ℝ} {vh v1h : η → κ → ℝ}
    (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T) (hz0 : gainsProfit p0 w0 y0 v0 = 0)
    (hmax1 : gainsProfitMax T p1 w1 y1 v1) (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1)
    (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0) (hsmall : ps0 = ps1)
    (hbud : ∀ h, p0 ⬝ᵥ ch h ≤ w0 ⬝ᵥ vh h + t0 ⬝ᵥ m0 / Fintype.card η)
    (hopt : ∀ h, gainsIsOptimal (u h) p1 w1
      (tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h)) (c1 h) (v1h h))
    (heff : 0 ≤ t1 ⬝ᵥ (m1 - m0)) :
    (∀ h, u h (ch h) (vh h) ≤ u h (c1 h) (v1h h)) ∧
      0 ≤ t1 ⬝ᵥ m1 -
        ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) := by
  refine grinolsWong_juKrishna hT h0 hz0 hmax1 hp0 hp1 hc hv hm0 hbud hopt ?_
  rw [hsmall, sub_self, zero_dotProduct, zero_add]
  exact heff

/-- Feenstra, p. 191: for a small country, free trade (`t¹ = 0`) is better than restricted
trade. -/
theorem freeTradeBeatsRestrictedTrade_small [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ}
    {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ch c1 : η → ι → ℝ} {vh v1h : η → κ → ℝ}
    (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T) (hz0 : gainsProfit p0 w0 y0 v0 = 0)
    (hmax1 : gainsProfitMax T p1 w1 y1 v1) (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + 0)
    (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0) (hm0 : m0 = c0 - y0) (hsmall : ps0 = ps1)
    (hbud : ∀ h, p0 ⬝ᵥ ch h ≤ w0 ⬝ᵥ vh h + t0 ⬝ᵥ m0 / Fintype.card η)
    (hopt : ∀ h, gainsIsOptimal (u h) p1 w1
      (tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h)) (c1 h) (v1h h)) :
    (∀ h, u h (ch h) (vh h) ≤ u h (c1 h) (v1h h)) ∧
      0 ≤ (0 : ι → ℝ) ⬝ᵥ m1 -
        ∑ h, tariffReformTransfer p1 p0 w1 w0 (t0 ⬝ᵥ m0 / Fintype.card η) (ch h) (vh h) :=
  grinolsWong_corollary_b hT h0 hz0 hmax1 hp0 hp1 hc hv hm0 hsmall hbud hopt
    (by rw [zero_dotProduct])

/-- Non-vacuity of `grinolsWong_juKrishna` with an initial situation that is not autarky: one good,
one factor, one household with utility `c − v²/2`, technology `y ≤ v`. Initially world price
`1`, no tariff, wage `1`, output `y⁰ = v⁰ = 1`, consumption `1/2`, so `m⁰ = −1/2 ≠ 0`; after the
reform prices are unchanged, the household chooses `(1, 1)` and `y¹ = v¹ = 1`. -/
theorem grinolsWong_juKrishna_instance :
    let one : Fin 1 → ℝ := fun _ => 1
    let half : Fin 1 → ℝ := fun _ => 1 / 2
    let m0 : Fin 1 → ℝ := half - one
    let u : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ c v => c 0 - v 0 ^ 2 / 2
    m0 ≠ 0 ∧ gainsConeTech gainsLinearTech ∧ (one, one) ∈ gainsLinearTech ∧
      gainsProfit one one one one = 0 ∧ gainsProfitMax gainsLinearTech one one one one ∧
      one = one + 0 ∧ ∑ _h : Fin 1, half = half ∧ ∑ _h : Fin 1, one = one ∧
      (∀ _h : Fin 1, one ⬝ᵥ half ≤ one ⬝ᵥ one + (0 : Fin 1 → ℝ) ⬝ᵥ m0 / Fintype.card (Fin 1)) ∧
      (∀ h, gainsIsOptimal (u h) one one
        (tariffReformTransfer one one one one ((0 : Fin 1 → ℝ) ⬝ᵥ m0 / Fintype.card (Fin 1))
          half one) one one) ∧
      0 ≤ (one - one) ⬝ᵥ m0 + (0 : Fin 1 → ℝ) ⬝ᵥ ((one - one) - m0) := by
  intro one half m0 u
  have hlin : gainsProfitMax gainsLinearTech one one one one := by
    refine ⟨⟨le_rfl, by norm_num [one]⟩, ?_⟩
    rintro q ⟨h1, -⟩
    simp only [gainsProfit, dotProduct, Fin.sum_univ_one, one]
    linarith
  refine ⟨?_, gainsLinearTech_cone, hlin.1, by simp [gainsProfit], hlin, by simp, by simp,
    by simp, fun _ => ?_, fun _ => ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrFun h 0
    norm_num [m0, half, one] at this
  · simp [dotProduct, half, one]
    norm_num
  · simp [tariffReformTransfer, dotProduct, one]
  · intro c' v' hb
    simp only [tariffReformTransfer, dotProduct, Fin.sum_univ_one, one, sub_self, zero_mul,
      Pi.zero_apply, zero_div, add_zero, one_mul, u] at hb ⊢
    nlinarith [sq_nonneg (v' 0 - 1)]

end Feenstra.GainsFromTrade
