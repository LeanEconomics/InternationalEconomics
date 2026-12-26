/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGainsFromTrade.LumpSumTransfers

/-!
# Dixit–Norman commodity taxes and subsidies (Feenstra, Chapter 6, pp. 183–186)

Producers face free-trade prices `(p, w)`; consumer taxes `pᵃ − p` on goods and subsidies
`wᵃ − w` on factors keep consumer prices at autarky levels.

Main results:
* `dixitNorman_consumer_prices`: consumers face `(pᵃ, wᵃ)`, so their optimal choices are the
  autarky ones.
* `equation_6_5`: the scheme's revenue equals the expression in (6.4) and is nonnegative.
* `dixitNorman_pollSubsidy`: when revenue is positive, an equal poll subsidy makes every locally
  nonsatiated household strictly better off than in autarky (instance
  `gainsLocallyNonsatiated_instance`).
* `dixitNorman_kink_revenue_zero`: if production stays at the autarky point (the moving-cost
  kink, p. 185), revenue is zero.
* `footnote_6_1_fixedFactor`: footnote 1 (p. 184): adding a fictitious fixed factor paid the
  profits turns any technology into a constant-returns one (`gainsHomogenised_cone`) in which the
  profit-maximising point earns zero profit.
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

/-- Feenstra, (6.5), p. 184: revenue from consumer taxes `pᵃ − p` on goods and subsidies `wᵃ − w`
on factors, given total consumption `C` and total factor supply `V`. -/
def dixitNormanRevenue (p pa : ι → ℝ) (w wa : κ → ℝ) (C : ι → ℝ) (V : κ → ℝ) : ℝ :=
  (pa - p) ⬝ᵥ C - (wa - w) ⬝ᵥ V

/-- Feenstra, p. 184: with the taxes and subsidies, consumers face the autarky prices
`(p + (pᵃ − p), w + (wᵃ − w)) = (pᵃ, wᵃ)`, so a choice is optimal for them exactly when it is
optimal at autarky prices. -/
theorem dixitNorman_consumer_prices (u : (ι → ℝ) → (κ → ℝ) → ℝ) (p pa : ι → ℝ) (w wa : κ → ℝ)
    (R : ℝ) (c : ι → ℝ) (v : κ → ℝ) :
    gainsIsOptimal u (p + (pa - p)) (w + (wa - w)) R c v ↔ gainsIsOptimal u pa wa R c v := by
  simp only [add_sub_cancel]

/-- Feenstra, (6.5), p. 184: with consumers at their autarky choices (`∑ cʰᵃ = yᵃ`,
`∑ vʰᵃ = vᵃ`), the tax-subsidy revenue is `(pᵃ − p)·yᵃ − (wᵃ − w)·vᵃ`, the same as the revenue
`−∑ Rʰ` of the lump-sum scheme (6.4), and is nonnegative. -/
theorem equation_6_5 {T : Set ((ι → ℝ) × (κ → ℝ))} {p pa y ya : ι → ℝ} {w wa v va : κ → ℝ}
    {ca : η → ι → ℝ} {vh : η → κ → ℝ} (hT : gainsConeTech T) (hmax : gainsProfitMax T p w y v)
    (ha : (ya, va) ∈ T) (hc : ∑ h, ca h = ya) (hv : ∑ h, vh h = va)
    (hza : gainsProfit pa wa ya va = 0) :
    dixitNormanRevenue p pa w wa (∑ h, ca h) (∑ h, vh h) = (pa - p) ⬝ᵥ ya - (wa - w) ⬝ᵥ va ∧
      dixitNormanRevenue p pa w wa (∑ h, ca h) (∑ h, vh h) =
        -∑ h, gainsTransfer p pa w wa (ca h) (vh h) ∧
      0 ≤ dixitNormanRevenue p pa w wa (∑ h, ca h) (∑ h, vh h) := by
  have h1 : dixitNormanRevenue p pa w wa (∑ h, ca h) (∑ h, vh h) =
      (pa - p) ⬝ᵥ ya - (wa - w) ⬝ᵥ va := by
    rw [dixitNormanRevenue, hc, hv]
  have h2 := (equation_6_4_identity (p := p) (w := w) hc hv hza).1
  refine ⟨h1, by rw [h1, h2], ?_⟩
  rw [h1, ← h2]
  exact equation_6_4 hT hmax ha hc hv hza

/-- Local nonsatiation in consumption at prices `p`: any bundle can be strictly improved on by
spending at most `ε > 0` more. -/
def gainsLocallyNonsatiated (u : (ι → ℝ) → (κ → ℝ) → ℝ) (p : ι → ℝ) : Prop :=
  ∀ c v, ∀ ε : ℝ, 0 < ε → ∃ c', p ⬝ᵥ c' ≤ p ⬝ᵥ c + ε ∧ u c v < u c' v

/-- Non-vacuity: `u(c, v) = c` with one good and price `1` is locally nonsatiated. -/
theorem gainsLocallyNonsatiated_instance :
    gainsLocallyNonsatiated (fun (c : Fin 1 → ℝ) (_ : Fin 1 → ℝ) => c 0) (fun _ => 1) := by
  intro c v ε hε
  refine ⟨fun _ => c 0 + ε / 2, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_one, one_mul]
    linarith
  · simp only
    linarith

/-- Feenstra, the poll subsidy, p. 184: if the tax-subsidy revenue `ρ` is positive and is
returned as an equal poll subsidy `ρ / H`, then every locally nonsatiated household that chooses
optimally at the autarky consumer prices is strictly better off than in autarky. -/
theorem dixitNorman_pollSubsidy [Nonempty η] {pa : ι → ℝ} {wa : κ → ℝ} {ρ : ℝ}
    {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ca c : η → ι → ℝ} {vh vf : η → κ → ℝ} (hρ : 0 < ρ)
    (hbud : ∀ h, pa ⬝ᵥ ca h ≤ wa ⬝ᵥ vh h) (hlns : ∀ h, gainsLocallyNonsatiated (u h) pa)
    (hopt : ∀ h, gainsIsOptimal (u h) pa wa (ρ / Fintype.card η) (c h) (vf h)) :
    ∀ h, u h (ca h) (vh h) < u h (c h) (vf h) := by
  intro h
  have hs : 0 < ρ / Fintype.card η := div_pos hρ (by exact_mod_cast Fintype.card_pos)
  obtain ⟨c', hc', hu⟩ := hlns h (ca h) (vh h) _ hs
  exact hu.trans_le ((hopt h).2 c' (vh h) (by linarith [hbud h]))

/-- Feenstra, the moving-cost kink, p. 185: if production does not respond to free-trade producer
prices, so that the profit-maximising free-trade point is the autarky point `(yᵃ, vᵃ)`, the
revenue (6.5) is zero and the scheme yields no gains. -/
theorem dixitNorman_kink_revenue_zero {T : Set ((ι → ℝ) × (κ → ℝ))} {p pa ya : ι → ℝ}
    {wa w va : κ → ℝ} {ca : η → ι → ℝ} {vh : η → κ → ℝ} (hT : gainsConeTech T)
    (hmax : gainsProfitMax T p w ya va) (hc : ∑ h, ca h = ya) (hv : ∑ h, vh h = va)
    (hza : gainsProfit pa wa ya va = 0) :
    dixitNormanRevenue p pa w wa (∑ h, ca h) (∑ h, vh h) = 0 := by
  rw [(equation_6_5 hT hmax hmax.1 hc hv hza).2.1, (equation_6_4_identity hc hv hza).2,
    gains_profit_zero_of_cone hT hmax, neg_zero]

/-- Append a last coordinate `r` to a factor vector (the fictitious fixed factor of footnote 1). -/
def gainsSnoc {M : ℕ} (v : Fin M → ℝ) (r : ℝ) : Fin (M + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) v r

/-- Feenstra, footnote 1, p. 184: the homogenisation of a technology `T` with factors `Fin M`: the
cone generated by the points `(y, (v, 1))`, with a fictitious fixed factor in the last slot. -/
def gainsHomogenised {M : ℕ} (T : Set ((ι → ℝ) × (Fin M → ℝ))) :
    Set ((ι → ℝ) × (Fin (M + 1) → ℝ)) :=
  {q | ∃ α : ℝ, 0 ≤ α ∧ ∃ z ∈ T, q = α • (z.1, gainsSnoc z.2 1)}

omit [Fintype ι] in
theorem gainsHomogenised_cone {M : ℕ} (T : Set ((ι → ℝ) × (Fin M → ℝ))) :
    gainsConeTech (gainsHomogenised T) := by
  rintro q ⟨α, hα, z, hz, rfl⟩ β hβ
  exact ⟨β * α, mul_nonneg hβ hα, z, hz, by rw [smul_smul]⟩

theorem gains_snoc_dotProduct {M : ℕ} (w v : Fin M → ℝ) (r t : ℝ) :
    gainsSnoc w r ⬝ᵥ gainsSnoc v t = w ⬝ᵥ v + r * t := by
  simp [gainsSnoc, dotProduct, Fin.sum_univ_castSucc]

/-- Feenstra, footnote 1, p. 184: if `(y, v)` maximises profit on an arbitrary technology `T`
(for instance one with decreasing returns), then paying the profits `π = p·y − w·v` to a
fictitious fixed factor in unit supply gives a constant-returns technology on which
`(y, (v, 1))` maximises profit at prices `(p, (w, π))` and earns zero profit. -/
theorem footnote_6_1_fixedFactor {M : ℕ} {T : Set ((ι → ℝ) × (Fin M → ℝ))} {p y : ι → ℝ}
    {w v : Fin M → ℝ} (h : gainsProfitMax T p w y v) :
    gainsConeTech (gainsHomogenised T) ∧
      gainsProfitMax (gainsHomogenised T) p (gainsSnoc w (gainsProfit p w y v)) y
        (gainsSnoc v 1) ∧
      gainsProfit p (gainsSnoc w (gainsProfit p w y v)) y (gainsSnoc v 1) = 0 := by
  have hz : gainsProfit p (gainsSnoc w (gainsProfit p w y v)) y (gainsSnoc v 1) = 0 := by
    unfold gainsProfit
    rw [gains_snoc_dotProduct]
    ring
  refine ⟨gainsHomogenised_cone T, ⟨⟨1, zero_le_one, (y, v), h.1, by rw [one_smul]⟩, ?_⟩, hz⟩
  rintro q ⟨α, hα, z, hzT, rfl⟩
  rw [hz, gainsProfit_smul]
  have hle := h.2 z hzT
  have : gainsProfit p (gainsSnoc w (gainsProfit p w y v)) (z.1, gainsSnoc z.2 1).1
      (z.1, gainsSnoc z.2 1).2 = gainsProfit p w z.1 z.2 - gainsProfit p w y v := by
    simp only [gainsProfit]
    rw [gains_snoc_dotProduct]
    ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos hα (by linarith)

end Feenstra.GainsFromTrade
