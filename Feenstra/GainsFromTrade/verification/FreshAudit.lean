import Mathlib
import MWGProduction.Profit
import FeenstraTwoSectorModels.Basic
import MWGClassicalDemand.DualitySupport
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gains from trade with lump-sum transfers (Feenstra, Chapter 6, pp. 179–182)

The setting: goods indexed by a finite type `ι`, factors by `κ`, households by `η`. Household `h`
consumes `c h : ι → ℝ` and supplies factors `v h : κ → ℝ`. The economy's technology is a set
`T` of feasible output–input pairs `(y, v)`; under constant returns it is a cone
(`gainsConeTech`). Profits are `p·y − w·v` (`gainsProfit`).

Main results:
* `gains_profit_zero_of_cone`: under constant returns, maximal profit is zero; the MWG bridge
  `gains_profitFn_eq_zero` restates this with `MWG.Production.profitFn` on the netput image.
* `equation_6_3`: under the Dixit–Norman transfers (6.3) the autarky bundle is affordable at
  free-trade prices exactly when it satisfies the autarky budget (6.1).
* `equation_6_4_identity`, `equation_6_4`: government revenue `−∑ Rʰ = −(p·yᵃ − w·vᵃ) ≥ 0`.
* `equation_6_4_prime`, `equation_6_4_strict_iff`, `equation_6_4_prime_gdp`: with fixed factor
  supplies the revenue is `p·y − p·yᵃ`, strictly positive iff the autarky point is not
  profit-maximising at free-trade prices; for two goods it is GDP minus `p·yᵃ`.
* `gainsFromTrade_lumpSum`: no household is worse off and the budget is nonnegative;
  `gainsFromTrade_lumpSum_instance` is a concrete economy satisfying all its hypotheses.
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

/-- Feenstra, p. 179: profits `p·y − w·v` of the production point `(y, v)` at prices `(p, w)`. -/
def gainsProfit (p : ι → ℝ) (w : κ → ℝ) (y : ι → ℝ) (v : κ → ℝ) : ℝ := p ⬝ᵥ y - w ⬝ᵥ v

/-- Feenstra, p. 179: `(y, v)` is feasible and profit-maximising on `T` at prices `(p, w)`. -/
def gainsProfitMax (T : Set ((ι → ℝ) × (κ → ℝ))) (p : ι → ℝ) (w : κ → ℝ) (y : ι → ℝ)
    (v : κ → ℝ) : Prop :=
  (y, v) ∈ T ∧ ∀ q ∈ T, gainsProfit p w q.1 q.2 ≤ gainsProfit p w y v

/-- Feenstra, p. 179: constant returns to scale, the technology is a cone. -/
def gainsConeTech (T : Set ((ι → ℝ) × (κ → ℝ))) : Prop := ∀ q ∈ T, ∀ α : ℝ, 0 ≤ α → α • q ∈ T

/-- Feenstra, (6.3), p. 180: the Dixit–Norman lump-sum transfer `(p − pᵃ)·cʰᵃ − (w − wᵃ)·vʰᵃ`. -/
def gainsTransfer (p pa : ι → ℝ) (w wa : κ → ℝ) (c : ι → ℝ) (v : κ → ℝ) : ℝ :=
  (p - pa) ⬝ᵥ c - (w - wa) ⬝ᵥ v

/-- A household choice `(c, v)` is optimal for utility `u` on the budget `p·c ≤ w·v + R`. -/
def gainsIsOptimal (u : (ι → ℝ) → (κ → ℝ) → ℝ) (p : ι → ℝ) (w : κ → ℝ) (R : ℝ) (c : ι → ℝ)
    (v : κ → ℝ) : Prop :=
  p ⬝ᵥ c ≤ w ⬝ᵥ v + R ∧ ∀ c' v', p ⬝ᵥ c' ≤ w ⬝ᵥ v' + R → u c' v' ≤ u c v

theorem gainsProfit_smul (p : ι → ℝ) (w : κ → ℝ) (q : (ι → ℝ) × (κ → ℝ)) (α : ℝ) :
    gainsProfit p w (α • q).1 (α • q).2 = α * gainsProfit p w q.1 q.2 := by
  simp only [gainsProfit, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  ring

/-- Feenstra, p. 179: under constant returns, maximal profits are zero. -/
theorem gains_profit_zero_of_cone {T : Set ((ι → ℝ) × (κ → ℝ))} {p : ι → ℝ} {w : κ → ℝ}
    {y : ι → ℝ} {v : κ → ℝ} (hT : gainsConeTech T) (h : gainsProfitMax T p w y v) :
    gainsProfit p w y v = 0 := by
  have h0 := h.2 _ (hT _ h.1 0 le_rfl)
  have h2 := h.2 _ (hT _ h.1 2 (by norm_num))
  rw [gainsProfit_smul] at h0 h2
  simp only at h0 h2
  linarith

/-- Feenstra, p. 181: under constant returns, a feasible point earns at most zero profit at prices
where some point maximises profit. -/
theorem gains_profit_le_zero {T : Set ((ι → ℝ) × (κ → ℝ))} {p : ι → ℝ} {w : κ → ℝ}
    {y ya : ι → ℝ} {v va : κ → ℝ} (hT : gainsConeTech T) (h : gainsProfitMax T p w y v)
    (ha : (ya, va) ∈ T) : gainsProfit p w ya va ≤ 0 := by
  have := h.2 _ ha
  rw [gains_profit_zero_of_cone hT h] at this
  exact this

/-- The netput vector `(y, −v)` of a production point, for the bridge to MWG's profit function. -/
def gainsNetput {N M : ℕ} (q : (Fin N → ℝ) × (Fin M → ℝ)) : Fin (N + M) → ℝ :=
  Fin.append q.1 (-q.2)

theorem gains_append_dotProduct {N M : ℕ} (p y : Fin N → ℝ) (w v : Fin M → ℝ) :
    Fin.append p w ⬝ᵥ gainsNetput (y, v) = gainsProfit p w y v := by
  simp only [gainsNetput, gainsProfit, dotProduct, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Feenstra, p. 179, via MWG (Section 5.C): under constant returns and with a profit-maximising
point, the MWG profit function `π(p, w)` of the netput technology is zero. -/
theorem gains_profitFn_eq_zero {N M : ℕ} {T : Set ((Fin N → ℝ) × (Fin M → ℝ))}
    {p : Fin N → ℝ} {w : Fin M → ℝ} {y : Fin N → ℝ} {v : Fin M → ℝ}
    (hT : gainsConeTech T) (h : gainsProfitMax T p w y v) :
    MWG.Production.profitFn (gainsNetput '' T) (Fin.append p w) = 0 := by
  have hz := gains_profit_zero_of_cone hT h
  apply le_antisymm
  · apply MWG.Production.profitFn_le
    rintro _ ⟨q, hq, rfl⟩
    have := h.2 q hq
    rw [show gainsNetput q = gainsNetput (q.1, q.2) from rfl, gains_append_dotProduct]
    exact_mod_cast this.trans hz.le
  · have := MWG.Production.le_profitFn (p := Fin.append p w) (Set.mem_image_of_mem gainsNetput h.1)
    rwa [gains_append_dotProduct, hz, EReal.coe_zero] at this

/-- Feenstra, (6.3), p. 180: with the transfers (6.3), the autarky bundle satisfies the free-trade
budget (6.2) `p·cʰᵃ ≤ w·vʰᵃ + Rʰ` exactly when it satisfies the autarky budget (6.1)
`pᵃ·cʰᵃ ≤ wᵃ·vʰᵃ`. -/
theorem equation_6_3 (p pa : ι → ℝ) (w wa : κ → ℝ) (c : ι → ℝ) (v : κ → ℝ) :
    p ⬝ᵥ c ≤ w ⬝ᵥ v + gainsTransfer p pa w wa c v ↔ pa ⬝ᵥ c ≤ wa ⬝ᵥ v := by
  simp only [gainsTransfer, sub_dotProduct]
  constructor <;> intro h <;> linarith

/-- Feenstra, (6.3), p. 180, the equality form: `p·c − w·v = Rʰ ⇔ pᵃ·c = wᵃ·v`. -/
theorem equation_6_3_eq (p pa : ι → ℝ) (w wa : κ → ℝ) (c : ι → ℝ) (v : κ → ℝ) :
    p ⬝ᵥ c - w ⬝ᵥ v = gainsTransfer p pa w wa c v ↔ pa ⬝ᵥ c = wa ⬝ᵥ v := by
  simp only [gainsTransfer, sub_dotProduct]
  constructor <;> intro h <;> linarith

theorem gains_sum_dotProduct (a : ι → ℝ) (c : η → ι → ℝ) :
    ∑ h, a ⬝ᵥ c h = a ⬝ᵥ ∑ h, c h := (dotProduct_sum a univ c).symm

/-- Feenstra, (6.4), p. 181, the identities: using `∑ cʰᵃ = yᵃ`, `∑ vʰᵃ = vᵃ` and zero autarky
profits, `−∑ Rʰ = (pᵃ − p)·yᵃ − (wᵃ − w)·vᵃ = −(p·yᵃ − w·vᵃ)`. (The book attributes zero autarky
profits to "(6.2)"; that equation is the free-trade budget, the zero-profit condition on p. 179 is
unnumbered.) -/
theorem equation_6_4_identity {p pa ya : ι → ℝ} {w wa va : κ → ℝ} {ca : η → ι → ℝ}
    {vh : η → κ → ℝ} (hc : ∑ h, ca h = ya) (hv : ∑ h, vh h = va)
    (hza : gainsProfit pa wa ya va = 0) :
    -∑ h, gainsTransfer p pa w wa (ca h) (vh h) = (pa - p) ⬝ᵥ ya - (wa - w) ⬝ᵥ va ∧
      -∑ h, gainsTransfer p pa w wa (ca h) (vh h) = -gainsProfit p w ya va := by
  have hsum : ∑ h, gainsTransfer p pa w wa (ca h) (vh h) = (p - pa) ⬝ᵥ ya - (w - wa) ⬝ᵥ va := by
    simp only [gainsTransfer, Finset.sum_sub_distrib, gains_sum_dotProduct, hc, hv]
  rw [hsum]
  unfold gainsProfit at hza ⊢
  simp only [sub_dotProduct] at *
  constructor <;> linarith

/-- Feenstra, (6.4), p. 181: the Dixit–Norman transfers raise nonnegative revenue,
`−∑ Rʰ ≥ 0`, because the autarky point is feasible at free-trade prices and maximal profits are
zero under constant returns. -/
theorem equation_6_4 {T : Set ((ι → ℝ) × (κ → ℝ))} {p pa y ya : ι → ℝ} {w wa v va : κ → ℝ}
    {ca : η → ι → ℝ} {vh : η → κ → ℝ} (hT : gainsConeTech T) (hmax : gainsProfitMax T p w y v)
    (ha : (ya, va) ∈ T) (hc : ∑ h, ca h = ya) (hv : ∑ h, vh h = va)
    (hza : gainsProfit pa wa ya va = 0) :
    0 ≤ -∑ h, gainsTransfer p pa w wa (ca h) (vh h) := by
  rw [(equation_6_4_identity hc hv hza).2]
  linarith [gains_profit_le_zero hT hmax ha]

/-- Feenstra, (6.4), p. 182: revenue is strictly positive exactly when the autarky point
`(yᵃ, vᵃ)` is not profit-maximising at free-trade prices (the efficiency gain). -/
theorem equation_6_4_strict_iff {T : Set ((ι → ℝ) × (κ → ℝ))} {p pa y ya : ι → ℝ}
    {w wa v va : κ → ℝ} {ca : η → ι → ℝ} {vh : η → κ → ℝ} (hT : gainsConeTech T)
    (hmax : gainsProfitMax T p w y v) (ha : (ya, va) ∈ T) (hc : ∑ h, ca h = ya)
    (hv : ∑ h, vh h = va) (hza : gainsProfit pa wa ya va = 0) :
    0 < -∑ h, gainsTransfer p pa w wa (ca h) (vh h) ↔ ¬ gainsProfitMax T p w ya va := by
  rw [(equation_6_4_identity hc hv hza).2]
  have hz := gains_profit_zero_of_cone hT hmax
  constructor
  · intro hpos hmaxa
    have := gains_profit_zero_of_cone hT hmaxa
    linarith
  · intro hn
    by_contra hle
    apply hn
    refine ⟨ha, fun q hq => ?_⟩
    have := hmax.2 q hq
    linarith

/-- Feenstra, (6.4′), p. 182: if total factor supplies do not change (`v = vᵃ`), revenue equals
the gain in the value of output at free-trade prices, `−∑ Rʰ = p·y − p·yᵃ ≥ 0`. -/
theorem equation_6_4_prime {T : Set ((ι → ℝ) × (κ → ℝ))} {p pa y ya : ι → ℝ}
    {w wa v va : κ → ℝ} {ca : η → ι → ℝ} {vh : η → κ → ℝ} (hT : gainsConeTech T)
    (hmax : gainsProfitMax T p w y v) (ha : (ya, va) ∈ T) (hc : ∑ h, ca h = ya)
    (hv : ∑ h, vh h = va) (hza : gainsProfit pa wa ya va = 0) (hfix : v = va) :
    -∑ h, gainsTransfer p pa w wa (ca h) (vh h) = p ⬝ᵥ y - p ⬝ᵥ ya ∧
      0 ≤ p ⬝ᵥ y - p ⬝ᵥ ya := by
  have hz := gains_profit_zero_of_cone hT hmax
  have h4 := equation_6_4 hT hmax ha hc hv hza
  rw [(equation_6_4_identity hc hv hza).2] at h4 ⊢
  subst hfix
  unfold gainsProfit at hz h4 ⊢
  constructor <;> linarith

/-- Feenstra, (6.4′) and Figure 6.2, p. 182, two goods: if the free-trade output `y` attains the
GDP function `max {p·y' : y' ∈ S}` of the production possibility set `S` (Chapter 1's
`twoSectorGDP`) and the autarky output is in `S`, the revenue `p·y − p·yᵃ` is GDP minus `p·yᵃ`,
hence nonnegative. -/
theorem equation_6_4_prime_gdp {S : Set (Fin 2 → ℝ)} {p y ya : Fin 2 → ℝ}
    (hbdd : BddAbove ((fun z => p ⬝ᵥ z) '' S)) (hy : p ⬝ᵥ y = TwoSectorModels.twoSectorGDP S p)
    (hya : ya ∈ S) :
    p ⬝ᵥ y - p ⬝ᵥ ya = TwoSectorModels.twoSectorGDP S p - p ⬝ᵥ ya ∧ 0 ≤ p ⬝ᵥ y - p ⬝ᵥ ya := by
  refine ⟨by rw [hy], ?_⟩
  have : p ⬝ᵥ ya ≤ TwoSectorModels.twoSectorGDP S p := le_csSup hbdd ⟨ya, hya, rfl⟩
  linarith

/-- Feenstra, Pareto gains from trade with lump-sum transfers, pp. 180–182: with the transfers
(6.3), every household that chooses optimally at free-trade prices is at least as well off as in
autarky, and government revenue `−∑ Rʰ` is nonnegative. -/
theorem gainsFromTrade_lumpSum {T : Set ((ι → ℝ) × (κ → ℝ))} {p pa y ya : ι → ℝ}
    {w wa v va : κ → ℝ} {u : η → (ι → ℝ) → (κ → ℝ) → ℝ} {ca c : η → ι → ℝ} {vh vf : η → κ → ℝ}
    (hT : gainsConeTech T) (hmax : gainsProfitMax T p w y v) (ha : (ya, va) ∈ T)
    (hc : ∑ h, ca h = ya) (hv : ∑ h, vh h = va) (hza : gainsProfit pa wa ya va = 0)
    (hbud : ∀ h, pa ⬝ᵥ ca h ≤ wa ⬝ᵥ vh h)
    (hopt : ∀ h, gainsIsOptimal (u h) p w (gainsTransfer p pa w wa (ca h) (vh h)) (c h) (vf h)) :
    (∀ h, u h (ca h) (vh h) ≤ u h (c h) (vf h)) ∧
      0 ≤ -∑ h, gainsTransfer p pa w wa (ca h) (vh h) :=
  ⟨fun h => (hopt h).2 _ _ ((equation_6_3 p pa w wa _ _).2 (hbud h)),
    equation_6_4 hT hmax ha hc hv hza⟩

/-- The one-good, one-factor technology `y ≤ v`, `v ≥ 0` (a cone). -/
def gainsLinearTech : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {q | q.1 0 ≤ q.2 0 ∧ 0 ≤ q.2 0}

theorem gainsLinearTech_cone : gainsConeTech gainsLinearTech := by
  rintro q ⟨h1, h2⟩ α hα
  simp only [gainsLinearTech, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left h1 hα, mul_nonneg hα h2⟩

/-- Non-vacuity of `gainsFromTrade_lumpSum`: one good, one factor, one household with utility
`u(c, v) = c − v²/2` and technology `y ≤ v`; autarky and free-trade prices `(1, 1)`, autarky
point `(1, 1)` and free-trade choice `(1, 1)`. All hypotheses hold. -/
theorem gainsFromTrade_lumpSum_instance :
    let p : Fin 1 → ℝ := fun _ => 1
    let one : Fin 1 → ℝ := fun _ => 1
    let u : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ c v => c 0 - v 0 ^ 2 / 2
    gainsConeTech gainsLinearTech ∧ gainsProfitMax gainsLinearTech p p one one ∧
      (one, one) ∈ gainsLinearTech ∧ ∑ _h : Fin 1, one = one ∧ gainsProfit p p one one = 0 ∧
      (∀ _h : Fin 1, p ⬝ᵥ one ≤ p ⬝ᵥ one) ∧
      ∀ h, gainsIsOptimal (u h) p p (gainsTransfer p p p p one one) one one := by
  intro p one u
  refine ⟨gainsLinearTech_cone, ⟨⟨le_rfl, by norm_num [one]⟩, ?_⟩, ⟨le_rfl, by norm_num [one]⟩,
    by simp, by simp [gainsProfit, p, one, dotProduct], fun _ => le_rfl, fun _ => ⟨?_, ?_⟩⟩
  · rintro q ⟨h1, -⟩
    simp only [gainsProfit, dotProduct, Fin.sum_univ_one, p, one]
    linarith
  · simp [gainsTransfer, dotProduct, p, one]
  · intro c' v' hb
    simp only [gainsTransfer, dotProduct, Fin.sum_univ_one, p, one, sub_self,
      add_zero, one_mul, u] at hb ⊢
    nlinarith [sq_nonneg (v' 0 - 1)]

end Feenstra.GainsFromTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Regional trade agreements: Kemp–Wan and Krishna–Panagariya (Feenstra, pp. 192–196)

Goods are indexed by `Fin 4 × Fin N` (the book's 4N goods): block `0` is produced in the union
and sent to the union, block `1` produced and sent outside, block `2` produced in the union and
sent outside, block `3` produced outside and sent into the union. Union members are a finite type
`γ`; each country has households indexed by `η` (the same index type in every member, a
simplification of the book's setting).

**The gap in the printed proofs (pp. 194, 196).** World prices `p*` include the prices of
intra-union goods (block `0`), which change when intra-union tariffs are removed; only external
prices (blocks `2`, `3`) are held fixed. The per-country bound from (6.10) therefore keeps the
term `(p*⁰ − p*¹)·mⁱ⁰` on block `0`, which the printed proofs drop.
* Kemp–Wan survives if the intra-union transfer to country `i` is
  `−[(p*⁰ − p*¹)·mⁱ⁰ + t¹·(mⁱ¹ − mⁱ⁰)]` (`kempWanTransfer`) instead of the printed
  `−t¹·(mⁱ¹ − mⁱ⁰)`: these transfers still sum to zero (`kempWan`).
* Krishna–Panagariya needs an extra hypothesis, e.g. a nonnegative intra-FTA terms-of-trade
  term (`krishnaPanagariya`; special cases `krishnaPanagariya_intraPricesFixed`,
  `krishnaPanagariya_noInitialIntraTrade`), or intra-FTA transfers
  (`krishnaPanagariya_withTransfers`).
* `kempWan_printed_false` and `krishnaPanagariya_printed_false`: an explicit two-country instance
  of the hypotheses used by the printed proofs, with no production gains, in which the exporting
  member's budget falls below the printed bound `t¹·(mⁱ¹ − mⁱ⁰)`.

Also: `tradeDiversion_revenue` and `tradeDiversion_example` (p. 193, `t¹·(mⁱ¹ − mⁱ⁰) < 0`),
`equation_6_13_implies_6_12` (p. 195) and `krishnaPanagariya_transshipment` (p. 196).
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {N : ℕ} {γ κ η : Type*} [Fintype γ] [Fintype κ] [Fintype η]

/-- The dot product over the 4N goods, split into the four blocks. -/
theorem regional_dot_blocks (a b : Fin 4 × Fin N → ℝ) :
    a ⬝ᵥ b = ∑ n, a (0, n) * b (0, n) + ∑ n, a (1, n) * b (1, n) + ∑ n, a (2, n) * b (2, n) +
      ∑ n, a (3, n) * b (3, n) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]

/-- Feenstra, p. 193, trade diversion: if the post-union tariff is zero on intra-union goods and a
member shifts imports `δ` from outside suppliers (block `3`) to union suppliers (block `0`), with
nothing else changing, then `t¹·(mⁱ¹ − mⁱ⁰) = −∑ₙ t¹₍₃,ₙ₎ δₙ`. -/
theorem tradeDiversion_revenue {t1 m0 m1 : Fin 4 × Fin N → ℝ} {δ : Fin N → ℝ}
    (ht0 : ∀ n, t1 (0, n) = 0) (h0 : ∀ n, m1 (0, n) - m0 (0, n) = δ n)
    (h1 : ∀ n, m1 (1, n) = m0 (1, n)) (h2 : ∀ n, m1 (2, n) = m0 (2, n))
    (h3 : ∀ n, m1 (3, n) - m0 (3, n) = -δ n) :
    t1 ⬝ᵥ (m1 - m0) = -∑ n, t1 (3, n) * δ n := by
  rw [regional_dot_blocks]
  simp only [Pi.sub_apply, ht0, h0, h1, h2, h3, zero_mul, sub_self, mul_zero, sum_const_zero,
    zero_add, mul_neg, sum_neg_distrib]

/-- Feenstra, p. 193: trade diversion with nonnegative external tariffs and nonnegative diverted
quantities, one of them positive on a good with a positive tariff, lowers tariff revenue at the
post-union tariffs: `t¹·(mⁱ¹ − mⁱ⁰) < 0`. -/
theorem tradeDiversion_revenue_neg {t1 m0 m1 : Fin 4 × Fin N → ℝ} {δ : Fin N → ℝ}
    (ht0 : ∀ n, t1 (0, n) = 0) (h0 : ∀ n, m1 (0, n) - m0 (0, n) = δ n)
    (h1 : ∀ n, m1 (1, n) = m0 (1, n)) (h2 : ∀ n, m1 (2, n) = m0 (2, n))
    (h3 : ∀ n, m1 (3, n) - m0 (3, n) = -δ n) (htpos : ∀ n, 0 ≤ t1 (3, n)) (hδ : ∀ n, 0 ≤ δ n)
    (n₀ : Fin N) (ht₀ : 0 < t1 (3, n₀)) (hδ₀ : 0 < δ n₀) :
    t1 ⬝ᵥ (m1 - m0) < 0 := by
  rw [tradeDiversion_revenue ht0 h0 h1 h2 h3, neg_neg_iff_pos]
  exact Finset.sum_pos' (fun n _ => mul_nonneg (htpos n) (hδ n))
    ⟨n₀, mem_univ _, mul_pos ht₀ hδ₀⟩

/-- Feenstra, p. 193, an example of trade diversion: one good, external tariff `1`, one unit of
imports moves from the outside supplier to a union supplier, and `t¹·(mⁱ¹ − mⁱ⁰) = −1 < 0`. -/
theorem tradeDiversion_example :
    let t1 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 3 then 1 else 0
    let m0 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 3 then 1 else 0
    let m1 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 0 then 1 else 0
    t1 ⬝ᵥ (m1 - m0) = -1 := by
  intro t1 m0 m1
  rw [regional_dot_blocks]
  simp [t1, m0, m1]

/-- Feenstra, p. 194: the corrected Kemp–Wan intra-union transfer received by member `i`,
`−[(p*⁰ − p*¹)·mⁱ⁰ + t¹·(mⁱ¹ − mⁱ⁰)]` (the book prints `−t¹·(mⁱ¹ − mⁱ⁰)`). -/
def kempWanTransfer (ps0 ps1 t1 m0 m1 : Fin 4 × Fin N → ℝ) : ℝ :=
  -((ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0))

/-- With external prices fixed (blocks `2`, `3`) and the rest of the world's net exports zero
on blocks `0`, `1`, the value `(p*⁰ − p*¹)·x*` is zero. -/
theorem kempWan_tot_zero {ps0 ps1 xs : Fin 4 × Fin N → ℝ}
    (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n)) :
    (ps0 - ps1) ⬝ᵥ xs = 0 := by
  rw [regional_dot_blocks]
  simp [(hx _).1, (hx _).2, (hfix _).1, (hfix _).2]

/-- Feenstra, the Kemp–Wan transfers are self-financing, p. 194: with (6.11) `∑ᵢ mⁱ⁰ = x*`,
(6.12) `∑ᵢ mⁱ¹ = x*`, fixed external prices and `x*` zero on blocks `0`, `1`, the corrected
transfers sum to zero (and so do the printed ones, `∑ᵢ t¹·(mⁱ¹ − mⁱ⁰) = 0`). -/
theorem kempWan_transfers_sum_zero {ps0 ps1 t1 xs : Fin 4 × Fin N → ℝ}
    {m0 m1 : γ → Fin 4 × Fin N → ℝ} (h611 : ∑ i, m0 i = xs) (h612 : ∑ i, m1 i = xs)
    (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n)) :
    ∑ i, kempWanTransfer ps0 ps1 t1 (m0 i) (m1 i) = 0 ∧ ∑ i, t1 ⬝ᵥ (m1 i - m0 i) = 0 := by
  have hs : ∑ i, t1 ⬝ᵥ (m1 i - m0 i) = 0 := by
    simp only [dotProduct_sub, sum_sub_distrib, gains_sum_dotProduct, h611, h612, sub_self]
  refine ⟨?_, hs⟩
  simp only [kempWanTransfer, sum_neg_distrib, sum_add_distrib, hs, gains_sum_dotProduct, h611,
    kempWan_tot_zero hx hfix, add_zero, neg_zero]

/-- Feenstra, Theorem (Kemp and Wan 1976; Grinols 1981), p. 194, with the corrected transfers:
members of a customs union with a common external tariff `t¹` that leaves world prices of external
trade and the rest of the world's net exports unchanged ((6.11)–(6.12)) apply the transfers (6.8)
within each country. Then no household is worse off, each member's budget plus its intra-union
transfer `kempWanTransfer` is nonnegative, and the intra-union transfers sum to zero. The
existence of such a `t¹` (Kemp and Wan's fixed-point argument) is a hypothesis here. -/
theorem kempWan [Nonempty η] {T : γ → Set ((Fin 4 × Fin N → ℝ) × (κ → ℝ))}
    {ps0 ps1 t1 xs : Fin 4 × Fin N → ℝ} {t0 p0 p1 c0 y0 y1 m0 m1 : γ → Fin 4 × Fin N → ℝ}
    {w0 w1 v0 v1 : γ → κ → ℝ} {u : γ → η → (Fin 4 × Fin N → ℝ) → (κ → ℝ) → ℝ}
    {ch c1 : γ → η → Fin 4 × Fin N → ℝ} {vh v1h : γ → η → κ → ℝ}
    (hT : ∀ i, gainsConeTech (T i)) (h0 : ∀ i, (y0 i, v0 i) ∈ T i)
    (hz0 : ∀ i, gainsProfit (p0 i) (w0 i) (y0 i) (v0 i) = 0)
    (hmax1 : ∀ i, gainsProfitMax (T i) (p1 i) (w1 i) (y1 i) (v1 i))
    (hp0 : ∀ i, p0 i = ps0 + t0 i) (hp1 : ∀ i, p1 i = ps1 + t1)
    (hc : ∀ i, ∑ h, ch i h = c0 i) (hv : ∀ i, ∑ h, vh i h = v0 i)
    (hm0 : ∀ i, m0 i = c0 i - y0 i)
    (hbud : ∀ i h, p0 i ⬝ᵥ ch i h ≤ w0 i ⬝ᵥ vh i h + t0 i ⬝ᵥ m0 i / Fintype.card η)
    (hopt : ∀ i h, gainsIsOptimal (u i h) (p1 i) (w1 i)
      (tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i) (t0 i ⬝ᵥ m0 i / Fintype.card η)
        (ch i h) (vh i h)) (c1 i h) (v1h i h))
    (h611 : ∑ i, m0 i = xs) (h612 : ∑ i, m1 i = xs) (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n)) :
    (∀ i h, u i h (ch i h) (vh i h) ≤ u i h (c1 i h) (v1h i h)) ∧
      (∀ i, 0 ≤ t1 ⬝ᵥ m1 i - ∑ h, tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i)
          (t0 i ⬝ᵥ m0 i / Fintype.card η) (ch i h) (vh i h) +
        kempWanTransfer ps0 ps1 t1 (m0 i) (m1 i)) ∧
      ∑ i, kempWanTransfer ps0 ps1 t1 (m0 i) (m1 i) = 0 := by
  refine ⟨fun i h => (hopt i h).2 _ _ ((equation_6_9 _ _ _ _ _ _ _).2 (hbud i h)), fun i => ?_,
    (kempWan_transfers_sum_zero h611 h612 hx hfix).1⟩
  have := equation_6_10 (m1 := m1 i) (hT i) (h0 i) (hz0 i) (hmax1 i) (hp0 i) (hp1 i) (hc i)
    (hv i) (hm0 i)
  unfold kempWanTransfer
  linarith

/-- Feenstra, (6.13) implies (6.12), p. 195: if each member's external trade (blocks `2`, `3`) is
unchanged, block-`1` trade is zero, and intra-union trade nets out (`∑ᵢ mⁱ¹ = 0` on block `0`),
then total union imports still equal `x*(p*⁰)`. -/
theorem equation_6_13_implies_6_12 {xs : Fin 4 × Fin N → ℝ} {m0 m1 : γ → Fin 4 × Fin N → ℝ}
    (h611 : ∑ i, m0 i = xs) (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (h613 : ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n))
    (hblock1 : ∀ i n, m1 i (1, n) = 0) (hclear : ∀ n, ∑ i, m1 i (0, n) = 0) :
    ∑ i, m1 i = xs := by
  funext ⟨b, n⟩
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
  · rw [Finset.sum_apply, hclear n, (hx n).1]
  · rw [Finset.sum_apply, (hx n).2]
    simp [hblock1]
  · rw [← h611, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => ((h613 i n).1).symm
  · rw [← h611, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => ((h613 i n).2).symm

omit [Fintype γ] in
/-- Feenstra, p. 196: transshipment through a low-tariff member, which changes some member's
imports from outside the FTA, violates (6.13). -/
theorem krishnaPanagariya_transshipment {m0 m1 : γ → Fin 4 × Fin N → ℝ} (i : γ) (n : Fin N)
    (hship : m1 i (3, n) ≠ m0 i (3, n)) :
    ¬ ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n) :=
  fun h => hship (h i n).2.symm

/-- The intra-FTA terms-of-trade term `∑ₙ (p*⁰ − p*¹)₍₀,ₙ₎ m⁰₍₀,ₙ₎` that the printed proofs
drop. -/
def krishnaPanagariyaIntraToT (ps0 ps1 m0 : Fin 4 × Fin N → ℝ) : ℝ :=
  ∑ n, (ps0 (0, n) - ps1 (0, n)) * m0 (0, n)

/-- Feenstra, p. 196: under the Krishna–Panagariya conditions the (6.10) bound
`(p*⁰ − p*¹)·mⁱ⁰ + tⁱ¹·(mⁱ¹ − mⁱ⁰)` reduces to the intra-FTA terms-of-trade term, not to zero. -/
theorem krishnaPanagariya_bound_eq {ps0 ps1 t1 m0 m1 : Fin 4 × Fin N → ℝ}
    (ht0 : ∀ n, t1 (0, n) = 0) (hb1 : ∀ n, m0 (1, n) = 0 ∧ m1 (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n))
    (h613 : ∀ n, m0 (2, n) = m1 (2, n) ∧ m0 (3, n) = m1 (3, n)) :
    (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) = krishnaPanagariyaIntraToT ps0 ps1 m0 := by
  rw [regional_dot_blocks, regional_dot_blocks, krishnaPanagariyaIntraToT]
  simp [ht0, (hb1 _).1, (hb1 _).2, (hfix _).1, (hfix _).2, (h613 _).1, (h613 _).2]

omit [Fintype γ] in
/-- Feenstra, Theorem (Krishna and Panagariya 2002), p. 195, with the needed extra hypothesis:
members of a free-trade area with member-specific external tariffs `tⁱ¹` (zero on intra-FTA goods)
keeping each member's external trade unchanged (6.13) and external world prices fixed apply the
transfers (6.8) within each country. If, in addition, each member's intra-FTA terms-of-trade term
is nonnegative (`hintra`), then no household is worse off and every member's budget is
nonnegative. -/
theorem krishnaPanagariya [Nonempty η] {T : γ → Set ((Fin 4 × Fin N → ℝ) × (κ → ℝ))}
    {ps0 ps1 : Fin 4 × Fin N → ℝ} {t0 t1 p0 p1 c0 y0 y1 m0 m1 : γ → Fin 4 × Fin N → ℝ}
    {w0 w1 v0 v1 : γ → κ → ℝ} {u : γ → η → (Fin 4 × Fin N → ℝ) → (κ → ℝ) → ℝ}
    {ch c1 : γ → η → Fin 4 × Fin N → ℝ} {vh v1h : γ → η → κ → ℝ}
    (hT : ∀ i, gainsConeTech (T i)) (h0 : ∀ i, (y0 i, v0 i) ∈ T i)
    (hz0 : ∀ i, gainsProfit (p0 i) (w0 i) (y0 i) (v0 i) = 0)
    (hmax1 : ∀ i, gainsProfitMax (T i) (p1 i) (w1 i) (y1 i) (v1 i))
    (hp0 : ∀ i, p0 i = ps0 + t0 i) (hp1 : ∀ i, p1 i = ps1 + t1 i)
    (hc : ∀ i, ∑ h, ch i h = c0 i) (hv : ∀ i, ∑ h, vh i h = v0 i)
    (hm0 : ∀ i, m0 i = c0 i - y0 i)
    (hbud : ∀ i h, p0 i ⬝ᵥ ch i h ≤ w0 i ⬝ᵥ vh i h + t0 i ⬝ᵥ m0 i / Fintype.card η)
    (hopt : ∀ i h, gainsIsOptimal (u i h) (p1 i) (w1 i)
      (tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i) (t0 i ⬝ᵥ m0 i / Fintype.card η)
        (ch i h) (vh i h)) (c1 i h) (v1h i h))
    (ht0 : ∀ i n, t1 i (0, n) = 0) (hb1 : ∀ i n, m0 i (1, n) = 0 ∧ m1 i (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n))
    (h613 : ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n))
    (hintra : ∀ i, 0 ≤ krishnaPanagariyaIntraToT ps0 ps1 (m0 i)) :
    (∀ i h, u i h (ch i h) (vh i h) ≤ u i h (c1 i h) (v1h i h)) ∧
      ∀ i, 0 ≤ t1 i ⬝ᵥ m1 i - ∑ h, tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i)
          (t0 i ⬝ᵥ m0 i / Fintype.card η) (ch i h) (vh i h) := by
  refine ⟨fun i h => (hopt i h).2 _ _ ((equation_6_9 _ _ _ _ _ _ _).2 (hbud i h)), fun i => ?_⟩
  have := equation_6_10 (m1 := m1 i) (hT i) (h0 i) (hz0 i) (hmax1 i) (hp0 i) (hp1 i) (hc i)
    (hv i) (hm0 i)
  rw [krishnaPanagariya_bound_eq (ht0 i) (hb1 i) hfix (h613 i)] at this
  linarith [hintra i]

/-- Feenstra, Krishna–Panagariya, p. 195: the extra hypothesis holds when intra-FTA world prices
do not change. -/
theorem krishnaPanagariya_intraPricesFixed {ps0 ps1 m0 : Fin 4 × Fin N → ℝ}
    (h : ∀ n, ps0 (0, n) = ps1 (0, n)) : 0 ≤ krishnaPanagariyaIntraToT ps0 ps1 m0 := by
  simp [krishnaPanagariyaIntraToT, h]

/-- Feenstra, Krishna–Panagariya, p. 195: the extra hypothesis holds when the member had no
initial intra-FTA trade. -/
theorem krishnaPanagariya_noInitialIntraTrade {ps0 ps1 m0 : Fin 4 × Fin N → ℝ}
    (h : ∀ n, m0 (0, n) = 0) : 0 ≤ krishnaPanagariyaIntraToT ps0 ps1 m0 := by
  simp [krishnaPanagariyaIntraToT, h]

/-- Feenstra, Krishna–Panagariya with intra-FTA transfers, p. 195: without the extra hypothesis,
the transfers `−krishnaPanagariyaIntraToT` make every member's budget nonnegative, and they sum
to zero over the FTA because initial intra-FTA trade nets out (`∑ᵢ mⁱ⁰ = x*`, zero on block
`0`). -/
theorem krishnaPanagariya_withTransfers [Nonempty η]
    {T : γ → Set ((Fin 4 × Fin N → ℝ) × (κ → ℝ))}
    {ps0 ps1 xs : Fin 4 × Fin N → ℝ} {t0 t1 p0 p1 c0 y0 y1 m0 m1 : γ → Fin 4 × Fin N → ℝ}
    {w0 w1 v0 v1 : γ → κ → ℝ} {ch : γ → η → Fin 4 × Fin N → ℝ} {vh : γ → η → κ → ℝ}
    (hT : ∀ i, gainsConeTech (T i)) (h0 : ∀ i, (y0 i, v0 i) ∈ T i)
    (hz0 : ∀ i, gainsProfit (p0 i) (w0 i) (y0 i) (v0 i) = 0)
    (hmax1 : ∀ i, gainsProfitMax (T i) (p1 i) (w1 i) (y1 i) (v1 i))
    (hp0 : ∀ i, p0 i = ps0 + t0 i) (hp1 : ∀ i, p1 i = ps1 + t1 i)
    (hc : ∀ i, ∑ h, ch i h = c0 i) (hv : ∀ i, ∑ h, vh i h = v0 i)
    (hm0 : ∀ i, m0 i = c0 i - y0 i)
    (ht0 : ∀ i n, t1 i (0, n) = 0) (hb1 : ∀ i n, m0 i (1, n) = 0 ∧ m1 i (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n))
    (h613 : ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n))
    (h611 : ∑ i, m0 i = xs) (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0) :
    (∀ i, 0 ≤ t1 i ⬝ᵥ m1 i - ∑ h, tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i)
          (t0 i ⬝ᵥ m0 i / Fintype.card η) (ch i h) (vh i h) -
        krishnaPanagariyaIntraToT ps0 ps1 (m0 i)) ∧
      ∑ i, krishnaPanagariyaIntraToT ps0 ps1 (m0 i) = 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · have := equation_6_10 (m1 := m1 i) (hT i) (h0 i) (hz0 i) (hmax1 i) (hp0 i) (hp1 i) (hc i)
      (hv i) (hm0 i)
    rw [krishnaPanagariya_bound_eq (ht0 i) (hb1 i) hfix (h613 i)] at this
    linarith
  · simp only [krishnaPanagariyaIntraToT]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_apply, h611, (hx n).1, mul_zero]

/-! ### The counterexample to the printed per-country bound -/

/-- Counterexample data: world prices, intra-union good `(0, 0)` at `2` initially and `1` after,
all other goods at `1`. -/
def kwCexPs0 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 0 then 2 else 1

/-- Counterexample data: world prices after the union, all `1`. -/
def kwCexPs1 : Fin 4 × Fin 1 → ℝ := fun _ => 1

/-- Counterexample data: country `1` produces two units of the intra-union good. -/
def kwCexY0 : Fin 2 → Fin 4 × Fin 1 → ℝ := fun i j => if i = 1 ∧ j.1 = 0 then 2 else 0

/-- Counterexample data: country `1` uses two units of its one factor. -/
def kwCexV0 : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 1 then 2 else 0

/-- Counterexample data: each country's single household consumes one unit of the intra-union
good. -/
def kwCexC0 : Fin 2 → Fin 4 × Fin 1 → ℝ := fun _ j => if j.1 = 0 then 1 else 0

/-- Counterexample data: initial imports `c⁰ − y⁰`: country `0` imports one unit of the
intra-union good from country `1`. -/
def kwCexM0 : Fin 2 → Fin 4 × Fin 1 → ℝ := fun i => kwCexC0 i - kwCexY0 i

/-- Counterexample data: initial wages, `2` in country `1` (zero profit at `p⁰`), `1` in
country `0`. -/
def kwCexW0 : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 1 then 2 else 1

/-- Counterexample data: wages after the union, `1`. -/
def kwCexW1 : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

/-- Counterexample: member `1`'s budget surplus `t¹·m¹ − ∑ Rʰ` after the transfers (6.8) is `−1`
(its single household supplies two units of the factor). -/
theorem kwCex_budget :
    (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 -
        ∑ _h : Fin 1, tariffReformTransfer kwCexPs1 kwCexPs0 (kwCexW1 1) (kwCexW0 1)
          ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 / Fintype.card (Fin 1)) (kwCexC0 1)
          (fun _ => 2) = -1 := by
  simp only [tariffReformTransfer, zero_dotProduct, zero_div, add_zero, Fin.sum_univ_one,
    zero_sub]
  rw [regional_dot_blocks]
  simp [kwCexPs0, kwCexPs1, kwCexW0, kwCexW1, kwCexC0, dotProduct]
  norm_num

/-- Feenstra, p. 194, the printed Kemp–Wan step is false: in this two-country union (no
tariffs before or after, one household per member, external prices and the rest of the world's
trade `x* = 0` unchanged, `m¹ = m⁰`, no production gains since `(y⁰, v⁰)` earns zero profit at
both price systems), the exporting member `1`'s budget surplus after (6.8) is `−1`, below the
printed bound `t¹·(m¹ − m⁰) = 0`; the printed transfers `−t¹·(mⁱ¹ − mⁱ⁰) = 0` leave it in
deficit. -/
theorem kempWan_printed_false :
    (∀ i, gainsProfit kwCexPs0 (kwCexW0 i) (kwCexY0 i) (kwCexV0 i) = 0) ∧
      (∀ i, gainsProfit kwCexPs1 (kwCexW1 i) (kwCexY0 i) (kwCexV0 i) = 0) ∧
      kwCexPs0 = kwCexPs0 + (0 : Fin 4 × Fin 1 → ℝ) ∧
      kwCexPs1 = kwCexPs1 + (0 : Fin 4 × Fin 1 → ℝ) ∧
      (∀ i, ∑ _h : Fin 1, kwCexC0 i = kwCexC0 i) ∧
      ∑ _h : Fin 1, (fun _ => 2 : Fin 1 → ℝ) = kwCexV0 1 ∧
      (∀ i, kwCexM0 i = kwCexC0 i - kwCexY0 i) ∧
      ∑ i, kwCexM0 i = 0 ∧
      (∀ n, (0 : Fin 4 × Fin 1 → ℝ) (0, n) = 0 ∧ (0 : Fin 4 × Fin 1 → ℝ) (1, n) = 0) ∧
      (∀ n, kwCexPs0 (2, n) = kwCexPs1 (2, n) ∧ kwCexPs0 (3, n) = kwCexPs1 (3, n)) ∧
      (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 -
          ∑ _h : Fin 1, tariffReformTransfer kwCexPs1 kwCexPs0 (kwCexW1 1) (kwCexW0 1)
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 / Fintype.card (Fin 1)) (kwCexC0 1)
            (fun _ => 2) <
        (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (kwCexM0 1 - kwCexM0 1) := by
  have hp : ∀ i : Fin 2, gainsProfit kwCexPs0 (kwCexW0 i) (kwCexY0 i) (kwCexV0 i) = 0 := by
    intro i
    rw [gainsProfit, regional_dot_blocks]
    fin_cases i <;> simp [kwCexPs0, kwCexW0, kwCexY0, kwCexV0, dotProduct]
  have hp1 : ∀ i : Fin 2, gainsProfit kwCexPs1 (kwCexW1 i) (kwCexY0 i) (kwCexV0 i) = 0 := by
    intro i
    rw [gainsProfit, regional_dot_blocks]
    fin_cases i <;> simp [kwCexPs1, kwCexW1, kwCexY0, kwCexV0, dotProduct]
  refine ⟨hp, hp1, by simp, by simp, fun _ => by simp, by funext; simp [kwCexV0],
    fun _ => rfl, ?_, fun _ => by simp, fun _ => by simp [kwCexPs0, kwCexPs1], ?_⟩
  · funext j
    simp only [kwCexM0, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, kwCexC0, kwCexY0,
      Pi.zero_apply]
    by_cases hj : j.1 = 0
    · simp only [hj, ite_true, Fin.zero_eq_one_iff, and_true]
      norm_num
    · simp [hj]
  · rw [kwCex_budget]
    simp

/-- Feenstra, p. 196, the printed Krishna–Panagariya step is false: the same data satisfy the
FTA conditions (zero tariffs, (6.13) with `m¹ = m⁰`, block `1` empty, external prices fixed), yet
the bound `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)` for member `1` is its intra-FTA terms-of-trade term
`−1 < 0` rather than `0`, and its budget surplus after (6.8) is exactly `−1`. -/
theorem krishnaPanagariya_printed_false :
    (∀ n, (0 : Fin 4 × Fin 1 → ℝ) (0, n) = 0) ∧
      (∀ n, kwCexM0 1 (1, n) = 0 ∧ kwCexM0 1 (1, n) = 0) ∧
      (∀ n, kwCexPs0 (2, n) = kwCexPs1 (2, n) ∧ kwCexPs0 (3, n) = kwCexPs1 (3, n)) ∧
      (∀ n, kwCexM0 1 (2, n) = kwCexM0 1 (2, n) ∧ kwCexM0 1 (3, n) = kwCexM0 1 (3, n)) ∧
      (kwCexPs0 - kwCexPs1) ⬝ᵥ kwCexM0 1 + (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (kwCexM0 1 - kwCexM0 1) =
        krishnaPanagariyaIntraToT kwCexPs0 kwCexPs1 (kwCexM0 1) ∧
      krishnaPanagariyaIntraToT kwCexPs0 kwCexPs1 (kwCexM0 1) = -1 ∧
      (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 -
          ∑ _h : Fin 1, tariffReformTransfer kwCexPs1 kwCexPs0 (kwCexW1 1) (kwCexW0 1)
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 / Fintype.card (Fin 1)) (kwCexC0 1)
            (fun _ => 2) < 0 := by
  have hb1 : ∀ n, kwCexM0 1 (1, n) = 0 ∧ kwCexM0 1 (1, n) = 0 := fun _ => by
    simp [kwCexM0, kwCexC0, kwCexY0]
  have hfix : ∀ n, kwCexPs0 (2, n) = kwCexPs1 (2, n) ∧ kwCexPs0 (3, n) = kwCexPs1 (3, n) :=
    fun _ => by simp [kwCexPs0, kwCexPs1]
  refine ⟨fun _ => rfl, hb1, hfix, fun _ => ⟨rfl, rfl⟩,
    krishnaPanagariya_bound_eq (fun _ => rfl) hb1 hfix fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [krishnaPanagariyaIntraToT, kwCexPs0, kwCexPs1, kwCexM0, kwCexC0, kwCexY0]
    norm_num
  · rw [kwCex_budget]
    norm_num

/-! ### Non-vacuity of `kempWan` and `krishnaPanagariya` -/

/-- Instance data: unit prices of the 4N goods. -/
def kwOneG : Fin 4 × Fin 1 → ℝ := fun _ => 1

/-- Instance data: unit wage or unit labour supply. -/
def kwOneF : Fin 1 → ℝ := fun _ => 1

/-- Instance data: one unit of the intra-union good `(0, 0)`. -/
def kwInstE : Fin 4 × Fin 1 → ℝ := fun j => if j = (0, 0) then 1 else 0

/-- Instance data: the technology `∑ⱼ yⱼ ≤ v` (a cone). -/
def kwInstTech : Set ((Fin 4 × Fin 1 → ℝ) × (Fin 1 → ℝ)) := {q | kwOneG ⬝ᵥ q.1 ≤ q.2 0}

/-- Instance data: utility `∑ⱼ cⱼ − v²/2`. -/
noncomputable def kwInstU (c : Fin 4 × Fin 1 → ℝ) (v : Fin 1 → ℝ) : ℝ :=
  kwOneG ⬝ᵥ c - v 0 ^ 2 / 2

theorem kwInst_one_dot_e : kwOneG ⬝ᵥ kwInstE = 1 := by
  simp [kwOneG, kwInstE, dotProduct]

theorem kwOneF_dot (v : Fin 1 → ℝ) : kwOneF ⬝ᵥ v = v 0 := by
  simp [kwOneF, dotProduct]

theorem kwInstTech_cone : gainsConeTech kwInstTech := by
  rintro q hq α hα
  simp only [kwInstTech, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
    smul_eq_mul, Pi.smul_apply] at hq ⊢
  exact mul_le_mul_of_nonneg_left hq hα

theorem kwInst_profitMax : gainsProfitMax kwInstTech kwOneG kwOneF kwInstE kwOneF := by
  refine ⟨by simp [kwInstTech, kwInst_one_dot_e, kwOneF], ?_⟩
  rintro q hq
  simp only [kwInstTech, Set.mem_ofPred_eq] at hq
  rw [gainsProfit, gainsProfit, kwInst_one_dot_e, kwOneF_dot, kwOneF_dot]
  simp only [kwOneF]
  linarith

theorem kwInst_optimal :
    gainsIsOptimal kwInstU kwOneG kwOneF
      (tariffReformTransfer kwOneG kwOneG kwOneF kwOneF
        ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1)) kwInstE
        kwOneF) kwInstE kwOneF := by
  simp only [tariffReformTransfer, sub_self, zero_dotProduct, zero_div, add_zero]
  refine ⟨by rw [kwInst_one_dot_e, kwOneF_dot]; simp [kwOneF], fun c' v' hb => ?_⟩
  simp only [kwInstU, kwInst_one_dot_e]
  rw [kwOneF_dot] at hb
  simp only [kwOneF]
  nlinarith [sq_nonneg (v' 0 - 1)]

theorem kwInst_zero_profit : gainsProfit kwOneG kwOneF kwInstE kwOneF = 0 := by
  rw [gainsProfit, kwInst_one_dot_e, kwOneF_dot]
  simp [kwOneF]

theorem kwInst_budget :
    kwOneG ⬝ᵥ kwInstE ≤ kwOneF ⬝ᵥ kwOneF +
      (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1) := by
  rw [kwInst_one_dot_e, kwOneF_dot]
  simp [kwOneF]

/-- Non-vacuity of `kempWan`: two identical members with no tariffs, all prices and wages `1`,
each producing and consuming one unit of the intra-union good with one unit of labour; every
hypothesis of `kempWan` is discharged for this economy. -/
theorem kempWan_instance :
    (∀ (_i : Fin 2) (_h : Fin 1), kwInstU kwInstE kwOneF ≤ kwInstU kwInstE kwOneF) ∧
      (∀ _i : Fin 2, 0 ≤ (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) -
          ∑ _h : Fin 1, tariffReformTransfer kwOneG kwOneG kwOneF kwOneF
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1))
            kwInstE kwOneF +
        kempWanTransfer kwOneG kwOneG 0 0 0) ∧
      ∑ _i : Fin 2, kempWanTransfer kwOneG kwOneG 0 0 0 = 0 :=
  kempWan (γ := Fin 2) (η := Fin 1) (T := fun _ => kwInstTech) (u := fun _ _ => kwInstU)
    (p0 := fun _ => kwOneG) (p1 := fun _ => kwOneG) (w0 := fun _ => kwOneF)
    (w1 := fun _ => kwOneF) (y0 := fun _ => kwInstE) (y1 := fun _ => kwInstE)
    (c0 := fun _ => kwInstE) (v0 := fun _ => kwOneF) (v1 := fun _ => kwOneF)
    (ch := fun _ _ => kwInstE) (c1 := fun _ _ => kwInstE) (vh := fun _ _ => kwOneF)
    (v1h := fun _ _ => kwOneF) (t0 := fun _ => 0) (m0 := fun _ => 0) (m1 := fun _ => 0)
    (xs := 0) (fun _ => kwInstTech_cone) (fun _ => kwInst_profitMax.1)
    (fun _ => kwInst_zero_profit) (fun _ => kwInst_profitMax) (fun _ => by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => kwInst_budget) (fun _ _ => kwInst_optimal) (by simp) (by simp)
    (fun _ => by simp) (fun _ => ⟨rfl, rfl⟩)

/-- Non-vacuity of `krishnaPanagariya`: the same economy as an FTA (member tariffs zero); every
hypothesis, including the extra intra-FTA terms-of-trade hypothesis, is discharged. -/
theorem krishnaPanagariya_instance :
    (∀ (_i : Fin 2) (_h : Fin 1), kwInstU kwInstE kwOneF ≤ kwInstU kwInstE kwOneF) ∧
      ∀ _i : Fin 2, 0 ≤ (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) -
          ∑ _h : Fin 1, tariffReformTransfer kwOneG kwOneG kwOneF kwOneF
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1))
            kwInstE kwOneF :=
  krishnaPanagariya (γ := Fin 2) (η := Fin 1) (T := fun _ => kwInstTech)
    (u := fun _ _ => kwInstU) (ps0 := kwOneG) (ps1 := kwOneG)
    (p0 := fun _ => kwOneG) (p1 := fun _ => kwOneG) (w0 := fun _ => kwOneF)
    (w1 := fun _ => kwOneF) (y0 := fun _ => kwInstE) (y1 := fun _ => kwInstE)
    (c0 := fun _ => kwInstE) (v0 := fun _ => kwOneF) (v1 := fun _ => kwOneF)
    (ch := fun _ _ => kwInstE) (c1 := fun _ _ => kwInstE) (vh := fun _ _ => kwOneF)
    (v1h := fun _ _ => kwOneF) (t0 := fun _ => 0) (t1 := fun _ => 0) (m0 := fun _ => 0)
    (m1 := fun _ => 0) (fun _ => kwInstTech_cone) (fun _ => kwInst_profitMax.1)
    (fun _ => kwInst_zero_profit) (fun _ => kwInst_profitMax) (fun _ => by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => kwInst_budget) (fun _ _ => kwInst_optimal) (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ => krishnaPanagariya_noInitialIntraTrade fun _ => rfl)

end Feenstra.GainsFromTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Imperfect competition and increasing returns: Grinols (1991) (Feenstra, pp. 200–203)

Industries `i : Fin N` each produce one good with total cost `Cᵢ(yᵢ, w)` (at the free-trade factor
prices `w`); households own profit shares `λʰ` with `∑ λʰ = 1`.

Main results:
* `equation_6_16`: with the transfers (6.16) each household can still afford its autarky bundle.
* `equation_6_17`: `−∑ Rʰ = (p·y − p·yᵃ) − ∑ᵢ [Cᵢ(yᵢ) − Cᵢ(yᵢᵃ)] + [w·vᵃ − ∑ᵢ Cᵢ(yᵢᵃ)]` (the
  book's "adding and subtracting `∑ Cᵢ(vᵢᵃ, w)`" should read `Cᵢ(yᵢᵃ, w)`).
* `grinols_cost_feasible`: with costs given by MWG's support function of input requirement sets,
  the last bracket is nonnegative (autarky output is feasible with `vᵃ`).
* `equation_6_18`: the first two terms equal `∑ pᵢωᵢ(yᵢ − yᵢᵃ)` over industries with
  `yᵢ ≠ yᵢᵃ` (footnote 9: such industries are excluded; the book cites "(6.20)" there, meaning
  (6.19)), with the weights (6.19) `grinolsOmega`.
* `grinols1991`: (6.18) positive gives a positive budget, so a poll subsidy makes everyone strictly
  better off (instance `grinols1991_instance`); `grinols_omega_le_one`, `grinols_omega_nonneg`:
  `0 ≤ ωᵢ ≤ 1` (instance `grinols_omega_instance`); `grinols_omega_crs`: under constant returns
  `ωᵢ = (pᵢ − ACᵢ)/pᵢ`; `grinols_crs_printed_false`: the printed `Cᵢ(yᵢ, w) = pᵢyᵢ` is false under
  constant returns with a markup.
* `grinols_corollary`: no increasing-returns or imperfectly competitive industry contracts and one
  expands (strictly falling average cost or a positive markup there) ⇒ positive budget.
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {N M : ℕ} {η : Type*} [Fintype η]

/-- Feenstra, (6.16), p. 201: the transfer `(p − pᵃ)·cʰᵃ − (w − wᵃ)·vʰᵃ + λʰπᵃ − λʰπ`, where
`πᵃ = pᵃ·yᵃ − wᵃ·vᵃ` and `π = p·y − w·v` are total profits. -/
def grinolsTransfer (p pa : Fin N → ℝ) (w wa : Fin M → ℝ) (c : Fin N → ℝ) (v : Fin M → ℝ)
    (lam pia pi : ℝ) : ℝ :=
  (p - pa) ⬝ᵥ c - (w - wa) ⬝ᵥ v + lam * pia - lam * pi

/-- Feenstra, (6.14)–(6.16), p. 201: under (6.16) the autarky bundle satisfies the post-trade
budget (6.15) `p·cʰ ≤ w·vʰ + Rʰ + λʰπ` exactly when it satisfies the autarky budget (6.14)
`pᵃ·cʰᵃ ≤ wᵃ·vʰᵃ + λʰπᵃ`. -/
theorem equation_6_16 (p pa : Fin N → ℝ) (w wa : Fin M → ℝ) (c : Fin N → ℝ) (v : Fin M → ℝ)
    (lam pia pi : ℝ) :
    p ⬝ᵥ c ≤ w ⬝ᵥ v + grinolsTransfer p pa w wa c v lam pia pi + lam * pi ↔
      pa ⬝ᵥ c ≤ wa ⬝ᵥ v + lam * pia := by
  simp only [grinolsTransfer, sub_dotProduct]
  constructor <;> intro h <;> linarith

/-- Feenstra, (6.17), p. 201: summing (6.16) with `∑ cʰᵃ = yᵃ`, `∑ vʰᵃ = vᵃ`, `∑ λʰ = 1` and
total free-trade costs `w·v = ∑ᵢ Cᵢ(yᵢ)`, the revenue is
`−∑ Rʰ = (p·y − p·yᵃ) − ∑ᵢ [Cᵢ(yᵢ) − Cᵢ(yᵢᵃ)] + [w·vᵃ − ∑ᵢ Cᵢ(yᵢᵃ)]`; the second line of (6.17)
is `(pᵃ − p)·yᵃ − (wᵃ − w)·vᵃ − (pᵃ·yᵃ − wᵃ·vᵃ) + (p·y − w·v)`. -/
theorem equation_6_17 {p pa y ya : Fin N → ℝ} {w wa v va : Fin M → ℝ} {C : Fin N → ℝ → ℝ}
    {ca : η → Fin N → ℝ} {vh : η → Fin M → ℝ} {lam : η → ℝ} (hc : ∑ h, ca h = ya)
    (hv : ∑ h, vh h = va) (hlam : ∑ h, lam h = 1) (hcost : w ⬝ᵥ v = ∑ i, C i (y i)) :
    -∑ h, grinolsTransfer p pa w wa (ca h) (vh h) (lam h) (gainsProfit pa wa ya va)
        (gainsProfit p w y v) =
      (pa - p) ⬝ᵥ ya - (wa - w) ⬝ᵥ va - gainsProfit pa wa ya va + gainsProfit p w y v ∧
    -∑ h, grinolsTransfer p pa w wa (ca h) (vh h) (lam h) (gainsProfit pa wa ya va)
        (gainsProfit p w y v) =
      (p ⬝ᵥ y - p ⬝ᵥ ya) - ∑ i, (C i (y i) - C i (ya i)) + (w ⬝ᵥ va - ∑ i, C i (ya i)) := by
  have hsum : ∑ h, grinolsTransfer p pa w wa (ca h) (vh h) (lam h) (gainsProfit pa wa ya va)
      (gainsProfit p w y v) = (p - pa) ⬝ᵥ ya - (w - wa) ⬝ᵥ va + gainsProfit pa wa ya va -
        gainsProfit p w y v := by
    simp only [grinolsTransfer, sum_add_distrib, sum_sub_distrib, gains_sum_dotProduct, hc, hv,
      ← Finset.sum_mul, hlam, one_mul]
  rw [hsum]
  refine ⟨by simp only [sub_dotProduct]; ring, ?_⟩
  rw [Finset.sum_sub_distrib]
  simp only [gainsProfit, sub_dotProduct] at hcost ⊢
  linarith

/-- Feenstra, p. 202: with industry costs `Cᵢ(q) = min {w·x : x ∈ Vᵢ(q)}` (MWG's support function
of the input requirement set `Vᵢ(q) ⊆ ℝᴹ₊`), nonnegative factor prices and an allocation
`xᵢ ∈ Vᵢ(yᵢᵃ)` of the autarky factor supplies `∑ xᵢ = vᵃ`, economy-wide costs of the autarky output
are at most `w·vᵃ`. -/
theorem grinols_cost_feasible {V : Fin N → ℝ → Set (Fin M → ℝ)} {w va : Fin M → ℝ}
    {ya : Fin N → ℝ} {x : Fin N → Fin M → ℝ} (hV : ∀ i q, V i q ⊆ {z | 0 ≤ z}) (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ V i (ya i)) (hsum : ∑ i, x i = va) :
    ∑ i, MWG.ClassicalDemand.supportFn (V i (ya i)) w ≤ w ⬝ᵥ va := by
  rw [← hsum, dotProduct_sum]
  refine Finset.sum_le_sum fun i _ => MWG.ClassicalDemand.supportFn_le ⟨0, ?_⟩ (hx i)
  rintro _ ⟨z, hz, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hV i _ hz j)

/-- Feenstra, (6.19), p. 202: Grinols's weight `ωᵢ = 1 − [Cᵢ(yᵢ) − Cᵢ(yᵢᵃ)] / [pᵢ(yᵢ − yᵢᵃ)]`. -/
noncomputable def grinolsOmega (p : ℝ) (C : ℝ → ℝ) (y ya : ℝ) : ℝ :=
  1 - (C y - C ya) / (p * (y - ya))

theorem grinolsOmega_mul {p y ya : ℝ} {C : ℝ → ℝ} (hp : p ≠ 0) (hy : y ≠ ya) :
    p * grinolsOmega p C y ya * (y - ya) = p * (y - ya) - (C y - C ya) := by
  have : p * (y - ya) ≠ 0 := mul_ne_zero hp (sub_ne_zero.mpr hy)
  unfold grinolsOmega
  field_simp

/-- Feenstra, (6.18), p. 202: the first two terms of (6.17) equal `∑ᵢ pᵢωᵢ(yᵢ − yᵢᵃ)`, summing over
the industries with `yᵢ ≠ yᵢᵃ` (footnote 9; the others contribute zero). -/
theorem equation_6_18 {p y ya : Fin N → ℝ} {C : Fin N → ℝ → ℝ}
    (hp : ∀ i, y i ≠ ya i → p i ≠ 0) :
    (p ⬝ᵥ y - p ⬝ᵥ ya) - ∑ i, (C i (y i) - C i (ya i)) =
      ∑ i ∈ univ.filter (fun i => y i ≠ ya i), p i * grinolsOmega (p i) (C i) (y i) (ya i) *
        (y i - ya i) := by
  have h1 : (p ⬝ᵥ y - p ⬝ᵥ ya) - ∑ i, (C i (y i) - C i (ya i)) =
      ∑ i, (p i * (y i - ya i) - (C i (y i) - C i (ya i))) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not univ (fun i => y i ≠ ya i)]
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ y i ≠ ya i),
      (p i * (y i - ya i) - (C i (y i) - C i (ya i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : y i = ya i := by simpa using (Finset.mem_filter.mp hi).2
    rw [this]
    ring
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun i hi =>
    (grinolsOmega_mul (hp i (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hi).2).symm

/-- Feenstra, Theorem (Grinols 1991), p. 202, the budget: with costs given by input requirement
sets, autarky output feasible with `vᵃ`, and (6.18) `∑ pᵢωᵢ(yᵢ − yᵢᵃ) > 0`, the revenue
`−∑ Rʰ` from the transfers (6.16) is positive. Returned as a poll subsidy `−∑ Rʰ / H`, it makes
every locally nonsatiated household that chooses optimally at free-trade prices strictly better
off than in autarky. -/
theorem grinols1991 [Nonempty η] {p pa y ya : Fin N → ℝ} {w wa v va : Fin M → ℝ}
    {V : Fin N → ℝ → Set (Fin M → ℝ)} {x : Fin N → Fin M → ℝ} {ca c : η → Fin N → ℝ}
    {vh vf : η → Fin M → ℝ} {lam : η → ℝ} {u : η → (Fin N → ℝ) → (Fin M → ℝ) → ℝ}
    (hc : ∑ h, ca h = ya) (hv : ∑ h, vh h = va) (hlam : ∑ h, lam h = 1)
    (hcost : w ⬝ᵥ v = ∑ i, MWG.ClassicalDemand.supportFn (V i (y i)) w)
    (hV : ∀ i q, V i q ⊆ {z | 0 ≤ z}) (hw : 0 ≤ w) (hx : ∀ i, x i ∈ V i (ya i))
    (hxsum : ∑ i, x i = va) (hp : ∀ i, y i ≠ ya i → p i ≠ 0)
    (h618 : 0 < ∑ i ∈ univ.filter (fun i => y i ≠ ya i),
      p i * grinolsOmega (p i) (fun q => MWG.ClassicalDemand.supportFn (V i q) w) (y i) (ya i) *
        (y i - ya i))
    (hbud : ∀ h, pa ⬝ᵥ ca h ≤ wa ⬝ᵥ vh h + lam h * gainsProfit pa wa ya va)
    (hlns : ∀ h, gainsLocallyNonsatiated (u h) p)
    (hopt : ∀ h, gainsIsOptimal (u h) p w
      (grinolsTransfer p pa w wa (ca h) (vh h) (lam h) (gainsProfit pa wa ya va)
          (gainsProfit p w y v) +
        (-∑ k, grinolsTransfer p pa w wa (ca k) (vh k) (lam k) (gainsProfit pa wa ya va)
          (gainsProfit p w y v)) / Fintype.card η + lam h * gainsProfit p w y v) (c h) (vf h)) :
    0 < -∑ h, grinolsTransfer p pa w wa (ca h) (vh h) (lam h) (gainsProfit pa wa ya va)
        (gainsProfit p w y v) ∧
      ∀ h, u h (ca h) (vh h) < u h (c h) (vf h) := by
  have hrev : 0 < -∑ h, grinolsTransfer p pa w wa (ca h) (vh h) (lam h)
      (gainsProfit pa wa ya va) (gainsProfit p w y v) := by
    have h17 := (equation_6_17 (p := p) (pa := pa) (wa := wa)
      (C := fun i q => MWG.ClassicalDemand.supportFn (V i q) w) hc hv hlam hcost).2
    have h18 := equation_6_18 (C := fun i q => MWG.ClassicalDemand.supportFn (V i q) w) hp
    beta_reduce at h17 h18
    rw [h17]
    linarith [grinols_cost_feasible hV hw hx hxsum]
  refine ⟨hrev, fun h => ?_⟩
  have hs : 0 < (-∑ k, grinolsTransfer p pa w wa (ca k) (vh k) (lam k) (gainsProfit pa wa ya va)
      (gainsProfit p w y v)) / Fintype.card η := div_pos hrev (by exact_mod_cast Fintype.card_pos)
  obtain ⟨c', hc', hu⟩ := hlns h (ca h) (vh h) _ hs
  refine hu.trans_le ((hopt h).2 c' (vh h) ?_)
  have := (equation_6_16 p pa w wa (ca h) (vh h) (lam h) (gainsProfit pa wa ya va)
    (gainsProfit p w y v)).2 (hbud h)
  linarith

/-- Feenstra, proof of Grinols (1991), p. 202: if costs do not fall with output and `pᵢ > 0`, then
`ωᵢ ≤ 1`. -/
theorem grinols_omega_le_one {p y ya : ℝ} {C : ℝ → ℝ} (hp : 0 < p) (hy : y ≠ ya)
    (hmono : ∀ q q', q ≤ q' → C q ≤ C q') : grinolsOmega p C y ya ≤ 1 := by
  unfold grinolsOmega
  have : 0 ≤ (C y - C ya) / (p * (y - ya)) := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact div_nonneg_of_nonpos (by linarith [hmono y ya h.le])
        (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith))
    · exact div_nonneg (by linarith [hmono ya y h.le]) (mul_nonneg hp.le (by linarith))
  linarith

/-- Feenstra, proof of Grinols (1991), pp. 202–203: if average costs `ACᵢ(q) = Cᵢ(q)/q` do not
rise with output, outputs are positive, `pᵢ > 0`, and profits at free trade are nonnegative
(`pᵢ ≥ ACᵢ(yᵢ)`), then `ωᵢ ≥ 0`, whether output expands or contracts. -/
theorem grinols_omega_nonneg {p y ya : ℝ} {C : ℝ → ℝ} (hp : 0 < p) (hy0 : 0 < y) (hya0 : 0 < ya)
    (hy : y ≠ ya) (hAC : ∀ q q', 0 < q → q ≤ q' → C q' / q' ≤ C q / q) (hprof : C y / y ≤ p) :
    0 ≤ grinolsOmega p C y ya := by
  unfold grinolsOmega
  rw [sub_nonneg]
  have hCy : C y = C y / y * y := (div_mul_cancel₀ _ hy0.ne').symm
  have hCya : C ya = C ya / ya * ya := (div_mul_cancel₀ _ hya0.ne').symm
  rcases lt_or_gt_of_ne hy with h | h
  · -- contraction: `y < yᵃ`, so `AC(y) ≥ AC(yᵃ)`
    have hac := hAC y ya hy0 h.le
    have hden : p * (y - ya) < 0 := mul_neg_of_pos_of_neg hp (by linarith)
    rw [div_le_one_of_neg hden, hCy, hCya]
    nlinarith [mul_nonneg (sub_nonneg.2 hac) hya0.le, mul_nonneg (sub_nonneg.2 hprof)
      (sub_nonneg.2 h.le)]
  · -- expansion: `y > yᵃ`, so `AC(y) ≤ AC(yᵃ)`
    have hac := hAC ya y hya0 h.le
    have hden : 0 < p * (y - ya) := mul_pos hp (by linarith)
    rw [div_le_one hden, hCy, hCya]
    nlinarith [mul_nonneg (sub_nonneg.2 hac) hya0.le, mul_nonneg (sub_nonneg.2 hprof)
      (sub_nonneg.2 h.le)]

/-- Feenstra, p. 202: under constant returns, `Cᵢ(q) = q·ACᵢ`, the weight is the markup
`ωᵢ = (pᵢ − ACᵢ)/pᵢ`. -/
theorem grinols_omega_crs {p a y ya : ℝ} (hp : p ≠ 0) (hy : y ≠ ya) :
    grinolsOmega p (fun q => q * a) y ya = (p - a) / p := by
  have : y - ya ≠ 0 := sub_ne_zero.mpr hy
  unfold grinolsOmega
  field_simp

/-- Feenstra, p. 202, printed: "under constant returns `Cᵢ(yᵢ, w) = pᵢyᵢ = yᵢACᵢ(w)`". The middle
term is wrong: with a markup (`AC = 1`, `p = 2`) the cost of `y = 1` is `1 ≠ p·y = 2`, while
`ω = (p − AC)/p = 1/2`; the equation `C = p·y` would force `ω = 0`. -/
theorem grinols_crs_printed_false :
    ¬ (∀ p a y ya : ℝ, 0 < p → 0 < y → y ≠ ya → (fun q => q * a) y = p * y) ∧
      grinolsOmega 2 (fun q => q * 1) 1 0 = 1 / 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h 2 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    norm_num at this
  · rw [grinols_omega_crs (by norm_num) (by norm_num)]
    norm_num

/-- Non-vacuity of `grinols_omega_nonneg` and `grinols_omega_le_one`: cost `C(q) = 1 + q` (a fixed
cost, increasing returns), price `2`, output rising from `1` to `2`; then `ω = 1/2`. -/
theorem grinols_omega_instance :
    (∀ q q' : ℝ, 0 < q → q ≤ q' → (1 + q') / q' ≤ (1 + q) / q) ∧
      (∀ q q' : ℝ, q ≤ q' → 1 + q ≤ 1 + q') ∧ (1 + 2) / (2 : ℝ) ≤ 2 ∧
      grinolsOmega 2 (fun q => 1 + q) 2 1 = 1 / 2 := by
  refine ⟨fun q q' hq hqq => ?_, fun q q' h => by linarith, by norm_num, ?_⟩
  · have hq' : 0 < q' := lt_of_lt_of_le hq hqq
    rw [div_le_div_iff₀ hq' hq]
    nlinarith
  · unfold grinolsOmega
    norm_num

/-- Feenstra, Corollary, p. 203: if no industry in the set `S` (increasing returns or imperfect
competition) contracts, average costs there do not rise with output and profits are
nonnegative, industries outside `S` have zero contribution `pᵢ(yᵢ − yᵢᵃ) = Cᵢ(yᵢ) − Cᵢ(yᵢᵃ)`
(constant returns with price equal to average cost), and some `i₀ ∈ S` expands with either strictly
falling average cost or a positive markup, then the first two terms of (6.17) are positive. -/
theorem grinols_corollary {S : Finset (Fin N)} {p y ya : Fin N → ℝ} {C : Fin N → ℝ → ℝ}
    (hpos : ∀ i ∈ S, 0 < ya i) (hexp : ∀ i ∈ S, ya i ≤ y i)
    (hAC : ∀ i ∈ S, C i (y i) / y i ≤ C i (ya i) / ya i) (hprof : ∀ i ∈ S, C i (y i) / y i ≤ p i)
    (hout : ∀ i ∉ S, p i * (y i - ya i) = C i (y i) - C i (ya i)) (i₀ : Fin N) (hi₀ : i₀ ∈ S)
    (hgrow : ya i₀ < y i₀)
    (hstrict : C i₀ (y i₀) / y i₀ < C i₀ (ya i₀) / ya i₀ ∨ C i₀ (y i₀) / y i₀ < p i₀) :
    0 < (p ⬝ᵥ y - p ⬝ᵥ ya) - ∑ i, (C i (y i) - C i (ya i)) := by
  have h1 : (p ⬝ᵥ y - p ⬝ᵥ ya) - ∑ i, (C i (y i) - C i (ya i)) =
      ∑ i, (p i * (y i - ya i) - (C i (y i) - C i (ya i))) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [h1]
  have key : ∀ i ∈ S, (p i - C i (y i) / y i) * (y i - ya i) +
      (C i (ya i) / ya i - C i (y i) / y i) * ya i =
        p i * (y i - ya i) - (C i (y i) - C i (ya i)) := by
    intro i hi
    have hy : 0 < y i := lt_of_lt_of_le (hpos i hi) (hexp i hi)
    have e1 : C i (y i) / y i * y i = C i (y i) := div_mul_cancel₀ _ hy.ne'
    have e2 : C i (ya i) / ya i * ya i = C i (ya i) := div_mul_cancel₀ _ (hpos i hi).ne'
    linear_combination (-1 : ℝ) * e1 + e2
  have hnn : ∀ i ∈ univ, 0 ≤ p i * (y i - ya i) - (C i (y i) - C i (ya i)) := by
    intro i _
    by_cases hi : i ∈ S
    · rw [← key i hi]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 (hprof i hi)) (sub_nonneg.2 (hexp i hi)))
        (mul_nonneg (sub_nonneg.2 (hAC i hi)) (hpos i hi).le)
    · rw [hout i hi, sub_self]
  refine Finset.sum_pos' hnn ⟨i₀, mem_univ _, ?_⟩
  rw [← key i₀ hi₀]
  rcases hstrict with h | h
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (hprof i₀ hi₀)) (sub_nonneg.2 hgrow.le))
      (mul_pos (sub_pos.2 h) (hpos i₀ hi₀))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (sub_pos.2 hgrow))
      (mul_nonneg (sub_nonneg.2 (hAC i₀ hi₀)) (hpos i₀ hi₀).le)

/-- Instance data: the input requirement set `{x ≥ 0 : x₀ ≥ 1 + q}` (a fixed cost of one unit of
the single factor). -/
def grinolsInstV (_i : Fin 1) (q : ℝ) : Set (Fin 1 → ℝ) := {x | 0 ≤ x ∧ 1 + q ≤ x 0}

theorem grinolsInst_cost (q : ℝ) (hq : 0 ≤ q) :
    MWG.ClassicalDemand.supportFn (grinolsInstV 0 q) (fun _ => 1) = 1 + q := by
  apply IsLeast.csInf_eq
  refine ⟨⟨fun _ => 1 + q, ⟨fun _ => by simp only [Pi.zero_apply]; linarith, le_rfl⟩, ?_⟩, ?_⟩
  · simp [dotProduct]
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    simpa [dotProduct] using hx

/-- Non-vacuity of `grinols1991`: one industry with cost `1 + q` at unit wage; autarky price `3`,
output `1` produced with `2` units of the factor; free-trade price `2`, output `2` with `3` units;
one household owning all profits, with utility `c − v²/4`, choosing `v = 1`. Every hypothesis is
discharged; revenue is positive and the household strictly gains. -/
theorem grinols1991_instance :
    let one : Fin 1 → ℝ := fun _ => 1
    let two : Fin 1 → ℝ := fun _ => 2
    let three : Fin 1 → ℝ := fun _ => 3
    let u : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ c v => c 0 - v 0 ^ 2 / 4
    0 < -∑ _k : Fin 1, grinolsTransfer two three one one one two 1
        (gainsProfit three one one two) (gainsProfit two one two three) ∧
      ∀ h, u h one two < u h one one := by
  intro one two three u
  have hcost : ∀ q : ℝ, 0 ≤ q →
      MWG.ClassicalDemand.supportFn (grinolsInstV 0 q) one = 1 + q := grinolsInst_cost
  have hinc : grinolsTransfer two three one one one two 1 (gainsProfit three one one two)
      (gainsProfit two one two three) + (-∑ _k : Fin 1, grinolsTransfer two three one one one two 1
        (gainsProfit three one one two) (gainsProfit two one two three)) / Fintype.card (Fin 1) +
      1 * gainsProfit two one two three = 1 := by
    norm_num [grinolsTransfer, gainsProfit, dotProduct, one, two, three]
  refine grinols1991 (η := Fin 1) (V := grinolsInstV) (x := fun _ => two) (ca := fun _ => one)
    (vh := fun _ => two) (lam := fun _ => 1) (c := fun _ => one) (vf := fun _ => one)
    (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ (by simp) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
    (fun _ => ?_)
  · rw [Fin.sum_univ_one, hcost 2 (by norm_num)]
    simp [one, three, dotProduct]
    norm_num
  · intro i q z hz
    exact hz.1
  · intro j
    simp [one]
  · intro i
    exact ⟨fun _ => by simp [two], by simp [two]; norm_num⟩
  · intro i _
    simp [two]
  · have hne : two 0 ≠ one 0 := by norm_num [two, one]
    rw [Finset.sum_filter, Fin.sum_univ_one, ite_eq_left_of_eq_true _ _ (eq_true hne)]
    simp only [grinolsOmega]
    rw [hcost 2 (by norm_num), hcost 1 (by norm_num)]
    simp [two, one]
    norm_num
  · simp [gainsProfit, one, two, three, dotProduct]
  · intro c v ε hε
    exact ⟨fun _ => c 0 + ε / 4, by simp [two, dotProduct]; linarith, by simp [u]; linarith⟩
  · rw [hinc]
    refine ⟨by simp [one, two, dotProduct]; norm_num, fun c' v' hb => ?_⟩
    simp only [one, two, dotProduct, Fin.sum_univ_one, u] at hb ⊢
    nlinarith [sq_nonneg (v' 0 - 1)]

end Feenstra.GainsFromTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Samuelson's social utility (6.20) and Problems 6.1–6.3 (Feenstra, pp. 206–208)

* `samuelsonSocialUtility`: `φ(c) = sup {W(u¹(c¹), …, uᴴ(cᴴ)) : cʰ ≥ 0, ∑ cʰ ≤ c}` (6.20).
  `equation_6_20_monotone`: `φ` is nondecreasing. `equation_6_20_quasiconcave`: `φ` is
  quasi-concave when `W` is nondecreasing and quasi-concave and the `uʰ` are concave.
  `samuelsonSocialUtility_not_quasiconcave`: quasi-concave (even strictly increasing) `uʰ` do not
  suffice: an example with two goods, two consumers, `W = u¹ + u²` and
  `uʰ(c) = (linear)²` where `φ` is not quasi-concave.
* `problem_6_1`: with the Leontief welfare function `W(u) = minₕ uʰ/aʰ`, starting from an optimum
  with equal ratios, any rise in `W` raises every household's utility;
  `problem_6_1_utilitarian_fails`: with `W = ∑ uʰ` a rise in `W` can lower someone's utility;
  `problem_6_1_instance`: an optimum with equal ratios.
* `problem_6_2_a`, `problem_6_2_b`: Dixit–Norman taxes in a partial tariff reform.
* `problem_6_3`: under trade balance at world prices the reform condition equals
  `p¹·(m¹ − m⁰)`.
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {ι η : Type*} [Fintype ι] [Fintype η]

/-- Feenstra, (6.20), p. 207: the feasible allocations of the total `c`: `cʰ ≥ 0`, `∑ cʰ ≤ c`. -/
def samuelsonFeasible (c : ι → ℝ) : Set (η → ι → ℝ) := {x | (∀ h, 0 ≤ x h) ∧ ∑ h, x h ≤ c}

/-- Feenstra, (6.20), p. 207: Samuelson's social utility function
`φ(c) = max {W(u¹(c¹), …, uᴴ(cᴴ)) : cʰ ≥ 0, ∑ cʰ ≤ c}` (as a supremum). -/
noncomputable def samuelsonSocialUtility (W : (η → ℝ) → ℝ) (u : η → (ι → ℝ) → ℝ) (c : ι → ℝ) :
    ℝ :=
  sSup ((fun x => W fun h => u h (x h)) '' samuelsonFeasible c)

omit [Fintype ι] in
theorem samuelsonFeasible_zero {c : ι → ℝ} (hc : 0 ≤ c) :
    (0 : η → ι → ℝ) ∈ samuelsonFeasible c :=
  ⟨fun _ => le_rfl, by simpa using hc⟩

omit [Fintype ι] in
/-- Feenstra, (6.20), p. 207: `φ` is nondecreasing in the total `c` (more goods enlarge the
feasible set). -/
theorem equation_6_20_monotone {W : (η → ℝ) → ℝ} {u : η → (ι → ℝ) → ℝ} {c c' : ι → ℝ}
    (hc : 0 ≤ c) (hcc : c ≤ c')
    (hbdd : BddAbove ((fun x => W fun h => u h (x h)) '' samuelsonFeasible (η := η) c')) :
    samuelsonSocialUtility W u c ≤ samuelsonSocialUtility W u c' := by
  apply csSup_le_csSup hbdd (Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc⟩)
  rintro _ ⟨x, ⟨hx0, hxs⟩, rfl⟩
  exact ⟨x, ⟨hx0, hxs.trans hcc⟩, rfl⟩

omit [Fintype ι] in
/-- Feenstra, (6.20), p. 207: if `W` is nondecreasing and quasi-concave and every `uʰ` is
concave on `ℝᴺ₊`, then `φ` is quasi-concave: `φ(θc + (1 − θ)c') ≥ min(φ(c), φ(c'))`. -/
theorem equation_6_20_quasiconcave {W : (η → ℝ) → ℝ} {u : η → (ι → ℝ) → ℝ} {c c' : ι → ℝ}
    {θ : ℝ} (hW : Monotone W) (hWq : QuasiconcaveOn ℝ Set.univ W)
    (hu : ∀ h, ConcaveOn ℝ (Set.Ici 0) (u h)) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1)
    (hbdd : BddAbove ((fun x => W fun h => u h (x h)) ''
      samuelsonFeasible (η := η) (θ • c + (1 - θ) • c'))) :
    min (samuelsonSocialUtility W u c) (samuelsonSocialUtility W u c') ≤
      samuelsonSocialUtility W u (θ • c + (1 - θ) • c') := by
  have hθ' : 0 ≤ 1 - θ := by linarith
  have key : ∀ x ∈ samuelsonFeasible (η := η) c, ∀ x' ∈ samuelsonFeasible (η := η) c',
      min (W fun h => u h (x h)) (W fun h => u h (x' h)) ≤
        samuelsonSocialUtility W u (θ • c + (1 - θ) • c') := by
    rintro x ⟨hx0, hxs⟩ x' ⟨hx0', hxs'⟩
    have hfeas : θ • x + (1 - θ) • x' ∈ samuelsonFeasible (η := η) (θ • c + (1 - θ) • c') := by
      refine ⟨fun h => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply]
        exact add_nonneg (smul_nonneg hθ0 (hx0 h)) (smul_nonneg hθ' (hx0' h))
      · simp only [Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
        exact add_le_add (smul_le_smul_of_nonneg_left hxs hθ0)
          (smul_le_smul_of_nonneg_left hxs' hθ')
    refine le_trans ?_ (le_csSup hbdd ⟨_, hfeas, rfl⟩)
    have hmin := (quasiconcaveOn_iff_min_le.mp hWq).2 (Set.mem_univ (fun h => u h (x h)))
      (Set.mem_univ (fun h => u h (x' h))) hθ0 hθ' (by ring)
    refine hmin.trans (hW fun h => ?_)
    have := (hu h).2 (show x h ∈ Set.Ici 0 from hx0 h) (show x' h ∈ Set.Ici 0 from hx0' h) hθ0
      hθ' (by ring)
    simpa [smul_eq_mul] using this
  by_contra hlt
  push Not at hlt
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc⟩) (lt_of_lt_of_le hlt (min_le_left _ _))
  obtain ⟨_, ⟨x', hx', rfl⟩, hxlt'⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc'⟩) (lt_of_lt_of_le hlt (min_le_right _ _))
  exact absurd (key x hx x' hx') (not_le.mpr (lt_min hxlt hxlt'))

/-! ### `φ` need not be quasi-concave with merely quasi-concave `uʰ` -/

/-- Counterexample data: `u¹(c) = (2c₁ + c₂)²`, `u²(c) = (c₁ + 2c₂)²` (strictly increasing and
quasi-concave on `ℝ²₊`, not concave). -/
def samuelsonCexU (h : Fin 2) (c : Fin 2 → ℝ) : ℝ :=
  if h = 0 then (2 * c 0 + c 1) ^ 2 else (c 0 + 2 * c 1) ^ 2

/-- Counterexample data: the utilitarian `W(u) = u¹ + u²` (nondecreasing, linear). -/
def samuelsonCexW (U : Fin 2 → ℝ) : ℝ := U 0 + U 1

theorem samuelsonCex_sq_quasiconcave (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    QuasiconcaveOn ℝ (Set.Ici (0 : Fin 2 → ℝ)) (fun c => (α * c 0 + β * c 1) ^ 2) := by
  refine quasiconcaveOn_iff_min_le.mpr ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ α * x 0 + β * x 1 :=
    add_nonneg (mul_nonneg hα (hx 0)) (mul_nonneg hβ (hx 1))
  have hy0 : 0 ≤ α * y 0 + β * y 1 :=
    add_nonneg (mul_nonneg hα (hy 0)) (mul_nonneg hβ (hy 1))
  have hlin : α * (a • x + b • y) 0 + β * (a • x + b • y) 1 =
      a * (α * x 0 + β * x 1) + b * (α * y 0 + β * y 1) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  rcases le_total (α * x 0 + β * x 1) (α * y 0 + β * y 1) with hle | hle
  · rw [min_eq_left (pow_le_pow_left₀ hx0 hle 2)]
    have : α * x 0 + β * x 1 ≤ a * (α * x 0 + β * x 1) + b * (α * y 0 + β * y 1) := by
      nlinarith
    exact pow_le_pow_left₀ hx0 this 2
  · rw [min_eq_right (pow_le_pow_left₀ hy0 hle 2)]
    have : α * y 0 + β * y 1 ≤ a * (α * x 0 + β * x 1) + b * (α * y 0 + β * y 1) := by
      nlinarith
    exact pow_le_pow_left₀ hy0 this 2

theorem samuelsonCex_value (x : Fin 2 → Fin 2 → ℝ) :
    samuelsonCexW (fun h => samuelsonCexU h (x h)) =
      (2 * x 0 0 + x 0 1) ^ 2 + (x 1 0 + 2 * x 1 1) ^ 2 := by
  simp [samuelsonCexW, samuelsonCexU]

/-- Feenstra, (6.20) and Figure 6.3, pp. 206–207: with quasi-concave (indeed strictly increasing)
utilities that are not concave, Samuelson's `φ` need not be quasi-concave, so its iso-curves need
not be convex. Here `φ(1, 0) ≥ 4` and `φ(0, 1) ≥ 4` but `φ(1/2, 1/2) ≤ 9/4`. -/
theorem samuelsonSocialUtility_not_quasiconcave :
    Monotone samuelsonCexW ∧ QuasiconcaveOn ℝ Set.univ samuelsonCexW ∧
      (∀ h, QuasiconcaveOn ℝ (Set.Ici 0) (samuelsonCexU h)) ∧
      ¬ (min (samuelsonSocialUtility samuelsonCexW samuelsonCexU ![1, 0])
          (samuelsonSocialUtility samuelsonCexW samuelsonCexU ![0, 1]) ≤
        samuelsonSocialUtility samuelsonCexW samuelsonCexU
          ((1 / 2 : ℝ) • ![1, 0] + (1 - 1 / 2 : ℝ) • ![0, 1])) := by
  refine ⟨fun U V h => add_le_add (h 0) (h 1), ?_, fun h => ?_, ?_⟩
  · refine quasiconcaveOn_iff_min_le.mpr ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [samuelsonCexW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    subst ha'
    rcases le_total (x 0 + x 1) (y 0 + y 1) with hle | hle
    · rw [min_eq_left hle]
      nlinarith [mul_nonneg hb (sub_nonneg.2 hle)]
    · rw [min_eq_right hle]
      nlinarith [mul_nonneg ha (sub_nonneg.2 hle)]
  · obtain rfl | rfl : h = 0 ∨ h = 1 := by fin_cases h <;> simp
    · have e : samuelsonCexU 0 = fun c => (2 * c 0 + 1 * c 1) ^ 2 := by
        funext c
        simp [samuelsonCexU]
      rw [e]
      exact samuelsonCex_sq_quasiconcave 2 1 (by norm_num) (by norm_num)
    · have e : samuelsonCexU 1 = fun c => (1 * c 0 + 2 * c 1) ^ 2 := by
        funext c
        simp [samuelsonCexU]
      rw [e]
      exact samuelsonCex_sq_quasiconcave 1 2 (by norm_num) (by norm_num)
  · -- upper bounds on the three feasible sets
    have hb10 : ∀ x ∈ samuelsonFeasible (η := Fin 2) (![1, 0] : Fin 2 → ℝ),
        samuelsonCexW (fun h => samuelsonCexU h (x h)) ≤ 4 := by
      rintro x ⟨hx0, hxs⟩
      rw [samuelsonCex_value]
      have h0 := hxs 0
      have h1 := hxs 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      have a0 : 0 ≤ x 0 0 := hx0 0 0
      have b0 : 0 ≤ x 0 1 := hx0 0 1
      have a1 : 0 ≤ x 1 0 := hx0 1 0
      have b1 : 0 ≤ x 1 1 := hx0 1 1
      nlinarith
    have hb01 : ∀ x ∈ samuelsonFeasible (η := Fin 2) (![0, 1] : Fin 2 → ℝ),
        samuelsonCexW (fun h => samuelsonCexU h (x h)) ≤ 4 := by
      rintro x ⟨hx0, hxs⟩
      rw [samuelsonCex_value]
      have h0 := hxs 0
      have h1 := hxs 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      have a0 : 0 ≤ x 0 0 := hx0 0 0
      have b0 : 0 ≤ x 0 1 := hx0 0 1
      have a1 : 0 ≤ x 1 0 := hx0 1 0
      have b1 : 0 ≤ x 1 1 := hx0 1 1
      nlinarith
    have hhalf : ∀ x ∈ samuelsonFeasible (η := Fin 2)
        ((1 / 2 : ℝ) • ![1, 0] + (1 - 1 / 2 : ℝ) • ![0, 1] : Fin 2 → ℝ),
        samuelsonCexW (fun h => samuelsonCexU h (x h)) ≤ 9 / 4 := by
      rintro x ⟨hx0, hxs⟩
      rw [samuelsonCex_value]
      have h0 := hxs 0
      have h1 := hxs 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
      have a0 : 0 ≤ x 0 0 := hx0 0 0
      have b0 : 0 ≤ x 0 1 := hx0 0 1
      have a1 : 0 ≤ x 1 0 := hx0 1 0
      have b1 : 0 ≤ x 1 1 := hx0 1 1
      norm_num at h0 h1
      have ht : x 1 0 + 2 * x 1 1 ≤ 3 / 2 - x 0 0 - 2 * x 0 1 := by linarith
      have ht0 : 0 ≤ x 1 0 + 2 * x 1 1 := by linarith
      have hsq : (x 1 0 + 2 * x 1 1) ^ 2 ≤ (3 / 2 - x 0 0 - 2 * x 0 1) ^ 2 :=
        pow_le_pow_left₀ ht0 ht 2
      have hA : x 0 0 ≤ 1 / 2 := by linarith
      have hB : x 0 1 ≤ 1 / 2 := by linarith
      nlinarith [mul_nonneg a0 (sub_nonneg.2 hA), mul_nonneg b0 (sub_nonneg.2 hB),
        mul_nonneg a0 (sub_nonneg.2 hB), mul_nonneg b0 (sub_nonneg.2 hA)]
    have hz : ∀ c : Fin 2 → ℝ, 0 ≤ c →
        ((fun x => samuelsonCexW fun h => samuelsonCexU h (x h)) ''
          samuelsonFeasible (η := Fin 2) c).Nonempty :=
      fun c hc => Set.Nonempty.image _ ⟨0, samuelsonFeasible_zero hc⟩
    have hφ10 : 4 ≤ samuelsonSocialUtility samuelsonCexW samuelsonCexU ![1, 0] := by
      refine le_csSup ⟨4, ?_⟩ ⟨fun h => if h = 0 then ![1, 0] else 0, ⟨fun h => ?_, ?_⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hb10 x hx
      · fin_cases h <;> simp [Pi.le_def, Fin.forall_fin_two]
      · simp
      · simp [samuelsonCex_value]
        norm_num
    have hφ01 : 4 ≤ samuelsonSocialUtility samuelsonCexW samuelsonCexU ![0, 1] := by
      refine le_csSup ⟨4, ?_⟩ ⟨fun h => if h = 0 then 0 else ![0, 1], ⟨fun h => ?_, ?_⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hb01 x hx
      · fin_cases h <;> simp [Pi.le_def, Fin.forall_fin_two]
      · simp
      · simp [samuelsonCex_value]
        norm_num
    have hφh : samuelsonSocialUtility samuelsonCexW samuelsonCexU
        ((1 / 2 : ℝ) • ![1, 0] + (1 - 1 / 2 : ℝ) • ![0, 1]) ≤ 9 / 4 := by
      refine csSup_le (hz _ ?_) ?_
      · intro j
        fin_cases j <;> norm_num
      · rintro _ ⟨x, hx, rfl⟩
        exact hhalf x hx
    intro hle
    have := le_min hφ10 hφ01
    linarith [hle.trans hφh, this.trans hle]

/-! ### Problem 6.1 -/

/-- Feenstra, Problem 6.1, p. 207: the Leontief social welfare function `W(u) = minₕ uʰ/aʰ`
(Chipman 1987). -/
noncomputable def problem61W [Nonempty η] (a U : η → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun h => U h / a h

/-- Feenstra, Problem 6.1, p. 207: with the Leontief `W` and weights `aʰ > 0`, if the initial
optimum `x` has equal ratios `uʰ(xʰ)/aʰ = φ₁` (which the optimum can be taken to have when
utilities are continuous and strictly increasing), then any allocation `x'` with a higher
welfare `φ₂ = W(u(x')) > φ₁` gives every household strictly higher utility. -/
theorem problem_6_1 [Nonempty η] {a U U' : η → ℝ} {φ₁ : ℝ} (ha : ∀ h, 0 < a h)
    (heq : ∀ h, U h / a h = φ₁) (hrise : φ₁ < problem61W a U') : ∀ h, U h < U' h := by
  intro h
  have hle : problem61W a U' ≤ U' h / a h := Finset.inf'_le _ (Finset.mem_univ h)
  have h1 : U h = a h * φ₁ := by rw [← heq h, mul_div_cancel₀ _ (ha h).ne']
  have h2 : a h * problem61W a U' ≤ U' h := by
    have := mul_le_mul_of_nonneg_left hle (ha h).le
    rwa [mul_div_cancel₀ _ (ha h).ne'] at this
  rw [h1]
  nlinarith [ha h]

/-- Feenstra, Problem 6.1, p. 207: with the utilitarian `W = ∑ uʰ`, a rise in welfare need not
raise everyone's utility: from `(1, 1)` to `(3, 1/2)`. -/
theorem problem_6_1_utilitarian_fails :
    ∑ h : Fin 2, (![1, 1] : Fin 2 → ℝ) h < ∑ h : Fin 2, (![3, 1 / 2] : Fin 2 → ℝ) h ∧
      (![3, 1 / 2] : Fin 2 → ℝ) 1 < (![1, 1] : Fin 2 → ℝ) 1 := by
  norm_num [Fin.sum_univ_two]

/-- Non-vacuity of `problem_6_1`: one good split between two consumers with `uʰ(c) = c` and
weights `a = (1, 1)`; the allocation `(1, 1)` of the total `2` has equal ratios and attains the
maximum of `W` over the feasible allocations. -/
theorem problem_6_1_instance :
    (∀ h : Fin 2, (fun _ => (1 : ℝ)) h / (fun _ => (1 : ℝ)) h = 1) ∧
      problem61W (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) = 1 ∧
      ∀ x : Fin 2 → ℝ, (∀ h, 0 ≤ x h) → x 0 + x 1 ≤ 2 → problem61W (fun _ => 1) x ≤ 1 := by
  refine ⟨fun _ => by norm_num, ?_, fun x _ hx => ?_⟩
  · simp [problem61W]
  · have h0 : problem61W (fun _ => 1) x ≤ x 0 / 1 := Finset.inf'_le _ (Finset.mem_univ 0)
    have h1 : problem61W (fun _ => 1) x ≤ x 1 / 1 := Finset.inf'_le _ (Finset.mem_univ 1)
    rw [div_one] at h0 h1
    linarith

/-! ### Problems 6.2 and 6.3 -/

variable {κ : Type*} [Fintype κ]

/-- Feenstra, Problem 6.2(a), p. 207: with taxes `p⁰ − p¹` on goods and subsidies `w⁰ − w¹` on
factors, consumers face `(p⁰, w⁰)`; with the poll subsidy `R = t⁰·m⁰/H − t¹·m¹/H` plus the rebated
tariff revenue `t¹·m¹/H`, their budget set is the initial one (6.6), so the initial bundles are
affordable. -/
theorem problem_6_2_a (p0 p1 t0 t1 m0 m1 : ι → ℝ) (w0 w1 : κ → ℝ) (H : ℝ) (c : ι → ℝ)
    (v : κ → ℝ) :
    (p1 + (p0 - p1)) ⬝ᵥ c ≤ (w1 + (w0 - w1)) ⬝ᵥ v + (t0 ⬝ᵥ m0 / H - t1 ⬝ᵥ m1 / H) +
        t1 ⬝ᵥ m1 / H ↔
      p0 ⬝ᵥ c ≤ w0 ⬝ᵥ v + t0 ⬝ᵥ m0 / H := by
  simp only [add_sub_cancel]
  constructor <;> intro h <;> linarith

/-- Feenstra, Problem 6.2(b), p. 207: consumers keep their initial choices (`∑ cʰ⁰ = c⁰`,
`∑ vʰ⁰ = v⁰`); the government collects tariffs `t¹·m¹`, taxes `(p⁰ − p¹)·c⁰`, pays subsidies
`(w⁰ − w¹)·v⁰`, the poll subsidies `H·R` and the rebate `t¹·m¹`. Its budget equals the (6.10)
surplus and is nonnegative when `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰) ≥ 0`. -/
theorem problem_6_2_b [Nonempty η] {T : Set ((ι → ℝ) × (κ → ℝ))}
    {ps0 ps1 t0 t1 p0 p1 c0 y0 y1 m0 m1 : ι → ℝ} {w0 w1 v0 v1 : κ → ℝ} {ch : η → ι → ℝ}
    {vh : η → κ → ℝ} (hT : gainsConeTech T) (h0 : (y0, v0) ∈ T)
    (hz0 : gainsProfit p0 w0 y0 v0 = 0) (hmax1 : gainsProfitMax T p1 w1 y1 v1)
    (hp0 : p0 = ps0 + t0) (hp1 : p1 = ps1 + t1) (hc : ∑ h, ch h = c0) (hv : ∑ h, vh h = v0)
    (hm0 : m0 = c0 - y0) (hcond : 0 ≤ (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0)) :
    0 ≤ t1 ⬝ᵥ m1 + (p0 - p1) ⬝ᵥ c0 - (w0 - w1) ⬝ᵥ v0 -
      Fintype.card η * (t0 ⬝ᵥ m0 / Fintype.card η - t1 ⬝ᵥ m1 / Fintype.card η) - t1 ⬝ᵥ m1 := by
  have h := hcond.trans (equation_6_10 (ch := ch) (vh := vh) (m1 := m1) hT h0 hz0 hmax1 hp0 hp1
    hc hv hm0)
  rw [tariffReform_sum_transfer, hc, hv] at h
  have hH : (Fintype.card η : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card η : ℝ) * (t0 ⬝ᵥ m0 / Fintype.card η - t1 ⬝ᵥ m1 / Fintype.card η) =
      t0 ⬝ᵥ m0 - t1 ⬝ᵥ m1 := by
    field_simp
  rw [e]
  simp only [sub_dotProduct] at h ⊢
  linarith

/-- Feenstra, Problem 6.3, p. 208 (Ju and Krishna 2000a): with trade balanced at world prices,
`p*⁰·m⁰ = 0` and `p*¹·m¹ = 0`, the reform condition `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)` equals
`p¹·(m¹ − m⁰)`: gains are assured when the change in imports is worth a nonnegative amount at the
new domestic prices. -/
theorem problem_6_3 {ps0 ps1 t1 p1 m0 m1 : ι → ℝ} (hp1 : p1 = ps1 + t1) (hb0 : ps0 ⬝ᵥ m0 = 0)
    (hb1 : ps1 ⬝ᵥ m1 = 0) :
    (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) = p1 ⬝ᵥ (m1 - m0) ∧
      (0 ≤ (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) ↔ 0 ≤ p1 ⬝ᵥ (m1 - m0)) := by
  have e : (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) = p1 ⬝ᵥ (m1 - m0) := by
    subst hp1
    simp only [sub_dotProduct, add_dotProduct, dotProduct_sub] at hb0 hb1 ⊢
    linarith
  exact ⟨e, by rw [e]⟩

end Feenstra.GainsFromTrade

set_option linter.style.longLine false
#print axioms Feenstra.GainsFromTrade.gainsProfit
#print axioms Feenstra.GainsFromTrade.gainsProfitMax
#print axioms Feenstra.GainsFromTrade.gainsConeTech
#print axioms Feenstra.GainsFromTrade.gainsTransfer
#print axioms Feenstra.GainsFromTrade.gainsIsOptimal
#print axioms Feenstra.GainsFromTrade.gainsProfit_smul
#print axioms Feenstra.GainsFromTrade.gains_profit_zero_of_cone
#print axioms Feenstra.GainsFromTrade.gains_profit_le_zero
#print axioms Feenstra.GainsFromTrade.gainsNetput
#print axioms Feenstra.GainsFromTrade.gains_append_dotProduct
#print axioms Feenstra.GainsFromTrade.gains_profitFn_eq_zero
#print axioms Feenstra.GainsFromTrade.equation_6_3
#print axioms Feenstra.GainsFromTrade.equation_6_3_eq
#print axioms Feenstra.GainsFromTrade.gains_sum_dotProduct
#print axioms Feenstra.GainsFromTrade.equation_6_4_identity
#print axioms Feenstra.GainsFromTrade.equation_6_4
#print axioms Feenstra.GainsFromTrade.equation_6_4_strict_iff
#print axioms Feenstra.GainsFromTrade.equation_6_4_prime
#print axioms Feenstra.GainsFromTrade.equation_6_4_prime_gdp
#print axioms Feenstra.GainsFromTrade.gainsFromTrade_lumpSum
#print axioms Feenstra.GainsFromTrade.gainsLinearTech
#print axioms Feenstra.GainsFromTrade.gainsLinearTech_cone
#print axioms Feenstra.GainsFromTrade.gainsFromTrade_lumpSum_instance
#print axioms Feenstra.GainsFromTrade.dixitNormanRevenue
#print axioms Feenstra.GainsFromTrade.dixitNorman_consumer_prices
#print axioms Feenstra.GainsFromTrade.equation_6_5
#print axioms Feenstra.GainsFromTrade.gainsLocallyNonsatiated
#print axioms Feenstra.GainsFromTrade.gainsLocallyNonsatiated_instance
#print axioms Feenstra.GainsFromTrade.dixitNorman_pollSubsidy
#print axioms Feenstra.GainsFromTrade.dixitNorman_kink_revenue_zero
#print axioms Feenstra.GainsFromTrade.gainsSnoc
#print axioms Feenstra.GainsFromTrade.gainsHomogenised
#print axioms Feenstra.GainsFromTrade.gainsHomogenised_cone
#print axioms Feenstra.GainsFromTrade.gains_snoc_dotProduct
#print axioms Feenstra.GainsFromTrade.footnote_6_1_fixedFactor
#print axioms Feenstra.GainsFromTrade.tariffReformTransfer
#print axioms Feenstra.GainsFromTrade.equation_6_9
#print axioms Feenstra.GainsFromTrade.tariffReform_sum_transfer
#print axioms Feenstra.GainsFromTrade.equation_6_10_identity
#print axioms Feenstra.GainsFromTrade.equation_6_10
#print axioms Feenstra.GainsFromTrade.equation_6_10_eq
#print axioms Feenstra.GainsFromTrade.grinolsWong_juKrishna
#print axioms Feenstra.GainsFromTrade.grinolsWong_corollary_a
#print axioms Feenstra.GainsFromTrade.samuelsonKemp_freeTradeBeatsAutarky
#print axioms Feenstra.GainsFromTrade.grinolsWong_corollary_b
#print axioms Feenstra.GainsFromTrade.freeTradeBeatsRestrictedTrade_small
#print axioms Feenstra.GainsFromTrade.grinolsWong_juKrishna_instance
#print axioms Feenstra.GainsFromTrade.regional_dot_blocks
#print axioms Feenstra.GainsFromTrade.tradeDiversion_revenue
#print axioms Feenstra.GainsFromTrade.tradeDiversion_revenue_neg
#print axioms Feenstra.GainsFromTrade.tradeDiversion_example
#print axioms Feenstra.GainsFromTrade.kempWanTransfer
#print axioms Feenstra.GainsFromTrade.kempWan_tot_zero
#print axioms Feenstra.GainsFromTrade.kempWan_transfers_sum_zero
#print axioms Feenstra.GainsFromTrade.kempWan
#print axioms Feenstra.GainsFromTrade.equation_6_13_implies_6_12
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_transshipment
#print axioms Feenstra.GainsFromTrade.krishnaPanagariyaIntraToT
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_bound_eq
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_intraPricesFixed
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_noInitialIntraTrade
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_withTransfers
#print axioms Feenstra.GainsFromTrade.kwCexPs0
#print axioms Feenstra.GainsFromTrade.kwCexPs1
#print axioms Feenstra.GainsFromTrade.kwCexY0
#print axioms Feenstra.GainsFromTrade.kwCexV0
#print axioms Feenstra.GainsFromTrade.kwCexC0
#print axioms Feenstra.GainsFromTrade.kwCexM0
#print axioms Feenstra.GainsFromTrade.kwCexW0
#print axioms Feenstra.GainsFromTrade.kwCexW1
#print axioms Feenstra.GainsFromTrade.kwCex_budget
#print axioms Feenstra.GainsFromTrade.kempWan_printed_false
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_printed_false
#print axioms Feenstra.GainsFromTrade.kwOneG
#print axioms Feenstra.GainsFromTrade.kwOneF
#print axioms Feenstra.GainsFromTrade.kwInstE
#print axioms Feenstra.GainsFromTrade.kwInstTech
#print axioms Feenstra.GainsFromTrade.kwInstU
#print axioms Feenstra.GainsFromTrade.kwInst_one_dot_e
#print axioms Feenstra.GainsFromTrade.kwOneF_dot
#print axioms Feenstra.GainsFromTrade.kwInstTech_cone
#print axioms Feenstra.GainsFromTrade.kwInst_profitMax
#print axioms Feenstra.GainsFromTrade.kwInst_optimal
#print axioms Feenstra.GainsFromTrade.kwInst_zero_profit
#print axioms Feenstra.GainsFromTrade.kwInst_budget
#print axioms Feenstra.GainsFromTrade.kempWan_instance
#print axioms Feenstra.GainsFromTrade.krishnaPanagariya_instance
#print axioms Feenstra.GainsFromTrade.grinolsTransfer
#print axioms Feenstra.GainsFromTrade.equation_6_16
#print axioms Feenstra.GainsFromTrade.equation_6_17
#print axioms Feenstra.GainsFromTrade.grinols_cost_feasible
#print axioms Feenstra.GainsFromTrade.grinolsOmega
#print axioms Feenstra.GainsFromTrade.grinolsOmega_mul
#print axioms Feenstra.GainsFromTrade.equation_6_18
#print axioms Feenstra.GainsFromTrade.grinols1991
#print axioms Feenstra.GainsFromTrade.grinols_omega_le_one
#print axioms Feenstra.GainsFromTrade.grinols_omega_nonneg
#print axioms Feenstra.GainsFromTrade.grinols_omega_crs
#print axioms Feenstra.GainsFromTrade.grinols_crs_printed_false
#print axioms Feenstra.GainsFromTrade.grinols_omega_instance
#print axioms Feenstra.GainsFromTrade.grinols_corollary
#print axioms Feenstra.GainsFromTrade.grinolsInstV
#print axioms Feenstra.GainsFromTrade.grinolsInst_cost
#print axioms Feenstra.GainsFromTrade.grinols1991_instance
#print axioms Feenstra.GainsFromTrade.samuelsonFeasible
#print axioms Feenstra.GainsFromTrade.samuelsonSocialUtility
#print axioms Feenstra.GainsFromTrade.samuelsonFeasible_zero
#print axioms Feenstra.GainsFromTrade.equation_6_20_monotone
#print axioms Feenstra.GainsFromTrade.equation_6_20_quasiconcave
#print axioms Feenstra.GainsFromTrade.samuelsonCexU
#print axioms Feenstra.GainsFromTrade.samuelsonCexW
#print axioms Feenstra.GainsFromTrade.samuelsonCex_sq_quasiconcave
#print axioms Feenstra.GainsFromTrade.samuelsonCex_value
#print axioms Feenstra.GainsFromTrade.samuelsonSocialUtility_not_quasiconcave
#print axioms Feenstra.GainsFromTrade.problem61W
#print axioms Feenstra.GainsFromTrade.problem_6_1
#print axioms Feenstra.GainsFromTrade.problem_6_1_utilitarian_fails
#print axioms Feenstra.GainsFromTrade.problem_6_1_instance
#print axioms Feenstra.GainsFromTrade.problem_6_2_a
#print axioms Feenstra.GainsFromTrade.problem_6_2_b
#print axioms Feenstra.GainsFromTrade.problem_6_3
