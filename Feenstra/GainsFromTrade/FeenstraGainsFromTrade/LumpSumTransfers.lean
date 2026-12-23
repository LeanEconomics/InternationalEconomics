/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib
import MWGProduction.Profit
import FeenstraTwoSectorModels.Basic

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
