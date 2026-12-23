/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGainsFromTrade.CommodityTaxes
import MWGClassicalDemand.DualitySupport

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
