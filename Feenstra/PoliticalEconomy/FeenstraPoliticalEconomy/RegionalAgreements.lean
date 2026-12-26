/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Segment

/-!
# Regional trade agreements: Levy (1997) (Feenstra, Ch. 9, pp. 321–327)

Two countries vote by median voter, first on a bilateral free-trade agreement and then on a
multilateral one, over which each bilateral partner has a veto. Country `i`'s median voter has
payoffs `uAᵢ` (autarky), `uBᵢ` (bilateral free trade) and `uMᵢ` (multilateral free trade).

* Voting paths (p. 322): `levyRejectValue` (rejecting the bilateral leads to the multilateral
  vote from autarky), `levyApproved`, `levyAfterBilateral`, `levyAccepts`, `levyPath3`, `levyPath4`;
  `levy_rejectValue_eq` (with `uAᵢ < uMᵢ` rejection yields multilateral free trade, path (1)),
  `levy_path4_excluded` (path (4) never occurs), `levy_bilateral_blocks_iff_path3` (the
  multilateral deal fails after a bilateral one only if both median voters weakly prefer the
  bilateral outcome).
* Median voter utility (pp. 322–325): `levyBudget`; `levy_revenue_convex` (a revenue function of
  the voter's own endowments is convex in the price); `levy_budget_subset_union` and
  `levy_medianVoterUtility_quasiconvex` (utility as a function of the price is quasi-convex);
  `levy_utility_quasiconvex_of_antitone` (composed with the integrated-equilibrium price `p(k_w)`,
  decreasing, it is quasi-convex in `k_w`); `levy_medianVoter_example`.
* Rejection sets (p. 325): `levyRejectionSet`, `levy_rejectionSet_convex`,
  `levy_rejectionSet_not_mem`, `levy_k12_between` (`k_a1 < k12 < k_a2`), `levy_rejectionSets_sides`
  and `levy_rejectionSets_disjoint` (bilateral gains for both ⇒ the rejection sets lie on opposite
  sides of `k12`).
* Theorem (Levy 1997) (a), p. 326: `levy_a_weak` (quasi-convex utilities: at least one median
  voter weakly gains from multilateral over bilateral free trade), `levyStrictQuasiconvex`,
  `levy_a` (strictly quasi-convex: for `k_w ≠ k12` at least one strictly gains),
  `levy_a_needs_strict` (with only quasi-convexity one voter can be indifferent while the other
  vetoes, so the bilateral blocks), `levy_a_no_stumblingBlock` (paths combined: under strict
  quasi-convexity the multilateral agreement is reached).
* Theorem (b), pp. 326–327: `levy_b_productVariety` (reduced-form variety gain plus a price loss
  gives path (3)) and `levy_b` (an instance).
-/

namespace Feenstra.PoliticalEconomy

open Set

/-- Feenstra, p. 322: the payoff of rejecting the bilateral agreement. Next period the two
countries vote from autarky on multilateral free trade, adopted if both median voters weakly
prefer it. -/
noncomputable def levyRejectValue (uA uM uA1 uM1 uA2 uM2 : ℝ) : ℝ :=
  if uA1 ≤ uM1 ∧ uA2 ≤ uM2 then uM else uA

/-- Feenstra, p. 322: after a bilateral agreement, the multilateral agreement is approved unless
one partner vetoes it (strictly prefers bilateral free trade). -/
abbrev levyApproved (uB1 uM1 uB2 uM2 : ℝ) : Prop := uB1 ≤ uM1 ∧ uB2 ≤ uM2

/-- Feenstra, p. 322: a median voter's payoff once the bilateral agreement is in place
(the bilateral phase is short, so only the final regime counts). -/
noncomputable def levyAfterBilateral (uB uM uB1 uM1 uB2 uM2 : ℝ) : ℝ :=
  if levyApproved uB1 uM1 uB2 uM2 then uM else uB

/-- Feenstra, p. 322: a median voter accepts the bilateral agreement if, anticipating the second
vote, it does at least as well as by rejecting. -/
def levyAccepts (uA uB uM uA1 uB1 uM1 uA2 uB2 uM2 : ℝ) : Prop :=
  levyRejectValue uA uM uA1 uM1 uA2 uM2 ≤ levyAfterBilateral uB uM uB1 uM1 uB2 uM2

/-- Feenstra, path (3), p. 322: both accept the bilateral agreement and both reject the
multilateral one. -/
def levyPath3 (uA1 uB1 uM1 uA2 uB2 uM2 : ℝ) : Prop :=
  levyAccepts uA1 uB1 uM1 uA1 uB1 uM1 uA2 uB2 uM2 ∧
    levyAccepts uA2 uB2 uM2 uA1 uB1 uM1 uA2 uB2 uM2 ∧ uM1 < uB1 ∧ uM2 < uB2

/-- Feenstra, path (4), p. 322: both accept the bilateral agreement, then one vetoes the
multilateral deal while the other strictly prefers it. -/
def levyPath4 (uA1 uB1 uM1 uA2 uB2 uM2 : ℝ) : Prop :=
  levyAccepts uA1 uB1 uM1 uA1 uB1 uM1 uA2 uB2 uM2 ∧
    levyAccepts uA2 uB2 uM2 uA1 uB1 uM1 uA2 uB2 uM2 ∧
    ((uM1 < uB1 ∧ uB2 < uM2) ∨ (uM2 < uB2 ∧ uB1 < uM1))

/-- Feenstra, p. 321: by assumption multilateral free trade beats autarky for both median voters,
so rejecting the bilateral agreement leads to multilateral free trade (path (1)). -/
theorem levy_rejectValue_eq {uA uM uA1 uM1 uA2 uM2 : ℝ} (h1 : uA1 < uM1) (h2 : uA2 < uM2) :
    levyRejectValue uA uM uA1 uM1 uA2 uM2 = uM := by
  unfold levyRejectValue
  rw [ite_eq_left ⟨h1.le, h2.le⟩]

/-- Feenstra, p. 322: path (4) never occurs. The median voter who would approve the multilateral
deal foresees the partner's veto and does better by rejecting the bilateral agreement
(multilateral free trade then follows, path (1)). -/
theorem levy_path4_excluded {uA1 uB1 uM1 uA2 uB2 uM2 : ℝ} (h1 : uA1 < uM1) (h2 : uA2 < uM2) :
    ¬ levyPath4 uA1 uB1 uM1 uA2 uB2 uM2 := by
  rintro ⟨hacc1, hacc2, hcase⟩
  unfold levyAccepts at hacc1 hacc2
  rw [levy_rejectValue_eq h1 h2] at hacc1 hacc2
  unfold levyAfterBilateral at hacc1 hacc2
  rcases hcase with ⟨hv, hp⟩ | ⟨hv, hp⟩
  · have hna : ¬ levyApproved uB1 uM1 uB2 uM2 := fun h => absurd h.1 (not_le.2 hv)
    rw [ite_eq_right hna] at hacc2
    linarith
  · have hna : ¬ levyApproved uB1 uM1 uB2 uM2 := fun h => absurd h.2 (not_le.2 hv)
    rw [ite_eq_right hna] at hacc1
    linarith

/-- Feenstra, p. 322: if both median voters accept the bilateral agreement and the multilateral
deal is then not approved, both weakly prefer bilateral to multilateral free trade (path (3), up
to ties). -/
theorem levy_bilateral_blocks_iff_path3 {uA1 uB1 uM1 uA2 uB2 uM2 : ℝ} (h1 : uA1 < uM1)
    (h2 : uA2 < uM2) (hacc1 : levyAccepts uA1 uB1 uM1 uA1 uB1 uM1 uA2 uB2 uM2)
    (hacc2 : levyAccepts uA2 uB2 uM2 uA1 uB1 uM1 uA2 uB2 uM2)
    (hna : ¬ levyApproved uB1 uM1 uB2 uM2) : uM1 ≤ uB1 ∧ uM2 ≤ uB2 := by
  unfold levyAccepts at hacc1 hacc2
  rw [levy_rejectValue_eq h1 h2] at hacc1 hacc2
  unfold levyAfterBilateral at hacc1 hacc2
  rw [ite_eq_right hna] at hacc1 hacc2
  exact ⟨hacc1, hacc2⟩

/-- Feenstra, p. 322 and Figure 9.5: the median voter's budget set at the relative price `p` of
good 1, consumption `c = (c₀, c₁) ≥ 0` with `c₀ + p c₁ ≤ g(p)`, where `g(p)` is the income
from the voter's own endowments. -/
def levyBudget (g : ℝ → ℝ) (p : ℝ) : Set (ℝ × ℝ) :=
  {c | 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.1 + p * c.2 ≤ g p}

/-- Feenstra, Figure 9.5, p. 323: the revenue `g(p) = max {y₀ + p y₁ : y ∈ Y}` from the median
voter's own production set `Y` (the "median voter PPF") is convex in the price. -/
theorem levy_revenue_convex {Y : Set (ℝ × ℝ)} {g : ℝ → ℝ}
    (hg : ∀ p, IsGreatest ((fun y : ℝ × ℝ => y.1 + p * y.2) '' Y) (g p)) :
    ConvexOn ℝ univ g := by
  refine ⟨convex_univ, fun p1 _ p2 _ a b ha hb hab => ?_⟩
  obtain ⟨y, hy, hyg⟩ := (hg (a • p1 + b • p2)).1
  have h1 := (hg p1).2 ⟨y, hy, rfl⟩
  have h2 := (hg p2).2 ⟨y, hy, rfl⟩
  simp only [smul_eq_mul] at hyg h1 h2 ⊢
  rw [← hyg]
  have e : y.1 + (a * p1 + b * p2) * y.2 = a * (y.1 + p1 * y.2) + b * (y.1 + p2 * y.2) := by
    have : y.1 = (a + b) * y.1 := by rw [hab, one_mul]
    linear_combination this
  rw [e]
  nlinarith

/-- Feenstra, pp. 322–323: with convex income `g`, every bundle affordable at a convex combination
of two prices is affordable at one of them. -/
theorem levy_budget_subset_union {g : ℝ → ℝ} {s : Set ℝ} (hg : ConvexOn ℝ s g) {p1 p2 a b : ℝ}
    (hp1 : p1 ∈ s) (hp2 : p2 ∈ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    levyBudget g (a * p1 + b * p2) ⊆ levyBudget g p1 ∪ levyBudget g p2 := by
  rintro c ⟨hc1, hc2, hc⟩
  have hconv := hg.2 hp1 hp2 ha hb hab
  simp only [smul_eq_mul] at hconv
  by_contra hcon
  simp only [mem_union, levyBudget, Set.mem_ofPred_eq, not_or, not_and, not_le] at hcon
  have e1 := hcon.1 hc1 hc2
  have e2 := hcon.2 hc1 hc2
  have e : c.1 + (a * p1 + b * p2) * c.2 = a * (c.1 + p1 * c.2) + b * (c.1 + p2 * c.2) := by
    have : c.1 = (a + b) * c.1 := by rw [hab, one_mul]
    linear_combination this
  have : a * g p1 + b * g p2 < a * (c.1 + p1 * c.2) + b * (c.1 + p2 * c.2) := by
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
  linarith

/-- Feenstra, p. 325: the median voter's utility as a function of the price, `U(p)`, the best
utility in the budget set, is quasi-convex when income is convex in the price. -/
theorem levy_medianVoterUtility_quasiconvex {u : ℝ × ℝ → ℝ} {g U : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ s g)
    (hU : ∀ p ∈ s, IsGreatest (u '' levyBudget g p) (U p)) : QuasiconvexOn ℝ s U := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hs, fun p1 hp1 p2 hp2 a b ha hb hab => ?_⟩
  have hp : a • p1 + b • p2 ∈ s := hs hp1 hp2 ha hb hab
  obtain ⟨c, hc, hcU⟩ := (hU _ hp).1
  simp only [smul_eq_mul] at hc hcU ⊢
  rw [← hcU]
  rcases levy_budget_subset_union hg hp1 hp2 ha hb hab hc with h | h
  · exact le_max_of_le_left ((hU p1 hp1).2 ⟨c, h, rfl⟩)
  · exact le_max_of_le_right ((hU p2 hp2).2 ⟨c, h, rfl⟩)

/-- Feenstra, p. 325: if `U` is quasi-convex in the price and the integrated-equilibrium price
`p(k_w)` is decreasing in the world capital/labour ratio (good 1 labour-intensive, p. 323), the
median voter's utility `U(p(k_w))` is quasi-convex in `k_w`. -/
theorem levy_utility_quasiconvex_of_antitone {U pk : ℝ → ℝ} {S K : Set ℝ}
    (hU : QuasiconvexOn ℝ S U) (hK : Convex ℝ K) (hpk : AntitoneOn pk K)
    (hmaps : MapsTo pk K S) : QuasiconvexOn ℝ K (fun k => U (pk k)) := by
  rw [quasiconvexOn_iff_le_max] at hU ⊢
  refine ⟨hK, fun k1 hk1 k2 hk2 a b ha hb hab => ?_⟩
  have hk : a • k1 + b • k2 ∈ K := hK hk1 hk2 ha hb hab
  have hseg : a • k1 + b • k2 ∈ uIcc k1 k2 := by
    rw [← segment_eq_uIcc]
    exact ⟨a, b, ha, hb, hab, rfl⟩
  have hpseg : pk (a • k1 + b • k2) ∈ segment ℝ (pk k1) (pk k2) := by
    rw [segment_eq_uIcc]
    rcases le_total k1 k2 with h12 | h12
    · rw [uIcc_of_le h12] at hseg
      rw [uIcc_of_ge (hpk hk1 hk2 h12)]
      exact ⟨hpk hk hk2 hseg.2, hpk hk1 hk hseg.1⟩
    · rw [uIcc_of_ge h12] at hseg
      rw [uIcc_of_le (hpk hk2 hk1 h12)]
      exact ⟨hpk hk hk1 hseg.2, hpk hk2 hk hseg.1⟩
  obtain ⟨a', b', ha', hb', hab', he⟩ := hpseg
  have := hU.2 (hmaps hk1) (hmaps hk2) ha' hb' hab'
  rw [he] at this
  exact this

/-- Feenstra, p. 325: a non-vacuity instance. The median voter can produce one unit of either
good (`Y = {(1, 0), (0, 1)}`), so income is `g(p) = max(1, p)`; with utility from the numeraire
only, `U(p) = g(p)`, and `U` is quasi-convex in the price. -/
theorem levy_medianVoter_example :
    (∀ p, IsGreatest ((fun y : ℝ × ℝ => y.1 + p * y.2) '' {((1 : ℝ), (0 : ℝ)), (0, 1)})
      (max 1 p)) ∧
    (∀ p ∈ Ioi (0 : ℝ), IsGreatest ((fun c : ℝ × ℝ => c.1) '' levyBudget (fun q => max 1 q) p)
      (max 1 p)) ∧
    QuasiconvexOn ℝ (Ioi (0 : ℝ)) (fun p : ℝ => max 1 p) := by
  have hY : ∀ p, IsGreatest ((fun y : ℝ × ℝ => y.1 + p * y.2) '' {((1 : ℝ), (0 : ℝ)), (0, 1)})
      (max 1 p) := by
    intro p
    refine ⟨?_, ?_⟩
    · rcases le_total 1 p with h | h
      · exact ⟨(0, 1), by simp, by simp [max_eq_right h]⟩
      · exact ⟨(1, 0), by simp, by simp [max_eq_left h]⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl
      · simp
      · simp
  have hg : ConvexOn ℝ univ (fun q : ℝ => max 1 q) := levy_revenue_convex hY
  have hB : ∀ p ∈ Ioi (0 : ℝ),
      IsGreatest ((fun c : ℝ × ℝ => c.1) '' levyBudget (fun q => max 1 q) p) (max 1 p) := by
    intro p hp
    have hp' : (0 : ℝ) < p := hp
    refine ⟨⟨(max 1 p, 0), ⟨le_max_of_le_left zero_le_one, le_refl _, by simp⟩, rfl⟩, ?_⟩
    rintro _ ⟨c, ⟨hc1, hc2, hc⟩, rfl⟩
    simp only at hc ⊢
    nlinarith
  refine ⟨hY, hB, levy_medianVoterUtility_quasiconvex (u := fun c => c.1) (convex_Ioi 0)
    (hg.subset (subset_univ _) (convex_Ioi 0)) hB⟩

/-- Feenstra, p. 325: the median voter's rejection set, the integrated capital/labour ratios at
which free trade would leave the voter worse off than in autarky (endowment ratio `ka`). -/
def levyRejectionSet (K : Set ℝ) (U : ℝ → ℝ) (ka : ℝ) : Set ℝ := {k ∈ K | U k < U ka}

/-- Feenstra, p. 325: the rejection set of a quasi-convex utility is convex (an interval). -/
theorem levy_rejectionSet_convex {K : Set ℝ} {U : ℝ → ℝ} (hU : QuasiconvexOn ℝ K U) (ka : ℝ) :
    Convex ℝ (levyRejectionSet K U ka) :=
  hU.convex_lt (U ka)

/-- Feenstra, p. 325: the country's own endowment ratio is not in its rejection set. -/
theorem levy_rejectionSet_not_mem (K : Set ℝ) (U : ℝ → ℝ) (ka : ℝ) :
    ka ∉ levyRejectionSet K U ka := fun h => lt_irrefl _ h.2

/-- Feenstra, p. 325: the bilateral capital/labour ratio `k12 = (K₁ + K₂)/(L₁ + L₂)` lies strictly
between the two countries' ratios when `K₁/L₁ < K₂/L₂`. -/
theorem levy_k12_between {K1 K2 L1 L2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (h : K1 / L1 < K2 / L2) :
    K1 / L1 < (K1 + K2) / (L1 + L2) ∧ (K1 + K2) / (L1 + L2) < K2 / L2 := by
  rw [div_lt_div_iff₀ hL1 hL2] at h
  constructor
  · rw [div_lt_div_iff₀ hL1 (by linarith)]
    nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hL2]
    nlinarith

/-- A quasi-convex function on a convex subset of `ℝ` lies below the larger of its values at the
endpoints of any interval. -/
theorem levy_quasiconvexOn_between {K : Set ℝ} {U : ℝ → ℝ} (hU : QuasiconvexOn ℝ K U) {x y z : ℝ}
    (hx : x ∈ K) (hz : z ∈ K) (hxy : x ≤ y) (hyz : y ≤ z) : U y ≤ max (U x) (U z) := by
  have hc := hU (max (U x) (U z))
  have hoc := hc.ordConnected
  exact (hoc.out ⟨hx, le_max_left _ _⟩ ⟨hz, le_max_right _ _⟩ ⟨hxy, hyz⟩).2

/-- Feenstra, p. 325 and Figure 9.7: if both median voters strictly gain from bilateral free trade
(`U₁(k_a1) < U₁(k12)`, `U₂(k_a2) < U₂(k12)`) with `k_a1 < k12 < k_a2`, country 1's rejection set
lies below `k12` and country 2's above it. -/
theorem levy_rejectionSets_sides {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 : ℝ}
    (hU1 : QuasiconvexOn ℝ K U1) (hU2 : QuasiconvexOn ℝ K U2) (hka1 : ka1 ∈ K) (hka2 : ka2 ∈ K)
    (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 < U1 k12) (hb2 : U2 ka2 < U2 k12) :
    levyRejectionSet K U1 ka1 ⊆ Iio k12 ∧ levyRejectionSet K U2 ka2 ⊆ Ioi k12 := by
  constructor
  · rintro r ⟨hr, hrU⟩
    by_contra hcon
    have hcon : k12 ≤ r := not_lt.1 hcon
    have := levy_quasiconvexOn_between hU1 hka1 hr h1.le hcon
    rw [max_eq_left hrU.le] at this
    linarith
  · rintro r ⟨hr, hrU⟩
    by_contra hcon
    have hcon : r ≤ k12 := not_lt.1 hcon
    have := levy_quasiconvexOn_between hU2 hr hka2 hcon h2.le
    rw [max_eq_right hrU.le] at this
    linarith

/-- Feenstra, p. 325: bilateral free trade can benefit both median voters only if their rejection
sets are disjoint (with `k12` outside both). -/
theorem levy_rejectionSets_disjoint {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 : ℝ}
    (hU1 : QuasiconvexOn ℝ K U1) (hU2 : QuasiconvexOn ℝ K U2) (hka1 : ka1 ∈ K) (hka2 : ka2 ∈ K)
    (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 < U1 k12) (hb2 : U2 ka2 < U2 k12) :
    Disjoint (levyRejectionSet K U1 ka1) (levyRejectionSet K U2 ka2) ∧
      k12 ∉ levyRejectionSet K U1 ka1 ∪ levyRejectionSet K U2 ka2 := by
  obtain ⟨hs1, hs2⟩ := levy_rejectionSets_sides hU1 hU2 hka1 hka2 h1 h2 hb1 hb2
  refine ⟨Set.disjoint_left.2 fun r hr1 hr2 => ?_, ?_⟩
  · have a := hs1 hr1
    have b := hs2 hr2
    simp only [mem_Iio, mem_Ioi] at a b
    linarith
  · rintro (h | h)
    · exact lt_irrefl _ (mem_Iio.1 (hs1 h))
    · exact lt_irrefl _ (mem_Ioi.1 (hs2 h))

/-- Feenstra, Theorem (Levy 1997) (a), p. 326, with quasi-convex utilities: if both median voters
strictly gain from bilateral free trade, at least one weakly gains in moving on to multilateral
free trade, whatever the world ratio `k_w`. -/
theorem levy_a_weak {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 kw : ℝ}
    (hU1 : QuasiconvexOn ℝ K U1) (hU2 : QuasiconvexOn ℝ K U2) (hka1 : ka1 ∈ K) (hka2 : ka2 ∈ K)
    (hkw : kw ∈ K) (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 < U1 k12)
    (hb2 : U2 ka2 < U2 k12) : U1 k12 ≤ U1 kw ∨ U2 k12 ≤ U2 kw := by
  rcases le_total k12 kw with h | h
  · left
    rcases le_max_iff.1 (levy_quasiconvexOn_between hU1 hka1 hkw h1.le h) with h' | h'
    · exact absurd h' (not_le.2 hb1)
    · exact h'
  · right
    rcases le_max_iff.1 (levy_quasiconvexOn_between hU2 hkw hka2 h h2.le) with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hb2)

/-- Strict quasi-convexity on a subset of `ℝ`: strictly below the larger endpoint value inside any
interval. -/
def levyStrictQuasiconvex (K : Set ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ x ∈ K, ∀ z ∈ K, ∀ y, x < y → y < z → U y < max (U x) (U z)

/-- Feenstra, Theorem (Levy 1997) (a), p. 326: with strictly quasi-convex median-voter utilities
`U₁(k_w)`, `U₂(k_w)`, if both median voters (weakly) gain from bilateral free trade, with
`k_a1 < k12 < k_a2`, then for every multilateral world ratio `k_w ≠ k12` at least one median
voter strictly gains in moving from bilateral to multilateral free trade (country 1 if
`k_w > k12`, country 2 if `k_w < k12`). -/
theorem levy_a {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 kw : ℝ}
    (hU1 : levyStrictQuasiconvex K U1) (hU2 : levyStrictQuasiconvex K U2) (hka1 : ka1 ∈ K)
    (hka2 : ka2 ∈ K) (hkw : kw ∈ K) (h1 : ka1 < k12) (h2 : k12 < ka2) (hb1 : U1 ka1 ≤ U1 k12)
    (hb2 : U2 ka2 ≤ U2 k12) (hne : kw ≠ k12) : U1 k12 < U1 kw ∨ U2 k12 < U2 kw := by
  rcases lt_or_gt_of_ne hne with h | h
  · right
    rcases lt_max_iff.1 (hU2 kw hkw ka2 hka2 k12 h h2) with h' | h'
    · exact h'
    · exact absurd h' (not_lt.2 hb2)
  · left
    rcases lt_max_iff.1 (hU1 ka1 hka1 kw hkw k12 h1 h) with h' | h'
    · exact absurd h' (not_lt.2 hb1)
    · exact h'

/-- Feenstra, Theorem (a), p. 326: strictness matters. With only quasi-convex utilities
(`U₁(k) = min(k, 1)`, `U₂(k) = -k`, `k_a1 = 0`, `k12 = 1`, `k_w = 2`, `k_a2 = 3`) both median
voters prefer multilateral free trade to autarky and accept the bilateral agreement, but
median voter 1 is indifferent between bilateral and multilateral free trade while median
voter 2 vetoes: the bilateral agreement blocks multilateral free trade. -/
theorem levy_a_needs_strict :
    QuasiconvexOn ℝ univ (fun k : ℝ => min k 1) ∧ QuasiconvexOn ℝ univ (fun k : ℝ => -k) ∧
    min (0 : ℝ) 1 < min 1 1 ∧ -(3 : ℝ) < -1 ∧ min (0 : ℝ) 1 < min 2 1 ∧ -(3 : ℝ) < -2 ∧
    levyAccepts (min 0 1) (min 1 1) (min 2 1) (min 0 1) (min 1 1) (min 2 1) (-3) (-1) (-2) ∧
    levyAccepts (-3) (-1) (-2) (min 0 1) (min 1 1) (min 2 1) (-3) (-1) (-2) ∧
    ¬ levyApproved (min 1 1) (min 2 1) (-1) (-2) := by
  have hna : ¬ levyApproved (min (1 : ℝ) 1) (min 2 1) (-1) (-2) := fun h => by
    have := h.2; norm_num at this
  have hr : levyRejectValue (min (0 : ℝ) 1) (min 2 1) (min 0 1) (min 2 1) (-3) (-2) =
      min 2 1 := levy_rejectValue_eq (by norm_num) (by norm_num)
  have hr2 : levyRejectValue (-3 : ℝ) (-2) (min 0 1) (min 2 1) (-3) (-2) = -2 :=
    levy_rejectValue_eq (by norm_num) (by norm_num)
  refine ⟨MonotoneOn.quasiconvexOn (fun _ _ _ _ h => min_le_min_right 1 h) convex_univ,
    AntitoneOn.quasiconvexOn (fun _ _ _ _ h => neg_le_neg h) convex_univ, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, hna⟩
  · unfold levyAccepts levyAfterBilateral
    rw [hr, ite_eq_right hna]
    norm_num
  · unfold levyAccepts levyAfterBilateral
    rw [hr2, ite_eq_right hna]
    norm_num

/-- Feenstra, Theorem (Levy 1997) (a) and p. 326: under a Heckscher–Ohlin structure where the
median voters' utilities `Uᵢ(k_w)` are strictly quasi-convex, a bilateral agreement is never a
stumbling block. If multilateral free trade beats autarky for both (`Uᵢ(k_ai) < Uᵢ(k_w)`) and
both accept the bilateral agreement, the multilateral agreement is then approved. -/
theorem levy_a_no_stumblingBlock {K : Set ℝ} {U1 U2 : ℝ → ℝ} {ka1 ka2 k12 kw : ℝ}
    (hU1 : levyStrictQuasiconvex K U1) (hU2 : levyStrictQuasiconvex K U2) (hka1 : ka1 ∈ K)
    (hka2 : ka2 ∈ K) (hkw : kw ∈ K) (h1 : ka1 < k12) (h2 : k12 < ka2)
    (hM1 : U1 ka1 < U1 kw) (hM2 : U2 ka2 < U2 kw)
    (hacc1 : levyAccepts (U1 ka1) (U1 k12) (U1 kw) (U1 ka1) (U1 k12) (U1 kw) (U2 ka2) (U2 k12)
      (U2 kw))
    (hacc2 : levyAccepts (U2 ka2) (U2 k12) (U2 kw) (U1 ka1) (U1 k12) (U1 kw) (U2 ka2) (U2 k12)
      (U2 kw)) :
    levyApproved (U1 k12) (U1 kw) (U2 k12) (U2 kw) := by
  by_contra hna
  obtain ⟨e1, e2⟩ := levy_bilateral_blocks_iff_path3 hM1 hM2 hacc1 hacc2 hna
  by_cases hk : kw = k12
  · subst hk
    exact hna ⟨le_refl _, le_refl _⟩
  · rcases levy_a hU1 hU2 hka1 hka2 hkw h1 h2 (by linarith) (by linarith) hk with h | h
    · linarith
    · linarith

/-- Feenstra, Theorem (b), pp. 326–327, in reduced form. Countries 1 and 2 are identical, so the
bilateral agreement doubles product variety (`φ(n) → φ(2n)`) at an unchanged price; adding the
labour-abundant country 3 brings no new varieties but lowers the relative price of the
labour-intensive good, a loss `h(k) - h(k_w) > 0` for each median voter, smaller than the variety
gain (so the variety gain is positive). Then both median voters gain from bilateral and from
multilateral free trade relative to autarky, but lose going from bilateral to multilateral:
path (3) occurs and the multilateral deal is not approved. -/
theorem levy_b_productVariety {φn φ2n hk hkw : ℝ} (hloss : hkw < hk)
    (hsmall : hk - hkw < φ2n - φn) :
    φn + hk < φ2n + hk ∧ φn + hk < φ2n + hkw ∧ φ2n + hkw < φ2n + hk ∧
    levyPath3 (φn + hk) (φ2n + hk) (φ2n + hkw) (φn + hk) (φ2n + hk) (φ2n + hkw) ∧
    ¬ levyApproved (φ2n + hk) (φ2n + hkw) (φ2n + hk) (φ2n + hkw) := by
  have hAM : φn + hk < φ2n + hkw := by linarith
  have hMB : φ2n + hkw < φ2n + hk := by linarith
  have hna : ¬ levyApproved (φ2n + hk) (φ2n + hkw) (φ2n + hk) (φ2n + hkw) :=
    fun h => absurd h.1 (not_le.2 hMB)
  have hacc : levyAccepts (φn + hk) (φ2n + hk) (φ2n + hkw) (φn + hk) (φ2n + hk) (φ2n + hkw)
      (φn + hk) (φ2n + hk) (φ2n + hkw) := by
    unfold levyAccepts levyAfterBilateral
    rw [levy_rejectValue_eq hAM hAM, ite_eq_right hna]
    exact hMB.le
  exact ⟨by linarith, hAM, hMB, ⟨hacc, hacc, hMB, hMB⟩, hna⟩

/-- Feenstra, Theorem (Levy 1997) (b), p. 326: it is possible that both median voters gain from
bilateral and from multilateral free trade relative to autarky but lose from multilateral relative
to bilateral free trade (variety gain `1`, price loss `1/2`). -/
theorem levy_b :
    ∃ uA uB uM : ℝ, uA < uB ∧ uA < uM ∧ uM < uB ∧ levyPath3 uA uB uM uA uB uM ∧
      ¬ levyApproved uB uM uB uM := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := levy_b_productVariety (φn := 1) (φ2n := 2) (hk := 0)
    (hkw := -1 / 2) (by norm_num) (by norm_num)
  exact ⟨_, _, _, h1, h2, h3, h4, h5⟩

end Feenstra.PoliticalEconomy
