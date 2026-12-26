/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.TruthfulContributions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation

/-!
# Truthful equilibria with several lobbies (Feenstra, Chapter 9, p. 307)

The Bernheim–Whinston (1986) result the book accepts, proved for any finite set `J_o` of lobbies.
For `S ⊆ J_o` let `V(S) = sup_p [α W(p) + Σ_{j ∈ S} W_j(p)]` (`bernheimWhinstonValue`).

* `bernheimWhinston_truthful_iff`: a policy `p₀` and constants `B` with `B_j ≤ W_j(p₀)` form a
  truthful equilibrium exactly when each `α W + Σ_S W_j` is bounded above, `p₀` maximises
  `α W + Σ_{J_o} W_j`, `Σ_S B_j ≤ V(J_o) − V(J_o ∖ S)` for every `S ⊆ J_o`
  (`bernheimWhinstonFeasible`), and every lobby belongs to some `S` where this binds
  (`bernheimWhinstonTight`). Given the inequalities, the last condition says that `B` is on the
  Pareto frontier of the region (`bernheimWhinston_tight_iff_maximal`);
* `bernheimWhinston_equilibrium_iff`: `bernheimWhinstonTruthfulEquilibrium` holds if and only if
  each `α W + Σ_S W_j` is bounded above and `α W + Σ_{J_o} W_j` attains its maximum; hence it holds
  for continuous welfare on a compact set of policies (`bernheimWhinston_compact`,
  `bernheimWhinston_compactOn`) and for finitely many policies (`bernheimWhinston_finite`);
* `bernheimWhinston_policy_iff`: the policies of truthful equilibria are the maximisers of
  `α W + Σ_{J_o} W_j`;
* `bernheimWhinston_truthful_bestResponse`: against any schedules of the other lobbies, a lobby
  can do no better than with a truthful schedule;
* `bernheimWhinston_unbounded_false`: without boundedness there may be no truthful equilibrium;
  `bernheimWhinston_region_needed`: without `B_j ≤ W_j(p₀)` the equilibrium policy need not
  maximise `α W + Σ_{J_o} W_j`;
* `bernheimWhinston_twoLobby_iff` and `bernheimWhinston_twoLobby_instance`: two lobbies with
  opposed interests over two policies, where the contributions are those of a second-price auction.
-/

namespace Feenstra.PoliticalEconomy

open Finset

variable {ι P : Type*}

/-- The joint surplus `α W(q) + Σ_{j ∈ S} W_j(q)` of the government and the lobbies in `S`. -/
def bernheimWhinstonSurplus (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) (S : Finset ι) (q : P) : ℝ :=
  α * W q + ∑ j ∈ S, Wl j q

/-- The value `V(S) = sup_q [α W(q) + Σ_{j ∈ S} W_j(q)]` of the coalition `S`. -/
noncomputable def bernheimWhinstonValue (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) (S : Finset ι) : ℝ :=
  ⨆ q, bernheimWhinstonSurplus Wl W α S q

/-- The coalition inequalities on net payoffs: `Σ_{j ∈ S} B_j ≤ V(J_o) − V(J_o ∖ S)`. -/
def bernheimWhinstonFeasible [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) : Prop :=
  ∀ S ⊆ Jo, ∑ j ∈ S, B j ≤
    bernheimWhinstonValue Wl W α Jo - bernheimWhinstonValue Wl W α (Jo \ S)

/-- Some coalition inequality involving lobby `j` binds. -/
def bernheimWhinstonTight [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) (j : ι) : Prop :=
  ∃ S ⊆ Jo, j ∈ S ∧ ∑ i ∈ S, B i =
    bernheimWhinstonValue Wl W α Jo - bernheimWhinstonValue Wl W α (Jo \ S)

/-- Raising the coordinate `j` of `B` by `δ` raises the sum over `S` by `δ` if `j ∈ S`. -/
theorem bernheimWhinston_sum_update [DecidableEq ι] (S : Finset ι) (B : ι → ℝ) (j : ι) (δ : ℝ) :
    ∑ i ∈ S, Function.update B j (B j + δ) i = ∑ i ∈ S, B i + if j ∈ S then δ else 0 := by
  split_ifs with hj
  · rw [sum_update_of_mem hj, ← add_sum_erase S B hj, sdiff_singleton_eq_erase]
    ring
  · rw [sum_update_of_notMem hj, add_zero]

/-- If all constraints `Σ_S B ≤ c S` hold and `j ∈ J_o`, the coordinate `j` can be raised by some
`δ ≥ 0` keeping them all, with one that contains `j` then binding; `δ > 0` if none bound before. -/
theorem bernheimWhinston_raise [DecidableEq ι] {Jo : Finset ι} {c : Finset ι → ℝ} {B : ι → ℝ}
    (hB : ∀ S ⊆ Jo, ∑ i ∈ S, B i ≤ c S) {j : ι} (hj : j ∈ Jo) :
    ∃ δ, 0 ≤ δ ∧ (∀ S ⊆ Jo, ∑ i ∈ S, Function.update B j (B j + δ) i ≤ c S) ∧
      (∀ S ⊆ Jo, j ∈ S → δ ≤ c S - ∑ i ∈ S, B i) ∧
      ∃ S ⊆ Jo, j ∈ S ∧ δ = c S - ∑ i ∈ S, B i := by
  obtain ⟨S₀, hS₀, hmin⟩ := exists_min_image (Jo.powerset.filter (j ∈ ·))
    (fun S => c S - ∑ i ∈ S, B i) ⟨{j}, by simpa using hj⟩
  simp only [mem_filter, mem_powerset] at hS₀ hmin
  refine ⟨c S₀ - ∑ i ∈ S₀, B i, by linarith [hB S₀ hS₀.1], fun S hS => ?_,
    fun S hS hjS => hmin S ⟨hS, hjS⟩, S₀, hS₀.1, hS₀.2, rfl⟩
  rw [bernheimWhinston_sum_update]
  split_ifs with hjS
  · linarith [hmin S ⟨hS, hjS⟩]
  · linarith [hB S hS]

/-- The greedy step behind Bernheim–Whinston: for any bounds `c S` with `c ∅ ≥ 0` there is a `B`
with `Σ_S B ≤ c S` for every `S ⊆ J_o` such that each `j ∈ J_o` belongs to an `S` where this
binds. -/
theorem bernheimWhinston_exists_tight (Jo : Finset ι) (c : Finset ι → ℝ)
    (hc : 0 ≤ c ∅) :
    ∃ B : ι → ℝ, (∀ S ⊆ Jo, ∑ i ∈ S, B i ≤ c S) ∧
      ∀ j ∈ Jo, ∃ S ⊆ Jo, j ∈ S ∧ ∑ i ∈ S, B i = c S := by
  classical
  suffices h : ∀ T ⊆ Jo, ∃ B : ι → ℝ, (∀ S ⊆ Jo, ∑ i ∈ S, B i ≤ c S) ∧
      ∀ j ∈ T, ∃ S ⊆ Jo, j ∈ S ∧ ∑ i ∈ S, B i = c S from h Jo Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => -∑ S ∈ Jo.powerset, |c S|, fun S hS => ?_, by simp⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hc
    · have h1 : |c S| ≤ ∑ S ∈ Jo.powerset, |c S| :=
        single_le_sum (f := fun S => |c S|) (fun _ _ => abs_nonneg _) (mem_powerset.2 hS)
      have h2 : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      rw [sum_const, nsmul_eq_mul]
      nlinarith [neg_abs_le (c S), abs_nonneg (c S)]
  | insert j T _ ih =>
    intro hT
    obtain ⟨B, hB, htight⟩ := ih ((subset_insert j T).trans hT)
    obtain ⟨δ, hδ, hB', hle, S₀, hS₀, hjS₀, hδeq⟩ :=
      bernheimWhinston_raise hB (hT (mem_insert_self j T))
    refine ⟨_, hB', fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · refine ⟨S₀, hS₀, hjS₀, ?_⟩
      rw [bernheimWhinston_sum_update, ite_eq_left hjS₀]
      linarith
    · obtain ⟨S, hS, hiS, hSeq⟩ := htight i hi
      refine ⟨S, hS, hiS, ?_⟩
      rw [bernheimWhinston_sum_update]
      split_ifs with hjS
      · linarith [hle S hS hjS]
      · linarith

/-- With truthful schedules the government's objective is at least the surplus net of `B` of any
coalition `S ⊆ T`. -/
theorem bernheimWhinston_objective_ge {S T : Finset ι} (hST : S ⊆ T) (Wl : ι → P → ℝ)
    (W : P → ℝ) (α : ℝ) (B : ι → ℝ) (q : P) :
    bernheimWhinstonSurplus Wl W α S q - ∑ j ∈ S, B j ≤
      grossmanHelpmanObjective T W α (grossmanHelpmanTruthful Wl B) q := by
  have h1 : ∑ j ∈ S, (Wl j q - B j) ≤ ∑ j ∈ S, grossmanHelpmanTruthful Wl B j q :=
    sum_le_sum fun j _ => le_max_right _ _
  have h2 : ∑ j ∈ S, grossmanHelpmanTruthful Wl B j q ≤
      ∑ j ∈ T, grossmanHelpmanTruthful Wl B j q :=
    sum_le_sum_of_subset_of_nonneg hST fun j _ _ => grossmanHelpmanTruthful_nonneg Wl B j q
  rw [sum_sub_distrib] at h1
  simp only [bernheimWhinstonSurplus, grossmanHelpmanObjective]
  linarith

/-- With truthful schedules the government's objective equals the surplus net of `B` of the
coalition of lobbies that contribute at `q`. -/
theorem bernheimWhinston_objective_eq (Jo : Finset ι) (Wl : ι → P → ℝ)
    (W : P → ℝ) (α : ℝ) (B : ι → ℝ) (q : P) :
    ∃ S ⊆ Jo, grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q =
      bernheimWhinstonSurplus Wl W α S q - ∑ j ∈ S, B j := by
  classical
  refine ⟨Jo.filter fun j => 0 ≤ Wl j q - B j, filter_subset _ _, ?_⟩
  have h : ∑ j ∈ Jo, grossmanHelpmanTruthful Wl B j q =
      ∑ j ∈ Jo.filter (fun j => 0 ≤ Wl j q - B j), (Wl j q - B j) := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [grossmanHelpmanTruthful]
    split_ifs with h
    · exact max_eq_right h
    · exact max_eq_left (not_le.1 h).le
  simp only [bernheimWhinstonSurplus, grossmanHelpmanObjective]
  rw [h, sum_sub_distrib]
  ring

/-- The surplus of a coalition at any policy is at most its value. -/
theorem bernheimWhinston_le_value {Wl : ι → P → ℝ} {W : P → ℝ} {α : ℝ} {S : Finset ι}
    (hb : BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) (q : P) :
    bernheimWhinstonSurplus Wl W α S q ≤ bernheimWhinstonValue Wl W α S :=
  le_ciSup hb q

/-- If `p₀` maximises the surplus of `S`, the value of `S` is attained there. -/
theorem bernheimWhinston_value_eq {Wl : ι → P → ℝ} {W : P → ℝ} {α : ℝ} {S : Finset ι} {p₀ : P}
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α S q ≤ bernheimWhinstonSurplus Wl W α S p₀) :
    bernheimWhinstonValue Wl W α S = bernheimWhinstonSurplus Wl W α S p₀ :=
  have : Nonempty P := ⟨p₀⟩
  le_antisymm (ciSup_le hp₀) (le_ciSup ⟨_, by rintro _ ⟨q, rfl⟩; exact hp₀ q⟩ p₀)

/-- The coalition inequalities bound the government's objective under truthful schedules by
`V(J_o) − Σ_{J_o} B_j`. -/
theorem bernheimWhinston_objective_le [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hB : bernheimWhinstonFeasible Jo Wl W α B) (q : P) :
    grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q ≤
      bernheimWhinstonValue Wl W α Jo - ∑ j ∈ Jo, B j := by
  obtain ⟨S, hS, heq⟩ := bernheimWhinston_objective_eq Jo Wl W α B q
  have h1 := hB (Jo \ S) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hS] at h1
  have h2 := sum_sdiff (f := B) hS
  linarith [bernheimWhinston_le_value (hb S hS) q]

/-- Under the coalition inequalities, a maximiser `p₀` of the joint surplus has `B_j ≤ W_j(p₀)`
(from the inequality for `{j}`). -/
theorem bernheimWhinston_region [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀)
    (hB : bernheimWhinstonFeasible Jo Wl W α B) : ∀ j ∈ Jo, B j ≤ Wl j p₀ := by
  intro j hj
  have h1 := hB {j} (singleton_subset_iff.2 hj)
  rw [sum_singleton, bernheimWhinston_value_eq hp₀] at h1
  have h2 := bernheimWhinston_le_value (hb (Jo \ {j}) sdiff_subset) p₀
  have h3 := sum_sdiff (f := fun i => Wl i p₀) (singleton_subset_iff.2 hj)
  rw [sum_singleton] at h3
  simp only [bernheimWhinstonSurplus] at h1 h2
  linarith

/-- Under the coalition inequalities, a maximiser `p₀` of the joint surplus is a best choice of
the government facing the truthful schedules. -/
theorem bernheimWhinston_govBest [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀)
    (hB : bernheimWhinstonFeasible Jo Wl W α B) :
    grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B))
      p₀ := by
  intro q
  have h := bernheimWhinston_objective_le hb hB q
  rw [bernheimWhinston_value_eq hp₀] at h
  exact h.trans (bernheimWhinston_objective_ge Subset.rfl Wl W α B p₀)

/-- The government's objective when lobby `j` alone switches to the schedule `R'`. -/
theorem bernheimWhinston_objective_update [DecidableEq ι] {Jo : Finset ι} {j : ι} (hj : j ∈ Jo)
    (W : P → ℝ) (α : ℝ) (R : ι → P → ℝ) (R' : P → ℝ) (q : P) :
    grossmanHelpmanObjective Jo W α (Function.update R j R') q =
      R' q + grossmanHelpmanObjective (Jo.erase j) W α R q := by
  simp only [grossmanHelpmanObjective]
  rw [← add_sum_erase Jo _ hj, Function.update_self,
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  ring

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), sufficiency: if `p₀` maximises the joint surplus
`α W + Σ_{J_o} W_j`, and `B` satisfies the coalition inequalities with each lobby in one that
binds, then `p₀` and the truthful schedules (9.12) with constants `B` form an equilibrium in the
region `B_j ≤ W_j(p₀)`. -/
theorem bernheimWhinston_equilibrium_of_tight [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀)
    (hB : bernheimWhinstonFeasible Jo Wl W α B)
    (ht : ∀ j ∈ Jo, bernheimWhinstonTight Jo Wl W α B j) :
    grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀ := by
  have hreg := bernheimWhinston_region hb hp₀ hB
  refine ⟨⟨fun j _ q => grossmanHelpmanTruthful_nonneg Wl B j q,
    bernheimWhinston_govBest hb hp₀ hB, fun j hj R' hR' p' hbest => ?_⟩, hreg⟩
  have : Nonempty P := ⟨p₀⟩
  rw [grossmanHelpman_footnote_3, min_eq_right (hreg j hj)]
  obtain ⟨S, hS, hjS, hSeq⟩ := ht j hj
  have hsub : Jo \ S ⊆ Jo.erase j := fun i hi => by
    rw [mem_sdiff] at hi
    exact mem_erase.2 ⟨fun h => hi.2 (h ▸ hjS), hi.1⟩
  -- the government secures at least `V(J_o ∖ S) − Σ_{J_o ∖ S} B` without lobby `j`
  have h1 : bernheimWhinstonValue Wl W α (Jo \ S) ≤
      grossmanHelpmanObjective Jo W α (Function.update (grossmanHelpmanTruthful Wl B) j R') p' +
        ∑ i ∈ Jo \ S, B i := by
    refine ciSup_le fun q => ?_
    have h2 := hbest q
    rw [bernheimWhinston_objective_update hj] at h2
    linarith [bernheimWhinston_objective_ge hsub Wl W α B q, hR' q]
  rw [bernheimWhinston_objective_update hj] at h1
  have h3 := bernheimWhinston_objective_le hb hB p'
  have h4 : grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) p' =
      grossmanHelpmanTruthful Wl B j p' +
        grossmanHelpmanObjective (Jo.erase j) W α (grossmanHelpmanTruthful Wl B) p' := by
    rw [← bernheimWhinston_objective_update hj, Function.update_eq_self]
  have h5 : Wl j p' - B j ≤ grossmanHelpmanTruthful Wl B j p' := le_max_right _ _
  have h6 := sum_sdiff (f := B) hS
  linarith

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), the characterisation: `p₀` and the truthful
schedules (9.12) with constants `B` form an equilibrium with `B_j ≤ W_j(p₀)` if and only if every
partial surplus `α W + Σ_S W_j` is bounded above, `p₀` maximises `α W + Σ_{J_o} W_j`, and `B`
satisfies all the coalition inequalities with each lobby in one that binds. -/
theorem bernheimWhinston_truthful_iff [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P} :
    (grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀) ↔
    (∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) ∧
      (∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀) ∧
      bernheimWhinstonFeasible Jo Wl W α B ∧
      ∀ j ∈ Jo, bernheimWhinstonTight Jo Wl W α B j := by
  refine ⟨fun ⟨heq, hreg⟩ => ?_, fun ⟨hb, hp₀, hB, ht⟩ =>
    bernheimWhinston_equilibrium_of_tight hb hp₀ hB ht⟩
  have : Nonempty P := ⟨p₀⟩
  have hG : grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) p₀ =
      bernheimWhinstonSurplus Wl W α Jo p₀ - ∑ j ∈ Jo, B j := by
    rw [grossmanHelpman_objective_truthful_eq Jo Wl W α B hreg, sum_sub_distrib]
    simp only [bernheimWhinstonSurplus]
    ring
  have hle : ∀ S ⊆ Jo, ∀ q, bernheimWhinstonSurplus Wl W α S q ≤
      bernheimWhinstonSurplus Wl W α Jo p₀ - ∑ j ∈ Jo, B j + ∑ j ∈ S, B j := fun S hS q => by
    linarith [bernheimWhinston_objective_ge hS Wl W α B q, heq.2.1 q]
  have hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)) := fun S hS =>
    ⟨_, by rintro _ ⟨q, rfl⟩; exact hle S hS q⟩
  have hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀ :=
    fun q => by linarith [hle Jo Subset.rfl q]
  have hB : bernheimWhinstonFeasible Jo Wl W α B := fun S hS => by
    have h1 : bernheimWhinstonValue Wl W α (Jo \ S) ≤ _ := ciSup_le (hle (Jo \ S) sdiff_subset)
    rw [bernheimWhinston_value_eq hp₀]
    linarith [sum_sdiff (f := B) hS]
  refine ⟨hb, hp₀, hB, fun j hj => ?_⟩
  obtain ⟨δ, hδ, hB', -, S, hS, hjS, hδeq⟩ := bernheimWhinston_raise hB hj
  -- if no inequality with `j` binds, `j` gains by asking for `B_j + δ`
  have hreg' := bernheimWhinston_region hb hp₀ hB' j hj
  rw [Function.update_self] at hreg'
  have hsched : Function.update (grossmanHelpmanTruthful Wl B) j
      (grossmanHelpmanTruthful Wl (Function.update B j (B j + δ)) j) =
      grossmanHelpmanTruthful Wl (Function.update B j (B j + δ)) := by
    funext i q
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
    · simp only [Function.update_of_ne hij, grossmanHelpmanTruthful]
  have hdev := heq.2.2 j hj _ (grossmanHelpmanTruthful_nonneg Wl _ j) p₀
    (by rw [hsched]; exact bernheimWhinston_govBest hb hp₀ hB')
  rw [grossmanHelpman_footnote_3, grossmanHelpman_footnote_3, Function.update_self,
    min_eq_right hreg', min_eq_right (hreg j hj)] at hdev
  exact ⟨S, hS, hjS, by linarith⟩

/-- The constants `B` that support a truthful equilibrium are the Pareto frontier of the region cut
out by the coalition inequalities: given those, every lobby is in one that binds if and only if no
other `B'` in the region is at least as good for every lobby. -/
theorem bernheimWhinston_tight_iff_maximal [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} (hB : bernheimWhinstonFeasible Jo Wl W α B) :
    (∀ j ∈ Jo, bernheimWhinstonTight Jo Wl W α B j) ↔
      ∀ B', bernheimWhinstonFeasible Jo Wl W α B' → (∀ j ∈ Jo, B j ≤ B' j) →
        ∀ j ∈ Jo, B' j = B j := by
  constructor
  · intro ht B' hB' hle j hj
    obtain ⟨S, hS, hjS, hSeq⟩ := ht j hj
    have h1 : ∑ i ∈ S, B i = ∑ i ∈ S, B' i :=
      le_antisymm (sum_le_sum fun i hi => hle i (hS hi)) (hSeq ▸ hB' S hS)
    exact ((sum_eq_sum_iff_of_le fun i hi => hle i (hS hi)).1 h1 j hjS).symm
  · intro hmax j hj
    obtain ⟨δ, hδ, hB', -, S, hS, hjS, hδeq⟩ := bernheimWhinston_raise hB hj
    have h := hmax _ hB' (fun i _ => by
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        linarith
      · rw [Function.update_of_ne hij]) j hj
    rw [Function.update_self] at h
    exact ⟨S, hS, hjS, by linarith⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), existence at a given policy: if every partial
surplus is bounded above and `p₀` maximises `α W + Σ_{J_o} W_j`, then truthful schedules exist that
form an equilibrium with `p₀`, in the region `B_j ≤ W_j(p₀)`. -/
theorem bernheimWhinston_exists_of_max [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S)))
    (hp₀ : ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀) :
    ∃ B : ι → ℝ, grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀ := by
  obtain ⟨B, hB, ht⟩ := bernheimWhinston_exists_tight Jo
    (fun S => bernheimWhinstonValue Wl W α Jo - bernheimWhinstonValue Wl W α (Jo \ S)) (by simp)
  exact ⟨B, bernheimWhinston_equilibrium_of_tight hb hp₀ hB ht⟩

/-- Feenstra, p. 307: the policies of truthful equilibria (in the region `B_j ≤ W_j(p₀)`) are
exactly the maximisers of the joint surplus `α W + Σ_{J_o} W_j`. -/
theorem bernheimWhinston_policy_iff [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {p₀ : P}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) :
    (∃ B : ι → ℝ, grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀) ↔
    ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀ :=
  ⟨fun ⟨_, h⟩ => (bernheimWhinston_truthful_iff.1 h).2.1, bernheimWhinston_exists_of_max hb⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986): a truthful equilibrium exists if and only if
every partial surplus `α W + Σ_S W_j`, `S ⊆ J_o`, is bounded above and the joint surplus
`α W + Σ_{J_o} W_j` attains its maximum. -/
theorem bernheimWhinston_equilibrium_iff [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} :
    bernheimWhinstonTruthfulEquilibrium Jo Wl W α ↔
      (∀ S ⊆ Jo, BddAbove (Set.range (bernheimWhinstonSurplus Wl W α S))) ∧
        ∃ p₀, ∀ q, bernheimWhinstonSurplus Wl W α Jo q ≤ bernheimWhinstonSurplus Wl W α Jo p₀ := by
  constructor
  · rintro ⟨B, p₀, h⟩
    obtain ⟨hb, hp₀, -⟩ := bernheimWhinston_truthful_iff.1 h
    exact ⟨hb, p₀, hp₀⟩
  · rintro ⟨hb, p₀, hp₀⟩
    obtain ⟨B, h⟩ := bernheimWhinston_exists_of_max hb hp₀
    exact ⟨B, p₀, h⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986): for any finite set of lobbies, any weight `α`,
and welfare functions continuous on a nonempty compact space of policies, a truthful equilibrium
exists. -/
theorem bernheimWhinston_compact [DecidableEq ι] [TopologicalSpace P] [CompactSpace P]
    [Nonempty P] {Jo : Finset ι} {Wl : ι → P → ℝ} {W : P → ℝ} (α : ℝ)
    (hWl : ∀ j ∈ Jo, Continuous (Wl j)) (hW : Continuous W) :
    bernheimWhinstonTruthfulEquilibrium Jo Wl W α := by
  have hcont : ∀ S ⊆ Jo, Continuous (bernheimWhinstonSurplus Wl W α S) := fun S hS =>
    (continuous_const.mul hW).add (continuous_finsetSum S fun j hj => hWl j (hS hj))
  refine bernheimWhinston_equilibrium_iff.2 ⟨fun S hS =>
    (isCompact_range (hcont S hS)).bddAbove, ?_⟩
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hcont Jo Subset.rfl).continuousOn
  exact ⟨p₀, fun q => hp₀ (Set.mem_univ q)⟩

/-- Feenstra, p. 307 (Bernheim and Whinston 1986), for policies restricted to a nonempty compact set
`K` on which the welfare functions are continuous. -/
theorem bernheimWhinston_compactOn [DecidableEq ι] [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) (hne : K.Nonempty) {Jo : Finset ι} {Wl : ι → P → ℝ} {W : P → ℝ} (α : ℝ)
    (hWl : ∀ j ∈ Jo, ContinuousOn (Wl j) K) (hW : ContinuousOn W K) :
    bernheimWhinstonTruthfulEquilibrium Jo (fun j (q : K) => Wl j q) (fun q : K => W q) α :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hne.to_subtype
  bernheimWhinston_compact α (fun j hj => (hWl j hj).domRestrict) hW.domRestrict

/-- Feenstra, p. 307 (Bernheim and Whinston 1986): with finitely many policies (at least one), a
truthful equilibrium exists for any finite set of lobbies and any welfare functions. -/
theorem bernheimWhinston_finite [DecidableEq ι] [Finite P] [Nonempty P] (Jo : Finset ι)
    (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) : bernheimWhinstonTruthfulEquilibrium Jo Wl W α :=
  bernheimWhinston_equilibrium_iff.2 ⟨fun _ _ => (Set.finite_range _).bddAbove,
    Finite.exists_max _⟩

/-- Feenstra, p. 307: a lobby can do no better than with a truthful schedule. Take any schedules `R`
of the other lobbies, with `K = Σ_{i ≠ j} R_i + α W` bounded above, and let `p₀` maximise
`W_j + K`. The truthful schedule of `j` with `B_j = W_j(p₀) + K(p₀) − sup K` makes `p₀` a best
choice of the government and leaves `j` with `B_j`; no nonnegative schedule `R'` leaves `j` with
more, whatever best choice `p'` the government makes. -/
theorem bernheimWhinston_truthful_bestResponse [DecidableEq ι] {Jo : Finset ι} {j : ι}
    (hj : j ∈ Jo) (Wl : ι → P → ℝ) (W : P → ℝ) (α : ℝ) (R : ι → P → ℝ) {p₀ : P}
    (hb : BddAbove (Set.range (grossmanHelpmanObjective (Jo.erase j) W α R)))
    (hp₀ : ∀ q, Wl j q + grossmanHelpmanObjective (Jo.erase j) W α R q ≤
      Wl j p₀ + grossmanHelpmanObjective (Jo.erase j) W α R p₀)
    {B : ι → ℝ} (hB : B j = Wl j p₀ + grossmanHelpmanObjective (Jo.erase j) W α R p₀ -
      ⨆ q, grossmanHelpmanObjective (Jo.erase j) W α R q) :
    grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α
        (Function.update R j (grossmanHelpmanTruthful Wl B j))) p₀ ∧
      Wl j p₀ - grossmanHelpmanTruthful Wl B j p₀ = B j ∧
      ∀ R' : P → ℝ, (∀ q, 0 ≤ R' q) → ∀ p',
        grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α (Function.update R j R')) p' →
          Wl j p' - R' p' ≤ B j := by
  have : Nonempty P := ⟨p₀⟩
  have hsup : ∀ q, grossmanHelpmanObjective (Jo.erase j) W α R q ≤
    ⨆ q, grossmanHelpmanObjective (Jo.erase j) W α R q := le_ciSup hb
  refine ⟨fun q => ?_, ?_, fun R' hR' p' hbest => ?_⟩
  · rw [bernheimWhinston_objective_update hj, bernheimWhinston_objective_update hj]
    have h1 : Wl j p₀ - B j ≤ grossmanHelpmanTruthful Wl B j p₀ := le_max_right _ _
    have h2 : grossmanHelpmanTruthful Wl B j q ≤
        Wl j p₀ - B j + grossmanHelpmanObjective (Jo.erase j) W α R p₀ -
          grossmanHelpmanObjective (Jo.erase j) W α R q :=
      max_le (by linarith [hsup q]) (by linarith [hp₀ q])
    linarith
  · rw [grossmanHelpman_footnote_3]
    exact min_eq_right (by linarith [hsup p₀])
  · have h1 : ⨆ q, grossmanHelpmanObjective (Jo.erase j) W α R q ≤
        R' p' + grossmanHelpmanObjective (Jo.erase j) W α R p' := ciSup_le fun q => by
      have h := hbest q
      rw [bernheimWhinston_objective_update hj, bernheimWhinston_objective_update hj] at h
      linarith [hR' q]
    linarith [hp₀ p']

/-- The Bernheim–Whinston result needs partial surpluses to be bounded above: over policies `q ∈ ℝ`
with two lobbies `W_0 = q`, `W_1 = −q` and `W = 0`, every policy maximises the joint surplus
(which is zero), but there is no truthful equilibrium. -/
theorem bernheimWhinston_unbounded_false :
    (∀ p₀ q : ℝ, bernheimWhinstonSurplus ![fun q => q, fun q => -q] (fun _ => 0) 1 univ q ≤
      bernheimWhinstonSurplus ![fun q => q, fun q => -q] (fun _ => 0) 1 univ p₀) ∧
    ¬ bernheimWhinstonTruthfulEquilibrium (univ : Finset (Fin 2))
      ![fun q : ℝ => q, fun q => -q] (fun _ => 0) 1 := by
  refine ⟨fun p₀ q => by simp [bernheimWhinstonSurplus], fun h => ?_⟩
  obtain ⟨M, hM⟩ := (bernheimWhinston_equilibrium_iff.1 h).1 {0} (subset_univ _)
  have := hM ⟨M + 1, rfl⟩
  simp [bernheimWhinstonSurplus] at this
  linarith

/-- The region `B_j ≤ W_j(p₀)` matters. Two lobbies each gain `1` from policy `0`, and policy `1` is
worth `3/2` to the government. With `B_j = 5` no lobby contributes, `p₀ = 1` is chosen, and neither
lobby alone would pay `3/2` to change it. This is an equilibrium with schedules of the form (9.12),
but policy `0` has the larger joint surplus, `2 > 3/2`. -/
theorem bernheimWhinston_region_needed :
    grossmanHelpmanEquilibrium (univ : Finset (Fin 2)) (fun _ => ![1, 0]) ![0, 3 / 2] 1
        (grossmanHelpmanTruthful (fun _ => ![1, 0]) fun _ => 5) (1 : Fin 2) ∧
      bernheimWhinstonSurplus (fun _ : Fin 2 => ![1, 0]) ![0, 3 / 2] 1 univ (1 : Fin 2) <
        bernheimWhinstonSurplus (fun _ : Fin 2 => ![1, 0]) ![0, 3 / 2] 1 univ (0 : Fin 2) := by
  have hT : ∀ i q : Fin 2,
      grossmanHelpmanTruthful (fun _ : Fin 2 => (![1, 0] : Fin 2 → ℝ)) (fun _ => 5) i q = 0 := by
    intro i q
    fin_cases q <;> norm_num [grossmanHelpmanTruthful]
  refine ⟨⟨fun j _ q => (hT j q).ge, fun q => ?_, fun j hj R' hR' p' hbest => ?_⟩, ?_⟩
  · fin_cases q <;> norm_num [grossmanHelpmanObjective, hT]
  · have h := hbest 1
    rw [bernheimWhinston_objective_update hj, bernheimWhinston_objective_update hj] at h
    simp only [grossmanHelpmanObjective, hT, sum_const_zero] at h
    have h1 := hR' 1
    rw [hT]
    fin_cases p'
    · norm_num at h ⊢
      linarith
    · simpa using h1
  · norm_num [bernheimWhinstonSurplus, Fin.sum_univ_two]

/-- Two lobbies with opposed interests over two policies: lobby `0` gains `a ≥ b` from policy `0`,
lobby `1` gains `b ≥ 0` from policy `1`, and the government is indifferent. Policy `0` and truthful
schedules with constants `B` form an equilibrium (with `B_j ≤ W_j(p₀)`) exactly when `B_0 = a − b`
and `B_1 = 0`: as in a second-price auction, lobby `0` pays `b` and lobby `1` pays nothing. -/
theorem bernheimWhinston_twoLobby_iff {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) {B : Fin 2 → ℝ} :
    (grossmanHelpmanEquilibrium univ ![![a, 0], ![0, b]] (fun _ => 0) 1
        (grossmanHelpmanTruthful ![![a, 0], ![0, b]] B) (0 : Fin 2) ∧
      ∀ j ∈ univ, B j ≤ (![![a, 0], ![0, b]] : Fin 2 → Fin 2 → ℝ) j 0) ↔
    B 0 = a - b ∧ B 1 = 0 := by
  have hv : ∀ S : Finset (Fin 2), ∀ p₀ : Fin 2, (∀ q,
      bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 S q ≤
        bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 S p₀) →
      bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 S =
        bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 S p₀ :=
    fun _ _ h => bernheimWhinston_value_eq h
  have ha : 0 ≤ a := hb.trans hab
  have hall : ∀ q : Fin 2, bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 univ q ≤
      bernheimWhinstonSurplus ![![a, 0], ![0, b]] (fun _ => 0) 1 univ 0 := fun q => by
    fin_cases q <;> simp [bernheimWhinstonSurplus, hab]
  have v01 : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 univ = a := by
    rw [hv _ 0 hall]
    simp [bernheimWhinstonSurplus]
  have v0 : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 {0} = a := by
    rw [hv _ 0 fun q => by fin_cases q <;> simp [bernheimWhinstonSurplus, ha]]
    simp [bernheimWhinstonSurplus]
  have v1 : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 {1} = b := by
    rw [hv _ 1 fun q => by fin_cases q <;> simp [bernheimWhinstonSurplus, hb]]
    simp [bernheimWhinstonSurplus]
  have v : bernheimWhinstonValue ![![a, 0], ![0, b]] (fun _ : Fin 2 => 0) 1 ∅ = 0 := by
    rw [hv _ 0 fun q => by simp [bernheimWhinstonSurplus]]
    simp [bernheimWhinstonSurplus]
  have d0 : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have d1 : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
  rw [bernheimWhinston_truthful_iff]
  constructor
  · rintro ⟨-, -, hB, ht⟩
    have h0 := hB {0} (subset_univ _)
    have h1 := hB {1} (subset_univ _)
    rw [d0, sum_singleton, v01, v1] at h0
    rw [d1, sum_singleton, v01, v0] at h1
    have key : ∀ j, (∑ i ∈ {j}, B i = bernheimWhinstonValue ![![a, 0], ![0, b]]
          (fun _ : Fin 2 => 0) 1 univ - bernheimWhinstonValue ![![a, 0], ![0, b]]
          (fun _ : Fin 2 => 0) 1 (univ \ {j})) ∨ B 0 + B 1 = a := by
      intro j
      obtain ⟨S, -, hjS, hS⟩ := ht j (mem_univ j)
      have hSc : S = {j} ∨ S = univ := by
        clear hS
        revert j S
        decide
      rcases hSc with rfl | rfl
      · exact Or.inl hS
      · right
        rw [sdiff_self, v01, Fin.sum_univ_two] at hS
        simpa [v] using hS
    have k0 := key 0
    have k1 := key 1
    rw [d0, sum_singleton, v01, v1] at k0
    rw [d1, sum_singleton, v01, v0] at k1
    constructor
    · rcases k0 with h | h <;> linarith
    · rcases k1 with h | h <;> linarith
  · rintro ⟨hB0, hB1⟩
    refine ⟨fun _ _ => (Set.finite_range _).bddAbove, hall, fun S _ => ?_, fun j _ => ?_⟩
    · have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by
        revert S
        decide
      rcases hS with rfl | rfl | rfl | rfl
      · simp
      · rw [d0, sum_singleton, v01, v1, hB0]
      · rw [d1, sum_singleton, v01, v0, hB1, sub_self]
      · rw [sdiff_self, Fin.sum_univ_two, v01, hB0, hB1]
        simp only [bot_eq_empty, v]
        linarith
    · fin_cases j
      · exact ⟨{0}, subset_univ _, by simp, by
          rw [d0, sum_singleton, v01, v1, hB0]⟩
      · exact ⟨{1}, subset_univ _, by simp, by
          rw [d1, sum_singleton, v01, v0, hB1, sub_self]⟩

/-- A concrete instance with two lobbies in conflict: lobby `0` gains `3` from policy `0` and lobby
`1` gains `2` from policy `1`. Truthful schedules with `B = (1, 0)` support policy `0`; lobby `0`
contributes `2`, just enough to outbid lobby `1`, which contributes nothing. -/
theorem bernheimWhinston_twoLobby_instance :
    grossmanHelpmanEquilibrium univ ![![3, 0], ![0, 2]] (fun _ => 0) 1
        (grossmanHelpmanTruthful ![![3, 0], ![0, 2]] ![1, 0]) (0 : Fin 2) ∧
      grossmanHelpmanTruthful (![![3, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) ![1, 0] 0 0 = 2 ∧
      grossmanHelpmanTruthful (![![3, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) ![1, 0] 1 0 = 0 := by
  refine ⟨((bernheimWhinston_twoLobby_iff (a := 3) (b := 2) (by norm_num) (by norm_num)).2
    ⟨by norm_num, by norm_num⟩).1, ?_, ?_⟩ <;> norm_num [grossmanHelpmanTruthful]

end Feenstra.PoliticalEconomy
