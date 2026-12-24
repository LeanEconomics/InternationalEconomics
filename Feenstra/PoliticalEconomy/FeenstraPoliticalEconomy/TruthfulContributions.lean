/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Truthful contribution schedules (Feenstra, Chapter 9, pp. 306–307)

The lobbying game behind Grossman and Helpman's (1994) "protection for sale", stated over an
abstract set `P` of policies (price vectors). Lobbies `j ∈ J_o` offer contribution schedules
`R_j : P → ℝ≥0`; the government picks a policy maximising `Σ_j R_j + α W` (9.11).

* `grossmanHelpmanObjective` is (9.11) and `grossmanHelpmanTruthful` the truthful schedule (9.12)
  `R_j = max{0, W_j − B_j}`;
* `grossmanHelpmanEquilibrium` is a menu-auction equilibrium: the government's choice is a best
  response to the schedules, and no lobby gains by switching to any other nonnegative schedule,
  whatever best response the government then picks;
* `bernheimWhinstonTruthfulEquilibrium` is the Bernheim–Whinston (1986) result the book accepts
  (p. 307): a truthful equilibrium exists, with contributions in the region `W_j ≥ B_j`. Following
  the programme's decision 6 it is a hypothesis, not proved in general. It is proved for a single
  lobby (`bernheimWhinston_singleLobby`) and has a concrete instance
  (`bernheimWhinston_instance`);
* with truthful schedules and `W_j ≥ B_j` at the equilibrium, (9.11) equals
  `Σ_{J_o} (W_j − B_j) + α W` there (`grossmanHelpman_objective_truthful_eq`), and the equilibrium
  policy maximises that function over all policies (`grossmanHelpman_truthful_maximizes`), which
  is the substitution leading to (9.11′); footnote 3's net welfare `W_j − R_j = min{W_j, B_j}`
  is `grossmanHelpman_footnote_3`.
-/

namespace Feenstra.PoliticalEconomy

open Finset

variable {ι P : Type*}

/-- The government's choice `p` is a best response: it maximises the objective `G`. -/
def grossmanHelpmanGovBest (G : P → ℝ) (p : P) : Prop := ∀ q, G q ≤ G p

/-- Feenstra, (9.11), p. 306: the government objective `Σ_{j ∈ J_o} R_j(p) + α W(p)`. -/
def grossmanHelpmanObjective (Jo : Finset ι) (W : P → ℝ) (α : ℝ) (R : ι → P → ℝ) (q : P) : ℝ :=
  ∑ j ∈ Jo, R j q + α * W q

/-- Feenstra, (9.12), p. 307: the truthful contribution schedule `R_j(p) = max{0, W_j(p) − B_j}`. -/
noncomputable def grossmanHelpmanTruthful (Wl : ι → P → ℝ) (B : ι → ℝ) (j : ι) (q : P) : ℝ :=
  max 0 (Wl j q - B j)

/-- Feenstra, p. 307: a (menu-auction) equilibrium of the lobbying game with schedules `R` and
policy `p₀`: schedules are nonnegative, `p₀` maximises (9.11), and no lobby `j` can do better with
another nonnegative schedule `R'`, for any policy `p'` that is then a government best response. -/
def grossmanHelpmanEquilibrium [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (R : ι → P → ℝ) (p₀ : P) : Prop :=
  (∀ j ∈ Jo, ∀ q, 0 ≤ R j q) ∧ grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α R) p₀ ∧
    ∀ j ∈ Jo, ∀ R' : P → ℝ, (∀ q, 0 ≤ R' q) → ∀ p',
      grossmanHelpmanGovBest (grossmanHelpmanObjective Jo W α (Function.update R j R')) p' →
        Wl j p' - R' p' ≤ Wl j p₀ - R j p₀

/-- Feenstra, p. 307 (Bernheim and Whinston 1986, accepted by the book): there are constants
`B_j` and a policy `p₀` forming an equilibrium with the truthful schedules (9.12), with
contributions in the region `W_j(p₀) ≥ B_j`. A hypothesis (programme decision 6). -/
def bernheimWhinstonTruthfulEquilibrium [DecidableEq ι] (Jo : Finset ι) (Wl : ι → P → ℝ)
    (W : P → ℝ) (α : ℝ) : Prop :=
  ∃ B : ι → ℝ, ∃ p₀ : P,
    grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀ ∧
      ∀ j ∈ Jo, B j ≤ Wl j p₀

/-- Truthful schedules are nonnegative. -/
theorem grossmanHelpmanTruthful_nonneg (Wl : ι → P → ℝ) (B : ι → ℝ) (j : ι) (q : P) :
    0 ≤ grossmanHelpmanTruthful Wl B j q := le_max_left _ _

/-- Feenstra, footnote 3, p. 307: with a truthful schedule, the lobby's welfare net of its
contribution is `W_j − R_j = min{W_j, B_j}`, so `B_j` bounds net welfare. -/
theorem grossmanHelpman_footnote_3 (Wl : ι → P → ℝ) (B : ι → ℝ) (j : ι) (q : P) :
    Wl j q - grossmanHelpmanTruthful Wl B j q = min (Wl j q) (B j) := by
  simp only [grossmanHelpmanTruthful]
  rcases le_total (Wl j q - B j) 0 with h | h
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring

/-- Feenstra, p. 307, toward (9.11′): where every organised lobby has `W_j ≥ B_j`, the objective
(9.11) with truthful schedules is `Σ_{J_o} (W_j − B_j) + α W`. -/
theorem grossmanHelpman_objective_truthful_eq (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) {q : P} (hB : ∀ j ∈ Jo, B j ≤ Wl j q) :
    grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q =
      ∑ j ∈ Jo, (Wl j q - B j) + α * W q := by
  simp only [grossmanHelpmanObjective, grossmanHelpmanTruthful]
  congr 1
  exact sum_congr rfl fun j hj => max_eq_right (by linarith [hB j hj])

/-- With truthful schedules, (9.11) is never below `Σ_{J_o} (W_j − B_j) + α W`. -/
theorem grossmanHelpman_objective_truthful_ge (Jo : Finset ι) (Wl : ι → P → ℝ) (W : P → ℝ)
    (α : ℝ) (B : ι → ℝ) (q : P) :
    ∑ j ∈ Jo, (Wl j q - B j) + α * W q ≤
      grossmanHelpmanObjective Jo W α (grossmanHelpmanTruthful Wl B) q := by
  simp only [grossmanHelpmanObjective, grossmanHelpmanTruthful]
  have := sum_le_sum fun j (_ : j ∈ Jo) => le_max_right (0 : ℝ) (Wl j q - B j)
  linarith

/-- Feenstra, p. 307: in a truthful equilibrium with `W_j(p₀) ≥ B_j`, the equilibrium policy
maximises `Σ_{J_o} (W_j − B_j) + α W` over all policies; this is the objective (9.11′). -/
theorem grossmanHelpman_truthful_maximizes [DecidableEq ι] {Jo : Finset ι} {Wl : ι → P → ℝ}
    {W : P → ℝ} {α : ℝ} {B : ι → ℝ} {p₀ : P}
    (heq : grossmanHelpmanEquilibrium Jo Wl W α (grossmanHelpmanTruthful Wl B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ Wl j p₀) (q : P) :
    ∑ j ∈ Jo, (Wl j q - B j) + α * W q ≤ ∑ j ∈ Jo, (Wl j p₀ - B j) + α * W p₀ := by
  rw [← grossmanHelpman_objective_truthful_eq Jo Wl W α B hB]
  exact (grossmanHelpman_objective_truthful_ge Jo Wl W α B q).trans (heq.2.1 q)

/-- Feenstra, p. 307: the Bernheim–Whinston result for a single lobby `j`. Let `p₀` maximise
`W_j + α W` and `p_f` maximise `W`, with `α ≥ 0`. The truthful schedule with
`B_j = W_j(p₀) + α W(p₀) − α W(p_f)` and the policy `p₀` form an equilibrium, with
`W_j(p₀) ≥ B_j`: the lobby pays exactly the government's loss `α (W(p_f) − W(p₀))`, and no other
schedule leaves it more than `B_j`. -/
theorem bernheimWhinston_singleLobby [DecidableEq ι] (j : ι) {Wl : ι → P → ℝ} {W : P → ℝ}
    {α : ℝ} (hα : 0 ≤ α) {p₀ pf : P} (hp₀ : ∀ q, Wl j q + α * W q ≤ Wl j p₀ + α * W p₀)
    (hpf : ∀ q, W q ≤ W pf) :
    grossmanHelpmanEquilibrium {j} Wl W α
        (grossmanHelpmanTruthful Wl fun _ => Wl j p₀ + α * W p₀ - α * W pf) p₀ ∧
      ∀ i ∈ ({j} : Finset ι), Wl j p₀ + α * W p₀ - α * W pf ≤ Wl i p₀ := by
  have hloss : 0 ≤ α * W pf - α * W p₀ := by nlinarith [hpf p₀]
  have hR₀ : grossmanHelpmanTruthful Wl (fun _ => Wl j p₀ + α * W p₀ - α * W pf) j p₀ =
      α * W pf - α * W p₀ := by
    simp only [grossmanHelpmanTruthful]
    rw [max_eq_right (by linarith)]
    ring
  refine ⟨⟨fun i _ q => grossmanHelpmanTruthful_nonneg _ _ i q, fun q => ?_, ?_⟩, ?_⟩
  · simp only [grossmanHelpmanObjective, sum_singleton]
    rw [hR₀]
    simp only [grossmanHelpmanTruthful]
    rcases le_total (Wl j q - (Wl j p₀ + α * W p₀ - α * W pf)) 0 with h | h
    · rw [max_eq_left h]
      nlinarith [hpf q]
    · rw [max_eq_right h]
      linarith [hp₀ q]
  · intro i hi R' hR' p' hbest
    rw [mem_singleton] at hi
    subst hi
    have hb := hbest pf
    simp only [grossmanHelpmanObjective, sum_singleton, Function.update_self] at hb
    rw [hR₀]
    linarith [hp₀ p', hR' pf]
  · intro i hi
    rw [mem_singleton] at hi
    subst hi
    linarith

/-- Non-vacuity of the Bernheim–Whinston hypothesis: one lobby with welfare `−(q − 1)²`, social
welfare `−q²` and `α = 1` over policies `q ∈ ℝ`. Here `p₀ = 1/2` maximises `W_j + W` and `p_f = 0`
maximises `W`. -/
theorem bernheimWhinston_instance :
    bernheimWhinstonTruthfulEquilibrium ({0} : Finset (Fin 1)) (fun _ q => -(q - 1) ^ 2)
      (fun q : ℝ => -q ^ 2) 1 :=
  ⟨_, _, bernheimWhinston_singleLobby (Wl := fun _ q => -(q - 1) ^ 2) (W := fun q : ℝ => -q ^ 2)
    0 zero_le_one (p₀ := 1 / 2) (pf := 0)
    (fun q => by nlinarith [sq_nonneg (q - 1 / 2)]) (fun q => by nlinarith [sq_nonneg q])⟩

end Feenstra.PoliticalEconomy
