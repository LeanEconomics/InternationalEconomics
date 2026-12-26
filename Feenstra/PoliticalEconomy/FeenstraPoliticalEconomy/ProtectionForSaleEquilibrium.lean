/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.BernheimWhinston
import FeenstraPoliticalEconomy.ProtectionForSale

/-!
# Protection for sale without the Bernheim–Whinston hypothesis (Feenstra, Chapter 9, pp. 306–308)

`grossmanHelpman_equation_9_15` takes a truthful equilibrium as given. Here its existence is proved
from the results of `BernheimWhinston`.

* Over all price vectors `p ∈ ℝ^N`: `protectionForSale_equilibrium_iff` says that a truthful
  equilibrium exists exactly when every partial objective `Σ_S W_j + α W`, `S ⊆ J_o`, is bounded
  above and (9.11′) attains its maximum; `grossmanHelpman_equation_9_15_of_max` then gives truthful
  schedules supporting any maximiser `p₀` of (9.11′), and the tariff formula (9.15) there.
* Over a box of prices `a ≤ p ≤ b`: a truthful equilibrium exists whenever the primitives are
  continuous (`protectionForSale_box_exists`); the first-order condition and (9.15) hold in every
  industry whose equilibrium price is interior (`grossmanHelpman_box_foc`,
  `grossmanHelpman_box_equation_9_15`); if (9.14′) is positive at the lower and negative at the
  upper ends of the box, all equilibrium prices are interior, so an equilibrium satisfying (9.15) in
  every industry exists (`grossmanHelpman_equation_9_15_exists`).
* `grossmanHelpmanTwoLobbyEconomy` has two organised industries with opposed interests
  (`grossmanHelpmanTwoLobby_conflict`). Its only truthful equilibrium policy over `ℝ²` is
  `p = (6/5, 6/5)` (`grossmanHelpmanTwoLobby_policy_iff`), with `t/p = 1/6` as (9.15) says
  (`grossmanHelpmanTwoLobby_instance`); it also satisfies the hypotheses of the theorem for a box
  (`grossmanHelpmanTwoLobby_box_instance`).
-/

namespace Feenstra.PoliticalEconomy

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] (E : ProtectionForSaleEconomy ι)

/-- The joint surplus `α W + Σ_S W_j` is the objective (9.11′) with lobbies `S` and `B = 0`. -/
theorem protectionForSale_surplus_eq [DecidableEq ι] (S : Finset ι) (α : ℝ) (p : ι → ℝ) :
    bernheimWhinstonSurplus (protectionForSaleOwners E) (protectionForSaleWelfare E) α S p =
      grossmanHelpmanObjectivePrime E S α (fun _ => 0) p := by
  rw [← grossmanHelpman_objectivePrime_eq]
  simp only [bernheimWhinstonSurplus, sub_zero]
  ring

/-- Feenstra, p. 307, over all price vectors: the protection-for-sale game has a truthful
equilibrium if and only if, for every `S ⊆ J_o`, the objective (9.11′) with lobbies `S` is bounded
above, and (9.11′) with all lobbies `J_o` attains its maximum. -/
theorem protectionForSale_equilibrium_iff [DecidableEq ι] {Jo : Finset ι} {α : ℝ} :
    bernheimWhinstonTruthfulEquilibrium Jo (protectionForSaleOwners E)
        (protectionForSaleWelfare E) α ↔
      (∀ S ⊆ Jo, BddAbove (Set.range (grossmanHelpmanObjectivePrime E S α fun _ => 0))) ∧
        ∃ p₀, ∀ q, grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) q ≤
          grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) p₀ := by
  have h : ∀ S, bernheimWhinstonSurplus (protectionForSaleOwners E)
      (protectionForSaleWelfare E) α S = grossmanHelpmanObjectivePrime E S α fun _ => 0 :=
    fun S => funext (protectionForSale_surplus_eq E S α)
  rw [bernheimWhinston_equilibrium_iff]
  simp only [h]

/-- Feenstra, (9.15), p. 308, without the Bernheim–Whinston hypothesis, over all price vectors: let
the objective (9.11′) be bounded above for every set `S ⊆ J_o` of lobbies and let `p₀` maximise it
for `J_o`. Then there are truthful schedules that form an equilibrium with `p₀`, in the region
`B_j ≤ W_j(p₀)`, and in every industry where demand and supply are differentiable at `p₀` the trade
policy satisfies (9.15). -/
theorem grossmanHelpman_equation_9_15_of_max [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {p₀ : ι → ℝ}
    (hb : ∀ S ⊆ Jo, BddAbove (Set.range (grossmanHelpmanObjectivePrime E S α fun _ => 0)))
    (hp₀ : ∀ q, grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) q ≤
      grossmanHelpmanObjectivePrime E Jo α (fun _ => 0) p₀)
    (hα : α + grossmanHelpmanLambda E Jo ≠ 0) :
    ∃ B : ι → ℝ,
      grossmanHelpmanEquilibrium Jo (protectionForSaleOwners E) (protectionForSaleWelfare E) α
        (grossmanHelpmanTruthful (protectionForSaleOwners E) B) p₀ ∧
      (∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) ∧
      ∀ (j : ι) (d' y' : ℝ), HasDerivAt (E.d j) d' (p₀ j) →
        HasDerivAt (E.u j) (p₀ j) (E.d j (p₀ j)) → HasDerivAt (E.y j) y' (p₀ j) →
        HasDerivAt (E.profit j) (E.y j (p₀ j)) (p₀ j) →
        protectionForSaleImports E j (p₀ j) ≠ 0 → d' * E.L - y' ≠ 0 → p₀ j ≠ 0 →
        (p₀ j - E.pstar j) / p₀ j =
          -((grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) /
            (α + grossmanHelpmanLambda E Jo)) *
            (E.y j (p₀ j) / protectionForSaleImports E j (p₀ j)) *
            ((d' * E.L - y') * p₀ j / protectionForSaleImports E j (p₀ j))⁻¹ := by
  have h : ∀ S, bernheimWhinstonSurplus (protectionForSaleOwners E)
      (protectionForSaleWelfare E) α S = grossmanHelpmanObjectivePrime E S α fun _ => 0 :=
    fun S => funext (protectionForSale_surplus_eq E S α)
  obtain ⟨B, heq, hB⟩ := bernheimWhinston_exists_of_max (Jo := Jo)
    (Wl := protectionForSaleOwners E) (W := protectionForSaleWelfare E) (α := α) (p₀ := p₀)
    (by simpa only [h] using hb) (by simpa only [h] using hp₀)
  exact ⟨B, heq, hB, fun j d' y' hd hu hy hπ hm hm' hp =>
    grossmanHelpman_equation_9_15 E hL heq hB j hd hu hy hπ hα hm hm' hp⟩

/-- Feenstra, p. 307, with prices restricted to a box `a ≤ p ≤ b`: if demand, supply, the returns to
specific factors and the utilities `u_i(d_i(·))` are continuous there, the protection-for-sale game
has a truthful equilibrium, for any set of lobbies and any `α`. -/
theorem protectionForSale_box_exists [DecidableEq ι] (Jo : Finset ι) (α : ℝ) {a b : ι → ℝ}
    (hab : a ≤ b) (hd : ∀ i, ContinuousOn (E.d i) (Set.Icc (a i) (b i)))
    (hud : ∀ i, ContinuousOn (fun x => E.u i (E.d i x)) (Set.Icc (a i) (b i)))
    (hy : ∀ i, ContinuousOn (E.y i) (Set.Icc (a i) (b i)))
    (hπ : ∀ i, ContinuousOn (E.profit i) (Set.Icc (a i) (b i))) :
    bernheimWhinstonTruthfulEquilibrium Jo
      (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α := by
  have hi : ∀ i, ContinuousOn (fun p : ι → ℝ => p i) (Set.Icc a b) :=
    fun i => (continuous_apply i).continuousOn
  have hm : ∀ i, Set.MapsTo (fun p : ι → ℝ => p i) (Set.Icc a b) (Set.Icc (a i) (b i)) :=
    fun i p hp => ⟨hp.1 i, hp.2 i⟩
  have hS : ContinuousOn (protectionForSaleSurplus E) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ =>
      ((hud i).comp (hi i) (hm i)).sub ((hi i).mul ((hd i).comp (hi i) (hm i)))
  have hT : ContinuousOn (protectionForSaleRevenue E) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ => ((hi i).sub continuousOn_const).mul
      ((((hd i).comp (hi i) (hm i)).mul continuousOn_const).sub ((hy i).comp (hi i) (hm i)))
  have hW : ∀ i, ContinuousOn (protectionForSaleOwners E i) (Set.Icc a b) := fun i =>
    (((hπ i).comp (hi i) (hm i)).add
      (continuousOn_const.mul (continuousOn_const.add hS))).add (continuousOn_const.mul hT)
  have hW0 : ContinuousOn (protectionForSaleWorkers E) (Set.Icc a b) :=
    (continuousOn_const.mul (continuousOn_const.add hS)).add (continuousOn_const.mul hT)
  exact bernheimWhinston_compactOn isCompact_Icc (Set.nonempty_Icc.2 hab) α (fun j _ => hW j)
    ((continuousOn_finsetSum _ fun i _ => hW i).add hW0)

/-- At the left end of an interval where `f` has its maximum, the derivative is nonpositive. -/
theorem protectionForSale_deriv_nonpos {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f f' a) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ f a) : f' ≤ 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono a fun x (hx : x ∈ Set.Ioi a) => ne_of_gt hx)
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax x ⟨hx.1.le, hx.2.le⟩])
    (by linarith [hx.1])

/-- At the right end of an interval where `f` has its maximum, the derivative is nonnegative. -/
theorem protectionForSale_deriv_nonneg {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f f' b) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ f b) : 0 ≤ f' := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono b fun x (hx : x ∈ Set.Iio b) => ne_of_lt hx)
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax x ⟨hx.1.le, hx.2.le⟩]) (by linarith [hx.2])

/-- In a truthful equilibrium of the game with prices in the box `a ≤ p ≤ b`, the price of each
good `j` maximises (9.11′) over `[a_j, b_j]`, the other prices given. -/
theorem grossmanHelpman_box_max [DecidableEq ι] {Jo : Finset ι} {α : ℝ} {a b : ι → ℝ}
    {B : ι → ℝ} {p₀ : Set.Icc a b}
    (heq : grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
      (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι) :
    ∀ x ∈ Set.Icc (a j) (b j),
      grossmanHelpmanObjectivePrime E Jo α B (Function.update (p₀ : ι → ℝ) j x) ≤
        grossmanHelpmanObjectivePrime E Jo α B
          (Function.update (p₀ : ι → ℝ) j ((p₀ : ι → ℝ) j)) := by
  intro x hx
  have hmem : Function.update (p₀ : ι → ℝ) j x ∈ Set.Icc a b := by
    constructor <;> intro i <;> by_cases hij : i = j
    · subst hij
      simpa using hx.1
    · simpa [Function.update_of_ne hij] using p₀.2.1 i
    · subst hij
      simpa using hx.2
    · simpa [Function.update_of_ne hij] using p₀.2.2 i
  rw [Function.update_eq_self, ← grossmanHelpman_objectivePrime_eq,
    ← grossmanHelpman_objectivePrime_eq]
  exact grossmanHelpman_truthful_maximizes heq hB ⟨_, hmem⟩

/-- Feenstra, (9.14′) = 0, p. 308, for prices in the box `a ≤ p ≤ b`: in every truthful equilibrium,
an industry `j` whose price is interior satisfies
`y_j (δ_j − λ_o) + (α + λ_o)(p_j − p_j*) m_j′ = 0`. -/
theorem grossmanHelpman_box_foc [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {a b : ι → ℝ} {B : ι → ℝ} {p₀ : Set.Icc a b}
    (heq : grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
      (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι)
    (hlow : a j < (p₀ : ι → ℝ) j) (hhigh : (p₀ : ι → ℝ) j < b j) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' ((p₀ : ι → ℝ) j))
    (hu : HasDerivAt (E.u j) ((p₀ : ι → ℝ) j) (E.d j ((p₀ : ι → ℝ) j)))
    (hy : HasDerivAt (E.y j) y' ((p₀ : ι → ℝ) j))
    (hπ : HasDerivAt (E.profit j) (E.y j ((p₀ : ι → ℝ) j)) ((p₀ : ι → ℝ) j)) :
    E.y j ((p₀ : ι → ℝ) j) * (grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) +
      (α + grossmanHelpmanLambda E Jo) * ((p₀ : ι → ℝ) j - E.pstar j) * (d' * E.L - y') = 0 := by
  have hmax := grossmanHelpman_box_max E heq hB j
  have hloc : IsLocalMax
      (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update (p₀ : ι → ℝ) j x))
      ((p₀ : ι → ℝ) j) := by
    filter_upwards [Icc_mem_nhds hlow hhigh] with x hx using hmax x hx
  exact hloc.hasDerivAt_eq_zero (equation_9_14_prime E hL Jo α B _ j hd hu hy hπ)

/-- Feenstra, (9.15), p. 308, for prices in the box `a ≤ p ≤ b`: in every truthful equilibrium, an
industry `j` whose price is interior satisfies (9.15). -/
theorem grossmanHelpman_box_equation_9_15 [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {a b : ι → ℝ} {B : ι → ℝ} {p₀ : Set.Icc a b}
    (heq : grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
      (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
      (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι)
    (hlow : a j < (p₀ : ι → ℝ) j) (hhigh : (p₀ : ι → ℝ) j < b j) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' ((p₀ : ι → ℝ) j))
    (hu : HasDerivAt (E.u j) ((p₀ : ι → ℝ) j) (E.d j ((p₀ : ι → ℝ) j)))
    (hy : HasDerivAt (E.y j) y' ((p₀ : ι → ℝ) j))
    (hπ : HasDerivAt (E.profit j) (E.y j ((p₀ : ι → ℝ) j)) ((p₀ : ι → ℝ) j))
    (hα : α + grossmanHelpmanLambda E Jo ≠ 0)
    (hm : protectionForSaleImports E j ((p₀ : ι → ℝ) j) ≠ 0)
    (hm' : d' * E.L - y' ≠ 0) (hp : (p₀ : ι → ℝ) j ≠ 0) :
    ((p₀ : ι → ℝ) j - E.pstar j) / (p₀ : ι → ℝ) j =
      -((grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) /
        (α + grossmanHelpmanLambda E Jo)) *
        (E.y j ((p₀ : ι → ℝ) j) / protectionForSaleImports E j ((p₀ : ι → ℝ) j)) *
        ((d' * E.L - y') * (p₀ : ι → ℝ) j /
          protectionForSaleImports E j ((p₀ : ι → ℝ) j))⁻¹ :=
  (equation_9_15 hα hm hm' hp).1
    (grossmanHelpman_box_foc E hL heq hB j hlow hhigh hd hu hy hπ)

/-- Feenstra, (9.15), p. 308, without the Bernheim–Whinston hypothesis. Let prices lie in the box
`0 < a ≤ p ≤ b`, let demand (`u_i′(d_i(p)) = p`), supply and returns (`π_i′ = y_i`) be
differentiable on it with `m_i′ < 0`, and let (9.14′) be positive at the lower end and negative at
the upper end in every industry. For any set of lobbies with `α + λ_o > 0` a truthful equilibrium
exists, in the region `B_j ≤ W_j(p₀)`; every equilibrium price is interior, the trade policy is
`t_i = −(δ_i − λ_o) y_i/((α + λ_o) m_i′)`, and (9.15) holds in every industry with trade. -/
theorem grossmanHelpman_equation_9_15_exists [DecidableEq ι] (hL : E.L ≠ 0) (Jo : Finset ι) {α : ℝ}
    (hα : 0 < α + grossmanHelpmanLambda E Jo) {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i < b i) {d' y' : ι → ℝ → ℝ}
    (hd : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.d i) (d' i x) x)
    (hu : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.u i) x (E.d i x))
    (hy : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.y i) (y' i x) x)
    (hπ : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), HasDerivAt (E.profit i) (E.y i x) x)
    (hm' : ∀ i, ∀ x ∈ Set.Icc (a i) (b i), d' i x * E.L - y' i x < 0)
    (hlow : ∀ i, 0 < E.y i (a i) * (grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) +
      (α + grossmanHelpmanLambda E Jo) * (a i - E.pstar i) * (d' i (a i) * E.L - y' i (a i)))
    (hhigh : ∀ i, E.y i (b i) * (grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) +
      (α + grossmanHelpmanLambda E Jo) * (b i - E.pstar i) *
        (d' i (b i) * E.L - y' i (b i)) < 0) :
    ∃ (B : ι → ℝ) (p₀ : Set.Icc a b),
      grossmanHelpmanEquilibrium Jo (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q)
        (fun q : Set.Icc a b => protectionForSaleWelfare E q) α
        (grossmanHelpmanTruthful (fun j (q : Set.Icc a b) => protectionForSaleOwners E j q) B)
        p₀ ∧
      (∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) ∧
      ∀ i, a i < (p₀ : ι → ℝ) i ∧ (p₀ : ι → ℝ) i < b i ∧
        (p₀ : ι → ℝ) i - E.pstar i =
          -(grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) * E.y i ((p₀ : ι → ℝ) i) /
            ((α + grossmanHelpmanLambda E Jo) *
              (d' i ((p₀ : ι → ℝ) i) * E.L - y' i ((p₀ : ι → ℝ) i))) ∧
        (protectionForSaleImports E i ((p₀ : ι → ℝ) i) ≠ 0 →
          ((p₀ : ι → ℝ) i - E.pstar i) / (p₀ : ι → ℝ) i =
            -((grossmanHelpmanDelta Jo i - grossmanHelpmanLambda E Jo) /
              (α + grossmanHelpmanLambda E Jo)) *
              (E.y i ((p₀ : ι → ℝ) i) / protectionForSaleImports E i ((p₀ : ι → ℝ) i)) *
              ((d' i ((p₀ : ι → ℝ) i) * E.L - y' i ((p₀ : ι → ℝ) i)) * (p₀ : ι → ℝ) i /
                protectionForSaleImports E i ((p₀ : ι → ℝ) i))⁻¹) := by
  obtain ⟨B, p₀, heq, hB⟩ := protectionForSale_box_exists E Jo α (fun i => (hab i).le)
    (fun i x hx => (hd i x hx).continuousAt.continuousWithinAt)
    (fun i x hx => ((hu i x hx).comp x (hd i x hx)).continuousAt.continuousWithinAt)
    (fun i x hx => (hy i x hx).continuousAt.continuousWithinAt)
    (fun i x hx => (hπ i x hx).continuousAt.continuousWithinAt)
  refine ⟨B, p₀, heq, hB, fun i => ?_⟩
  have hmem : (p₀ : ι → ℝ) i ∈ Set.Icc (a i) (b i) := ⟨p₀.2.1 i, p₀.2.2 i⟩
  have hmax := grossmanHelpman_box_max E heq hB i
  have hder := equation_9_14_prime E hL Jo α B (p₀ : ι → ℝ) i (hd i _ hmem) (hu i _ hmem)
    (hy i _ hmem) (hπ i _ hmem)
  have hl : a i < (p₀ : ι → ℝ) i := by
    refine lt_of_le_of_ne hmem.1 fun h => ?_
    rw [← h] at hder hmax
    exact absurd (protectionForSale_deriv_nonpos (hab i) hder hmax) (not_le.2 (hlow i))
  have hh : (p₀ : ι → ℝ) i < b i := by
    refine lt_of_le_of_ne hmem.2 fun h => ?_
    rw [h] at hder hmax
    exact absurd (protectionForSale_deriv_nonneg (hab i) hder hmax) (not_le.2 (hhigh i))
  have hfoc := grossmanHelpman_box_foc E hL heq hB i hl hh (hd i _ hmem) (hu i _ hmem)
    (hy i _ hmem) (hπ i _ hmem)
  exact ⟨hl, hh, (grossmanHelpman_tariff_eq hα.ne' (hm' i _ hmem).ne).1 hfoc, fun hm =>
    (equation_9_15 hα.ne' hm (hm' i _ hmem).ne ((ha i).trans hl).ne').1 hfoc⟩

/-- A protection-for-sale economy with two identical industries, both to be organised:
`u(c) = 4c − c²/2` (so `d(p) = 4 − p`), `π(p) = p²/2` (so `y(p) = p`), a quarter of the population
`L = 1` owning each specific factor, and world prices `p* = 1`. -/
noncomputable def grossmanHelpmanTwoLobbyEconomy : ProtectionForSaleEconomy (Fin 2) where
  u := fun _ c => 4 * c - c ^ 2 / 2
  d := fun _ x => 4 - x
  y := fun _ x => x
  profit := fun _ x => x ^ 2 / 2
  H := fun _ => 1 / 4
  L := 1
  pstar := fun _ => 1

/-- Total welfare in the two-lobby economy. -/
theorem grossmanHelpmanTwoLobby_welfare (q : Fin 2 → ℝ) :
    protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy q =
      q 0 ^ 2 / 2 + q 1 ^ 2 / 2 + 1 + ((4 - q 0) ^ 2 / 2 + (4 - q 1) ^ 2 / 2) +
        ((q 0 - 1) * (4 - 2 * q 0) + (q 1 - 1) * (4 - 2 * q 1)) := by
  simp only [protectionForSaleWelfare, protectionForSaleOwners, protectionForSaleWorkers,
    protectionForSaleSurplus, protectionForSaleRevenue, protectionForSaleImports,
    grossmanHelpmanTwoLobbyEconomy, Fin.sum_univ_two]
  ring

/-- The welfare of the owners in industry `j` of the two-lobby economy. -/
theorem grossmanHelpmanTwoLobby_owners (j : Fin 2) (q : Fin 2 → ℝ) :
    protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j q =
      q j ^ 2 / 2 + 1 / 4 * (1 + ((4 - q 0) ^ 2 / 2 + (4 - q 1) ^ 2 / 2)) +
        1 / 4 * ((q 0 - 1) * (4 - 2 * q 0) + (q 1 - 1) * (4 - 2 * q 1)) := by
  simp only [protectionForSaleOwners, protectionForSaleSurplus, protectionForSaleRevenue,
    protectionForSaleImports, grossmanHelpmanTwoLobbyEconomy, Fin.sum_univ_two]
  ring

/-- The two lobbies have opposed interests: from the world price up, a higher price for good `j`
raises the welfare of the owners in industry `j` and lowers that of the owners in the other. -/
theorem grossmanHelpmanTwoLobby_conflict {i j : Fin 2} (hij : i ≠ j) (q : Fin 2 → ℝ) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx' : x < x') :
    protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j (Function.update q j x) <
        protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j (Function.update q j x') ∧
      protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy i (Function.update q j x') <
        protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy i (Function.update q j x) := by
  simp only [grossmanHelpmanTwoLobby_owners]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> constructor <;> nlinarith

/-- In the two-lobby economy with `α = 1`, every partial surplus `W + Σ_S W_j` is bounded above
over `ℝ²`. -/
theorem grossmanHelpmanTwoLobby_bddAbove (S : Finset (Fin 2)) :
    BddAbove (Set.range (bernheimWhinstonSurplus
      (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
      (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1 S)) := by
  have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by
    revert S
    decide
  refine ⟨100, ?_⟩
  rintro _ ⟨q, rfl⟩
  rcases hS with rfl | rfl | rfl | rfl <;>
    simp only [bernheimWhinstonSurplus, sum_empty, sum_singleton, Fin.sum_univ_two,
      grossmanHelpmanTwoLobby_welfare, grossmanHelpmanTwoLobby_owners] <;>
    nlinarith [sq_nonneg (q 0 - 1), sq_nonneg (q 1 - 1), sq_nonneg (q 0 - 2),
      sq_nonneg (q 1 - 2)]

/-- In the two-lobby economy with `α = 1`, the joint surplus falls short of its value at
`p = (6/5, 6/5)` by `(5/4) Σ_i (p_i − 6/5)²`. -/
theorem grossmanHelpmanTwoLobby_surplus (q : Fin 2 → ℝ) :
    bernheimWhinstonSurplus (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1 univ q =
      bernheimWhinstonSurplus (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1 univ (fun _ => 6 / 5) -
        5 / 4 * ((q 0 - 6 / 5) ^ 2 + (q 1 - 6 / 5) ^ 2) := by
  simp only [bernheimWhinstonSurplus, Fin.sum_univ_two, grossmanHelpmanTwoLobby_welfare,
    grossmanHelpmanTwoLobby_owners]
  ring

/-- In the two-lobby economy with both industries organised and `α = 1`, over all prices in `ℝ²`,
a truthful equilibrium (in the region `B_j ≤ W_j(p₀)`) exists at `p₀` exactly when
`p₀ = (6/5, 6/5)`. -/
theorem grossmanHelpmanTwoLobby_policy_iff {p₀ : Fin 2 → ℝ} :
    (∃ B : Fin 2 → ℝ,
      grossmanHelpmanEquilibrium univ (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1
        (grossmanHelpmanTruthful (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy) B) p₀ ∧
      ∀ j ∈ univ, B j ≤ protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j p₀) ↔
    p₀ = fun _ => 6 / 5 := by
  rw [bernheimWhinston_policy_iff fun S _ => grossmanHelpmanTwoLobby_bddAbove S]
  constructor
  · intro h
    have h1 := h fun _ => 6 / 5
    rw [grossmanHelpmanTwoLobby_surplus p₀] at h1
    have h0 : p₀ 0 - 6 / 5 = 0 := by nlinarith [sq_nonneg (p₀ 0 - 6 / 5), sq_nonneg (p₀ 1 - 6 / 5)]
    have h2 : p₀ 1 - 6 / 5 = 0 := by nlinarith [sq_nonneg (p₀ 0 - 6 / 5), sq_nonneg (p₀ 1 - 6 / 5)]
    funext i
    fin_cases i
    · exact sub_eq_zero.1 h0
    · exact sub_eq_zero.1 h2
  · rintro rfl q
    rw [grossmanHelpmanTwoLobby_surplus q]
    nlinarith [sq_nonneg (q 0 - 6 / 5), sq_nonneg (q 1 - 6 / 5)]

/-- The derivatives of the primitives of the two-lobby economy: `d′ = −1`, `u′(d(p)) = p`, `y′ = 1`,
`π′ = y`. -/
theorem grossmanHelpmanTwoLobby_hasDerivAt (i : Fin 2) (x : ℝ) :
    HasDerivAt (grossmanHelpmanTwoLobbyEconomy.d i) (-1) x ∧
      HasDerivAt (grossmanHelpmanTwoLobbyEconomy.u i) x (grossmanHelpmanTwoLobbyEconomy.d i x) ∧
      HasDerivAt (grossmanHelpmanTwoLobbyEconomy.y i) 1 x ∧
      HasDerivAt (grossmanHelpmanTwoLobbyEconomy.profit i)
        (grossmanHelpmanTwoLobbyEconomy.y i x) x := by
  simp only [grossmanHelpmanTwoLobbyEconomy]
  refine ⟨(hasDerivAt_id' x).const_sub 4, ?_, hasDerivAt_id' x, ?_⟩
  · have h := ((hasDerivAt_id' (4 - x)).const_mul 4).sub ((hasDerivAt_pow 2 (4 - x)).div_const 2)
    exact h.congr_deriv (by norm_num)
  · have h := (hasDerivAt_pow 2 x).div_const 2
    exact h.congr_deriv (by norm_num)

/-- With both industries organised, `λ_o = 1/2` in the two-lobby economy. -/
theorem grossmanHelpmanTwoLobby_lambda :
    grossmanHelpmanLambda grossmanHelpmanTwoLobbyEconomy univ = 1 / 2 := by
  norm_num [grossmanHelpmanLambda, grossmanHelpmanTwoLobbyEconomy]

/-- Feenstra, (9.15), p. 308, with two lobbies in conflict and no hypothesis: in the two-lobby
economy with `α = 1`, over all prices in `ℝ²`, truthful schedules exist that form an equilibrium at
`p = (6/5, 6/5)`, and in both industries the tariff is as (9.15) says, `t/p = 1/6`. -/
theorem grossmanHelpmanTwoLobby_instance :
    ∃ B : Fin 2 → ℝ,
      grossmanHelpmanEquilibrium univ (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy)
        (protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy) 1
        (grossmanHelpmanTruthful (protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy) B)
        (fun _ => 6 / 5) ∧
      ∀ j : Fin 2,
        (6 / 5 - grossmanHelpmanTwoLobbyEconomy.pstar j) / (6 / 5) =
          -((grossmanHelpmanDelta univ j -
              grossmanHelpmanLambda grossmanHelpmanTwoLobbyEconomy univ) /
            (1 + grossmanHelpmanLambda grossmanHelpmanTwoLobbyEconomy univ)) *
            (grossmanHelpmanTwoLobbyEconomy.y j (6 / 5) /
              protectionForSaleImports grossmanHelpmanTwoLobbyEconomy j (6 / 5)) *
            ((-1 * grossmanHelpmanTwoLobbyEconomy.L - 1) * (6 / 5) /
              protectionForSaleImports grossmanHelpmanTwoLobbyEconomy j (6 / 5))⁻¹ ∧
        (6 / 5 - grossmanHelpmanTwoLobbyEconomy.pstar j) / (6 / 5) = (1 / 6 : ℝ) := by
  obtain ⟨B, heq, hB⟩ := grossmanHelpmanTwoLobby_policy_iff.2 rfl
  refine ⟨B, heq, fun j => ⟨?_, by norm_num [grossmanHelpmanTwoLobbyEconomy]⟩⟩
  obtain ⟨hd, hu, hy, hπ⟩ := grossmanHelpmanTwoLobby_hasDerivAt j (6 / 5)
  exact grossmanHelpman_equation_9_15 grossmanHelpmanTwoLobbyEconomy
    (by norm_num [grossmanHelpmanTwoLobbyEconomy]) heq hB j hd hu hy hπ
    (by rw [grossmanHelpmanTwoLobby_lambda]; norm_num)
    (by norm_num [protectionForSaleImports, grossmanHelpmanTwoLobbyEconomy])
    (by norm_num [grossmanHelpmanTwoLobbyEconomy]) (by norm_num)

/-- Non-vacuity of `grossmanHelpman_equation_9_15_exists`: the two-lobby economy with `α = 1` and
prices in the box `[1/2, 2]²` satisfies its hypotheses, so a truthful equilibrium with interior
prices exists there. -/
theorem grossmanHelpmanTwoLobby_box_instance :
    ∃ (B : Fin 2 → ℝ) (p₀ : Set.Icc (fun _ : Fin 2 => (1 / 2 : ℝ)) fun _ => 2),
      grossmanHelpmanEquilibrium univ
        (fun j (q : Set.Icc (fun _ : Fin 2 => (1 / 2 : ℝ)) fun _ => 2) =>
          protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j q)
        (fun q => protectionForSaleWelfare grossmanHelpmanTwoLobbyEconomy q) 1
        (grossmanHelpmanTruthful
          (fun j (q : Set.Icc (fun _ : Fin 2 => (1 / 2 : ℝ)) fun _ => 2) =>
            protectionForSaleOwners grossmanHelpmanTwoLobbyEconomy j q) B) p₀ ∧
      ∀ i, 1 / 2 < (p₀ : Fin 2 → ℝ) i ∧ (p₀ : Fin 2 → ℝ) i < 2 := by
  obtain ⟨B, p₀, heq, -, h⟩ := grossmanHelpman_equation_9_15_exists grossmanHelpmanTwoLobbyEconomy
    (by norm_num [grossmanHelpmanTwoLobbyEconomy]) univ (α := 1)
    (by rw [grossmanHelpmanTwoLobby_lambda]; norm_num)
    (a := fun _ => 1 / 2) (b := fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (d' := fun _ _ => -1) (y' := fun _ _ => 1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).2.1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).2.2.1)
    (fun i x _ => (grossmanHelpmanTwoLobby_hasDerivAt i x).2.2.2)
    (fun _ _ _ => by norm_num [grossmanHelpmanTwoLobbyEconomy])
    (fun _ => by
      rw [grossmanHelpmanTwoLobby_lambda]
      norm_num [grossmanHelpmanTwoLobbyEconomy, grossmanHelpmanDelta])
    (fun _ => by
      rw [grossmanHelpmanTwoLobby_lambda]
      norm_num [grossmanHelpmanTwoLobbyEconomy, grossmanHelpmanDelta])
  exact ⟨B, p₀, heq, fun i => ⟨(h i).1, (h i).2.1⟩⟩

end Feenstra.PoliticalEconomy
