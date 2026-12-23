/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.UnitCost
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Determination of factor prices (Feenstra, Ch. 1, pp. 9–13)

In the 2 × 2 model `M` with `M.IsModel`; "no factor intensity reversal" is `twoSectorNoFIR M`:
one good is labour intensive at every factor price vector (MWG's `M.FactorIntensity` for good 1,
or the same for good 2, handled through the relabelled model `twoSectorSwapGoods`), under which
the unit-cost curves cross at most once (MWG, footnote 14).

* **Lemma (factor price insensitivity)**, p. 10: `factorPriceInsensitivity` (each price vector
  `(p₁, p₂)` corresponds to at most one `(w, r)` at which both zero-profit conditions hold) and
  `factorPriceInsensitivity_endowments` (equilibria with both goods produced at the same prices
  have the same factor prices, whatever the endowments). Both hypotheses are needed for the
  argument; `factorPriceInsensitivity_needs_both_goods` shows that with only one good produced
  the factor prices are not pinned down by `(p₁, p₂)` (MWG's Leontief model).
* **Factor price equalization theorem** (Samuelson 1949), p. 13: `factorPriceEqualization`, with
  the instance `factorPriceEqualization_instance`.
* The one-sector contrast, pp. 10 and 13: `oneSector_wage_strictAntiOn` (with diminishing marginal
  product `f_LL < 0` the wage `w = p f_L` falls as labour grows), with the Cobb–Douglas instance
  `oneSector_wage_instance`.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

variable {M : TwoByTwo}

/-- Feenstra, p. 10: no factor intensity reversals: one industry is the labour-intensive one at
every factor price vector, either good 1 (`a₁L/a₁K > a₂L/a₂K` everywhere, MWG's
`FactorIntensity`) or good 2. -/
def twoSectorNoFIR (M : TwoByTwo) : Prop :=
  M.FactorIntensity ∨ ∀ w, StrictlyPositive w → M.a 0 w 0 / M.a 0 w 1 < M.a 1 w 0 / M.a 1 w 1

/-- The 2 × 2 model with the two goods relabelled. -/
def twoSectorSwapGoods (M : TwoByTwo) : TwoByTwo where
  f := ![M.f 1, M.f 0]
  a := ![M.a 1, M.a 0]

/-- Relabelling the goods preserves the standing assumptions of the 2 × 2 model. -/
theorem twoSectorSwapGoods_isModel (hM : M.IsModel) : (twoSectorSwapGoods M).IsModel where
  f_nonneg j := by fin_cases j; exacts [hM.f_nonneg 1, hM.f_nonneg 0]
  hom j := by fin_cases j; exacts [hM.hom 1, hM.hom 0]
  a_mem j := by fin_cases j; exacts [hM.a_mem 1, hM.a_mem 0]
  a_min j := by fin_cases j; exacts [hM.a_min 1, hM.a_min 0]
  a_unique j := by fin_cases j; exacts [hM.a_unique 1, hM.a_unique 0]
  a_pos j := by fin_cases j; exacts [hM.a_pos 1, hM.a_pos 0]
  a_cont j := by fin_cases j; exacts [hM.a_cont 1, hM.a_cont 0]

/-- Feenstra, Lemma (factor price insensitivity), p. 10: with no factor intensity reversals, the
zero-profit conditions (1.7) at given prices `(p₁, p₂)` have at most one solution `(w, r) ≫ 0`
(MWG's `factor_price_equalization`, applied to the model or to its relabelling). -/
theorem factorPriceInsensitivity (hM : M.IsModel) (hNo : twoSectorNoFIR M) {p : Fin 2 → ℝ}
    {w r w' r' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r')
    (h : twoSectorZeroProfit M p w r) (h' : twoSectorZeroProfit M p w' r') : w = w' ∧ r = r' := by
  rcases hNo with hFI | hFI
  · have e := TwoByTwo.factor_price_equalization hM hFI (twoSector_factorPrices_pos hw hr)
      (twoSector_factorPrices_pos hw' hr') (fun j => (h j).symm) (fun j => (h' j).symm)
    exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩
  · have e := TwoByTwo.factor_price_equalization (twoSectorSwapGoods_isModel hM) hFI
      (p := ![p 1, p 0]) (twoSector_factorPrices_pos hw hr) (twoSector_factorPrices_pos hw' hr')
      (fun j => by fin_cases j; exacts [(h 1).symm, (h 0).symm])
      (fun j => by fin_cases j; exacts [(h' 1).symm, (h' 0).symm])
    exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩

/-- Feenstra, Lemma (factor price insensitivity), p. 10: so long as both goods are produced and
there are no factor intensity reversals, the factor prices of a competitive equilibrium depend
only on the product prices: two equilibria at the same prices `p`, for any endowments `(L, K)` and
`(L', K')`, have the same `(w, r)`. -/
theorem factorPriceInsensitivity_endowments (hM : M.IsModel) (hNo : twoSectorNoFIR M)
    {p y y' : Fin 2 → ℝ} {w r w' r' L K L' K' : ℝ} (hw : 0 < w) (hr : 0 < r) (hw' : 0 < w')
    (hr' : 0 < r') (hy : ∀ i, 0 < y i) (hy' : ∀ i, 0 < y' i)
    (h : IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]))
    (h' : IsFactorEqm M.f p ![L', K'] ![w', r'] (fun j => y' j • M.a j ![w', r'])) :
    w = w' ∧ r = r' :=
  factorPriceInsensitivity hM hNo hw hr hw' hr' ((equations_1_7_1_8 hM hw hr hy).1 h).1
    ((equations_1_7_1_8 hM hw' hr' hy').1 h').1

/-- Feenstra, p. 10, the hypothesis "both goods are produced" in the lemma is needed: in MWG's
Leontief model (`a₁ = (2, 1)`, `a₂ = (1, 2)`, no factor intensity reversal) at prices `(3, 3)` and
endowments `(2, 1)`, specialising in good 1 (`y = (1, 0)`) is an equilibrium both at
`(w, r) = (1, 1)` and at `(w, r) = (1/2, 2)`. -/
theorem factorPriceInsensitivity_needs_both_goods :
    twoSectorNoFIR leontiefModel ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![2, 1] ![1, 1]
        (fun j => (![1, 0] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![2, 1] ![1 / 2, 2]
        (fun j => (![1, 0] : Fin 2 → ℝ) j • leontiefModel.a j ![1 / 2, 2]) ∧
      (![1, 1] : Fin 2 → ℝ) ≠ ![1 / 2, 2] := by
  have hc : ∀ (w : Fin 2 → ℝ) (j : Fin 2), leontiefModel.c j w =
      w 0 * ![![2, 1], ![1, 2]] j 0 + w 1 * ![![2, 1], ![1, 2]] j 1 := fun w j => by
    rw [TwoByTwo.c, TwoByTwo.dot_two]; rfl
  refine ⟨Or.inl leontiefModel_factorIntensity, ?_, ?_, ?_⟩
  · rw [TwoByTwo.exercise_15_D_6a leontiefModel_isModel]
    refine ⟨fun l => by fin_cases l <;> norm_num, ![1, 0], fun j => by fin_cases j <;> norm_num,
      fun j => ?_, fun j hj => ?_, fun j => rfl, ?_⟩
    · fin_cases j <;> norm_num [hc]
    · fin_cases j
      · norm_num [hc]
      · norm_num at hj
    · funext l
      fin_cases l <;> norm_num [leontiefModel, Fin.sum_univ_two]
  · rw [TwoByTwo.exercise_15_D_6a leontiefModel_isModel]
    refine ⟨fun l => by fin_cases l <;> norm_num, ![1, 0], fun j => by fin_cases j <;> norm_num,
      fun j => ?_, fun j hj => ?_, fun j => rfl, ?_⟩
    · fin_cases j <;> norm_num [hc]
    · fin_cases j
      · norm_num [hc]
      · norm_num at hj
    · funext l
      fin_cases l <;> norm_num [leontiefModel, Fin.sum_univ_two]
  · intro h
    have := congrFun h 0
    norm_num at this

/-- Feenstra, **Factor Price Equalization Theorem** (Samuelson 1949), p. 13: two countries with
identical technologies `M` (and no factor intensity reversals), facing the same free-trade prices
`p`, each producing both goods in a competitive equilibrium with its own endowments, have equal
factor prices. -/
theorem factorPriceEqualization (hM : M.IsModel) (hNo : twoSectorNoFIR M)
    {p y yf : Fin 2 → ℝ} {w r wf rf L K Lf Kf : ℝ} (hw : 0 < w) (hr : 0 < r) (hwf : 0 < wf)
    (hrf : 0 < rf) (hy : ∀ i, 0 < y i) (hyf : ∀ i, 0 < yf i)
    (hhome : IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]))
    (hforeign : IsFactorEqm M.f p ![Lf, Kf] ![wf, rf] (fun j => yf j • M.a j ![wf, rf])) :
    w = wf ∧ r = rf :=
  factorPriceInsensitivity_endowments hM hNo hw hr hwf hrf hy hyf hhome hforeign

/-- Non-vacuity of `factorPriceEqualization` (MWG's Leontief model): at prices `(3, 3)` home, with
endowments `(3, 3)`, produces `(1, 1)` and foreign, with endowments `(4, 3)`, produces
`(5/3, 2/3)`, both at factor prices `(1, 1)`. -/
theorem factorPriceEqualization_instance :
    twoSectorNoFIR leontiefModel ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![3, 3] ![1, 1]
        (fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) ∧
      IsFactorEqm leontiefModel.f ![3, 3] ![4, 3] ![1, 1]
        (fun j => (![5 / 3, 2 / 3] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) := by
  obtain ⟨-, -, h1, h2⟩ := leontief_instances
  refine ⟨Or.inl leontiefModel_factorIntensity, h1, ?_⟩
  have e : (![3, 3] + ![1, 0] : Fin 2 → ℝ) = ![4, 3] := by
    funext l; fin_cases l <;> norm_num
  rw [e] at h2
  exact h2

/-- Feenstra, p. 10 (and p. 13): the contrast with a one-sector economy. If the marginal product
of labour `f_L(·, K)` has derivative `f_LL < 0` (diminishing marginal product) and `p > 0`, the
wage `w = p f_L` is strictly decreasing in the labour endowment. -/
theorem oneSector_wage_strictAntiOn {fL fLL : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hd : ∀ L, 0 < L → HasDerivAt fL (fLL L) L) (hneg : ∀ L, 0 < L → fLL L < 0) :
    StrictAntiOn (fun L => p * fL L) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun L hL => ((hd L hL).continuousAt.const_mul p).continuousWithinAt) fun L hL => ?_
  rw [interior_Ioi] at hL
  rw [((hd L hL).const_mul p).deriv]
  exact mul_neg_of_pos_of_neg hp (hneg L hL)

/-- Non-vacuity of `oneSector_wage_strictAntiOn`: for `f(L, K) = √(LK)` (constant returns), the
marginal product of labour is `f_L = √K/(2√L)`, with negative derivative `-√K/(4L√L)`. -/
theorem oneSector_wage_instance {K : ℝ} (hK : 0 < K) :
    (∀ L, 0 < L → HasDerivAt (fun L' => Real.sqrt (L' * K)) (Real.sqrt K / (2 * Real.sqrt L)) L) ∧
      (∀ L, 0 < L → HasDerivAt (fun L' => Real.sqrt K / (2 * Real.sqrt L'))
        (-(Real.sqrt K / (4 * L * Real.sqrt L))) L) ∧
      (∀ L, 0 < L → -(Real.sqrt K / (4 * L * Real.sqrt L)) < 0) := by
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun L hL => ?_⟩
  · have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have h := (Real.hasDerivAt_sqrt hL.ne').mul_const (Real.sqrt K)
    have e : (fun L' => Real.sqrt (L' * K)) =ᶠ[𝓝 L] fun L' => Real.sqrt L' * Real.sqrt K := by
      filter_upwards [Ioi_mem_nhds hL] with L' hL'
      exact Real.sqrt_mul hL'.le K
    refine (h.congr_of_eventuallyEq e).congr_deriv ?_
    field_simp
  · have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have h := (hasDerivAt_const L (Real.sqrt K)).div
      ((Real.hasDerivAt_sqrt hL.ne').const_mul 2) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt hL.le]
    ring
  · have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have : 0 < Real.sqrt K / (4 * L * Real.sqrt L) := by positivity
    linarith

end Feenstra.TwoSectorModels
