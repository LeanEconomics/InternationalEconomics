/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Heckscher–Ohlin model with a continuum of goods (Feenstra, Chapter 3, pp. 88–93)

Dornbusch, Fischer and Samuelson (1980). Goods `z ∈ [0, 1]`, unit costs `c(w, r, z)` with
labour and capital requirements `a_L`, `a_K`; no factor-intensity reversals means
`a_K(w, r, z)/a_L(w, r, z)` is nondecreasing in `z` at every factor price.

* (3.29) unit cost as a minimum (`hoContinuumUnitCost`), computed for a Leontief technology
  (`hoContinuumUnitCost_leontief`), which serves as the instance for every hypothesis below.
* (3.30)–(3.31): Cobb–Douglas demand `α(z) I/p(z)` exhausts the budget and maximises
  `∫ α ln y` (`equation_3_30_budget`, `equation_3_30`); autarky outputs (3.31) and relative
  factor demand (3.32), both depending only on `w/r` (`equation_3_31`, `equation_3_32`,
  `footnote_20_output`, `footnote_20`).
* (3.31′): under FPE, outputs are indeterminate: any reallocation `d` with zero factor
  content preserves every equilibrium condition (`equation_3_31_prime_indeterminate`), and such
  a nonzero `d` exists (`equation_3_31_prime_instance`).
* (3.33) `p(z) = min {c(w,r,z), c(w*,r*,z)}` (`hoContinuumPrice`).
* **Single crossing** (p. 91, where the book only says it "expects" it): with Shephard's lemma,
  homogeneity and no FIR, `w/r < w*/r*` makes `z ↦ c(w,r,z)/c(w*,r*,z)` nondecreasing, strictly
  with strict FIR (`hoContinuum_singleCrossing`, `hoContinuum_singleCrossing_strict`); hence the
  cost curves cross at most once (`hoContinuum_crossing_unique`). A crossing exists because a
  country with positive labour must be cheapest somewhere (`hoContinuum_cheapest_somewhere`,
  `hoContinuum_crossing_exists`). With only weakly no FIR, "at most once" and the strict chain
  are false (`hoContinuum_crossing_unique_printed_false`,
  `hoContinuum_chain_strict_printed_false`, using `hoContinuumTechnology_uniform`).
* Specialisation (3.33)–(3.34a,b): Home makes `[0, z*)`, Foreign `(z*, 1]`
  (`hoContinuum_specialisation`, `equation_3_33_home`, `equation_3_34a`, `equation_3_34b`).
* (3.35a,b) relative labour demand on the produced range, with world income cancelling
  (`equation_3_35a`, `equation_3_35b`, `hoContinuum_relDemand_scale`); Figure 3.11: `D(z*)` is
  nonincreasing in `z*` (`figure_3_11_antitone`).
* (3.36) trade balance from income = value of output (`hoContinuum_income_eq_output_value`,
  `equation_3_36`).
* p. 93, the chain of factor intensities: every Home good is more labour intensive than every
  Foreign good (`hoContinuum_chain`, `hoContinuum_chain_strict`).
-/

namespace Feenstra.ManyGoodsFactors

open Set

/-! ### Technology: (3.28)–(3.29) -/

/-- Feenstra, unit-cost function (3.29), p. 88: `c(w, r, z) = min {wL + rK : L, K ≥ 0,
f(L, K, z) ≥ 1}` for the production function (3.28) of good `z` (as an infimum). -/
noncomputable def hoContinuumUnitCost (f : ℝ → ℝ → ℝ → ℝ) (w r z : ℝ) : ℝ :=
  sInf {x | ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ 1 ≤ f L K z ∧ x = w * L + r * K}

/-- A Leontief technology for the continuum, `f(L, K, z) = min {L, K/(1 + z)}`: one unit of
labour and `1 + z` units of capital per unit of good `z`, so goods are ranked by capital
intensity. -/
noncomputable def hoContinuumLeontief (L K z : ℝ) : ℝ := min L (K / (1 + z))

/-- The Leontief unit cost `c(w, r, z) = w + r(1 + z)`. -/
def hoContinuumLeontiefCost (w r z : ℝ) : ℝ := w + r * (1 + z)

/-- Feenstra (3.28), p. 88: the Leontief technology is linearly homogeneous in `(L, K)`. -/
theorem hoContinuumLeontief_hom {L K z t : ℝ} (ht : 0 ≤ t) :
    hoContinuumLeontief (t * L) (t * K) z = t * hoContinuumLeontief L K z := by
  unfold hoContinuumLeontief
  rw [mul_div_assoc, mul_min_of_nonneg _ _ ht]

/-- Feenstra (3.29), p. 88, for the Leontief technology: the minimum unit cost is
`w + r(1 + z)`. -/
theorem hoContinuumUnitCost_leontief {w r z : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    hoContinuumUnitCost hoContinuumLeontief w r z = hoContinuumLeontiefCost w r z := by
  unfold hoContinuumUnitCost hoContinuumLeontiefCost
  have hz1 : 0 < 1 + z := by linarith
  apply IsLeast.csInf_eq
  refine ⟨⟨1, 1 + z, zero_le_one, hz1.le, ?_, by ring⟩, ?_⟩
  · simp [hoContinuumLeontief, div_self hz1.ne']
  · rintro x ⟨L, K, -, -, hf, rfl⟩
    have hL : 1 ≤ L := le_trans hf (min_le_left _ _)
    have hK : 1 ≤ K / (1 + z) := le_trans hf (min_le_right _ _)
    rw [le_div_iff₀ hz1, one_mul] at hK
    nlinarith

/-! ### Autarky: (3.30)–(3.32) -/

/-- Feenstra (3.30), p. 88: Cobb–Douglas utility `ln U = ∫₀¹ α(z) ln y(z) dz`. -/
noncomputable def hoContinuumLogUtility (α y : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, α z * Real.log (y z)

/-- Feenstra p. 89: Cobb–Douglas demand, the constant share `α(z)` of income `I` spent on good
`z` at price `p(z)`: `y(z) = α(z) I/p(z)`. -/
noncomputable def hoContinuumDemand (α p : ℝ → ℝ) (I z : ℝ) : ℝ := α z * I / p z

/-- Feenstra p. 89: Cobb–Douglas demand exhausts the budget, `∫₀¹ p(z) y(z) dz = I`, when
`∫₀¹ α = 1`. -/
theorem equation_3_30_budget {α p : ℝ → ℝ} {I : ℝ} (hp : ∀ z ∈ Icc (0 : ℝ) 1, p z ≠ 0)
    (hα : ∫ z in (0 : ℝ)..1, α z = 1) :
    ∫ z in (0 : ℝ)..1, p z * hoContinuumDemand α p I z = I := by
  have e : EqOn (fun z => p z * hoContinuumDemand α p I z) (fun z => I * α z) (uIcc 0 1) := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    simp only [hoContinuumDemand]
    field_simp [hp z hz]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, hα, mul_one]

/-- Pointwise Gibbs inequality behind (3.30): `α ln y' − α ln y ≤ p y'/I − α` when `y` is the
Cobb–Douglas demand. -/
theorem hoContinuum_gibbs_pointwise {a p I y' : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hI : 0 < I)
    (hy' : 0 < y') :
    a * Real.log y' - a * Real.log (a * I / p) ≤ p * y' / I - a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, sub_zero, zero_div, Real.log_zero]
    positivity
  · have hy : 0 < a * I / p := by positivity
    have key := Real.log_le_sub_one_of_pos (div_pos hy' hy)
    rw [Real.log_div hy'.ne' hy.ne'] at key
    have e : y' / (a * I / p) = p * y' / I / a := by field_simp
    rw [e] at key
    have := mul_le_mul_of_nonneg_left key h.le
    have e2 : a * (p * y' / I / a - 1) = p * y' / I - a := by field_simp
    nlinarith [this, e2]

/-- Feenstra (3.30)–(3.31), pp. 88–89: Cobb–Douglas demand `y(z) = α(z) I/p(z)` maximises
`∫₀¹ α ln y` among all positive consumption schedules `y'` costing at most `I`. -/
theorem equation_3_30 {α p y' : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hα0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ α z) (hp : ∀ z ∈ Icc (0 : ℝ) 1, 0 < p z)
    (hy' : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y' z) (hα : ∫ z in (0 : ℝ)..1, α z = 1)
    (hbudget : ∫ z in (0 : ℝ)..1, p z * y' z ≤ I)
    (hi1 : IntervalIntegrable (fun z => α z * Real.log (y' z)) MeasureTheory.volume 0 1)
    (hi2 : IntervalIntegrable (fun z => α z * Real.log (hoContinuumDemand α p I z))
      MeasureTheory.volume 0 1)
    (hi3 : IntervalIntegrable (fun z => p z * y' z) MeasureTheory.volume 0 1)
    (hi4 : IntervalIntegrable α MeasureTheory.volume 0 1) :
    hoContinuumLogUtility α y' ≤ hoContinuumLogUtility α (hoContinuumDemand α p I) := by
  unfold hoContinuumLogUtility
  have hmono : ∫ z in (0 : ℝ)..1, (α z * Real.log (y' z) -
      α z * Real.log (hoContinuumDemand α p I z)) ≤
      ∫ z in (0 : ℝ)..1, (p z * y' z / I - α z) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hi1.sub hi2) ((hi3.div_const I).sub hi4)
    intro z hz
    exact hoContinuum_gibbs_pointwise (hα0 z hz) (hp z hz) hI (hy' z hz)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_sub (hi3.div_const I) hi4,
    intervalIntegral.integral_div, hα] at hmono
  have : (∫ z in (0 : ℝ)..1, p z * y' z) / I ≤ 1 := by rwa [div_le_one hI]
  linarith

/-- Feenstra (3.31), p. 89: autarky output of good `z`, demand at the price `p(z) = c(w, r, z)`
with income `wL + rK`. -/
noncomputable def hoContinuumAutarkyOutput (c : ℝ → ℝ → ℝ → ℝ) (α : ℝ → ℝ) (L K w r z : ℝ) :
    ℝ :=
  hoContinuumDemand α (c w r) (w * L + r * K) z

/-- Feenstra (3.31), p. 89: in autarky, with `p(z) = c(w, r, z)` and `∫₀¹ α = 1`, the value of
output equals national income, `∫₀¹ c(w, r, z) y(z) dz = wL + rK`. -/
theorem equation_3_31 {c : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ} {L K w r : ℝ}
    (hc : ∀ z ∈ Icc (0 : ℝ) 1, c w r z ≠ 0) (hα : ∫ z in (0 : ℝ)..1, α z = 1) :
    ∫ z in (0 : ℝ)..1, c w r z * hoContinuumAutarkyOutput c α L K w r z = w * L + r * K :=
  equation_3_30_budget hc hα

/-- Feenstra (3.32), p. 89, and (3.35a,b), p. 92: relative labour demand of a range `[a, b]` of
goods produced in quantities `y`, `∫ₐᵇ a_L y / ∫ₐᵇ a_K y`. -/
noncomputable def hoContinuumRelDemand (aL aK y : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ z in a..b, aL z * y z) / ∫ z in a..b, aK z * y z

/-- Feenstra (3.32), p. 89: full employment of both factors gives the relative condition
`L/K = ∫₀¹ a_L y / ∫₀¹ a_K y`. -/
theorem equation_3_32 {aL aK y : ℝ → ℝ} {L K : ℝ}
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    L / K = hoContinuumRelDemand aL aK y 0 1 := by
  rw [hoContinuumRelDemand, hL, hK]

/-- Feenstra fn 20, p. 89: with `c` homogeneous of degree one in `(w, r)`, the autarky output
(3.31) depends only on `w/r`. -/
theorem footnote_20_output {c : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ} {L K w r t z : ℝ} (ht : 0 < t)
    (hc : c (t * w) (t * r) z = t * c w r z) :
    hoContinuumAutarkyOutput c α L K (t * w) (t * r) z =
      hoContinuumAutarkyOutput c α L K w r z := by
  unfold hoContinuumAutarkyOutput hoContinuumDemand
  rw [hc]
  rcases eq_or_ne (c w r z) 0 with h | h
  · simp [h]
  · field_simp

/-- Feenstra fn 20, p. 89: with `c` homogeneous of degree one and `a_L`, `a_K` homogeneous of
degree zero in `(w, r)`, the right side of (3.32) after substituting (3.31) depends only on
`w/r`, so (3.32) is one equation in the autarky factor-price ratio. -/
theorem footnote_20 {c aL aK : ℝ → ℝ → ℝ → ℝ} {α : ℝ → ℝ} {L K w r t : ℝ} (ht : 0 < t)
    (hc : ∀ z, c (t * w) (t * r) z = t * c w r z)
    (haL : ∀ z, aL (t * w) (t * r) z = aL w r z) (haK : ∀ z, aK (t * w) (t * r) z = aK w r z) :
    hoContinuumRelDemand (aL (t * w) (t * r)) (aK (t * w) (t * r))
        (hoContinuumAutarkyOutput c α L K (t * w) (t * r)) 0 1 =
      hoContinuumRelDemand (aL w r) (aK w r) (hoContinuumAutarkyOutput c α L K w r) 0 1 := by
  unfold hoContinuumRelDemand
  simp only [haL, haK, footnote_20_output ht (hc _)]

/-! ### Factor price equalisation: (3.31′) -/

/-- Feenstra (3.31′), p. 89: under factor price equalisation the outputs are indeterminate. If
`(y, y*)` satisfies world goods-market clearing (3.31′) and full employment (3.32) in both
countries, then so does `(y + d, y* − d)` for any reallocation `d` with zero labour and capital
content. -/
theorem equation_3_31_prime_indeterminate {aL aK c α y yS d : ℝ → ℝ} {L K LS KS IW : ℝ}
    (hW : ∀ z ∈ Icc (0 : ℝ) 1, y z + yS z = α z * IW / c z)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K)
    (hLS : ∫ z in (0 : ℝ)..1, aL z * yS z = LS) (hKS : ∫ z in (0 : ℝ)..1, aK z * yS z = KS)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (iLS : IntervalIntegrable (fun z => aL z * yS z) MeasureTheory.volume 0 1)
    (iKS : IntervalIntegrable (fun z => aK z * yS z) MeasureTheory.volume 0 1)
    (idL : IntervalIntegrable (fun z => aL z * d z) MeasureTheory.volume 0 1)
    (idK : IntervalIntegrable (fun z => aK z * d z) MeasureTheory.volume 0 1)
    (hdL : ∫ z in (0 : ℝ)..1, aL z * d z = 0) (hdK : ∫ z in (0 : ℝ)..1, aK z * d z = 0) :
    (∀ z ∈ Icc (0 : ℝ) 1, (y z + d z) + (yS z - d z) = α z * IW / c z) ∧
      ∫ z in (0 : ℝ)..1, aL z * (y z + d z) = L ∧ ∫ z in (0 : ℝ)..1, aK z * (y z + d z) = K ∧
      ∫ z in (0 : ℝ)..1, aL z * (yS z - d z) = LS ∧
      ∫ z in (0 : ℝ)..1, aK z * (yS z - d z) = KS := by
  refine ⟨fun z hz => by rw [← hW z hz]; ring, ?_, ?_, ?_, ?_⟩
  · simp only [mul_add]; rw [intervalIntegral.integral_add iL idL, hL, hdL, add_zero]
  · simp only [mul_add]; rw [intervalIntegral.integral_add iK idK, hK, hdK, add_zero]
  · simp only [mul_sub]; rw [intervalIntegral.integral_sub iLS idL, hLS, hdL, sub_zero]
  · simp only [mul_sub]; rw [intervalIntegral.integral_sub iKS idK, hKS, hdK, sub_zero]

/-- Feenstra (3.31′), p. 89, instance: with the Leontief requirements `a_L = 1`, `a_K = 1 + z`
the reallocation `d(z) = 6z² − 6z + 1` has zero labour and capital content and is nonzero, and
`y ± d` stays nonnegative for `y(z) = 3/(2 + z)` (half the integrated-equilibrium output when
`w = r = 1`, `α = 1` and world income is `6`), so the outputs are not determined. -/
theorem equation_3_31_prime_instance :
    (∫ z in (0 : ℝ)..1, (1 : ℝ) * (6 * z ^ 2 - 6 * z + 1)) = 0 ∧
      (∫ z in (0 : ℝ)..1, (1 + z) * (6 * z ^ 2 - 6 * z + 1)) = 0 ∧
      (6 * (0 : ℝ) ^ 2 - 6 * 0 + 1) ≠ 0 ∧
      ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ 3 / (2 + z) + (6 * z ^ 2 - 6 * z + 1) ∧
        0 ≤ 3 / (2 + z) - (6 * z ^ 2 - 6 * z + 1) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · simp only [one_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · have e : (fun z : ℝ => (1 + z) * (6 * z ^ 2 - 6 * z + 1)) =
        fun z => 6 * z ^ 3 - 5 * z + 1 := by
      funext z
      ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · rintro z ⟨h0, h1⟩
    have hy : 1 ≤ 3 / (2 + z) := by rw [le_div_iff₀ (by linarith)]; linarith
    constructor <;> nlinarith [sq_nonneg (z - 1 / 2)]

/-! ### The technology assumptions and their Leontief instance -/

/-- Feenstra pp. 88–91: the assumptions on the unit costs `c(w, r, z)` of the continuum, with
labour and capital requirements `a_L`, `a_K`, for goods `z ∈ [0, 1]` and factor prices
`w, r > 0`: homogeneity of degree one (fn 20), Shephard's lemma `∂c/∂w = a_L`, Euler's identity
`c = w a_L + r a_K`, cost minimality (the bundle chosen at `(w, r)` is feasible at any other
prices), positive requirements, and no factor-intensity reversals (`a_K/a_L` nondecreasing in
`z`). -/
structure HOContinuumTechnology (c aL aK : ℝ → ℝ → ℝ → ℝ) : Prop where
  hom : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y t : ℝ, 0 < x → 0 < y → 0 < t →
    c (t * x) (t * y) z = t * c x y z
  shephard : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y →
    HasDerivAt (fun s => c s y z) (aL x y z) x
  euler : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → c x y z = x * aL x y z + y * aK x y z
  costMin : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y x' y' : ℝ, 0 < x → 0 < y → 0 < x' → 0 < y' →
    c x' y' z ≤ x' * aL x y z + y' * aK x y z
  aL_pos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < aL x y z
  aK_pos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < aK x y z
  fir : ∀ x y : ℝ, 0 < x → 0 < y → MonotoneOn (fun z => aK x y z / aL x y z) (Icc 0 1)

/-- The Leontief technology `c = w + r(1 + z)`, `a_L = 1`, `a_K = 1 + z` satisfies every
assumption of `HOContinuumTechnology`. -/
theorem hoContinuumTechnology_leontief :
    HOContinuumTechnology hoContinuumLeontiefCost (fun _ _ _ => 1) (fun _ _ z => 1 + z) where
  hom := by intro z _ x y t _ _ _; simp only [hoContinuumLeontiefCost]; ring
  shephard := by
    intro z _ x y _ _
    simpa [hoContinuumLeontiefCost] using (hasDerivAt_id x).add_const (y * (1 + z))
  euler := by intro z _ x y _ _; simp [hoContinuumLeontiefCost]
  costMin := by intro z _ x y x' y' _ _ _ _; simp [hoContinuumLeontiefCost]
  aL_pos := by intro z _ x y _ _; norm_num
  aK_pos := by intro z hz x y _ _; linarith [hz.1]
  fir := by
    intro x y _ _ a _ b _ hab
    simp only [div_one]
    linarith

/-- The Leontief technology has strictly no factor-intensity reversals: `a_K/a_L = 1 + z` is
strictly increasing. -/
theorem hoContinuumTechnology_leontief_strictFIR (x y : ℝ) :
    StrictMonoOn (fun z => (fun _ _ z => (1 : ℝ) + z) x y z / (fun _ _ _ => (1 : ℝ)) x y z)
      (Icc (0 : ℝ) 1) := by
  intro a _ b _ hab
  simp only [div_one]
  linarith

/-! ### Single crossing of the unit-cost curves (p. 91) -/

/-- Feenstra p. 91, the step the book only "expects": for two goods with unit costs `g₁`, `g₂`
(at rental one) and labour requirements `a₁`, `a₂ = g'`, if good 2 is at least as capital
intensive as good 1 (`a_K/a_L` larger, with `a_K = g − t a_L`), then `g₂/g₁` is nonincreasing in
the wage–rental ratio `t`. -/
theorem hoContinuum_costRatio_antitoneOn {g₁ g₂ a₁ a₂ : ℝ → ℝ}
    (hd₁ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₁ (a₁ t) t)
    (hd₂ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₂ (a₂ t) t) (hg₁ : ∀ t ∈ Ioi (0 : ℝ), 0 < g₁ t)
    (hFIR : ∀ t ∈ Ioi (0 : ℝ), a₂ t * (g₁ t - t * a₁ t) ≤ (g₂ t - t * a₂ t) * a₁ t) :
    AntitoneOn (fun t => g₂ t / g₁ t) (Ioi 0) := by
  have hD : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => g₂ s / g₁ s)
      ((a₂ t * g₁ t - g₂ t * a₁ t) / g₁ t ^ 2) t :=
    fun t ht => (hd₂ t ht).div (hd₁ t ht) (hg₁ t ht).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hD t ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith [hFIR t ht]

/-- Strict version of `hoContinuum_costRatio_antitoneOn`: if good 2 is strictly more capital
intensive, `g₂/g₁` is strictly decreasing in `t`. -/
theorem hoContinuum_costRatio_strictAntiOn {g₁ g₂ a₁ a₂ : ℝ → ℝ}
    (hd₁ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₁ (a₁ t) t)
    (hd₂ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g₂ (a₂ t) t) (hg₁ : ∀ t ∈ Ioi (0 : ℝ), 0 < g₁ t)
    (hFIR : ∀ t ∈ Ioi (0 : ℝ), a₂ t * (g₁ t - t * a₁ t) < (g₂ t - t * a₂ t) * a₁ t) :
    StrictAntiOn (fun t => g₂ t / g₁ t) (Ioi 0) := by
  have hD : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => g₂ s / g₁ s)
      ((a₂ t * g₁ t - g₂ t * a₁ t) / g₁ t ^ 2) t :=
    fun t ht => (hd₂ t ht).div (hd₁ t ht) (hg₁ t ht).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun t ht => (hD t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hD t ht).deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos (hg₁ t ht) 2)
    nlinarith [hFIR t ht]

/-- Homogeneity: `c(w, r, z) = r c(w/r, 1, z)`. -/
theorem hoContinuum_cost_eq_rental_mul {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK) {z w r : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (hr : 0 < r) : c w r z = r * c (w / r) 1 z := by
  have h := T.hom z hz (w / r) 1 r (div_pos hw hr) one_pos hr
  rwa [mul_div_cancel₀ w hr.ne', mul_one] at h

/-- Unit costs are positive (Euler's identity with positive requirements). -/
theorem hoContinuum_cost_pos {c aL aK : ℝ → ℝ → ℝ → ℝ} (T : HOContinuumTechnology c aL aK)
    {z w r : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : 0 < w) (hr : 0 < r) : 0 < c w r z := by
  rw [T.euler z hz w r hw hr]
  have := T.aL_pos z hz w r hw hr
  have := T.aK_pos z hz w r hw hr
  positivity

/-- The cross-multiplied comparison behind the single crossing: from the ratio of costs at
rental one being nonincreasing in the wage–rental ratio, the ratio of Home to Foreign costs is
nondecreasing in `z`. -/
theorem hoContinuum_ratio_le_of_scaled {A B A' B' r rS : ℝ} (hr : 0 < r) (hrS : 0 < rS)
    (hA : 0 < A) (hB : 0 < B) (hB' : 0 < B') (key : B' / B ≤ A' / A) :
    r * A / (rS * B) ≤ r * A' / (rS * B') := by
  rw [div_le_div_iff₀ hB hA] at key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (mul_pos hr hrS).le
  nlinarith [this]

/-- Strict version of `hoContinuum_ratio_le_of_scaled`. -/
theorem hoContinuum_ratio_lt_of_scaled {A B A' B' r rS : ℝ} (hr : 0 < r) (hrS : 0 < rS)
    (hA : 0 < A) (hB : 0 < B) (hB' : 0 < B') (key : B' / B < A' / A) :
    r * A / (rS * B) < r * A' / (rS * B') := by
  rw [div_lt_div_iff₀ hB hA] at key
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_lt_mul_of_pos_left key (mul_pos hr hrS)
  nlinarith [this]

/-- Feenstra p. 91, **single crossing** (proved here; the book only says it "expects" it and
cites Feenstra–Hanson 1996): with no factor-intensity reversals and Home relatively labour
abundant, `w/r < w*/r*`, the relative unit cost `c(w, r, z)/c(w*, r*, z)` is nondecreasing in
`z` on `[0, 1]`. The proof differentiates `c(t, 1, z')/c(t, 1, z)` in the wage–rental ratio `t`
(Shephard's lemma) and integrates from `w/r` to `w*/r*`. -/
theorem hoContinuum_singleCrossing {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK) {w r wS rS : ℝ} (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS)
    (hrS : 0 < rS) (hω : w / r < wS / rS) :
    MonotoneOn (fun z => c w r z / c wS rS z) (Icc 0 1) := by
  intro z hz z' hz' hzz'
  simp only
  have hω0 : 0 < w / r := div_pos hw hr
  have hωS0 : 0 < wS / rS := div_pos hwS hrS
  have hanti : AntitoneOn (fun t => c t 1 z' / c t 1 z) (Ioi 0) := by
    apply hoContinuum_costRatio_antitoneOn (a₁ := fun t => aL t 1 z) (a₂ := fun t => aL t 1 z')
    · exact fun t ht => T.shephard z hz t 1 ht one_pos
    · exact fun t ht => T.shephard z' hz' t 1 ht one_pos
    · exact fun t ht => hoContinuum_cost_pos T hz ht one_pos
    · intro t ht
      have hf := T.fir t 1 ht one_pos hz hz' hzz'
      simp only at hf
      rw [div_le_div_iff₀ (T.aL_pos z hz t 1 ht one_pos) (T.aL_pos z' hz' t 1 ht one_pos)] at hf
      have e1 := T.euler z hz t 1 ht one_pos
      have e2 := T.euler z' hz' t 1 ht one_pos
      rw [e1, e2]
      nlinarith [hf]
  have key := hanti (mem_Ioi.2 hω0) (mem_Ioi.2 hωS0) hω.le
  simp only at key
  rw [hoContinuum_cost_eq_rental_mul T hz hw hr, hoContinuum_cost_eq_rental_mul T hz hwS hrS,
    hoContinuum_cost_eq_rental_mul T hz' hw hr, hoContinuum_cost_eq_rental_mul T hz' hwS hrS]
  exact hoContinuum_ratio_le_of_scaled hr hrS (hoContinuum_cost_pos T hz hω0 one_pos)
    (hoContinuum_cost_pos T hz hωS0 one_pos) (hoContinuum_cost_pos T hz' hωS0 one_pos) key

/-- Feenstra p. 91, single crossing, strict form: if `a_K/a_L` is strictly increasing in `z`
(strictly no factor-intensity reversals) and `w/r < w*/r*`, then `c(w, r, z)/c(w*, r*, z)` is
strictly increasing on `[0, 1]`. -/
theorem hoContinuum_singleCrossing_strict {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK)
    (hFIR : ∀ x y : ℝ, 0 < x → 0 < y → StrictMonoOn (fun z => aK x y z / aL x y z) (Icc 0 1))
    {w r wS rS : ℝ} (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS)
    (hω : w / r < wS / rS) :
    StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1) := by
  intro z hz z' hz' hzz'
  simp only
  have hω0 : 0 < w / r := div_pos hw hr
  have hωS0 : 0 < wS / rS := div_pos hwS hrS
  have hanti : StrictAntiOn (fun t => c t 1 z' / c t 1 z) (Ioi 0) := by
    apply hoContinuum_costRatio_strictAntiOn (a₁ := fun t => aL t 1 z)
      (a₂ := fun t => aL t 1 z')
    · exact fun t ht => T.shephard z hz t 1 ht one_pos
    · exact fun t ht => T.shephard z' hz' t 1 ht one_pos
    · exact fun t ht => hoContinuum_cost_pos T hz ht one_pos
    · intro t ht
      have hf := hFIR t 1 ht one_pos hz hz' hzz'
      simp only at hf
      rw [div_lt_div_iff₀ (T.aL_pos z hz t 1 ht one_pos) (T.aL_pos z' hz' t 1 ht one_pos)] at hf
      have e1 := T.euler z hz t 1 ht one_pos
      have e2 := T.euler z' hz' t 1 ht one_pos
      rw [e1, e2]
      nlinarith [hf]
  have key := hanti (mem_Ioi.2 hω0) (mem_Ioi.2 hωS0) hω
  simp only at key
  rw [hoContinuum_cost_eq_rental_mul T hz hw hr, hoContinuum_cost_eq_rental_mul T hz hwS hrS,
    hoContinuum_cost_eq_rental_mul T hz' hw hr, hoContinuum_cost_eq_rental_mul T hz' hwS hrS]
  exact hoContinuum_ratio_lt_of_scaled hr hrS (hoContinuum_cost_pos T hz hω0 one_pos)
    (hoContinuum_cost_pos T hz hωS0 one_pos) (hoContinuum_cost_pos T hz' hωS0 one_pos) key

/-- Non-vacuity of the single-crossing theorem: for the Leontief technology with
`(w, r) = (1, 1)` and `(w*, r*) = (2, 1)`, the relative cost `(2 + z)/(3 + z)` is strictly
increasing. -/
theorem hoContinuum_singleCrossing_instance :
    StrictMonoOn (fun z => hoContinuumLeontiefCost 1 1 z / hoContinuumLeontiefCost 2 1 z)
      (Icc 0 1) :=
  hoContinuum_singleCrossing_strict hoContinuumTechnology_leontief
    (fun x y _ _ => hoContinuumTechnology_leontief_strictFIR x y) one_pos one_pos two_pos one_pos
    (by norm_num)

/-- Feenstra p. 91: the loci `CC` and `C*C*` cross at most once: under strict single crossing,
two goods with equal Home and Foreign costs coincide. -/
theorem hoContinuum_crossing_unique {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS z₁ z₂ : ℝ}
    (hmono : StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1))
    (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c wS rS z) (h₁ : z₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : z₂ ∈ Icc (0 : ℝ) 1) (e₁ : c w r z₁ = c wS rS z₁) (e₂ : c w r z₂ = c wS rS z₂) :
    z₁ = z₂ := by
  apply hmono.injOn h₁ h₂
  simp only
  rw [e₁, e₂, div_self (hpos z₁ h₁).ne', div_self (hpos z₂ h₂).ne']

/-- Feenstra pp. 91–92: given the crossing good `z*` (`c(w, r, z*) = c(w*, r*, z*)`) and strict
single crossing, Home is strictly cheaper on `[0, z*)` and Foreign strictly cheaper on
`(z*, 1]`. -/
theorem hoContinuum_specialisation {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS zS : ℝ}
    (hmono : StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1))
    (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c wS rS z) (hzS : zS ∈ Icc (0 : ℝ) 1)
    (eS : c w r zS = c wS rS zS) :
    (∀ z ∈ Icc (0 : ℝ) 1, z < zS → c w r z < c wS rS z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, zS < z → c wS rS z < c w r z) := by
  have h1 : c w r zS / c wS rS zS = 1 := by rw [eS, div_self (hpos zS hzS).ne']
  constructor
  · intro z hz hlt
    have := hmono hz hzS hlt
    simp only [h1] at this
    rwa [div_lt_one (hpos z hz)] at this
  · intro z hz hlt
    have := hmono hzS hz hlt
    simp only [h1] at this
    rwa [one_lt_div (hpos z hz)] at this

/-- A technology with no factor-intensity reversals only in the weak sense: every good has
`a_L = a_K = 1`, so `c(w, r, z) = w + r`. It satisfies `HOContinuumTechnology`. -/
theorem hoContinuumTechnology_uniform :
    HOContinuumTechnology (fun w r _ => w + r) (fun _ _ _ => 1) (fun _ _ _ => 1) where
  hom := by intro z _ x y t _ _ _; ring
  shephard := by
    intro z _ x y _ _
    simpa using (hasDerivAt_id x).add_const y
  euler := by intro z _ x y _ _; ring
  costMin := by intro z _ x y x' y' _ _ _ _; simp
  aL_pos := by intro z _ x y _ _; norm_num
  aK_pos := by intro z _ x y _ _; norm_num
  fir := by intro x y _ _ a _ b _ _; simp

/-- Feenstra p. 91, "the loci C*C* and CC can intersect at most once", is false under the
book's assumption that `a_K/a_L` is merely nondecreasing in `z`: for the uniform technology
`c = w + r` (which satisfies `HOContinuumTechnology`), with `w/r = 1/3 < 3 = w*/r*`, Home and
Foreign costs coincide at every good, and every good has the same labour intensity at both
factor prices, so the strict chain on p. 93 fails as well. Strict monotonicity of `a_K/a_L`
(`hoContinuum_singleCrossing_strict`, `hoContinuum_chain_strict`) is needed. -/
theorem hoContinuum_crossing_unique_printed_false :
    ¬ ∀ (c aL aK : ℝ → ℝ → ℝ → ℝ), HOContinuumTechnology c aL aK → ∀ w r wS rS : ℝ,
      0 < w → 0 < r → 0 < wS → 0 < rS → w / r < wS / rS →
      ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1,
        c w r z₁ = c wS rS z₁ → c w r z₂ = c wS rS z₂ → z₁ = z₂ := by
  intro h
  have := h _ _ _ hoContinuumTechnology_uniform 1 3 3 1 one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) 0 (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Feenstra p. 93: with only weakly no factor-intensity reversals, the strict chain ("a higher
labour/capital ratio") is false: for the uniform technology the Home good `0` and the Foreign
good `1` have the same labour–capital ratio. -/
theorem hoContinuum_chain_strict_printed_false :
    ¬ ∀ (c aL aK : ℝ → ℝ → ℝ → ℝ), HOContinuumTechnology c aL aK → ∀ w r wS rS z z' : ℝ,
      0 < w → 0 < r → 0 < wS → 0 < rS → w / r < wS / rS → z ∈ Icc (0 : ℝ) 1 →
      z' ∈ Icc (0 : ℝ) 1 → z < z' → aL wS rS z' / aK wS rS z' < aL w r z / aK w r z := by
  intro h
  have := h _ _ _ hoContinuumTechnology_uniform 1 3 3 1 0 1 one_pos (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
  norm_num at this

/-- Feenstra p. 91: a country with positive labour must be the (weakly) cheapest producer of
some good. If it produces good `z` only where its cost is no higher than abroad, and its labour
is fully employed, `∫₀¹ a_L y = L > 0`, then some good costs no more there than abroad. -/
theorem hoContinuum_cheapest_somewhere {cOwn cOther aL y : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hprod : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y z → cOwn z ≤ cOther z)
    (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z) (hfull : ∫ z in (0 : ℝ)..1, aL z * y z = L) :
    ∃ z ∈ Icc (0 : ℝ) 1, cOwn z ≤ cOther z := by
  by_contra h
  push Not at h
  have hzero : EqOn (fun z => aL z * y z) (fun _ => (0 : ℝ)) (uIcc 0 1) := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    rcases (hy z hz).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact absurd (hprod z hz h0) (not_le.2 (h z hz))
  rw [intervalIntegral.integral_congr hzero] at hfull
  simp at hfull
  linarith

/-- Feenstra p. 91: the loci `CC` and `C*C*` intersect at least once. If both countries employ
positive labour and each produces a good only where it is the (weakly) cheapest producer, and
the cost difference is continuous in `z`, there is a good `z*` with
`c(w, r, z*) = c(w*, r*, z*)`. -/
theorem hoContinuum_crossing_exists {c : ℝ → ℝ → ℝ → ℝ} {aL aLS y yS : ℝ → ℝ}
    {w r wS rS L LS : ℝ} (hL : 0 < L) (hLS : 0 < LS)
    (hcont : ContinuousOn (fun z => c w r z - c wS rS z) (Icc 0 1))
    (hprod : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y z → c w r z ≤ c wS rS z)
    (hprodS : ∀ z ∈ Icc (0 : ℝ) 1, 0 < yS z → c wS rS z ≤ c w r z)
    (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z) (hyS : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ yS z)
    (hfull : ∫ z in (0 : ℝ)..1, aL z * y z = L)
    (hfullS : ∫ z in (0 : ℝ)..1, aLS z * yS z = LS) :
    ∃ zS ∈ Icc (0 : ℝ) 1, c w r zS = c wS rS zS := by
  obtain ⟨z₁, hz₁, h₁⟩ := hoContinuum_cheapest_somewhere hL hprod hy hfull
  obtain ⟨z₂, hz₂, h₂⟩ := hoContinuum_cheapest_somewhere hLS hprodS hyS hfullS
  have hsub : uIcc z₁ z₂ ⊆ Icc 0 1 := uIcc_subset_Icc hz₁ hz₂
  have hivt := intermediate_value_uIcc (hcont.mono hsub)
  have h0 : (0 : ℝ) ∈ uIcc (c w r z₁ - c wS rS z₁) (c w r z₂ - c wS rS z₂) := by
    rw [mem_uIcc]
    left
    constructor <;> linarith
  obtain ⟨zS, hzS, hval⟩ := hivt h0
  exact ⟨zS, hsub hzS, by simp only at hval; linarith⟩

/-- Non-vacuity of the crossing: Leontief costs at `(w, r) = (1, 3)` and `(w*, r*) = (4, 1)`
(`w/r = 1/3 < 4 = w*/r*`) cross at `z* = 1/2`; Home is cheaper on `[0, 1/2)` and Foreign on
`(1/2, 1]`. -/
theorem hoContinuum_specialisation_instance :
    hoContinuumLeontiefCost 1 3 (1 / 2) = hoContinuumLeontiefCost 4 1 (1 / 2) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, z < 1 / 2 →
        hoContinuumLeontiefCost 1 3 z < hoContinuumLeontiefCost 4 1 z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, 1 / 2 < z →
        hoContinuumLeontiefCost 4 1 z < hoContinuumLeontiefCost 1 3 z) := by
  have eS : hoContinuumLeontiefCost 1 3 (1 / 2) = hoContinuumLeontiefCost 4 1 (1 / 2) := by
    norm_num [hoContinuumLeontiefCost]
  have hmono := hoContinuum_singleCrossing_strict hoContinuumTechnology_leontief
    (fun x y _ _ => hoContinuumTechnology_leontief_strictFIR x y) one_pos
    (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 4) one_pos (by norm_num)
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < hoContinuumLeontiefCost 4 1 z :=
    fun z hz => hoContinuum_cost_pos hoContinuumTechnology_leontief hz (by norm_num) one_pos
  exact ⟨eS, hoContinuum_specialisation hmono hpos (by norm_num) eS⟩

/-! ### Trade: (3.33)–(3.36) -/

/-- Feenstra (3.33), p. 90: the free-trade price of good `z` is the lower of the two unit costs,
`p(z) = min {c(w, r, z), c(w*, r*, z)}`. -/
noncomputable def hoContinuumPrice (c : ℝ → ℝ → ℝ → ℝ) (w r wS rS z : ℝ) : ℝ :=
  min (c w r z) (c wS rS z)

/-- Feenstra (3.33), p. 90: where Home is cheaper, the price is Home's unit cost. -/
theorem equation_3_33_home {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS z : ℝ} (h : c w r z ≤ c wS rS z) :
    hoContinuumPrice c w r wS rS z = c w r z :=
  min_eq_left h

/-- Feenstra (3.33), p. 90: where Foreign is cheaper, the price is Foreign's unit cost. -/
theorem equation_3_33_foreign {c : ℝ → ℝ → ℝ → ℝ} {w r wS rS z : ℝ}
    (h : c wS rS z ≤ c w r z) : hoContinuumPrice c w r wS rS z = c wS rS z :=
  min_eq_right h

/-- Feenstra (3.34a), p. 92, for one good: if Home's unit cost `c_H` is strictly below
Foreign's `c_F`, Foreign produces the good only if its cost does not exceed the price
`min {c_H, c_F}`, and world spending `α I^w` on the good equals its value, then Foreign makes
none of it and Home makes `y = α I^w/c_H`. -/
theorem equation_3_34a {cH cF yH yF a IW : ℝ} (hcH : 0 < cH) (hlt : cH < cF) (hyF : 0 ≤ yF)
    (hprodF : 0 < yF → cF ≤ min cH cF) (hclear : min cH cF * (yH + yF) = a * IW) :
    yH = a * IW / cH ∧ yF = 0 := by
  have hmin : min cH cF = cH := min_eq_left hlt.le
  have hF : yF = 0 := by
    rcases hyF.eq_or_lt with h | h
    · exact h.symm
    · have := hprodF h
      rw [hmin] at this
      linarith
  rw [hmin, hF, add_zero] at hclear
  exact ⟨by rw [← hclear]; field_simp, hF⟩

/-- Feenstra (3.34b), p. 92, for one good: symmetric to `equation_3_34a` with Foreign cheaper. -/
theorem equation_3_34b {cH cF yH yF a IW : ℝ} (hcF : 0 < cF) (hlt : cF < cH) (hyH : 0 ≤ yH)
    (hprodH : 0 < yH → cH ≤ min cH cF) (hclear : min cH cF * (yH + yF) = a * IW) :
    yF = a * IW / cF ∧ yH = 0 := by
  have hmin : min cH cF = cF := min_eq_right hlt.le
  have hH : yH = 0 := by
    rcases hyH.eq_or_lt with h | h
    · exact h.symm
    · have := hprodH h
      rw [hmin] at this
      linarith
  rw [hmin, hH, zero_add] at hclear
  exact ⟨by rw [← hclear]; field_simp, hH⟩

/-- Feenstra (3.33)–(3.34a,b), pp. 90–92: with strict single crossing at `z*`, if each country
produces a good only when its unit cost does not exceed the price (3.33) and world spending
`α(z) I^w` on each good equals its value, then Home specialises in `[0, z*)` with
`y(z) = α(z) I^w/c(w, r, z)` and Foreign in `(z*, 1]` with `y*(z) = α(z) I^w/c(w*, r*, z)`. -/
theorem equation_3_34 {c : ℝ → ℝ → ℝ → ℝ} {α y yS : ℝ → ℝ} {w r wS rS zS IW : ℝ}
    (hmono : StrictMonoOn (fun z => c w r z / c wS rS z) (Icc 0 1))
    (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c w r z) (hposS : ∀ z ∈ Icc (0 : ℝ) 1, 0 < c wS rS z)
    (hzS : zS ∈ Icc (0 : ℝ) 1) (eS : c w r zS = c wS rS zS)
    (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z) (hyS : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ yS z)
    (hprod : ∀ z ∈ Icc (0 : ℝ) 1, 0 < y z → c w r z ≤ hoContinuumPrice c w r wS rS z)
    (hprodS : ∀ z ∈ Icc (0 : ℝ) 1, 0 < yS z → c wS rS z ≤ hoContinuumPrice c w r wS rS z)
    (hclear : ∀ z ∈ Icc (0 : ℝ) 1, hoContinuumPrice c w r wS rS z * (y z + yS z) = α z * IW) :
    (∀ z ∈ Icc (0 : ℝ) 1, z < zS → y z = α z * IW / c w r z ∧ yS z = 0) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, zS < z → yS z = α z * IW / c wS rS z ∧ y z = 0) := by
  obtain ⟨hH, hF⟩ := hoContinuum_specialisation hmono hposS hzS eS
  exact ⟨fun z hz hlt => equation_3_34a (hpos z hz) (hH z hz hlt) (hyS z hz) (hprodS z hz)
      (hclear z hz),
    fun z hz hlt => equation_3_34b (hposS z hz) (hF z hz hlt) (hy z hz) (hprod z hz)
      (hclear z hz)⟩

/-- Feenstra (3.35a), p. 92: if Home makes nothing in `(z*, 1]` and employs `L` and `K`, its
endowment ratio equals the relative labour demand of `[0, z*]`. -/
theorem equation_3_35a {aL aK y : ℝ → ℝ} {L K zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (hy0 : ∀ z ∈ Ioc zS 1, y z = 0)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    L / K = hoContinuumRelDemand aL aK y 0 zS := by
  have hsub1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hsub2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  have hz : ∀ f : ℝ → ℝ, ∫ z in zS..1, f z * y z = 0 := by
    intro f
    rw [intervalIntegral.integral_of_le hzS.2]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hy0 z hz]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iL.mono_set hsub1) (iL.mono_set hsub2),
    hz, add_zero] at hL
  rw [← intervalIntegral.integral_add_adjacent_intervals (iK.mono_set hsub1) (iK.mono_set hsub2),
    hz, add_zero] at hK
  rw [hoContinuumRelDemand, hL, hK]

/-- Feenstra (3.35b), p. 92: if Foreign makes nothing in `[0, z*)` and employs `L*` and `K*`,
its endowment ratio equals the relative labour demand of `[z*, 1]`. -/
theorem equation_3_35b {aL aK y : ℝ → ℝ} {L K zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (hy0 : ∀ z ∈ Ico 0 zS, y z = 0)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    L / K = hoContinuumRelDemand aL aK y zS 1 := by
  have hsub1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hsub2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  have hz : ∀ f : ℝ → ℝ, ∫ z in (0 : ℝ)..zS, f z * y z = 0 := by
    intro f
    rw [intervalIntegral.integral_of_le hzS.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      simp [hy0 z (Ioo_subset_Ico_self hz)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iL.mono_set hsub1) (iL.mono_set hsub2),
    hz, zero_add] at hL
  rw [← intervalIntegral.integral_add_adjacent_intervals (iK.mono_set hsub1) (iK.mono_set hsub2),
    hz, zero_add] at hK
  rw [hoContinuumRelDemand, hL, hK]

/-- Feenstra p. 92: substituting (3.34a) into (3.35a), world income `I^w ≠ 0` cancels: the
relative labour demand `D(z*)` of Figure 3.11 is `∫ a_L α/c / ∫ a_K α/c`, which depends only on
Home factor prices and `z*`. -/
theorem hoContinuum_relDemand_scale {aL aK α c : ℝ → ℝ} {IW a b : ℝ} (hIW : IW ≠ 0) :
    hoContinuumRelDemand aL aK (fun z => α z * IW / c z) a b =
      hoContinuumRelDemand aL aK (fun z => α z / c z) a b := by
  unfold hoContinuumRelDemand
  have e1 : (fun z => aL z * (α z * IW / c z)) = fun z => IW * (aL z * (α z / c z)) := by
    funext z; ring
  have e2 : (fun z => aK z * (α z * IW / c z)) = fun z => IW * (aK z * (α z / c z)) := by
    funext z; ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ hIW]

/-- Feenstra Figure 3.11, p. 93: at given factor prices, Home's relative labour demand
`D(z*) = ∫₀^{z*} a_L y / ∫₀^{z*} a_K y` is nonincreasing in `z*`: with no factor-intensity
reversals (`a_L/a_K` nonincreasing in `z`), extending the range adds more capital-intensive
goods. -/
theorem figure_3_11_antitone {aL aK y : ℝ → ℝ} {z₁ z₂ : ℝ} (h0 : 0 ≤ z₁) (h12 : z₁ ≤ z₂)
    (h2 : z₂ ≤ 1) (hratio : AntitoneOn (fun z => aL z / aK z) (Icc 0 1))
    (haK : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aK z) (hy : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y z)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hB1 : 0 < ∫ z in (0 : ℝ)..z₁, aK z * y z) :
    hoContinuumRelDemand aL aK y 0 z₂ ≤ hoContinuumRelDemand aL aK y 0 z₁ := by
  have hU : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hs1 : uIcc 0 z₁ ⊆ uIcc (0 : ℝ) 1 := by
    rw [hU, uIcc_of_le h0]; exact Icc_subset_Icc le_rfl (h12.trans h2)
  have hs2 : uIcc z₁ z₂ ⊆ uIcc (0 : ℝ) 1 := by
    rw [hU, uIcc_of_le h12]; exact Icc_subset_Icc h0 h2
  have hz₁ : z₁ ∈ Icc (0 : ℝ) 1 := ⟨h0, h12.trans h2⟩
  set ρ := aL z₁ / aK z₁
  have hlow : ∀ z ∈ Icc 0 z₁, ρ * (aK z * y z) ≤ aL z * y z := by
    intro z hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hz₁.2⟩
    have hr : ρ ≤ aL z / aK z := hratio hzI hz₁ hz.2
    rw [le_div_iff₀ (haK z hzI)] at hr
    have := mul_le_mul_of_nonneg_right hr (hy z hzI)
    linarith
  have hhigh : ∀ z ∈ Icc z₁ z₂, aL z * y z ≤ ρ * (aK z * y z) := by
    intro z hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hz.1, hz.2.trans h2⟩
    have hr : aL z / aK z ≤ ρ := hratio hz₁ hzI hz.1
    rw [div_le_iff₀ (haK z hzI)] at hr
    have := mul_le_mul_of_nonneg_right hr (hy z hzI)
    linarith
  have A1 := intervalIntegral.integral_mono_on h0 ((iK.mono_set hs1).const_mul ρ)
    (iL.mono_set hs1) hlow
  have A2 := intervalIntegral.integral_mono_on h12 (iL.mono_set hs2)
    ((iK.mono_set hs2).const_mul ρ) hhigh
  rw [intervalIntegral.integral_const_mul] at A1 A2
  have hB2 : 0 ≤ ∫ z in z₁..z₂, aK z * y z := intervalIntegral.integral_nonneg h12 fun z hz =>
    mul_nonneg (haK z ⟨h0.trans hz.1, hz.2.trans h2⟩).le (hy z ⟨h0.trans hz.1, hz.2.trans h2⟩)
  unfold hoContinuumRelDemand
  rw [← intervalIntegral.integral_add_adjacent_intervals (iL.mono_set hs1) (iL.mono_set hs2),
    ← intervalIntegral.integral_add_adjacent_intervals (iK.mono_set hs1) (iK.mono_set hs2)]
  rw [div_le_div_iff₀ (by linarith) hB1]
  nlinarith [mul_le_mul_of_nonneg_right A2 hB1.le, mul_le_mul_of_nonneg_right A1 hB2]

/-- Feenstra p. 92: by Euler's identity `c = w a_L + r a_K` and full employment, the value of a
country's output at unit cost equals its income: `∫₀¹ c y = wL + rK`. -/
theorem hoContinuum_income_eq_output_value {c aL aK y : ℝ → ℝ} {w r L K : ℝ}
    (heuler : ∀ z ∈ Icc (0 : ℝ) 1, c z = w * aL z + r * aK z)
    (iL : IntervalIntegrable (fun z => aL z * y z) MeasureTheory.volume 0 1)
    (iK : IntervalIntegrable (fun z => aK z * y z) MeasureTheory.volume 0 1)
    (hL : ∫ z in (0 : ℝ)..1, aL z * y z = L) (hK : ∫ z in (0 : ℝ)..1, aK z * y z = K) :
    ∫ z in (0 : ℝ)..1, c z * y z = w * L + r * K := by
  have e : EqOn (fun z => c z * y z) (fun z => w * (aL z * y z) + r * (aK z * y z))
      (uIcc 0 1) := by
    intro z hz
    rw [uIcc_of_le zero_le_one] at hz
    simp only [heuler z hz]
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add (iL.const_mul w)
    (iK.const_mul r), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hL, hK]

/-- Feenstra (3.36), p. 92: with `∫₀¹ α = 1`, trade balance
`∫_{z*}^1 α(z)(wL + rK) = ∫₀^{z*} α(z)(w*L* + r*K*)` (Home imports equal Home exports) is
equivalent to Home income being the world spending on Home's goods,
`wL + rK = (∫₀^{z*} α)(wL + rK + w*L* + r*K*)`. -/
theorem equation_3_36_iff {α : ℝ → ℝ} {I IS zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (iα : IntervalIntegrable α MeasureTheory.volume 0 1) (hα : ∫ z in (0 : ℝ)..1, α z = 1) :
    (∫ z in zS..1, α z * I) = (∫ z in (0 : ℝ)..zS, α z * IS) ↔
      I = (∫ z in (0 : ℝ)..zS, α z) * (I + IS) := by
  have hs1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hs2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (iα.mono_set hs1)
    (iα.mono_set hs2)
  rw [hα] at hsplit
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  set A := ∫ z in (0 : ℝ)..zS, α z
  have hB : ∫ z in zS..1, α z = 1 - A := by linarith
  rw [hB]
  constructor <;> intro h <;> linarith

/-- Feenstra (3.36), p. 92, derived: if Home's output is valued at unit cost (income
`I = ∫₀¹ c y`, `hoContinuum_income_eq_output_value`), Home makes nothing in `(z*, 1]`, and on
`[0, z*)` the value of its output is world spending `α(z)(I + I*)` (3.34a), then trade is
balanced as in (3.36). -/
theorem equation_3_36 {α c y : ℝ → ℝ} {I IS zS : ℝ} (hzS : zS ∈ Icc (0 : ℝ) 1)
    (iα : IntervalIntegrable α MeasureTheory.volume 0 1) (hα : ∫ z in (0 : ℝ)..1, α z = 1)
    (icy : IntervalIntegrable (fun z => c z * y z) MeasureTheory.volume 0 1)
    (hinc : ∫ z in (0 : ℝ)..1, c z * y z = I) (hy0 : ∀ z ∈ Ioc zS 1, y z = 0)
    (hout : ∀ z ∈ Ico 0 zS, c z * y z = α z * (I + IS)) :
    (∫ z in zS..1, α z * I) = (∫ z in (0 : ℝ)..zS, α z * IS) := by
  rw [equation_3_36_iff hzS iα hα]
  have hs1 : uIcc 0 zS ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS)
  have hs2 : uIcc zS 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hzS) right_mem_uIcc
  rw [← intervalIntegral.integral_add_adjacent_intervals (icy.mono_set hs1) (icy.mono_set hs2)]
    at hinc
  have h2 : ∫ z in zS..1, c z * y z = 0 := by
    rw [intervalIntegral.integral_of_le hzS.2]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hy0 z hz]
  have h1 : ∫ z in (0 : ℝ)..zS, c z * y z = ∫ z in (0 : ℝ)..zS, α z * (I + IS) := by
    rw [intervalIntegral.integral_of_le hzS.1, intervalIntegral.integral_of_le hzS.1,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz =>
      hout z (Ioo_subset_Ico_self hz)
  rw [h2, add_zero, h1, intervalIntegral.integral_mul_const] at hinc
  exact hinc.symm

/-! ### The chain of factor intensities (p. 93) -/

/-- Feenstra p. 93 (substitution step): cost minimisation at both factor prices implies that,
for each good, the country with the lower wage–rental ratio uses the higher labour–capital
ratio: `a_L/a_K` at `(w*, r*)` is at most `a_L/a_K` at `(w, r)` when `w/r < w*/r*`. -/
theorem hoContinuum_labourIntensity_le {c aL aK : ℝ → ℝ → ℝ → ℝ}
    (T : HOContinuumTechnology c aL aK) {w r wS rS z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hw : 0 < w)
    (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS) (hω : w / r < wS / rS) :
    aL wS rS z / aK wS rS z ≤ aL w r z / aK w r z := by
  have m1 := T.costMin z hz wS rS w r hwS hrS hw hr
  have m2 := T.costMin z hz w r wS rS hw hr hwS hrS
  rw [T.euler z hz w r hw hr] at m1
  rw [T.euler z hz wS rS hwS hrS] at m2
  rw [div_lt_div_iff₀ hr hrS] at hω
  have hK := T.aK_pos z hz w r hw hr
  have hKS := T.aK_pos z hz wS rS hwS hrS
  have hLS := T.aL_pos z hz wS rS hwS hrS
  have hx : aL wS rS z ≤ aL w r z := by nlinarith
  have hy : aK w r z ≤ aK wS rS z := by nlinarith
  rw [div_le_div_iff₀ hKS hK]
  nlinarith

/-- Feenstra p. 93, the **chain of factor intensities**: with no factor-intensity reversals and
`w/r < w*/r*`, every good `z < z*` (made at Home) is at least as labour intensive as every good
`z' > z*` (made abroad): `a_L/a_K(w*, r*, z') ≤ a_L/a_K(w, r, z)`. -/
theorem hoContinuum_chain {c aL aK : ℝ → ℝ → ℝ → ℝ} (T : HOContinuumTechnology c aL aK)
    {w r wS rS zS z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1) (hlt : z < zS)
    (hlt' : zS < z') (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS)
    (hω : w / r < wS / rS) :
    aL wS rS z' / aK wS rS z' ≤ aL w r z / aK w r z := by
  refine le_trans ?_ (hoContinuum_labourIntensity_le T hz hw hr hwS hrS hω)
  have hf := T.fir wS rS hwS hrS hz hz' (hlt.trans hlt').le
  simp only at hf
  rw [← inv_div, ← inv_div (aK wS rS z)]
  exact inv_anti₀ (div_pos (T.aK_pos z hz wS rS hwS hrS) (T.aL_pos z hz wS rS hwS hrS)) hf

/-- Feenstra p. 93, the chain of factor intensities, strict form (the book's "higher"): with
strictly no factor-intensity reversals, every Home good is strictly more labour intensive than
every Foreign good. -/
theorem hoContinuum_chain_strict {c aL aK : ℝ → ℝ → ℝ → ℝ} (T : HOContinuumTechnology c aL aK)
    (hFIR : ∀ x y : ℝ, 0 < x → 0 < y → StrictMonoOn (fun z => aK x y z / aL x y z) (Icc 0 1))
    {w r wS rS zS z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1) (hlt : z < zS)
    (hlt' : zS < z') (hw : 0 < w) (hr : 0 < r) (hwS : 0 < wS) (hrS : 0 < rS)
    (hω : w / r < wS / rS) :
    aL wS rS z' / aK wS rS z' < aL w r z / aK w r z := by
  refine lt_of_lt_of_le ?_ (hoContinuum_labourIntensity_le T hz hw hr hwS hrS hω)
  have hf := hFIR wS rS hwS hrS hz hz' (hlt.trans hlt')
  simp only at hf
  rw [← inv_div, ← inv_div (aK wS rS z)]
  exact inv_strictAnti₀ (div_pos (T.aK_pos z hz wS rS hwS hrS) (T.aL_pos z hz wS rS hwS hrS)) hf

end Feenstra.ManyGoodsFactors
