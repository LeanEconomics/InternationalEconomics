/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.BorderEffects
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The nonsymmetric CES function and the Sato–Vartia index

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 363–364, (10.41)–(10.44).

* `varietyOutput` is the nonsymmetric CES production function (10.41),
  `y = (Σᵢ aᵢ xᵢ^{(σ−1)/σ})^{σ/(σ−1)}`, and `varietyUnitCost` its unit-cost function (10.42),
  `c(p, I) = (Σ_{i∈I} bᵢ pᵢ^{1−σ})^{1/(1−σ)}`, defined over any finite set `I` of inputs.
* `equation_10_42`: with `bᵢ = aᵢ^σ`, `c(p)` is the unit cost dual to (10.41): no bundle costing
  at most `Y` produces more than `Y/c(p)`, and the Shephard bundle `xᵢ = bᵢ(pᵢ/c)^{−σ}(Y/c)` costs
  exactly `Y` and produces exactly `Y/c(p)`. Proved by a change of variables from the CES
  utility-maximisation results of Chapter 5 (`equation_5_24`, `equation_5_25`).
* `varietyUnitCost_hasDerivAt`: Shephard's lemma for (10.42),
  `∂c/∂pᵢ = bᵢ (pᵢ/c)^{−σ}`, so the book's cost-minimising demands `xᵢ = y ∂c/∂pᵢ` are the
  bundles used below.
* `satoVartiaLogMean` is the logarithmic mean `L(a, b) = (a − b)/(ln a − ln b)`, with
  `L(a, a) = a`;
  `satoVartiaLogMean_mul_log_sub`: `L(a, b)(ln a − ln b) = a − b`; it is positive, symmetric and
  lies between `a` and `b` (`satoVartiaLogMean_mem_Icc`), as claimed on p. 364.
* `varietyShare_of_costMin`: at cost-minimising demands the expenditure shares are
  `bᵢ pᵢ^{1−σ} / Σⱼ bⱼ pⱼ^{1−σ}`, whatever the output level.
* `satoVartiaWeight_sum`: the weights (10.44) sum to one.
* `satoVartia`: **Sato (1976) / Vartia (1976) theorem** (10.43)–(10.44): with a fixed set of
  inputs and cost-minimising purchases in both periods, `c(pₜ, I)/c(pₜ₋₁, I) = P_SV`, the geometric
  mean of price ratios with logarithmic-mean weights (`satoVartia_of_scaled` is the form with
  demands proportional to `bᵢ pᵢ^{−σ}`, used again for the new-goods theorem).
* `satoVartia_instance`: a two-input instance with distinct shares (non-vacuity).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Finset

variable {ι : Type*}

/-- The logarithmic mean (Feenstra, p. 364): `L(a, b) = (a − b)/(ln a − ln b)` for `a ≠ b`, and
its limit `L(a, a) = a` on the diagonal. -/
noncomputable def satoVartiaLogMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- Feenstra, (10.41), p. 363: the nonsymmetric CES production function
`y = (Σᵢ aᵢ xᵢ^{(σ−1)/σ})^{σ/(σ−1)}` over a finite set of inputs. -/
noncomputable def varietyOutput [Fintype ι] (a : ι → ℝ) (σ : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, a i * x i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Feenstra, (10.42), p. 363: the CES unit-cost function over the input set `I`,
`c(p, I) = (Σ_{i∈I} bᵢ pᵢ^{1−σ})^{1/(1−σ)}`. -/
noncomputable def varietyUnitCost (b p : ι → ℝ) (σ : ℝ) (I : Finset ι) : ℝ :=
  (∑ i ∈ I, b i * p i ^ (1 - σ)) ^ (1 / (1 - σ))

/-- The expenditure share `sᵢ(I) = pᵢxᵢ / Σ_{j∈I} pⱼxⱼ` (Feenstra, p. 364). -/
noncomputable def varietyShare (p x : ι → ℝ) (I : Finset ι) (i : ι) : ℝ :=
  p i * x i / ∑ j ∈ I, p j * x j

/-- The Sato–Vartia weights (10.44), p. 364: normalised logarithmic means of the two periods'
expenditure shares. -/
noncomputable def satoVartiaWeight (p₀ p₁ x₀ x₁ : ι → ℝ) (I : Finset ι) (i : ι) : ℝ :=
  satoVartiaLogMean (varietyShare p₁ x₁ I i) (varietyShare p₀ x₀ I i) /
    ∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j)

/-- The Sato–Vartia price index `P_SV(pₜ₋₁, pₜ, xₜ₋₁, xₜ, I) = ∏_{i∈I} (pᵢₜ/pᵢₜ₋₁)^{wᵢ(I)}`
(10.43), p. 364. -/
noncomputable def satoVartiaIndex (p₀ p₁ x₀ x₁ : ι → ℝ) (I : Finset ι) : ℝ :=
  ∏ i ∈ I, (p₁ i / p₀ i) ^ satoVartiaWeight p₀ p₁ x₀ x₁ I i

/-- The logarithmic mean on the diagonal. -/
lemma satoVartiaLogMean_self (a : ℝ) : satoVartiaLogMean a a = a := by
  simp [satoVartiaLogMean]

/-- The logarithmic mean is symmetric. -/
lemma satoVartiaLogMean_comm (a b : ℝ) : satoVartiaLogMean a b = satoVartiaLogMean b a := by
  unfold satoVartiaLogMean
  by_cases h : a = b
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]
    rw [ ← neg_sub b a, ← neg_sub (Real.log b), neg_div_neg_eq]

/-- For distinct positive numbers the logarithms differ. -/
lemma satoVartia_log_sub_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    Real.log a - Real.log b ≠ 0 := by
  intro h0
  exact h (Real.log_injOn_pos (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb) (sub_eq_zero.1 h0))

/-- The key identity of the logarithmic mean: `L(a, b)(ln a − ln b) = a − b` for `a, b > 0`. -/
lemma satoVartiaLogMean_mul_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    satoVartiaLogMean a b * (Real.log a - Real.log b) = a - b := by
  unfold satoVartiaLogMean
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ite_false]
    rw [div_mul_cancel₀ _ (satoVartia_log_sub_ne ha hb h)]

/-- Feenstra, p. 364: the logarithmic mean lies between its two arguments. -/
theorem satoVartiaLogMean_mem_Icc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ satoVartiaLogMean a b ∧ satoVartiaLogMean a b ≤ max a b := by
  -- the case `b < a`; the other follows by symmetry
  have key : ∀ {u v : ℝ}, 0 < u → 0 < v → v < u →
      v ≤ satoVartiaLogMean u v ∧ satoVartiaLogMean u v ≤ u := by
    intro u v hu hv hvu
    have hne : u ≠ v := ne_of_gt hvu
    have hlog : 0 < Real.log u - Real.log v := sub_pos.2 (Real.log_lt_log hv hvu)
    have hq : 0 < u / v := div_pos hu hv
    have e : Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu.ne' hv.ne').symm
    unfold satoVartiaLogMean
    simp only [hne, ite_false]
    constructor
    · rw [le_div_iff₀ hlog, e]
      have h1 := Real.log_le_sub_one_of_pos hq
      have h2 : v * (u / v - 1) = u - v := by field_simp
      nlinarith [h1, h2]
    · rw [div_le_iff₀ hlog, e]
      have h1 := Real.one_sub_inv_le_log_of_pos hq
      have h2 : u * (1 - (u / v)⁻¹) = u - v := by field_simp
      nlinarith [h1, h2]
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨h1, h2⟩ := key hb ha h
    rw [satoVartiaLogMean_comm, min_eq_left h.le, max_eq_right h.le]
    exact ⟨h1, h2⟩
  · subst h; simp [satoVartiaLogMean_self]
  · obtain ⟨h1, h2⟩ := key ha hb h
    rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨h1, h2⟩

/-- The logarithmic mean of two positive numbers is positive. -/
lemma satoVartiaLogMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < satoVartiaLogMean a b :=
  lt_of_lt_of_le (lt_min ha hb) (satoVartiaLogMean_mem_Icc ha hb).1

/-- The unit cost (10.42) over all inputs is the Chapter 5 CES price index (5.25) with
weights `bᵢ`. -/
lemma varietyUnitCost_univ [Fintype ι] (b p : ι → ℝ) (σ : ℝ) :
    varietyUnitCost b p σ univ = Feenstra.GravityIncreasingReturns.borderPriceIndex b p σ := rfl

/-- `c(p, I)^{1−σ} = Σ_{i∈I} bᵢ pᵢ^{1−σ}` for a positive sum and `σ ≠ 1`. -/
lemma varietyUnitCost_rpow {b p : ι → ℝ} {σ : ℝ} {I : Finset ι}
    (hS : 0 < ∑ i ∈ I, b i * p i ^ (1 - σ)) (hσ : σ ≠ 1) :
    varietyUnitCost b p σ I ^ (1 - σ) = ∑ i ∈ I, b i * p i ^ (1 - σ) := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [varietyUnitCost, ← rpow_mul hS.le, one_div, inv_mul_cancel₀ h1, rpow_one]

/-- The CES cost sum is positive on a nonempty set with positive weights and prices. -/
lemma varietyCostSum_pos {b p : ι → ℝ} {σ : ℝ} {I : Finset ι} (hI : I.Nonempty)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) :
    0 < ∑ i ∈ I, b i * p i ^ (1 - σ) :=
  sum_pos (fun i hi => mul_pos (hb i hi) (rpow_pos_of_pos (hp i hi) _)) hI

/-- The unit cost (10.42) is positive. -/
lemma varietyUnitCost_pos {b p : ι → ℝ} {σ : ℝ} {I : Finset ι} (hI : I.Nonempty)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) : 0 < varietyUnitCost b p σ I :=
  rpow_pos_of_pos (varietyCostSum_pos hI hb hp) _

/-- Feenstra, p. 363: Shephard's lemma for the unit cost (10.42),
`∂c(p, I)/∂pᵢ = bᵢ (pᵢ/c(p, I))^{−σ}` for `i ∈ I`, positive prices and weights, `σ ≠ 1`. -/
theorem varietyUnitCost_hasDerivAt [DecidableEq ι] {b p : ι → ℝ} {σ : ℝ} {I : Finset ι}
    {i : ι} (hi : i ∈ I) (hb : ∀ j ∈ I, 0 < b j) (hp : ∀ j ∈ I, 0 < p j) (hσ : σ ≠ 1) :
    HasDerivAt (fun q => varietyUnitCost b (Function.update p i q) σ I)
      (b i * (p i / varietyUnitCost b p σ I) ^ (-σ)) (p i) := by
  have hpi := hp i hi
  have hS := varietyCostSum_pos (σ := σ) ⟨i, hi⟩ hb hp
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  -- derivative of the inner sum
  have hsum : HasDerivAt (fun q => ∑ j ∈ I, b j * Function.update p i q j ^ (1 - σ))
      (∑ j ∈ I, if j = i then b i * ((1 - σ) * p i ^ (1 - σ - 1)) else 0) (p i) := by
    apply HasDerivAt.fun_sum
    intro j _
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      simp only [Function.update_self]
      exact (hasDerivAt_id (p j)).rpow_const (Or.inl hpi.ne') |>.const_mul (b j) |>.congr_deriv
        (by simp)
    · simp only [hj, ite_false]
      simp only [Function.update_of_ne hj]
      exact hasDerivAt_const _ _
  simp only [sum_ite_eq' I i, hi, ite_true] at hsum
  have hval : ∑ j ∈ I, b j * Function.update p i (p i) j ^ (1 - σ) =
      ∑ j ∈ I, b j * p j ^ (1 - σ) := by rw [Function.update_eq_self]
  have hout := hsum.rpow_const (p := 1 / (1 - σ)) (Or.inl (by rw [hval]; exact hS.ne'))
  rw [hval] at hout
  refine hout.congr_deriv ?_
  -- algebra: `bᵢ(1−σ)pᵢ^{−σ} (1/(1−σ)) S^{1/(1−σ)−1} = bᵢ (pᵢ/c)^{−σ}`
  have hc : 0 < varietyUnitCost b p σ I := rpow_pos_of_pos hS _
  rw [div_rpow hpi.le hc.le, rpow_neg hc.le, varietyUnitCost, ← rpow_mul hS.le,
    show 1 - σ - 1 = -σ by ring]
  have e : 1 / (1 - σ) - 1 = σ * (1 / (1 - σ)) := by field_simp; ring
  rw [e, div_inv_eq_mul, mul_comm (1 / (1 - σ)) σ]
  field_simp

/-- `q · q^{−σ} = q^{1−σ}` for `q > 0`. -/
lemma satoVartia_mul_rpow_neg {q : ℝ} (hq : 0 < q) (σ : ℝ) : q * q ^ (-σ) = q ^ (1 - σ) := by
  rw [sub_eq_add_neg, rpow_add hq, rpow_one]

/-- At demands proportional to `bᵢ pᵢ^{−σ}` (cost-minimising demands at any output level), the
expenditure shares are `sᵢ(I) = bᵢ pᵢ^{1−σ} / Σ_{j∈I} bⱼ pⱼ^{1−σ}`. -/
lemma varietyShare_of_scaled {b p x : ι → ℝ} {σ k : ℝ} {I : Finset ι} (hk : 0 < k)
    (hp : ∀ i ∈ I, 0 < p i) (hx : ∀ i ∈ I, x i = k * b i * p i ^ (-σ)) {i : ι} (hi : i ∈ I) :
    varietyShare p x I i = b i * p i ^ (1 - σ) / ∑ j ∈ I, b j * p j ^ (1 - σ) := by
  have e : ∀ j ∈ I, p j * x j = k * (b j * p j ^ (1 - σ)) := by
    intro j hj
    rw [hx j hj, ← satoVartia_mul_rpow_neg (hp j hj)]
    ring
  rw [varietyShare, sum_congr rfl e, ← mul_sum, e i hi, mul_div_mul_left _ _ hk.ne']

/-- Feenstra, p. 363: cost-minimising demands `xᵢ = y ∂c/∂pᵢ = y bᵢ(pᵢ/c)^{−σ}` are proportional
to `bᵢ pᵢ^{−σ}`, with factor `y c^σ`. -/
lemma varietyDemand_scaled {b p : ι → ℝ} {σ y : ℝ} {I : Finset ι} (hI : I.Nonempty)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) {i : ι} (hi : i ∈ I) :
    y * (b i * (p i / varietyUnitCost b p σ I) ^ (-σ)) =
      (y * varietyUnitCost b p σ I ^ σ) * b i * p i ^ (-σ) := by
  have hc := varietyUnitCost_pos (σ := σ) hI hb hp
  rw [div_rpow (hp i hi).le hc.le, rpow_neg hc.le]
  field_simp

/-- Shares at cost-minimising demands are positive. -/
lemma varietyShare_pos_of_scaled {b p x : ι → ℝ} {σ k : ℝ} {I : Finset ι} (hk : 0 < k)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) (hx : ∀ i ∈ I, x i = k * b i * p i ^ (-σ))
    {i : ι} (hi : i ∈ I) : 0 < varietyShare p x I i := by
  rw [varietyShare_of_scaled hk hp hx hi]
  exact div_pos (mul_pos (hb i hi) (rpow_pos_of_pos (hp i hi) _))
    (varietyCostSum_pos ⟨i, hi⟩ hb hp)

/-- Expenditure shares over `I` sum to one when spending on `I` is nonzero. -/
lemma varietyShare_sum {p x : ι → ℝ} {I : Finset ι} (h : ∑ j ∈ I, p j * x j ≠ 0) :
    ∑ i ∈ I, varietyShare p x I i = 1 := by
  unfold varietyShare
  rw [← sum_div, div_self h]

/-- The sum of the logarithmic means of positive shares is positive. -/
lemma satoVartia_logMeanSum_pos {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι} (hI : I.Nonempty)
    (h₀ : ∀ i ∈ I, 0 < varietyShare p₀ x₀ I i) (h₁ : ∀ i ∈ I, 0 < varietyShare p₁ x₁ I i) :
    0 < ∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j) :=
  sum_pos (fun j hj => satoVartiaLogMean_pos (h₁ j hj) (h₀ j hj)) hI

/-- Feenstra, p. 364: the Sato–Vartia weights (10.44) sum to one. -/
theorem satoVartiaWeight_sum {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι} (hI : I.Nonempty)
    (h₀ : ∀ i ∈ I, 0 < varietyShare p₀ x₀ I i) (h₁ : ∀ i ∈ I, 0 < varietyShare p₁ x₁ I i) :
    ∑ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i = 1 := by
  unfold satoVartiaWeight
  rw [← sum_div, div_self (satoVartia_logMeanSum_pos hI h₀ h₁).ne']

/-- The log-mean-weighted sum of log share changes vanishes:
`Σᵢ wᵢ (ln sᵢₜ − ln sᵢₜ₋₁) = 0`, because `L(a, b)(ln a − ln b) = a − b` and shares sum to one. -/
lemma satoVartia_weighted_logShare {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι}
    (h₀ : ∀ i ∈ I, 0 < varietyShare p₀ x₀ I i) (h₁ : ∀ i ∈ I, 0 < varietyShare p₁ x₁ I i)
    (hE₀ : ∑ j ∈ I, p₀ j * x₀ j ≠ 0) (hE₁ : ∑ j ∈ I, p₁ j * x₁ j ≠ 0) :
    ∑ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i *
      (Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i)) = 0 := by
  unfold satoVartiaWeight
  have e : ∀ i ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I i) (varietyShare p₀ x₀ I i) /
      (∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j)) *
      (Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i)) =
      (varietyShare p₁ x₁ I i - varietyShare p₀ x₀ I i) /
        ∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j) := by
    intro i hi
    rw [div_mul_eq_mul_div, satoVartiaLogMean_mul_log_sub (h₁ i hi) (h₀ i hi)]
  rw [sum_congr rfl e, ← sum_div, sum_sub_distrib, varietyShare_sum hE₁, varietyShare_sum hE₀,
    sub_self, zero_div]

/-- Feenstra, **Sato (1976) / Vartia (1976) theorem**, (10.43)–(10.44), p. 364, in the form
with purchases proportional to `bᵢ pᵢ^{−σ}` in each period (cost-minimising demands at any
output levels `k₀, k₁`): `c(p₁, I)/c(p₀, I) = P_SV(p₀, p₁, x₀, x₁, I)`. -/
theorem satoVartia_of_scaled {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ k₀ k₁ : ℝ} {I : Finset ι}
    (hI : I.Nonempty) (hb : ∀ i ∈ I, 0 < b i) (hp₀ : ∀ i ∈ I, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I, 0 < p₁ i) (hσ : σ ≠ 1) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hx₀ : ∀ i ∈ I, x₀ i = k₀ * b i * p₀ i ^ (-σ))
    (hx₁ : ∀ i ∈ I, x₁ i = k₁ * b i * p₁ i ^ (-σ)) :
    varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I = satoVartiaIndex p₀ p₁ x₀ x₁ I := by
  have h1σ : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hS₀ := varietyCostSum_pos (σ := σ) hI hb hp₀
  have hS₁ := varietyCostSum_pos (σ := σ) hI hb hp₁
  have hs₀ := fun i (hi : i ∈ I) => varietyShare_pos_of_scaled hk₀ hb hp₀ hx₀ hi
  have hs₁ := fun i (hi : i ∈ I) => varietyShare_pos_of_scaled hk₁ hb hp₁ hx₁ hi
  have hE : ∀ {p x : ι → ℝ} {k : ℝ}, 0 < k → (∀ i ∈ I, 0 < p i) →
      (∀ i ∈ I, x i = k * b i * p i ^ (-σ)) → ∑ j ∈ I, p j * x j ≠ 0 := by
    intro p x k hk hp hx
    refine (sum_pos (fun j hj => ?_) hI).ne'
    rw [hx j hj]
    exact mul_pos (hp j hj) (mul_pos (mul_pos hk (hb j hj)) (rpow_pos_of_pos (hp j hj) _))
  have hc₀ := varietyUnitCost_pos (σ := σ) hI hb hp₀
  have hc₁ := varietyUnitCost_pos (σ := σ) hI hb hp₁
  have hlhs : 0 < varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I := div_pos hc₁ hc₀
  have hrhs : 0 < satoVartiaIndex p₀ p₁ x₀ x₁ I :=
    prod_pos fun i hi => rpow_pos_of_pos (div_pos (hp₁ i hi) (hp₀ i hi)) _
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hlhs) (Set.mem_Ioi.2 hrhs) ?_
  -- log of the unit-cost ratio
  have hL : Real.log (varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I) =
      (1 / (1 - σ)) * (Real.log (∑ i ∈ I, b i * p₁ i ^ (1 - σ)) -
        Real.log (∑ i ∈ I, b i * p₀ i ^ (1 - σ))) := by
    rw [Real.log_div hc₁.ne' hc₀.ne', varietyUnitCost, varietyUnitCost, Real.log_rpow hS₁,
      Real.log_rpow hS₀]
    ring
  -- log price ratios in terms of log share changes
  have hlogp : ∀ i ∈ I, Real.log (p₁ i / p₀ i) = (1 / (1 - σ)) *
      ((Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i)) +
        (Real.log (∑ i ∈ I, b i * p₁ i ^ (1 - σ)) -
          Real.log (∑ i ∈ I, b i * p₀ i ^ (1 - σ)))) := by
    intro i hi
    rw [varietyShare_of_scaled hk₁ hp₁ hx₁ hi, varietyShare_of_scaled hk₀ hp₀ hx₀ hi,
      Real.log_div (mul_pos (hb i hi) (rpow_pos_of_pos (hp₁ i hi) _)).ne' hS₁.ne',
      Real.log_div (mul_pos (hb i hi) (rpow_pos_of_pos (hp₀ i hi) _)).ne' hS₀.ne',
      Real.log_mul (hb i hi).ne' (rpow_pos_of_pos (hp₁ i hi) _).ne',
      Real.log_mul (hb i hi).ne' (rpow_pos_of_pos (hp₀ i hi) _).ne',
      Real.log_rpow (hp₁ i hi), Real.log_rpow (hp₀ i hi),
      Real.log_div (hp₁ i hi).ne' (hp₀ i hi).ne']
    field_simp
    ring
  have hR : Real.log (satoVartiaIndex p₀ p₁ x₀ x₁ I) =
      ∑ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i * Real.log (p₁ i / p₀ i) := by
    unfold satoVartiaIndex
    rw [Real.log_prod (fun i hi => (rpow_pos_of_pos (div_pos (hp₁ i hi) (hp₀ i hi)) _).ne')]
    exact sum_congr rfl fun i hi => Real.log_rpow (div_pos (hp₁ i hi) (hp₀ i hi)) _
  have hw := satoVartiaWeight_sum hI hs₀ hs₁
  have h0 := satoVartia_weighted_logShare hs₀ hs₁ (hE hk₀ hp₀ hx₀) (hE hk₁ hp₁ hx₁)
  have e : ∀ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i * Real.log (p₁ i / p₀ i) =
      (1 / (1 - σ)) * (satoVartiaWeight p₀ p₁ x₀ x₁ I i *
        (Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i))) +
      (1 / (1 - σ)) * (Real.log (∑ i ∈ I, b i * p₁ i ^ (1 - σ)) -
          Real.log (∑ i ∈ I, b i * p₀ i ^ (1 - σ))) * satoVartiaWeight p₀ p₁ x₀ x₁ I i := by
    intro i hi; rw [hlogp i hi]; ring
  rw [hL, hR]
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, h0, hw]
  ring

/-- Feenstra, **Sato (1976) / Vartia (1976) theorem**, (10.43)–(10.44), p. 364: if the set of
inputs is fixed at `I` and purchases are cost minimising in both periods,
`xᵢₜ = yₜ ∂c(pₜ, I)/∂pᵢₜ = yₜ bᵢ (pᵢₜ/c(pₜ, I))^{−σ}` (Shephard's lemma,
`varietyUnitCost_hasDerivAt`), then the ratio of CES unit costs equals the Sato–Vartia index:
`c(pₜ, I)/c(pₜ₋₁, I) = Π_{i∈I} (pᵢₜ/pᵢₜ₋₁)^{wᵢ(I)}` with the log-mean weights (10.44). -/
theorem satoVartia {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I : Finset ι}
    (hI : I.Nonempty) (hb : ∀ i ∈ I, 0 < b i) (hp₀ : ∀ i ∈ I, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I, 0 < p₁ i) (hσ : σ ≠ 1) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I) ^ (-σ)))
    (hx₁ : ∀ i ∈ I, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I) ^ (-σ))) :
    varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I = satoVartiaIndex p₀ p₁ x₀ x₁ I :=
  satoVartia_of_scaled hI hb hp₀ hp₁ hσ
    (mul_pos hy₀ (rpow_pos_of_pos (varietyUnitCost_pos hI hb hp₀) _))
    (mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI hb hp₁) _))
    (fun i hi => (hx₀ i hi).trans (varietyDemand_scaled hI hb hp₀ hi))
    (fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI hb hp₁ hi))

/-- Feenstra, (10.42), p. 363: with `bᵢ = aᵢ^σ` and `σ > 1`, `c(p)` is the unit-cost function
dual to the nonsymmetric CES (10.41). Every nonnegative bundle costing at most `Y` produces at
most `Y/c(p)`, and the Shephard bundle `x̄ᵢ = bᵢ (pᵢ/c)^{−σ}(Y/c)` costs exactly `Y` and produces
exactly `Y/c(p)`. Proved from the Chapter 5 CES results by the substitution `xᵢ = bᵢ cᵢ`. -/
theorem equation_10_42 [Fintype ι] [Nonempty ι] {a p : ι → ℝ} {σ Y : ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hY : 0 < Y) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, p i * x i ≤ Y →
      varietyOutput a σ x ≤ Y / varietyUnitCost (fun i => a i ^ σ) p σ univ) ∧
    ∑ i, p i * (a i ^ σ * ((p i / varietyUnitCost (fun i => a i ^ σ) p σ univ) ^ (-σ) *
      (Y / varietyUnitCost (fun i => a i ^ σ) p σ univ))) = Y ∧
    varietyOutput a σ (fun i => a i ^ σ * ((p i / varietyUnitCost (fun i => a i ^ σ) p σ univ) ^
      (-σ) * (Y / varietyUnitCost (fun i => a i ^ σ) p σ univ))) =
      Y / varietyUnitCost (fun i => a i ^ σ) p σ univ := by
  set b : ι → ℝ := fun i => a i ^ σ with hbdef
  have hb : ∀ i, 0 < b i := fun i => rpow_pos_of_pos (ha i) _
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  set ρ := (σ - 1) / σ with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hσ0
  have hP : 0 < varietyUnitCost b p σ univ := varietyUnitCost_pos univ_nonempty
    (fun i _ => hb i) (fun i _ => hp i)
  have hexp : ρ * (σ / (σ - 1)) = 1 := by rw [hρ]; field_simp
  have hU := Feenstra.GravityIncreasingReturns.equation_5_25 hb hp hσ0.ne' hσ.ne' hY
  rw [← varietyUnitCost_univ] at hU
  -- `a · bᵢ^ρ = bᵢ`
  have hab : ∀ i, a i * b i ^ ρ = b i := by
    intro i
    rw [hbdef, ← rpow_mul (ha i).le, ← rpow_one_add' (ha i).le (by positivity)]
    congr 1
    rw [hρ]; field_simp; ring
  have hdem : ∀ i, Feenstra.GravityIncreasingReturns.borderDemand b p σ Y i =
      (p i / varietyUnitCost b p σ univ) ^ (-σ) * (Y / varietyUnitCost b p σ univ) := fun _ => rfl
  have hdem0 : ∀ i, 0 ≤ Feenstra.GravityIncreasingReturns.borderDemand b p σ Y i := fun i => by
    rw [hdem]; exact mul_nonneg (rpow_pos_of_pos (div_pos (hp i) hP) _).le (div_pos hY hP).le
  have hpow : ∀ z : ℝ, 0 ≤ z → (z ^ ρ) ^ (σ / (σ - 1)) = z := by
    intro z hz
    rw [← rpow_mul hz, hexp, rpow_one]
  refine ⟨fun x hx hbud => ?_, ?_, ?_⟩
  · -- the substitution `cᵢ = xᵢ/bᵢ`
    have hbud' : ∑ i, b i * p i * (x i / b i) ≤ Y := by
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hbud
      field_simp [(hb i).ne']
    have h524 := Feenstra.GravityIncreasingReturns.equation_5_24 hb hp hσ hY (fun i => x i / b i)
      (fun i => div_nonneg (hx i) (hb i).le) hbud'
    rw [hU] at h524
    have hsub : ∀ i, b i * (x i / b i) ^ ρ = a i * x i ^ ρ := by
      intro i
      rw [div_rpow (hx i) (hb i).le, mul_div_assoc', div_eq_iff (rpow_pos_of_pos (hb i) ρ).ne']
      linear_combination (-(x i ^ ρ)) * hab i
    simp only [← hρ, hsub] at h524
    unfold varietyOutput
    simp only [← hρ]
    rw [← hpow (Y / varietyUnitCost b p σ univ) (div_pos hY hP).le]
    exact rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (ha i).le (rpow_nonneg (hx i) _))
      h524 (div_nonneg hσ0.le (by linarith))
  · have := Feenstra.GravityIncreasingReturns.border_demand_budget Y hb hp hσ.ne'
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    rw [hdem]; ring
  · unfold varietyOutput
    have e : ∀ i, a i * (b i * ((p i / varietyUnitCost b p σ univ) ^ (-σ) *
        (Y / varietyUnitCost b p σ univ))) ^ ((σ - 1) / σ) =
        b i * Feenstra.GravityIncreasingReturns.borderDemand b p σ Y i ^ ((σ - 1) / σ) := by
      intro i
      rw [← hdem, mul_rpow (hb i).le (hdem0 i), ← mul_assoc, hab i]
    rw [sum_congr rfl fun i _ => e i, hU, hpow _ (div_pos hY hP).le]

/-- Non-vacuity of the Sato–Vartia theorem: two inputs with `b = (1, 1)`, `σ = 2`, prices
`(1, 1)` then `(1, 2)`, and cost-minimising purchases at unit output. The hypotheses hold, the
theorem applies, and the expenditure shares move (from `1/2` to `2/3` on input `0`), so the
logarithmic-mean weights are not trivial. -/
theorem satoVartia_instance :
    varietyUnitCost ![1, 1] ![1, 2] 2 univ / varietyUnitCost ![1, 1] ![1, 1] 2 univ =
      satoVartiaIndex ![1, 1] ![1, 2]
        (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 1] i /
          varietyUnitCost ![1, 1] ![1, 1] 2 univ) ^ (-(2 : ℝ))))
        (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 2] i /
          varietyUnitCost ![1, 1] ![1, 2] 2 univ) ^ (-(2 : ℝ)))) univ ∧
    varietyShare ![1, 1] (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 1] i /
          varietyUnitCost ![1, 1] ![1, 1] 2 univ) ^ (-(2 : ℝ)))) univ 0 = 1 / 2 ∧
    varietyShare ![1, 2] (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 2] i /
          varietyUnitCost ![1, 1] ![1, 2] 2 univ) ^ (-(2 : ℝ)))) univ 0 = 2 / 3 := by
  have hb : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) < ![1, 1] i := by
    intro i _; fin_cases i <;> norm_num
  have hp₀ : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) < ![1, 1] i := hb
  have hp₁ : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) < ![1, 2] i := by
    intro i _; fin_cases i <;> norm_num
  refine ⟨satoVartia univ_nonempty hb hp₀ hp₁ (by norm_num) one_pos one_pos
    (fun _ _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
  · rw [varietyShare_of_scaled (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos univ_nonempty hb hp₀) _)) hp₀
      (fun i hi => varietyDemand_scaled univ_nonempty hb hp₀ hi) (mem_univ 0)]
    simp [Fin.sum_univ_two]
    norm_num
  · rw [varietyShare_of_scaled (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos univ_nonempty hb hp₁) _))
      hp₁ (fun i hi => varietyDemand_scaled univ_nonempty hb hp₁ hi) (mem_univ 0)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_rpow, one_mul]
    rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
    norm_num

end Feenstra.TradeEndogenousGrowth
