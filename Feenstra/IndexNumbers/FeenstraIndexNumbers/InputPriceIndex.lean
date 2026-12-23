/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.Formulas

/-!
# Theoretical input price indexes and the Laspeyres/Paasche bounds

Feenstra, Appendix A, "Input Price Indexes" and "Constant Technology", (A.5)–(A.9),
pp. 411–414. A technology is any set `S` of input–output pairs `(q, y)` with nonnegative inputs;
the cost function (A.5) is the infimum of input spending over the inputs that produce `y`.

* `inputCost` (A.5), `inputPriceIndex` (A.6).
* `inputCost_le`: a feasible input vector costs at least the minimum cost;
  `inputCost_eq_of_isMin`: a cost-minimising choice gives (A.7).
* `inputPriceIndex_le_laspeyres`: `P⁰(p⁰, p¹, y⁰) ≤ P_L` (Fisher–Shell, Archibald), p. 413.
* `paasche_le_inputPriceIndex`: `P¹(p⁰, p¹, y¹) ≥ P_P`, p. 413.
* `equation_A_8`: with a constant technology both bounds apply to one cost function.
* `equation_A_9`: with a single output and constant returns, `P_P ≤ c(p¹)/c(p⁰) ≤ P_L`;
  `paasche_le_laspeyres_of_constantTechnology`: then `P_P ≤ P_L`.
* `indexNumbersLeontiefTech`, `indexNumbersLeontief_cost`, `equation_A_9_instance`: a fixed-
  proportions technology satisfying all the hypotheses (non-vacuity).
-/

namespace Feenstra.IndexNumbers

variable {ι Y : Type*} [Fintype ι]

/-- Feenstra, cost function (A.5), p. 411: `C(p, y) = min_q {p·q : (q, y) ∈ S}` (as an
infimum). -/
noncomputable def inputCost (S : Set ((ι → ℝ) × Y)) (p : ι → ℝ) (y : Y) : ℝ :=
  sInf ((fun q => ∑ i, q i * p i) '' {q | (q, y) ∈ S})

/-- Feenstra, theoretical input price index (A.6), p. 412: `P(p⁰, p¹, y) = C(p¹, y)/C(p⁰, y)`. -/
noncomputable def inputPriceIndex (S : Set ((ι → ℝ) × Y)) (p₀ p₁ : ι → ℝ) (y : Y) : ℝ :=
  inputCost S p₁ y / inputCost S p₀ y

/-- A feasible input vector costs at least the minimum cost (technology with nonnegative
inputs, nonnegative prices). -/
lemma inputCost_le {S : Set ((ι → ℝ) × Y)} (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) {q : ι → ℝ} {y : Y} (hq : (q, y) ∈ S) :
    inputCost S p y ≤ ∑ i, q i * p i := by
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hS _ hq' i) (hp i)

/-- Feenstra (A.7), p. 412: if `q` produces `y` and minimises spending among the inputs that
produce `y`, the cost function equals the spending `p·q`. -/
theorem inputCost_eq_of_isMin {S : Set ((ι → ℝ) × Y)} {p q : ι → ℝ} {y : Y} (hq : (q, y) ∈ S)
    (hmin : ∀ q', (q', y) ∈ S → ∑ i, q i * p i ≤ ∑ i, q' i * p i) :
    inputCost S p y = ∑ i, q i * p i := by
  refine IsLeast.csInf_eq ⟨⟨q, hq, rfl⟩, ?_⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hmin q' hq'

/-- Feenstra, p. 413 (Fisher–Shell 1972, Archibald 1977): the Laspeyres index is an upper bound
for the period-0 theoretical index, `P⁰(p⁰, p¹, y⁰) ≤ P_L(p⁰, p¹, q⁰, q¹)`, when `q⁰` is
cost-minimising (A.7) and costs are positive. -/
theorem inputPriceIndex_le_laspeyres {S₀ : Set ((ι → ℝ) × Y)} (hS₀ : ∀ x ∈ S₀, ∀ i, 0 ≤ x.1 i)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ : Y} (hp₁ : ∀ i, 0 ≤ p₁ i) (hq₀ : (q₀, y₀) ∈ S₀)
    (hA7 : inputCost S₀ p₀ y₀ = ∑ i, q₀ i * p₀ i) (hpos : 0 < ∑ i, q₀ i * p₀ i) :
    inputPriceIndex S₀ p₀ p₁ y₀ ≤ laspeyres p₀ p₁ q₀ q₁ := by
  unfold inputPriceIndex laspeyres
  rw [hA7]
  exact div_le_div_of_nonneg_right (inputCost_le hS₀ hp₁ hq₀) hpos.le

/-- Feenstra, p. 413: the Paasche index is a lower bound for the period-1 theoretical index,
`P_P(p⁰, p¹, q⁰, q¹) ≤ P¹(p⁰, p¹, y¹)`, when `q¹` is cost-minimising (A.7) and
`C¹(p⁰, y¹) > 0`. -/
theorem paasche_le_inputPriceIndex {S₁ : Set ((ι → ℝ) × Y)} (hS₁ : ∀ x ∈ S₁, ∀ i, 0 ≤ x.1 i)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₁ : Y} (hp₀ : ∀ i, 0 ≤ p₀ i) (hq₁ : (q₁, y₁) ∈ S₁)
    (hA7 : inputCost S₁ p₁ y₁ = ∑ i, q₁ i * p₁ i) (hpos : 0 < inputCost S₁ p₀ y₁)
    (hnn : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ inputPriceIndex S₁ p₀ p₁ y₁ := by
  unfold inputPriceIndex paasche
  rw [hA7]
  exact div_le_div_of_nonneg_left hnn hpos (inputCost_le hS₁ hp₀ hq₁)

/-- Feenstra (A.8), p. 413: with a constant technology `S`, cost-minimising data give
`P_P ≤ C(p¹, y¹)/C(p⁰, y¹)` and `C(p¹, y⁰)/C(p⁰, y⁰) ≤ P_L`. -/
theorem equation_A_8 {S : Set ((ι → ℝ) × Y)} (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : Y} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i)
    (hq₀ : (q₀, y₀) ∈ S) (hq₁ : (q₁, y₁) ∈ S)
    (hA7₀ : inputCost S p₀ y₀ = ∑ i, q₀ i * p₀ i) (hA7₁ : inputCost S p₁ y₁ = ∑ i, q₁ i * p₁ i)
    (hpos₀ : 0 < ∑ i, q₀ i * p₀ i) (hpos₁ : 0 < inputCost S p₀ y₁)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ inputCost S p₁ y₁ / inputCost S p₀ y₁ ∧
      inputCost S p₁ y₀ / inputCost S p₀ y₀ ≤ laspeyres p₀ p₁ q₀ q₁ :=
  ⟨paasche_le_inputPriceIndex hS hp₀ hq₁ hA7₁ hpos₁ hnn₁,
    inputPriceIndex_le_laspeyres hS hp₁ hq₀ hA7₀ hpos₀⟩

/-- Feenstra (A.9), p. 414: with a constant technology producing a single output under
constant returns, `C(p, y) = y c(p)` for `y > 0`, the ratio of unit costs lies between the
Paasche and Laspeyres indexes: `P_P ≤ c(p¹)/c(p⁰) ≤ P_L`. -/
theorem equation_A_9 {S : Set ((ι → ℝ) × ℝ)} (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i)
    {c : (ι → ℝ) → ℝ} (hCRS : ∀ p y, 0 < y → inputCost S p y = y * c p)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hc₀ : 0 < c p₀)
    (hq₀ : (q₀, y₀) ∈ S) (hq₁ : (q₁, y₁) ∈ S)
    (hA7₀ : inputCost S p₀ y₀ = ∑ i, q₀ i * p₀ i)
    (hA7₁ : inputCost S p₁ y₁ = ∑ i, q₁ i * p₁ i) (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ c p₁ / c p₀ ∧ c p₁ / c p₀ ≤ laspeyres p₀ p₁ q₀ q₁ := by
  have hpos₀ : 0 < ∑ i, q₀ i * p₀ i := by
    rw [← hA7₀, hCRS p₀ y₀ hy₀]
    exact mul_pos hy₀ hc₀
  have hpos₁ : 0 < inputCost S p₀ y₁ := by
    rw [hCRS p₀ y₁ hy₁]
    exact mul_pos hy₁ hc₀
  obtain ⟨h1, h2⟩ :=
    equation_A_8 hS hp₀ hp₁ hq₀ hq₁ hA7₀ hA7₁ hpos₀ hpos₁ hnn₁
  rw [hCRS p₁ y₁ hy₁, hCRS p₀ y₁ hy₁, mul_div_mul_left _ _ hy₁.ne'] at h1
  rw [hCRS p₁ y₀ hy₀, hCRS p₀ y₀ hy₀, mul_div_mul_left _ _ hy₀.ne'] at h2
  exact ⟨h1, h2⟩

/-- Feenstra, p. 414: with a constant technology and cost-minimising data, the Paasche index is
no larger than the Laspeyres index. -/
theorem paasche_le_laspeyres_of_constantTechnology {S : Set ((ι → ℝ) × ℝ)}
    (hS : ∀ x ∈ S, ∀ i, 0 ≤ x.1 i)
    {c : (ι → ℝ) → ℝ} (hCRS : ∀ p y, 0 < y → inputCost S p y = y * c p)
    {p₀ p₁ q₀ q₁ : ι → ℝ} {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hc₀ : 0 < c p₀)
    (hq₀ : (q₀, y₀) ∈ S) (hq₁ : (q₁, y₁) ∈ S)
    (hA7₀ : inputCost S p₀ y₀ = ∑ i, q₀ i * p₀ i)
    (hA7₁ : inputCost S p₁ y₁ = ∑ i, q₁ i * p₁ i) (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) :
    paasche p₀ p₁ q₀ q₁ ≤ laspeyres p₀ p₁ q₀ q₁ := by
  obtain ⟨h1, h2⟩ :=
    equation_A_9 hS hCRS hy₀ hy₁ hp₀ hp₁ hc₀ hq₀ hq₁ hA7₀ hA7₁ hnn₁
  exact h1.trans h2

/-- A fixed-proportions (Leontief) technology with input requirements `a` per unit of the single
output: `q = y a`, `y ≥ 0`. -/
def indexNumbersLeontiefTech (a : ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {x | 0 ≤ x.2 ∧ x.1 = fun i => x.2 * a i}

/-- The cost function of the fixed-proportions technology is `y ∑ aᵢ pᵢ` (for `y ≥ 0`). -/
lemma indexNumbersLeontief_cost (a p : ι → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    inputCost (indexNumbersLeontiefTech a) p y = y * ∑ i, a i * p i := by
  have hset : {q | (q, y) ∈ indexNumbersLeontiefTech a} = {fun i => y * a i} := by
    ext q
    simp [indexNumbersLeontiefTech, hy]
  unfold inputCost
  rw [hset, Set.image_singleton, csInf_singleton, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Non-vacuity of `equation_A_9`: a fixed-proportions technology with nonnegative requirements
`a` satisfies every hypothesis, with `c(p) = ∑ aᵢ pᵢ` and observed inputs `qᵗ = yᵗ a`. -/
theorem equation_A_9_instance (a p₀ p₁ : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {y₀ y₁ : ℝ}
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hp₁ : ∀ i, 0 ≤ p₁ i) :
    (∀ x ∈ indexNumbersLeontiefTech a, ∀ i, 0 ≤ x.1 i) ∧
      (∀ p y, 0 < y → inputCost (indexNumbersLeontiefTech a) p y = y * ∑ i, a i * p i) ∧
      ((fun i => y₀ * a i), y₀) ∈ indexNumbersLeontiefTech a ∧
      ((fun i => y₁ * a i), y₁) ∈ indexNumbersLeontiefTech a ∧
      inputCost (indexNumbersLeontiefTech a) p₀ y₀ = ∑ i, (fun i => y₀ * a i) i * p₀ i ∧
      inputCost (indexNumbersLeontiefTech a) p₁ y₁ = ∑ i, (fun i => y₁ * a i) i * p₁ i ∧
      0 ≤ ∑ i, (fun i => y₁ * a i) i * p₁ i := by
  have hcost : ∀ (p : ι → ℝ) (y : ℝ), 0 ≤ y →
      inputCost (indexNumbersLeontiefTech a) p y = ∑ i, (fun i => y * a i) i * p i := by
    intro p y hy
    rw [indexNumbersLeontief_cost a p hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, fun p y hy => indexNumbersLeontief_cost a p hy.le, ⟨hy₀.le, rfl⟩,
    ⟨hy₁.le, rfl⟩, hcost p₀ y₀ hy₀.le, hcost p₁ y₁ hy₁.le, ?_⟩
  · rintro x ⟨hx2, hx1⟩ i
    rw [hx1]
    exact mul_nonneg hx2 (ha i)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hy₁.le (ha i)) (hp₁ i)

end Feenstra.IndexNumbers
