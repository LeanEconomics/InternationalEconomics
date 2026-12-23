/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# More factors than goods: the specific-factors model

Feenstra, *Advanced International Trade*, Chapter 3, pp. 71–75. Two goods `yᵢ = fᵢ(Lᵢ, Kᵢ)`, each
sector's capital `Kᵢ` fixed, labour mobile with `L₁ + L₂ = L`. Marginal value products are
`gᵢ(Lᵢ) = pᵢ fᵢL(Lᵢ, Kᵢ)`.

* (3.11)–(3.12) equilibrium labour allocation: `specificFactors_equation_3_12` (unique
  `L₁ ∈ (0, L)` with `p₁f₁L = p₂f₂L`, by the intermediate value theorem).
* No factor price equalization: the wage strictly rises with `K₁`
  (`specificFactors_wage_strictMono_K1`, global form).
* (3.13): `0 < ŵ < p̂₁` (`equation_3_13`, linearised as in the text; `specificFactors_wage_p1`,
  global form); hence labour has no natural enemy (`specificFactors_labour_noNaturalEnemy`): the
  Jones–Scheinkman theorem fails with more factors than goods.
* (3.14) `r̂₂ < 0 < ŵ < p̂₁ < r̂₁` (`equation_3_14`), the wage lies between the price changes
  (`specificFactors_wage_between`) and (3.14′) `r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁` (`equation_3_14_prime`).
* Footnote 6 (`specificFactors_footnote_6`), footnote 7 `f_LK ≥ 0` (`specificFactors_footnote_7`).
* An increase in `K₁`: `w ↑`, `L₁ ↑`, both rentals `↓`, `y₁ ↑`, `y₂ ↓`
  (`specificFactors_increase_K1`); footnote 8: the rental falls more where `θ_L/θ_K` is larger
  (`specificFactors_footnote_8`).
* An increase in `L`: `w ↓`, `0 < ΔL₁ < ΔL`, both rentals `↑`, both outputs `↑`
  (`specificFactors_increase_L`).
* Problem 3.3 (two goods, three inputs with an imported input): `problem_3_3_a`,
  `problem_3_3_b` (the rental falls); the effect on the wage is ambiguous
  (`problem_3_3_wage_ambiguous`), with a sufficient condition for a rise
  (`problem_3_3_wage_rises`).
-/

namespace Feenstra.ManyGoodsFactors

open Set Filter Topology

/-- Feenstra (3.11)–(3.12), pp. 72–73: the **equilibrium labour allocation** in the
specific-factors model. Let the marginal value products `g₁(L₁) = p₁f₁L(L₁, K₁)` and
`g₂(L₂) = p₂f₂L(L₂, K₂)` be continuous and strictly decreasing on `[0, L]` (diminishing marginal
products) with `g₂(L) < g₁(0)` and `g₁(L) < g₂(0)`. Then there is a unique `L₁ ∈ (0, L)` with
`w = g₁(L₁) = g₂(L - L₁)` (point A in Figure 3.2). -/
theorem specificFactors_equation_3_12 {g₁ g₂ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc₁ : ContinuousOn g₁ (Icc 0 L)) (hc₂ : ContinuousOn g₂ (Icc 0 L))
    (ha₁ : StrictAntiOn g₁ (Icc 0 L)) (ha₂ : StrictAntiOn g₂ (Icc 0 L))
    (h0 : g₂ L < g₁ 0) (h1 : g₁ L < g₂ 0) :
    ∃! L₁, L₁ ∈ Ioo 0 L ∧ g₁ L₁ = g₂ (L - L₁) := by
  set h : ℝ → ℝ := fun ℓ => g₁ ℓ - g₂ (L - ℓ) with hh
  have hmaps : MapsTo (fun ℓ : ℝ => L - ℓ) (Icc 0 L) (Icc 0 L) := fun ℓ hℓ =>
    ⟨by linarith [hℓ.2], by linarith [hℓ.1]⟩
  have hcont : ContinuousOn h (Icc 0 L) :=
    hc₁.sub (hc₂.comp (continuous_const.sub continuous_id).continuousOn hmaps)
  have hanti : StrictAntiOn h (Icc 0 L) := by
    intro x hx y hy hxy
    have h1' := ha₁ hx hy hxy
    have h2' := ha₂ (hmaps hy) (hmaps hx) (by linarith)
    simp only [hh]
    linarith
  have hivt := intermediate_value_Icc' hL.le hcont
  have hz : (0 : ℝ) ∈ Icc (h L) (h 0) := by
    simp only [hh, sub_self, sub_zero, mem_Icc]
    constructor <;> linarith
  obtain ⟨L₁, hL₁, hL₁0⟩ := hivt hz
  have hne0 : L₁ ≠ 0 := by
    rintro rfl
    simp only [hh, sub_zero] at hL₁0
    linarith
  have hneL : L₁ ≠ L := by
    rintro rfl
    simp only [hh, sub_self] at hL₁0
    linarith
  refine ⟨L₁, ⟨⟨lt_of_le_of_ne hL₁.1 (Ne.symm hne0), lt_of_le_of_ne hL₁.2 hneL⟩, ?_⟩, ?_⟩
  · simp only [hh] at hL₁0
    linarith
  · rintro L₁' ⟨hL₁', heq⟩
    have hz' : h L₁' = 0 := by simp only [hh]; linarith
    exact hanti.injOn (Ioo_subset_Icc_self hL₁') hL₁ (hz'.trans hL₁0.symm)

/-- Non-vacuity of (3.12): the linear marginal value products `g₁(ℓ) = g₂(ℓ) = 2 - ℓ` on
`[0, 1]` satisfy the hypotheses of `specificFactors_equation_3_12` (the equilibrium is
`L₁ = 1/2`). -/
theorem specificFactors_equation_3_12_instance :
    ContinuousOn (fun ℓ : ℝ => 2 - ℓ) (Icc 0 1) ∧ StrictAntiOn (fun ℓ : ℝ => 2 - ℓ) (Icc 0 1) ∧
      (2 : ℝ) - 1 < 2 - 0 ∧ (2 : ℝ) - (1 / 2) = 2 - (1 - 1 / 2) := by
  refine ⟨(continuous_const.sub continuous_id).continuousOn, fun x _ y _ hxy => ?_, by norm_num,
    by norm_num⟩
  simp only
  linarith

/-- Feenstra, p. 73: **no factor price equalization** with specific factors — the wage depends
on the capital stocks. Let `m₁(ℓ, K)` (the marginal product of labour in sector 1) be strictly
decreasing in `ℓ` and strictly increasing in `K` (`f₁LK > 0`), and `m₂` strictly decreasing.
If `(L₁, w)` and `(L₁', w')` are equilibria (3.12) at capital `K₁ < K₁'` with the same prices and
labour, then `w < w'`. -/
theorem specificFactors_wage_strictMono_K1 {m₁ : ℝ → ℝ → ℝ} {m₂ : ℝ → ℝ} {p₁ p₂ L K₁ K₁' : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hm₁L : ∀ K, StrictAnti fun ℓ => m₁ ℓ K)
    (hm₁K : ∀ ℓ, StrictMono fun K => m₁ ℓ K) (hm₂ : StrictAnti m₂) (hK : K₁ < K₁')
    {L₁ L₁' w w' : ℝ} (he : w = p₁ * m₁ L₁ K₁ ∧ w = p₂ * m₂ (L - L₁))
    (he' : w' = p₁ * m₁ L₁' K₁' ∧ w' = p₂ * m₂ (L - L₁')) : w < w' := by
  by_contra hle
  push Not at hle
  have h2 : m₂ (L - L₁') ≤ m₂ (L - L₁) := by
    have := he.2 ▸ he'.2 ▸ hle
    exact le_of_mul_le_mul_left this hp₂
  have hL : L₁' ≤ L₁ := by
    by_contra hlt
    push Not at hlt
    have := hm₂ (show L - L₁' < L - L₁ by linarith)
    linarith
  have h3 : m₁ L₁ K₁ < m₁ L₁' K₁' :=
    lt_of_lt_of_le (hm₁K L₁ hK) ((hm₁L K₁').antitone hL)
  have := mul_lt_mul_of_pos_left h3 hp₁
  linarith [he.1, he'.1]

/-- Feenstra (3.13), p. 73, in global form: raising `p₁` to `p₁' > p₁` raises the wage but by
less than in proportion: `w < w'` and `w'/p₁' < w/p₁`. -/
theorem specificFactors_wage_p1 {m₁ m₂ : ℝ → ℝ} {p₁ p₁' p₂ L : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hm₁ : StrictAnti m₁) (hm₂ : StrictAnti m₂) (hp : p₁ < p₁')
    {L₁ L₁' w w' : ℝ} (he : w = p₁ * m₁ L₁ ∧ w = p₂ * m₂ (L - L₁))
    (he' : w' = p₁' * m₁ L₁' ∧ w' = p₂ * m₂ (L - L₁')) (hpos : 0 < m₁ L₁) :
    w < w' ∧ w' / p₁' < w / p₁ := by
  have hp₁' : 0 < p₁' := hp₁.trans hp
  have hw : w < w' := by
    by_contra hle
    push Not at hle
    have h2 : m₂ (L - L₁') ≤ m₂ (L - L₁) := by
      have := he.2 ▸ he'.2 ▸ hle
      exact le_of_mul_le_mul_left this hp₂
    have hL : L₁' ≤ L₁ := by
      by_contra hlt
      push Not at hlt
      have := hm₂ (show L - L₁' < L - L₁ by linarith)
      linarith
    have h3 : m₁ L₁ ≤ m₁ L₁' := hm₁.antitone hL
    have : p₁ * m₁ L₁ < p₁' * m₁ L₁' := by nlinarith
    linarith [he.1, he'.1]
  refine ⟨hw, ?_⟩
  have h2 : m₂ (L - L₁) < m₂ (L - L₁') := by
    have : p₂ * m₂ (L - L₁) < p₂ * m₂ (L - L₁') := he.2 ▸ he'.2 ▸ hw
    exact lt_of_mul_lt_mul_left this hp₂.le
  have hL : L₁ < L₁' := by
    by_contra hle
    push Not at hle
    have := hm₂.antitone (show L - L₁ ≤ L - L₁' by linarith)
    linarith
  rw [he.1, he'.1, mul_div_cancel_left₀ _ hp₁.ne', mul_div_cancel_left₀ _ hp₁'.ne']
  exact hm₁ hL

/-- Feenstra (3.13), p. 73, as derived in the text: totally differentiate (3.12),
`dw = f₁L dp₁ + p₁ f₁LL dL₁` and `dw = -p₂ f₂LL dL₁` (as `dL₂ = -dL₁`). With diminishing marginal
products and `dp₁ > 0`: `dL₁ > 0` and `0 < dw < f₁L dp₁ = (w/p₁) dp₁`, i.e. `0 < ŵ < p̂₁`. -/
theorem equation_3_13 {p₁ p₂ f₁L f₁LL f₂LL dp₁ dL₁ dw : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hf₁L : 0 < f₁L) (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0) (hdp : 0 < dp₁)
    (h1 : dw = f₁L * dp₁ + p₁ * f₁LL * dL₁) (h2 : dw = -(p₂ * f₂LL * dL₁)) :
    0 < dL₁ ∧ 0 < dw ∧ dw < f₁L * dp₁ := by
  have hD : p₁ * f₁LL + p₂ * f₂LL < 0 := by nlinarith
  have hdL : dL₁ * (p₁ * f₁LL + p₂ * f₂LL) = -(f₁L * dp₁) := by linarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos hf₁L hdp]
  refine ⟨hdL₁, by nlinarith [mul_pos (mul_pos hp₂ (neg_pos.2 hf₂LL)) hdL₁],
    by nlinarith [mul_pos (mul_pos hp₁ (neg_pos.2 hf₁LL)) hdL₁]⟩

/-- Feenstra, p. 74: labour has **no natural enemy** in the specific-factors model. Whichever
single price rises, the linearised (3.12) gives a higher nominal wage (`0 < dw`), so the real
wage in terms of the other good rises: the Jones–Scheinkman theorem fails with more factors than
goods. (Stated for good 1; good 2 is symmetric.) -/
theorem specificFactors_labour_noNaturalEnemy {p₁ p₂ f₁L f₁LL f₂LL dp₁ dL₁ dw : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0)
    (hdp : 0 < dp₁) (h1 : dw = f₁L * dp₁ + p₁ * f₁LL * dL₁) (h2 : dw = -(p₂ * f₂LL * dL₁))
    {w : ℝ} (hw : w = p₁ * f₁L) :
    w / p₂ < (w + dw) / p₂ ∧ (w + dw) / (p₁ + dp₁) < w / p₁ := by
  obtain ⟨-, hdw, hlt⟩ := equation_3_13 hp₁ hp₂ hf₁L hf₁LL hf₂LL hdp h1 h2
  refine ⟨div_lt_div_of_pos_right (by linarith) hp₂, ?_⟩
  rw [div_lt_div_iff₀ (by linarith) hp₁, hw]
  nlinarith

/-- Feenstra (3.14), p. 74: the Jones algebra with a specific factor in each sector,
`p̂ᵢ = θᵢL ŵ + θᵢK r̂ᵢ` (`θᵢL + θᵢK = 1`, both positive). If `p̂₂ = 0` and `0 < ŵ < p̂₁`, then
`r̂₂ < 0 < ŵ < p̂₁ < r̂₁`. -/
theorem equation_3_14 {θ₁L θ₁K θ₂L θ₂K p₁ p₂ w r₁ r₂ : ℝ} (h₁ : θ₁L + θ₁K = 1)
    (hθ₁L : 0 < θ₁L) (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K)
    (hp₁ : p₁ = θ₁L * w + θ₁K * r₁) (hp₂ : p₂ = θ₂L * w + θ₂K * r₂) (hp₂0 : p₂ = 0)
    (hw0 : 0 < w) (hwp : w < p₁) : r₂ < 0 ∧ 0 < w ∧ w < p₁ ∧ p₁ < r₁ := by
  refine ⟨by nlinarith, hw0, hwp, ?_⟩
  have : θ₁K * (r₁ - p₁) = θ₁L * (p₁ - w) := by
    have : p₁ = θ₁L * p₁ + θ₁K * p₁ := by rw [← add_mul, h₁, one_mul]
    linarith
  nlinarith [mul_pos hθ₁L (sub_pos.2 hwp)]

/-- Feenstra, p. 74: with both prices changing, the linearised (3.12)
(`dw = f₁L dp₁ + p₁f₁LL dL₁ = f₂L dp₂ - p₂f₂LL dL₁`, `w = p₁f₁L = p₂f₂L`) makes `ŵ` a strict
weighted average of `p̂₁` and `p̂₂`; so `p̂₂ < p̂₁` gives `p̂₂ < ŵ < p̂₁`. -/
theorem specificFactors_wage_between {p₁ p₂ f₁L f₂L f₁LL f₂LL dp₁ dp₂ dL₁ dw w : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₁LL : f₁LL < 0)
    (hf₂LL : f₂LL < 0) (hw₁ : w = p₁ * f₁L) (hw₂ : w = p₂ * f₂L)
    (h1 : dw = f₁L * dp₁ + p₁ * f₁LL * dL₁) (h2 : dw = f₂L * dp₂ - p₂ * f₂LL * dL₁)
    (hlt : dp₂ / p₂ < dp₁ / p₁) : dp₂ / p₂ < dw / w ∧ dw / w < dp₁ / p₁ := by
  have hw : 0 < w := by rw [hw₁]; positivity
  rw [div_lt_div_iff₀ hp₂ hp₁] at hlt
  have hlt' : dp₂ * f₂L < dp₁ * f₁L := by
    have : dp₂ * p₁ * f₁L < dp₁ * p₂ * f₁L := mul_lt_mul_of_pos_right hlt hf₁L
    have hf : p₁ * f₁L = p₂ * f₂L := hw₁.symm.trans hw₂
    have e₁ : dp₂ * p₁ * f₁L = p₂ * (dp₂ * f₂L) := by rw [mul_assoc, hf]; ring
    have e₂ : dp₁ * p₂ * f₁L = p₂ * (dp₁ * f₁L) := by ring
    rw [e₁, e₂] at this
    exact lt_of_mul_lt_mul_left this hp₂.le
  have hD : p₁ * f₁LL + p₂ * f₂LL < 0 := by nlinarith
  have hdL : dL₁ * (p₁ * f₁LL + p₂ * f₂LL) = f₂L * dp₂ - f₁L * dp₁ := by linarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith
  constructor
  · rw [div_lt_div_iff₀ hp₂ hw, hw₂]
    have : dp₂ * f₂L < dw := by nlinarith [mul_pos (mul_pos hp₂ (neg_pos.2 hf₂LL)) hdL₁]
    nlinarith [mul_lt_mul_of_pos_left this hp₂]
  · rw [div_lt_div_iff₀ hw hp₁, hw₁]
    have : dw < f₁L * dp₁ := by nlinarith [mul_pos (mul_pos hp₁ (neg_pos.2 hf₁LL)) hdL₁]
    nlinarith [mul_lt_mul_of_pos_left this hp₁]

/-- Feenstra (3.14′), p. 74: if `p̂₂ < ŵ < p̂₁` (`specificFactors_wage_between`), the Jones algebra
gives `r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁`: labour is caught in the middle while the specific factors'
returns magnify the price changes. -/
theorem equation_3_14_prime {θ₁L θ₁K θ₂L θ₂K p₁ p₂ w r₁ r₂ : ℝ} (h₁ : θ₁L + θ₁K = 1)
    (h₂ : θ₂L + θ₂K = 1) (hθ₁L : 0 < θ₁L) (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K)
    (hp₁ : p₁ = θ₁L * w + θ₁K * r₁) (hp₂ : p₂ = θ₂L * w + θ₂K * r₂) (hw₂ : p₂ < w)
    (hw₁ : w < p₁) : r₂ < p₂ ∧ p₂ < w ∧ w < p₁ ∧ p₁ < r₁ := by
  have e₁ : θ₁K * (r₁ - p₁) = θ₁L * (p₁ - w) := by
    have : p₁ = θ₁L * p₁ + θ₁K * p₁ := by rw [← add_mul, h₁, one_mul]
    linarith
  have e₂ : θ₂K * (p₂ - r₂) = θ₂L * (w - p₂) := by
    have : p₂ = θ₂L * p₂ + θ₂K * p₂ := by rw [← add_mul, h₂, one_mul]
    linarith
  refine ⟨?_, hw₂, hw₁, ?_⟩
  · nlinarith [mul_pos hθ₂L (sub_pos.2 hw₂)]
  · nlinarith [mul_pos hθ₁L (sub_pos.2 hw₁)]

/-- Feenstra, footnote 6, p. 74: if the wage rises by less than the vertical shift of the
marginal value product curve, `Δw < Δp₁ f₁L`, with `w = p₁ f₁L`, then `Δw/w < Δp₁/p₁`. -/
theorem specificFactors_footnote_6 {p₁ f₁L dw dp₁ w : ℝ} (hp₁ : 0 < p₁) (hf : 0 < f₁L)
    (hw : w = p₁ * f₁L) (h : dw < dp₁ * f₁L) : dw / w < dp₁ / p₁ := by
  rw [hw, div_lt_div_iff₀ (by positivity) hp₁]
  nlinarith

/-- Feenstra, footnote 7, p. 75: with two factors and `f` homogeneous of degree one and concave,
`f_LK ≥ 0`. The marginal product `f_L` is homogeneous of degree zero, so Euler's theorem gives
`L f_LL + K f_LK = 0`; with `f_LL ≤ 0` and `L, K > 0`, `f_LK ≥ 0`. -/
theorem specificFactors_footnote_7 {fL : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {L K : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hhd : ∀ t : ℝ, 0 < t → fL (t * L, t * K) = fL (L, K))
    (hD : HasFDerivAt fL D (L, K)) (hfLL : D (1, 0) ≤ 0) : 0 ≤ D (0, 1) := by
  have hline : HasDerivAt (fun t : ℝ => (t * L, t * K)) (L, K) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t * L) L 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const L
    have h2 : HasDerivAt (fun t : ℝ => t * K) K 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const K
    exact h1.prodMk h2
  have hD1 : HasFDerivAt fL D ((1 : ℝ) * L, (1 : ℝ) * K) := by simpa using hD
  have hcomp : HasDerivAt (fun t : ℝ => fL (t * L, t * K)) (D (L, K)) 1 :=
    hD1.comp_hasDerivAt (1 : ℝ) hline
  have hconst : HasDerivAt (fun t : ℝ => fL (t * L, t * K)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (fL (L, K))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact hhd t ht
  have heuler : D (L, K) = 0 := hcomp.unique hconst
  have hlin : D (L, K) = L * D (1, 0) + K * D (0, 1) := by
    have : ((L, K) : ℝ × ℝ) = L • ((1 : ℝ), (0 : ℝ)) + K • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin] at heuler
  nlinarith

/-- Non-vacuity of footnote 7: for `f(L, K) = L + K` the marginal product `f_L = 1` is
homogeneous of degree zero with zero derivative, so the hypotheses of
`specificFactors_footnote_7` hold at `(1, 1)`. -/
theorem specificFactors_footnote_7_instance :
    (∀ t : ℝ, 0 < t → (fun _ : ℝ × ℝ => (1 : ℝ)) (t * 1, t * 1) = (fun _ : ℝ × ℝ => (1 : ℝ)) (1, 1))
      ∧ HasFDerivAt (fun _ : ℝ × ℝ => (1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 1) ∧
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0) ≤ 0 :=
  ⟨fun _ _ => rfl, hasFDerivAt_const _ _, by simp⟩

/-- Feenstra, p. 75: an **increase in the sector-1 capital stock** (`dK₁ > 0`, prices fixed).
Linearise (3.12): `dw = p₁(f₁LL dL₁ + f₁LK dK₁) = -p₂ f₂LL dL₁`; the Jones algebra with fixed
prices gives `0 = θᵢL ŵ + θᵢK r̂ᵢ`; outputs change by `dy₁ = f₁L dL₁ + f₁K dK₁`,
`dy₂ = -f₂L dL₁`. With `f₁LK > 0` (footnote 7) and diminishing marginal products: labour moves
into sector 1, the wage rises, both rentals fall, `y₁` rises and `y₂` falls. -/
theorem specificFactors_increase_K1 {p₁ p₂ f₁L f₁K f₂L f₁LL f₁LK f₂LL dK₁ dL₁ dw w : ℝ}
    {θ₁L θ₁K θ₂L θ₂K r₁ r₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₁K : 0 < f₁K)
    (hf₂L : 0 < f₂L) (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0) (hf₁LK : 0 < f₁LK) (hdK : 0 < dK₁)
    (hw : 0 < w) (hθ₁L : 0 < θ₁L) (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K)
    (h1 : dw = p₁ * (f₁LL * dL₁ + f₁LK * dK₁)) (h2 : dw = -(p₂ * f₂LL * dL₁))
    (hr₁ : 0 = θ₁L * (dw / w) + θ₁K * r₁) (hr₂ : 0 = θ₂L * (dw / w) + θ₂K * r₂) :
    0 < dL₁ ∧ 0 < dw ∧ r₁ < 0 ∧ r₂ < 0 ∧ 0 < f₁L * dL₁ + f₁K * dK₁ ∧ -(f₂L * dL₁) < 0 := by
  have hD : p₁ * f₁LL + p₂ * f₂LL < 0 := by nlinarith
  have hdL : dL₁ * (p₁ * f₁LL + p₂ * f₂LL) = -(p₁ * f₁LK * dK₁) := by linarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos (mul_pos hp₁ hf₁LK) hdK]
  have hdw : 0 < dw := by nlinarith [mul_pos (mul_pos hp₂ (neg_pos.2 hf₂LL)) hdL₁]
  have hwhat : 0 < dw / w := div_pos hdw hw
  have hr₁' : θ₁K * r₁ < 0 := by nlinarith [mul_pos hθ₁L hwhat]
  have hr₂' : θ₂K * r₂ < 0 := by nlinarith [mul_pos hθ₂L hwhat]
  refine ⟨hdL₁, hdw, (pos_iff_neg_of_mul_neg hr₁').1 hθ₁K, (pos_iff_neg_of_mul_neg hr₂').1 hθ₂K,
    add_pos (mul_pos hf₁L hdL₁) (mul_pos hf₁K hdK), neg_neg_of_pos (mul_pos hf₂L hdL₁)⟩

/-- Feenstra, footnote 8, p. 75 (exercise): with fixed prices, `r̂ᵢ = -(θᵢL/θᵢK) ŵ`, so after a
rise in the wage the rental falls most in the sector with the larger ratio `θᵢL/θᵢK`. -/
theorem specificFactors_footnote_8 {θ₁L θ₁K θ₂L θ₂K what r₁ r₂ : ℝ} (hθ₁K : 0 < θ₁K)
    (hθ₂K : 0 < θ₂K) (hwhat : 0 < what) (hr₁ : 0 = θ₁L * what + θ₁K * r₁)
    (hr₂ : 0 = θ₂L * what + θ₂K * r₂) (hratio : θ₂L / θ₂K < θ₁L / θ₁K) : r₁ < r₂ := by
  have e₁ : r₁ = -(θ₁L / θ₁K) * what := by field_simp; linarith
  have e₂ : r₂ = -(θ₂L / θ₂K) * what := by field_simp; linarith
  rw [e₁, e₂]
  nlinarith

/-- Feenstra, p. 75: an **increase in the labour endowment** (`dL > 0`, prices fixed).
Linearise (3.12) with `L₂ = L - L₁`: `dw = p₁ f₁LL dL₁ = p₂ f₂LL (dL - dL₁)`. Then
`0 < dL₁ < dL` (both sectors absorb labour), the wage falls, both rentals rise
(`0 = θᵢL ŵ + θᵢK r̂ᵢ`) and both outputs rise (`dy₁ = f₁L dL₁`, `dy₂ = f₂L (dL - dL₁)`): no
Rybczynski-like effect for the mobile factor. -/
theorem specificFactors_increase_L {p₁ p₂ f₁L f₂L f₁LL f₂LL dL dL₁ dw w : ℝ}
    {θ₁L θ₁K θ₂L θ₂K r₁ r₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf₁L : 0 < f₁L) (hf₂L : 0 < f₂L)
    (hf₁LL : f₁LL < 0) (hf₂LL : f₂LL < 0) (hdL : 0 < dL) (hw : 0 < w) (hθ₁L : 0 < θ₁L)
    (hθ₁K : 0 < θ₁K) (hθ₂L : 0 < θ₂L) (hθ₂K : 0 < θ₂K) (h1 : dw = p₁ * f₁LL * dL₁)
    (h2 : dw = p₂ * f₂LL * (dL - dL₁)) (hr₁ : 0 = θ₁L * (dw / w) + θ₁K * r₁)
    (hr₂ : 0 = θ₂L * (dw / w) + θ₂K * r₂) :
    0 < dL₁ ∧ dL₁ < dL ∧ dw < 0 ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < f₁L * dL₁ ∧ 0 < f₂L * (dL - dL₁) := by
  have ha : p₁ * f₁LL < 0 := by nlinarith
  have hb : p₂ * f₂LL < 0 := by nlinarith
  have hdL₁ : 0 < dL₁ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos (neg_pos.2 hb) hdL]
  have hdL₁' : dL₁ < dL := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos (neg_pos.2 ha) hdL₁]
  have hdw : dw < 0 := by nlinarith [mul_pos (neg_pos.2 ha) hdL₁]
  have hwhat : dw / w < 0 := div_neg_of_neg_of_pos hdw hw
  have hr₁' : 0 < θ₁K * r₁ := by nlinarith [mul_neg_of_pos_of_neg hθ₁L hwhat]
  have hr₂' : 0 < θ₂K * r₂ := by nlinarith [mul_neg_of_pos_of_neg hθ₂L hwhat]
  refine ⟨hdL₁, hdL₁', hdw, (pos_iff_pos_of_mul_pos hr₁').1 hθ₁K,
    (pos_iff_pos_of_mul_pos hr₂').1 hθ₂K, mul_pos hf₁L hdL₁, mul_pos hf₂L (by linarith)⟩

/-- Feenstra, Problem 3.3(a), p. 98: with output prices fixed and the imported-input price
changing, the totally differentiated zero-profit conditions `0 = θᵢL ŵ + θᵢK r̂ + θᵢM p̂M`
(`i = 1, 2`) have the Cramer solution below whenever the labour–capital share determinant is
nonzero. -/
theorem problem_3_3_a {θ₁L θ₁K θ₁M θ₂L θ₂K θ₂M w r pM : ℝ}
    (hdet : θ₁L * θ₂K - θ₁K * θ₂L ≠ 0) (h₁ : 0 = θ₁L * w + θ₁K * r + θ₁M * pM)
    (h₂ : 0 = θ₂L * w + θ₂K * r + θ₂M * pM) :
    w = pM * (θ₁K * θ₂M - θ₁M * θ₂K) / (θ₁L * θ₂K - θ₁K * θ₂L) ∧
      r = pM * (θ₁M * θ₂L - θ₁L * θ₂M) / (θ₁L * θ₂K - θ₁K * θ₂L) := by
  constructor
  · rw [eq_div_iff hdet]
    linear_combination θ₁K * h₂ - θ₂K * h₁
  · rw [eq_div_iff hdet]
    linear_combination θ₂L * h₁ - θ₁L * h₂

/-- Feenstra, Problem 3.3(b), p. 98: if labour's cost share is higher in good 1, capital's in
good 2 and imports' in good 2 (all shares positive), a rise in the imported-input price lowers
the rental: `r̂ < 0`. -/
theorem problem_3_3_b {θ₁L θ₁K θ₁M θ₂L θ₂K θ₂M w r pM : ℝ}
    (hpos₂L : 0 < θ₂L) (hpos₁K : 0 < θ₁K) (hpos₁M : 0 < θ₁M) (hL : θ₂L < θ₁L) (hK : θ₁K < θ₂K)
    (hM : θ₁M < θ₂M) (hpM : 0 < pM) (h₁ : 0 = θ₁L * w + θ₁K * r + θ₁M * pM)
    (h₂ : 0 = θ₂L * w + θ₂K * r + θ₂M * pM) : r < 0 := by
  have hdet : 0 < θ₁L * θ₂K - θ₁K * θ₂L := by nlinarith [mul_lt_mul'' hL hK hpos₂L.le hpos₁K.le]
  have hnum : θ₁M * θ₂L - θ₁L * θ₂M < 0 := by nlinarith [mul_lt_mul'' hM hL hpos₁M.le hpos₂L.le]
  obtain ⟨-, hr⟩ := problem_3_3_a hdet.ne' h₁ h₂
  rw [hr]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpM hnum) hdet

/-- Feenstra, Problem 3.3(b): the effect on the **wage is ambiguous** under the problem's share
rankings (the chapter survey's `r̂ < 0 < ŵ` is not implied). With shares
`(θ₁L, θ₁K, θ₁M) = (.6, .2, .2)`, `(θ₂L, θ₂K, θ₂M) = (.1, .3, .6)` the wage rises; with
`(.5, .1, .4)`, `(.1, .4, .5)` it falls, for `p̂M = 1`. -/
theorem problem_3_3_wage_ambiguous :
    (∃ w r : ℝ, 0 = 6 / 10 * w + 2 / 10 * r + 2 / 10 * 1 ∧
      0 = 1 / 10 * w + 3 / 10 * r + 6 / 10 * 1 ∧ 0 < w) ∧
    (∃ w r : ℝ, 0 = 5 / 10 * w + 1 / 10 * r + 4 / 10 * 1 ∧
      0 = 1 / 10 * w + 4 / 10 * r + 5 / 10 * 1 ∧ w < 0) := by
  refine ⟨⟨3 / 8, -17 / 8, by norm_num, by norm_num, by norm_num⟩,
    ⟨-11 / 19, -21 / 19, by norm_num, by norm_num, by norm_num⟩⟩

/-- Feenstra, Problem 3.3(b): the wage rises exactly when imports are relatively more important
than capital in good 2, `θ₁M/θ₁K < θ₂M/θ₂K`, i.e. `θ₁M θ₂K < θ₁K θ₂M`. -/
theorem problem_3_3_wage_rises {θ₁L θ₁K θ₁M θ₂L θ₂K θ₂M w r pM : ℝ}
    (hdet : 0 < θ₁L * θ₂K - θ₁K * θ₂L) (hpM : 0 < pM) (hratio : θ₁M * θ₂K < θ₁K * θ₂M)
    (h₁ : 0 = θ₁L * w + θ₁K * r + θ₁M * pM) (h₂ : 0 = θ₂L * w + θ₂K * r + θ₂M * pM) :
    0 < w := by
  obtain ⟨hw, -⟩ := problem_3_3_a hdet.ne' h₁ h₂
  rw [hw]
  exact div_pos (mul_pos hpM (by linarith)) hdet

end Feenstra.ManyGoodsFactors
