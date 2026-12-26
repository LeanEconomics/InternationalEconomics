/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraHeckscherOhlin.HOV
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Leamer (1980) and Brecher–Choudhri (Feenstra, Chapter 2, pp. 39–41)

Two factors, capital `K` and labour `L`, of country `i`, with world endowments `K w`, `L w`,
consumption share `s` and factor contents `F_K = K - s K w`, `F_L = L - s L w` (2.2a,b).

* **Theorem (Leamer 1980)** (2.3), p. 39: if capital is abundant relative to labour,
  `K/K w > L/L w`, the capital/labour ratio embodied in production exceeds that embodied in
  consumption, `K/L > (K - F_K)/(L - F_L)` (`leamer1980_equation_2_3`); the HOV version
  (`leamer1980_hov`).
* p. 40: the consumption ratio is `K w / L w` whatever the share `s`, so (2.3) is robust to trade
  imbalance (`leamer_consumption_ratio`, `leamer1980_robust_imbalance`).
* p. 40, **printed claim false without balanced trade**: "the consumption point lies to the right
  of and below the endowment point" fails with a trade surplus (`leamer_diagram_printed_false`);
  it holds with balanced trade at positive factor prices, `s = (wL + rK)/(wL w + rK w)`
  (`leamer_diagram_balanced`), and more generally whenever `L/L w < s < K/K w`
  (`leamer_diagram_of_share`); with balanced trade the slope from endowment to consumption
  point is `-w/r` (`leamer_balanced_slope`). Fn 7's case of both factors exported
  (`leamer_both_exported`).
* fn 7, p. 41 (Brecher–Choudhri 1982a): `F_L > 0` iff per capita expenditure is below the world
  average, `p·D/L < p·D w/L w` (`brecherChoudhri_footnote_7`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

/-- Feenstra, p. 39: capital is **abundant relative to labour** in country `i` when
`K/K w > L/L w`. -/
def leamerCapitalAbundant (K L Kw Lw : ℝ) : Prop :=
  L / Lw < K / Kw

/-- Feenstra, p. 40: with `F_K = K - s K w` and `F_L = L - s L w` (2.2a,b) and `s > 0`, the
capital/labour ratio embodied in consumption is the world ratio `K w / L w`, whatever the value
of `s` (so whatever the trade imbalance). -/
theorem leamer_consumption_ratio {K L Kw Lw s FK FL : ℝ} (hFK : FK = K - s * Kw)
    (hFL : FL = L - s * Lw) (hs : 0 < s) :
    (K - FK) / (L - FL) = Kw / Lw := by
  rw [hFK, hFL, sub_sub_cancel, sub_sub_cancel, mul_div_mul_left _ _ hs.ne']

/-- Feenstra, **Theorem (Leamer 1980)**, (2.3), p. 39. With positive endowments, a positive
consumption share and the HOV factor contents (2.2a,b), if capital is abundant relative to
labour then `K/L > (K - F_K)/(L - F_L)`: the capital/labour ratio embodied in production
exceeds that embodied in consumption. -/
theorem leamer1980_equation_2_3 {K L Kw Lw s FK FL : ℝ} (hFK : FK = K - s * Kw)
    (hFL : FL = L - s * Lw) (hs : 0 < s) (hL : 0 < L) (hKw : 0 < Kw) (hLw : 0 < Lw)
    (habund : leamerCapitalAbundant K L Kw Lw) :
    (K - FK) / (L - FL) < K / L := by
  rw [leamer_consumption_ratio hFK hFL hs]
  rw [leamerCapitalAbundant, div_lt_div_iff₀ hLw hKw] at habund
  rw [div_lt_div_iff₀ hLw hL]
  linarith

/-- Feenstra, p. 40: the comparison (2.3) does not depend on the consumption share: for any two
shares `s, s' > 0`, the consumption capital/labour ratios agree (moving the consumption point
along the diagonal has no effect), so Leamer's test is robust to unbalanced trade. -/
theorem leamer1980_robust_imbalance {K L Kw Lw s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    (K - (K - s * Kw)) / (L - (L - s * Lw)) = (K - (K - s' * Kw)) / (L - (L - s' * Lw)) := by
  rw [leamer_consumption_ratio rfl rfl hs, leamer_consumption_ratio rfl rfl hs']

/-- Feenstra, **Theorem (Leamer 1980)** in the HOV economy: with full employment, proportional
consumption and world consumption equal to world output, if country `i` (with positive share
and endowments) is capital abundant, the capital/labour ratio embodied in its production exceeds
that embodied in its consumption. -/
theorem leamer1980_hov {ι γ κ : Type*} [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (Dw : γ → ℝ)
    (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (i : ι)
    (capital labour : κ) (hs : 0 < s i) (hL : 0 < V i labour)
    (hKw : 0 < ∑ j, V j capital) (hLw : 0 < ∑ j, V j labour)
    (habund : leamerCapitalAbundant (V i capital) (V i labour) (∑ j, V j capital)
      (∑ j, V j labour)) :
    (V i capital - (A *ᵥ (Y i - D i)) capital) / (V i labour - (A *ᵥ (Y i - D i)) labour) <
      V i capital / V i labour :=
  leamer1980_equation_2_3 (equation_2_2a A Y D V s Dw hfull hD hDw i capital)
    (equation_2_2b A Y D V s Dw hfull hD hDw i labour) hs hL hKw hLw habund

/-- Feenstra, p. 40 (corrected form): if the consumption share lies strictly between the labour
and capital endowment shares, `L/L w < s < K/K w`, then the consumption point `(s L w, s K w)`
is to the right of and below the endowment point `(L, K)`. -/
theorem leamer_diagram_of_share {K L Kw Lw s : ℝ} (hKw : 0 < Kw) (hLw : 0 < Lw)
    (h1 : L / Lw < s) (h2 : s < K / Kw) :
    L < s * Lw ∧ s * Kw < K :=
  ⟨(div_lt_iff₀ hLw).1 h1, (lt_div_iff₀ hKw).1 h2⟩

/-- Feenstra, p. 40 (corrected form): with **balanced trade** at common positive factor prices
`w, r`, the consumption share is the GDP share `s = (wL + rK)/(wL w + rK w)`; if capital is
abundant, the consumption point is to the right of and below the endowment point. -/
theorem leamer_diagram_balanced {K L Kw Lw w r : ℝ} (hKw : 0 < Kw)
    (hLw : 0 < Lw) (hw : 0 < w) (hr : 0 < r) (habund : leamerCapitalAbundant K L Kw Lw) :
    L < (w * L + r * K) / (w * Lw + r * Kw) * Lw ∧
      (w * L + r * K) / (w * Lw + r * Kw) * Kw < K := by
  rw [leamerCapitalAbundant, div_lt_div_iff₀ hLw hKw] at habund
  have hden : 0 < w * Lw + r * Kw := by positivity
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith

/-- Feenstra, p. 40: with balanced trade, `s = (wL + rK)/(wL w + rK w)`, the value of the
factor content of trade is zero, `w F_L + r F_K = 0`, so the line from the endowment point to the
consumption point has slope `F_K / F_L = -w/r`, the factor price ratio. -/
theorem leamer_balanced_slope {K L Kw Lw w r : ℝ} (hden : w * Lw + r * Kw ≠ 0) (hr : r ≠ 0)
    (hFL : L - (w * L + r * K) / (w * Lw + r * Kw) * Lw ≠ 0) :
    w * (L - (w * L + r * K) / (w * Lw + r * Kw) * Lw) +
        r * (K - (w * L + r * K) / (w * Lw + r * Kw) * Kw) = 0 ∧
      (K - (w * L + r * K) / (w * Lw + r * Kw) * Kw) /
        (L - (w * L + r * K) / (w * Lw + r * Kw) * Lw) = -(w / r) := by
  have h0 : w * (L - (w * L + r * K) / (w * Lw + r * Kw) * Lw) +
      r * (K - (w * L + r * K) / (w * Lw + r * Kw) * Kw) = 0 := by
    field_simp
    ring
  refine ⟨h0, ?_⟩
  set FL := L - (w * L + r * K) / (w * Lw + r * Kw) * Lw
  set FK := K - (w * L + r * K) / (w * Lw + r * Kw) * Kw
  rw [div_eq_iff hFL]
  field_simp
  linarith

/-- Feenstra, p. 40, **printed claim false as stated**: "since the consumption point must lie
on the diagonal, it is necessarily to the right of and below the endowment point". Without
balanced trade this fails: with `L = 1`, `K = 2`, `L w = K w = 10` (capital abundant) and a
trade surplus giving `s = 1/20`, the consumption point `(1/2, 1/2)` is to the left of and below
`(1, 2)`. -/
theorem leamer_diagram_printed_false :
    ¬ ∀ K L Kw Lw s : ℝ, 0 < K → 0 < L → 0 < Kw → 0 < Lw → 0 < s → s ≤ 1 →
      leamerCapitalAbundant K L Kw Lw → L < s * Lw ∧ s * Kw < K := by
  intro h
  have := (h 2 1 10 10 (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [leamerCapitalAbundant]; norm_num)).1
  norm_num at this

/-- Feenstra, p. 41 and fn 7: with a large enough trade surplus a capital-abundant country
exports the services of both factors (`F_K > 0` and `F_L > 0`), as the United States did in
1947; Leamer's comparison (2.3) still holds. Instance: `L = 1`, `K = 2`, `L w = K w = 10`,
`s = 1/20`. -/
theorem leamer_both_exported :
    let K : ℝ := 2
    let L : ℝ := 1
    let Kw : ℝ := 10
    let Lw : ℝ := 10
    let s : ℝ := 1 / 20
    leamerCapitalAbundant K L Kw Lw ∧ 0 < K - s * Kw ∧ 0 < L - s * Lw ∧
      (K - (K - s * Kw)) / (L - (L - s * Lw)) < K / L := by
  norm_num [leamerCapitalAbundant]

/-- Feenstra, fn 7, p. 41 (Brecher and Choudhri 1982a): with `F_L = L - s L w` and
`s = p·D / p·D w` (fn 5), country `i` exports labour services exactly when its per capita
expenditure is below the world average: `F_L > 0 ↔ p·D/L < p·D w/L w`. -/
theorem brecherChoudhri_footnote_7 {L Lw FL s pD pDw : ℝ} (hFL : FL = L - s * Lw)
    (hs : s = pD / pDw) (hL : 0 < L) (hLw : 0 < Lw) (hpDw : 0 < pDw) :
    0 < FL ↔ pD / L < pDw / Lw := by
  rw [hFL, hs, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hpDw, div_lt_div_iff₀ hL hLw]
  constructor <;> intro h <;> linarith

end Feenstra.HeckscherOhlin
