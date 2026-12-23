/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Heckscher–Ohlin–Vanek model (Feenstra, Chapter 2, pp. 37–39, 48)

Countries `i : ι`, industries (goods) `j : γ` and primary factors `k : κ`, all finite. The total
factor requirements matrix is `A : Matrix κ γ ℝ` (rows factors, columns industries), the same in
every country; `Y i`, `D i` are country `i`'s output and consumption vectors, `T i = Y i - D i` its
net exports and `F i = A T i` the factor content of its trade.

* fn 4, p. 37: the total requirements `A = Ã(I - B)⁻¹` (`hovTotalRequirements`) give the direct
  factor use of the gross output needed for final output `Y` (`hov_footnote_4`), and satisfy
  `A = Ã + A B` (direct plus indirect requirements, `hov_footnote_4_recursion`).
* p. 38: identical homothetic tastes at common prices make consumption proportional to world
  consumption, `D i = s i • D w` with `s i` the income share (`hov_consumption_proportional`).
* **HOV theorem (2.1)**, p. 38: `A T i = V i - s i V w` (`hov_equation_2_1`); with the components
  (2.2a,b), p. 39 (`equation_2_2a`, `equation_2_2b`).
* p. 38–39: country `i` is abundant in factor `k` when `V i k / V w k > s i`, and then exports its
  services, `F i k > 0`; scarce factors are imported (`hov_abundant_iff_export`,
  `hov_scarce_iff_import`).
* fn 5–6, p. 38: `s i = p·D i / p·D w`, and with balanced trade `s i = GDP i / GDP w`
  (`hov_footnote_5`, `hov_footnote_6`); fn 13, p. 48: in general
  `s i = (GDP i - p·T i) / GDP w` (`hov_footnote_13`).
* p. 50: the factor contents of trade sum to zero over the world (`hov_world_factor_content`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset

variable {ι γ κ : Type*}

/-- Feenstra, fn 4, p. 37: the total (direct plus indirect) factor requirements
`A = Ã(I - B)⁻¹`, from the direct requirements `Ã` (factors × industries) and the input–output
matrix `B` (industries × industries). -/
noncomputable def hovTotalRequirements [Fintype γ] [DecidableEq γ] (Atil : Matrix κ γ ℝ)
    (B : Matrix γ γ ℝ) :
    Matrix κ γ ℝ :=
  Atil * (1 - B)⁻¹

/-- Feenstra, fn 4, p. 37: if `I - B` is invertible and the gross outputs `X` deliver final
outputs `Y` (`X = B X + Y`), then the direct factor use `Ã X` equals `A Y` with
`A = Ã(I - B)⁻¹`: the total requirements matrix measures all the primary factors used, directly
and through intermediate inputs, to produce final output `Y`. -/
theorem hov_footnote_4 [Fintype γ] [DecidableEq γ] (Atil : Matrix κ γ ℝ) (B : Matrix γ γ ℝ)
    (hB : IsUnit (1 - B).det) (X Y : γ → ℝ) (hX : X = B *ᵥ X + Y) :
    Atil *ᵥ X = hovTotalRequirements Atil B *ᵥ Y := by
  have hY : Y = (1 - B) *ᵥ X := by
    rw [sub_mulVec, one_mulVec]
    exact eq_sub_of_add_eq' hX.symm
  have hX' : X = (1 - B)⁻¹ *ᵥ Y := by
    rw [hY, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  rw [hovTotalRequirements, ← mulVec_mulVec, ← hX']

/-- Feenstra, fn 4, p. 37: the total requirements are the direct requirements plus the factors
used indirectly through intermediate inputs, `A = Ã + A B`. -/
theorem hov_footnote_4_recursion [Fintype γ] [DecidableEq γ] (Atil : Matrix κ γ ℝ)
    (B : Matrix γ γ ℝ)
    (hB : IsUnit (1 - B).det) :
    hovTotalRequirements Atil B = Atil + hovTotalRequirements Atil B * B := by
  have h : hovTotalRequirements Atil B * (1 - B) = Atil := by
    rw [hovTotalRequirements, Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  exact eq_add_of_sub_eq h

/-- Feenstra, p. 38: identical and homothetic tastes. If every country faces the same prices and
the common demand function `d` is linear in income (`d I = I • d 1`), then each country's
consumption is proportional to world consumption, `D i = s i • D w`, with `s i` its share of
world income. -/
theorem hov_consumption_proportional [Fintype ι] (d : ℝ → γ → ℝ) (hhom : ∀ I, d I = I • d 1)
    (I : ι → ℝ) (hI : ∑ j, I j ≠ 0) (i : ι) :
    d (I i) = (I i / ∑ j, I j) • ∑ j, d (I j) := by
  have hsum : ∑ j, d (I j) = (∑ j, I j) • d 1 := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hhom (I j)
  rw [hsum, smul_smul, div_mul_cancel₀ _ hI, hhom]

/-- Feenstra, **HOV theorem (2.1)**, p. 38. With full employment `A Y i = V i` in every country,
consumption proportional to world consumption `D i = s i • D w`, and world consumption equal to
world output `D w = ∑ j Y j`, the factor content of country `i`'s trade is
`F i = A T i = V i - s i V w`, where `V w = ∑ j V j`. -/
theorem hov_equation_2_1 [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ) (Y D : ι → γ → ℝ)
    (V : ι → κ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) :
    A *ᵥ (Y i - D i) = V i - s i • ∑ j, V j := by
  rw [mulVec_sub, hfull, hD, mulVec_smul, hDw, mulVec_sum]
  simp only [hfull]

/-- Feenstra, (2.2a), p. 39: the capital component of the HOV equation, `F_K = K - s K w`. -/
theorem equation_2_2a [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ) (Y D : ι → γ → ℝ) (V : ι → κ → ℝ)
    (s : ι → ℝ)
    (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) (capital : κ) :
    (A *ᵥ (Y i - D i)) capital = V i capital - s i * ∑ j, V j capital := by
  rw [hov_equation_2_1 A Y D V s Dw hfull hD hDw i]
  simp [Finset.sum_apply]

/-- Feenstra, (2.2b), p. 39: the labour component of the HOV equation, `F_L = L - s L w`. -/
theorem equation_2_2b [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ) (Y D : ι → γ → ℝ) (V : ι → κ → ℝ)
    (s : ι → ℝ)
    (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (i : ι) (labour : κ) :
    (A *ᵥ (Y i - D i)) labour = V i labour - s i * ∑ j, V j labour :=
  equation_2_2a A Y D V s Dw hfull hD hDw i labour

/-- Feenstra, p. 38–39: country `i` is **abundant** in factor `k` when its share of the world
endowment of `k` exceeds its consumption share, `V i k / V w k > s i`. -/
def hovAbundant (Vik Vwk si : ℝ) : Prop :=
  si < Vik / Vwk

/-- Feenstra, p. 38–39: under the HOV equation `F = V - s V w` (component `k`) with `V w k > 0`,
country `i` exports the services of factor `k` (`F > 0`) exactly when it is abundant in `k`. -/
theorem hov_abundant_iff_export {F Vik Vwk si : ℝ} (hF : F = Vik - si * Vwk) (hVw : 0 < Vwk) :
    0 < F ↔ hovAbundant Vik Vwk si := by
  rw [hovAbundant, lt_div_iff₀ hVw, hF, sub_pos]

/-- Feenstra, p. 39: under the HOV equation, country `i` imports the services of factor `k`
(`F < 0`) exactly when it is scarce in `k`, `V i k / V w k < s i`. -/
theorem hov_scarce_iff_import {F Vik Vwk si : ℝ} (hF : F = Vik - si * Vwk) (hVw : 0 < Vwk) :
    F < 0 ↔ Vik / Vwk < si := by
  rw [div_lt_iff₀ hVw, hF, sub_neg]

/-- Feenstra, fn 5, p. 38: with prices `p`, `D i = s i • D w` gives `p·D i = s i (p·D w)`, so
`s i = p·D i / p·D w`. -/
theorem hov_footnote_5 [Fintype γ] (p Di Dw : γ → ℝ) (si : ℝ) (hD : Di = si • Dw)
    (hp : p ⬝ᵥ Dw ≠ 0) :
    si = p ⬝ᵥ Di / p ⬝ᵥ Dw := by
  rw [hD, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hp]

/-- Feenstra, fn 6, p. 38: if trade is balanced in country `i` (`p·D i = p·Y i`) and world
consumption equals world output, then `s i = p·Y i / p·Y w = GDP i / GDP w`. -/
theorem hov_footnote_6 [Fintype ι] [Fintype γ] (p : γ → ℝ) (Y D : ι → γ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (i : ι)
    (hD : D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (hbal : p ⬝ᵥ D i = p ⬝ᵥ Y i)
    (hp : ∑ j, p ⬝ᵥ Y j ≠ 0) :
    s i = p ⬝ᵥ Y i / ∑ j, p ⬝ᵥ Y j := by
  have hw : p ⬝ᵥ Dw = ∑ j, p ⬝ᵥ Y j := by rw [hDw, dotProduct_sum]
  rw [← hbal, ← hw]
  exact hov_footnote_5 p (D i) Dw (s i) hD (hw ▸ hp)

/-- Feenstra, fn 13, p. 48: without balanced trade, since `GDP i = p·Y i = p·D i + p·T i`,
the consumption share is `s i = (GDP i - p·T i) / GDP w`. -/
theorem hov_footnote_13 [Fintype ι] [Fintype γ] (p : γ → ℝ) (Y D : ι → γ → ℝ) (s : ι → ℝ)
    (Dw : γ → ℝ) (i : ι)
    (hD : D i = s i • Dw) (hDw : Dw = ∑ j, Y j) (hp : ∑ j, p ⬝ᵥ Y j ≠ 0) :
    s i = (p ⬝ᵥ Y i - p ⬝ᵥ (Y i - D i)) / ∑ j, p ⬝ᵥ Y j := by
  have hw : p ⬝ᵥ Dw = ∑ j, p ⬝ᵥ Y j := by rw [hDw, dotProduct_sum]
  rw [dotProduct_sub, sub_sub_cancel, ← hw]
  exact hov_footnote_5 p (D i) Dw (s i) hD (hw ▸ hp)

/-- Feenstra, p. 50: when the consumption shares sum to one, the factor contents of trade
`V i - s i V w` from (2.1) sum to zero over all countries: world exports of factor services
equal world imports. -/
theorem hov_world_factor_content [Fintype ι] (V : ι → κ → ℝ) (s : ι → ℝ) (hs : ∑ i, s i = 1) :
    ∑ i, (V i - s i • ∑ j, V j) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, sub_self]

/-- Feenstra, p. 38 and p. 50: in the HOV economy (with the consumption shares summing to one)
the factor contents of trade `A T i` sum to zero over the world. -/
theorem hov_world_factor_content_trade [Fintype ι] [Fintype γ] (A : Matrix κ γ ℝ)
    (Y D : ι → γ → ℝ) (V : ι → κ → ℝ)
    (s : ι → ℝ) (Dw : γ → ℝ) (hfull : ∀ i, A *ᵥ Y i = V i) (hD : ∀ i, D i = s i • Dw)
    (hDw : Dw = ∑ j, Y j) (hs : ∑ i, s i = 1) :
    ∑ i, A *ᵥ (Y i - D i) = 0 := by
  rw [Finset.sum_congr rfl fun i _ => hov_equation_2_1 A Y D V s Dw hfull hD hDw i]
  exact hov_world_factor_content V s hs

end Feenstra.HeckscherOhlin
