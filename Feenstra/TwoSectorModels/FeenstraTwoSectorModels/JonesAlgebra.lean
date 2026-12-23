/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Jones' algebra: cost shares and employment shares (Feenstra, Chapter 1, pp. 13–17)

The algebra behind the comparative statics of the 2 × 2 model, in the cost shares `θᵢⱼ` and
the employment shares `λᵢⱼ` and the percentage changes ("hats"). The hats are plain real numbers
here; `StolperSamuelson.lean` and `Rybczynski.lean` show that they are exact logarithmic
derivatives along smooth paths and that the hypotheses below then hold.

* (1.10): the inverse of the cost-share matrix (`equation_1_10`, `equation_1_10_matrix`);
* (1.11): `|θ| = θ1L θ2K − θ1K θ2L = θ1L − θ2L = θ2K − θ1K` (`equation_1_11`);
* footnote 9: `L1/K1 > L2/K2 ⇔ θ1L > θ2L` at common factor prices (`footnote_9`), with the
  cost share `jonesCostShare`;
* (1.12a), (1.12b) (`equation_1_12a`, `equation_1_12b`) and the magnification effect (1.13)
  `ŵ > p̂1 > p̂2 > r̂` (`equation_1_13`), via "a price change is a weighted average of the factor
  price changes" (`jonesWeightedAverage_between`);
* (1.15) the inverse of the employment-share matrix (`equation_1_15`), (1.16)
  `|λ| = λ1L − λ1K = λ2K − λ2L` (`equation_1_16`), footnote 10 (`footnote_10`), and the
  Rybczynski magnification (1.17) `ŷ1 > L̂ > 0 > ŷ2` (`equation_1_17`, with the general form
  `ŷ1 > L̂ > K̂ > ŷ2` in `jonesMagnification_endowments`);
* the positivity of `θ1K` in (1.12a) is needed (`equation_1_12a_needs_capital_share`);
* numerical instances of the hypothesis bundles (`equation_1_13_instance`,
  `equation_1_17_instance`).
-/

namespace Feenstra.TwoSectorModels

/-- Feenstra, p. 14: the cost share of a factor in an industry, `θ = w a / (w a + r a')`, where
`w` is the price and `a` the unit requirement of the factor, and `r`, `a'` those of the other
factor. -/
noncomputable def jonesCostShare (w a r a' : ℝ) : ℝ := w * a / (w * a + r * a')

/-- Feenstra, p. 14: the two cost shares of an industry sum to one, `θiL + θiK = 1`. -/
theorem jonesCostShare_add {w r aL aK : ℝ} (hw : 0 < w) (hr : 0 < r) (haL : 0 < aL)
    (haK : 0 < aK) : jonesCostShare w aL r aK + jonesCostShare r aK w aL = 1 := by
  unfold jonesCostShare
  have : 0 < w * aL + r * aK := by positivity
  rw [add_comm (r * aK) (w * aL), ← add_div, div_self this.ne']

/-- Feenstra, p. 14: the cost shares lie strictly between zero and one. -/
theorem jonesCostShare_mem_Ioo {w r aL aK : ℝ} (hw : 0 < w) (hr : 0 < r) (haL : 0 < aL)
    (haK : 0 < aK) : 0 < jonesCostShare w aL r aK ∧ jonesCostShare w aL r aK < 1 := by
  unfold jonesCostShare
  have h1 : 0 < w * aL := by positivity
  have h2 : 0 < r * aK := by positivity
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Feenstra, (1.10), p. 14: the system `p̂1 = θ1L ŵ + θ1K r̂`, `p̂2 = θ2L ŵ + θ2K r̂` (1.9′)
has the unique solution `ŵ = (θ2K p̂1 − θ1K p̂2)/|θ|`, `r̂ = (θ1L p̂2 − θ2L p̂1)/|θ|` when
`|θ| = θ1L θ2K − θ1K θ2L ≠ 0`. -/
theorem equation_1_10 {θ1L θ1K θ2L θ2K : ℝ} (hθ : θ1L * θ2K - θ1K * θ2L ≠ 0)
    (p1 p2 wh rh : ℝ) :
    (p1 = θ1L * wh + θ1K * rh ∧ p2 = θ2L * wh + θ2K * rh) ↔
      (wh = (θ2K * p1 - θ1K * p2) / (θ1L * θ2K - θ1K * θ2L) ∧
        rh = (θ1L * p2 - θ2L * p1) / (θ1L * θ2K - θ1K * θ2L)) := by
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hθ, e1, e2]; ring
    · rw [eq_div_iff hθ, e1, e2]; ring
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hθ]; ring
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hθ]; ring

/-- Feenstra, (1.10), p. 14, in matrix form: `|θ|⁻¹ [[θ2K, −θ1K], [−θ2L, θ1L]]` is the inverse of
the cost-share matrix `[[θ1L, θ1K], [θ2L, θ2K]]`. -/
theorem equation_1_10_matrix {θ1L θ1K θ2L θ2K : ℝ} (hθ : θ1L * θ2K - θ1K * θ2L ≠ 0) :
    !![θ1L, θ1K; θ2L, θ2K] *
        ((θ1L * θ2K - θ1K * θ2L)⁻¹ • !![θ2K, -θ1K; -θ2L, θ1L]) = 1 := by
  rw [Matrix.mul_smul]
  have h : !![θ1L, θ1K; θ2L, θ2K] * !![θ2K, -θ1K; -θ2L, θ1L] =
      (θ1L * θ2K - θ1K * θ2L) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h, smul_smul, inv_mul_cancel₀ hθ, one_smul]

/-- Feenstra, (1.11), p. 14: with `θiL + θiK = 1`, the determinant of the cost-share matrix is
`|θ| = θ1L θ2K − θ1K θ2L = θ1L − θ2L = θ2K − θ1K`. -/
theorem equation_1_11 {θ1L θ1K θ2L θ2K : ℝ} (h1 : θ1L + θ1K = 1) (h2 : θ2L + θ2K = 1) :
    θ1L * θ2K - θ1K * θ2L = θ1L - θ2L ∧ θ1L - θ2L = θ2K - θ1K := by
  constructor
  · have e1 : θ1K = 1 - θ1L := by linarith
    have e2 : θ2K = 1 - θ2L := by linarith
    rw [e1, e2]; ring
  · linarith

/-- Feenstra, footnote 9, p. 14: at common factor prices `w, r > 0`, industry 1 is labour
intensive, `L1/K1 > L2/K2` (with `Li = yi aiL`, `Ki = yi aiK`), if and only if its labour cost
share is larger, `θ1L > θ2L`. -/
theorem footnote_9 {w r a1L a1K a2L a2K y1 y2 : ℝ} (hw : 0 < w) (hr : 0 < r) (h1L : 0 < a1L)
    (h1K : 0 < a1K) (h2L : 0 < a2L) (h2K : 0 < a2K) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    (y2 * a2L) / (y2 * a2K) < (y1 * a1L) / (y1 * a1K) ↔
      jonesCostShare w a2L r a2K < jonesCostShare w a1L r a1K := by
  unfold jonesCostShare
  rw [mul_div_mul_left _ _ hy1.ne', mul_div_mul_left _ _ hy2.ne', div_lt_div_iff₀ h2K h1K,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have hd : (0 : ℝ) < a1L * a2K - a2L * a1K := by linarith
    nlinarith [mul_pos hw hr, mul_pos (mul_pos hw hr) hd]
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have hd : (0 : ℝ) ≤ a2L * a1K - a1L * a2K := by linarith
    nlinarith [mul_pos hw hr, mul_nonneg (mul_pos hw hr).le hd]

/-- Feenstra, p. 15: since the cost shares sum to one, a price change `p̂ = θL ŵ + θK r̂` is a
weighted average of the factor price changes and lies strictly between them when `ŵ > r̂`
and both shares are positive. -/
theorem jonesWeightedAverage_between {θL θK wh rh : ℝ} (h : θL + θK = 1) (hL : 0 < θL)
    (hK : 0 < θK) (hwr : rh < wh) : rh < θL * wh + θK * rh ∧ θL * wh + θK * rh < wh := by
  have e : θK = 1 - θL := by linarith
  subst e
  constructor <;> nlinarith

/-- Feenstra, (1.12a), p. 14: if industry 1 is labour intensive (`|θ| = θ2K − θ1K > 0`) and
`p̂1 > p̂2`, then `ŵ = [(θ2K − θ1K) p̂1 + θ1K (p̂1 − p̂2)]/(θ2K − θ1K) > p̂1` (strict when
`θ1K > 0`). -/
theorem equation_1_12a {θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h1K : 0 < θ1K) (e1 : p1 = θ1L * wh + θ1K * rh)
    (e2 : p2 = θ2L * wh + θ2K * rh) (hp : p2 < p1) :
    wh = ((θ2K - θ1K) * p1 + θ1K * (p1 - p2)) / (θ2K - θ1K) ∧ p1 < wh := by
  have hdet : θ2K - θ1K ≠ 0 := by linarith
  have hsol := (equation_1_10 (by rw [(equation_1_11 h1 h2).1]; linarith) p1 p2 wh rh).1 ⟨e1, e2⟩
  refine ⟨?_, ?_⟩
  · rw [hsol.1, (equation_1_11 h1 h2).1, (equation_1_11 h1 h2).2]
    congr 1; ring
  · have hpos : 0 < θ2K - θ1K := by linarith
    have : wh = p1 + θ1K * (p1 - p2) / (θ2K - θ1K) := by
      rw [hsol.1, (equation_1_11 h1 h2).1, (equation_1_11 h1 h2).2]
      field_simp; ring
    rw [this]
    have : 0 < θ1K * (p1 - p2) / (θ2K - θ1K) := div_pos (mul_pos h1K (by linarith)) hpos
    linarith

/-- Feenstra, (1.12b), p. 14: in the same setting
`r̂ = [(θ1L − θ2L) p̂2 − θ2L (p̂1 − p̂2)]/(θ1L − θ2L) < p̂2` (strict when `θ2L > 0`). -/
theorem equation_1_12b {θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h2L : 0 < θ2L) (e1 : p1 = θ1L * wh + θ1K * rh)
    (e2 : p2 = θ2L * wh + θ2K * rh) (hp : p2 < p1) :
    rh = ((θ1L - θ2L) * p2 - θ2L * (p1 - p2)) / (θ1L - θ2L) ∧ rh < p2 := by
  have hsol := (equation_1_10 (by rw [(equation_1_11 h1 h2).1]; linarith) p1 p2 wh rh).1 ⟨e1, e2⟩
  have hpos : 0 < θ1L - θ2L := by linarith
  refine ⟨?_, ?_⟩
  · rw [hsol.2, (equation_1_11 h1 h2).1]
    congr 1; ring
  · have : rh = p2 - θ2L * (p1 - p2) / (θ1L - θ2L) := by
      rw [hsol.2, (equation_1_11 h1 h2).1]
      field_simp; ring
    rw [this]
    have : 0 < θ2L * (p1 - p2) / (θ1L - θ2L) := div_pos (mul_pos h2L (by linarith)) hpos
    linarith

/-- Feenstra, (1.13), p. 15 (Jones's magnification effect): if industry 1 is labour intensive,
`θ1L > θ2L`, the shares `θ1K, θ2L` are positive and `p̂1 > p̂2`, then `ŵ > p̂1 > p̂2 > r̂`. -/
theorem equation_1_13 {θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h1K : 0 < θ1K) (h2L : 0 < θ2L)
    (e1 : p1 = θ1L * wh + θ1K * rh) (e2 : p2 = θ2L * wh + θ2K * rh) (hp : p2 < p1) :
    p1 < wh ∧ p2 < p1 ∧ rh < p2 :=
  ⟨(equation_1_12a h1 h2 hθ h1K e1 e2 hp).2, hp, (equation_1_12b h1 h2 hθ h2L e1 e2 hp).2⟩

/-- Feenstra, (1.15), p. 17: the system `λ1L ŷ1 + λ2L ŷ2 = L̂`, `λ1K ŷ1 + λ2K ŷ2 = K̂` (1.14′)
has the unique solution `ŷ1 = (λ2K L̂ − λ2L K̂)/|λ|`, `ŷ2 = (λ1L K̂ − λ1K L̂)/|λ|` when
`|λ| = λ1L λ2K − λ2L λ1K ≠ 0`. -/
theorem equation_1_15 {lam1L lam2L lam1K lam2K : ℝ} (hlam : lam1L * lam2K - lam2L * lam1K ≠ 0)
    (y1 y2 Lh Kh : ℝ) :
    (lam1L * y1 + lam2L * y2 = Lh ∧ lam1K * y1 + lam2K * y2 = Kh) ↔
      (y1 = (lam2K * Lh - lam2L * Kh) / (lam1L * lam2K - lam2L * lam1K) ∧
        y2 = (lam1L * Kh - lam1K * Lh) / (lam1L * lam2K - lam2L * lam1K)) := by
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hlam, ← e1, ← e2]; ring
    · rw [eq_div_iff hlam, ← e1, ← e2]; ring
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hlam]; ring
    · rw [e1, e2, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hlam]; ring

/-- Feenstra, (1.16), p. 17: with `λ1L + λ2L = 1` and `λ1K + λ2K = 1`, the determinant of the
employment-share matrix is `|λ| = λ1L λ2K − λ2L λ1K = λ1L − λ1K = λ2K − λ2L`. -/
theorem equation_1_16 {lam1L lam2L lam1K lam2K : ℝ} (hL : lam1L + lam2L = 1)
    (hK : lam1K + lam2K = 1) :
    lam1L * lam2K - lam2L * lam1K = lam1L - lam1K ∧ lam1L - lam1K = lam2K - lam2L := by
  constructor
  · have e1 : lam2L = 1 - lam1L := by linarith
    have e2 : lam2K = 1 - lam1K := by linarith
    rw [e1, e2]; ring
  · linarith

/-- Feenstra, footnote 10, p. 17: with `L = L1 + L2`, `K = K1 + K2` (all positive) and the
employment shares `λiL = Li/L`, `λiK = Ki/K`, `L1/K1 > L/K > L2/K2` if and only if
`λ1L > λ1K` and `λ2K > λ2L`. -/
theorem footnote_10 {L1 L2 K1 K2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hK1 : 0 < K1)
    (hK2 : 0 < K2) :
    ((L1 + L2) / (K1 + K2) < L1 / K1 ∧ L2 / K2 < (L1 + L2) / (K1 + K2)) ↔
      (K1 / (K1 + K2) < L1 / (L1 + L2) ∧ L2 / (L1 + L2) < K2 / (K1 + K2)) := by
  have hL : 0 < L1 + L2 := by linarith
  have hK : 0 < K1 + K2 := by linarith
  rw [div_lt_div_iff₀ hK hK1, div_lt_div_iff₀ hK2 hK, div_lt_div_iff₀ hK hL,
    div_lt_div_iff₀ hL hK]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- Feenstra, (1.14′)–(1.17), p. 17, general form of the Rybczynski magnification: if industry 1
is labour intensive, `λ1L > λ1K`, all four employment shares are positive and `L̂ > K̂`, then
`ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem jonesMagnification_endowments {lam1L lam2L lam1K lam2K y1 y2 Lh Kh : ℝ}
    (hL : lam1L + lam2L = 1) (hK : lam1K + lam2K = 1) (hlam : lam1K < lam1L) (h1L : 0 < lam1L)
    (h2L : 0 < lam2L) (h1K : 0 < lam1K)
    (h2K : 0 < lam2K) (e1 : lam1L * y1 + lam2L * y2 = Lh) (e2 : lam1K * y1 + lam2K * y2 = Kh)
    (hLK : Kh < Lh) : Lh < y1 ∧ Kh < Lh ∧ y2 < Kh := by
  -- `L̂ − K̂ = (λ1L − λ1K)(ŷ1 − ŷ2)`, so `ŷ1 > ŷ2`; then both hats are weighted averages.
  have hdiff : Lh - Kh = (lam1L - lam1K) * (y1 - y2) := by
    rw [← e1, ← e2]
    have : lam2L = 1 - lam1L := by linarith
    have : lam2K = 1 - lam1K := by linarith
    subst_vars; ring
  have hy : y2 < y1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have a1 := jonesWeightedAverage_between hL h1L h2L hy
  have a2 := jonesWeightedAverage_between hK h1K h2K hy
  rw [e1] at a1
  rw [e2] at a2
  exact ⟨a1.2, hLK, a2.1⟩

/-- Feenstra, (1.17), p. 17: if industry 1 is labour intensive (`λ1L > λ1K`), the shares are
positive, `L̂ > 0` and `K̂ = 0`, then `ŷ1 = λ2K L̂/(λ2K − λ2L) > L̂ > 0 > ŷ2 = −λ1K L̂/|λ|`. -/
theorem equation_1_17 {lam1L lam2L lam1K lam2K y1 y2 Lh : ℝ} (hL : lam1L + lam2L = 1)
    (hK : lam1K + lam2K = 1) (hlam : lam1K < lam1L) (h1L : 0 < lam1L) (h2L : 0 < lam2L)
    (h1K : 0 < lam1K)
    (h2K : 0 < lam2K) (e1 : lam1L * y1 + lam2L * y2 = Lh) (e2 : lam1K * y1 + lam2K * y2 = 0)
    (hLh : 0 < Lh) :
    y1 = lam2K / (lam2K - lam2L) * Lh ∧ y2 = -(lam1K / (lam1L * lam2K - lam2L * lam1K)) * Lh ∧
      Lh < y1 ∧ 0 < Lh ∧ y2 < 0 := by
  have hdet : lam1L * lam2K - lam2L * lam1K ≠ 0 := by
    rw [(equation_1_16 hL hK).1]; linarith
  have hsol := (equation_1_15 hdet y1 y2 Lh 0).1 ⟨e1, e2⟩
  have hm := jonesMagnification_endowments hL hK hlam h1L h2L h1K h2K e1 e2 hLh
  refine ⟨?_, ?_, hm.1, hLh, hm.2.2⟩
  · rw [hsol.1, (equation_1_16 hL hK).1, (equation_1_16 hL hK).2]
    ring
  · rw [hsol.2]
    ring

/-- Non-vacuity of (1.13): its hypotheses hold for the cost shares
`θ = ((2/3, 1/3), (1/3, 2/3))` with `ŵ = 1, r̂ = 0`, so `p̂ = (2/3, 1/3)`. -/
theorem equation_1_13_instance : ∃ θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ,
    θ1L + θ1K = 1 ∧ θ2L + θ2K = 1 ∧ θ2L < θ1L ∧ 0 < θ1K ∧ 0 < θ2L ∧
      p1 = θ1L * wh + θ1K * rh ∧ p2 = θ2L * wh + θ2K * rh ∧ p2 < p1 :=
  ⟨2 / 3, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 1 / 3, 1, 0, by norm_num⟩

/-- Non-vacuity of (1.17): its hypotheses hold for the employment shares
`λ1L = 2/3, λ2L = 1/3, λ1K = 1/3, λ2K = 2/3` with `L̂ = 1, K̂ = 0` and `ŷ = (2, −1)`. -/
theorem equation_1_17_instance : ∃ lam1L lam2L lam1K lam2K y1 y2 Lh : ℝ,
    lam1L + lam2L = 1 ∧ lam1K + lam2K = 1 ∧ lam1K < lam1L ∧ 0 < lam1L ∧ 0 < lam2L ∧
      0 < lam1K ∧ 0 < lam2K ∧ lam1L * y1 + lam2L * y2 = Lh ∧ lam1K * y1 + lam2K * y2 = 0 ∧
      0 < Lh :=
  ⟨2 / 3, 1 / 3, 1 / 3, 2 / 3, 2, -1, 1, by norm_num⟩

/-- The positivity of the capital share `θ1K` in (1.12a) is needed (the book leaves it
implicit): with `θ1 = (1, 0)`, `θ2 = (0, 1)`, `ŵ = 1`, `r̂ = 0`, industry 1 is labour intensive
and `p̂1 = 1 > p̂2 = 0`, but `ŵ = p̂1`, so the strict magnification `ŵ > p̂1` fails. -/
theorem equation_1_12a_needs_capital_share : ¬ ∀ θ1L θ1K θ2L θ2K p1 p2 wh rh : ℝ,
    θ1L + θ1K = 1 → θ2L + θ2K = 1 → θ2L < θ1L → p1 = θ1L * wh + θ1K * rh →
      p2 = θ2L * wh + θ2K * rh → p2 < p1 → p1 < wh := by
  intro h
  have := h 1 0 0 1 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

end Feenstra.TwoSectorModels
