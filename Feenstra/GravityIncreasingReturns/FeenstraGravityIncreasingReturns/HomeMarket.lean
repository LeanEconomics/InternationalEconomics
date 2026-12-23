/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.BorderEffects
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Block

/-!
# The home market effect

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 163–165, (5.40)–(5.47), fn 16,
and the Krugman (1980) theorem. Wages are one; a share `φ` of income `Lʲ` is spent on the
differentiated good; prices `pⁱʲ` are fixed.

* fn 16: with `U = c₀^{1−φ}(Σᵢ Nⁱcᵢ^{(σ−1)/σ})^{φσ/(σ−1)}`, the consumer spends `(1−φ)L` on the
  homogeneous good and `φL` on the differentiated goods, demanding (5.40)
  `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}φLʲ/Pʲ` (`homeMarket_footnote16`, from `equation_5_24`, `equation_5_25`
  and the weighted AM–GM inequality).
* (5.42): if every `cⁱʲ` stays fixed, `(σ−1)P̂ʲ + L̂ʲ = 0`, where `ẑ = d ln z`
  (`equation_5_42`).
* (5.43): `P̂ʲ = (1/(1−σ)) Σᵢ N̂ⁱφⁱʲ`, `φⁱʲ = Nⁱ(pⁱʲ/Pʲ)^{1−σ}` (`equation_5_43`); hence (5.44)
  `L̂ʲ = Σᵢ N̂ⁱφⁱʲ` (`equation_5_44`).
* (5.45)–(5.47), two countries: `|Φ| = φ¹¹ − φ¹² = φ²² − φ²¹ > 0` (`equation_5_46`), the
  solution (`equation_5_45`) and `N̂¹ > L̂¹ > 0 > N̂²` when only country 1 grows (`equation_5_47`).
* Invertibility of `Φ` (p. 164, "for example if `φⁱⁱ > φⁱʲ`"): true for two and for three
  countries (`homeMarket_det_pos_two`, `homeMarket_det_pos_three`), **false for four or more**: an
  explicit positive, column-stochastic `4 × 4` matrix with each `φⁱⁱ` the strict maximum of its
  row and `det Φ = 0` (`homeMarket_invertible_printed_false`), extended to every `C = 4 + m`
  (`homeMarket_singular_of_four_le`).
* **Krugman (1980) theorem** (p. 165): starting from symmetry, when country 1 grows it produces
  more products than country 2 and becomes a net exporter of the differentiated good,
  `X¹² > X²¹` (`krugman1980`). The text's "`X²¹ > X¹²`" is the wrong way round
  (`krugman1980_netExporter_printed_false`); a concrete instance (`krugman1980_example`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Filter Topology Matrix

/-! ### fn 16 and (5.40) -/

/-- The weighted AM–GM step: for `0 < φ < 1`, `0 ≤ E ≤ L`,
`(L − E)^{1−φ}E^φ ≤ ((1−φ)L)^{1−φ}(φL)^φ`. -/
theorem homeMarket_amgm {φ L E : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hE : 0 ≤ E) (hEL : E ≤ L) :
    (L - E) ^ (1 - φ) * E ^ φ ≤ ((1 - φ) * L) ^ (1 - φ) * (φ * L) ^ φ := by
  have h1 : 0 < 1 - φ := by linarith
  have hL : 0 ≤ L := le_trans hE hEL
  have hLE : 0 ≤ L - E := sub_nonneg.2 hEL
  have key := geom_mean_le_arith_mean2_weighted (p₁ := (L - E) / (1 - φ)) (p₂ := E / φ) h1.le
    hφ0.le (div_nonneg hLE h1.le) (div_nonneg hE hφ0.le) (by ring : (1 - φ) + φ = 1)
  rw [div_rpow hLE h1.le, div_rpow hE hφ0.le] at key
  have e1 : (1 - φ) * ((L - E) / (1 - φ)) + φ * (E / φ) = L := by field_simp; ring
  rw [e1] at key
  have ha : 0 < (1 - φ) ^ (1 - φ) := rpow_pos_of_pos h1 _
  have hb : 0 < φ ^ φ := rpow_pos_of_pos hφ0 _
  have e2 : ((1 - φ) * L) ^ (1 - φ) * (φ * L) ^ φ = (1 - φ) ^ (1 - φ) * φ ^ φ * L := by
    rw [mul_rpow h1.le hL, mul_rpow hφ0.le hL]
    have : L ^ (1 - φ) * L ^ φ = L := by
      rcases hL.lt_or_eq with hL' | hL'
      · rw [← rpow_add hL']; simp
      · rw [← hL', zero_rpow h1.ne', zero_mul]
    calc (1 - φ) ^ (1 - φ) * L ^ (1 - φ) * (φ ^ φ * L ^ φ) =
        (1 - φ) ^ (1 - φ) * φ ^ φ * (L ^ (1 - φ) * L ^ φ) := by ring
      _ = _ := by rw [this]
  rw [e2]
  have key' := mul_le_mul_of_nonneg_left key (mul_pos ha hb).le
  calc (L - E) ^ (1 - φ) * E ^ φ =
      (1 - φ) ^ (1 - φ) * φ ^ φ *
        ((L - E) ^ (1 - φ) / (1 - φ) ^ (1 - φ) * (E ^ φ / φ ^ φ)) := by field_simp
    _ ≤ _ := key'

/-- Feenstra, fn 16 and (5.40), p. 163: with utility
`U = c₀^{1−φ}(Σᵢ Nⁱcᵢ^{(σ−1)/σ})^{φσ/(σ−1)}`, income `L` (wage one, the homogeneous good the
numeraire) and `0 < φ < 1`, `σ > 1`, the bundle `c₀ = (1−φ)L`, `cᵢ = (pᵢ/P)^{−σ}φL/P` (the CES
demands (5.24) at expenditure `φL`) maximises `U` over all nonnegative bundles with
`c₀ + Σᵢ Nⁱpᵢcᵢ ≤ L`; it spends exactly the share `φ` on the differentiated goods. -/
theorem homeMarket_footnote16 {ι : Type*} [Fintype ι] [Nonempty ι] {N p : ι → ℝ}
    {σ φ L : ℝ} (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hL : 0 < L) (c₀ : ℝ) (c : ι → ℝ) (hc₀ : 0 ≤ c₀) (hc : ∀ i, 0 ≤ c i)
    (hbud : c₀ + ∑ i, N i * p i * c i ≤ L) :
    c₀ ^ (1 - φ) * (∑ i, N i * c i ^ ((σ - 1) / σ)) ^ (φ * σ / (σ - 1)) ≤
        ((1 - φ) * L) ^ (1 - φ) *
          (∑ i, N i * borderDemand N p σ (φ * L) i ^ ((σ - 1) / σ)) ^ (φ * σ / (σ - 1)) ∧
      (1 - φ) * L + ∑ i, N i * p i * borderDemand N p σ (φ * L) i = L ∧
      ∑ i, N i * p i * borderDemand N p σ (φ * L) i = φ * L := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ ≠ 1 := ne_of_gt hσ
  have h1φ : 0 < 1 - φ := by linarith
  set ρ := (σ - 1) / σ with hρ
  set e := φ * σ / (σ - 1) with he
  have hρ0 : 0 < ρ := div_pos (by linarith) hσ0
  have he0 : 0 < e := div_pos (mul_pos hφ0 hσ0) (by linarith)
  have hρe : ρ * e = φ := by rw [hρ, he]; field_simp
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  set P := borderPriceIndex N p σ with hPdef
  have hbudget := border_demand_budget (φ * L) hN hp hσ1
  refine ⟨?_, by rw [hbudget]; ring, hbudget⟩
  set E := ∑ i, N i * p i * c i with hE
  have hE0 : 0 ≤ E := sum_nonneg fun i _ => mul_nonneg (mul_pos (hN i) (hp i)).le (hc i)
  have hEL : E ≤ L := by linarith
  -- the CES subutility is at most `(E/P)^ρ`, so its `e`-th power is at most `(E/P)^φ`
  have hV0 : 0 ≤ ∑ i, N i * c i ^ ρ := sum_nonneg fun i _ =>
    mul_nonneg (hN i).le (rpow_nonneg (hc i) _)
  have hV : (∑ i, N i * c i ^ ρ) ^ e ≤ (E / P) ^ φ := by
    rcases hE0.lt_or_eq with hEpos | hEzero
    · have h24 := equation_5_24 hN hp hσ hEpos c hc le_rfl
      rw [equation_5_25 hN hp hσ0.ne' hσ1 hEpos] at h24
      calc (∑ i, N i * c i ^ ρ) ^ e ≤ ((E / P) ^ ρ) ^ e := rpow_le_rpow hV0 h24 he0.le
        _ = (E / P) ^ φ := by rw [← rpow_mul (div_pos hEpos hP).le, hρe]
    · have hci : ∀ i, c i = 0 := by
        intro i
        have hz := (sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (mul_pos (hN k) (hp k)).le (hc k)).1 hEzero.symm i (mem_univ i)
        rcases mul_eq_zero.1 hz with h | h
        · exact absurd h (mul_pos (hN i) (hp i)).ne'
        · exact h
      have : ∑ i, N i * c i ^ ρ = 0 := by simp [hci, zero_rpow hρ0.ne']
      rw [this, zero_rpow he0.ne']
      exact rpow_nonneg (div_nonneg hE0 hP.le) _
  have hc0' : c₀ ^ (1 - φ) ≤ (L - E) ^ (1 - φ) :=
    rpow_le_rpow hc₀ (by linarith) h1φ.le
  have hopt : (∑ i, N i * borderDemand N p σ (φ * L) i ^ ρ) ^ e = (φ * L / P) ^ φ := by
    rw [equation_5_25 hN hp hσ0.ne' hσ1 (mul_pos hφ0 hL), ← rpow_mul
      (div_pos (mul_pos hφ0 hL) hP).le, hρe]
  rw [hopt]
  have hPφ : 0 < P ^ φ := rpow_pos_of_pos hP _
  calc c₀ ^ (1 - φ) * (∑ i, N i * c i ^ ρ) ^ e ≤ (L - E) ^ (1 - φ) * (E / P) ^ φ :=
        mul_le_mul hc0' hV (rpow_nonneg hV0 _) (rpow_nonneg (by linarith) _)
    _ = (L - E) ^ (1 - φ) * E ^ φ / P ^ φ := by rw [div_rpow hE0 hP.le]; ring
    _ ≤ ((1 - φ) * L) ^ (1 - φ) * (φ * L) ^ φ / P ^ φ :=
        div_le_div_of_nonneg_right (homeMarket_amgm hφ0 hφ1 hE0 hEL) hPφ.le
    _ = ((1 - φ) * L) ^ (1 - φ) * (φ * L / P) ^ φ := by
        rw [div_rpow (mul_pos hφ0 hL).le hP.le]; ring

/-! ### (5.42)–(5.44): log-differentiation -/

/-- Feenstra, (5.42), p. 164: along a path `t ↦ (Lʲ(t), Pʲ(t))` of positive values, if the
demand (5.40) `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}φLʲ/Pʲ` stays fixed, then the log-derivatives `L̂ = (ln L)'`,
`P̂ = (ln P)'` satisfy `0 = (σ−1)P̂ʲ + L̂ʲ`, i.e. `P̂ʲ = −L̂ʲ/(σ−1)` for `σ ≠ 1`. -/
theorem equation_5_42 {L P : ℝ → ℝ} {p φ σ c t₀ Lhat Phat : ℝ} (hp : 0 < p) (hφ : 0 < φ)
    (hL : ∀ t, 0 < L t) (hP : ∀ t, 0 < P t) (hc : ∀ t, (p / P t) ^ (-σ) * (φ * L t / P t) = c)
    (hLd : HasDerivAt (fun t => log (L t)) Lhat t₀)
    (hPd : HasDerivAt (fun t => log (P t)) Phat t₀) (hσ : σ ≠ 1) :
    0 = (σ - 1) * Phat + Lhat ∧ Phat = -Lhat / (σ - 1) := by
  have e : ∀ t, log ((p / P t) ^ (-σ) * (φ * L t / P t)) =
      -σ * log p + log φ + log (L t) + (σ - 1) * log (P t) := by
    intro t
    have hq : 0 < p / P t := div_pos hp (hP t)
    rw [log_mul (rpow_pos_of_pos hq _).ne' (div_pos (mul_pos hφ (hL t)) (hP t)).ne',
      log_rpow hq, log_div hp.ne' (hP t).ne', log_div (mul_pos hφ (hL t)).ne' (hP t).ne',
      log_mul hφ.ne' (hL t).ne']
    ring
  have hd1 : HasDerivAt (fun t => -σ * log p + log φ + log (L t) + (σ - 1) * log (P t))
      (Lhat + (σ - 1) * Phat) t₀ := by
    have := ((hasDerivAt_const t₀ (-σ * log p + log φ)).add hLd).add (hPd.const_mul (σ - 1))
    convert this using 1
    ring
  have hd2 : HasDerivAt (fun t => -σ * log p + log φ + log (L t) + (σ - 1) * log (P t)) 0 t₀ := by
    have h : (fun t => -σ * log p + log φ + log (L t) + (σ - 1) * log (P t)) = fun _ => log c := by
      funext t
      rw [← e t, hc t]
    rw [h]
    exact hasDerivAt_const t₀ _
  have h0 := hd1.unique hd2
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ
  refine ⟨by linarith, ?_⟩
  field_simp
  linarith

/-- Feenstra, (5.43), p. 164: with prices `pⁱʲ > 0` fixed and the numbers of products `Nⁱ(t) > 0`
moving with derivatives `Ṅⁱ`, the log-derivative of the price index (5.25) is
`P̂ʲ = (1/(1−σ)) Σᵢ N̂ⁱφⁱʲ` with `N̂ⁱ = Ṅⁱ/Nⁱ` and shares `φⁱʲ = Nⁱ(pⁱʲ/Pʲ)^{1−σ}` (which sum to
one, `border_weights_sum`). (The text's `φⁱʲ = Nⁱʲ(⋯)` is a misprint for `Nⁱ`.) -/
theorem equation_5_43 {ι : Type*} [Fintype ι] [Nonempty ι] {N : ℝ → ι → ℝ} {N' p : ι → ℝ}
    {σ t₀ : ℝ} (hN : ∀ t i, 0 < N t i) (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1)
    (hNd : ∀ i, HasDerivAt (fun t => N t i) (N' i) t₀) :
    HasDerivAt (fun t => log (borderPriceIndex (N t) p σ))
      (1 / (1 - σ) * ∑ i, N' i / N t₀ i *
        (N t₀ i * (p i / borderPriceIndex (N t₀) p σ) ^ (1 - σ))) t₀ := by
  have hS : ∀ t, 0 < ∑ i, N t i * p i ^ (1 - σ) := fun t =>
    sum_pos (fun i _ => mul_pos (hN t i) (rpow_pos_of_pos (hp i) _)) univ_nonempty
  have e : (fun t => log (borderPriceIndex (N t) p σ)) =
      fun t => 1 / (1 - σ) * log (∑ i, N t i * p i ^ (1 - σ)) := by
    funext t
    rw [borderPriceIndex, log_rpow (hS t)]
  rw [e]
  have hsum : HasDerivAt (fun t => ∑ i, N t i * p i ^ (1 - σ)) (∑ i, N' i * p i ^ (1 - σ)) t₀ :=
    HasDerivAt.fun_sum fun i _ => (hNd i).mul_const _
  have hlog := (hsum.log (hS t₀).ne').const_mul (1 / (1 - σ))
  convert hlog using 2
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hP := borderPriceIndex_pos (σ := σ) (hN t₀) hp
  have hPr := borderPriceIndex_rpow (hN t₀) hp hσ
  rw [div_rpow (hp i).le hP.le, hPr]
  have := (hN t₀ i).ne'
  have := (hS t₀).ne'
  field_simp

/-- Feenstra, (5.44), p. 164: combining (5.42) and (5.43), `L̂ʲ = Σᵢ N̂ⁱφⁱʲ`. -/
theorem equation_5_44 {ι : Type*} [Fintype ι] {Nhat φ : ι → ℝ} {σ Lhat Phat : ℝ}
    (hσ : σ ≠ 1) (h42 : 0 = (σ - 1) * Phat + Lhat)
    (h43 : Phat = 1 / (1 - σ) * ∑ i, Nhat i * φ i) : Lhat = ∑ i, Nhat i * φ i := by
  have hs : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [h43] at h42
  field_simp at h42
  have h0 : (1 - σ) * (Lhat - ∑ i, Nhat i * φ i) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hs
  · linarith

/-! ### (5.45)–(5.47): two countries -/

/-- Feenstra, (5.46), p. 165: if the columns of the `2 × 2` share matrix sum to one,
`|Φ| = φ¹¹φ²² − φ¹²φ²¹ = φ¹¹ − φ¹² = φ²² − φ²¹`. -/
theorem equation_5_46 {a b c d : ℝ} (h1 : a + c = 1) (h2 : b + d = 1) :
    a * d - b * c = a - b ∧ a * d - b * c = d - c := by
  constructor <;> [skip; skip] <;>
  · have hc : c = 1 - a := by linarith
    have hd : d = 1 - b := by linarith
    subst hc hd
    ring

/-- Feenstra, p. 165: for two countries with columns of `Φ` summing to one, the determinant is
positive under `φⁱⁱ > φⁱʲ` (either row condition suffices). -/
theorem homeMarket_det_pos_two (Φ : Matrix (Fin 2) (Fin 2) ℝ) (hcol : ∀ j, ∑ i, Φ i j = 1)
    (hrow : Φ 0 1 < Φ 0 0) : 0 < Φ.det := by
  have h0 := hcol 0
  have h1 := hcol 1
  simp only [Fin.sum_univ_two] at h0 h1
  rw [det_fin_two, (equation_5_46 h0 h1).1]
  linarith

/-- Feenstra, (5.45), p. 164: for two countries with `|Φ| ≠ 0`, `(N̂¹, N̂²)Φ = (L̂¹, L̂²)` iff
`(N̂¹, N̂²) = (L̂¹, L̂²) adj(Φ)/|Φ|`, i.e.
`N̂¹ = (L̂¹φ²² − L̂²φ²¹)/|Φ|`, `N̂² = (−L̂¹φ¹² + L̂²φ¹¹)/|Φ|`. -/
theorem equation_5_45 {a b c d N1 N2 L1 L2 : ℝ} (hD : a * d - b * c ≠ 0) :
    (N1 * a + N2 * c = L1 ∧ N1 * b + N2 * d = L2) ↔
      (N1 = (L1 * d - L2 * c) / (a * d - b * c) ∧
        N2 = (-(L1 * b) + L2 * a) / (a * d - b * c)) := by
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hD]
    · linear_combination d * e1 - c * e2
    · linear_combination -b * e1 + a * e2
  · rintro ⟨e1, e2⟩
    rw [e1, e2]
    constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hD] <;> ring

/-- Feenstra, (5.47), p. 165: two countries, columns of `Φ` summing to one, positive shares and
`φ¹¹ > φ¹²`; if only country 1 grows (`L̂¹ > 0`, `L̂² = 0`) then
`N̂¹ = φ²²L̂¹/(φ²² − φ²¹) > L̂¹ > 0` and `N̂² = −φ¹²L̂¹/|Φ| < 0`. -/
theorem equation_5_47 {a b c d N1 N2 L1 : ℝ} (h1 : a + c = 1) (h2 : b + d = 1) (hb : 0 < b)
    (hc : 0 < c) (hab : b < a) (hL : 0 < L1)
    (h44 : N1 * a + N2 * c = L1 ∧ N1 * b + N2 * d = 0) :
    N1 = d * L1 / (d - c) ∧ L1 < N1 ∧ N2 = -b * L1 / (a * d - b * c) ∧ N2 < 0 := by
  obtain ⟨hD1, hD2⟩ := equation_5_46 h1 h2
  have hdet : 0 < a * d - b * c := by rw [hD1]; linarith
  obtain ⟨e1, e2⟩ := (equation_5_45 hdet.ne').1 h44
  have hdc : 0 < d - c := by rw [← hD2]; exact hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, hD2]; ring
  · rw [e1, hD2, lt_div_iff₀ hdc, zero_mul, sub_zero]
    nlinarith
  · rw [e2]; ring
  · rw [e2, zero_mul, add_zero]
    exact div_neg_of_neg_of_pos (by nlinarith) hdet

/-! ### Invertibility of `Φ` -/

/-- Feenstra, p. 164, true for three countries: if the columns of `Φ` sum to one and each `φⁱⁱ`
strictly exceeds the other entries of its row, `det Φ > 0`. (With the last row replaced by the
column sums, `det Φ = (φ¹¹ − φ¹³)(φ²² − φ²³) − (φ¹² − φ¹³)(φ²¹ − φ²³)`.) -/
theorem homeMarket_det_pos_three (Φ : Matrix (Fin 3) (Fin 3) ℝ) (hcol : ∀ j, ∑ i, Φ i j = 1)
    (hrow : ∀ i j, i ≠ j → Φ i j < Φ i i) : 0 < Φ.det := by
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  simp only [Fin.sum_univ_three] at c0 c1 c2
  have r01 := hrow 0 1 (by decide)
  have r02 := hrow 0 2 (by decide)
  have r10 := hrow 1 0 (by decide)
  have r12 := hrow 1 2 (by decide)
  have r20 := hrow 2 0 (by decide)
  have r21 := hrow 2 1 (by decide)
  rw [det_fin_three]
  set a := Φ 0 0
  set b := Φ 0 1
  set c := Φ 0 2
  set d := Φ 1 0
  set e := Φ 1 1
  set f := Φ 1 2
  have hg : Φ 2 0 = 1 - a - d := by linarith
  have hh : Φ 2 1 = 1 - b - e := by linarith
  have hk : Φ 2 2 = 1 - c - f := by linarith
  rw [hg, hh, hk] at *
  have key : a * e * (1 - c - f) - a * f * (1 - b - e) - b * d * (1 - c - f) +
      b * f * (1 - a - d) + c * d * (1 - b - e) - c * e * (1 - a - d) =
      (a - c) * (e - f) - (b - c) * (d - f) := by ring
  rw [key]
  have hA : 0 < a - c := by linarith
  have hB : 0 < e - f := by linarith
  rcases le_or_gt b c with hbc | hbc <;> rcases le_or_gt d f with hdf | hdf
  · -- `b ≤ c`, `d ≤ f`: use the third row
    have h1 : c - b < e - f := by linarith
    have h2 : f - d < a - c := by linarith
    nlinarith [mul_le_mul h1.le h2.le (by linarith : 0 ≤ f - d) hB.le]
  · nlinarith [mul_pos hA hB, mul_nonneg (by linarith : 0 ≤ c - b) (by linarith : 0 ≤ d - f)]
  · nlinarith [mul_pos hA hB, mul_nonneg (by linarith : 0 ≤ b - c) (by linarith : 0 ≤ f - d)]
  · -- `b > c`, `d > f`: use the first two rows
    have h1 : b - c < a - c := by linarith
    have h2 : d - f < e - f := by linarith
    nlinarith [mul_le_mul h1.le h2.le (by linarith : 0 ≤ d - f) hA.le]

/-- The explicit `4 × 4` share matrix of the counterexample (exact rationals): positive, columns
summing to one, each diagonal entry the strict maximum of its row, and singular. -/
noncomputable def homeMarketPhi4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3 / 5, 1 / 10, 1 / 4, 21 / 200;
     1 / 20, 3 / 10, 1 / 4, 29 / 100;
     1 / 10, 3 / 20, 3 / 10, 1 / 10;
     1 / 4, 9 / 20, 1 / 5, 101 / 200]

/-- The kernel vector `(1, 12, −3, −10)` of `homeMarketPhi4` (its entries sum to zero). -/
noncomputable def homeMarketKer4 : Fin 4 → ℝ := ![1, 12, -3, -10]

/-- The properties of `homeMarketPhi4`. -/
theorem homeMarketPhi4_spec :
    (∀ i j, 0 < homeMarketPhi4 i j) ∧ (∀ j, ∑ i, homeMarketPhi4 i j = 1) ∧
      (∀ i j, i ≠ j → homeMarketPhi4 i j < homeMarketPhi4 i i) ∧
      homeMarketPhi4 *ᵥ homeMarketKer4 = 0 ∧ ∑ i, homeMarketKer4 i = 0 ∧
      homeMarketKer4 ≠ 0 ∧ homeMarketPhi4.det = 0 := by
  have hker : homeMarketPhi4 *ᵥ homeMarketKer4 = 0 := by
    funext i
    fin_cases i <;>
      simp [homeMarketPhi4, homeMarketKer4, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hne : homeMarketKer4 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [homeMarketKer4] at this
  refine ⟨fun i j => ?_, fun j => ?_, fun i j hij => ?_, hker, ?_, hne,
    exists_mulVec_eq_zero_iff.1 ⟨_, hne, hker⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num [homeMarketPhi4]
  · fin_cases j <;> norm_num [homeMarketPhi4, Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [homeMarketPhi4]
  · norm_num [homeMarketKer4, Fin.sum_univ_four]

/-- Feenstra, p. 164, false as printed: "`Φ` is invertible, for example if `φⁱⁱ > φⁱʲ` for
`i ≠ j`". For four countries there is a positive share matrix with columns summing to one and
`φⁱⁱ > φⁱʲ` for all `i ≠ j` whose determinant is zero (`homeMarketPhi4`). -/
theorem homeMarket_invertible_printed_false :
    ¬ ∀ Φ : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 < Φ i j) → (∀ j, ∑ i, Φ i j = 1) →
      (∀ i j, i ≠ j → Φ i j < Φ i i) → Φ.det ≠ 0 := by
  intro h
  obtain ⟨hpos, hcol, hrow, -, -, -, hdet⟩ := homeMarketPhi4_spec
  exact h _ hpos hcol hrow hdet

/-- Feenstra, p. 164, false for every number of countries `C = 4 + m ≥ 4`: the matrix
`½·diag(Φ₄, I) + κJ` with `κ = 1/(2C)` (`J` all ones) is positive, has columns summing to one,
each `φⁱⁱ` the strict maximum of its row, and is singular (the kernel vector of `Φ₄`, padded with
zeros, sums to zero and so is killed by `J`). Then (5.44) cannot be solved uniquely for `N̂`. -/
theorem homeMarket_singular_of_four_le (m : ℕ) :
    ∃ Φ : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ, (∀ i j, 0 < Φ i j) ∧
      (∀ j, ∑ i, Φ i j = 1) ∧ (∀ i j, i ≠ j → Φ i j < Φ i i) ∧ Φ.det = 0 := by
  obtain ⟨hpos, hcol, hrow, hker, hsum, hne, -⟩ := homeMarketPhi4_spec
  set κ : ℝ := 1 / (2 * (4 + m)) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  set B : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ := fromBlocks homeMarketPhi4 0 0 1 with hB
  set Φ : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ := fun i j => (1 / 2) * B i j + κ with hΦ
  have hB0 : ∀ i j, 0 ≤ B i j := by
    rintro (a | a) (b | b)
    · exact (hpos a b).le
    · simp [hB]
    · simp [hB]
    · simp only [hB, fromBlocks_apply₂₂, one_apply]
      split_ifs <;> norm_num
  have hBcol : ∀ j, ∑ i, B i j = 1 := by
    rintro (b | b)
    · rw [Fintype.sum_sum_type]
      simp [hB, hcol b]
    · rw [Fintype.sum_sum_type]
      simp [hB, one_apply]
  have hBrow : ∀ i j, i ≠ j → B i j < B i i := by
    rintro (a | a) (b | b) hij
    · exact hrow a b fun h => hij (by rw [h])
    · simpa [hB] using hpos a a
    · simp [hB]
    · have : a ≠ b := fun h => hij (by rw [h])
      simp [hB, one_apply, this]
  refine ⟨Φ, fun i j => by rw [hΦ]; nlinarith [hB0 i j], fun j => ?_, fun i j hij => ?_, ?_⟩
  · simp only [hΦ]
    rw [sum_add_distrib, ← mul_sum, hBcol j, sum_const, card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, hκ]
    push_cast
    field_simp
    ring
  · simp only [hΦ]
    linarith [hBrow i j hij]
  · set w : Fin 4 ⊕ Fin m → ℝ := Sum.elim homeMarketKer4 0 with hw
    have hw0 : w ≠ 0 := by
      intro h
      apply hne
      funext a
      have := congrFun h (Sum.inl a)
      simpa [hw] using this
    have hwsum : ∑ k, w k = 0 := by
      rw [Fintype.sum_sum_type]
      simp [hw, hsum]
    have hBw : B *ᵥ w = 0 := by
      rw [hB, fromBlocks_mulVec]
      funext i
      rcases i with a | a
      · simp [hw, hker]
      · simp [hw]
    refine exists_mulVec_eq_zero_iff.1 ⟨w, hw0, ?_⟩
    funext i
    have h1 := congrFun hBw i
    simp only [mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
    simp only [hΦ, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h1]
    rw [hwsum]
    ring

/-! ### The Krugman (1980) theorem -/

/-- If `f(0) = g(0)` and `g'(0) < f'(0)`, then `g < f` just to the right of `0`. -/
theorem homeMarket_eventually_lt {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (h0 : f 0 = g 0) (hlt : g' < f') :
    ∀ᶠ t in 𝓝[>] 0, g t < f t := by
  have hd : HasDerivWithinAt (fun t => f t - g t) (f' - g') (Set.Ioi 0) 0 :=
    (hf.sub hg).hasDerivWithinAt
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hd
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope (fun t => f t - g t) 0 t :=
    ht.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with t hs htpos
  rw [slope_def_field, h0, sub_self, sub_zero, sub_zero] at hs
  have htp : (0 : ℝ) < t := htpos
  have := (div_pos_iff_of_pos_right htp).1 hs
  linarith

/-- **Krugman (1980) theorem** (Feenstra, p. 165). Two countries start identical: equal numbers of
products `N¹(0) = N²(0) > 0` and equal value per product shipped to the other country,
`p¹²c¹² = p²¹c²¹ = v > 0`, so `X¹² = X²¹` initially. Prices and consumption stay fixed, so
`Xⁱʲ(t) = Nⁱ(t)v`. Country 1 grows (`L̂¹ > 0`, `L̂² = 0`), the share matrix `Φ` has positive
entries, columns summing to one and `φ¹¹ > φ¹²`, and `N̂ⁱ = Ṅⁱ/Nⁱ` solve (5.44). Then
`N̂¹ > L̂¹ > 0 > N̂²`, and for all small `t > 0` the larger country produces more products,
`N²(t) < N¹(t)`, and is a net exporter of the differentiated good, `X²¹(t) < X¹²(t)`. -/
theorem krugman1980 {N1 N2 : ℝ → ℝ} {dN1 dN2 a b c d L1 v : ℝ} (hN0 : 0 < N1 0)
    (heq : N1 0 = N2 0) (hd1 : HasDerivAt N1 dN1 0) (hd2 : HasDerivAt N2 dN2 0)
    (h1 : a + c = 1) (h2 : b + d = 1) (hb : 0 < b) (hc : 0 < c) (hab : b < a)
    (hL : 0 < L1) (hv : 0 < v)
    (h44 : dN1 / N1 0 * a + dN2 / N2 0 * c = L1 ∧ dN1 / N1 0 * b + dN2 / N2 0 * d = 0) :
    L1 < dN1 / N1 0 ∧ dN2 / N2 0 < 0 ∧
      ∀ᶠ t in 𝓝[>] 0, N2 t < N1 t ∧ N2 t * v < N1 t * v := by
  obtain ⟨-, hgt, -, hneg⟩ := equation_5_47 h1 h2 hb hc hab hL h44
  have hN20 : 0 < N2 0 := heq ▸ hN0
  have hdN1 : 0 < dN1 := by
    have := lt_trans hL hgt
    exact (div_pos_iff_of_pos_right hN0).1 this
  have hdN2 : dN2 < 0 := by
    rcases (div_neg_iff.1 hneg) with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 hN20.le)
    · exact h
  refine ⟨hgt, hneg, ?_⟩
  filter_upwards [homeMarket_eventually_lt hd1 hd2 heq (by linarith)] with t ht
  exact ⟨ht, mul_lt_mul_of_pos_right ht hv⟩

/-- Feenstra, p. 165, misprint: the text concludes "country 1 will become a net exporter …,
`X²¹ > X¹²`". With `Xⁱʲ` the exports from `i` to `j` (as defined there), the printed inequality
fails for all small `t > 0` under the hypotheses of `krugman1980`: it is `X¹² > X²¹`. -/
theorem krugman1980_netExporter_printed_false {N1 N2 : ℝ → ℝ} {dN1 dN2 a b c d L1 v : ℝ}
    (hN0 : 0 < N1 0) (heq : N1 0 = N2 0) (hd1 : HasDerivAt N1 dN1 0)
    (hd2 : HasDerivAt N2 dN2 0) (h1 : a + c = 1) (h2 : b + d = 1) (hb : 0 < b) (hc : 0 < c)
    (hab : b < a) (hL : 0 < L1) (hv : 0 < v)
    (h44 : dN1 / N1 0 * a + dN2 / N2 0 * c = L1 ∧ dN1 / N1 0 * b + dN2 / N2 0 * d = 0) :
    ¬ ∀ᶠ t in 𝓝[>] 0, N1 t * v < N2 t * v := by
  intro h
  obtain ⟨-, -, hk⟩ := krugman1980 hN0 heq hd1 hd2 h1 h2 hb hc hab hL hv h44
  have := (h.and hk).exists
  obtain ⟨t, ht1, -, ht2⟩ := this
  linarith

/-- A concrete instance of `krugman1980` (non-vacuity): shares `Φ = [[3/4, 1/4], [1/4, 3/4]]`,
`L̂¹ = 1`, `N¹(t) = 1 + 3t/2`, `N²(t) = 1 − t/2` (so `N̂¹ = 3/2`, `N̂² = −1/2`). -/
theorem krugman1980_example :
    (3 / 2 : ℝ) * (3 / 4) + (-1 / 2) * (1 / 4) = 1 ∧
      (3 / 2 : ℝ) * (1 / 4) + (-1 / 2) * (3 / 4) = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 - t / 2 < 1 + 3 * t / 2 ∧ (1 - t / 2) * 1 < (1 + 3 * t / 2) * 1 := by
  have hd1 : HasDerivAt (fun t : ℝ => 1 + 3 * t / 2) (3 / 2) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul 3).div_const 2).const_add 1).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t / 2) (-1 / 2) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub 1).congr_deriv (by norm_num)
  have h := krugman1980 (N1 := fun t : ℝ => 1 + 3 * t / 2) (N2 := fun t : ℝ => 1 - t / 2)
    (a := 3 / 4) (b := 1 / 4) (c := 1 / 4) (d := 3 / 4) (L1 := 1) (v := 1) (by norm_num)
    (by norm_num) hd1 hd2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, h.2.2⟩

end Feenstra.GravityIncreasingReturns
