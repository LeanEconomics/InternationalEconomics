/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.BorderEffects
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Anderson–van Wincoop theorem and estimated border effects

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 156–161, (5.29)–(5.39).

`C` countries (a finite type `ι`) have `Nⁱ` products each, f.o.b. prices `pⁱ`, symmetric
iceberg costs `Tⁱʲ` and the CES demand system (5.24)–(5.25) of `BorderEffects`. GDP shares are
`sⁱ = Yⁱ/Yʷ`.

* (5.29): `ln Tⁱʲ = τⁱʲ + ρ ln dⁱʲ + εⁱʲ` (`avwTradeCost`, `equation_5_29`).
* (5.30): the value of output `pⁱyⁱ`, with `yⁱ = Σⱼ cⁱʲTⁱʲ`, equals `Σⱼ pⁱʲcⁱʲ`
  (`equation_5_30`).
* (5.33): `Nⁱpⁱyⁱ = Nⁱ Σⱼ (pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ` (`equation_5_33`).
* **Anderson–van Wincoop theorem** (5.31)–(5.32), p. 157: if `T` is symmetric and `P̃` solves
  (5.32), the prices `p̃ⁱ = (sⁱ/Nⁱ)^{1/(1−σ)}/P̃ⁱ` give the price indexes `P̃ʲ` in (5.25)
  (`avw_priceIndex`) and clear the goods markets (5.30) (`andersonVanWincoop`). Along the way:
  (5.34) (`equation_5_34`) and the step from (5.34) to (5.32) (`avw_divide_step`).
* **Correction** (p. 157): the proof says the step is "summing over i"; it is dividing (5.34) by
  `sⁱ`. Summing gives a single equation, which does not imply the equation for each `i`
  (`avw_summing_step_printed_false`).
* (5.35): `Xⁱʲ = sⁱYʲ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = (YⁱYʲ/Yʷ)(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}` (`equation_5_35`).
* fn 11, p. 158: the weighted average `Σᵢ sⁱ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = 1` (`avw_footnote11_average`),
  and `T ≡ 1` with `Σ sⁱ = 1` is solved by `P̃ ≡ 1` (`avw_footnote11_one`).
* (5.36)–(5.38): the log-linear forms and the ratio of trade with and without the border
  (`equation_5_36`, `equation_5_37`, `equation_5_38`); (5.39), the fixed-effects form
  (`equation_5_39`).

Existence and uniqueness of the solution of (5.32) are in `MultilateralResistance`.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- Feenstra, (5.31), p. 157: the Anderson–van Wincoop prices
`p̃ⁱ = (sⁱ/Nⁱ)^{1/(1−σ)}/P̃ⁱ`. -/
noncomputable def avwPrice (s N Pt : ι → ℝ) (σ : ℝ) (i : ι) : ℝ :=
  (s i / N i) ^ (1 / (1 - σ)) / Pt i

/-- Feenstra, (5.32), p. 157: `P̃` solves the multilateral-resistance system
`(P̃ʲ)^{1−σ} = Σᵢ sⁱ(Tⁱʲ/P̃ⁱ)^{1−σ}` for every `j`. -/
def avwSystem (s : ι → ℝ) (T : ι → ι → ℝ) (σ : ℝ) (Pt : ι → ℝ) : Prop :=
  ∀ j, Pt j ^ (1 - σ) = ∑ i, s i * (T i j / Pt i) ^ (1 - σ)

/-- The rpow identity behind (5.31): `(Tp̃ⁱ)^{1−σ} = (sⁱ/Nⁱ)(T/P̃ⁱ)^{1−σ}`. -/
theorem avw_cif_rpow {κ : Type*} {s N Pt : κ → ℝ} {σ T : ℝ} (hs : ∀ i, 0 < s i)
    (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hσ : σ ≠ 1) (hT : 0 < T) (i : κ) :
    (T * avwPrice s N Pt σ i) ^ (1 - σ) = s i / N i * (T / Pt i) ^ (1 - σ) := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hq : 0 < s i / N i := div_pos (hs i) (hN i)
  rw [avwPrice, show T * ((s i / N i) ^ (1 / (1 - σ)) / Pt i) =
      (s i / N i) ^ (1 / (1 - σ)) * (T / Pt i) by ring,
    mul_rpow (rpow_pos_of_pos hq _).le (div_pos hT (hPt i)).le, ← rpow_mul hq.le,
    one_div, inv_mul_cancel₀ h1, rpow_one]

/-- `(x/(ab))^e = x^e · a^{−e} · b^{−e}` for positive reals. -/
theorem avw_rpow_div_mul {x a b e : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    (x / (a * b)) ^ e = x ^ e * a ^ (-e) * b ^ (-e) := by
  rw [div_rpow hx.le (mul_pos ha hb).le, mul_rpow ha.le hb.le, rpow_neg ha.le, rpow_neg hb.le]
  field_simp

/-- Positive reals with equal `(1−σ)`-th powers, `σ ≠ 1`, are equal. -/
theorem avw_rpow_inj {x y σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ : σ ≠ 1)
    (h : x ^ (1 - σ) = y ^ (1 - σ)) : x = y := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [← rpow_rpow_inv hx.le h1, h, rpow_rpow_inv hy.le h1]

/-- Feenstra, AvW proof, first step, p. 157: substituting `p̃ⁱʲ = Tⁱʲp̃ⁱ` from (5.31) into the
price index (5.25) gives `Pʲ = P̃ʲ` whenever `P̃` solves (5.32). No symmetry is needed here. -/
theorem avw_priceIndex [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hσ : σ ≠ 1) (hsol : avwSystem s T σ Pt) (j : ι) :
    borderPriceIndex N (fun i => T i j * avwPrice s N Pt σ i) σ = Pt j := by
  have hp : ∀ i, 0 < T i j * avwPrice s N Pt σ i := fun i =>
    mul_pos (hT i j) (div_pos (rpow_pos_of_pos (div_pos (hs i) (hN i)) _) (hPt i))
  refine avw_rpow_inj (borderPriceIndex_pos hN hp) (hPt j) hσ ?_
  rw [borderPriceIndex_rpow hN hp hσ, hsol j]
  refine sum_congr rfl fun i _ => ?_
  rw [avw_cif_rpow hs hN hPt hσ (hT i j) i]
  field_simp [(hN i).ne']

/-- Feenstra, (5.30), p. 156: if output is `yⁱ = Σⱼ cⁱʲTⁱʲ` (melting in transit), its value at
f.o.b. prices equals spending at c.i.f. prices `pⁱʲ = Tⁱʲpⁱ`: `pⁱyⁱ = Σⱼ pⁱʲcⁱʲ`. -/
theorem equation_5_30 (c T : ι → ℝ) (pi : ℝ) :
    pi * ∑ j, c j * T j = ∑ j, T j * pi * c j := by
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Feenstra, (5.33), p. 157: with the CES demands (5.24) at c.i.f. prices `Tᵏʲpᵏ`, the value
of country `i`'s output is `Nⁱpⁱ Σⱼ cⁱʲTⁱʲ = Nⁱ Σⱼ (pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ`. -/
theorem equation_5_33 [Nonempty ι] {N p : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (Y : ι → ℝ)
    (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hT : ∀ i j, 0 < T i j) (i : ι) :
    N i * p i * ∑ j, borderDemand N (fun k => T k j * p k) σ (Y j) i * T i j =
      N i * ∑ j, (p i * T i j / borderPriceIndex N (fun k => T k j * p k) σ) ^ (1 - σ) *
        Y j := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hcif : ∀ k, 0 < T k j * p k := fun k => mul_pos (hT k j) (hp k)
  have e := equation_5_26 (σ := σ) (Y j) hN hcif i
  rw [show p i * T i j = T i j * p i by ring]
  linear_combination e

/-- Feenstra, (5.34), p. 157: substituting (5.31) into (5.33), when `P̃` solves (5.32),
`Nⁱp̃ⁱyⁱ = sⁱ Σⱼ (Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ`. -/
theorem equation_5_34 [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (Y : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hσ : σ ≠ 1) (hsol : avwSystem s T σ Pt) (i : ι) :
    N i * avwPrice s N Pt σ i *
        ∑ j, borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (Y j) i * T i j =
      s i * ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * Y j := by
  have hp : ∀ i, 0 < avwPrice s N Pt σ i := fun i =>
    div_pos (rpow_pos_of_pos (div_pos (hs i) (hN i)) _) (hPt i)
  rw [equation_5_33 Y hN hp hT i, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [avw_priceIndex hs hN hPt hT hσ hsol j, mul_comm (avwPrice s N Pt σ i),
    div_rpow (mul_pos (hT i j) (hp i)).le (hPt j).le, avw_cif_rpow hs hN hPt hσ (hT i j) i,
    avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT i j).le (hPt i).le,
    rpow_neg (hPt j).le, rpow_neg (hPt i).le]
  field_simp [(hN i).ne']

/-- Feenstra, AvW proof, p. 157, the corrected step: with `Yʲ = sʲYʷ` and `sⁱ > 0`, (5.34),
`Yⁱ = sⁱ Σⱼ (Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ`, is equivalent (dividing by `sⁱ`) to
`Yʷ = Σⱼ (Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ`, and for `Yʷ > 0` and symmetric `T` that is (5.32) at `i`. -/
theorem avw_divide_step {s Pt : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ} (hs : ∀ i, 0 < s i)
    (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j) (hsym : ∀ i j, T i j = T j i) (hw : 0 < Yw)
    (i : ι) :
    (s i * Yw = s i * ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw) ↔
        Yw = ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw)) ∧
      (Yw = ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw) ↔
        Pt i ^ (1 - σ) = ∑ j, s j * (T j i / Pt j) ^ (1 - σ)) := by
  refine ⟨⟨fun h => mul_left_cancel₀ (hs i).ne' h, fun h => by rw [← h]⟩, ?_⟩
  have hP : 0 < Pt i ^ (1 - σ) := rpow_pos_of_pos (hPt i) _
  have e : ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw) =
      Yw / Pt i ^ (1 - σ) * ∑ j, s j * (T j i / Pt j) ^ (1 - σ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT j i).le (hPt j).le,
      rpow_neg (hPt i).le, rpow_neg (hPt j).le, hsym i j]
    field_simp
  rw [e]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [← h]
    field_simp

/-- **Anderson–van Wincoop theorem** (Feenstra, (5.31)–(5.32), p. 157). Let transport costs be
symmetric, `Tⁱʲ = Tʲⁱ > 0`, shares `sⁱ > 0`, `Yⁱ = sⁱYʷ` with `Yʷ > 0`, and let `P̃ > 0` solve
(5.32). Then with the prices `p̃ⁱ = (sⁱ/Nⁱ)^{1/(1−σ)}/P̃ⁱ` of (5.31) and the CES demands (5.24):
the price indexes (5.25) are `Pʲ = P̃ʲ`, and the market-clearing conditions (5.30) hold, i.e. the
value of output `Nⁱp̃ⁱyⁱ`, `yⁱ = Σⱼ cⁱʲTⁱʲ`, equals GDP `Yⁱ`. -/
theorem andersonVanWincoop [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hsym : ∀ i j, T i j = T j i) (hσ : σ ≠ 1) (hw : 0 < Yw) (hsol : avwSystem s T σ Pt) :
    (∀ j, borderPriceIndex N (fun i => T i j * avwPrice s N Pt σ i) σ = Pt j) ∧
      ∀ i, N i * avwPrice s N Pt σ i *
          ∑ j, borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (s j * Yw) i * T i j =
        s i * Yw := by
  refine ⟨avw_priceIndex hs hN hPt hT hσ hsol, fun i => ?_⟩
  rw [equation_5_34 (fun j => s j * Yw) hs hN hPt hT hσ hsol i]
  have h := ((avw_divide_step (σ := σ) hs hPt hT hsym hw i).2).2 (hsol i)
  rw [← h]

/-- Feenstra, p. 157, printed step false: "summing (5.34) over i" gives one equation,
`Σᵢ Yⁱ = Σᵢ sⁱ Σⱼ aⁱʲYʲ`, which does not give `Yʷ = Σⱼ aⁱʲYʲ` for each `i`. Here two
countries with `s = (1/2, 1/2)`, `Yʷ = 1` and positive `a = [[2, 1], [1/2, 1/2]]` (realised as
`(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}` with `σ = 2`, `P̃ ≡ 1`, `Tⁱʲ = 1/aⁱʲ`). -/
theorem avw_summing_step_printed_false :
    ¬ ∀ (s : Fin 2 → ℝ) (a : Fin 2 → Fin 2 → ℝ), (∀ i, 0 < s i) → (∀ i j, 0 < a i j) →
      ∑ i, s i = 1 → ∑ i, s i = ∑ i, s i * ∑ j, a i j * s j →
        ∀ i, (1 : ℝ) = ∑ j, a i j * s j := by
  intro h
  have := h ![1 / 2, 1 / 2] ![![2, 1], ![1 / 2, 1 / 2]]
    (fun i => by fin_cases i <;> norm_num) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) 0
  norm_num [Fin.sum_univ_two] at this

/-- Feenstra, (5.35), p. 157: substituting (5.31) into the gravity equation (5.26),
`Xⁱʲ = Nⁱp̃ⁱʲcⁱʲ = sⁱYʲ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = (YⁱYʲ/Yʷ)(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}`. -/
theorem equation_5_35 [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hσ : σ ≠ 1) (hw : 0 < Yw) (hsol : avwSystem s T σ Pt) (i j : ι) :
    N i * (T i j * avwPrice s N Pt σ i) *
        borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (s j * Yw) i =
      s i * (s j * Yw) * (T i j / (Pt i * Pt j)) ^ (1 - σ) ∧
    s i * (s j * Yw) * (T i j / (Pt i * Pt j)) ^ (1 - σ) =
      (s i * Yw) * (s j * Yw) / Yw * (T i j / (Pt i * Pt j)) ^ (1 - σ) := by
  have hp : ∀ i, 0 < avwPrice s N Pt σ i := fun i =>
    div_pos (rpow_pos_of_pos (div_pos (hs i) (hN i)) _) (hPt i)
  have hcif : ∀ k, 0 < T k j * avwPrice s N Pt σ k := fun k => mul_pos (hT k j) (hp k)
  refine ⟨?_, by field_simp⟩
  rw [equation_5_26 (s j * Yw) hN hcif i, avw_priceIndex hs hN hPt hT hσ hsol j,
    div_rpow (hcif i).le (hPt j).le, avw_cif_rpow hs hN hPt hσ (hT i j) i,
    avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT i j).le (hPt i).le,
    rpow_neg (hPt j).le, rpow_neg (hPt i).le]
  field_simp [(hN i).ne']

/-- Feenstra, fn 11, p. 158: (5.32) says that the weighted average
`Σᵢ sⁱ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}` is one. -/
theorem avw_footnote11_average {s Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (hPt : ∀ i, 0 < Pt i)
    (hT : ∀ i j, 0 < T i j) (hsol : avwSystem s T σ Pt) (j : ι) :
    ∑ i, s i * (T i j / (Pt i * Pt j)) ^ (1 - σ) = 1 := by
  have hP : 0 < Pt j ^ (1 - σ) := rpow_pos_of_pos (hPt j) _
  have e : ∑ i, s i * (T i j / (Pt i * Pt j)) ^ (1 - σ) =
      (∑ i, s i * (T i j / Pt i) ^ (1 - σ)) / Pt j ^ (1 - σ) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT i j).le (hPt i).le,
      rpow_neg (hPt i).le, rpow_neg (hPt j).le]
    field_simp
  rw [e, ← hsol j, div_self hP.ne']

/-- Feenstra, fn 11, p. 158: with no trade costs, `Tⁱʲ = 1`, and shares summing to one,
`P̃ ≡ 1` solves (5.32). (Uniqueness, `multilateral_unique`, makes it *the* solution.) -/
theorem avw_footnote11_one {s : ι → ℝ} {σ : ℝ} (hs : ∑ i, s i = 1) :
    avwSystem s (fun _ _ => 1) σ (fun _ => 1) := by
  intro j
  simp [hs]

/-- Feenstra, (5.29), p. 156: the trade cost `Tⁱʲ = exp(τⁱʲ + ρ ln dⁱʲ + εⁱʲ)`. -/
noncomputable def avwTradeCost (τ ρ d ε : ℝ) : ℝ := exp (τ + ρ * log d + ε)

/-- Feenstra, (5.29), p. 156: `ln Tⁱʲ = τⁱʲ + ρ ln dⁱʲ + εⁱʲ`, and `Tⁱʲ > 0`. -/
theorem equation_5_29 (τ ρ d ε : ℝ) :
    log (avwTradeCost τ ρ d ε) = τ + ρ * log d + ε ∧ 0 < avwTradeCost τ ρ d ε :=
  ⟨log_exp _, exp_pos _⟩

/-- The log of the (5.35) flow: `ln((YⁱYʲ/Yʷ)(T/(P̃ⁱP̃ʲ))^{1−σ}) − ln(YⁱYʲ) =
−ln Yʷ + (1−σ)ln T + ln(P̃ⁱ)^{σ−1} + ln(P̃ʲ)^{σ−1}`. -/
theorem avw_log_flow {Yi Yj Yw T Pi Pj σ : ℝ} (hi : 0 < Yi) (hj : 0 < Yj) (hw : 0 < Yw)
    (hT : 0 < T) (hPi : 0 < Pi) (hPj : 0 < Pj) :
    log (Yi * Yj / Yw * (T / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj)) =
      -log Yw + (1 - σ) * log T + log (Pi ^ (σ - 1)) + log (Pj ^ (σ - 1)) := by
  have e : Yi * Yj / Yw * (T / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj) =
      T ^ (1 - σ) * Pi ^ (σ - 1) * Pj ^ (σ - 1) / Yw := by
    rw [avw_rpow_div_mul hT hPi hPj, neg_sub]
    field_simp
  rw [e, log_div (by positivity) hw.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hT]
  ring

/-- Feenstra, (5.36), p. 158: with `Tⁱʲ` from (5.29), the log of (5.35) relative to `YⁱYʲ` is
`−ln Yʷ + ρ(1−σ)ln dⁱʲ + (1−σ)τⁱʲ + ln(P̃ⁱ)^{σ−1} + ln(P̃ʲ)^{σ−1} + (1−σ)εⁱʲ` (the text drops
the constant `−ln Yʷ`). -/
theorem equation_5_36 {Yi Yj Yw Pi Pj σ τ ρ d ε : ℝ} (hi : 0 < Yi) (hj : 0 < Yj)
    (hw : 0 < Yw) (hPi : 0 < Pi) (hPj : 0 < Pj) :
    log (Yi * Yj / Yw * (avwTradeCost τ ρ d ε / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj)) =
      -log Yw + ρ * (1 - σ) * log d + (1 - σ) * τ + log (Pi ^ (σ - 1)) +
        log (Pj ^ (σ - 1)) + (1 - σ) * ε := by
  rw [avw_log_flow hi hj hw (equation_5_29 τ ρ d ε).2 hPi hPj, (equation_5_29 τ ρ d ε).1]
  ring

/-- Feenstra, (5.37), p. 159: replacing `(1−σ)τⁱʲ` by `γ(1 − δⁱʲ)` and `ρ(1−σ)` by `α`. -/
theorem equation_5_37 {Yi Yj Yw Pi Pj σ τ ρ d ε α γ δ : ℝ} (hi : 0 < Yi) (hj : 0 < Yj)
    (hw : 0 < Yw) (hPi : 0 < Pi) (hPj : 0 < Pj) (hτ : (1 - σ) * τ = γ * (1 - δ))
    (hα : α = ρ * (1 - σ)) :
    log (Yi * Yj / Yw * (avwTradeCost τ ρ d ε / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj)) =
      -log Yw + α * log d + γ * (1 - δ) + log (Pi ^ (σ - 1)) + log (Pj ^ (σ - 1)) +
        (1 - σ) * ε := by
  rw [equation_5_36 hi hj hw hPi hPj, hτ, hα]

/-- Feenstra, (5.38), p. 160: trade with the border (costs `Tⁱʲ` with `(1−σ)τⁱʲ = γ(1−δⁱʲ)`,
indexes `P̃`) relative to trade without it (`τ = 0`, indexes `P̄`), for the same GDPs, distance
and error: `Xⁱʲ/X̄ⁱʲ = e^{γ(1−δⁱʲ)}(P̃ⁱ)^{σ−1}(P̃ʲ)^{σ−1}/((P̄ⁱ)^{σ−1}(P̄ʲ)^{σ−1})`. -/
theorem equation_5_38 {Yi Yj Yw Pi Pj Qi Qj σ τ ρ d ε γ δ : ℝ} (hi : 0 < Yi) (hj : 0 < Yj)
    (hw : 0 < Yw) (hPi : 0 < Pi) (hPj : 0 < Pj) (hQi : 0 < Qi) (hQj : 0 < Qj)
    (hτ : (1 - σ) * τ = γ * (1 - δ)) :
    Yi * Yj / Yw * (avwTradeCost τ ρ d ε / (Pi * Pj)) ^ (1 - σ) /
        (Yi * Yj / Yw * (avwTradeCost 0 ρ d ε / (Qi * Qj)) ^ (1 - σ)) =
      exp (γ * (1 - δ)) * (Pi ^ (σ - 1) * Pj ^ (σ - 1)) / (Qi ^ (σ - 1) * Qj ^ (σ - 1)) := by
  have hT := (equation_5_29 τ ρ d ε).2
  have hT0 := (equation_5_29 0 ρ d ε).2
  rw [avw_rpow_div_mul hT hPi hPj, avw_rpow_div_mul hT0 hQi hQj, neg_sub]
  have e : avwTradeCost τ ρ d ε ^ (1 - σ) =
      exp (γ * (1 - δ)) * avwTradeCost 0 ρ d ε ^ (1 - σ) := by
    rw [avwTradeCost, avwTradeCost, ← exp_mul, ← exp_mul, ← exp_add]
    congr 1
    linear_combination hτ
  rw [e]
  have h1 : 0 < avwTradeCost 0 ρ d ε ^ (1 - σ) := rpow_pos_of_pos hT0 _
  have h2 : 0 < Qi ^ (σ - 1) := rpow_pos_of_pos hQi _
  have h3 : 0 < Qj ^ (σ - 1) := rpow_pos_of_pos hQj _
  field_simp

/-- Feenstra, (5.39), p. 161: the multilateral-resistance terms of (5.37) are source and
destination fixed effects: with `β₁ᵏ = ln(P̃ᵏ)^{σ−1}`, `β₂ᵏ = ln(P̃ᵏ)^{σ−1}` and indicators
`δ₁ᵏ = [k = i]`, `δ₂ᵏ = [k = j]`, the right side of (5.37) equals
`α ln d + γ(1 − δ) + Σₖ β₁ᵏδ₁ᵏ + Σₖ β₂ᵏδ₂ᵏ + (1−σ)ε`. -/
theorem equation_5_39 [DecidableEq ι] (Pt : ι → ℝ) (i j : ι) (α d γ δ σ ε : ℝ) :
    α * log d + γ * (1 - δ) + log (Pt i ^ (σ - 1)) + log (Pt j ^ (σ - 1)) + (1 - σ) * ε =
      α * log d + γ * (1 - δ) + ∑ k, log (Pt k ^ (σ - 1)) * (if k = i then 1 else 0) +
        ∑ k, log (Pt k ^ (σ - 1)) * (if k = j then 1 else 0) + (1 - σ) * ε := by
  simp

end Feenstra.GravityIncreasingReturns
