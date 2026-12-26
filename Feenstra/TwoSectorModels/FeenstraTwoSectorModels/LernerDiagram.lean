/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.FactorIntensityReversals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lerner diagram and factor prices

Feenstra (2004), Chapter 1, Appendix "The Lerner Diagram and Factor Prices", pp. 26–28
(Figures 1.13 and 1.14).

Each industry has a constant-returns production function `f_i(L, K)`. Lerner's device is the
unit-value isoquant `f_i(L, K) = 1/p_i`: on it revenue is one, so with zero profits its
cost-minimising point lies on the line `wL + rK = 1`. We say that the line `wL + rK = 1`
*supports* the `1/p_i` isoquant (`lernerSupports`) if every input bundle producing at least
`1/p_i` costs at least one, and that it is *tangent* at `(L, K)` (`lernerTangentAt`) if moreover
`(L, K)` is on both the isoquant and the line. We prove:

* `lerner_supports_iff_profit_le`: the line supports the `1/p` isoquant iff profits
  `p f(L, K) − wL − rK` are nowhere positive (constant returns);
* `lerner_tangent_of_zeroProfit`: a zero-profit, profit-maximising input choice, rescaled to the
  `1/p` isoquant, is a point of tangency with `wL + rK = 1` (p. 26);
* `lerner_intercepts`: the line meets the axes at `L = 1/w` and `K = 1/r`, so factor prices are
  the reciprocals of the intercepts (p. 27);
* `lerner_equilibrium_of_mem_cone`: for any endowment strictly inside the cone spanned by the two
  tangency points, the common tangent's factor prices together with the allocation along the
  rays give GDP equal to factor income, and no allocation gives more;
* `lerner_factorPriceInsensitivity` (p. 27, a primal proof of the factor price insensitivity
  lemma): for an endowment strictly inside that cone, any factor prices supporting both
  isoquants at which some full-employment allocation's GDP equals factor income are the common
  tangent's, so they do not depend on the endowment; `lerner_factorPriceEqualization`: two
  countries with the same prices and technologies and endowments in the cone have equal factor
  prices;
* `lerner_fir_laborAbundant_lowWage` (pp. 27–28, Figure 1.14): with a factor intensity reversal
  there are two common tangents `A` and `B`; a labour-abundant endowment in cone `A` has the
  low wage and the high rental (from `fir_laborAbundant_lowWage`).

`lerner_instance` (Leontief technologies with one common tangent) and `lerner_fir_instance`
(a technology with two common tangents) show that the hypotheses hold.
-/

namespace Feenstra.TwoSectorModels

/-- The line `wL + rK = 1` supports the `1/p` isoquant of `f`: every nonnegative input bundle
producing at least `1/p` costs at least one (Feenstra, Figure 1.13, p. 27). -/
def lernerSupports (f : ℝ → ℝ → ℝ) (p w r : ℝ) : Prop :=
  ∀ L K, 0 ≤ L → 0 ≤ K → 1 / p ≤ f L K → 1 ≤ w * L + r * K

/-- The line `wL + rK = 1` is tangent to the `1/p` isoquant of `f` at `(L, K)`: it supports the
isoquant and `(L, K)` lies on both (Feenstra, Figure 1.13, p. 27). -/
def lernerTangentAt (f : ℝ → ℝ → ℝ) (p w r L K : ℝ) : Prop :=
  lernerSupports f p w r ∧ 0 ≤ L ∧ 0 ≤ K ∧ f L K = 1 / p ∧ w * L + r * K = 1

/-- Constant returns to scale for positive scalings. -/
def lernerCRS (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t L K, 0 < t → f (t * L) (t * K) = t * f L K

/-- Feenstra, p. 26: with constant returns, the line `wL + rK = 1` supports the `1/p` isoquant
iff profits are nowhere positive, `p f(L, K) ≤ wL + rK` for all `L, K ≥ 0`. -/
theorem lerner_supports_iff_profit_le {f : ℝ → ℝ → ℝ} {p w r : ℝ} (hf : lernerCRS f)
    (hp : 0 < p) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    lernerSupports f p w r ↔ ∀ L K, 0 ≤ L → 0 ≤ K → p * f L K ≤ w * L + r * K := by
  constructor
  · intro hs L K hL hK
    rcases le_or_gt (f L K) 0 with h0 | h0
    · have : p * f L K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le h0
      nlinarith [mul_nonneg hw hL, mul_nonneg hr hK]
    · set t := 1 / (p * f L K) with ht
      have hpf : 0 < p * f L K := mul_pos hp h0
      have htpos : 0 < t := by positivity
      have hft : f (t * L) (t * K) = 1 / p := by
        rw [hf t L K htpos, ht]
        field_simp
      have h1 := hs (t * L) (t * K) (mul_nonneg htpos.le hL) (mul_nonneg htpos.le hK) hft.ge
      have h2 : 1 ≤ t * (w * L + r * K) := by nlinarith
      rw [ht, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpf, one_mul] at h2
      exact h2
  · intro hπ L K hL hK h1
    have := hπ L K hL hK
    have h2 : 1 ≤ p * f L K := by
      rw [div_le_iff₀ hp] at h1
      linarith
    linarith

/-- Feenstra, p. 26: "revenue = costs" in each industry. If profits are nowhere positive and the
input choice `(L_i, K_i)` producing `y_i = f(L_i, K_i) > 0` breaks even, then the rescaled point
`(L_i, K_i)/(p y_i)` lies on the `1/p` isoquant and on the line `wL + rK = 1`, and that line
supports the isoquant: the isoquant is tangent to `wL + rK = 1`. -/
theorem lerner_tangent_of_zeroProfit {f : ℝ → ℝ → ℝ} {p w r Li Ki : ℝ} (hf : lernerCRS f)
    (hp : 0 < p) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hπ : ∀ L K, 0 ≤ L → 0 ≤ K → p * f L K ≤ w * L + r * K) (hLi : 0 ≤ Li) (hKi : 0 ≤ Ki)
    (hy : 0 < f Li Ki) (hzero : p * f Li Ki = w * Li + r * Ki) :
    lernerTangentAt f p w r (Li / (p * f Li Ki)) (Ki / (p * f Li Ki)) := by
  have hpf : 0 < p * f Li Ki := mul_pos hp hy
  refine ⟨(lerner_supports_iff_profit_le hf hp hw hr).mpr hπ, div_nonneg hLi hpf.le,
    div_nonneg hKi hpf.le, ?_, ?_⟩
  · have := hf (1 / (p * f Li Ki)) Li Ki (by positivity)
    rw [one_div_mul_eq_div, one_div_mul_eq_div] at this
    rw [this]
    field_simp
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, ← hzero, div_self hpf.ne']

/-- Feenstra, p. 27: the line `wL + rK = 1` meets the labour axis at `L = 1/w` and the capital
axis at `K = 1/r`; the factor prices are the reciprocals of the intercepts. -/
theorem lerner_intercepts {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    (∀ L, w * L + r * 0 = 1 ↔ L = 1 / w) ∧ (∀ K, w * 0 + r * K = 1 ↔ K = 1 / r) := by
  refine ⟨fun L => ?_, fun K => ?_⟩
  · rw [mul_zero, add_zero, eq_div_iff hw.ne', mul_comm]
  · rw [mul_zero, zero_add, eq_div_iff hr.ne', mul_comm]

/-- Feenstra, p. 27: with a common tangent `wL + rK = 1` touching the `1/p_i` isoquants at
`t_i = (tL_i, tK_i)`, an endowment `V = y_1 t_1 + y_2 t_2` with `y_1, y_2 > 0` (strictly inside
the cone of diversification) is fully employed by producing along the two rays; GDP equals
factor income `w V_L + r V_K`, and every allocation of `V` gives at most that GDP. -/
theorem lerner_equilibrium_of_mem_cone {f : Fin 2 → ℝ → ℝ → ℝ} {p tL tK y : Fin 2 → ℝ}
    {w r : ℝ} (hf : ∀ i, lernerCRS (f i)) (hp : ∀ i, 0 < p i) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (htan : ∀ i, lernerTangentAt (f i) (p i) w r (tL i) (tK i)) (hy : ∀ i, 0 < y i) :
    p 0 * f 0 (y 0 * tL 0) (y 0 * tK 0) + p 1 * f 1 (y 1 * tL 1) (y 1 * tK 1) =
        w * (y 0 * tL 0 + y 1 * tL 1) + r * (y 0 * tK 0 + y 1 * tK 1) ∧
      ∀ L0 K0 L1 K1, 0 ≤ L0 → 0 ≤ K0 → 0 ≤ L1 → 0 ≤ K1 →
        L0 + L1 = y 0 * tL 0 + y 1 * tL 1 → K0 + K1 = y 0 * tK 0 + y 1 * tK 1 →
        p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 ≤
          w * (y 0 * tL 0 + y 1 * tL 1) + r * (y 0 * tK 0 + y 1 * tK 1) := by
  have hval : ∀ i, p i * f i (y i * tL i) (y i * tK i) = y i := by
    intro i
    rw [hf i (y i) (tL i) (tK i) (hy i), (htan i).2.2.2.1]
    field_simp [(hp i).ne']
  constructor
  · rw [hval 0, hval 1]
    have h0 := (htan 0).2.2.2.2
    have h1 := (htan 1).2.2.2.2
    linear_combination (-(y 0)) * h0 - y 1 * h1
  · intro L0 K0 L1 K1 hL0 hK0 hL1 hK1 hL hK
    have hπ0 := (lerner_supports_iff_profit_le (hf 0) (hp 0) hw hr).mp (htan 0).1 L0 K0 hL0 hK0
    have hπ1 := (lerner_supports_iff_profit_le (hf 1) (hp 1) hw hr).mp (htan 1).1 L1 K1 hL1 hK1
    rw [← hL, ← hK]
    linarith

/-- Feenstra, p. 27, the factor price insensitivity lemma by the Lerner diagram (a primal proof).
Let `wL + rK = 1` be a common tangent touching the `1/p_i` isoquants at `t_1, t_2`, linearly
independent, and let the endowment `V = y_1 t_1 + y_2 t_2` (`y_1, y_2 > 0`) lie strictly inside
the cone. If other factor prices `(w', r')` support both isoquants and some full-employment
allocation of `V` has GDP equal to factor income `w' V_L + r' V_K` (an equilibrium at `V`), then
`(w', r') = (w, r)`: equilibrium factor prices do not depend on `V` inside the cone. -/
theorem lerner_factorPriceInsensitivity {f : Fin 2 → ℝ → ℝ → ℝ} {p tL tK y : Fin 2 → ℝ}
    {w r w' r' : ℝ} (hf : ∀ i, lernerCRS (f i)) (hp : ∀ i, 0 < p i) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (htan : ∀ i, lernerTangentAt (f i) (p i) w r (tL i) (tK i))
    (hdet : tL 0 * tK 1 - tL 1 * tK 0 ≠ 0) (hy : ∀ i, 0 < y i)
    (hs' : ∀ i, lernerSupports (f i) (p i) w' r')
    (heq : ∃ L0 K0 L1 K1, 0 ≤ L0 ∧ 0 ≤ K0 ∧ 0 ≤ L1 ∧ 0 ≤ K1 ∧
      L0 + L1 = y 0 * tL 0 + y 1 * tL 1 ∧ K0 + K1 = y 0 * tK 0 + y 1 * tK 1 ∧
      p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 =
        w' * (y 0 * tL 0 + y 1 * tL 1) + r' * (y 0 * tK 0 + y 1 * tK 1)) :
    w' = w ∧ r' = r := by
  obtain ⟨L0, K0, L1, K1, hL0, hK0, hL1, hK1, hL, hK, hgdp⟩ := heq
  have hle := (lerner_equilibrium_of_mem_cone hf hp hw hr htan hy).2 L0 K0 L1 K1 hL0 hK0 hL1 hK1
    hL hK
  -- `(w', r')` costs at least one at each tangency point
  have hge : ∀ i, 1 ≤ w' * tL i + r' * tK i := fun i =>
    hs' i (tL i) (tK i) (htan i).2.1 (htan i).2.2.1 (htan i).2.2.2.1.ge
  have h0 := (htan 0).2.2.2.2
  have h1 := (htan 1).2.2.2.2
  -- so `w'·t_i = 1 = w·t_i` for both rays
  have hwV : w * (y 0 * tL 0 + y 1 * tL 1) + r * (y 0 * tK 0 + y 1 * tK 1) = y 0 + y 1 := by
    linear_combination y 0 * h0 + y 1 * h1
  have hsum : y 0 * (w' * tL 0 + r' * tK 0 - 1) + y 1 * (w' * tL 1 + r' * tK 1 - 1) ≤ 0 := by
    have e : y 0 * (w' * tL 0 + r' * tK 0 - 1) + y 1 * (w' * tL 1 + r' * tK 1 - 1) =
        (w' * (y 0 * tL 0 + y 1 * tL 1) + r' * (y 0 * tK 0 + y 1 * tK 1)) - (y 0 + y 1) := by
      ring
    rw [e]
    linarith
  have hn0 := mul_nonneg (hy 0).le (sub_nonneg.mpr (hge 0))
  have hn1 := mul_nonneg (hy 1).le (sub_nonneg.mpr (hge 1))
  have he0 : w' * tL 0 + r' * tK 0 = 1 := by
    have : y 0 * (w' * tL 0 + r' * tK 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hy 0).ne'
    · linarith
  have he1 : w' * tL 1 + r' * tK 1 = 1 := by
    have : y 1 * (w' * tL 1 + r' * tK 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hy 1).ne'
    · linarith
  have hwd : (w' - w) * (tL 0 * tK 1 - tL 1 * tK 0) = 0 := by
    linear_combination tK 1 * he0 - tK 0 * he1 - tK 1 * h0 + tK 0 * h1
  have hrd : (r' - r) * (tL 0 * tK 1 - tL 1 * tK 0) = 0 := by
    linear_combination -(tL 1) * he0 + tL 0 * he1 + tL 1 * h0 - tL 0 * h1
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp hwd with h | h
    · linarith
    · exact absurd h hdet
  · rcases mul_eq_zero.mp hrd with h | h
    · linarith
    · exact absurd h hdet

/-- Feenstra, p. 27: factor price equalization by the Lerner diagram. Two countries with the same
prices (free trade) and technologies, both with endowments strictly inside the cone of the
common tangent, have the same equilibrium factor prices. -/
theorem lerner_factorPriceEqualization {f : Fin 2 → ℝ → ℝ → ℝ} {p tL tK y yS : Fin 2 → ℝ}
    {w r wH rH wF rF : ℝ} (hf : ∀ i, lernerCRS (f i)) (hp : ∀ i, 0 < p i) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (htan : ∀ i, lernerTangentAt (f i) (p i) w r (tL i) (tK i))
    (hdet : tL 0 * tK 1 - tL 1 * tK 0 ≠ 0) (hy : ∀ i, 0 < y i) (hyS : ∀ i, 0 < yS i)
    (hsH : ∀ i, lernerSupports (f i) (p i) wH rH) (hsF : ∀ i, lernerSupports (f i) (p i) wF rF)
    (heqH : ∃ L0 K0 L1 K1, 0 ≤ L0 ∧ 0 ≤ K0 ∧ 0 ≤ L1 ∧ 0 ≤ K1 ∧
      L0 + L1 = y 0 * tL 0 + y 1 * tL 1 ∧ K0 + K1 = y 0 * tK 0 + y 1 * tK 1 ∧
      p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 =
        wH * (y 0 * tL 0 + y 1 * tL 1) + rH * (y 0 * tK 0 + y 1 * tK 1))
    (heqF : ∃ L0 K0 L1 K1, 0 ≤ L0 ∧ 0 ≤ K0 ∧ 0 ≤ L1 ∧ 0 ≤ K1 ∧
      L0 + L1 = yS 0 * tL 0 + yS 1 * tL 1 ∧ K0 + K1 = yS 0 * tK 0 + yS 1 * tK 1 ∧
      p 0 * f 0 L0 K0 + p 1 * f 1 L1 K1 =
        wF * (yS 0 * tL 0 + yS 1 * tL 1) + rF * (yS 0 * tK 0 + yS 1 * tK 1)) :
    wH = wF ∧ rH = rF := by
  obtain ⟨h1, h2⟩ := lerner_factorPriceInsensitivity hf hp hw hr htan hdet hy hsH heqH
  obtain ⟨h3, h4⟩ := lerner_factorPriceInsensitivity hf hp hw hr htan hdet hyS hsF heqF
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- Feenstra, pp. 27–28 (Figure 1.14): with a factor intensity reversal the isoquants have two
common tangents `w_A L + r_A K = 1` (touching at `tA_i`) and `w_B L + r_B K = 1` (touching at
`tB_i`). An endowment in cone `A` (a nonnegative combination of `tA_1, tA_2`) that is more
labour-abundant than some tangency point `tB_j` of cone `B` has the low wage and the high
rental: `w_A < w_B` and `r_B < r_A`. -/
theorem lerner_fir_laborAbundant_lowWage {f : Fin 2 → ℝ → ℝ → ℝ} {p aL aK bL bK y : Fin 2 → ℝ}
    {wA rA wB rB L K : ℝ}
    (hA : ∀ i, lernerTangentAt (f i) (p i) wA rA (aL i) (aK i))
    (hB : ∀ i, lernerTangentAt (f i) (p i) wB rB (bL i) (bK i))
    (haL : ∀ i, 0 < aL i) (haK : ∀ i, 0 < aK i) (hbL : ∀ i, 0 < bL i) (hbK : ∀ i, 0 < bK i)
    (hne : (wA, rA) ≠ (wB, rB)) (hy : ∀ i, 0 ≤ y i)
    (hL : L = y 0 * aL 0 + y 1 * aL 1) (hK : K = y 0 * aK 0 + y 1 * aK 1)
    (habund : ∃ j, K * bL j < L * bK j) : wA < wB ∧ rB < rA :=
  fir_laborAbundant_lowWage (p := fun _ => 1) haL haK hbL hbK (fun i => (hA i).2.2.2.2)
    (fun i => (hB i).2.2.2.2)
    (fun i => (hA i).1 (bL i) (bK i) (hbL i).le (hbK i).le (hB i).2.2.2.1.ge)
    (fun i => (hB i).1 (aL i) (aK i) (haL i).le (haK i).le (hA i).2.2.2.1.ge) hne hy hL hK habund

/-- Leontief production `min(L/α, K/β)` has constant returns to scale. -/
theorem lerner_leontief_crs {α β : ℝ} : lernerCRS (fun L K => min (L / α) (K / β)) := by
  intro t L K ht
  simp only
  rw [mul_div_assoc, mul_div_assoc, mul_min_of_nonneg _ _ ht.le]

/-- Non-vacuity of the Lerner hypotheses (Figure 1.13): Leontief industries
`f_1 = min(L, K)` and `f_2 = min(2L/3, 2K)` at prices `p = (1, 1)`. The line `L/2 + K/2 = 1`
is tangent to both unit isoquants, at `(1, 1)` and at `(3/2, 1/2)`, which are linearly
independent; both technologies have constant returns. -/
theorem lerner_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L K => min (L / 1) (K / 1),
      fun L K => min (L / (3 / 2)) (K / (1 / 2))]
    let tL : Fin 2 → ℝ := ![1, 3 / 2]
    let tK : Fin 2 → ℝ := ![1, 1 / 2]
    (∀ i, lernerCRS (f i)) ∧ (∀ i, lernerTangentAt (f i) 1 (1 / 2) (1 / 2) (tL i) (tK i)) ∧
      tL 0 * tK 1 - tL 1 * tK 0 ≠ 0 := by
  intro f tL tK
  refine ⟨Fin.forall_fin_two.mpr ⟨lerner_leontief_crs, lerner_leontief_crs⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, by norm_num [tL, tK]⟩
  · refine ⟨?_, by norm_num [tL], by norm_num [tK], by norm_num [f, tL, tK],
      by norm_num [tL, tK]⟩
    intro L K _ _ h
    simp only [f, Matrix.cons_val_zero, div_one, le_min_iff] at h
    linarith
  · refine ⟨?_, by norm_num [tL], by norm_num [tK], by norm_num [f, tL, tK],
      by norm_num [tL, tK]⟩
    intro L K _ _ h
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, div_one, le_min_iff] at h
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
    linarith

/-- Non-vacuity of the two-tangent hypotheses (Figure 1.14): good 1 is Leontief
`f_1 = min(L, K)` with `p_1 = 5/9`; good 2 has two techniques, `f_2 = max(min(L/3, K),
min(L, K/3))`, with `p_2 = 1` (the technology of Problem 1.5). Both lines
`(2/9)L + (1/3)K = 1` (cone `A`, tangent at `(9/5, 9/5)` and `(3, 1)`) and
`(1/3)L + (2/9)K = 1` (cone `B`, tangent at `(9/5, 9/5)` and `(1, 3)`) are common tangents. -/
theorem lerner_fir_instance :
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun L K => min L K,
      fun L K => max (min (L / 3) K) (min L (K / 3))]
    let p : Fin 2 → ℝ := ![5 / 9, 1]
    (∀ i, lernerCRS (f i)) ∧
      (∀ i, lernerTangentAt (f i) (p i) (2 / 9) (1 / 3) (![9 / 5, 3] i) (![9 / 5, 1] i)) ∧
      (∀ i, lernerTangentAt (f i) (p i) (1 / 3) (2 / 9) (![9 / 5, 1] i) (![9 / 5, 3] i)) := by
  intro f p
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro t L K ht
    simp only [f, Matrix.cons_val_zero]
    exact (mul_min_of_nonneg _ _ ht.le).symm
  · intro t L K ht
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_assoc, mul_div_assoc, mul_max_of_nonneg _ _ ht.le,
      mul_min_of_nonneg _ _ ht.le, mul_min_of_nonneg _ _ ht.le]
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_zero, le_min_iff] at h
    norm_num at h
    linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_one, Matrix.cons_val_zero, le_max_iff, le_min_iff] at h
    rw [div_one, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
    rcases h with h | h <;> linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_zero, le_min_iff] at h
    norm_num at h
    linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num [f, p], by norm_num⟩
    intro L K _ _ h
    simp only [f, p, Matrix.cons_val_one, Matrix.cons_val_zero, le_max_iff, le_min_iff] at h
    rw [div_one, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)] at h
    rcases h with h | h <;> linarith

end Feenstra.TwoSectorModels
