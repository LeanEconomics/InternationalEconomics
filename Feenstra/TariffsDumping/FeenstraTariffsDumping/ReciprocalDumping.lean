/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.JapaneseTrucks
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reciprocal dumping (Feenstra, Ch. 7, pp. 241–246)

`N` home and `N*` foreign Cournot firms with common marginal cost `c` sell a homogeneous good
in both markets; exports bear iceberg costs `T > 1` (marginal delivered cost `cT`). Home sales
of a home firm are `y`, its exports `y*`; a foreign firm sells `x` in the home market and `x*`
at home; `z`, `z*` are total sales and `p(z)`, `p*(z*)` the prices.

* `reciprocalDumpingProfit` (7.36); `equation_7_37a`, `equation_7_37b` (first-order
  conditions); `reciprocalDumpingElasticity` `η = -p/(z p')`; `equation_7_38` (and the same
  identity for (7.39)): `p + y p' = c ⇔ p(1 - (y/z)/η) = c`;
  `equation_7_38_printed_false`: with the printed elasticity `η = z/(p'(z) p)` the identity
  fails; `reciprocalDumping_share`: shares `y/z = η(1 - c/p)`.
* `equation_7_40`, `equation_7_40_prime` (matrix form), `equation_7_41` (and
  `equation_7_41_matrix`, the 2 × 2 inverse); `reciprocalDumping_local_gt_import`,
  `reciprocalDumping_D_pos` (`D > 0`); `equation_7_42a`, `equation_7_42b`.
* `reciprocalDumping_weinstein`: **Theorem (Weinstein 1992; Feenstra, Markusen and Rose
  1998)**, with the instance `reciprocalDumping_example`; `reciprocalDumping_equal_prices`
  (Brander–Krugman, equal c.i.f. prices); `reciprocalDumping_unilateral`.
* `reciprocalDumping_footnote_19`; `reciprocalDumping_freeEntry_welfare` (with free entry,
  welfare `W(p, L)` rises iff the price falls).
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, (7.36), p. 242: a home firm selling `y` at home and `y*` abroad, when the other
firms sell `Z` at home and `Zs` abroad, earns
`π = [p(y + Z) - c] y + [p*(y* + Zs) - cT] y* - α`. -/
def reciprocalDumpingProfit (P Ps : ℝ → ℝ) (c T α Z Zs y ys : ℝ) : ℝ :=
  (P (y + Z) - c) * y + (Ps (ys + Zs) - c * T) * ys - α

/-- Feenstra, (7.37a), p. 242: `π_y = p(z) + y p'(z) - c`. -/
theorem equation_7_37a {P Ps : ℝ → ℝ} {c T α Z Zs y ys p' : ℝ} (hP : HasDerivAt P p' (y + Z)) :
    HasDerivAt (fun y => reciprocalDumpingProfit P Ps c T α Z Zs y ys) (P (y + Z) + y * p' - c)
      y := by
  have hPy : HasDerivAt (fun y => P (y + Z)) p' y := by
    have := hP.comp y ((hasDerivAt_id' y).add_const Z)
    rwa [mul_one] at this
  have h := ((hPy.sub_const c).fun_mul (hasDerivAt_id' y)).add_const
    ((Ps (ys + Zs) - c * T) * ys) |>.sub_const α
  unfold reciprocalDumpingProfit
  refine h.congr_deriv ?_
  ring

/-- Feenstra, (7.37b), p. 242: `π_{y*} = p*(z*) + y* p*'(z*) - cT`. -/
theorem equation_7_37b {P Ps : ℝ → ℝ} {c T α Z Zs y ys ps' : ℝ}
    (hPs : HasDerivAt Ps ps' (ys + Zs)) :
    HasDerivAt (fun ys => reciprocalDumpingProfit P Ps c T α Z Zs y ys)
      (Ps (ys + Zs) + ys * ps' - c * T) ys := by
  have hPy : HasDerivAt (fun ys => Ps (ys + Zs)) ps' ys := by
    have := hPs.comp ys ((hasDerivAt_id' ys).add_const Zs)
    rwa [mul_one] at this
  have h := (((hPy.sub_const (c * T)).fun_mul (hasDerivAt_id' ys)).const_add
    ((P (y + Z) - c) * y)).sub_const α
  unfold reciprocalDumpingProfit
  refine h.congr_deriv ?_
  ring

/-- Feenstra, the demand elasticity below (7.38), p. 243, corrected: `η = -p/(z p'(z))`. -/
noncomputable def reciprocalDumpingElasticity (p z p' : ℝ) : ℝ := -p / (z * p')

/-- Feenstra, (7.38), p. 243 (and (7.39), the same identity for the foreign firms' sales `x`,
`x*`): with `η = -p/(z p')`, `p ≠ 0`, `z ≠ 0`, the condition `p + y p' = k` is
`p(1 - (y/z)/η) = k`. -/
theorem equation_7_38 {p z p' y k : ℝ} (hp : p ≠ 0) (hz : z ≠ 0) :
    p + y * p' = k ↔ p * (1 - (y / z) / reciprocalDumpingElasticity p z p') = k := by
  unfold reciprocalDumpingElasticity
  have h : p * (1 - (y / z) / (-p / (z * p'))) = p + y * p' := by
    rcases eq_or_ne p' 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  rw [h]

/-- Feenstra, p. 243: with the elasticity as printed, `η = z/(p'(z) p)`, the identity of
`equation_7_38` fails: for `p = 1`, `p' = -1`, `y = 1/2`, `z = 1`, `p + y p' = 1/2` but
`p(1 - (y/z)/η) = 3/2`. -/
theorem equation_7_38_printed_false :
    ¬ ∀ p z p' y k : ℝ, p ≠ 0 → z ≠ 0 →
      (p + y * p' = k ↔ p * (1 - (y / z) / (z / (p' * p))) = k) := by
  intro h
  have := (h 1 1 (-1) (1 / 2) (1 / 2) one_ne_zero one_ne_zero).1 (by norm_num)
  norm_num at this

/-- Feenstra, (7.38)–(7.39), p. 243: a market share solving `p(1 - s/η) = k` is
`s = η(1 - k/p)` (`p ≠ 0`, `η ≠ 0`). -/
theorem reciprocalDumping_share {p s η k : ℝ} (hp : p ≠ 0) (hη : η ≠ 0)
    (h : p * (1 - s / η) = k) : s = η * (1 - k / p) := by
  rw [← h]
  field_simp
  ring

/-- Feenstra, (7.40), p. 243: adding up sales in each market, `N y + N* x = z` and
`N y* + N* x* = z*` give `N(y/z) + N*(x/z) = 1` and `N(y*/z*) + N*(x*/z*) = 1`. -/
theorem equation_7_40 {N Ns y x z ys xs zs : ℝ} (hz : z ≠ 0) (hzs : zs ≠ 0)
    (h : N * y + Ns * x = z) (hs : N * ys + Ns * xs = zs) :
    N * (y / z) + Ns * (x / z) = 1 ∧ N * (ys / zs) + Ns * (xs / zs) = 1 := by
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

/-- Feenstra, (7.40′), p. 243: the share system in matrix form,
`(N, N*) [[y/z, y*/z*], [x/z, x*/z*]] = (1, 1)`. -/
theorem equation_7_40_prime (N Ns a b c d : ℝ) :
    Matrix.vecMul ![N, Ns] !![a, b; c, d] = ![1, 1] ↔ N * a + Ns * c = 1 ∧ N * b + Ns * d = 1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact ⟨by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h0,
      by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1]

/-- Feenstra, (7.41), p. 243: if `D = (y/z)(x*/z*) - (y*/z*)(x/z) ≠ 0`, the share system
(7.40) is solved by `N = (x*/z* - x/z)/D` and `N* = (y/z - y*/z*)/D` (shares written
`a = y/z`, `b = y*/z*`, `c = x/z`, `d = x*/z*`). -/
theorem equation_7_41 {N Ns a b c d : ℝ} (h0 : N * a + Ns * c = 1) (h1 : N * b + Ns * d = 1)
    (hD : a * d - b * c ≠ 0) : N = (d - c) / (a * d - b * c) ∧ Ns = (a - b) / (a * d - b * c) := by
  constructor
  · rw [eq_div_iff hD]
    linear_combination d * h0 - c * h1
  · rw [eq_div_iff hD]
    linear_combination a * h1 - b * h0

/-- Feenstra, (7.41), p. 243, in matrix form: with `D ≠ 0`,
`(N, N*) = (1, 1) M⁻¹` and `M⁻¹ = D⁻¹ [[x*/z*, -y*/z*], [-x/z, y/z]]`. -/
theorem equation_7_41_matrix {N Ns a b c d : ℝ} (hD : a * d - b * c ≠ 0)
    (h : Matrix.vecMul ![N, Ns] !![a, b; c, d] = ![1, 1]) :
    (!![a, b; c, d])⁻¹ = (a * d - b * c)⁻¹ • !![d, -b; -c, a] ∧
      Matrix.vecMul ![1, 1] (!![a, b; c, d])⁻¹ = ![N, Ns] := by
  have hdet : (!![a, b; c, d]).det = a * d - b * c := Matrix.det_fin_two_of a b c d
  refine ⟨?_, ?_⟩
  · rw [Matrix.inv_def, hdet, Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv']
  · have hu : IsUnit (!![a, b; c, d]).det := by
      rw [hdet]
      exact Ne.isUnit hD
    rw [← h, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]

/-- Feenstra, p. 243: from the first-order conditions (7.38)–(7.39), with equal marginal costs
`c > 0`, transport costs `T > 1`, `η > 0` and `p > 0`, local sales exceed imports:
`η(1 - c/p) > η(1 - cT/p)`. -/
theorem reciprocalDumping_local_gt_import {η c T p : ℝ} (hη : 0 < η) (hc : 0 < c) (hT : 1 < T)
    (hp : 0 < p) : η * (1 - c * T / p) < η * (1 - c / p) := by
  apply mul_lt_mul_of_pos_left _ hη
  have : c / p < c * T / p := div_lt_div_of_pos_right (by nlinarith) hp
  linarith

/-- Feenstra, p. 243: if local sales exceed imports in each market (`y/z > x/z ≥ 0` and
`x*/z* > y*/z* ≥ 0`), the determinant `D = (y/z)(x*/z*) - (y*/z*)(x/z)` is positive. -/
theorem reciprocalDumping_D_pos {a b c d : ℝ} (hac : c < a) (hc : 0 ≤ c) (hbd : b < d)
    (hb : 0 ≤ b) : 0 < a * d - b * c := by
  nlinarith [mul_le_mul_of_nonneg_right hbd.le hc,
    mul_lt_mul_of_pos_right hac (by linarith : 0 < d)]

/-- Feenstra, (7.42a), p. 244: with equal elasticities `η = η*` and the shares of
(7.38)–(7.39), `N = (η/D)(cT/p - c/p*)`, positive iff `p/T < p*` (when `D, η, c > 0`). -/
theorem equation_7_42a {η c T p ps D : ℝ} (hD : 0 < D) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (hp : 0 < p) (hps : 0 < ps) :
    (η * (1 - c / ps) - η * (1 - c * T / p)) / D = η / D * (c * T / p - c / ps) ∧
      (0 < η / D * (c * T / p - c / ps) ↔ p / T < ps) := by
  refine ⟨by ring, ?_⟩
  rw [mul_pos_iff_of_pos_left (div_pos hη hD), sub_pos, div_lt_div_iff₀ hps hp,
    div_lt_iff₀ hT]
  constructor <;> intro h <;> nlinarith

/-- Feenstra, (7.42b), p. 244: `N* = (η/D)(cT/p* - c/p)`, positive iff `p*/T < p`. -/
theorem equation_7_42b {η c T p ps D : ℝ} (hD : 0 < D) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (hp : 0 < p) (hps : 0 < ps) :
    (η * (1 - c / p) - η * (1 - c * T / ps)) / D = η / D * (c * T / ps - c / p) ∧
      (0 < η / D * (c * T / ps - c / p) ↔ ps / T < p) :=
  equation_7_42a hD hη hc hT hps hp

/-- Feenstra, **Theorem (Weinstein 1992; Feenstra, Markusen and Rose 1998)**, p. 244: with equal
demand elasticities `η = η* > 0` and equal marginal costs `c > 0` across countries, transport
costs `T > 1`, market shares given by the first-order conditions (7.38)–(7.39), firms in both
countries selling in both markets (`x/z, y*/z* ≥ 0`), and positive numbers of firms `N, N*`
solving (7.40), reciprocal dumping occurs: `p/T < p*` and `p*/T < p`. -/
theorem reciprocalDumping_weinstein {η c T p ps N Ns sy sx sxs sys : ℝ} (hη : 0 < η)
    (hc : 0 < c) (hT : 1 < T) (hp : 0 < p) (hps : 0 < ps)
    (hsy : sy = η * (1 - c / p)) (hsx : sx = η * (1 - c * T / p))
    (hsxs : sxs = η * (1 - c / ps)) (hsys : sys = η * (1 - c * T / ps))
    (hsx0 : 0 ≤ sx) (hsys0 : 0 ≤ sys) (h0 : N * sy + Ns * sx = 1) (h1 : N * sys + Ns * sxs = 1)
    (hN : 0 < N) (hNs : 0 < Ns) : p / T < ps ∧ ps / T < p := by
  have hD : 0 < sy * sxs - sys * sx := by
    apply reciprocalDumping_D_pos _ hsx0 _ hsys0
    · rw [hsx, hsy]; exact reciprocalDumping_local_gt_import hη hc hT hp
    · rw [hsys, hsxs]; exact reciprocalDumping_local_gt_import hη hc hT hps
  obtain ⟨hNv, hNsv⟩ := equation_7_41 h0 h1 hD.ne'
  have hT0 : 0 < T := by linarith
  constructor
  · rw [← (equation_7_42a hD hη hc hT0 hp hps).2, ← (equation_7_42a hD hη hc hT0 hp hps).1,
      ← hsxs, ← hsx, ← hNv]
    exact hN
  · rw [← (equation_7_42b hD hη hc hT0 hp hps).2, ← (equation_7_42b hD hη hc hT0 hp hps).1,
      ← hsy, ← hsys, ← hNsv]
    exact hNs

/-- An instance of `reciprocalDumping_weinstein`: `η = 3`, `c = 1`, `T = 6/5`, `p = 3/2`,
`p* = 7/5`; the shares are `y/z = 1`, `x/z = 3/5`, `x*/z* = 6/7`, `y*/z* = 3/7`, and (7.40) is
solved by `N = 3/7`, `N* = 20/21`. -/
theorem reciprocalDumping_example :
    (1 : ℝ) = 3 * (1 - 1 / (3 / 2)) ∧ (3 / 5 : ℝ) = 3 * (1 - 1 * (6 / 5) / (3 / 2)) ∧
      (6 / 7 : ℝ) = 3 * (1 - 1 / (7 / 5)) ∧ (3 / 7 : ℝ) = 3 * (1 - 1 * (6 / 5) / (7 / 5)) ∧
      (3 / 7 : ℝ) * 1 + 20 / 21 * (3 / 5) = 1 ∧ (3 / 7 : ℝ) * (3 / 7) + 20 / 21 * (6 / 7) = 1 ∧
      (3 / 2 : ℝ) / (6 / 5) < 7 / 5 ∧ (7 / 5 : ℝ) / (6 / 5) < 3 / 2 := by
  norm_num

/-- Feenstra, p. 242 (Brander and Krugman 1983): if c.i.f. prices are equal, `p = p* > 0`, and
`T > 1`, reciprocal dumping occurs. -/
theorem reciprocalDumping_equal_prices {p ps T : ℝ} (h : p = ps) (hp : 0 < p) (hT : 1 < T) :
    p / T < ps ∧ ps / T < p := by
  subst h
  have : p / T < p := div_lt_self hp hT
  exact ⟨this, this⟩

/-- Feenstra, p. 244 (Weinstein 1992): when foreign entry drives `p/T` down to `p*` (so
`N = 0` by (7.42a)), the foreign firms still dump in the home market, `p*/T < p`. -/
theorem reciprocalDumping_unilateral {η c T p ps D : ℝ} (hps : 0 < ps) (hT : 1 < T)
    (h : p / T = ps) : η / D * (c * T / p - c / ps) = 0 ∧ ps / T < p := by
  have hT0 : 0 < T := by linarith
  have hp : p = T * ps := by
    field_simp at h
    linarith
  constructor
  · rw [hp]
    field_simp
    ring
  · rw [hp, div_lt_iff₀ hT0]
    nlinarith [mul_pos (mul_pos (sub_pos.2 hT) (by linarith : (0 : ℝ) < T + 1)) hps]

/-- Feenstra, fn 19, p. 245: the monopoly price `p₀ = cη/(η - 1)` (from `p(1 - 1/η) = c`)
exceeds the cost of exporting `cT` iff `η/(η - 1) > T`, iff `η < T/(T - 1)`. -/
theorem reciprocalDumping_footnote_19 {c η T p : ℝ} (hc : 0 < c) (hη : 1 < η) (hT : 1 < T)
    (hmon : p * (1 - 1 / η) = c) :
    p = c * η / (η - 1) ∧ (c * T < p ↔ T < η / (η - 1)) ∧ (T < η / (η - 1) ↔ η < T / (T - 1)) := by
  have hη0 : η ≠ 0 := by positivity
  have hη1 : 0 < η - 1 := by linarith
  have hT1 : 0 < T - 1 := by linarith
  have hpv : p = c * η / (η - 1) := by
    rw [← hmon]
    field_simp
  refine ⟨hpv, ?_, ?_⟩
  · rw [hpv, mul_div_assoc, mul_lt_mul_iff_right₀ hc]
  · rw [lt_div_iff₀ hη1, lt_div_iff₀ hT1]
    constructor <;> intro h <;> linarith

/-- Feenstra, p. 246 (Brander and Krugman 1983): with free entry (zero profits) and no tariff,
welfare is `W(p, L) = V(p) + L` with `V'(p) = -d(p) < 0`, so going from autarky price `p₀` to
the free-trade price `p₁` raises welfare if and only if the price falls. -/
theorem reciprocalDumping_freeEntry_welfare {V d : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-d q) q)
    (hd : ∀ q, 0 < d q) (L p₀ p₁ : ℝ) : V p₀ + L < V p₁ + L ↔ p₁ < p₀ := by
  have hanti : StrictAnti V := strictAnti_of_deriv_neg fun q => by
    rw [(hV q).deriv]
    linarith [hd q]
  rw [add_lt_add_iff_right]
  exact hanti.lt_iff_gt

end Feenstra.TariffsDumping
