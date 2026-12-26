/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraQuotasSubsidies.ThirdMarketCournot
import TIOMonopoly.Multiproduct

/-! # Problems 8.4 and 8.5

Feenstra, Chapter 8, Problems 8.4 and 8.5, p. 298.

**Problem 8.4** (VER prices (8.15)). The firm maximises the Lagrangian (8.11),
`Σ_i [q_i - (g_i + λ)/f_i] d_i(q) + λX̄`, over quality-adjusted prices `q`, with `f_i = f(z_i)` and
`p_i = q_i f_i`.
* `problem_8_4_foc`: the first-order conditions (the analogue of (8.6)),
  `d_i + Σ_j [q_j - (g_j + λ)/f_j] ∂d_j/∂q_i = 0` (from Tirole's (1.6)).
* `problem_8_4`: with symmetric demand derivatives (the CES property used for (8.7)) and a sum of
  elasticities `Σ_j ∂ln d_i/∂ln q_j = -E` that is the same for every `i` (as (8.9) gives for CES),
  `E > 1`, and `µ = E/(E - 1)` (so `(µ - 1)/µ = 1/E`, (8.8)), the prices `p_i = µ(g_i + λ)` of
  (8.15) solve the first-order conditions; and if the derivative matrix is nonsingular they are
  the only solution. `problem_8_4_instance`: the hypotheses hold for a two-product example.

**Problem 8.5** (subsidy war), linear Cournot duopoly `p = α - x - x*`, unit cost `c`,
`A = α - c`, both governments subsidising (`s` home, `s*` foreign).
* `problem_8_5_equilibrium`: given `(s, s*)`, the Cournot equilibrium is
  `x = (A + 2s - s*)/3`, `x* = (A + 2s* - s)/3`, and home welfare (8.28) is
  `(A - s - s*)(A + 2s - s*)/9`.
* `problem_8_5_bestResponse`: each government's best subsidy is `(A - s_other)/4`.
* `problem_8_5`: the Nash equilibrium in subsidies is `s = s* = A/5`; each country's welfare is
  then `2A²/25`, below the free-trade `A²/9`, while third-market output rises from `2A/3` to
  `4A/5` (the importing country gains).
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι : Type*}

/-- Feenstra Problem 8.4, first-order conditions of the VER Lagrangian (8.11) in the
quality-adjusted prices: at a local maximum in `q_i`, with `∂d_j/∂q_i = dd_j`,
`d_i + Σ_j [q_j - (g_j + λ)/f_j] dd_j = 0`. -/
theorem problem_8_4_foc [Fintype ι] [DecidableEq ι] {d : ι → (ι → ℝ) → ℝ} {g f : ι → ℝ}
    {lam : ℝ} {q : ι → ℝ} {i : ι} {dd : ι → ℝ}
    (hmax : IsLocalMax (fun t => ∑ j, (Function.update q i t j - (g j + lam) / f j) *
      d j (Function.update q i t)) (q i))
    (hd : ∀ j, HasDerivAt (fun t => d j (Function.update q i t)) (dd j) (q i)) :
    d i q + ∑ j, (q j - (g j + lam) / f j) * dd j = 0 := by
  have hprof : (fun t => ∑ j, (Function.update q i t j - (g j + lam) / f j) *
      d j (Function.update q i t)) = fun t => TIO.Monopoly.multiProfit d
        (fun y => ∑ j, (g j + lam) / f j * y j) (Function.update q i t) := by
    funext t
    unfold TIO.Monopoly.multiProfit
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hprof] at hmax
  have h := TIO.Monopoly.eq_1_6_separable (D := d) (Cs := fun j y => (g j + lam) / f j * y)
    (dD := dd) (MC := fun j => (g j + lam) / f j) hmax hd
    (fun j => ((hasDerivAt_id _).const_mul _).congr_deriv (by simp))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

/-- **Feenstra Problem 8.4**, p. 298: the VER prices (8.15). Let `Dq i j = ∂d_i/∂q_j` be
symmetric, let the sum of elasticities be `Σ_j (∂d_i/∂q_j) q_j = -E d_i` for every product `i`,
with `E > 1`, `f_j > 0`, and `µ = E/(E - 1)`. Then `(µ - 1)/µ = 1/E` ((8.8)), and the prices
`p_j = q_j f_j = µ(g_j + λ)` satisfy the first-order conditions
`d_i + Σ_j [q_j - (g_j + λ)/f_j] ∂d_j/∂q_i = 0`. Conversely, if `Dq` is nonsingular, every
solution of the first-order conditions has `p_j = µ(g_j + λ)`. -/
theorem problem_8_4 [Fintype ι] {d q g f : ι → ℝ} {Dq : ι → ι → ℝ} {lam E : ℝ}
    (hsym : ∀ i j, Dq i j = Dq j i) (hE1 : 1 < E) (hf : ∀ j, 0 < f j)
    (hE : ∀ i, ∑ j, Dq i j * q j = -E * d i) :
    (E / (E - 1) - 1) / (E / (E - 1)) = 1 / E ∧
      ((∀ j, q j * f j = E / (E - 1) * (g j + lam)) →
        ∀ i, d i + ∑ j, (q j - (g j + lam) / f j) * Dq j i = 0) ∧
      ((∀ v : ι → ℝ, (∀ i, ∑ j, Dq i j * v j = 0) → v = 0) →
        (∀ i, d i + ∑ j, (q j - (g j + lam) / f j) * Dq j i = 0) →
        ∀ j, q j * f j = E / (E - 1) * (g j + lam)) := by
  have hE0 : 0 < E := by linarith
  have hE1' : E - 1 ≠ 0 := by linarith
  refine ⟨by field_simp; ring, fun hp i => ?_, fun hinj hfoc j => ?_⟩
  · have hc : ∀ j, q j - (g j + lam) / f j = q j / E := by
      intro j
      have hfj := (hf j).ne'
      have hpj := hp j
      field_simp
      field_simp at hpj
      linarith
    have : ∑ j, (q j - (g j + lam) / f j) * Dq j i = (∑ j, Dq i j * q j) / E := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by rw [hc j, hsym i j]; ring)
    rw [this, hE i]
    field_simp
    ring
  · set v : ι → ℝ := fun j => (q j - (g j + lam) / f j) - q j / E with hv
    have h0 : ∀ i, ∑ j, Dq i j * v j = 0 := by
      intro i
      have e : ∑ j, Dq i j * v j =
          ∑ j, (q j - (g j + lam) / f j) * Dq j i - (∑ j, Dq i j * q j) / E := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => by rw [hv, hsym i k]; ring)
      rw [e, hE i]
      have := hfoc i
      field_simp
      linarith
    have hvj : v j = 0 := congrFun (hinj v h0) j
    simp only [hv] at hvj
    have hfj := (hf j).ne'
    field_simp at hvj
    field_simp
    linarith

/-- Problem 8.4, an instance of the hypotheses: two products with `q = (1, 1)`, `d = (1, 1)`,
symmetric derivatives `∂d_i/∂q_j = -3` (own) and `1` (cross), so the elasticity sum is
`-E = -2`; the derivative matrix is nonsingular (determinant 8). -/
theorem problem_8_4_instance :
    let Dq : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then -3 else 1
    (∀ i j, Dq i j = Dq j i) ∧ (∀ i, ∑ j, Dq i j * (fun _ => (1 : ℝ)) j = -2 * 1) ∧
      ∀ v : Fin 2 → ℝ, (∀ i, ∑ j, Dq i j * v j = 0) → v = 0 := by
  intro Dq
  refine ⟨fun i j => ?_, fun i => ?_, fun v hv => ?_⟩
  · simp only [Dq]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · fin_cases i <;> simp [Dq, Fin.sum_univ_two] <;> norm_num
  · have h0 := hv 0
    have h1 := hv 1
    simp [Dq, Fin.sum_univ_two] at h0 h1
    funext k
    fin_cases k
    · simp
      linarith
    · simp
      linarith

/-- Feenstra Problem 8.5, the quantity stage: with subsidies `s` (home) and `s*` (foreign) and
`A = α - c`, `x = (A + 2s - s*)/3` is a best response of the home firm to
`x* = (A + 2s* - s)/3` and vice versa; home welfare (8.28) at this equilibrium is
`(A - s - s*)(A + 2s - s*)/9`. -/
theorem problem_8_5_equilibrium (α c s ss : ℝ) :
    (∀ y, thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s y
        ((α - c + 2 * ss - s) / 3) ≤
      thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s
        ((α - c + 2 * s - ss) / 3) ((α - c + 2 * ss - s) / 3)) ∧
      (∀ y, thirdMarketCournotProfit (fun xs x => thirdMarketCournotLinP α x xs)
          (fun q => c * q) ss y ((α - c + 2 * s - ss) / 3) ≤
        thirdMarketCournotProfit (fun xs x => thirdMarketCournotLinP α x xs) (fun q => c * q) ss
          ((α - c + 2 * ss - s) / 3) ((α - c + 2 * s - ss) / 3)) ∧
      thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
          ((α - c + 2 * s - ss) / 3) ((α - c + 2 * ss - s) / 3) =
        (α - c - s - ss) * (α - c + 2 * s - ss) / 9 := by
  unfold thirdMarketCournotWelfare thirdMarketCournotProfit thirdMarketCournotLinP
  refine ⟨fun y => ?_, fun y => ?_, by ring⟩
  · nlinarith [sq_nonneg (y - (α - c + 2 * s - ss) / 3)]
  · nlinarith [sq_nonneg (y - (α - c + 2 * ss - s) / 3)]

/-- Feenstra Problem 8.5, the subsidy stage: against a foreign subsidy `s*`, the home
government's welfare `(A - s - s*)(A + 2s - s*)/9` is maximised by `s = (A - s*)/4`. -/
theorem problem_8_5_bestResponse (A ss s : ℝ) :
    (A - s - ss) * (A + 2 * s - ss) / 9 ≤
      (A - (A - ss) / 4 - ss) * (A + 2 * ((A - ss) / 4) - ss) / 9 := by
  nlinarith [sq_nonneg (s - (A - ss) / 4)]

/-- **Feenstra Problem 8.5**, p. 298, the subsidy war: `s = s* = A/5` is a Nash equilibrium in
subsidies (each is a best response to the other); at it each country's welfare is `2A²/25`,
below its free-trade welfare `A²/9` when `A ≠ 0`, and total sales to the third market rise from
the free-trade `2A/3` to `4A/5`, so the importing country gains. -/
theorem problem_8_5 {A : ℝ} (hA : 0 < A) :
    (∀ s, (A - s - A / 5) * (A + 2 * s - A / 5) / 9 ≤
      (A - A / 5 - A / 5) * (A + 2 * (A / 5) - A / 5) / 9) ∧
      (A - A / 5 - A / 5) * (A + 2 * (A / 5) - A / 5) / 9 = 2 * A ^ 2 / 25 ∧
      2 * A ^ 2 / 25 < (A - 0 - 0) * (A + 2 * 0 - 0) / 9 ∧
      (A + 2 * 0 - 0) / 3 + (A + 2 * 0 - 0) / 3 <
        (A + 2 * (A / 5) - A / 5) / 3 + (A + 2 * (A / 5) - A / 5) / 3 ∧
      (A + 2 * (A / 5) - A / 5) / 3 + (A + 2 * (A / 5) - A / 5) / 3 = 4 * A / 5 := by
  refine ⟨fun s => ?_, by ring, by nlinarith, by linarith, by ring⟩
  have := problem_8_5_bestResponse A (A / 5) s
  have e : (A - A / 5) / 4 = A / 5 := by ring
  rw [e] at this
  exact this

end Feenstra.QuotasSubsidies
