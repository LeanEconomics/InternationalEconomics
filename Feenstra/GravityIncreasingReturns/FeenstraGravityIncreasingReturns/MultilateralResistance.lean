/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.AndersonVanWincoop
import LeanEconomics.FixedPoint.Brouwer

/-!
# Existence and uniqueness of multilateral resistance

Feenstra, *Advanced International Trade* (2004), Chapter 5, p. 157, (5.32), and fn 11, p. 158.
The text assumes that (5.32) can be solved. Here it is proved (the programme's decision 6).

In the variables `xʲ = (P̃ʲ)^{1−σ} > 0` and `tⁱʲ = (Tⁱʲ)^{1−σ} > 0`, (5.32) is the fixed-point
problem `xʲ = Σᵢ sⁱtⁱʲ/xⁱ` (`multilateralMap`, `multilateral_system_iff`).

* **Existence** (`multilateral_exists_x`, `multilateral_exists`), by **Brouwer's theorem**
  (`LeanEconomics.FixedPoint.brouwer`): the normalised map `y ↦ F(y)/Σₖ F(y)ₖ` sends the compact
  convex set `K = {y : Σ y = 1, yʲ ≥ ε}`, `ε = t_min/(C·t_max)`, into itself, so it has a fixed
  point `y`; then `F(y) = S·y` and `x = √S·y` solves `F(x) = x` (`F` is homogeneous of degree
  `−1`).
* **Uniqueness** (`multilateral_unique_x`, `multilateral_unique`), by a monotonicity argument:
  with `m`, `M` the least and greatest ratios `x'ʲ/xʲ` of two solutions, antitonicity and
  homogeneity of `F` give `mM ≤ 1 ≤ mM`; strict positivity of `t` forces all ratios equal,
  and then `m² = 1`. Neither step uses symmetry of `T`.
* fn 11: with `T ≡ 1` the solution is `P̃ ≡ 1` (`avw_footnote11_unique`). The level of `P̃` is
  pinned down by (5.32): no rescaling `λP̃`, `λ ≠ 1`, of a solution is a solution
  (`multilateral_level_pinned`), so the footnote's "normalization on the absolute level of
  prices" cannot refer to (5.32) itself.
* The Anderson–van Wincoop theorem is therefore not vacuous: for any symmetric positive costs a
  solution exists and the theorem's conclusions hold (`andersonVanWincoop_exists`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Set

variable {ι : Type*} [Fintype ι]

/-- The map `F(x)ʲ = Σᵢ sⁱtⁱʲ/xⁱ` whose fixed points solve (5.32) in `xʲ = (P̃ʲ)^{1−σ}`. -/
noncomputable def multilateralMap (s : ι → ℝ) (t : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, s i * t i j / x i

/-- (5.32) in the variables `xʲ = (P̃ʲ)^{1−σ}`, `tⁱʲ = (Tⁱʲ)^{1−σ}`: for positive `P̃`, `P̃` solves
(5.32) iff `x` is a fixed point of `multilateralMap`. -/
theorem multilateral_system_iff {s Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (hPt : ∀ i, 0 < Pt i)
    (hT : ∀ i j, 0 < T i j) :
    avwSystem s T σ Pt ↔ multilateralMap s (fun i j => T i j ^ (1 - σ))
      (fun j => Pt j ^ (1 - σ)) = fun j => Pt j ^ (1 - σ) := by
  have e : ∀ j, ∑ i, s i * (T i j / Pt i) ^ (1 - σ) =
      multilateralMap s (fun i j => T i j ^ (1 - σ)) (fun j => Pt j ^ (1 - σ)) j := by
    intro j
    refine sum_congr rfl fun i _ => ?_
    rw [div_rpow (hT i j).le (hPt i).le, mul_div_assoc]
  constructor
  · intro h
    funext j
    rw [← e j, ← h j]
  · intro h j
    rw [e j, h]

/-- Positive lower and upper bounds for a positive function on a nonempty finite type. -/
theorem multilateral_bounds {κ : Type*} [Finite κ] [Nonempty κ] {f : κ → ℝ}
    (hf : ∀ k, 0 < f k) : ∃ m M, 0 < m ∧ m ≤ M ∧ ∀ k, m ≤ f k ∧ f k ≤ M := by
  have := Fintype.ofFinite κ
  obtain ⟨k0, -, hk0⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨k1, -, hk1⟩ := exists_max_image univ f univ_nonempty
  exact ⟨f k0, f k1, hf k0, hk0 k1 (mem_univ _), fun k =>
    ⟨hk0 k (mem_univ _), hk1 k (mem_univ _)⟩⟩

/-- **Existence for (5.32)** in the variables `x`: if all `sⁱ > 0` and `tⁱʲ > 0`, then
`xʲ = Σᵢ sⁱtⁱʲ/xⁱ` has a positive solution. Proof by Brouwer's fixed-point theorem on a
compact convex set of normalised vectors. -/
theorem multilateral_exists_x [Nonempty ι] {s : ι → ℝ} {t : ι → ι → ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i j, 0 < t i j) : ∃ x : ι → ℝ, (∀ j, 0 < x j) ∧ multilateralMap s t x = x := by
  obtain ⟨m, M, hm, hmM, hb⟩ := multilateral_bounds (f := fun p : ι × ι => t p.1 p.2)
    (fun p => ht p.1 p.2)
  set C : ℝ := (Fintype.card ι : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  set ε : ℝ := m / (C * M) with hε
  have hεpos : 0 < ε := div_pos hm (mul_pos hCpos hMpos)
  set K : Set (ι → ℝ) := {y | (∀ j, ε ≤ y j) ∧ ∑ j, y j = 1} with hK
  set G : (ι → ℝ) → ι → ℝ := fun y j =>
    multilateralMap s t y j / ∑ k, multilateralMap s t y k with hG
  -- facts on `K`
  have hpos : ∀ y ∈ K, ∀ i, 0 < y i := fun y hy i => lt_of_lt_of_le hεpos (hy.1 i)
  have hA : ∀ y ∈ K, 0 < ∑ i, s i / y i := fun y hy =>
    sum_pos (fun i _ => div_pos (hs i) (hpos y hy i)) univ_nonempty
  have hFlow : ∀ y ∈ K, ∀ j, m * ∑ i, s i / y i ≤ multilateralMap s t y j := by
    intro y hy j
    rw [multilateralMap, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : 0 < s i / y i := div_pos (hs i) (hpos y hy i)
    have h2 := (hb (i, j)).1
    rw [show s i * t i j / y i = t i j * (s i / y i) by ring]
    exact mul_le_mul_of_nonneg_right h2 h1.le
  have hFup : ∀ y ∈ K, ∀ j, multilateralMap s t y j ≤ M * ∑ i, s i / y i := by
    intro y hy j
    rw [multilateralMap, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : 0 < s i / y i := div_pos (hs i) (hpos y hy i)
    have h2 := (hb (i, j)).2
    rw [show s i * t i j / y i = t i j * (s i / y i) by ring]
    exact mul_le_mul_of_nonneg_right h2 h1.le
  have hFpos : ∀ y ∈ K, ∀ j, 0 < multilateralMap s t y j := fun y hy j =>
    lt_of_lt_of_le (mul_pos hm (hA y hy)) (hFlow y hy j)
  have hSpos : ∀ y ∈ K, 0 < ∑ k, multilateralMap s t y k := fun y hy =>
    sum_pos (fun k _ => hFpos y hy k) univ_nonempty
  have hSup : ∀ y ∈ K, ∑ k, multilateralMap s t y k ≤ C * (M * ∑ i, s i / y i) := by
    intro y hy
    calc ∑ k, multilateralMap s t y k ≤ ∑ _k : ι, M * ∑ i, s i / y i :=
          sum_le_sum fun k _ => hFup y hy k
      _ = C * (M * ∑ i, s i / y i) := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- Brouwer's hypotheses
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · have e : {y : ι → ℝ | ∀ j, ε ≤ y j} = ⋂ j, {y | ε ≤ y j} := by
          ext y
          simp [Set.mem_iInter]
        change IsClosed {y : ι → ℝ | ∀ j, ε ≤ y j}
        rw [e]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j)
          continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have h0 : ∀ k, 0 ≤ y k := fun k => (hpos y hy k).le
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 j), ← hy.2]
      exact single_le_sum (fun k _ => h0 k) (mem_univ j)
  have hKconv : Convex ℝ K := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hy.1 j, hz.1 j]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hy.2, hz.2]
      linarith
  have hKne : K.Nonempty := by
    refine ⟨fun _ => 1 / C, fun j => ?_, ?_⟩
    · rw [hε]
      rw [div_le_div_iff₀ (mul_pos hCpos hMpos) hCpos]
      nlinarith
    · rw [sum_const, card_univ, nsmul_eq_mul, ← hC]
      field_simp
  have hGc : ContinuousOn G K := by
    have hFc : ∀ j, ContinuousOn (fun y => multilateralMap s t y j) K := by
      intro j
      exact continuousOn_finsetSum _ fun i _ =>
        continuousOn_const.div (continuous_apply i).continuousOn fun y hy => (hpos y hy i).ne'
    refine continuousOn_pi.mpr fun j => ?_
    exact (hFc j).div (continuousOn_finsetSum _ fun k _ => hFc k) fun y hy => (hSpos y hy).ne'
  have hGm : MapsTo G K K := by
    intro y hy
    refine ⟨fun j => ?_, ?_⟩
    · change ε ≤ multilateralMap s t y j / ∑ k, multilateralMap s t y k
      rw [le_div_iff₀ (hSpos y hy), hε]
      have h1 := hSup y hy
      have h2 := hFlow y hy j
      have hA' := hA y hy
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hCpos hMpos)]
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hCpos hMpos).le
      have h4 := mul_le_mul_of_nonneg_left h1 hm.le
      nlinarith
    · change ∑ j, multilateralMap s t y j / ∑ k, multilateralMap s t y k = 1
      rw [← sum_div, div_self (hSpos y hy).ne']
  obtain ⟨y, hyK, hy⟩ := LeanEconomics.FixedPoint.brouwer hKc hKconv hKne hGc hGm
  -- rescale the normalised fixed point
  set S := ∑ k, multilateralMap s t y k with hS
  have hS0 : 0 < S := hSpos y hyK
  have hFy : ∀ j, multilateralMap s t y j = S * y j := by
    intro j
    have := congrFun hy j
    simp only [hG] at this
    have hS' : (∑ k, multilateralMap s t y k) = S := rfl
    rw [← this, hS']
    field_simp
  set lam := Real.sqrt S with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hS0
  have hlam2 : lam * lam = S := Real.mul_self_sqrt hS0.le
  refine ⟨fun j => lam * y j, fun j => mul_pos hlam0 (hpos y hyK j), ?_⟩
  funext j
  have e : multilateralMap s t (fun j => lam * y j) j = multilateralMap s t y j / lam := by
    simp only [multilateralMap]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := (hpos y hyK i).ne'
    field_simp
  rw [e, hFy j, ← hlam2]
  field_simp

/-- **Uniqueness for (5.32)** in the variables `x`: if all `sⁱ, tⁱʲ > 0`, the positive solution of
`xʲ = Σᵢ sⁱtⁱʲ/xⁱ` is unique. -/
theorem multilateral_unique_x [Nonempty ι] {s : ι → ℝ} {t : ι → ι → ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i j, 0 < t i j) {x x' : ι → ℝ} (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j)
    (hF : multilateralMap s t x = x) (hF' : multilateralMap s t x' = x') : x = x' := by
  set r : ι → ℝ := fun j => x' j / x j with hr
  obtain ⟨k, -, hk⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨l, -, hl⟩ := exists_max_image univ r univ_nonempty
  set m := r k with hm
  set M := r l with hM
  have hm0 : 0 < m := div_pos (hx' k) (hx k)
  have hM0 : 0 < M := div_pos (hx' l) (hx l)
  have hlow : ∀ i, m * x i ≤ x' i := fun i => by
    have := hk i (mem_univ _)
    rw [hr] at this
    simp only at this
    rwa [le_div_iff₀ (hx i)] at this
  have hup : ∀ i, x' i ≤ M * x i := fun i => by
    have := hl i (mem_univ _)
    rw [hr] at this
    simp only at this
    rwa [div_le_iff₀ (hx i)] at this
  have hxl : x' l = M * x l := by
    rw [hM, hr]
    simp only
    field_simp [(hx l).ne']
  have hxk : x' k = m * x k := by
    rw [hm, hr]
    simp only
    field_simp [(hx k).ne']
  -- the map evaluated at a scaled point
  have hscale : ∀ (c : ℝ), 0 < c → ∀ j, ∑ i, s i * t i j / (c * x i) = x j / c := by
    intro c hc j
    have := congrFun hF j
    simp only [multilateralMap] at this
    rw [← this, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := (hx i).ne'
    field_simp
  have hterm : ∀ i j, 0 < s i * t i j := fun i j => mul_pos (hs i) (ht i j)
  -- `M m ≤ 1`
  have h1 : x' l ≤ x l / m := by
    have := congrFun hF' l
    simp only [multilateralMap] at this
    rw [← this, ← hscale m hm0 l]
    exact sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (hterm i l).le (mul_pos hm0 (hx i)) (hlow i)
  -- `M m ≥ 1`
  have h2 : x k / M ≤ x' k := by
    have := congrFun hF' k
    simp only [multilateralMap] at this
    rw [← this, ← hscale M hM0 k]
    exact sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (hterm i k).le (hx' i) (hup i)
  have hMm1 : M * m ≤ 1 := by
    rw [hxl, le_div_iff₀ hm0] at h1
    nlinarith [hx l]
  have hMm2 : 1 ≤ M * m := by
    rw [hxk, div_le_iff₀ hM0] at h2
    nlinarith [hx k]
  -- all ratios equal `m`
  have hall : ∀ i, x' i = m * x i := by
    by_contra hne
    obtain ⟨i0, hi0⟩ := not_forall.mp hne
    have hlt : m * x i0 < x' i0 := lt_of_le_of_ne (hlow i0) (Ne.symm hi0)
    have h3 : x' l < x l / m := by
      have := congrFun hF' l
      simp only [multilateralMap] at this
      rw [← this, ← hscale m hm0 l]
      exact sum_lt_sum (fun i _ =>
        div_le_div_of_nonneg_left (hterm i l).le (mul_pos hm0 (hx i)) (hlow i))
        ⟨i0, mem_univ _, div_lt_div_of_pos_left (hterm i0 l) (mul_pos hm0 (hx i0)) hlt⟩
    rw [hxl, lt_div_iff₀ hm0] at h3
    nlinarith [hx l]
  have hMm : M = m := by
    have := hall l
    rw [hxl] at this
    exact mul_right_cancel₀ (hx l).ne' this
  have hm1 : m = 1 := by
    rw [hMm] at hMm1 hMm2
    nlinarith
  funext i
  rw [hall i, hm1, one_mul]

/-- **Existence of multilateral resistance** (Feenstra, (5.32), p. 157; assumed in the text):
for shares `sⁱ > 0`, trade costs `Tⁱʲ > 0` and `σ ≠ 1`, (5.32) has a solution `P̃ > 0`.
Symmetry of `T` is not needed. -/
theorem multilateral_exists [Nonempty ι] {s : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hT : ∀ i j, 0 < T i j) (hσ : σ ≠ 1) :
    ∃ Pt : ι → ℝ, (∀ i, 0 < Pt i) ∧ avwSystem s T σ Pt := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  obtain ⟨x, hx, hFx⟩ := multilateral_exists_x (t := fun i j => T i j ^ (1 - σ)) hs
    (fun i j => rpow_pos_of_pos (hT i j) _)
  refine ⟨fun j => x j ^ (1 - σ)⁻¹, fun j => rpow_pos_of_pos (hx j) _, ?_⟩
  rw [multilateral_system_iff (fun j => rpow_pos_of_pos (hx j) _) hT]
  have e : (fun j => (x j ^ (1 - σ)⁻¹) ^ (1 - σ)) = x := by
    funext j
    exact rpow_inv_rpow (hx j).le h1
  simp only [e]
  exact hFx

/-- **Uniqueness of multilateral resistance** (Feenstra, (5.32), p. 157): for `sⁱ, Tⁱʲ > 0`
and `σ ≠ 1`, (5.32) has at most one positive solution. -/
theorem multilateral_unique [Nonempty ι] {s : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hT : ∀ i j, 0 < T i j) (hσ : σ ≠ 1) {Pt Pt' : ι → ℝ}
    (hPt : ∀ i, 0 < Pt i) (hPt' : ∀ i, 0 < Pt' i) (h : avwSystem s T σ Pt)
    (h' : avwSystem s T σ Pt') : Pt = Pt' := by
  have e := multilateral_unique_x (t := fun i j => T i j ^ (1 - σ)) hs
    (fun i j => rpow_pos_of_pos (hT i j) _) (fun j => rpow_pos_of_pos (hPt j) _)
    (fun j => rpow_pos_of_pos (hPt' j) _) ((multilateral_system_iff hPt hT).1 h)
    ((multilateral_system_iff hPt' hT).1 h')
  funext j
  exact avw_rpow_inj (hPt j) (hPt' j) hσ (congrFun e j)

/-- Feenstra, fn 11, p. 158: with `Tⁱʲ = 1` for all `i, j` and shares summing to one, the
solution of (5.32) is `P̃ⁱ = 1` for all `i`. -/
theorem avw_footnote11_unique [Nonempty ι] {s : ι → ℝ} {σ : ℝ} (hs : ∀ i, 0 < s i)
    (hsum : ∑ i, s i = 1) (hσ : σ ≠ 1) {Pt : ι → ℝ} (hPt : ∀ i, 0 < Pt i)
    (h : avwSystem s (fun _ _ => 1) σ Pt) : Pt = fun _ => 1 :=
  multilateral_unique hs (fun _ _ => one_pos) hσ hPt (fun _ => one_pos) h
    (avw_footnote11_one hsum)

/-- Feenstra, fn 11, p. 158: (5.32) pins down the level of `P̃`: if `P̃` solves it, no rescaling
`λP̃` with `λ > 0`, `λ ≠ 1` does. -/
theorem multilateral_level_pinned [Nonempty ι] {s : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hT : ∀ i j, 0 < T i j) (hσ : σ ≠ 1) {Pt : ι → ℝ}
    (hPt : ∀ i, 0 < Pt i) (h : avwSystem s T σ Pt) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) : ¬ avwSystem s T σ (fun i => lam * Pt i) := by
  intro h'
  have e := multilateral_unique hs hT hσ hPt (fun i => mul_pos hlam (hPt i)) h h'
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have := congrFun e i
  apply hlam1
  have hP := (hPt i).ne'
  field_simp at this
  linarith

/-- The Anderson–van Wincoop theorem is not vacuous: for symmetric `Tⁱʲ = Tʲⁱ > 0`, shares
`sⁱ > 0`, `Nⁱ > 0`, `Yʷ > 0` and `σ ≠ 1`, there is a (unique) `P̃ > 0` solving (5.32), and with
the prices (5.31) the price indexes equal `P̃` and the goods markets (5.30) clear. -/
theorem andersonVanWincoop_exists [Nonempty ι] {s N : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hT : ∀ i j, 0 < T i j)
    (hsym : ∀ i j, T i j = T j i) (hσ : σ ≠ 1) (hw : 0 < Yw) :
    ∃ Pt : ι → ℝ, (∀ i, 0 < Pt i) ∧ avwSystem s T σ Pt ∧
      (∀ Pt' : ι → ℝ, (∀ i, 0 < Pt' i) → avwSystem s T σ Pt' → Pt' = Pt) ∧
      (∀ j, borderPriceIndex N (fun i => T i j * avwPrice s N Pt σ i) σ = Pt j) ∧
      ∀ i, N i * avwPrice s N Pt σ i *
          ∑ j, borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (s j * Yw) i * T i j =
        s i * Yw := by
  obtain ⟨Pt, hPt, hsol⟩ := multilateral_exists hs hT hσ
  exact ⟨Pt, hPt, hsol, fun Pt' hPt' h' => multilateral_unique hs hT hσ hPt' hPt h' hsol,
    andersonVanWincoop hs hN hPt hT hsym hσ hw hsol⟩

end Feenstra.GravityIncreasingReturns
