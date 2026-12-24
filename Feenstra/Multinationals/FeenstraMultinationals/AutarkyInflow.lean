/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraMultinationals.ProblemsF2
import FeenstraTwoSectorModels.DifferentiablePaths

/-!
# Problem 11.2 solved: a capital inflow into an economy in autarky (Feenstra, p. 409)

`problem_11_2` takes the autarky price `p(K*)` and the factor prices `r(p)`, `w(p)` as
differentiable, with `p′ < 0` and `r′ > 0` given. Here all of this is derived from a two-by-two
general equilibrium (`autarkyInflowEquilibrium`):

* technology: the two-by-two model of Chapter 1, good 1 labour intensive (the exportable, taken as
  numeraire) and good 2 capital intensive (the import-competing good), zero profits and full
  employment of labour `L` and capital `K + K*`;
* demand, as the book assumes for these problems: utility `c₁ + u(c₂)`, `u` strictly concave;
* autarky: domestic consumption of good 2 equals its production. Foreign capital is paid `r K*` in
  the numeraire, so the market for good 1 clears by Walras' law (`autarkyInflow_walras`).

Results:

* **Global answer, no derivatives**: with more foreign capital the price of the capital-intensive
  good and the rental are lower, the wage and the welfare of residents higher
  (`problem_11_2_solved_global`), and the equilibrium is unique (`autarkyInflow_unique`). The proof
  compares the two equilibria by cost minimisation.
* **Derivatives**: every path of equilibria is differentiable, with `dp/dK* < 0`, `dr/dK* < 0`,
  `dw/dK* > 0` and `dV/dK* = −K* dr/dK* > 0` (`problem_11_2_solved`); neither continuity nor
  differentiability of the path is assumed. Existence: `problem_11_2_solved_exists`. The equation
  solved is `u′(y₂(ω)) = c₂(ω, 1)/c₁(ω, 1)` for the wage–rental ratio `ω`.
* Instance: Cobb–Douglas technology and logarithmic utility (`problem_11_2_solved_instance`).
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology
open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Feenstra.TwoSectorModels

variable {M : TwoByTwo} {u mu : ℝ → ℝ}

/-! ### The consumer -/

/-- Utility from the import good in Problems 11.1–11.2: `u` has marginal utility `mu`, continuous
and strictly decreasing, at every positive quantity. -/
def autarkyInflowUtility (u mu : ℝ → ℝ) : Prop :=
  (∀ q, 0 < q → HasDerivAt u (mu q) q) ∧ StrictAntiOn mu (Ioi 0) ∧ ContinuousOn mu (Ioi 0)

/-- With strictly decreasing marginal utility, `mu(y) = p` makes `y` the strict maximiser of the
surplus `u(q) - p q`. -/
theorem autarkyInflow_surplus_lt (hu : autarkyInflowUtility u mu) {p y q : ℝ} (hy : 0 < y)
    (hp : mu y = p) (hq : 0 < q) (hne : q ≠ y) : u q - p * q < u y - p * y := by
  have hd : ∀ x, 0 < x → HasDerivAt u (mu x) x := hu.1
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u mu h
      (fun x hx => (hd x (hq.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hq.trans hx.1))
    have := hu.2.1 (hq.trans hc.1) hy hc.2
    rw [hs, hp, lt_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope u mu h
      (fun x hx => (hd x (hy.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hy.trans hx.1))
    have := hu.2.1 hy (hy.trans hc.1) hc.1
    rw [hs, hp, div_lt_iff₀ (sub_pos.2 h)] at this
    linarith

/-- First-order condition: a positive maximiser `y` of `u(q) - p q` has `mu(y) = p`. -/
theorem autarkyInflow_foc (hu : autarkyInflowUtility u mu) {p y : ℝ} (hy : 0 < y)
    (hmax : ∀ q, 0 < q → u q - p * q ≤ u y - p * y) : mu y = p := by
  have hd : HasDerivAt (fun q => u q - p * q) (mu y - p * 1) y :=
    (hu.1 y hy).sub ((hasDerivAt_id y).const_mul p)
  have hloc : IsLocalMax (fun q => u q - p * q) y :=
    (lt_mem_nhds hy).mono fun q hq => hmax q hq
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-! ### The equilibrium -/

/-- Problem 11.2, p. 409: autarky equilibrium with labour `L` and total capital `Kt = K + K*`.
Good 1 (labour intensive) is the numeraire, `p` is the price of good 2. Factor prices and outputs
are positive, both goods break even (1.7), both factors are fully employed (1.8), and the quantity
of good 2 that maximises `u(q) - p q` is the quantity produced. -/
def autarkyInflowEquilibrium (M : TwoByTwo) (u : ℝ → ℝ) (L Kt p w r y₁ y₂ : ℝ) : Prop :=
  0 < w ∧ 0 < r ∧ 0 < y₁ ∧ 0 < y₂ ∧ M.c 0 ![w, r] = 1 ∧ M.c 1 ![w, r] = p ∧
    (M.a 0 ![w, r] 0 * y₁ + M.a 1 ![w, r] 0 * y₂ = L ∧
      M.a 0 ![w, r] 1 * y₁ + M.a 1 ![w, r] 1 * y₂ = Kt) ∧
    ∀ q, 0 < q → u q - p * q ≤ u y₂ - p * y₂

/-- Welfare of the residents, who own `L` and `K`: quasi-linear utility `c₁ + u(c₂)` with
`c₂ = y₂` and `c₁ = wL + rK - p y₂`. -/
def autarkyInflowWelfare (u : ℝ → ℝ) (L K p w r y₂ : ℝ) : ℝ := u y₂ - p * y₂ + (w * L + r * K)

/-- Walras' law: the output of the numeraire equals the residents' consumption `wL + rK - p y₂` plus
the payment `r K*` to foreign capital. -/
theorem autarkyInflow_walras {L K Ks p w r y₁ y₂ : ℝ}
    (h : autarkyInflowEquilibrium M u L (K + Ks) p w r y₁ y₂) :
    y₁ = (w * L + r * K - p * y₂) + r * Ks := by
  obtain ⟨-, -, -, -, h1, h2, ⟨hL, hK⟩, -⟩ := h
  rw [jonesUnitCost_eq_sum] at h1 h2
  linear_combination -y₁ * h1 - y₂ * h2 + w * hL + r * hK

/-- Output of good 1 at the wage–rental ratio `ω`, from full employment (1.8). -/
noncomputable def autarkyInflowOutputOne (M : TwoByTwo) (L Kt ω : ℝ) : ℝ :=
  (M.a 1 ![ω, 1] 1 * L - M.a 1 ![ω, 1] 0 * Kt) / zeroProfitDet M ω 1

/-- Output of good 2 at the wage–rental ratio `ω`, from full employment (1.8). -/
noncomputable def autarkyInflowOutputTwo (M : TwoByTwo) (L Kt ω : ℝ) : ℝ :=
  (M.a 0 ![ω, 1] 0 * Kt - M.a 0 ![ω, 1] 1 * L) / zeroProfitDet M ω 1

/-- An equilibrium in terms of its wage–rental ratio `ω = w/r` alone: factor prices and the price of
good 2 from zero profits, outputs from full employment, and `mu(y₂) = p`. -/
theorem autarkyInflow_rel (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂) :
    0 < w / r ∧ w = w / r / M.g 0 (w / r) ∧ r = 1 / M.g 0 (w / r) ∧
      p = M.g 1 (w / r) / M.g 0 (w / r) ∧ y₁ = autarkyInflowOutputOne M L Kt (w / r) ∧
      y₂ = autarkyInflowOutputTwo M L Kt (w / r) ∧ mu y₂ = p := by
  obtain ⟨hw, hr, hy1, hy2, h1, h2, ⟨hL, hK⟩, hmax⟩ := h
  have hω : 0 < w / r := div_pos hw hr
  have hD := zeroProfitDet_pos hM hFI hω one_pos
  have hg : 0 < M.g 0 (w / r) := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  rw [jonesUnitCost_eq_rel hM _ hw hr] at h1 h2
  rw [twoSector_a_eq_rel hM 0 hw hr, twoSector_a_eq_rel hM 1 hw hr] at hL hK
  have hr' : r = 1 / M.g 0 (w / r) := by rw [eq_div_iff hg.ne']; exact h1
  refine ⟨hω, ?_, hr', ?_, ?_, ?_, autarkyInflow_foc hu hy2 hmax⟩
  · have : w = w / r * r := by field_simp
    calc w = w / r * r := this
      _ = w / r * (1 / M.g 0 (w / r)) := by rw [← hr']
      _ = _ := by ring
  · rw [← h2, eq_div_iff hg.ne']
    linear_combination M.g 1 (w / r) * h1
  · rw [autarkyInflowOutputOne, eq_div_iff hD.ne', zeroProfitDet, ← hL, ← hK]
    ring
  · rw [autarkyInflowOutputTwo, eq_div_iff hD.ne', zeroProfitDet, ← hL, ← hK]
    ring

/-- Conversely, a ratio `ω > 0` with positive outputs at which `mu(y₂(ω)) = c₂(ω, 1)/c₁(ω, 1)` gives
an equilibrium. -/
theorem autarkyInflow_of_rel (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt ω : ℝ} (hω : 0 < ω)
    (h1 : 0 < autarkyInflowOutputOne M L Kt ω) (h2 : 0 < autarkyInflowOutputTwo M L Kt ω)
    (hmu : mu (autarkyInflowOutputTwo M L Kt ω) = M.g 1 ω / M.g 0 ω) :
    autarkyInflowEquilibrium M u L Kt (M.g 1 ω / M.g 0 ω) (ω / M.g 0 ω) (1 / M.g 0 ω)
      (autarkyInflowOutputOne M L Kt ω) (autarkyInflowOutputTwo M L Kt ω) := by
  have hD := (zeroProfitDet_pos hM hFI hω one_pos).ne'
  have hg : 0 < M.g 0 ω := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  have hw : 0 < ω / M.g 0 ω := div_pos hω hg
  have hr : 0 < 1 / M.g 0 ω := div_pos one_pos hg
  have hq : ω / M.g 0 ω / (1 / M.g 0 ω) = ω := by field_simp
  refine ⟨hw, hr, h1, h2, ?_, ?_, ⟨?_, ?_⟩, fun q hq0 => ?_⟩
  · rw [jonesUnitCost_eq_rel hM _ hw hr, hq]; field_simp
  · rw [jonesUnitCost_eq_rel hM _ hw hr, hq]; ring
  · rw [twoSector_a_eq_rel hM 0 hw hr, twoSector_a_eq_rel hM 1 hw hr, hq, autarkyInflowOutputOne,
      autarkyInflowOutputTwo, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD,
      zeroProfitDet]
    ring
  · rw [twoSector_a_eq_rel hM 0 hw hr, twoSector_a_eq_rel hM 1 hw hr, hq, autarkyInflowOutputOne,
      autarkyInflowOutputTwo, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD,
      zeroProfitDet]
    ring
  · by_cases hqy : q = autarkyInflowOutputTwo M L Kt ω
    · rw [hqy]
    · exact (autarkyInflow_surplus_lt hu h2 hmu hq0 hqy).le

/-! ### Comparing two equilibria -/

/-- The value of an equilibrium's outputs at the prices of another equilibrium is at most the cost
of its factors there: `y₁ + p′ y₂ ≤ w′ L + r′ Kt` (cost minimisation). -/
theorem autarkyInflow_value_le (hM : M.IsModel) {L Kt p w r y₁ y₂ L' Kt' p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L' Kt' p' w' r' y₁' y₂') :
    y₁ + p' * y₂ ≤ w' * L + r' * Kt := by
  obtain ⟨hw, hr, hy1, hy2, -, -, ⟨hL, hK⟩, -⟩ := h
  obtain ⟨hw', hr', -, -, h1, h2, -, -⟩ := h'
  have e0 := TwoByTwo.c_le hM 0 (twoSector_factorPrices_pos hw hr)
    (twoSector_factorPrices_pos hw' hr')
  have e1 := TwoByTwo.c_le hM 1 (twoSector_factorPrices_pos hw hr)
    (twoSector_factorPrices_pos hw' hr')
  rw [h1, TwoByTwo.dot_two] at e0
  rw [h2, TwoByTwo.dot_two] at e1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have f0 := mul_le_mul_of_nonneg_right e0 hy1.le
  have f1 := mul_le_mul_of_nonneg_right e1 hy2.le
  rw [← hL, ← hK]
  linarith

/-- The value of an equilibrium's outputs at its own prices is its factor income. -/
theorem autarkyInflow_value_eq {L Kt p w r y₁ y₂ : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂) : y₁ + p * y₂ = w * L + r * Kt := by
  have h' : autarkyInflowEquilibrium M u L (Kt + 0) p w r y₁ y₂ := by rwa [add_zero]
  have := autarkyInflow_walras h'
  linarith

/-- Stolper–Samuelson along zero profits with good 1 the numeraire: a higher wage–rental ratio goes
with a higher wage, a lower rental and a lower price of the capital-intensive good. -/
theorem autarkyInflow_prices_of_ratio (hM : M.IsModel) (hFI : M.FactorIntensity) {ω ω' : ℝ}
    (hω : 0 < ω) (hlt : ω < ω') : ω / M.g 0 ω < ω' / M.g 0 ω' ∧ 1 / M.g 0 ω' < 1 / M.g 0 ω ∧
      M.g 1 ω' / M.g 0 ω' < M.g 1 ω / M.g 0 ω := by
  have hω' : 0 < ω' := hω.trans hlt
  have hg : ∀ j {x}, 0 < x → 0 < M.g j x := fun j x hx =>
    TwoByTwo.c_pos hM j (TwoByTwo.relPrice_pos hx)
  refine ⟨TwoByTwo.div_g_strictMono hM 0 hω hω' hlt,
    one_div_lt_one_div_of_lt (hg 0 hω) (TwoByTwo.g_strictMono hM 0 hω hω' hlt), ?_⟩
  have h : M.g 0 ω / M.g 1 ω < M.g 0 ω' / M.g 1 ω' :=
    TwoByTwo.unitCost_ratio_strictMono hM hFI hω hω' hlt
  rw [div_lt_div_iff₀ (hg 1 hω) (hg 1 hω')] at h
  rw [div_lt_div_iff₀ (hg 0 hω') (hg 0 hω)]
  linarith

/-- More capital does not lower the equilibrium wage–rental ratio. -/
theorem autarkyInflow_ratio_le (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ Kt' p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L Kt' p' w' r' y₁' y₂') (hK : Kt ≤ Kt') :
    w / r ≤ w' / r' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨-, -, hr, hp, -, -, hmu⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨hω', -, hr', hp', -, -, hmu'⟩ := autarkyInflow_rel hM hFI hu h'
  obtain ⟨-, hrr, hpp⟩ := autarkyInflow_prices_of_ratio hM hFI hω' hlt
  rw [← hr, ← hr'] at hrr
  rw [← hp, ← hp'] at hpp
  have hy2 : y₂' < y₂ := by
    by_contra hle
    push Not at hle
    have := hu.2.1.antitoneOn h.2.2.2.1 h'.2.2.2.1 hle
    rw [hmu, hmu'] at this
    linarith
  have e1 := autarkyInflow_value_le hM h h'
  have e2 := autarkyInflow_value_le hM h' h
  have e3 := autarkyInflow_value_eq h
  have e4 := autarkyInflow_value_eq h'
  nlinarith [mul_pos (sub_pos.2 hpp) (sub_pos.2 hy2),
    mul_nonneg (sub_pos.2 hrr).le (sub_nonneg.2 hK)]

/-- More capital strictly raises the equilibrium wage–rental ratio. -/
theorem autarkyInflow_ratio_lt (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ Kt' p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L Kt' p' w' r' y₁' y₂') (hK : Kt < Kt') :
    w / r < w' / r' := by
  refine lt_of_le_of_ne (autarkyInflow_ratio_le hM hFI hu h h' hK.le) fun heq => ?_
  obtain ⟨hω, hw, hr, hp, -, hy, hmu⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨-, hw', hr', hp', -, hy', hmu'⟩ := autarkyInflow_rel hM hFI hu h'
  rw [← heq] at hy' hp'
  have hyy : y₂ = y₂' :=
    hu.2.1.injOn h.2.2.2.1 h'.2.2.2.1 (by rw [hmu, hmu', hp, hp'])
  have hD := zeroProfitDet_pos hM hFI hω one_pos
  have ha := hM.a_pos 0 _ 0 (TwoByTwo.relPrice_pos hω)
  rw [hy, hy', autarkyInflowOutputTwo, autarkyInflowOutputTwo, div_left_inj' hD.ne'] at hyy
  have := mul_lt_mul_of_pos_left hK ha
  linarith

/-- The autarky equilibrium with given endowments is unique. -/
theorem autarkyInflow_unique (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L Kt p w r y₁ y₂ p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L Kt p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L Kt p' w' r' y₁' y₂') :
    p = p' ∧ w = w' ∧ r = r' ∧ y₁ = y₁' ∧ y₂ = y₂' := by
  have heq : w / r = w' / r' := le_antisymm (autarkyInflow_ratio_le hM hFI hu h h' le_rfl)
    (autarkyInflow_ratio_le hM hFI hu h' h le_rfl)
  obtain ⟨-, hw, hr, hp, h1, h2, -⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨-, hw', hr', hp', h1', h2', -⟩ := autarkyInflow_rel hM hFI hu h'
  rw [← heq] at hw' hr' hp' h1' h2'
  exact ⟨hp.trans hp'.symm, hw.trans hw'.symm, hr.trans hr'.symm, h1.trans h1'.symm,
    h2.trans h2'.symm⟩

/-- Feenstra, Problem 11.2, p. 409, solved globally: compare the autarky equilibria with foreign
capital `s ≥ 0` and `s' > s`. With the larger inflow (a) the price of the capital-intensive good and
the rental are lower, and the wage is higher; (b) the residents' welfare is higher. No
differentiability of technology or of equilibrium prices is used. -/
theorem problem_11_2_solved_global (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K s s' p w r y₁ y₂ p' w' r' y₁' y₂' : ℝ}
    (h : autarkyInflowEquilibrium M u L (K + s) p w r y₁ y₂)
    (h' : autarkyInflowEquilibrium M u L (K + s') p' w' r' y₁' y₂') (hs : 0 ≤ s) (hss : s < s') :
    p' < p ∧ r' < r ∧ w < w' ∧
      autarkyInflowWelfare u L K p w r y₂ < autarkyInflowWelfare u L K p' w' r' y₂' := by
  have hlt := autarkyInflow_ratio_lt hM hFI hu h h' (by linarith)
  obtain ⟨hω, hw, hr, hp, -, -, hmu⟩ := autarkyInflow_rel hM hFI hu h
  obtain ⟨-, hw', hr', hp', -, -, hmu'⟩ := autarkyInflow_rel hM hFI hu h'
  obtain ⟨hww, hrr, hpp⟩ := autarkyInflow_prices_of_ratio hM hFI hω hlt
  rw [← hw, ← hw'] at hww
  rw [← hr, ← hr'] at hrr
  rw [← hp, ← hp'] at hpp
  refine ⟨hpp, hrr, hww, ?_⟩
  have hne : y₂ ≠ y₂' := by
    rintro rfl
    linarith [hmu.symm.trans hmu']
  have e1 := autarkyInflow_surplus_lt hu h'.2.2.2.1 hmu' h.2.2.2.1 hne
  have e2 := autarkyInflow_value_le hM h h'
  have e3 := autarkyInflow_value_eq h
  unfold autarkyInflowWelfare
  nlinarith [mul_nonneg (sub_pos.2 hrr).le hs]

/-! ### Derivatives of the equilibrium -/

/-- The capital requirement moves against the labour requirement along the isoquant: if
`a_jL(ω, 1)` has derivative `α` at `ω`, then `a_jK(ω, 1)` has derivative `-ω α`. -/
theorem autarkyInflow_capital_hasDerivAt (hM : M.IsModel) (j : Fin 2) {ω α : ℝ} (hω : 0 < ω)
    (hα : HasDerivAt (fun t => M.a j ![t, 1] 0) α ω) :
    HasDerivAt (fun t => M.a j ![t, 1] 1) (-(ω * α)) ω := by
  have h := (TwoByTwo.unitCost_hasDerivAt hM j hω).sub ((hasDerivAt_id ω).mul hα)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, Pi.mul_apply, id, TwoByTwo.g_eq]
    ring
  · simp only [id]
    ring

/-- The labour requirement does not increase with the wage–rental ratio, so its derivative is
nonpositive (cost minimisation). -/
theorem autarkyInflow_labour_deriv_nonpos (hM : M.IsModel) (j : Fin 2) {ω α : ℝ} (hω : 0 < ω)
    (hα : HasDerivAt (fun t => M.a j ![t, 1] 0) α ω) : α ≤ 0 := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hα).mono_left
    (nhdsWithin_mono ω (fun t (ht : t ∈ Ioi ω) => (Set.mem_Ioi.1 ht).ne'))
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : ω < t := ht
  have h1 := TwoByTwo.c_le hM j (TwoByTwo.relPrice_pos hω) (TwoByTwo.relPrice_pos (hω.trans ht'))
  have h2 := TwoByTwo.c_le hM j (TwoByTwo.relPrice_pos (hω.trans ht')) (TwoByTwo.relPrice_pos hω)
  simp only [TwoByTwo.c, TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at h1 h2
  rw [slope_def_field]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 ht') hc]

/-- The price of good 2 along zero profits, `P(ω) = c₂(ω, 1)/c₁(ω, 1)`, has derivative
`-|A|/c₁(ω, 1)²`. -/
theorem autarkyInflow_price_hasDerivAt (hM : M.IsModel) {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun t => M.g 1 t / M.g 0 t) (-(zeroProfitDet M ω 1 / M.g 0 ω ^ 2)) ω := by
  have hg : 0 < M.g 0 ω := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  refine ((TwoByTwo.unitCost_hasDerivAt hM 1 hω).div (TwoByTwo.unitCost_hasDerivAt hM 0 hω)
    hg.ne').congr_deriv ?_
  rw [← neg_div]
  congr 1
  rw [TwoByTwo.g_eq, TwoByTwo.g_eq, zeroProfitDet]
  ring

/-- The supply of good 2 at given endowments has derivative
`(a₁K + ω a₁L)(α₁ y₁ + α₂ y₂)/|A| ≤ 0` in the wage–rental ratio, `αⱼ` being the derivatives of the
labour requirements. -/
theorem autarkyInflow_output_hasDerivAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {L Kt ω α₁ α₂ : ℝ} (hω : 0 < ω) (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ ω)
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ ω) :
    HasDerivAt (autarkyInflowOutputTwo M L Kt)
      ((M.a 0 ![ω, 1] 1 + ω * M.a 0 ![ω, 1] 0) * (α₁ * autarkyInflowOutputOne M L Kt ω +
        α₂ * autarkyInflowOutputTwo M L Kt ω) / zeroProfitDet M ω 1) ω := by
  have hD := (zeroProfitDet_pos hM hFI hω one_pos).ne'
  have hκ₁ := autarkyInflow_capital_hasDerivAt hM 0 hω hα₁
  have hκ₂ := autarkyInflow_capital_hasDerivAt hM 1 hω hα₂
  have hn := (hα₁.mul_const Kt).sub (hκ₁.mul_const L)
  have hd := (hα₁.mul hκ₂).sub (hα₂.mul hκ₁)
  refine (hn.div hd hD).congr_deriv ?_
  simp only [autarkyInflowOutputOne, autarkyInflowOutputTwo, zeroProfitDet, Pi.sub_apply,
    Pi.mul_apply] at hD ⊢
  field_simp
  ring

/-- The excess marginal utility `mu(y₂(ω)) - P(ω)`, whose zero is the equilibrium, has the positive
derivative `m′ ∂y₂/∂ω + |A|/c₁²` in `ω` where both outputs are positive (`m′ < 0` is the derivative
of `mu`). -/
theorem autarkyInflow_excess_hasDerivAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {L Kt ω α₁ α₂ m' : ℝ} (hω : 0 < ω) (h1 : 0 < autarkyInflowOutputOne M L Kt ω)
    (h2 : 0 < autarkyInflowOutputTwo M L Kt ω)
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ ω)
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ ω)
    (hm : HasDerivAt mu m' (autarkyInflowOutputTwo M L Kt ω)) (hm' : m' < 0) :
    ∃ b, 0 < b ∧ HasDerivAt
      (fun t => mu (autarkyInflowOutputTwo M L Kt t) - M.g 1 t / M.g 0 t) b ω := by
  have hD := zeroProfitDet_pos hM hFI hω one_pos
  have hg : 0 < M.g 0 ω := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω)
  have hY := autarkyInflow_output_hasDerivAt (L := L) (Kt := Kt) hM hFI hω hα₁ hα₂
  refine ⟨_, ?_, (hm.comp ω hY).sub (autarkyInflow_price_hasDerivAt hM hω)⟩
  have ha := hM.a_pos 0 _ 0 (TwoByTwo.relPrice_pos hω)
  have hb := hM.a_pos 0 _ 1 (TwoByTwo.relPrice_pos hω)
  have n1 := autarkyInflow_labour_deriv_nonpos hM 0 hω hα₁
  have n2 := autarkyInflow_labour_deriv_nonpos hM 1 hω hα₂
  have hneg : (M.a 0 ![ω, 1] 1 + ω * M.a 0 ![ω, 1] 0) * (α₁ * autarkyInflowOutputOne M L Kt ω +
        α₂ * autarkyInflowOutputTwo M L Kt ω) / zeroProfitDet M ω 1 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_) hD.le
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg n1 h1.le)
      (mul_nonpos_of_nonpos_of_nonneg n2 h2.le)
  have h3 := mul_nonneg_of_nonpos_of_nonpos hm'.le hneg
  have h4 : 0 < zeroProfitDet M ω 1 / M.g 0 ω ^ 2 := by positivity
  linarith

/-- The outputs are continuous in endowments and the wage–rental ratio. -/
theorem autarkyInflow_outputs_continuousAt (hM : M.IsModel) (hFI : M.FactorIntensity) {L K : ℝ}
    {v : ℝ × ℝ} (hv : 0 < v.2) :
    ContinuousAt (fun v : ℝ × ℝ => autarkyInflowOutputOne M L (K + v.1) v.2) v ∧
      ContinuousAt (fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2) v := by
  have hD := (zeroProfitDet_pos hM hFI hv one_pos).ne'
  have ha : ∀ j l, ContinuousAt (fun v : ℝ × ℝ => M.a j ![v.2, 1] l) v := fun j l =>
    ContinuousAt.comp (f := Prod.snd) (g := fun t : ℝ => M.a j ![t, 1] l)
      ((hM.a_cont j l).continuousAt (Ioi_mem_nhds hv)) continuousAt_snd
  have hK : ContinuousAt (fun v : ℝ × ℝ => K + v.1) v := by fun_prop
  have hDc : ContinuousAt (fun v : ℝ × ℝ => zeroProfitDet M v.2 1) v :=
    ((ha 0 0).mul (ha 1 1)).sub ((ha 1 0).mul (ha 0 1))
  exact ⟨(((ha 1 1).mul continuousAt_const).sub ((ha 1 0).mul hK)).div hDc hD,
    (((ha 0 0).mul hK).sub ((ha 0 1).mul continuousAt_const)).div hDc hD⟩

/-- Local existence with control: near an equilibrium ratio `ω₀` at the inflow `s₀`, for every
`ε > 0` and all inflows `s` close to `s₀` there is an equilibrium with ratio within `ε` of `ω₀`
(intermediate value theorem for the excess marginal utility). -/
theorem autarkyInflow_local_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K s₀ ω₀ α₁ α₂ m' : ℝ} (hω : 0 < ω₀)
    (h1 : 0 < autarkyInflowOutputOne M L (K + s₀) ω₀)
    (h2 : 0 < autarkyInflowOutputTwo M L (K + s₀) ω₀)
    (h0 : mu (autarkyInflowOutputTwo M L (K + s₀) ω₀) = M.g 1 ω₀ / M.g 0 ω₀)
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ ω₀)
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ ω₀)
    (hm : HasDerivAt mu m' (autarkyInflowOutputTwo M L (K + s₀) ω₀)) (hm' : m' < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∃ ω, |ω - ω₀| < ε ∧ 0 < ω ∧ 0 < autarkyInflowOutputOne M L (K + s) ω ∧
      0 < autarkyInflowOutputTwo M L (K + s) ω ∧
      mu (autarkyInflowOutputTwo M L (K + s) ω) = M.g 1 ω / M.g 0 ω := by
  set F : ℝ × ℝ → ℝ := fun v => mu (autarkyInflowOutputTwo M L (K + v.1) v.2) -
    M.g 1 v.2 / M.g 0 v.2 with hF
  have hFc : ∀ v : ℝ × ℝ, 0 < v.2 → 0 < autarkyInflowOutputTwo M L (K + v.1) v.2 →
      ContinuousAt F v := by
    intro v hv hy
    have hg : ∀ j, ContinuousAt (fun v : ℝ × ℝ => M.g j v.2) v := fun j =>
      ContinuousAt.comp (f := Prod.snd) (g := M.g j)
        (TwoByTwo.unitCost_hasDerivAt hM j hv).continuousAt continuousAt_snd
    refine ContinuousAt.sub ?_ ((hg 1).div (hg 0)
      (TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hv)).ne')
    exact ContinuousAt.comp (f := fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2)
      (g := mu) (hu.2.2.continuousAt (Ioi_mem_nhds hy))
      (autarkyInflow_outputs_continuousAt hM hFI hv).2
  obtain ⟨hc1, hc2⟩ := autarkyInflow_outputs_continuousAt (L := L) (K := K) hM hFI
    (v := (s₀, ω₀)) hω
  have hpos : ∀ᶠ v : ℝ × ℝ in 𝓝 (s₀, ω₀), 0 < v.2 ∧
      0 < autarkyInflowOutputOne M L (K + v.1) v.2 ∧
      0 < autarkyInflowOutputTwo M L (K + v.1) v.2 :=
    (continuousAt_snd.eventually (lt_mem_nhds hω)).and
      ((hc1.eventually (lt_mem_nhds h1)).and (hc2.eventually (lt_mem_nhds h2)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  obtain ⟨b, hb, hder⟩ := autarkyInflow_excess_hasDerivAt hM hFI hω h1 h2 hα₁ hα₂ hm hm'
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hb)
  obtain ⟨δ', hδ', hsl'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsl)
  obtain ⟨e, he0, heε, heδ, heδ'⟩ : ∃ e, 0 < e ∧ e < ε ∧ e < δ ∧ e < δ' := by
    obtain ⟨e, he, he'⟩ := exists_between (lt_min hε (lt_min hδ hδ'))
    exact ⟨e, he, he'.trans_le (min_le_left _ _),
      he'.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      he'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hF0 : F (s₀, ω₀) = 0 := by simp only [hF]; rw [h0, sub_self]
  have hsign : ∀ ω, ω ≠ ω₀ → |ω - ω₀| < δ' → 0 < (ω - ω₀)⁻¹ * F (s₀, ω) := by
    intro ω hne hω'
    have := hsl' (y := ω) (by rwa [Real.dist_eq]) hne
    rw [slope_def_field] at this
    have e1 : mu (autarkyInflowOutputTwo M L (K + s₀) ω₀) - M.g 1 ω₀ / M.g 0 ω₀ = 0 := hF0
    rw [e1, sub_zero, div_eq_inv_mul] at this
    exact this
  have hhi : 0 < F (s₀, ω₀ + e) := by
    have := hsign (ω₀ + e) (by linarith) (by rwa [add_sub_cancel_left, abs_of_pos he0])
    rw [add_sub_cancel_left] at this
    exact pos_of_mul_pos_right this (inv_pos.2 he0).le
  have hlo : F (s₀, ω₀ - e) < 0 := by
    have := hsign (ω₀ - e) (by linarith) (by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos he0])
    rw [sub_sub_cancel_left, inv_neg, neg_mul] at this
    exact neg_of_mul_neg_right (by linarith) (inv_pos.2 he0).le
  have hin : ∀ s ω, |s - s₀| < δ → |ω - ω₀| ≤ e → dist ((s, ω) : ℝ × ℝ) (s₀, ω₀) < δ := by
    intro s ω hs hω'
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hs)
      (by simpa [Real.dist_eq] using hω'.trans_lt heδ)
  have hcs : ∀ ω, |ω - ω₀| ≤ e → ContinuousAt (fun s => F (s, ω)) s₀ := by
    intro ω hω'
    obtain ⟨p1, -, p3⟩ := hball (hin s₀ ω (by simpa using hδ) hω')
    exact ContinuousAt.comp (f := fun s : ℝ => (s, ω)) (g := F) (hFc (s₀, ω) p1 p3) (by fun_prop)
  have ehi := (hcs (ω₀ + e) (by simp [abs_of_pos he0])).eventually (lt_mem_nhds hhi)
  have elo := (hcs (ω₀ - e) (by simp [abs_of_pos he0])).eventually (gt_mem_nhds hlo)
  have enear : ∀ᶠ s in 𝓝 s₀, |s - s₀| < δ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [ehi, elo, enear] with s hs1 hs2 hs3
  have habs : ∀ ω ∈ Icc (ω₀ - e) (ω₀ + e), |ω - ω₀| ≤ e := fun ω hω' =>
    abs_le.2 ⟨by linarith [hω'.1], by linarith [hω'.2]⟩
  have hcont : ContinuousOn (fun ω => F (s, ω)) (Icc (ω₀ - e) (ω₀ + e)) := by
    intro ω hω'
    obtain ⟨p1, -, p3⟩ := hball (hin s ω hs3 (habs ω hω'))
    exact (ContinuousAt.comp (f := fun ω : ℝ => (s, ω)) (g := F) (hFc (s, ω) p1 p3)
      (by fun_prop)).continuousWithinAt
  obtain ⟨ω, hω', hz⟩ := intermediate_value_Icc (by linarith) hcont ⟨hs2.le, hs1.le⟩
  obtain ⟨p1, p2, p3⟩ := hball (hin s ω hs3 (habs ω hω'))
  exact ⟨ω, (habs ω hω').trans_lt heε, p1, p2, p3, sub_eq_zero.1 hz⟩

/-- Feenstra, Problem 11.2, p. 409, solved for the derivatives. Let `(p, w, r, y₁, y₂)(s)` be
autarky equilibria with foreign capital `s` near `K*`, where the labour requirements `a₁L(ω, 1)`,
`a₂L(ω, 1)` are differentiable at the wage–rental ratio at `K*`, and marginal utility `mu = u′` has
a derivative `m′ < 0` at `y₂(K*)`. Then the prices are differentiable at `K*` and
(a) `dp/dK* < 0`, `dr/dK* < 0`, `dw/dK* > 0`;
(b) the residents' welfare has derivative `-K* dr/dK*`, positive when `K* > 0`.
Neither continuity nor differentiability of the path is assumed. -/
theorem problem_11_2_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K Ks α₁ α₂ m' : ℝ} {p w r y₁ y₂ : ℝ → ℝ}
    (heq : ∀ᶠ s in 𝓝 Ks, autarkyInflowEquilibrium M u L (K + s) (p s) (w s) (r s) (y₁ s) (y₂ s))
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ (w Ks / r Ks))
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ (w Ks / r Ks))
    (hm : HasDerivAt mu m' (y₂ Ks)) (hm' : m' < 0) :
    ∃ p' w' r' : ℝ, HasDerivAt p p' Ks ∧ HasDerivAt w w' Ks ∧ HasDerivAt r r' Ks ∧
      p' < 0 ∧ 0 < w' ∧ r' < 0 ∧
      HasDerivAt (fun s => autarkyInflowWelfare u L K (p s) (w s) (r s) (y₂ s)) (-(Ks * r')) Ks ∧
      (0 < Ks → 0 < -(Ks * r')) := by
  have hrel := heq.mono fun s hs => autarkyInflow_rel hM hFI hu hs
  have h0 := heq.self_of_nhds
  obtain ⟨hω, -, -, hp0, hy1, hy2, hmu0⟩ := hrel.self_of_nhds
  set ω : ℝ → ℝ := fun s => w s / r s with hωdef
  have hω0 : 0 < ω Ks := hω
  have hD := zeroProfitDet_pos hM hFI hω0 one_pos
  have hg : 0 < M.g 0 (ω Ks) := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hω0)
  have h1 : 0 < autarkyInflowOutputOne M L (K + Ks) (ω Ks) := hy1 ▸ h0.2.2.1
  have h2 : 0 < autarkyInflowOutputTwo M L (K + Ks) (ω Ks) := hy2 ▸ h0.2.2.2.1
  have hm2 : HasDerivAt mu m' (autarkyInflowOutputTwo M L (K + Ks) (ω Ks)) := hy2 ▸ hm
  have hz : mu (autarkyInflowOutputTwo M L (K + Ks) (ω Ks)) = M.g 1 (ω Ks) / M.g 0 (ω Ks) := by
    rw [← hp0, ← hmu0, ← hy2]
  -- continuity of the ratio, from local existence and uniqueness
  have hcont : ContinuousAt ω Ks := by
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    filter_upwards [heq, autarkyInflow_local_exists hM hFI hu hω0 h1 h2 hz hα₁ hα₂ hm2 hm' hε]
      with s hs hex
    obtain ⟨x, hx, hx0, hx1, hx2, hxz⟩ := hex
    have hs' := autarkyInflow_of_rel hM hFI hu hx0 hx1 hx2 hxz
    have hgx : 0 < M.g 0 x := TwoByTwo.c_pos hM 0 (TwoByTwo.relPrice_pos hx0)
    have hq : x / M.g 0 x / (1 / M.g 0 x) = x := by field_simp
    have hle := autarkyInflow_ratio_le hM hFI hu hs hs' le_rfl
    have hge := autarkyInflow_ratio_le hM hFI hu hs' hs le_rfl
    rw [hq] at hle hge
    have : ω s = x := le_antisymm hle hge
    rw [this, Real.dist_eq]
    exact hx
  -- the scalar equation for the ratio
  obtain ⟨b, hb, hderω⟩ := autarkyInflow_excess_hasDerivAt hM hFI hω0 h1 h2 hα₁ hα₂ hm2 hm'
  have ha0 := hM.a_pos 0 _ 0 (TwoByTwo.relPrice_pos hω0)
  have hders : HasDerivAt (fun s => mu (autarkyInflowOutputTwo M L (K + s) (ω Ks)) -
      M.g 1 (ω Ks) / M.g 0 (ω Ks)) (m' * (M.a 0 ![ω Ks, 1] 0 / zeroProfitDet M (ω Ks) 1)) Ks := by
    have hY : HasDerivAt (fun s => autarkyInflowOutputTwo M L (K + s) (ω Ks))
        (M.a 0 ![ω Ks, 1] 0 / zeroProfitDet M (ω Ks) 1) Ks := by
      have := ((((hasDerivAt_id Ks).const_add K).const_mul (M.a 0 ![ω Ks, 1] 0)).sub_const
        (M.a 0 ![ω Ks, 1] 1 * L)).div_const (zeroProfitDet M (ω Ks) 1)
      exact this.congr_deriv (by rw [mul_one])
    exact (HasDerivAt.comp (h₂ := mu) Ks hm2 hY).sub_const _
  have hκ₁ := autarkyInflow_capital_hasDerivAt hM 0 hω0 hα₁
  have hκ₂ := autarkyInflow_capital_hasDerivAt hM 1 hω0 hα₂
  have hsnd : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' (ω Ks) →
      DifferentiableAt ℝ (fun v : ℝ × ℝ => f v.2) (Ks, ω Ks) := fun {f f'} hf =>
    DifferentiableAt.comp (g := f) (f := Prod.snd) (Ks, ω Ks) hf.differentiableAt
      differentiableAt_snd
  have hYd : DifferentiableAt ℝ (fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2)
      (Ks, ω Ks) := by
    have hKd : DifferentiableAt ℝ (fun v : ℝ × ℝ => K + v.1) (Ks, ω Ks) := by fun_prop
    have hDd : DifferentiableAt ℝ (fun v : ℝ × ℝ => zeroProfitDet M v.2 1) (Ks, ω Ks) :=
      ((hsnd hα₁).mul (hsnd hκ₂)).sub ((hsnd hα₂).mul (hsnd hκ₁))
    have hN := ((hsnd hα₁).mul hKd).sub ((hsnd hκ₁).mul_const L)
    have hQ := hN.mul ((hasDerivAt_inv hD.ne').differentiableAt.comp (Ks, ω Ks) hDd)
    simp only [autarkyInflowOutputTwo, div_eq_mul_inv]
    exact hQ
  have hFd : DifferentiableAt ℝ (fun v : ℝ × ℝ => mu (autarkyInflowOutputTwo M L (K + v.1) v.2) -
      M.g 1 v.2 / M.g 0 v.2) (Ks, ω Ks) :=
    (DifferentiableAt.comp (g := mu)
      (f := fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2) (Ks, ω Ks)
      hm2.differentiableAt hYd).sub (hsnd (autarkyInflow_price_hasDerivAt hM hω0))
  have hω' := scalarPath_hasDerivAt hFd hders hderω hb.ne' hcont (hrel.mono fun s hs => by
    obtain ⟨-, -, -, hs1, -, hs2, hs3⟩ := hs
    change mu (autarkyInflowOutputTwo M L (K + s) (w s / r s)) - _ = 0
    rw [← hs2, hs3, hs1, sub_self])
  set ω' := -(m' * (M.a 0 ![ω Ks, 1] 0 / zeroProfitDet M (ω Ks) 1) / b) with hω'def
  have hωpos : 0 < ω' := by
    rw [hω'def, ← neg_div, ← neg_mul]
    exact div_pos (mul_pos (neg_pos.2 hm') (div_pos ha0 hD)) hb
  -- prices as functions of the ratio
  have hg0 := TwoByTwo.unitCost_hasDerivAt hM 0 hω0
  have hb0 := hM.a_pos 0 _ 1 (TwoByTwo.relPrice_pos hω0)
  have hp : HasDerivAt p (-(zeroProfitDet M (ω Ks) 1 / M.g 0 (ω Ks) ^ 2) * ω') Ks :=
    (HasDerivAt.comp (h₂ := fun t => M.g 1 t / M.g 0 t) Ks
      (autarkyInflow_price_hasDerivAt hM hω0) hω').congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.2.2.1)
  have hw : HasDerivAt w (M.a 0 ![ω Ks, 1] 1 / M.g 0 (ω Ks) ^ 2 * ω') Ks := by
    have hh : HasDerivAt (fun t => t / M.g 0 t) (M.a 0 ![ω Ks, 1] 1 / M.g 0 (ω Ks) ^ 2) (ω Ks) := by
      refine ((hasDerivAt_id (ω Ks)).div hg0 hg.ne').congr_deriv ?_
      congr 1
      rw [TwoByTwo.g_eq, id]
      ring
    exact (HasDerivAt.comp (h₂ := fun t => t / M.g 0 t) Ks hh hω').congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.1)
  have hr : HasDerivAt r (-(M.a 0 ![ω Ks, 1] 0 / M.g 0 (ω Ks) ^ 2) * ω') Ks := by
    have hh : HasDerivAt (fun t => 1 / M.g 0 t) (-(M.a 0 ![ω Ks, 1] 0 / M.g 0 (ω Ks) ^ 2))
        (ω Ks) := by
      refine ((hasDerivAt_const (ω Ks) (1 : ℝ)).div hg0 hg.ne').congr_deriv ?_
      rw [← neg_div]
      congr 1
      ring
    exact (HasDerivAt.comp (h₂ := fun t => 1 / M.g 0 t) Ks hh hω').congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.2.1)
  have hrneg : -(M.a 0 ![ω Ks, 1] 0 / M.g 0 (ω Ks) ^ 2) * ω' < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hωpos
  refine ⟨_, _, _, hp, hw, hr, mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hωpos,
    by positivity, hrneg, ?_, fun hKs => by nlinarith⟩
  -- welfare
  obtain ⟨y₂', hy₂⟩ : ∃ y₂', HasDerivAt y₂ y₂' Ks := by
    have hpair : HasDerivAt (fun s => (s, ω s)) ((1 : ℝ), ω') Ks := (hasDerivAt_id Ks).prodMk hω'
    have hcomp : HasDerivAt (fun s => autarkyInflowOutputTwo M L (K + s) (ω s)) _ Ks :=
      HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => autarkyInflowOutputTwo M L (K + v.1) v.2)
        (f := fun s => (s, ω s)) Ks hYd.hasFDerivAt hpair
    exact ⟨_, hcomp.congr_of_eventuallyEq
      (hrel.mono fun s hs => hs.2.2.2.2.2.1)⟩
  have hud : HasDerivAt u (mu (y₂ Ks)) (y₂ Ks) := hu.1 _ h0.2.2.2.1
  have hV := ((HasDerivAt.comp (h₂ := u) Ks hud hy₂).sub (hp.mul hy₂)).add
    ((hw.mul_const L).add (hr.mul_const K))
  refine hV.congr_deriv ?_
  -- zero profits and full employment: `w′L + r′(K + K*) = p′ y₂`
  obtain ⟨hw0, hr0, -, -, -, -, ⟨hL, hK⟩, -⟩ := h0
  rw [twoSector_a_eq_rel hM 0 hw0 hr0, twoSector_a_eq_rel hM 1 hw0 hr0] at hL hK
  change M.a 0 ![ω Ks, 1] 0 * y₁ Ks + M.a 1 ![ω Ks, 1] 0 * y₂ Ks = L at hL
  change M.a 0 ![ω Ks, 1] 1 * y₁ Ks + M.a 1 ![ω Ks, 1] 1 * y₂ Ks = K + Ks at hK
  have hGDP : M.a 0 ![ω Ks, 1] 1 * L - M.a 0 ![ω Ks, 1] 0 * (K + Ks) =
      -zeroProfitDet M (ω Ks) 1 * y₂ Ks := by
    rw [← hL, ← hK, zeroProfitDet]
    ring
  rw [hmu0]
  linear_combination ω' / M.g 0 (ω Ks) ^ 2 * hGDP

/-- Feenstra, Problem 11.2, p. 409, existence form: from an autarky equilibrium at the inflow `K*`,
under the regularity of `problem_11_2_solved` at that equilibrium, a path of autarky equilibria
passes through it for inflows near `K*`, with the derivatives and signs of `problem_11_2_solved`. -/
theorem problem_11_2_solved_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    (hu : autarkyInflowUtility u mu) {L K Ks α₁ α₂ m' p₀ w₀ r₀ y₁₀ y₂₀ : ℝ}
    (h0 : autarkyInflowEquilibrium M u L (K + Ks) p₀ w₀ r₀ y₁₀ y₂₀)
    (hα₁ : HasDerivAt (fun t => M.a 0 ![t, 1] 0) α₁ (w₀ / r₀))
    (hα₂ : HasDerivAt (fun t => M.a 1 ![t, 1] 0) α₂ (w₀ / r₀))
    (hm : HasDerivAt mu m' y₂₀) (hm' : m' < 0) :
    ∃ p w r y₁ y₂ : ℝ → ℝ, p Ks = p₀ ∧ w Ks = w₀ ∧ r Ks = r₀ ∧ y₁ Ks = y₁₀ ∧ y₂ Ks = y₂₀ ∧
      (∀ᶠ s in 𝓝 Ks, autarkyInflowEquilibrium M u L (K + s) (p s) (w s) (r s) (y₁ s) (y₂ s)) ∧
      ∃ p' w' r' : ℝ, HasDerivAt p p' Ks ∧ HasDerivAt w w' Ks ∧ HasDerivAt r r' Ks ∧
        p' < 0 ∧ 0 < w' ∧ r' < 0 ∧
        HasDerivAt (fun s => autarkyInflowWelfare u L K (p s) (w s) (r s) (y₂ s))
          (-(Ks * r')) Ks ∧ (0 < Ks → 0 < -(Ks * r')) := by
  obtain ⟨hω, -, -, hp0, hy1, hy2, hmu0⟩ := autarkyInflow_rel hM hFI hu h0
  have hloc := autarkyInflow_local_exists (L := L) (K := K) (s₀ := Ks) hM hFI hu hω
    (hy1 ▸ h0.2.2.1) (hy2 ▸ h0.2.2.2.1) (by rw [← hp0, ← hmu0, ← hy2]) hα₁ hα₂ (hy2 ▸ hm) hm'
    one_pos
  have hex : ∀ s, ∃ q : ℝ × ℝ × ℝ × ℝ × ℝ,
      (∃ q' : ℝ × ℝ × ℝ × ℝ × ℝ, autarkyInflowEquilibrium M u L (K + s) q'.1 q'.2.1 q'.2.2.1
        q'.2.2.2.1 q'.2.2.2.2) →
      autarkyInflowEquilibrium M u L (K + s) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    intro s
    by_cases h : ∃ q' : ℝ × ℝ × ℝ × ℝ × ℝ, autarkyInflowEquilibrium M u L (K + s) q'.1 q'.2.1
        q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hex
  have hq0 := hq Ks ⟨(p₀, w₀, r₀, y₁₀, y₂₀), h0⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := autarkyInflow_unique hM hFI hu hq0 h0
  have heq : ∀ᶠ s in 𝓝 Ks, autarkyInflowEquilibrium M u L (K + s) (q s).1 (q s).2.1 (q s).2.2.1
      (q s).2.2.2.1 (q s).2.2.2.2 := by
    filter_upwards [hloc] with s hs
    obtain ⟨x, -, hx0, hx1, hx2, hxz⟩ := hs
    exact hq s ⟨(_, _, _, _, _), autarkyInflow_of_rel hM hFI hu hx0 hx1 hx2 hxz⟩
  exact ⟨fun s => (q s).1, fun s => (q s).2.1, fun s => (q s).2.2.1, fun s => (q s).2.2.2.1,
    fun s => (q s).2.2.2.2, e1, e2, e3, e4, e5, heq,
    problem_11_2_solved hM hFI hu heq (by rwa [e2, e3]) (by rwa [e2, e3]) (by rwa [e5]) hm'⟩

/-! ### A worked instance -/

/-- Logarithmic utility `B ln q`, `B > 0`, satisfies `autarkyInflowUtility` with marginal utility
`B/q`. -/
theorem autarkyInflow_log_utility {B : ℝ} (hB : 0 < B) :
    autarkyInflowUtility (fun q => B * Real.log q) (fun q => B / q) := by
  refine ⟨fun q hq => ?_, fun x hx y _ hxy => div_lt_div_of_pos_left hB hx hxy, ?_⟩
  · exact ((Real.hasDerivAt_log hq.ne').const_mul B).congr_deriv (by ring)
  · exact continuousOn_const.div continuousOn_id fun q hq => (Set.mem_Ioi.1 hq).ne'

/-- Non-vacuity of `problem_11_2_solved` and its existence form: Cobb–Douglas technology with labour
exponents `(2/3, 1/3)`, unit cost `C` at factor prices `(1, 1)`, `L = 1`, `K = K* = 1/2`, and
utility `c₁ + ln(c₂)/C`. The equilibrium at `K* = 1/2` has `p = 1`, `w = r = y₁ = y₂ = 1/C`, a path
of equilibria passes through it, and along it a further capital inflow lowers `p` and `r` and raises
`w` and welfare. -/
theorem problem_11_2_solved_instance :
    ∃ C : ℝ, 0 < C ∧ ∃ p w r y₁ y₂ : ℝ → ℝ, p (1 / 2) = 1 ∧
      w (1 / 2) = 1 / C ∧ r (1 / 2) = 1 / C ∧ y₁ (1 / 2) = 1 / C ∧ y₂ (1 / 2) = 1 / C ∧
      (∀ᶠ s in 𝓝 (1 / 2), autarkyInflowEquilibrium (cdTwoByTwo ![2 / 3, 1 / 3])
        (fun q => 1 / C * Real.log q) 1 (1 / 2 + s) (p s) (w s) (r s) (y₁ s) (y₂ s)) ∧
      ∃ p' w' r' : ℝ, HasDerivAt p p' (1 / 2) ∧ HasDerivAt w w' (1 / 2) ∧
        HasDerivAt r r' (1 / 2) ∧ p' < 0 ∧ 0 < w' ∧ r' < 0 ∧
        HasDerivAt (fun s => autarkyInflowWelfare (fun q => 1 / C * Real.log q) 1 (1 / 2)
          (p s) (w s) (r s) (y₂ s)) (-(1 / 2 * r')) (1 / 2) := by
  have hα0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hα1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := by
    intro j; fin_cases j <;> norm_num
  have hM := cdTwoByTwo_isModel hα0 hα1
  have hFI := cdTwoByTwo_factorIntensity hα0 hα1 (by norm_num)
  set C := cdUnitCost (2 / 3) 1 1 with hC
  have hC0 : 0 < C := cdUnitCost_pos (by norm_num) (by norm_num) one_pos one_pos
  have hC' : cdUnitCost (1 / 3) 1 1 = C := by
    rw [hC, cdUnitCost, cdUnitCost, mul_comm]
    norm_num
  have h11 : StrictlyPositive ![(1 : ℝ), 1] := twoSector_factorPrices_pos one_pos one_pos
  have hg0 : (cdTwoByTwo ![2 / 3, 1 / 3]).g 0 1 = C := by
    rw [TwoByTwo.g, cdTwoByTwo_c _ _ h11]; rfl
  have hg1 : (cdTwoByTwo ![2 / 3, 1 / 3]).g 1 1 = C := by
    rw [TwoByTwo.g, cdTwoByTwo_c _ _ h11, ← hC']; rfl
  have a00 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 0 ![1, 1] 0 = 2 / 3 * C := by
    simp [cdTwoByTwo, hC]
  have a01 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 0 ![1, 1] 1 = 1 / 3 * C := by
    simp [cdTwoByTwo, hC]; norm_num
  have a10 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 1 ![1, 1] 0 = 1 / 3 * C := by
    rw [← hC']; simp [cdTwoByTwo]
  have a11 : (cdTwoByTwo ![2 / 3, 1 / 3]).a 1 ![1, 1] 1 = 2 / 3 * C := by
    rw [← hC']; simp [cdTwoByTwo]; norm_num
  have hdet : zeroProfitDet (cdTwoByTwo ![2 / 3, 1 / 3]) 1 1 = 1 / 3 * C ^ 2 := by
    rw [zeroProfitDet, a00, a01, a10, a11]; ring
  have hy1 : autarkyInflowOutputOne (cdTwoByTwo ![2 / 3, 1 / 3]) 1 (1 / 2 + 1 / 2) 1 = 1 / C := by
    rw [autarkyInflowOutputOne, a10, a11, hdet]; field_simp; norm_num
  have hy2 : autarkyInflowOutputTwo (cdTwoByTwo ![2 / 3, 1 / 3]) 1 (1 / 2 + 1 / 2) 1 = 1 / C := by
    rw [autarkyInflowOutputTwo, a00, a01, hdet]; field_simp; norm_num
  have hB : 0 < 1 / C := by positivity
  have hu := autarkyInflow_log_utility hB
  have heq := autarkyInflow_of_rel (L := 1) (Kt := 1 / 2 + 1 / 2) hM hFI hu one_pos
    (by rw [hy1]; exact hB) (by rw [hy2]; exact hB)
    (by rw [hy2, hg0, hg1]; field_simp)
  rw [hy1, hy2, hg0, hg1, div_self hC0.ne'] at heq
  have hq : 1 / C / (1 / C) = 1 := by field_simp
  -- the labour requirements are differentiable
  have hdiff : ∀ j, ∃ α, HasDerivAt (fun t => (cdTwoByTwo ![2 / 3, 1 / 3]).a j ![t, 1] 0) α 1 := by
    intro j
    have hg := TwoByTwo.unitCost_hasDerivAt hM j one_pos
    refine ⟨_, ((hg.const_mul ((![2 / 3, 1 / 3] : Fin 2 → ℝ) j)).div (hasDerivAt_id (1 : ℝ))
      one_ne_zero).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds (one_pos (α := ℝ))] with t ht
    simp only [Pi.div_apply, id, TwoByTwo.g]
    rw [cdTwoByTwo_c _ _ (twoSector_factorPrices_pos ht one_pos)]
    rfl
  obtain ⟨α₁, hα₁⟩ := hdiff 0
  obtain ⟨α₂, hα₂⟩ := hdiff 1
  have hmu : HasDerivAt (fun q : ℝ => 1 / C / q) (-C) (1 / C) :=
    ((hasDerivAt_const (1 / C) (1 / C)).div (hasDerivAt_id (1 / C)) hB.ne').congr_deriv (by
      simp only [id]; field_simp; norm_num)
  obtain ⟨p, w, r, y₁, y₂, e1, e2, e3, e4, e5, hev, p', w', r', d1, d2, d3, s1, s2, s3, dV, -⟩ :=
    problem_11_2_solved_exists hM hFI hu heq (by rwa [hq]) (by rwa [hq]) hmu (neg_neg_of_pos hC0)
  exact ⟨C, hC0, p, w, r, y₁, y₂, e1, e2, e3, e4, e5, hev, p', w', r', d1, d2, d3, s1, s2, s3, dV⟩

end Feenstra.Multinationals
