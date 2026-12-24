/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.BorderEffects
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Trade with knowledge spillovers

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 352–354, (10.29)–(10.32).

* `spilloverUtility` is the instantaneous utility (10.29), the log of a CES aggregate of the two
  final goods with elasticity `η > 1`; `spilloverPriceIndex` is (10.31) and `spilloverDemand`
  the demands (10.30). `spilloverPriceIndex_eq_border` identifies (10.31) with the Chapter 5
  CES price index.
* `equation_10_30`: the demands (10.30) maximise (10.29) on the budget set and exhaust it
  (via `equation_5_24`); `equation_10_29_logRealExpenditure`: at those demands
  `U(y, y*) = ln(E/P)` (via `equation_5_25`).
* `spilloverGrowthRate σ α ρ L = [L/α − (σ−1)ρ]/σ` is the steady-state growth rate (10.28) of an
  economy with `L` workers. `spillover_steadyState_iff`: the steady-state conditions (full
  employment (10.26) and the arbitrage condition (10.27) with `ẇ = 0`) hold iff
  `g = spilloverGrowthRate σ α ρ L` and `X = L − αg`.
* `equation_10_32`: the "blown-up autarky" argument stated precisely. With free trade in
  intermediate inputs at a common wage (so a common input output `x`), and complete knowledge
  spillovers (innovation costs `α/(N + N*)` in both countries), the two national full-employment
  conditions and the common arbitrage condition imply that world variety `N + N*` grows at
  `g_w = [(L + L*)/α − (σ−1)ρ]/σ`, the autarky rate of an economy with `L + L*` workers.
* `spillover_scaleEffect`: `g_w − g_a = L*/(ασ) > 0` (and likewise for the foreign country):
  the scale effect; `spilloverGrowthRate_pos_iff`: growth is positive iff `L/α > (σ−1)ρ`.
* `semiEndogenous_growth_tendsto_zero`: the semi-endogenous remark (p. 354). With innovation
  costs `α/N^β`, `β < 1`, a fixed labour force and `N → ∞`, the growth rate of varieties tends
  to zero.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Finset Filter Topology

/-- Feenstra, (10.29), p. 353: `U(y, y*) = ln[(y^{(η−1)/η} + (y*)^{(η−1)/η})^{η/(η−1)}]`. -/
noncomputable def spilloverUtility (η y ys : ℝ) : ℝ :=
  Real.log ((y ^ ((η - 1) / η) + ys ^ ((η - 1) / η)) ^ (η / (η - 1)))

/-- Feenstra, (10.31), p. 353: `P(p_y, p_y*) = [p_y^{1−η} + (p_y*)^{1−η}]^{1/(1−η)}`. -/
noncomputable def spilloverPriceIndex (η py pys : ℝ) : ℝ :=
  (py ^ (1 - η) + pys ^ (1 - η)) ^ (1 / (1 - η))

/-- Feenstra, (10.30), p. 353: the demand `(p/P)^{−η}(E/P)` for a final good with price `p`. -/
noncomputable def spilloverDemand (η py pys E p : ℝ) : ℝ :=
  (p / spilloverPriceIndex η py pys) ^ (-η) * (E / spilloverPriceIndex η py pys)

/-- Feenstra, p. 352: the steady-state growth rate `[L/α − (σ−1)ρ]/σ` of varieties in an
economy (or integrated world) with `L` workers, (10.28) and (10.32). -/
noncomputable def spilloverGrowthRate (σ α ρ L : ℝ) : ℝ := (L / α - (σ - 1) * ρ) / σ

/-- The price index (10.31) is the Chapter 5 CES price index (5.25) over the two final goods
with unit weights. -/
lemma spilloverPriceIndex_eq_border (η py pys : ℝ) :
    spilloverPriceIndex η py pys =
      Feenstra.GravityIncreasingReturns.borderPriceIndex (fun _ => 1) ![py, pys] η := by
  simp [spilloverPriceIndex, Feenstra.GravityIncreasingReturns.borderPriceIndex,
    Fin.sum_univ_two]

/-- The demands (10.30) are the Chapter 5 CES demands (5.24). -/
lemma spilloverDemand_eq_border (η py pys E : ℝ) (i : Fin 2) :
    spilloverDemand η py pys E (![py, pys] i) =
      Feenstra.GravityIncreasingReturns.borderDemand (fun _ => 1) ![py, pys] η E i := by
  simp [spilloverDemand, Feenstra.GravityIncreasingReturns.borderDemand,
    spilloverPriceIndex_eq_border]

/-- The price index (10.31) is positive. -/
lemma spilloverPriceIndex_pos {η py pys : ℝ} (hpy : 0 < py) (hpys : 0 < pys) :
    0 < spilloverPriceIndex η py pys :=
  rpow_pos_of_pos (add_pos (rpow_pos_of_pos hpy _) (rpow_pos_of_pos hpys _)) _

/-- Feenstra, (10.30), p. 353: for `η > 1`, positive prices and expenditure `E > 0`, the demands
`y = (p_y/P)^{−η}(E/P)`, `y* = (p_y*/P)^{−η}(E/P)` exhaust the budget and maximise the utility
(10.29) over all nonnegative, nonzero bundles costing at most `E`. -/
theorem equation_10_30 {η py pys E : ℝ} (hη : 1 < η) (hpy : 0 < py) (hpys : 0 < pys)
    (hE : 0 < E) :
    py * spilloverDemand η py pys E py + pys * spilloverDemand η py pys E pys = E ∧
    ∀ y ys : ℝ, 0 ≤ y → 0 ≤ ys → 0 < y + ys → py * y + pys * ys ≤ E →
      spilloverUtility η y ys ≤
        spilloverUtility η (spilloverDemand η py pys E py) (spilloverDemand η py pys E pys) := by
  have hN : ∀ i : Fin 2, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hp : ∀ i : Fin 2, 0 < ![py, pys] i := by
    intro i; fin_cases i
    · exact hpy
    · exact hpys
  have hd0 := spilloverDemand_eq_border η py pys E 0
  have hd1 := spilloverDemand_eq_border η py pys E 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd0 hd1
  have hη0 : 0 < η := by linarith
  set ρ := (η - 1) / η with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hη0
  have hexp : 0 < η / (η - 1) := div_pos hη0 (by linarith)
  refine ⟨?_, fun y ys hy hys hpos hbud => ?_⟩
  · have := Feenstra.GravityIncreasingReturns.border_demand_budget E hN hp hη.ne'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at this
    rw [hd0, hd1]
    exact this
  · have h524 := Feenstra.GravityIncreasingReturns.equation_5_24 hN hp hη hE ![y, ys]
      (by intro i; fin_cases i
          · exact hy
          · exact hys)
      (by simpa [Fin.sum_univ_two] using hbud)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h524
    rw [← hd0, ← hd1] at h524
    have hin : 0 < y ^ ρ + ys ^ ρ := by
      rcases hy.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos h _) (rpow_nonneg hys _)
      · subst h
        have : 0 < ys := by linarith
        exact add_pos_of_nonneg_of_pos (rpow_nonneg le_rfl _) (rpow_pos_of_pos this _)
    unfold spilloverUtility
    exact Real.log_le_log (rpow_pos_of_pos hin _)
      (rpow_le_rpow hin.le h524 hexp.le)

/-- Feenstra, p. 353: at the demands (10.30), utility (10.29) equals `ln(E/P)`, the log of real
expenditure. -/
theorem equation_10_29_logRealExpenditure {η py pys E : ℝ} (hη : 1 < η) (hpy : 0 < py)
    (hpys : 0 < pys) (hE : 0 < E) :
    spilloverUtility η (spilloverDemand η py pys E py) (spilloverDemand η py pys E pys) =
      Real.log (E / spilloverPriceIndex η py pys) := by
  have hN : ∀ i : Fin 2, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hp : ∀ i : Fin 2, 0 < ![py, pys] i := by
    intro i; fin_cases i
    · exact hpy
    · exact hpys
  have hη0 : 0 < η := by linarith
  have h525 := Feenstra.GravityIncreasingReturns.equation_5_25 hN hp hη0.ne' hη.ne' hE
  simp only [Fin.sum_univ_two, one_mul] at h525
  have hd0 := spilloverDemand_eq_border η py pys E 0
  have hd1 := spilloverDemand_eq_border η py pys E 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd0 hd1
  rw [← hd0, ← hd1, ← spilloverPriceIndex_eq_border] at h525
  have hP := spilloverPriceIndex_pos (η := η) hpy hpys
  unfold spilloverUtility
  have hη1 : η - 1 ≠ 0 := by linarith
  rw [h525, ← rpow_mul (div_pos hE hP).le, show (η - 1) / η * (η / (η - 1)) = 1 by
    field_simp, rpow_one]

/-- Feenstra, (10.26)–(10.28), p. 352: in a steady state with `ẇ = 0`, full employment
`L = X + αg` and the arbitrage condition `(1/(σ−1))(X/α) − g = ρ` hold iff
`g = [L/α − (σ−1)ρ]/σ` and `X = L − αg`. -/
theorem spillover_steadyState_iff {σ α ρ L X g : ℝ} (hσ : 1 < σ) (hα : 0 < α) :
    (L = X + α * g ∧ (1 / (σ - 1)) * (X / α) - g = ρ) ↔
      (g = spilloverGrowthRate σ α ρ L ∧ X = L - α * g) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  unfold spilloverGrowthRate
  constructor
  · rintro ⟨h1, h2⟩
    have hX : X = L - α * g := by linarith
    refine ⟨?_, hX⟩
    rw [hX] at h2
    field_simp at h2 ⊢
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [h2, h1]
    field_simp
    ring

/-- Feenstra, (10.32), p. 353, the "blown-up autarky" argument. Suppose intermediate inputs are
freely traded at a common wage `w > 0` (so every input variety has the same output `x` and
profit `π = wx/(σ−1)`), knowledge spills over completely (a new variety costs `α/(N + N*)`
workers in either country, nominal cost `F = αw/(N + N*)`), and the wage is constant. If each
country's labour market clears, `L = Nx + (α/(N+N*))Ṅ` and `L* = N*x + (α/(N+N*))Ṅ*`, and
the arbitrage condition (10.25) holds for the world, `π/F − (Ṅ + Ṅ*)/(N + N*) = ρ`, then world
variety grows at `g_w = [(L + L*)/α − (σ−1)ρ]/σ`: the autarky rate (10.28) of one economy with
`L + L*` workers. -/
theorem equation_10_32 {σ α ρ L Ls N Ns x w Nd Nsd : ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (hN : 0 < N) (hNs : 0 < Ns) (hw : 0 < w)
    (hfe : L = N * x + α / (N + Ns) * Nd) (hfes : Ls = Ns * x + α / (N + Ns) * Nsd)
    (harb : (w * x / (σ - 1)) / (α * w / (N + Ns)) - (Nd + Nsd) / (N + Ns) = ρ) :
    (Nd + Nsd) / (N + Ns) = spilloverGrowthRate σ α ρ (L + Ls) ∧
      L + Ls = (N + Ns) * x + α * ((Nd + Nsd) / (N + Ns)) := by
  have hNw : 0 < N + Ns := add_pos hN hNs
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hworld : L + Ls = (N + Ns) * x + α * ((Nd + Nsd) / (N + Ns)) := by
    rw [hfe, hfes]; field_simp; ring
  have harb' : (1 / (σ - 1)) * ((N + Ns) * x / α) - (Nd + Nsd) / (N + Ns) = ρ := by
    rw [← harb]; field_simp
  exact ⟨((spillover_steadyState_iff hσ hα).1 ⟨hworld, harb'⟩).1, hworld⟩

/-- Feenstra, p. 353: the scale effect of integration with knowledge spillovers,
`g_w − g_a = L*/(ασ)`, positive when `L* > 0`, so world growth exceeds the home autarky rate
(and, symmetrically, the foreign one). -/
theorem spillover_scaleEffect {σ α ρ L Ls : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hLs : 0 < Ls) :
    spilloverGrowthRate σ α ρ (L + Ls) - spilloverGrowthRate σ α ρ L = Ls / (α * σ) ∧
      spilloverGrowthRate σ α ρ L < spilloverGrowthRate σ α ρ (L + Ls) := by
  have hσ0 : 0 < σ := by linarith
  have e : spilloverGrowthRate σ α ρ (L + Ls) - spilloverGrowthRate σ α ρ L = Ls / (α * σ) := by
    unfold spilloverGrowthRate; field_simp; ring
  exact ⟨e, by have := div_pos hLs (mul_pos hα hσ0); linarith⟩

/-- Feenstra, p. 352: the steady-state growth rate is positive iff `L/α > (σ−1)ρ`. -/
theorem spilloverGrowthRate_pos_iff {σ α ρ L : ℝ} (hσ : 0 < σ) :
    0 < spilloverGrowthRate σ α ρ L ↔ (σ - 1) * ρ < L / α := by
  unfold spilloverGrowthRate
  rw [div_pos_iff_of_pos_right hσ, sub_pos]

/-- Feenstra, p. 354, semi-endogenous growth (Jones 1995): with innovation costs `α/N^β`,
`β < 1`, full employment reads `L = X + α g N^{1−β}` (with `g = Ṅ/N`). With fixed `L`,
`X ≥ 0`, `g ≥ 0` and `N → ∞`, the growth rate of varieties tends to zero. -/
theorem semiEndogenous_growth_tendsto_zero {α β L : ℝ} {N X g : ℝ → ℝ} (hα : 0 < α)
    (hβ : β < 1) (hNtop : Tendsto N atTop atTop) (hfe : ∀ t, L = X t + α * g t * N t ^ (1 - β))
    (hX : ∀ t, 0 ≤ X t) (hg : ∀ t, 0 ≤ g t) : Tendsto g atTop (𝓝 0) := by
  have hpow : Tendsto (fun t => N t ^ (-(1 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hNtop
  have hup : Tendsto (fun t => L / α * N t ^ (-(1 - β))) atTop (𝓝 0) := by
    simpa using hpow.const_mul (L / α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall hg) ?_
  filter_upwards [hNtop.eventually_gt_atTop 0] with t ht
  have hNp : 0 < N t ^ (1 - β) := rpow_pos_of_pos ht _
  have hle : α * g t * N t ^ (1 - β) ≤ L := by linarith [hfe t, hX t]
  rw [rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ hNp, le_div_iff₀ hα]
  nlinarith

end Feenstra.TradeEndogenousGrowth
