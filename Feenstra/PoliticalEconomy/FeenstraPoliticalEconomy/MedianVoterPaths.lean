/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.MedianVoter
import FeenstraTwoSectorModels.DifferentiablePaths
import FeenstraTariffsDumping.MonotonePaths

/-!
# The median voter's tariff from primitives (Feenstra, Chapter 9, pp. 301–303)

The module `MedianVoter` takes factor prices, import supply, demand and GDP as differentiable
functions of the import price, with the envelope property `G′(p) = y(p)`, and the tariff `τ(s)` of
(9.5) as differentiable. Here these are derived from the equilibrium conditions.

* Factor prices from zero profits: `medianVoter_rental_falls_of_laborIntensive_import_solved`,
  `medianVoter_rental_rises_of_capitalIntensive_import_solved`,
  `medianVoter_tariff_pos_of_laborIntensive_import_solved`,
  `medianVoter_tariff_neg_of_capitalIntensive_import_solved`.
* Production side: `MedianVoterProduction` (zero profits and full employment at given product
  prices). `medianVoterProduction_gdp` (`p·y = wL + rK`), `medianVoterProduction_supply_mono` (the
  law of supply), `medianVoterProduction_hasDerivAt` (factor prices and outputs are differentiable,
  and GDP satisfies the envelope property), `medianVoterProduction_exists`.
* Demand side: `MedianVoterDemand` (`U″ < 0`), `medianVoterDemand_hasDerivAt` (`d′ = 1/U″ < 0`).
* (9.3): `equation_9_3_solved`, `equation_9_3_solved_capital`, with `m′(p) < 0` derived.
* (9.4): `medianVoter_optimalTariff_pos_solved` (labour-intensive import: the median voter's tariff
  is positive), `medianVoter_optimalTariff_neg_solved` (capital-intensive import: negative);
  instance `medianVoter_optimalTariff_example` (Cobb–Douglas technologies, quadratic utility).
* (9.5): `equation_9_5_solved`, `equation_9_5_exists`, instance `equation_9_5_exists_instance`.
-/

namespace Feenstra.PoliticalEconomy

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Feenstra.TwoSectorModels
open Filter Topology Set

variable {M : TwoByTwo}

/-- Feenstra, p. 303, factor prices solved from zero profits: if the import is the labour-intensive
good `0` (price `s`) and good `1` is the numeraire, then along any positive factor prices that break
even near `p` the rental is differentiable and `dr/dp < 0`. Neither differentiability nor continuity
of `w`, `r` is assumed. -/
theorem medianVoter_rental_falls_of_laborIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = s)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = 1) :
    ∃ w' r' : ℝ, HasDerivAt w w' p ∧ HasDerivAt r r' p ∧ r' < 0 := by
  obtain ⟨hw, hr⟩ := hpos.self_of_nhds
  obtain ⟨cw, cr⟩ := zeroProfit_path_continuousAt hM hFI hpos hzp0 hzp1 continuousAt_id
    continuousAt_const
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hw hr (zeroProfitDet_pos hM hFI hw hr).ne'
    cw cr hzp0 hzp1 (hasDerivAt_id' p) (hasDerivAt_const p 1)
  exact ⟨_, _, h1, h2, medianVoter_rental_falls_of_laborIntensive_import hM hFI hp hw hr h1 h2
    hzp0 hzp1⟩

/-- Feenstra, p. 303, factor prices solved from zero profits: if the import is the
capital-intensive good `1` (price `s`) and good `0` is the numeraire, the rental is differentiable
and `dr/dp > 0`. -/
theorem medianVoter_rental_rises_of_capitalIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = 1)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = s) :
    ∃ w' r' : ℝ, HasDerivAt w w' p ∧ HasDerivAt r r' p ∧ 0 < r' := by
  obtain ⟨hw, hr⟩ := hpos.self_of_nhds
  obtain ⟨cw, cr⟩ := zeroProfit_path_continuousAt hM hFI hpos hzp0 hzp1 continuousAt_const
    continuousAt_id
  obtain ⟨h1, h2⟩ := zeroProfit_path_hasDerivAt hM hw hr (zeroProfitDet_pos hM hFI hw hr).ne'
    cw cr hzp0 hzp1 (hasDerivAt_const p 1) (hasDerivAt_id' p)
  exact ⟨_, _, h1, h2, medianVoter_rental_rises_of_capitalIntensive_import hM hFI hp hw hr h1 h2
    hzp0 hzp1⟩

/-- Feenstra, p. 303, factor prices solved: with a labour-intensive import, `ρᵐ < 1` and `m′ < 0`,
the derivative `r′` exists and the tariff (9.4) is positive. The version that also derives `m′ < 0`
is `medianVoter_optimalTariff_pos_solved`. -/
theorem medianVoter_tariff_pos_of_laborIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p ρ K m' : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = s)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = 1) (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) :
    ∃ r' : ℝ, HasDerivAt r r' p ∧ 0 < (1 - ρ) * r' * K / m' := by
  obtain ⟨-, r', -, h1, h2⟩ :=
    medianVoter_rental_falls_of_laborIntensive_import_solved hM hFI hp hpos hzp0 hzp1
  exact ⟨r', h1, ((equation_9_4_sign hρ hK hm).1).2 h2⟩

/-- Feenstra, p. 303, factor prices solved: with a capital-intensive import, `ρᵐ < 1` and
`m′ < 0`, the derivative `r′` exists and the tariff (9.4) is negative. -/
theorem medianVoter_tariff_neg_of_capitalIntensive_import_solved (hM : M.IsModel)
    (hFI : M.FactorIntensity) {w r : ℝ → ℝ} {p ρ K m' : ℝ} (hp : 0 < p)
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hzp0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = 1)
    (hzp1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = s) (hρ : ρ < 1) (hK : 0 < K) (hm : m' < 0) :
    ∃ r' : ℝ, HasDerivAt r r' p ∧ (1 - ρ) * r' * K / m' < 0 := by
  obtain ⟨-, r', -, h1, h2⟩ :=
    medianVoter_rental_rises_of_capitalIntensive_import_solved hM hFI hp hpos hzp0 hzp1
  exact ⟨r', h1, ((equation_9_4_sign hρ hK hm).2).2 h2⟩

/-- Competitive production at product prices `(p₀, p₁)` in the 2 × 2 model with endowments `L`, `K`
(Feenstra, p. 302 and Chapter 1): positive factor prices `(w, r)`, nonnegative outputs `(y₀, y₁)`,
zero profits in both goods and full employment of both factors. -/
structure MedianVoterProduction (M : TwoByTwo) (K L p₀ p₁ w r y₀ y₁ : ℝ) : Prop where
  wage_pos : 0 < w
  rental_pos : 0 < r
  output_zero : 0 ≤ y₀
  output_one : 0 ≤ y₁
  profit_zero : M.c 0 ![w, r] = p₀
  profit_one : M.c 1 ![w, r] = p₁
  labour : M.a 0 ![w, r] 0 * y₀ + M.a 1 ![w, r] 0 * y₁ = L
  capital : M.a 0 ![w, r] 1 * y₀ + M.a 1 ![w, r] 1 * y₁ = K

/-- The unit cost is positive. -/
theorem medianVoter_unitCost_pos (hM : M.IsModel) (j : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : 0 < M.c j ![w, r] := by
  have h0 := hM.a_pos j ![w, r] 0 (jonesFactorPrices_pos hw hr)
  have h1 := hM.a_pos j ![w, r] 1 (jonesFactorPrices_pos hw hr)
  rw [TwoByTwo.c, TwoByTwo.dot_two]
  exact add_pos (mul_pos hw h0) (mul_pos hr h1)

/-- Feenstra, p. 302: GDP equals factor income, `p₀ y₀ + p₁ y₁ = w L + r K`. -/
theorem medianVoterProduction_gdp {K L p₀ p₁ w r y₀ y₁ : ℝ}
    (h : MedianVoterProduction M K L p₀ p₁ w r y₀ y₁) :
    p₀ * y₀ + p₁ * y₁ = w * L + r * K := by
  have e0 := h.profit_zero
  have e1 := h.profit_one
  rw [TwoByTwo.c, TwoByTwo.dot_two] at e0 e1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  rw [← e0, ← e1, ← h.labour, ← h.capital]
  ring

/-- Competitive outputs maximise the value of production: outputs produced from the same endowments
at other prices are worth at most `w L + r K` at the current prices. -/
theorem medianVoterProduction_revenue_le (hM : M.IsModel)
    {K L p₀ p₁ w r y₀ y₁ q₀ q₁ w' r' z₀ z₁ : ℝ}
    (h : MedianVoterProduction M K L p₀ p₁ w r y₀ y₁)
    (h' : MedianVoterProduction M K L q₀ q₁ w' r' z₀ z₁) :
    p₀ * z₀ + p₁ * z₁ ≤ p₀ * y₀ + p₁ * y₁ := by
  have hs := jonesFactorPrices_pos h.wage_pos h.rental_pos
  have hs' := jonesFactorPrices_pos h'.wage_pos h'.rental_pos
  have hc : ∀ j, M.c j ![w, r] ≤ w * M.a j ![w', r'] 0 + r * M.a j ![w', r'] 1 := fun j => by
    have := hM.a_min j ![w, r] hs _ (hM.a_mem j ![w', r'] hs').1 (hM.a_mem j ![w', r'] hs').2.ge
    rwa [TwoByTwo.dot_two ![w, r] (M.a j ![w', r'])] at this
  have e0 := mul_le_mul_of_nonneg_right (h.profit_zero ▸ hc 0) h'.output_zero
  have e1 := mul_le_mul_of_nonneg_right (h.profit_one ▸ hc 1) h'.output_one
  rw [medianVoterProduction_gdp h, ← h'.labour, ← h'.capital]
  linarith

/-- The law of supply: outputs move with product prices,
`(q₀ - p₀)(z₀ - y₀) + (q₁ - p₁)(z₁ - y₁) ≥ 0`. -/
theorem medianVoterProduction_supply_mono (hM : M.IsModel)
    {K L p₀ p₁ w r y₀ y₁ q₀ q₁ w' r' z₀ z₁ : ℝ}
    (h : MedianVoterProduction M K L p₀ p₁ w r y₀ y₁)
    (h' : MedianVoterProduction M K L q₀ q₁ w' r' z₀ z₁) :
    0 ≤ (q₀ - p₀) * (z₀ - y₀) + (q₁ - p₁) * (z₁ - y₁) := by
  have h1 := medianVoterProduction_revenue_le hM h h'
  have h2 := medianVoterProduction_revenue_le hM h' h
  linarith

/-- If `(y s - y p)(s - p) ≥ 0` near `p`, the derivative of `y` at `p` is nonnegative. -/
theorem medianVoter_deriv_nonneg {y : ℝ → ℝ} {y' p : ℝ} (hy : HasDerivAt y y' p)
    (h : ∀ᶠ s in 𝓝 p, 0 ≤ (s - p) * (y s - y p)) : 0 ≤ y' := by
  refine ge_of_tendsto hy.tendsto_slope ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_field]
  have e : (y s - y p) / (s - p) = (s - p) * (y s - y p) / (s - p) ^ 2 := by
    rcases eq_or_ne (s - p) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [e]
  positivity

/-- Unit input requirements along a differentiable path of factor prices, when they are
differentiable in the relative factor price `ω = w/r`. -/
theorem medianVoter_input_differentiableAt (hM : M.IsModel) {w r : ℝ → ℝ} {w' r' p : ℝ}
    (hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s) (hw : HasDerivAt w w' p) (hr : HasDerivAt r r' p)
    {j l : Fin 2} (ha : DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w p / r p)) :
    DifferentiableAt ℝ (fun s => M.a j ![w s, r s] l) p := by
  have h : DifferentiableAt ℝ (fun s => M.a j ![w s / r s, 1] l) p :=
    DifferentiableAt.comp (g := fun ω => M.a j ![ω, 1] l) (f := fun s => w s / r s) p ha
      (hw.differentiableAt.fun_div hr.differentiableAt hpos.self_of_nhds.2.ne')
  refine h.congr_of_eventuallyEq (hpos.mono fun s hs => ?_)
  simp only [twoSector_a_eq_rel hM j hs.1 hs.2]

/-- Feenstra, p. 302 (the envelope theorem used in (9.3)) and Chapter 1: along competitive
production at differentiable product prices, with good `0` labour intensive and unit inputs
differentiable in `w/r`, factor prices and outputs are differentiable, and GDP
`G = w L + r K` satisfies `G′ = y₀ p₀′ + y₁ p₁′`. The paths are not assumed continuous. -/
theorem medianVoterProduction_hasDerivAt (hM : M.IsModel) (hFI : M.FactorIntensity)
    {w r y₀ y₁ p₀ p₁ : ℝ → ℝ} {K L p p₀' p₁' : ℝ}
    (hprod : ∀ᶠ s in 𝓝 p, MedianVoterProduction M K L (p₀ s) (p₁ s) (w s) (r s) (y₀ s) (y₁ s))
    (hp₀ : HasDerivAt p₀ p₀' p) (hp₁ : HasDerivAt p₁ p₁' p)
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w p / r p)) :
    DifferentiableAt ℝ w p ∧ DifferentiableAt ℝ r p ∧ DifferentiableAt ℝ y₀ p ∧
      DifferentiableAt ℝ y₁ p ∧
      HasDerivAt (fun s => w s * L + r s * K) (y₀ p * p₀' + y₁ p * p₁') p := by
  have h0 := hprod.self_of_nhds
  have hw := h0.wage_pos
  have hr := h0.rental_pos
  have hpos : ∀ᶠ s in 𝓝 p, 0 < w s ∧ 0 < r s :=
    hprod.mono fun s h => ⟨h.wage_pos, h.rental_pos⟩
  have hz0 : ∀ᶠ s in 𝓝 p, M.c 0 ![w s, r s] = p₀ s := hprod.mono fun s h => h.profit_zero
  have hz1 : ∀ᶠ s in 𝓝 p, M.c 1 ![w s, r s] = p₁ s := hprod.mono fun s h => h.profit_one
  have hD := (zeroProfitDet_pos hM hFI hw hr).ne'
  obtain ⟨cw, cr⟩ := zeroProfit_path_continuousAt hM hFI hpos hz0 hz1 hp₀.continuousAt
    hp₁.continuousAt
  obtain ⟨dw, dr⟩ := zeroProfit_path_hasDerivAt hM hw hr hD cw cr hz0 hz1 hp₀ hp₁
  have da := fun j l => (medianVoter_input_differentiableAt hM hpos dw dr (ha j l)).hasDerivAt
  have hD' : M.a 0 ![w p, r p] 0 * M.a 1 ![w p, r p] 1 -
      M.a 1 ![w p, r p] 0 * M.a 0 ![w p, r p] 1 ≠ 0 := hD
  obtain ⟨d0, d1⟩ := linearPair_hasDerivAt (da 0 0) (da 1 0) (da 0 1) (da 1 1)
    (hasDerivAt_const p L) (hasDerivAt_const p K) hD'
    (hprod.mono fun s h => ⟨h.labour, h.capital⟩)
  refine ⟨dw.differentiableAt, dr.differentiableAt, d0.differentiableAt, d1.differentiableAt,
    ((dw.mul_const L).fun_add (dr.mul_const K)).congr_deriv ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, ← h0.labour,
    ← h0.capital, zeroProfitDet]
  ring

/-- Existence of the production side near an equilibrium with both goods produced: if
`(w₀, r₀, z₀, z₁)` is a competitive equilibrium of production at the prices `(p₀(p), p₁(p))` with
`z₀, z₁ > 0`, then such an equilibrium exists at all nearby prices `(p₀(s), p₁(s))`. -/
theorem medianVoterProduction_exists (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p₀ p₁ : ℝ → ℝ} {K L p p₀' p₁' w₀ r₀ z₀ z₁ : ℝ}
    (h : MedianVoterProduction M K L (p₀ p) (p₁ p) w₀ r₀ z₀ z₁) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁)
    (hp₀ : HasDerivAt p₀ p₀' p) (hp₁ : HasDerivAt p₁ p₁' p)
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w₀ / r₀)) :
    ∃ w r y₀ y₁ : ℝ → ℝ, w p = w₀ ∧ r p = r₀ ∧ y₀ p = z₀ ∧ y₁ p = z₁ ∧
      ∀ᶠ s in 𝓝 p, MedianVoterProduction M K L (p₀ s) (p₁ s) (w s) (r s) (y₀ s) (y₁ s) := by
  have hD := (zeroProfitDet_pos hM hFI h.wage_pos h.rental_pos).ne'
  obtain ⟨w, r, hw0, hr0, hpos, hc0, hc1, dw, dr⟩ := zeroProfit_path_exists hM h.wage_pos
    h.rental_pos hD h.profit_zero h.profit_one hp₀ hp₁
  subst hw0 hr0
  have da := fun j l => (medianVoter_input_differentiableAt hM hpos dw dr (ha j l)).hasDerivAt
  have hD' : M.a 0 ![w p, r p] 0 * M.a 1 ![w p, r p] 1 -
      M.a 1 ![w p, r p] 0 * M.a 0 ![w p, r p] 1 ≠ 0 := hD
  obtain ⟨y₀, y₁, hy⟩ := linearPair_exists (u := fun _ => L) (v := fun _ => K)
    (da 0 0).continuousAt (da 1 0).continuousAt (da 0 1).continuousAt (da 1 1).continuousAt hD'
  obtain ⟨d0, d1⟩ := linearPair_hasDerivAt (da 0 0) (da 1 0) (da 0 1) (da 1 1)
    (hasDerivAt_const p L) (hasDerivAt_const p K) hD' hy
  have e1 := (linearPair_iff hD').1 hy.self_of_nhds
  have e2 := (linearPair_iff hD').1 ⟨h.labour, h.capital⟩
  have hy0 : y₀ p = z₀ := e1.1.trans e2.1.symm
  have hy1 : y₁ p = z₁ := e1.2.trans e2.2.symm
  refine ⟨w, r, y₀, y₁, rfl, rfl, hy0, hy1, ?_⟩
  filter_upwards [hpos, hc0, hc1, hy, d0.continuousAt.eventually (Ioi_mem_nhds (hy0 ▸ hz₀)),
    d1.continuousAt.eventually (Ioi_mem_nhds (hy1 ▸ hz₁))] with s k1 k2 k3 k4 k5 k6
  exact ⟨k1.1, k1.2, le_of_lt k5, le_of_lt k6, k2, k3, k4.1, k4.2⟩

/-- Preferences over the import good (Feenstra, (9.1), pp. 301–302): on an open interval `C` of
consumption levels `U` has derivative `dU`, which has derivative `d2U < 0`. -/
structure MedianVoterDemand (U dU d2U : ℝ → ℝ) (C : Set ℝ) : Prop where
  isOpen : IsOpen C
  convex : Convex ℝ C
  utility : ∀ c ∈ C, HasDerivAt U (dU c) c
  marginal : ∀ c ∈ C, HasDerivAt dU (d2U c) c
  concave : ∀ c ∈ C, d2U c < 0

/-- Feenstra, p. 302: the demand `d(p)` defined by `U′(d(p)) = p` is differentiable with
`d′ = 1/U″ < 0`. No regularity of `d` is assumed. -/
theorem medianVoterDemand_hasDerivAt {U dU d2U d : ℝ → ℝ} {C : Set ℝ}
    (hU : MedianVoterDemand U dU d2U C) {p : ℝ} (hd : ∀ᶠ q in 𝓝 p, d q ∈ C ∧ dU (d q) = q) :
    HasDerivAt d (1 / d2U (d p)) p ∧ 1 / d2U (d p) < 0 := by
  have h0 := hd.self_of_nhds.1
  exact ⟨separablePath_hasDerivAt_of_strictAntiOn (s := fun q => q) (hU.isOpen.mem_nhds h0)
    (TariffsDumping.strictAntiOn_of_hasDerivAt_neg hU.convex hU.marginal hU.concave)
    (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2) (hU.marginal _ h0) (hasDerivAt_id' p)
    (hU.concave _ h0).ne, one_div_neg.2 (hU.concave _ h0)⟩

/-- Feenstra, (9.3), p. 302, from primitives, labour-intensive import: demand solves `U′(d) = p`,
factor prices and outputs are the competitive ones at the domestic price `p = p* + t` of good `0`
(the import, labour intensive) with good `1` the numeraire, GDP is `G = wL + rK`, and tariff revenue
is redistributed. Then `r′ < 0`, `y′ ≥ 0` and `m′ = d′L − y′ < 0` exist, and
`dVʰ/dt = (ρʰ − 1) r′ K/L + t m′/L`. -/
theorem equation_9_3_solved (hM : M.IsModel) (hFI : M.FactorIntensity) {U dU d2U d : ℝ → ℝ}
    {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ} {pstar K L ρ t : ℝ}
    (hL : 0 < L) (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L q 1 (w q) (r q) (y q) (yn q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t))) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧ r' < 0 ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ m' < 0 ∧
      HasDerivAt (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ)
        ((ρ - 1) * r' * K / L + t * m' / L) t := by
  have h0 := hprod.self_of_nhds
  have hp : 0 < pstar + t :=
    h0.profit_zero ▸ medianVoter_unitCost_pos hM 0 h0.wage_pos h0.rental_pos
  obtain ⟨-, dr, dy, -, dG⟩ := medianVoterProduction_hasDerivAt hM hFI hprod
    (hasDerivAt_id' (pstar + t)) (hasDerivAt_const (pstar + t) 1) ha
  obtain ⟨-, r', -, hr1, hr2⟩ := medianVoter_rental_falls_of_laborIntensive_import_solved hM hFI hp
    (hprod.mono fun s h => ⟨h.wage_pos, h.rental_pos⟩) (hprod.mono fun s h => h.profit_zero)
    (hprod.mono fun s h => h.profit_one)
  obtain ⟨hd1, hd2⟩ := medianVoterDemand_hasDerivAt hU hd
  have hy' : 0 ≤ deriv y (pstar + t) := medianVoter_deriv_nonneg dy.hasDerivAt
    (hprod.mono fun s h => by simpa using medianVoterProduction_supply_mono hM h0 h)
  have hU0 : HasDerivAt U (pstar + t) (d (pstar + t)) := by
    have h := hU.utility _ hd.self_of_nhds.1
    rwa [hd.self_of_nhds.2] at h
  refine ⟨r', _, hr1, hr2, (hd1.mul_const L).sub dy.hasDerivAt, ?_,
    equation_9_3 hL.ne' hd1 hU0 dy.hasDerivAt (dG.congr_deriv (by ring)) hr1⟩
  linarith [mul_neg_of_neg_of_pos hd2 hL]

/-- Feenstra, (9.3), p. 302, from primitives, capital-intensive import: as `equation_9_3_solved`,
with the import the capital-intensive good `1` and good `0` the numeraire; now `r′ > 0`. -/
theorem equation_9_3_solved_capital (hM : M.IsModel) (hFI : M.FactorIntensity)
    {U dU d2U d : ℝ → ℝ} {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ}
    {pstar K L ρ t : ℝ} (hL : 0 < L) (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L 1 q (w q) (r q) (yn q) (y q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t))) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧ 0 < r' ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ m' < 0 ∧
      HasDerivAt (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ)
        ((ρ - 1) * r' * K / L + t * m' / L) t := by
  have h0 := hprod.self_of_nhds
  have hp : 0 < pstar + t :=
    h0.profit_one ▸ medianVoter_unitCost_pos hM 1 h0.wage_pos h0.rental_pos
  obtain ⟨-, dr, -, dy, dG⟩ := medianVoterProduction_hasDerivAt hM hFI hprod
    (hasDerivAt_const (pstar + t) 1) (hasDerivAt_id' (pstar + t)) ha
  obtain ⟨-, r', -, hr1, hr2⟩ := medianVoter_rental_rises_of_capitalIntensive_import_solved hM hFI
    hp (hprod.mono fun s h => ⟨h.wage_pos, h.rental_pos⟩) (hprod.mono fun s h => h.profit_zero)
    (hprod.mono fun s h => h.profit_one)
  obtain ⟨hd1, hd2⟩ := medianVoterDemand_hasDerivAt hU hd
  have hy' : 0 ≤ deriv y (pstar + t) := medianVoter_deriv_nonneg dy.hasDerivAt
    (hprod.mono fun s h => by simpa using medianVoterProduction_supply_mono hM h0 h)
  have hU0 : HasDerivAt U (pstar + t) (d (pstar + t)) := by
    have h := hU.utility _ hd.self_of_nhds.1
    rwa [hd.self_of_nhds.2] at h
  refine ⟨r', _, hr1, hr2, (hd1.mul_const L).sub dy.hasDerivAt, ?_,
    equation_9_3 hL.ne' hd1 hU0 dy.hasDerivAt (dG.congr_deriv (by ring)) hr1⟩
  linarith [mul_neg_of_neg_of_pos hd2 hL]

/-- Feenstra, (9.4), p. 303, from primitives: let the tariff `t` satisfy the median voter's
first-order condition `dVᵐ/dt = 0` (true at any interior optimum, `IsLocalMax.deriv_eq_zero`), let
the median voter own less capital than average, `ρᵐ < 1`, and let the import be labour intensive.
Then `t = (1 − ρᵐ) r′ K/m′ > 0`: an import tariff. Hypotheses: technology (`IsModel`,
`FactorIntensity`, unit inputs differentiable), preferences (`U″ < 0`), and the equilibrium
conditions near the domestic price. -/
theorem medianVoter_optimalTariff_pos_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {U dU d2U d : ℝ → ℝ} {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ}
    {pstar K L ρ t : ℝ} (hL : 0 < L) (hK : 0 < K) (hρ : ρ < 1)
    (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L q 1 (w q) (r q) (y q) (yn q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t)))
    (hfoc : deriv (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ) t
      = 0) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ t = (1 - ρ) * r' * K / m' ∧ 0 < t := by
  obtain ⟨r', m', h1, h2, h3, h4, h5⟩ :=
    equation_9_3_solved (ρ := ρ) hM hFI hU hL hd hprod ha
  have h := (equation_9_4 hL.ne' h4.ne).1 (h5.deriv.symm.trans hfoc)
  exact ⟨r', m', h1, h3, h, h ▸ ((equation_9_4_sign hρ hK h4).1).2 h2⟩

/-- Feenstra, (9.4), p. 303, from primitives: as `medianVoter_optimalTariff_pos_solved`, but with a
capital-intensive import. Then the median voter's tariff is negative: an import subsidy. -/
theorem medianVoter_optimalTariff_neg_solved (hM : M.IsModel) (hFI : M.FactorIntensity)
    {U dU d2U d : ℝ → ℝ} {C : Set ℝ} (hU : MedianVoterDemand U dU d2U C) {w r y yn : ℝ → ℝ}
    {pstar K L ρ t : ℝ} (hL : 0 < L) (hK : 0 < K) (hρ : ρ < 1)
    (hd : ∀ᶠ q in 𝓝 (pstar + t), d q ∈ C ∧ dU (d q) = q)
    (hprod : ∀ᶠ q in 𝓝 (pstar + t), MedianVoterProduction M K L 1 q (w q) (r q) (yn q) (y q))
    (ha : ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) (w (pstar + t) / r (pstar + t)))
    (hfoc : deriv (medianVoterUtilityOfTariff d U y (fun q => w q * L + r q * K) r pstar K L ρ) t
      = 0) :
    ∃ r' m' : ℝ, HasDerivAt r r' (pstar + t) ∧
      HasDerivAt (medianVoterImports d y L) m' (pstar + t) ∧ t = (1 - ρ) * r' * K / m' ∧ t < 0 := by
  obtain ⟨r', m', h1, h2, h3, h4, h5⟩ :=
    equation_9_3_solved_capital (ρ := ρ) hM hFI hU hL hd hprod ha
  have h := (equation_9_4 hL.ne' h4.ne).1 (h5.deriv.symm.trans hfoc)
  exact ⟨r', m', h1, h3, h, h ▸ ((equation_9_4_sign hρ hK h4).2).2 h2⟩

/-- Unit costs of the Cobb–Douglas model at equal factor prices: `c(v, v) = v c(1, 1)`. -/
theorem medianVoter_cdUnitCost_diag {α v : ℝ} (h0 : 0 < α) (h1 : α < 1) (hv : 0 < v) :
    cdUnitCost α v v = v * cdUnitCost α 1 1 := by
  have hp := cdUnitCost_pos h0 h1 one_pos one_pos
  refine Real.log_injOn_pos (cdUnitCost_pos h0 h1 hv hv) (mul_pos hv hp) ?_
  rw [Real.log_mul hv.ne' hp.ne', log_cdUnitCost h0 h1 hv hv, log_cdUnitCost h0 h1 one_pos one_pos,
    Real.log_one]
  ring

/-- The unit inputs of the Cobb–Douglas model are differentiable in the relative factor price. -/
theorem medianVoter_cd_input_differentiableAt {α : Fin 2 → ℝ} (h0 : ∀ j, 0 < α j) {ω : ℝ}
    (hω : 0 < ω) (j l : Fin 2) :
    DifferentiableAt ℝ (fun v => (cdTwoByTwo α).a j ![v, 1] l) ω := by
  have hc : DifferentiableAt ℝ (fun v => cdUnitCost (α j) v 1) ω :=
    ((differentiableAt_id.div_const (α j)).rpow_const
      (Or.inl (div_pos hω (h0 j)).ne')).mul_const _
  fin_cases l
  · exact (hc.const_mul (α j)).fun_div differentiableAt_id hω.ne'
  · exact (hc.const_mul (1 - α j)).div_const 1

/-- Non-vacuity of `medianVoter_optimalTariff_pos_solved`: Cobb–Douglas technologies with labour
shares `2/3` (import) and `1/3` (numeraire), `K = L = 1`, `U(c) = 2c − c²/2` (demand
`d(p) = 2 − p`), world price `9/10` and tariff `1/10`. There are competitive factor prices and
outputs near the domestic price 1, and a capital ratio `ρ < 1` of the median voter, for which every
hypothesis holds, including the first-order condition. -/
theorem medianVoter_optimalTariff_example :
    ∃ (w r y yn : ℝ → ℝ) (ρ : ℝ), ρ < 1 ∧
      MedianVoterDemand (fun c => 2 * c - c ^ 2 / 2) (fun c => 2 - c) (fun _ => -1) univ ∧
      (∀ᶠ q in 𝓝 (9 / 10 + 1 / 10 : ℝ),
        MedianVoterProduction (cdTwoByTwo ![2 / 3, 1 / 3]) 1 1 q 1 (w q) (r q) (y q) (yn q)) ∧
      (∀ j l, DifferentiableAt ℝ (fun ω => (cdTwoByTwo ![2 / 3, 1 / 3]).a j ![ω, 1] l)
        (w (9 / 10 + 1 / 10) / r (9 / 10 + 1 / 10))) ∧
      deriv (medianVoterUtilityOfTariff (fun p => 2 - p) (fun c => 2 * c - c ^ 2 / 2) y
        (fun q => w q * 1 + r q * 1) r (9 / 10) 1 1 ρ) (1 / 10) = 0 := by
  have h0 : ∀ j, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have h1 : ∀ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j < 1 := fun j => by fin_cases j <;> norm_num
  have hM := cdTwoByTwo_isModel h0 h1
  have hFI := cdTwoByTwo_factorIntensity h0 h1 (by norm_num)
  set M := cdTwoByTwo ![2 / 3, 1 / 3] with hMdef
  set c := cdUnitCost (2 / 3) 1 1 with hc
  have hc0 : 0 < c := cdUnitCost_pos (by norm_num) (by norm_num) one_pos one_pos
  have hc' : cdUnitCost (1 / 3) 1 1 = c := by
    rw [hc, cdUnitCost, cdUnitCost, mul_comm]
    norm_num
  have hv : 0 < c⁻¹ := inv_pos.2 hc0
  have hs := jonesFactorPrices_pos hv hv
  have k0 : cdUnitCost (2 / 3) c⁻¹ c⁻¹ = 1 := by
    rw [medianVoter_cdUnitCost_diag (by norm_num) (by norm_num) hv, ← hc, inv_mul_cancel₀ hc0.ne']
  have k1 : cdUnitCost (1 / 3) c⁻¹ c⁻¹ = 1 := by
    rw [medianVoter_cdUnitCost_diag (by norm_num) (by norm_num) hv, hc', inv_mul_cancel₀ hc0.ne']
  have a00 : M.a 0 ![c⁻¹, c⁻¹] 0 = 2 / 3 * c := by
    change 2 / 3 * cdUnitCost (2 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k0]; field_simp
  have a01 : M.a 0 ![c⁻¹, c⁻¹] 1 = 1 / 3 * c := by
    change (1 - 2 / 3) * cdUnitCost (2 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k0]; field_simp; norm_num
  have a10 : M.a 1 ![c⁻¹, c⁻¹] 0 = 1 / 3 * c := by
    change 1 / 3 * cdUnitCost (1 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k1]; field_simp
  have a11 : M.a 1 ![c⁻¹, c⁻¹] 1 = 2 / 3 * c := by
    change (1 - 1 / 3) * cdUnitCost (1 / 3) c⁻¹ c⁻¹ / c⁻¹ = _
    rw [k1]; field_simp; norm_num
  have hpt : MedianVoterProduction M 1 1 (9 / 10 + 1 / 10) 1 c⁻¹ c⁻¹ c⁻¹ c⁻¹ :=
    { wage_pos := hv
      rental_pos := hv
      output_zero := hv.le
      output_one := hv.le
      profit_zero := by
        rw [hMdef, cdTwoByTwo_c _ _ hs]
        exact k0.trans (by norm_num)
      profit_one := by
        rw [hMdef, cdTwoByTwo_c _ _ hs]
        exact k1
      labour := by rw [a00, a10]; field_simp; norm_num
      capital := by rw [a01, a11]; field_simp; norm_num }
  have hin : ∀ {ω : ℝ}, 0 < ω → ∀ j l, DifferentiableAt ℝ (fun ω => M.a j ![ω, 1] l) ω :=
    fun hω j l => medianVoter_cd_input_differentiableAt h0 hω j l
  obtain ⟨w, r, y, yn, hw0, hr0, -, -, hprod⟩ := medianVoterProduction_exists hM hFI
    (p₀ := fun q => q) (p₁ := fun _ => 1) hpt hv hv (hasDerivAt_id' _) (hasDerivAt_const _ _)
    (hin (div_pos hv hv))
  have ha := hin (ω := w (9 / 10 + 1 / 10) / r (9 / 10 + 1 / 10))
    (by rw [hw0, hr0]; exact div_pos hv hv)
  have hU : MedianVoterDemand (fun c => 2 * c - c ^ 2 / 2) (fun c => 2 - c) (fun _ => -1) univ :=
    { isOpen := isOpen_univ
      convex := convex_univ
      utility := fun x _ => (((hasDerivAt_id' x).const_mul 2).fun_sub
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)
      marginal := fun x _ => (hasDerivAt_id' x).const_sub 2
      concave := fun _ _ => by norm_num }
  have hd : ∀ᶠ q in 𝓝 (9 / 10 + 1 / 10 : ℝ), (2 - q) ∈ (univ : Set ℝ) ∧ 2 - (2 - q) = q :=
    Eventually.of_forall fun q => ⟨mem_univ _, by ring⟩
  obtain ⟨r', m', e1, e2, e3, e4, -⟩ := equation_9_3_solved (ρ := 0) (d := fun q => 2 - q) hM hFI hU
    one_pos hd hprod ha
  refine ⟨w, r, y, yn, 1 - 1 / 10 * m' / r', ?_, hU, hprod, ha, ?_⟩
  · have : 0 < 1 / 10 * m' / r' := div_pos_of_neg_of_neg (by linarith) e2
    linarith
  · obtain ⟨r₁, m₁, f1, -, f3, -, f5⟩ := equation_9_3_solved (ρ := 1 - 1 / 10 * m' / r')
      (d := fun q => 2 - q) hM hFI hU one_pos hd hprod ha
    rw [f5.deriv, f1.unique e1, f3.unique e3]
    have := e2.ne
    field_simp
    ring

/-- Feenstra, (9.5), p. 303, tariff solved: let `R = r′(p* + ·)` and `M = m′(p* + ·)` be
differentiable on an open interval `T` of tariffs, and let the median voter's second-order condition
`d²Vᵐ/dt² = −s R′ K/L + (M + t M′)/L < 0` hold on `T` for `s` near `s₀`. Then any tariffs `τ(s)` in
`T` that satisfy the first-order condition near `s₀` are differentiable, with
`dτ/ds = (R K/L)/(d²Vᵐ/dt²)`, `s = 1 − ρᵐ`; the tariff rises with inequality if `r′ < 0` and falls
if `r′ > 0`. -/
theorem equation_9_5_solved {R Rd N Nd τ : ℝ → ℝ} {T : Set ℝ} {s₀ K L : ℝ} (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hR : ∀ t ∈ T, HasDerivAt R (Rd t) t) (hN : ∀ t ∈ T, HasDerivAt N (Nd t) t)
    (hsoc : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ T, -s * Rd t * K / L + (N t + t * Nd t) / L < 0)
    (hfoc : ∀ᶠ s in 𝓝 s₀, τ s ∈ T ∧ -s * R (τ s) * K / L + τ s * N (τ s) / L = 0) :
    HasDerivAt τ ((R (τ s₀) * K / L) /
        (-s₀ * Rd (τ s₀) * K / L + (N (τ s₀) + τ s₀ * Nd (τ s₀)) / L)) s₀ ∧
      (0 < K → 0 < L → (R (τ s₀) < 0 → 0 < (R (τ s₀) * K / L) /
          (-s₀ * Rd (τ s₀) * K / L + (N (τ s₀) + τ s₀ * Nd (τ s₀)) / L)) ∧
        (0 < R (τ s₀) → (R (τ s₀) * K / L) /
          (-s₀ * Rd (τ s₀) * K / L + (N (τ s₀) + τ s₀ * Nd (τ s₀)) / L) < 0)) := by
  have hT0 := hfoc.self_of_nhds.1
  have hV2 := hsoc.self_of_nhds _ hT0
  refine ⟨?_, fun hK hL => equation_9_5_sign hK hL hV2⟩
  have hR2 : DifferentiableAt ℝ (fun v : ℝ × ℝ => R v.2) (s₀, τ s₀) :=
    DifferentiableAt.comp (g := R) (f := Prod.snd) (s₀, τ s₀) (hR _ hT0).differentiableAt
      differentiableAt_snd
  have hN2 : DifferentiableAt ℝ (fun v : ℝ × ℝ => N v.2) (s₀, τ s₀) :=
    DifferentiableAt.comp (g := N) (f := Prod.snd) (s₀, τ s₀) (hN _ hT0).differentiableAt
      differentiableAt_snd
  have hN3 : DifferentiableAt ℝ (fun v : ℝ × ℝ => v.2 * N v.2) (s₀, τ s₀) :=
    differentiableAt_snd.fun_mul hN2
  have hR3 : DifferentiableAt ℝ (fun v : ℝ × ℝ => -v.1 * R v.2) (s₀, τ s₀) :=
    differentiableAt_fst.fun_neg.fun_mul hR2
  have hF : DifferentiableAt ℝ
      (fun v : ℝ × ℝ => -v.1 * R v.2 * K / L + v.2 * N v.2 / L) (s₀, τ s₀) := by
    simp only [div_eq_mul_inv]
    exact ((hR3.mul_const K).mul_const L⁻¹).fun_add (hN3.mul_const L⁻¹)
  have h := scalarPath_hasDerivAt_of_strictAntiOn (p := τ)
    (F := fun v : ℝ × ℝ => -v.1 * R v.2 * K / L + v.2 * N v.2 / L) (hTo.mem_nhds hT0)
    (hsoc.mono fun s hs => TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
      (fun t ht => medianVoter_secondDerivative (hR t ht) (hN t ht)) hs)
    (fun q _ => (((continuousAt_id.neg.mul continuousAt_const).mul continuousAt_const).div_const
      L).add continuousAt_const) (hfoc.mono fun _ h => h.1) (hfoc.mono fun _ h => h.2) hF
    ((((hasDerivAt_id' s₀).fun_neg.mul_const (R (τ s₀))).mul_const K).div_const L |>.add_const
      (τ s₀ * N (τ s₀) / L)) (medianVoter_secondDerivative (hR _ hT0) (hN _ hT0)) hV2.ne
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.5), p. 303, existence form: if `τ₀ ∈ T` satisfies the median voter's first-order
condition at `s₀` and the second-order condition holds on `T` for `s` near `s₀`, a tariff function
`τ(s)` through `τ₀` satisfying the first-order condition exists near `s₀`, is the only one with
values in `T`, and has the derivative (9.5). -/
theorem equation_9_5_exists {R Rd N Nd : ℝ → ℝ} {T : Set ℝ} {s₀ τ₀ K L : ℝ} (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hR : ∀ t ∈ T, HasDerivAt R (Rd t) t) (hN : ∀ t ∈ T, HasDerivAt N (Nd t) t)
    (hsoc : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ T, -s * Rd t * K / L + (N t + t * Nd t) / L < 0) (hT0 : τ₀ ∈ T)
    (h0 : -s₀ * R τ₀ * K / L + τ₀ * N τ₀ / L = 0) :
    ∃ τ : ℝ → ℝ, τ s₀ = τ₀ ∧
      (∀ᶠ s in 𝓝 s₀, τ s ∈ T ∧ -s * R (τ s) * K / L + τ s * N (τ s) / L = 0) ∧
      (∀ᶠ s in 𝓝 s₀, ∀ q ∈ T, -s * R q * K / L + q * N q / L = 0 → q = τ s) ∧
      HasDerivAt τ ((R τ₀ * K / L) / (-s₀ * Rd τ₀ * K / L + (N τ₀ + τ₀ * Nd τ₀) / L)) s₀ := by
  obtain ⟨τ, h1, h2, -, h4⟩ := TariffsDumping.antitonePath_exists
    (F := fun s q => -s * R q * K / L + q * N q / L) (D := fun _ => T) (t₀ := s₀) (p₀ := τ₀)
    (hsoc.mono fun s hs => TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
      (fun t ht => medianVoter_secondDerivative (hR t ht) (hN t ht)) hs)
    (continuousAt_snd.eventually (hTo.mem_nhds hT0))
    (Eventually.of_forall fun s t ht =>
      (medianVoter_secondDerivative (hR t ht) (hN t ht)).continuousAt.continuousWithinAt)
    (Eventually.of_forall fun q => (((continuousAt_id.neg.mul continuousAt_const).mul
      continuousAt_const).div_const L).add continuousAt_const) h0
  have h := (equation_9_5_solved hTo hTc hR hN hsoc h2).1
  rw [h1] at h
  exact ⟨τ, h1, h2, h4, h⟩

/-- Non-vacuity of `equation_9_5_exists`: `r′ = −1`, `m′ = −1`, `K = L = 1` and inequality
`s₀ = 1/2`: the tariff is `1/2` and rises one for one with inequality. -/
theorem equation_9_5_exists_instance :
    ∃ τ : ℝ → ℝ, τ (1 / 2) = 1 / 2 ∧ HasDerivAt τ 1 (1 / 2) := by
  obtain ⟨τ, h1, -, -, h⟩ := equation_9_5_exists (R := fun _ => -1) (Rd := fun _ => 0)
    (N := fun _ => -1) (Nd := fun _ => 0) (T := univ) (s₀ := 1 / 2) (τ₀ := 1 / 2) (K := 1)
    (L := 1) isOpen_univ convex_univ (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (Eventually.of_forall fun s t _ => by norm_num) (mem_univ _)
    (by norm_num)
  exact ⟨τ, h1, h.congr_deriv (by norm_num)⟩

end Feenstra.PoliticalEconomy
