/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Capital flows in a one-sector economy (Feenstra, Chapter 11, pp. 376–377)

MacDougall (1960): one good, `y = f(L, K)` linearly homogeneous and concave, product price one.
Labour `L` is fixed, so output is a function `y(K)` of capital with derivative the rental
`r = f_K(K)`, and concavity makes `f_K` decreasing. The home capital stock is `K₀`, the foreign
inflow `K*`; the rental falls from `r₀ = f_K(K₀)` to `r₁ = f_K(K₀ + K*)`.

* (11.1): the rise in GDP is `Δy = ∫_{K₀}^{K₀+K*} f_K dK = A + B`, with `B = r₁K*` the payment
  to foreign capital and `A = ∫ (f_K − r₁) dK` (`equation_11_1`).
* The net welfare gain to the home country is `A` (`capitalFlow_welfareGain`); it is
  nonnegative for a decreasing `f_K` and strictly positive when `f_K` is strictly decreasing
  (`f_KK < 0`) and `K* > 0` (`capitalFlow_netGain_nonneg`, `capitalFlow_netGain_pos`).
* The rental falls, so area `C = (r₀ − r₁)K₀ ≥ 0` (`capitalFlow_rental_falls`).
* Footnote 3: with Euler's identities `y₀ = w₀L + r₀K₀`, `y₁ = w₁L + r₁(K₀ + K*)`, the wage bill
  rises by `A + C` (`footnote_11_3`), so labour gains, capital loses `C`
  (`footnote_11_3_labour_gains`).
* Instance: `f(L, K) = √(LK)` with `L = 1`, `K₀ = 1`, `K* = 3`: `Δy = 1`, `B = 3/4`,
  `A = 1/4 > 0`, `C = 1/4`, and the wage rises from `1/2` to `1` (`capitalFlow_instance`).
-/

namespace Feenstra.Multinationals

open Set MeasureTheory intervalIntegral

/-- Feenstra, Figure 11.3, p. 377: area `A`, the net welfare gain, `∫_{K₀}^{K₀+K*} (f_K − r₁)`
with `r₁ = f_K(K₀ + K*)`. -/
noncomputable def capitalFlowNetGain (fK : ℝ → ℝ) (K₀ Ks : ℝ) : ℝ :=
  ∫ K in K₀..K₀ + Ks, (fK K - fK (K₀ + Ks))

/-- Feenstra, Figure 11.3, p. 377: area `B`, the payment `r₁K*` to foreign capital. -/
def capitalFlowForeignPayment (fK : ℝ → ℝ) (K₀ Ks : ℝ) : ℝ := fK (K₀ + Ks) * Ks

/-- Feenstra, Figure 11.3, p. 377: area `C = (r₀ − r₁)K₀`, the income redistributed from home
capital to labour. -/
def capitalFlowRedistribution (fK : ℝ → ℝ) (K₀ Ks : ℝ) : ℝ := (fK K₀ - fK (K₀ + Ks)) * K₀

/-- Feenstra, (11.1), p. 376: if output `y(K)` has derivative `f_K` on `[K₀, K₀ + K*]` and `f_K`
is decreasing there (concave `f`), the increase in GDP from the capital inflow is
`Δy = ∫_{K₀}^{K₀+K*} f_K dK = A + B`. -/
theorem equation_11_1 {y fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 ≤ Ks)
    (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) :
    y (K₀ + Ks) - y K₀ = ∫ K in K₀..K₀ + Ks, fK K ∧
      ∫ K in K₀..K₀ + Ks, fK K =
        capitalFlowNetGain fK K₀ Ks + capitalFlowForeignPayment fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  have hint : IntervalIntegrable fK volume K₀ (K₀ + Ks) :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hle])
  refine ⟨?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hle]) hint]
  · rw [capitalFlowNetGain, capitalFlowForeignPayment,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Feenstra, p. 376: subtracting the payment `B = r₁K*` to foreign capital, home national
income rises by exactly area `A`. -/
theorem capitalFlow_welfareGain {y fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 ≤ Ks)
    (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) :
    y (K₀ + Ks) - capitalFlowForeignPayment fK K₀ Ks - y K₀ = capitalFlowNetGain fK K₀ Ks := by
  obtain ⟨h1, h2⟩ := equation_11_1 hKs hderiv hanti
  linarith

/-- Feenstra, p. 376: with `f_K` decreasing (concave `f`), the net gain `A` is nonnegative. -/
theorem capitalFlow_netGain_nonneg {fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 ≤ Ks)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) : 0 ≤ capitalFlowNetGain fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  refine intervalIntegral.integral_nonneg hle fun K hK => ?_
  have := hanti hK ⟨hle, le_rfl⟩ hK.2
  linarith

/-- Feenstra, p. 376, "the inflow of foreign capital creates a welfare gain": with `f_KK < 0`
(`f_K` strictly decreasing) and a positive inflow `K* > 0`, the net gain `A` is strictly
positive. -/
theorem capitalFlow_netGain_pos {fK : ℝ → ℝ} {K₀ Ks : ℝ} (hKs : 0 < Ks)
    (hanti : StrictAntiOn fK (Icc K₀ (K₀ + Ks))) : 0 < capitalFlowNetGain fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  have hint : IntervalIntegrable fK volume K₀ (K₀ + Ks) :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hle]; exact hanti.antitoneOn)
  refine intervalIntegral_pos_of_pos_on (hint.sub intervalIntegrable_const) (fun K hK => ?_)
    (by linarith)
  have := hanti (Ioo_subset_Icc_self hK) ⟨hle, le_rfl⟩ hK.2
  linarith

/-- Feenstra, p. 376: the capital inflow depresses the rental, `r₁ ≤ r₀`, so area
`C = (r₀ − r₁)K₀` is nonnegative for `K₀ ≥ 0`. -/
theorem capitalFlow_rental_falls {fK : ℝ → ℝ} {K₀ Ks : ℝ} (hK₀ : 0 ≤ K₀) (hKs : 0 ≤ Ks)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks))) :
    fK (K₀ + Ks) ≤ fK K₀ ∧ 0 ≤ capitalFlowRedistribution fK K₀ Ks := by
  have hle : K₀ ≤ K₀ + Ks := by linarith
  have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  exact ⟨h, mul_nonneg (by linarith) hK₀⟩

/-- Feenstra, footnote 3, p. 376: with Euler's identities (linear homogeneity)
`y₀ = w₀L + r₀K₀` and `y₁ = w₁L + r₁(K₀ + K*)`, `r₀ = f_K(K₀)`, `r₁ = f_K(K₀ + K*)`, the wage
bill rises by `(w₁ − w₀)L = A + C`. -/
theorem footnote_11_3 {y fK : ℝ → ℝ} {K₀ Ks L w₀ w₁ : ℝ} (hKs : 0 ≤ Ks)
    (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks)))
    (heuler₀ : y K₀ = w₀ * L + fK K₀ * K₀)
    (heuler₁ : y (K₀ + Ks) = w₁ * L + fK (K₀ + Ks) * (K₀ + Ks)) :
    (w₁ - w₀) * L = capitalFlowNetGain fK K₀ Ks + capitalFlowRedistribution fK K₀ Ks := by
  have h := capitalFlow_welfareGain hKs hderiv hanti
  rw [capitalFlowForeignPayment] at h
  rw [capitalFlowRedistribution]
  linarith

/-- Feenstra, p. 376: "area A is the net welfare gain, and it accrues to labor": the wage bill
rises by at least `A` and home capital income `r K₀` falls by `C`. -/
theorem footnote_11_3_labour_gains {y fK : ℝ → ℝ} {K₀ Ks L w₀ w₁ : ℝ} (hK₀ : 0 ≤ K₀)
    (hKs : 0 ≤ Ks) (hderiv : ∀ K ∈ Icc K₀ (K₀ + Ks), HasDerivAt y (fK K) K)
    (hanti : AntitoneOn fK (Icc K₀ (K₀ + Ks)))
    (heuler₀ : y K₀ = w₀ * L + fK K₀ * K₀)
    (heuler₁ : y (K₀ + Ks) = w₁ * L + fK (K₀ + Ks) * (K₀ + Ks)) :
    capitalFlowNetGain fK K₀ Ks ≤ (w₁ - w₀) * L ∧
      fK (K₀ + Ks) * K₀ = fK K₀ * K₀ - capitalFlowRedistribution fK K₀ Ks := by
  rw [footnote_11_3 hKs hderiv hanti heuler₀ heuler₁]
  refine ⟨by linarith [(capitalFlow_rental_falls hK₀ hKs hanti).2], ?_⟩
  rw [capitalFlowRedistribution]
  ring

/-- The marginal product of capital of `f(1, K) = √K` is strictly decreasing on `[1, 4]`. -/
theorem capitalFlow_sqrt_strictAnti :
    StrictAntiOn (fun K : ℝ => 1 / (2 * Real.sqrt K)) (Icc 1 (1 + 3)) := by
  intro a ha b hb hab
  have ha0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith [ha.1])
  have hlt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (by linarith [ha.1]) hab
  simp only
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Non-vacuity of (11.1) and footnote 3: `f(L, K) = √(LK)` with `L = 1`, `K₀ = 1`, `K* = 3`.
Output rises from `1` to `2`; the rental falls from `1/2` to `1/4`, so `B = 3/4`, the net gain is
`A = 1/4 > 0`, `C = 1/4`, and the wage `w = √K/2` rises from `1/2` to `1`, by `A + C`. -/
theorem capitalFlow_instance :
    (Real.sqrt (1 + 3) - Real.sqrt 1 =
        capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 +
          capitalFlowForeignPayment (fun K => 1 / (2 * Real.sqrt K)) 1 3) ∧
      capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 ∧
      0 < capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 ∧
      capitalFlowRedistribution (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 ∧
      ((1 : ℝ) - 1 / 2) * 1 =
        capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 +
          capitalFlowRedistribution (fun K => 1 / (2 * Real.sqrt K)) 1 3 := by
  have h4 : Real.sqrt (1 + 3) = 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hderiv : ∀ K ∈ Icc (1 : ℝ) (1 + 3),
      HasDerivAt Real.sqrt ((fun K => 1 / (2 * Real.sqrt K)) K) K :=
    fun K hK => Real.hasDerivAt_sqrt (by linarith [hK.1])
  have hanti := capitalFlow_sqrt_strictAnti
  obtain ⟨h1, h2⟩ := equation_11_1 (by norm_num) hderiv hanti.antitoneOn
  have hB : capitalFlowForeignPayment (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 3 / 4 := by
    simp only [capitalFlowForeignPayment, h4]; norm_num
  have hC : capitalFlowRedistribution (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 := by
    simp only [capitalFlowRedistribution, h4, Real.sqrt_one]; norm_num
  have hA : capitalFlowNetGain (fun K => 1 / (2 * Real.sqrt K)) 1 3 = 1 / 4 := by
    rw [h4, Real.sqrt_one] at h1
    linarith
  refine ⟨by rw [h1, h2], hA, by rw [hA]; norm_num, hC, by rw [hA, hC]; norm_num⟩

end Feenstra.Multinationals
