/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.BorderEffects
import FeenstraGravityIncreasingReturns.Dispersion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Estimating the gravity equation with price index data

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 153–155, (5.26′)–(5.27′).

* (5.26′): with fixed firm output `ȳ` (5.12), GDP is `Yⁱ = Nⁱpⁱȳ`; substituting
  `Nⁱ = Yⁱ/(pⁱȳ)` and iceberg prices `pⁱʲ = Tⁱʲpⁱ` into (5.26) gives
  `Xⁱʲ = (YⁱYʲ/(pⁱȳ))(pⁱʲ/Pʲ)^{1−σ} = (YⁱYʲ/((pⁱ)^σ ȳ))(Tⁱʲ/Pʲ)^{1−σ}`
  (`priceIndex_rpow_split`, `equation_5_26_prime`, and `equation_5_26_prime_demand` for the
  CES demand system of `BorderEffects`).
* (5.27): its log form and first differences between two periods with the same `ȳ`
  (`priceIndex_log_form`, `equation_5_27`).
* (5.27′): `YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ` with `sⁱ = Yⁱ/(Yⁱ + Yʲ)`, so
  `Δln(YⁱYʲ) = 2Δln(Yⁱ + Yʲ) + Δln(sⁱsʲ)` (`priceIndex_product_decomp`, `equation_5_27_prime`).
* p. 154: `sⁱ + sʲ = 1` gives `sⁱsʲ = [1 − (sⁱ)² − (sʲ)²]/2`, half of Helpman's dispersion
  index (5.17) of the pair (`priceIndex_shares_identity`, `priceIndex_shares_dispersion`).

The Baier–Bergstrand regression (5.28) and its decomposition of OECD trade growth are empirical.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset

/-- `(Tp/P)^{1−σ} = p^{1−σ}(T/P)^{1−σ}` and `p^{1−σ}/p = p^{−σ}`, the two rpow steps
behind (5.26′). -/
theorem priceIndex_rpow_split {T p P σ : ℝ} (hT : 0 < T) (hp : 0 < p) (hP : 0 < P) :
    (T * p / P) ^ (1 - σ) = p ^ (1 - σ) * (T / P) ^ (1 - σ) ∧
      p ^ (1 - σ) / p = 1 / p ^ σ := by
  refine ⟨?_, ?_⟩
  · rw [show T * p / P = p * (T / P) by ring, mul_rpow hp.le (div_pos hT hP).le]
  · rw [rpow_sub hp, rpow_one]
    field_simp

/-- Feenstra, (5.26′), p. 154: if `Nⁱ = Yⁱ/(pⁱȳ)` (GDP `Yⁱ = Nⁱpⁱȳ` with fixed firm output
`ȳ`) and `pⁱʲ = Tⁱʲpⁱ`, then `Xⁱʲ = NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}` equals
`(YⁱYʲ/(pⁱȳ))(pⁱʲ/Pʲ)^{1−σ}` and `(YⁱYʲ/((pⁱ)^σȳ))(Tⁱʲ/Pʲ)^{1−σ}`. (The text's
"GDP in country i is Yʲ = Nⁱpⁱȳ" is a misprint for `Yⁱ`.) -/
theorem equation_5_26_prime {Ni Yi Yj pi ybar T Pj σ : ℝ} (hp : 0 < pi) (hy : 0 < ybar)
    (hT : 0 < T) (hP : 0 < Pj) (hN : Ni = Yi / (pi * ybar)) :
    Ni * Yj * (T * pi / Pj) ^ (1 - σ) = Yi * Yj / (pi * ybar) * (T * pi / Pj) ^ (1 - σ) ∧
      Ni * Yj * (T * pi / Pj) ^ (1 - σ) = Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ) := by
  obtain ⟨h1, h2⟩ := priceIndex_rpow_split (σ := σ) hT hp hP
  have hps : 0 < pi ^ σ := rpow_pos_of_pos hp σ
  refine ⟨by rw [hN]; ring, ?_⟩
  rw [hN, h1]
  have e : Yi / (pi * ybar) * Yj * (pi ^ (1 - σ) * (T / Pj) ^ (1 - σ)) =
      Yi * Yj / ybar * (pi ^ (1 - σ) / pi) * (T / Pj) ^ (1 - σ) := by
    field_simp
  rw [e, h2]
  field_simp

/-- Feenstra, (5.26′), p. 154, for the CES demand system (5.24)–(5.25) of `BorderEffects`:
with `Nⁱ = Yⁱ/(pⁱȳ)` and c.i.f. prices `Tⁱʲpⁱ` in country `j`, the exports `Nⁱpⁱʲcⁱʲ` equal
`(YⁱYʲ/((pⁱ)^σȳ))(Tⁱʲ/Pʲ)^{1−σ}`. -/
theorem equation_5_26_prime_demand {ι : Type*} [Fintype ι] [Nonempty ι] {N p T Ysrc : ι → ℝ}
    {σ Yj ybar : ℝ} (hY : ∀ i, 0 < Ysrc i) (hp : ∀ i, 0 < p i) (hT : ∀ i, 0 < T i)
    (hy : 0 < ybar) (hN : ∀ i, N i = Ysrc i / (p i * ybar)) (i : ι) :
    N i * (T i * p i) * borderDemand N (fun k => T k * p k) σ Yj i =
      Ysrc i * Yj / (p i ^ σ * ybar) *
        (T i / borderPriceIndex N (fun k => T k * p k) σ) ^ (1 - σ) := by
  have hNpos : ∀ k, 0 < N k := fun k => by rw [hN k]; exact div_pos (hY k) (mul_pos (hp k) hy)
  have hcif : ∀ k, 0 < T k * p k := fun k => mul_pos (hT k) (hp k)
  rw [equation_5_26 Yj hNpos hcif i]
  exact (equation_5_26_prime (hp i) hy (hT i) (borderPriceIndex_pos hNpos hcif) (hN i)).2

/-- The log form of (5.26′): for positive data,
`ln Xⁱʲ = ln(YⁱYʲ) + (1−σ)ln Tⁱʲ − σ ln pⁱ + (σ−1)ln Pʲ − ln ȳ`. -/
theorem priceIndex_log_form {Yi Yj pi ybar T Pj σ : ℝ} (hYi : 0 < Yi) (hYj : 0 < Yj)
    (hp : 0 < pi) (hy : 0 < ybar) (hT : 0 < T) (hP : 0 < Pj) :
    log (Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ)) =
      log (Yi * Yj) + (1 - σ) * log T - σ * log pi + (σ - 1) * log Pj - log ybar := by
  have hps : 0 < pi ^ σ := rpow_pos_of_pos hp σ
  rw [log_mul (by positivity) (rpow_pos_of_pos (div_pos hT hP) _).ne',
    log_div (by positivity) (by positivity), log_mul hps.ne' hy.ne', log_rpow hp,
    log_rpow (div_pos hT hP), log_div hT.ne' hP.ne']
  ring

/-- Feenstra, (5.27), p. 154: taking logs and first differences of (5.26′) between two periods
(unprimed and primed) with the same firm output `ȳ`,
`Δln Xⁱʲ = Δln(YⁱYʲ) + (1−σ)Δln Tⁱʲ − σΔln pⁱ + (σ−1)Δln Pʲ`. -/
theorem equation_5_27 {Yi Yj pi T Pj Yi' Yj' pi' T' Pj' ybar σ : ℝ} (hYi : 0 < Yi)
    (hYj : 0 < Yj) (hp : 0 < pi) (hT : 0 < T) (hP : 0 < Pj) (hYi' : 0 < Yi') (hYj' : 0 < Yj')
    (hp' : 0 < pi') (hT' : 0 < T') (hP' : 0 < Pj') (hy : 0 < ybar) :
    log (Yi' * Yj' / (pi' ^ σ * ybar) * (T' / Pj') ^ (1 - σ)) -
        log (Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ)) =
      (log (Yi' * Yj') - log (Yi * Yj)) + (1 - σ) * (log T' - log T) -
        σ * (log pi' - log pi) + (σ - 1) * (log Pj' - log Pj) := by
  rw [priceIndex_log_form hYi' hYj' hp' hy hT' hP', priceIndex_log_form hYi hYj hp hy hT hP]
  ring

/-- Feenstra, p. 154: `YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ` with `sⁱ = Yⁱ/(Yⁱ + Yʲ)`, `sʲ = Yʲ/(Yⁱ + Yʲ)`,
and so `ln(YⁱYʲ) = 2 ln(Yⁱ + Yʲ) + ln(sⁱsʲ)`. -/
theorem priceIndex_product_decomp {Yi Yj : ℝ} (hi : 0 < Yi) (hj : 0 < Yj) :
    Yi * Yj = (Yi + Yj) ^ 2 * (Yi / (Yi + Yj) * (Yj / (Yi + Yj))) ∧
      log (Yi * Yj) = 2 * log (Yi + Yj) + log (Yi / (Yi + Yj) * (Yj / (Yi + Yj))) := by
  have hA : 0 < Yi + Yj := by linarith
  have e : Yi * Yj = (Yi + Yj) ^ 2 * (Yi / (Yi + Yj) * (Yj / (Yi + Yj))) := by
    field_simp
  refine ⟨e, ?_⟩
  conv_lhs => rw [e]
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  ring

/-- Feenstra, (5.27′), p. 154: (5.27) with `Δln(YⁱYʲ)` replaced by
`2Δln(Yⁱ + Yʲ) + Δln(sⁱsʲ)`. -/
theorem equation_5_27_prime {Yi Yj pi T Pj Yi' Yj' pi' T' Pj' ybar σ : ℝ} (hYi : 0 < Yi)
    (hYj : 0 < Yj) (hp : 0 < pi) (hT : 0 < T) (hP : 0 < Pj) (hYi' : 0 < Yi') (hYj' : 0 < Yj')
    (hp' : 0 < pi') (hT' : 0 < T') (hP' : 0 < Pj') (hy : 0 < ybar) :
    log (Yi' * Yj' / (pi' ^ σ * ybar) * (T' / Pj') ^ (1 - σ)) -
        log (Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ)) =
      2 * (log (Yi' + Yj') - log (Yi + Yj)) +
        (log (Yi' / (Yi' + Yj') * (Yj' / (Yi' + Yj'))) -
          log (Yi / (Yi + Yj) * (Yj / (Yi + Yj)))) +
        (1 - σ) * (log T' - log T) - σ * (log pi' - log pi) +
        (σ - 1) * (log Pj' - log Pj) := by
  rw [equation_5_27 hYi hYj hp hT hP hYi' hYj' hp' hT' hP' hy,
    (priceIndex_product_decomp hYi' hYj').2, (priceIndex_product_decomp hYi hYj).2]
  ring

/-- Feenstra, p. 154: if `sⁱ + sʲ = 1`, squaring gives `sⁱsʲ = [1 − (sⁱ)² − (sʲ)²]/2`. -/
theorem priceIndex_shares_identity {si sj : ℝ} (h : si + sj = 1) :
    si * sj = (1 - si ^ 2 - sj ^ 2) / 2 := by
  have : sj = 1 - si := by linarith
  subst this
  ring

/-- Feenstra, p. 154: for two countries with shares summing to one, `sⁱsʲ` is half of Helpman's
size dispersion index (5.17) of the pair, `1 − Σₖ (sᵏ)²`. -/
theorem priceIndex_shares_dispersion (s : Fin 2 → ℝ) (h : s 0 + s 1 = 1) :
    s 0 * s 1 = helpmanDispersion s / 2 := by
  rw [helpmanDispersion, Fin.sum_univ_two, priceIndex_shares_identity h]
  ring

end Feenstra.GravityIncreasingReturns
