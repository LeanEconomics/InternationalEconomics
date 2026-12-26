/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.SmallCountry

/-!
# Perfect competition, large country (Feenstra, Ch. 7, pp. 218–220)

The world price `p*(t)` now moves with the tariff along a differentiable path, `p = p* + t`, and
domestic supply, demand and imports `m = M(p) = d(p) - S(p)` are as in the small country.
`largeCountryWelfare` is (7.2) in this setting.

* `equation_7_8`: `dW/dt = t (dm/dp)(dp/dt) - m dp*/dt` (exact derivative).
* `largeCountry_foreignPrice_deriv`: with market clearing `M(p* + t) = X(p*)` (foreign export
  supply `X`), `dp*/dt = M'/(X' - M')`, and `dm/dt = dx/dt`; `largeCountry_foreignPrice_falls`:
  with `M' < 0 < X'`, `dp*/dt < 0` and `0 < dp/dt < 1` (Figure 7.2).
* `equation_7_9`: `dW/dt = -m dp*/dt > 0` at `t = 0`; `tariff_small_gain_of_deriv_pos` and
  `largeCountry_small_tariff_gain`: a small tariff raises welfare.
* `equation_7_10`, `equation_7_11` (`t*/p* = 1/ε*ₓ`, the inverse foreign export-supply elasticity),
  `equation_7_12` (the optimal tariff from the import-demand elasticity and pass-through), and
  `largeCountry_optimalTariff_pos`; `largeCountry_passThrough_lt_one_iff`
  (`dp/dt < 1 ⇔ dp*/dt < 0`).
* `figure_7_2_areas`: `-(a + b + c + d) + a + (c + e) = e - (b + d)`.
* `largeCountry_example`: an explicit economy (`d = 10 - p`, `S(p) = p`, `X(p*) = p*`) satisfying
  every hypothesis, where a small tariff raises welfare.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, welfare (7.2), p. 214, for a large country under perfect competition (p. 218): the
domestic price is `p*(t) + t`, supply `S(p)` and imports `d(p) - S(p)`. -/
def largeCountryWelfare (V C d S pstar : ℝ → ℝ) (L t : ℝ) : ℝ :=
  tariffWelfare V C (fun s => pstar s + s) (fun s => d (pstar s + s) - S (pstar s + s))
    (fun s => S (pstar s + s)) L t

/-- Feenstra, (7.8), p. 218: for a large country under perfect competition,
`dW/dt = t (dm/dp)(dp/dt) - m dp*/dt`, with `dp/dt = dp*/dt + 1`. -/
theorem equation_7_8 {V C d S d' S' dC pstar : ℝ → ℝ} {L t q : ℝ}
    (hV : ∀ r, HasDerivAt V (-d r) r) (hd : ∀ r, HasDerivAt d (d' r) r)
    (hS : ∀ r, HasDerivAt S (S' r) r) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ r, dC (S r) = r) (hps : HasDerivAt pstar q t) :
    HasDerivAt (largeCountryWelfare V C d S pstar L)
      (t * (d' (pstar t + t) - S' (pstar t + t)) * (q + 1) -
        (d (pstar t + t) - S (pstar t + t)) * q) t := by
  have hp : HasDerivAt (fun s => pstar s + s) (q + 1) t := hps.fun_add (hasDerivAt_id' t)
  have hy : HasDerivAt (fun s => S (pstar s + s)) (S' (pstar t + t) * (q + 1)) t :=
    (hS _).comp t hp
  have hm : HasDerivAt (fun s => d (pstar s + s) - S (pstar s + s))
      (d' (pstar t + t) * (q + 1) - S' (pstar t + t) * (q + 1)) t :=
    ((hd _).comp t hp).fun_sub hy
  have hV' : HasDerivAt V
      (-((d (pstar t + t) - S (pstar t + t)) + S (pstar t + t))) (pstar t + t) := by
    simpa using hV (pstar t + t)
  have h := equation_7_3_tariff (L := L) (C := C) hV' hps hm hy (hC _)
  rw [hfoc] at h
  unfold largeCountryWelfare
  convert h using 1
  ring

/-- Feenstra, p. 218 and Figure 7.2: differentiating market clearing `M(p* + t) = X(p*)` (home
imports equal foreign exports) along a differentiable path of `p*` gives
`(dm/dp)(dp/dt) = dx/dt` and `dp*/dt = M'/(X' - M')`. -/
theorem largeCountry_foreignPrice_deriv {M X pstar : ℝ → ℝ} {t M' X' q : ℝ}
    (hclear : ∀ᶠ s in 𝓝 t, M (pstar s + s) = X (pstar s))
    (hM : HasDerivAt M M' (pstar t + t)) (hX : HasDerivAt X X' (pstar t))
    (hps : HasDerivAt pstar q t) (hne : X' - M' ≠ 0) :
    M' * (q + 1) = X' * q ∧ q = M' / (X' - M') := by
  have h1 : HasDerivAt (fun s => M (pstar s + s)) (M' * (q + 1)) t :=
    hM.comp (h := fun s => pstar s + s) t (hps.fun_add (hasDerivAt_id' t))
  have h2 : HasDerivAt (fun s => M (pstar s + s)) (X' * q) t :=
    (hX.comp t hps).congr_of_eventuallyEq hclear
  have h := h1.unique h2
  refine ⟨h, ?_⟩
  field_simp
  linarith

/-- Feenstra, p. 218 and Figure 7.2: with downward-sloping import demand `M' < 0` and
upward-sloping foreign export supply `X' > 0`, the tariff lowers the world price,
`dp*/dt < 0`, and raises the domestic price by less than the tariff, `0 < dp/dt < 1`. -/
theorem largeCountry_foreignPrice_falls {M' X' q : ℝ} (hM : M' < 0) (hX : 0 < X')
    (hq : q = M' / (X' - M')) : q < 0 ∧ 0 < q + 1 ∧ q + 1 < 1 := by
  have hD : 0 < X' - M' := by linarith
  have hq1 : q + 1 = X' / (X' - M') := by rw [hq]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]; exact div_neg_of_neg_of_pos hM hD
  · rw [hq1]; exact div_pos hX hD
  · rw [hq1, div_lt_one hD]; linarith

/-- Feenstra, (7.9), p. 219: at free trade the derivative (7.8) is `-m dp*/dt`, positive when the
tariff lowers the world price. -/
theorem equation_7_9 (k q m : ℝ) (hm : 0 < m) (hq : q < 0) :
    (0 : ℝ) * k * (q + 1) - m * q = -m * q ∧ 0 < -m * q := by
  refine ⟨by ring, ?_⟩
  nlinarith

/-- If welfare has a positive derivative at `t = 0`, then every sufficiently small positive tariff
raises welfare. -/
theorem tariff_small_gain_of_deriv_pos {W : ℝ → ℝ} {w : ℝ} (hW : HasDerivAt W w 0)
    (hw : 0 < w) : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, W 0 < W t := by
  have hev := hW.tendsto_slope_zero_right.eventually_const_lt hw
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u, hu, fun t ht => ?_⟩
  have h : 0 < t⁻¹ • (W (0 + t) - W 0) := hsub ht
  simp only [zero_add, smul_eq_mul] at h
  by_contra hcon
  have hcon := not_lt.1 hcon
  have : t⁻¹ * (W t - W 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (by linarith)
  linarith

/-- Feenstra, (7.9), p. 219: for a large country, if the tariff lowers the world price
(`dp*/dt < 0`) and imports are positive at free trade, a small tariff raises welfare. -/
theorem largeCountry_small_tariff_gain {V C d S d' S' dC pstar : ℝ → ℝ} {L q : ℝ}
    (hV : ∀ r, HasDerivAt V (-d r) r) (hd : ∀ r, HasDerivAt d (d' r) r)
    (hS : ∀ r, HasDerivAt S (S' r) r) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ r, dC (S r) = r) (hps : HasDerivAt pstar q 0) (hq : q < 0)
    (hm : 0 < d (pstar 0 + 0) - S (pstar 0 + 0)) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      largeCountryWelfare V C d S pstar L 0 < largeCountryWelfare V C d S pstar L t := by
  have h := equation_7_8 (L := L) hV hd hS hC hfoc hps
  refine tariff_small_gain_of_deriv_pos h ?_
  rw [(equation_7_9 _ q _ hm hq).1]
  exact (equation_7_9 (d' (pstar 0 + 0) - S' (pstar 0 + 0)) q _ hm hq).2

/-- Feenstra, (7.10), p. 219: at an optimal tariff `t*` the derivative (7.8) vanishes, so
`t*/p* = (dp*/dt · m/p*) / ((dm/dp)(dp/dt))`. -/
theorem equation_7_10 {t pstar k p' q m : ℝ} (hfoc : t * k * p' - m * q = 0) (hps : pstar ≠ 0)
    (hkp : k * p' ≠ 0) : t / pstar = (q * m / pstar) / (k * p') := by
  obtain ⟨hk, hp'⟩ := mul_ne_zero_iff.1 hkp
  field_simp
  linarith

/-- Feenstra, (7.11), p. 220: with `m = x` and `(dm/dp)(dp/dt) = dx/dt = (dx/dp*)(dp*/dt)`, the
optimal tariff is the inverse of the foreign export-supply elasticity,
`t*/p* = (dp*/dt · x/p*)/(dx/dt) = 1/((dx/dp*)(p*/x))`. -/
theorem equation_7_11 {t pstar k p' q x X' : ℝ} (hfoc : t * k * p' - x * q = 0)
    (hdx : k * p' = X' * q) (hps : pstar ≠ 0) (hX : X' ≠ 0) (hq : q ≠ 0) (hx : x ≠ 0) :
    t / pstar = (q * x / pstar) / (X' * q) ∧ t / pstar = 1 / (X' * (pstar / x)) := by
  have hkp : k * p' ≠ 0 := by rw [hdx]; exact mul_ne_zero hX hq
  have h1 := equation_7_10 hfoc hps hkp
  rw [hdx] at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp

/-- Feenstra, (7.12), p. 220: the optimal tariff equals the inverse import-demand elasticity times
the ratio of foreign to domestic price changes,
`t*/p = ((dm/dp)(p/m))⁻¹ (dp*/dt)/(dp/dt)`. -/
theorem equation_7_12 {t p k p' q m : ℝ} (hfoc : t * k * p' - m * q = 0) (hp : p ≠ 0)
    (hk : k ≠ 0) (hp' : p' ≠ 0) : t / p = (k * (p / m))⁻¹ * (q / p') := by
  field_simp
  linarith

/-- Feenstra, p. 220 (below (7.12)): with a negative import-demand elasticity and `dp/dt > 0`,
the optimal tariff (7.12) is positive when `dp*/dt < 0`. -/
theorem largeCountry_optimalTariff_pos {p k p' q m : ℝ} (hp : 0 < p) (hm : 0 < m) (hk : k < 0)
    (hp' : 0 < p') (hq : q < 0) : 0 < (k * (p / m))⁻¹ * (q / p') := by
  have h1 : k * (p / m) < 0 := mul_neg_of_neg_of_pos hk (div_pos hp hm)
  exact mul_pos_of_neg_of_neg (inv_lt_zero.2 h1) (div_neg_of_neg_of_pos hq hp')

/-- Feenstra, p. 220 (and p. 221): with `p = p* + t`, pass-through below one, `dp/dt < 1`, is the
same as a terms-of-trade gain, `dp*/dt < 0`. -/
theorem largeCountry_passThrough_lt_one_iff {p' q : ℝ} (h : p' = q + 1) : p' < 1 ↔ q < 0 := by
  rw [h]
  constructor <;> intro h <;> linarith

/-- Feenstra, Figure 7.2, p. 219: consumer surplus loss `-(a + b + c + d)`, producer surplus
gain `a` and tariff revenue `c + e` sum to the terms-of-trade gain `e` less the deadweight loss
`b + d`. -/
theorem figure_7_2_areas (a b c d e : ℝ) : -(a + b + c + d) + a + (c + e) = e - (b + d) := by
  ring

/-- Feenstra, pp. 218–219, an instance: demand `d(p) = 10 - p` (consumer surplus
`V(p) = p²/2 - 10p`), costs `C(y) = y²/2` (supply `S(p) = p`), foreign export supply
`X(p*) = p*`. Market clearing `10 - 2(p* + t) = p*` gives `p*(t) = (10 - 2t)/3`, so
`dp*/dt = -2/3`, and a small tariff raises welfare. -/
theorem largeCountry_example (L : ℝ) :
    (∀ s : ℝ, (10 - 2 * ((10 - 2 * s) / 3 + s)) = (10 - 2 * s) / 3) ∧
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      largeCountryWelfare (fun r => r ^ 2 / 2 - 10 * r) (fun y => y ^ 2 / 2) (fun r => 10 - r)
          (fun r => r) (fun s => (10 - 2 * s) / 3) L 0 <
        largeCountryWelfare (fun r => r ^ 2 / 2 - 10 * r) (fun y => y ^ 2 / 2) (fun r => 10 - r)
          (fun r => r) (fun s => (10 - 2 * s) / 3) L t := by
  refine ⟨fun s => by ring, ?_⟩
  have hps : HasDerivAt (fun s : ℝ => (10 - 2 * s) / 3) (-2 / 3) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 10).div_const 3
    convert this using 1
    ring
  refine largeCountry_small_tariff_gain (d' := fun _ => -1) (S' := fun _ => 1)
    (dC := fun y => y) (fun r => ?_) (fun r => ?_) (fun r => hasDerivAt_id' r) (fun y => ?_)
    (fun _ => rfl) hps (by norm_num) (by norm_num)
  · have := ((hasDerivAt_pow 2 r).div_const 2).fun_sub ((hasDerivAt_id' r).const_mul 10)
    convert this using 1
    push_cast
    ring
  · simpa using (hasDerivAt_id' r).const_sub 10
  · have := (hasDerivAt_pow 2 y).div_const 2
    convert this using 1
    push_cast
    ring

end Feenstra.TariffsDumping
