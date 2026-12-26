/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.SocialWelfare

/-!
# Perfect competition, small country (Feenstra, Ch. 7, pp. 215–218)

The world price `p*` is fixed, the domestic price is `p = p* + t`, domestic supply `y = S(p)`
satisfies price = marginal cost `C'(S(p)) = p`, imports are `m = M(p) = d(p) - S(p)` and
`V'(p) = -d(p)` (the envelope result (7.1)). `smallCountryWelfare` is (7.2) in this setting.

* `equation_7_4`: `dW/dt = t M'(p* + t)` (exact derivative); `equation_7_4_prime`: `dW/dt = 0` at
  `t = 0`.
* `smallCountry_supply_deriv`: from `C'(S(p)) = p`, `S'(p) = 1/C''`, so
  `dm/dp = d'(p) - 1/C''` (`smallCountry_dm_dp`), negative when `d' < 0 < C''`
  (`smallCountry_dm_dp_neg`).
* `equation_7_5`: `d²W/dt²` at `t = 0` equals `dm/dp < 0` (`HasDerivAt` of `deriv W`), assuming
  only that `dm/dp` is continuous at `p*`.
* `smallCountry_unique_critical`, `smallCountry_globalMax`: with `dm/dp < 0` at every price, `t = 0`
  is the only critical point and a strict global maximum: the optimal tariff is zero.
  `smallCountry_globalMax_of_local_slope_false`: the sign of `dm/dp` at `t = 0` alone is not
  enough.
* `equation_7_6`: the second-order Taylor approximation (7.6)–(7.7) with an explicit `o(t²)`
  remainder; `equation_7_7`: for linear import demand it is exact,
  `W(t) - W(0) = ½ t² dm/dp = ½ Δp Δm < 0`; `equation_7_7_prime` and `equation_7_7_prime_example`
  (10% tariff, elasticity 2 ⇒ 1% of import spending).
* `figure_7_1_areas`: `-(a + b + c + d) + a + c = -(b + d)`.
* `smallCountry_example`: an explicit economy satisfying every hypothesis.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- A shift of the argument: if `f` has derivative `f'` at `a + x`, then `s ↦ f(a + s)` has
derivative `f'` at `x`. -/
theorem smallCountry_hasDerivAt_shift {f : ℝ → ℝ} {f' a x : ℝ} (h : HasDerivAt f f' (a + x)) :
    HasDerivAt (fun s => f (a + s)) f' x := by
  have h2 := h.comp x ((hasDerivAt_id' x).const_add a)
  rw [mul_one] at h2
  exact h2

/-- Feenstra, welfare (7.2), p. 214, for a small country under perfect competition (p. 215): the
domestic price is `p* + t`, supply `S(p* + t)` and imports `d(p* + t) - S(p* + t)`. -/
def smallCountryWelfare (V C d S : ℝ → ℝ) (L pstar t : ℝ) : ℝ :=
  tariffWelfare V C (fun s => pstar + s) (fun s => d (pstar + s) - S (pstar + s))
    (fun s => S (pstar + s)) L t

/-- Feenstra, (7.4), p. 216: for a small country under perfect competition,
`dW/dt = t (dm/dp)` with `dm/dp = d'(p) - S'(p)` at `p = p* + t`. -/
theorem equation_7_4 {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ} (hV : ∀ q, HasDerivAt V (-d q) q)
    (hd : ∀ q, HasDerivAt d (d' q) q) (hS : ∀ q, HasDerivAt S (S' q) q)
    (hC : ∀ y, HasDerivAt C (dC y) y) (hfoc : ∀ q, dC (S q) = q) (t : ℝ) :
    HasDerivAt (smallCountryWelfare V C d S L pstar)
      (t * (d' (pstar + t) - S' (pstar + t))) t := by
  have hm : HasDerivAt (fun s => d (pstar + s) - S (pstar + s))
      (d' (pstar + t) - S' (pstar + t)) t :=
    (smallCountry_hasDerivAt_shift (hd _)).fun_sub (smallCountry_hasDerivAt_shift (hS _))
  have hV' : HasDerivAt V
      (-((d (pstar + t) - S (pstar + t)) + S (pstar + t))) ((fun _ => pstar) t + t) := by
    simpa using hV (pstar + t)
  have h := equation_7_3_tariff (L := L) (C := C) hV' (hasDerivAt_const t pstar) hm
    (smallCountry_hasDerivAt_shift (hS _)) (hC _)
  rw [hfoc] at h
  unfold smallCountryWelfare
  convert h using 1
  ring

/-- Feenstra, (7.4′), p. 216: social welfare has a critical point at free trade. -/
theorem equation_7_4_prime {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) :
    HasDerivAt (smallCountryWelfare V C d S L pstar) 0 0 := by
  simpa using equation_7_4 (L := L) (pstar := pstar) hV hd hS hC hfoc 0

/-- Feenstra, p. 216 (below (7.5)): differentiating price = marginal cost, `C'(S(p)) = p`, gives
`S'(p) = 1/C''(S(p))`. -/
theorem smallCountry_supply_deriv {S dC : ℝ → ℝ} {q s' c'' : ℝ} (hS : HasDerivAt S s' q)
    (hdC : HasDerivAt dC c'' (S q)) (hfoc : ∀ᶠ r in 𝓝 q, dC (S r) = r) (hc : c'' ≠ 0) :
    s' = 1 / c'' := by
  have h1 : HasDerivAt (dC ∘ S) (c'' * s') q := hdC.comp q hS
  have h2 : HasDerivAt (dC ∘ S) 1 q := (hasDerivAt_id' q).congr_of_eventuallyEq hfoc
  have h := h1.unique h2
  field_simp
  linarith

/-- Feenstra, p. 216 (below (7.5)): `dm/dp = d'(p) - 1/C''`. -/
theorem smallCountry_dm_dp {d S dC : ℝ → ℝ} {q d' s' c'' : ℝ} (hS : HasDerivAt S s' q)
    (hdC : HasDerivAt dC c'' (S q)) (hfoc : ∀ᶠ r in 𝓝 q, dC (S r) = r) (hc : c'' ≠ 0)
    (hd : HasDerivAt d d' q) :
    HasDerivAt (fun r => d r - S r) (d' - 1 / c'') q := by
  rw [← smallCountry_supply_deriv hS hdC hfoc hc]
  exact hd.fun_sub hS

/-- Feenstra, p. 216 (below (7.5)): `dm/dp = d' - 1/C'' < 0` when `d' < 0` (concave utility) and
`C'' > 0` (the second-order condition). -/
theorem smallCountry_dm_dp_neg {d' c'' : ℝ} (hd : d' < 0) (hc : 0 < c'') : d' - 1 / c'' < 0 := by
  have : 0 < 1 / c'' := by positivity
  linarith

/-- If `g` is continuous at `0`, then `t ↦ t g(t)` has derivative `g(0)` at `0`. -/
theorem smallCountry_hasDerivAt_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]

/-- Feenstra, (7.5), p. 216: the second derivative of welfare at `t = 0` is `dm/dp` at `p*`
(assuming `dm/dp = d' - S'` is continuous at `p*`); it is negative by
`smallCountry_dm_dp_neg`. -/
theorem equation_7_5 {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) (hcont : ContinuousAt (fun q => d' q - S' q) pstar) :
    HasDerivAt (deriv (smallCountryWelfare V C d S L pstar)) (d' pstar - S' pstar) 0 := by
  have hderiv : deriv (smallCountryWelfare V C d S L pstar) =
      fun t => t * (d' (pstar + t) - S' (pstar + t)) :=
    funext fun t => (equation_7_4 (L := L) hV hd hS hC hfoc t).deriv
  rw [hderiv]
  have hg : ContinuousAt (fun t => d' (pstar + t) - S' (pstar + t)) 0 := by
    have hadd : ContinuousAt (fun t : ℝ => pstar + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    exact ContinuousAt.comp (g := fun q => d' q - S' q) (by simpa using hcont) hadd
  simpa using smallCountry_hasDerivAt_mul_zero hg

/-- Feenstra, p. 216: with `dm/dp < 0` at every price, `t = 0` is the only tariff at which (7.4)
vanishes. -/
theorem smallCountry_unique_critical {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) (hneg : ∀ q, d' q - S' q < 0) (t : ℝ) :
    deriv (smallCountryWelfare V C d S L pstar) t = 0 ↔ t = 0 := by
  rw [(equation_7_4 (L := L) (pstar := pstar) hV hd hS hC hfoc t).deriv]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (hneg _).ne
  · intro h
    rw [h, zero_mul]

/-- A function whose derivative is `t g(t)` with `g < 0` everywhere has a strict global maximum
at `0`. -/
theorem smallCountry_globalMax_of_deriv {W g : ℝ → ℝ} (hW : ∀ t, HasDerivAt W (t * g t) t)
    (hg : ∀ t, g t < 0) (t : ℝ) (ht : t ≠ 0) : W t < W 0 := by
  have hcont : Continuous W := continuous_iff_continuousAt.2 fun s => (hW s).continuousAt
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hmono : StrictMonoOn W (Iic 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0) hcont.continuousOn
        (fun s _ => (hW s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Iic] at hs
      exact mul_pos_of_neg_of_neg hs (hg s)
    exact hmono (mem_Iic.2 hlt.le) (mem_Iic.2 le_rfl) hlt
  · have hanti : StrictAntiOn W (Ici 0) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hcont.continuousOn
        (fun s _ => (hW s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      exact mul_neg_of_pos_of_neg hs (hg s)
    exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hgt.le) hgt

/-- Feenstra, p. 216: the optimal tariff for a small country is zero: with `dm/dp < 0` at every
price, free trade is a strict global maximum of welfare. -/
theorem smallCountry_globalMax {V C d S d' S' dC : ℝ → ℝ} {L pstar : ℝ}
    (hV : ∀ q, HasDerivAt V (-d q) q) (hd : ∀ q, HasDerivAt d (d' q) q)
    (hS : ∀ q, HasDerivAt S (S' q) q) (hC : ∀ y, HasDerivAt C (dC y) y)
    (hfoc : ∀ q, dC (S q) = q) (hneg : ∀ q, d' q - S' q < 0) (t : ℝ) (ht : t ≠ 0) :
    smallCountryWelfare V C d S L pstar t < smallCountryWelfare V C d S L pstar 0 :=
  smallCountry_globalMax_of_deriv (g := fun s => d' (pstar + s) - S' (pstar + s))
    (equation_7_4 (L := L) hV hd hS hC hfoc) (fun _ => hneg _) t ht

/-- Feenstra, p. 216: the global-maximum argument needs `dm/dp < 0` at every tariff, not only at
`t = 0`: here `dW/dt = t g(t)` with `g(0) = -1 < 0`, yet `W(2) > W(0)`. -/
theorem smallCountry_globalMax_of_local_slope_false :
    ¬ ∀ W g : ℝ → ℝ, (∀ t, HasDerivAt W (t * g t) t) → g 0 < 0 → ∀ t, t ≠ 0 → W t < W 0 := by
  intro h
  have hW : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 4 / 4 - s ^ 2 / 2) (t * (t ^ 2 - 1)) t := by
    intro t
    have := ((hasDerivAt_pow 4 t).div_const 4).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    convert this using 1
    push_cast
    ring
  have := h _ _ hW (by norm_num) 2 (by norm_num)
  norm_num at this

/-- Feenstra, (7.6)–(7.7), p. 216: the second-order Taylor approximation of welfare around free
trade. If `dW/dt = t g(t)` (as in (7.4), `g(t) = dm/dp` at `p* + t`) and `g` is continuous at `0`,
then `W(t) - W(0) = ½ t² g(0) + o(t²)`. -/
theorem equation_7_6 {W g : ℝ → ℝ} (hW : ∀ t, HasDerivAt W (t * g t) t)
    (hg : ContinuousAt g 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, |t| < δ → |W t - W 0 - g 0 * t ^ 2 / 2| ≤ ε * t ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hh : ∀ s, HasDerivAt (fun r => W r - g 0 * (r * r) / 2) (s * g s - g 0 * s) s := by
    intro s
    have := (hW s).fun_sub (((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul (g 0)
      |>.div_const 2)
    convert this using 1
    ring
  have bound : ∀ s ∈ uIcc 0 t, ‖s * g s - g 0 * s‖ ≤ ε * |t| := by
    intro s hs
    have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    have hgs : |g s - g 0| < ε := by
      have := hball (x := s) (by simpa [Real.dist_eq] using hst.trans_lt ht)
      simpa [Real.dist_eq] using this
    rw [Real.norm_eq_abs, show s * g s - g 0 * s = s * (g s - g 0) by ring, abs_mul]
    calc |s| * |g s - g 0| ≤ |t| * ε :=
          mul_le_mul hst hgs.le (abs_nonneg _) (abs_nonneg _)
      _ = ε * |t| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hh s).hasDerivWithinAt) bound (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_zero, mul_zero, zero_div] at hmvt
  have he : W t - g 0 * (t * t) / 2 - W 0 = W t - W 0 - g 0 * t ^ 2 / 2 := by ring
  rw [he] at hmvt
  calc |W t - W 0 - g 0 * t ^ 2 / 2| ≤ ε * |t| * |t| := hmvt
    _ = ε * t ^ 2 := by rw [mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg t)]

/-- Feenstra, (7.7), p. 216, exact for linear import demand: if `dW/dt = t k` with constant
`k = dm/dp` (imports `M(p* + t) = M(p*) + k t`), then `W(t) - W(0) = ½ t² k = ½ Δp Δm`, negative
for `t ≠ 0` when `k < 0`. -/
theorem equation_7_7 {W M : ℝ → ℝ} {k pstar : ℝ} (hW : ∀ t, HasDerivAt W (t * k) t)
    (hM : ∀ q, M q = M pstar + k * (q - pstar)) (t : ℝ) :
    W t - W 0 = t ^ 2 * k / 2 ∧ t ^ 2 * k / 2 = t * (M (pstar + t) - M pstar) / 2 ∧
      (k < 0 → t ≠ 0 → W t - W 0 < 0) := by
  have hh : ∀ s, HasDerivAt (fun r => W r - k * (r * r) / 2) 0 s := by
    intro s
    have := (hW s).fun_sub (((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul k
      |>.div_const 2)
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0
  have h1 : W t - W 0 = t ^ 2 * k / 2 := by
    simp only [mul_zero, zero_div, sub_zero] at hconst
    linarith
  refine ⟨h1, by rw [hM (pstar + t)]; ring, fun hk ht => ?_⟩
  rw [h1]
  have : 0 < t ^ 2 := by positivity
  nlinarith

/-- Feenstra, (7.7′), p. 217: the deadweight loss relative to import spending,
`(½ t² dm/dp)/(p m) = ½ (t/p)² (dm/dp)(p/m)`. -/
theorem equation_7_7_prime (t p m k : ℝ) (hp : p ≠ 0) (hm : m ≠ 0) :
    (t ^ 2 * k / 2) / (p * m) = (t / p) ^ 2 * (k * (p / m)) / 2 := by
  field_simp

/-- Feenstra, p. 217: a 10% tariff with an import demand elasticity of 2 gives a deadweight loss
of 1% of import spending. -/
theorem equation_7_7_prime_example : (1 / 10 : ℝ) ^ 2 * (-2) / 2 = -(1 / 100) := by
  norm_num

/-- Feenstra, Figure 7.1, p. 217: the consumer surplus loss `-(a + b + c + d)`, producer surplus
gain `a` and tariff revenue `c` sum to minus the deadweight loss `b + d`. -/
theorem figure_7_1_areas (a b c d : ℝ) : -(a + b + c + d) + a + c = -(b + d) := by
  ring

/-- Feenstra, pp. 215–216, an instance: demand `d(p) = 10 - p` (consumer surplus
`V(p) = p²/2 - 10p`), costs `C(y) = y²/2` (supply `S(p) = p`), so `dm/dp = -2`; every hypothesis of
`smallCountry_globalMax` holds and free trade is the strict global optimum. -/
theorem smallCountry_example (L pstar t : ℝ) (ht : t ≠ 0) :
    smallCountryWelfare (fun q => q ^ 2 / 2 - 10 * q) (fun y => y ^ 2 / 2) (fun q => 10 - q)
        (fun q => q) L pstar t <
      smallCountryWelfare (fun q => q ^ 2 / 2 - 10 * q) (fun y => y ^ 2 / 2) (fun q => 10 - q)
        (fun q => q) L pstar 0 := by
  refine smallCountry_globalMax (d' := fun _ => -1) (S' := fun _ => 1) (dC := fun y => y)
    (fun q => ?_) (fun q => ?_) (fun q => hasDerivAt_id' q) (fun y => ?_) (fun _ => rfl)
    (fun _ => by norm_num) t ht
  · have := ((hasDerivAt_pow 2 q).div_const 2).fun_sub ((hasDerivAt_id' q).const_mul 10)
    convert this using 1
    push_cast
    ring
  · simpa using (hasDerivAt_id' q).const_sub 10
  · have := (hasDerivAt_pow 2 y).div_const 2
    convert this using 1
    push_cast
    ring

end Feenstra.TariffsDumping
