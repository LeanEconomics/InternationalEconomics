/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.ChinaInvestment

/-!
# Entry of multinationals with the entry condition solved (Feenstra, Ch. 9, pp. 330–331)

`china_dM_dtau`, `china_dM_dt` and `china_foc` take the number of multinationals `M` as a
differentiable function of the profit tax `τ` or the tariff `t`. Here this is proved from the
zero-profit entry condition (9.31), which can be solved for the aggregate `Q = P^{1-σ}`:
`Q = (A/(σF))^{1/e}` with `A = (1 - τ) a_m - a_f` and `e = (σ - γ)/(σ - 1)`
(`chinaEntry_solve`). No regularity beyond `Q > 0` along the path is needed.

* `china_dM_dtau_solved`, `china_dM_dtau_exists`: `dM/dτ < 0`.
* `china_dM_dt_solved`, `china_dM_dt_exists`: `dM/dt > 0`; `china_dM_dt_prices_solved`: in terms of
  the prices `p_f = μ (c_f + t)` and `p_m`.
* `china_foc_solved`: at an optimal profit tax `∂G/∂M = -M π_m/(∂M/∂τ)`, with `∂M/∂τ < 0`.
* Instances: `china_dM_dtau_exists_example`, `china_dM_dt_exists_example`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- The entry condition (9.31) with equality, `A Q^{-e}/σ = F`, solved for the aggregate `Q`: it
holds if and only if `A > 0` and `Q = (A/(σF))^{1/e}`. -/
theorem chinaEntry_solve {A Qv e σ F : ℝ} (he : 0 < e) (hσ : 0 < σ) (hF : 0 < F) (hQ : 0 < Qv) :
    A * Qv ^ (-e) / σ - F = 0 ↔ 0 < A ∧ Qv = (A / (σ * F)) ^ (1 / e) := by
  have hR : 0 < Qv ^ e := Real.rpow_pos_of_pos hQ _
  have h1 : A * Qv ^ (-e) / σ - F = 0 ↔ A = Qv ^ e * (σ * F) := by
    rw [Real.rpow_neg hQ.le, sub_eq_zero, div_eq_iff hσ.ne', mul_inv_eq_iff_eq_mul₀ hR.ne']
    constructor <;> intro h <;> linarith
  rw [h1]
  constructor
  · intro h
    refine ⟨by rw [h]; positivity, ?_⟩
    rw [h, mul_div_cancel_right₀ _ (by positivity), ← Real.rpow_mul hQ.le, mul_one_div,
      div_self he.ne', Real.rpow_one]
  · rintro ⟨hA, h⟩
    rw [h, ← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one]
    field_simp

/-- Feenstra, p. 330, entry solved: if (9.31) holds with equality along `M(τ)` near `τ₀`, with a
positive aggregate `Q`, then the number of multinationals is differentiable in the profit tax and
`dM/dτ = -a_m Q/(e A (a_m - a_f)) < 0`. Notation and parameter conditions as in `china_dM_dtau`;
neither continuity nor differentiability of `M` is assumed. -/
theorem china_dM_dtau_solved {M : ℝ → ℝ} {τ0 σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ) (hσγ : γ < σ)
    (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : ∀ᶠ τ in 𝓝 τ0, 0 < Nh * ah + Nf * af + M τ * (am - af))
    (hzero : ∀ᶠ τ in 𝓝 τ0, ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ Mτ : ℝ, HasDerivAt M Mτ τ0 ∧ 0 < (1 - τ0) * am - af ∧
      Mτ = -am * (Nh * ah + Nf * af + M τ0 * (am - af)) /
        ((σ - γ) / (σ - 1) * ((1 - τ0) * am - af) * (am - af)) ∧ Mτ < 0 := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hd : am - af ≠ 0 := (sub_pos.2 hamf).ne'
  have hsol : M =ᶠ[𝓝 τ0] fun τ => ((((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) -
      (Nh * ah + Nf * af)) / (am - af) := by
    filter_upwards [hQ, hzero] with τ h1 h2
    rw [← ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2]
    field_simp
    ring
  have hA0 := ((chinaEntry_solve he0 hσ0 hF hQ.self_of_nhds).1 hzero.self_of_nhds).1
  have hbase : DifferentiableAt ℝ (fun τ => ((1 - τ) * am - af) / (σ * F)) τ0 := by fun_prop
  have hM : DifferentiableAt ℝ M τ0 :=
    (((hbase.rpow_const (Or.inl (div_pos hA0 (by positivity)).ne')).sub_const _).div_const
      _).congr_of_eventuallyEq hsol
  exact ⟨_, hM.hasDerivAt,
    china_dM_dtau hσ hσγ hF haf hamf hQ.self_of_nhds hzero hM.hasDerivAt⟩

/-- Feenstra, p. 330, existence form: if `M₀` multinationals satisfy the entry condition with
equality at the tax `τ₀` (with `Q > 0`), then near `τ₀` there is exactly one number of
multinationals `M(τ)` that does so, and `dM/dτ < 0`. -/
theorem china_dM_dtau_exists {M₀ τ0 σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ) (hσγ : γ < σ)
    (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : 0 < Nh * ah + Nf * af + M₀ * (am - af))
    (hzero : ((1 - τ0) * am - af) *
      (Nh * ah + Nf * af + M₀ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ (M : ℝ → ℝ) (Mτ : ℝ), M τ0 = M₀ ∧ HasDerivAt M Mτ τ0 ∧ Mτ < 0 ∧
      ∀ᶠ τ in 𝓝 τ0, ∀ q, (0 < Nh * ah + Nf * af + q * (am - af) ∧ ((1 - τ) * am - af) *
        (Nh * ah + Nf * af + q * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M τ := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hd : am - af ≠ 0 := (sub_pos.2 hamf).ne'
  obtain ⟨hA0, hQ0⟩ := (chinaEntry_solve he0 hσ0 hF hQ).1 hzero
  have hA : ∀ᶠ τ in 𝓝 τ0, 0 < (1 - τ) * am - af :=
    (show ContinuousAt (fun τ => (1 - τ) * am - af) τ0 by fun_prop).eventually (Ioi_mem_nhds hA0)
  set M : ℝ → ℝ := fun τ => ((((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) -
    (Nh * ah + Nf * af)) / (am - af) with hMdef
  have hMQ : ∀ τ, Nh * ah + Nf * af + M τ * (am - af) =
      (((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) := fun τ => by
    rw [hMdef]
    field_simp
    ring
  have hiff : ∀ᶠ τ in 𝓝 τ0, ∀ q, (0 < Nh * ah + Nf * af + q * (am - af) ∧ ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + q * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M τ := by
    filter_upwards [hA] with τ hτ q
    have hpos : 0 < (((1 - τ) * am - af) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) :=
      Real.rpow_pos_of_pos (by positivity) _
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2
      rw [← hMQ τ] at h3
      exact mul_right_cancel₀ hd (by linarith)
    · rintro rfl
      have h1 : 0 < Nh * ah + Nf * af + M τ * (am - af) := by rw [hMQ]; exact hpos
      exact ⟨h1, (chinaEntry_solve he0 hσ0 hF h1).2 ⟨hτ, hMQ τ⟩⟩
  obtain ⟨Mτ, h1, -, -, h2⟩ := china_dM_dtau_solved (M := M) hσ hσγ hF haf hamf
    (hiff.mono fun τ h => ((h (M τ)).2 rfl).1) (hiff.mono fun τ h => ((h (M τ)).2 rfl).2)
  exact ⟨M, Mτ, ((hiff.self_of_nhds M₀).1 ⟨hQ, hzero⟩).symm, h1, h2, hiff⟩

/-- Feenstra, p. 330, entry solved: if (9.31) holds with equality along `M(t)` near `t₀`, with a
positive aggregate `Q`, then the number of multinationals is differentiable in the tariff and
`dM/dt > 0`. Notation and parameter conditions as in `china_dM_dt`; `a_f(t) = p_f(t)^{1-σ}` is an
exogenous differentiable function with `a_f' < 0`. No regularity of `M` is assumed. -/
theorem china_dM_dt_solved {M af : ℝ → ℝ} {t0 af' σ γ τ F Nh ah Nf am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hamf : af t0 < am) (haf' : af' < 0) (hafd : HasDerivAt af af' t0)
    (hMN : M t0 ≤ Nf) (hQ : ∀ᶠ t in 𝓝 t0, 0 < Nh * ah + (Nf - M t) * af t + M t * am)
    (hzero : ∀ᶠ t in 𝓝 t0, ((1 - τ) * am - af t) *
      (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ Mt : ℝ, HasDerivAt M Mt t0 ∧ 0 < Mt := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hd : am - af t0 ≠ 0 := (sub_pos.2 hamf).ne'
  have hsol : M =ᶠ[𝓝 t0] fun t => ((((1 - τ) * am - af t) / (σ * F)) ^
      (1 / ((σ - γ) / (σ - 1))) - (Nh * ah + Nf * af t)) / (am - af t) := by
    filter_upwards [hQ, hzero, hafd.continuousAt.eventually (Iio_mem_nhds hamf)] with t h1 h2 h3
    have h3 : am - af t ≠ 0 := (sub_pos.2 h3).ne'
    rw [← ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2]
    field_simp
    ring
  have hA0 := ((chinaEntry_solve he0 hσ0 hF hQ.self_of_nhds).1 hzero.self_of_nhds).1
  have ha := hafd.differentiableAt
  have hbase : DifferentiableAt ℝ (fun t => ((1 - τ) * am - af t) / (σ * F)) t0 := by fun_prop
  have hM : DifferentiableAt ℝ M t0 :=
    (((hbase.rpow_const (Or.inl (div_pos hA0 (by positivity)).ne')).fun_sub
      ((ha.const_mul Nf).const_add (Nh * ah))).fun_div (ha.const_sub am)
      hd).congr_of_eventuallyEq hsol
  exact ⟨_, hM.hasDerivAt,
    china_dM_dt hσ hσγ hF hamf haf' hMN hQ.self_of_nhds hzero hM.hasDerivAt hafd⟩

/-- Feenstra, pp. 329–330, in terms of prices: imports are priced at `p_f(t) = μ (c_f + t)` (markup
`μ`) and multinationals undercut them, `p_m < p_f(t₀)`. If the entry condition (9.31) holds with
equality for `t` near `t₀`, a higher tariff raises the number of multinationals. -/
theorem china_dM_dt_prices_solved {M : ℝ → ℝ} {t0 σ γ τ F Nh ah Nf μ cf pm : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hμ : 0 < μ) (hpm : 0 < pm) (hpmf : pm < μ * (cf + t0))
    (hMN : M t0 ≤ Nf)
    (hQ : ∀ᶠ t in 𝓝 t0, 0 < Nh * ah + (Nf - M t) * (μ * (cf + t)) ^ (1 - σ) +
      M t * pm ^ (1 - σ))
    (hzero : ∀ᶠ t in 𝓝 t0, ((1 - τ) * pm ^ (1 - σ) - (μ * (cf + t)) ^ (1 - σ)) *
      (Nh * ah + (Nf - M t) * (μ * (cf + t)) ^ (1 - σ) + M t * pm ^ (1 - σ)) ^
        (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ Mt : ℝ, HasDerivAt M Mt t0 ∧ 0 < Mt := by
  have hc : 0 < cf + t0 := (pos_iff_pos_of_mul_pos (hpm.trans hpmf)).1 hμ
  obtain ⟨h1, h2⟩ := china_importPrice_deriv hσ hμ hc
  exact china_dM_dt_solved (af := fun s => (μ * (cf + s)) ^ (1 - σ)) hσ hσγ hF
    (Real.rpow_lt_rpow_of_neg hpm hpmf (by linarith)) h2 h1 hMN hQ hzero

/-- Feenstra, p. 330, existence form: if `M₀ ≤ N_f` multinationals satisfy the entry condition with
equality at the tariff `t₀` (with `Q > 0`), then near `t₀` there is exactly one number of
multinationals `M(t)` that does so, and `dM/dt > 0`. -/
theorem china_dM_dt_exists {af : ℝ → ℝ} {M₀ t0 af' σ γ τ F Nh ah Nf am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hamf : af t0 < am) (haf' : af' < 0) (hafd : HasDerivAt af af' t0)
    (hMN : M₀ ≤ Nf) (hQ : 0 < Nh * ah + (Nf - M₀) * af t0 + M₀ * am)
    (hzero : ((1 - τ) * am - af t0) *
      (Nh * ah + (Nf - M₀) * af t0 + M₀ * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) :
    ∃ (M : ℝ → ℝ) (Mt : ℝ), M t0 = M₀ ∧ HasDerivAt M Mt t0 ∧ 0 < Mt ∧
      ∀ᶠ t in 𝓝 t0, ∀ q, (0 < Nh * ah + (Nf - q) * af t + q * am ∧ ((1 - τ) * am - af t) *
        (Nh * ah + (Nf - q) * af t + q * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M t := by
  have he0 : 0 < (σ - γ) / (σ - 1) := div_pos (by linarith) (by linarith)
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hA0, hQ0⟩ := (chinaEntry_solve he0 hσ0 hF hQ).1 hzero
  have hA : ∀ᶠ t in 𝓝 t0, 0 < (1 - τ) * am - af t :=
    (continuousAt_const.sub hafd.continuousAt).eventually (Ioi_mem_nhds hA0)
  set M : ℝ → ℝ := fun t => ((((1 - τ) * am - af t) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) -
    (Nh * ah + Nf * af t)) / (am - af t) with hMdef
  have hiff : ∀ᶠ t in 𝓝 t0, ∀ q, (0 < Nh * ah + (Nf - q) * af t + q * am ∧
      ((1 - τ) * am - af t) * (Nh * ah + (Nf - q) * af t + q * am) ^
        (-((σ - γ) / (σ - 1))) / σ - F = 0) ↔ q = M t := by
    filter_upwards [hA, hafd.continuousAt.eventually (Iio_mem_nhds hamf)] with t ht h3 q
    have hd : am - af t ≠ 0 := (sub_pos.2 h3).ne'
    have hpos : 0 < (((1 - τ) * am - af t) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hMQ : Nh * ah + (Nf - M t) * af t + M t * am =
        (((1 - τ) * am - af t) / (σ * F)) ^ (1 / ((σ - γ) / (σ - 1))) := by
      rw [hMdef]
      field_simp
      ring
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ((chinaEntry_solve he0 hσ0 hF h1).1 h2).2
      rw [← hMQ] at h3
      exact mul_right_cancel₀ hd (by linarith)
    · rintro rfl
      have h1 : 0 < Nh * ah + (Nf - M t) * af t + M t * am := by rw [hMQ]; exact hpos
      exact ⟨h1, (chinaEntry_solve he0 hσ0 hF h1).2 ⟨ht, hMQ⟩⟩
  have hM0 : M t0 = M₀ := ((hiff.self_of_nhds M₀).1 ⟨hQ, hzero⟩).symm
  obtain ⟨Mt, h1, h2⟩ := china_dM_dt_solved (M := M) hσ hσγ hF hamf haf' hafd (by rwa [hM0])
    (hiff.mono fun t h => ((h (M t)).2 rfl).1) (hiff.mono fun t h => ((h (M t)).2 rfl).2)
  exact ⟨M, Mt, hM0, h1, h2, hiff⟩

/-- Feenstra, p. 331, entry solved: write the provincial objective as `G(M, τ) = H(M) + τ R(M)`,
`R(M) = M π_m`, and let `M(τ)` satisfy the entry condition (9.31) with equality near `τ₀`. If `τ₀`
is a (local) maximiser of `τ ↦ G(M(τ), τ)`, then `∂G/∂M = -M π_m/(∂M/∂τ)`, where `∂M/∂τ < 0`
exists; so `∂G/∂M > 0` when `π_m > 0`. -/
theorem china_foc_solved {H R M : ℝ → ℝ} {τ0 H' R' σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : ∀ᶠ τ in 𝓝 τ0, 0 < Nh * ah + Nf * af + M τ * (am - af))
    (hzero : ∀ᶠ τ in 𝓝 τ0, ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0)
    (hH : HasDerivAt H H' (M τ0)) (hR : HasDerivAt R R' (M τ0))
    (hmax : IsLocalMax (fun τ => H (M τ) + τ * R (M τ)) τ0) :
    ∃ M' : ℝ, HasDerivAt M M' τ0 ∧ M' < 0 ∧ H' + τ0 * R' = -R (M τ0) / M' ∧
      (0 < R (M τ0) → 0 < H' + τ0 * R') := by
  obtain ⟨M', hM, -, -, hneg⟩ := china_dM_dtau_solved hσ hσγ hF haf hamf hQ hzero
  have hd := (hH.comp τ0 hM).fun_add ((hasDerivAt_id' τ0).fun_mul (hR.comp τ0 hM))
  have h := china_foc hH hR hM hneg.ne (hd.congr_deriv (hmax.hasDerivAt_eq_zero hd))
  exact ⟨M', hM, hneg, h, fun hp => h ▸ div_pos_of_neg_of_neg (neg_lt_zero.2 hp) hneg⟩

/-- Non-vacuity of `china_dM_dtau_exists`: `σ = 2`, `γ = 1`, `F = 1/8`, `N_h = 0`, `N_f = 3`,
`a_f = 1`, `a_m = 2`, and one multinational at `τ = 0`. -/
theorem china_dM_dtau_exists_example :
    ∃ (M : ℝ → ℝ) (Mτ : ℝ), M 0 = 1 ∧ HasDerivAt M Mτ 0 ∧ Mτ < 0 := by
  obtain ⟨M, Mτ, h1, h2, h3, -⟩ := china_dM_dtau_exists (M₀ := 1) (τ0 := 0) (σ := 2) (γ := 1)
    (F := 1 / 8) (Nh := 0) (ah := 0) (Nf := 3) (af := 1) (am := 2) (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num)
    (by
      have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
      rw [e, Real.rpow_neg_one]
      norm_num)
  exact ⟨M, Mτ, h1, h2, h3⟩

/-- Non-vacuity of `china_dM_dt_exists`: `σ = 2`, `γ = 1`, `τ = 0`, `F = 1/6`, `N_h = 0`,
`N_f = 2`, `a_m = 2`, `a_f(t) = 1/(1 + t)`, and one multinational at `t = 0`. -/
theorem china_dM_dt_exists_example :
    ∃ (M : ℝ → ℝ) (Mt : ℝ), M 0 = 1 ∧ HasDerivAt M Mt 0 ∧ 0 < Mt := by
  obtain ⟨M, Mt, h1, h2, h3, -⟩ := china_dM_dt_exists (af := fun t => 1 / (1 + t)) (M₀ := 1)
    (t0 := 0) (af' := -1) (σ := 2) (γ := 1) (τ := 0) (F := 1 / 6) (Nh := 0) (ah := 0) (Nf := 2)
    (am := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    china_entry_example_t.2.2.1 (by norm_num) (by norm_num)
    (by
      have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
      rw [e, Real.rpow_neg_one]
      norm_num)
  exact ⟨M, Mt, h1, h2, h3⟩

end Feenstra.PoliticalEconomy
