/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Political economy of foreign investment in China (Feenstra, Ch. 9, pp. 327–334)

Branstetter–Feenstra (2002): utility (9.30) `U = d₀ + γ/(γ - 1) D^{(γ-1)/γ}` over a CES aggregate
`D` of `N_h` home (state-owned) varieties, `N_f - M` imported varieties and `M` varieties made by
multinationals in China; elasticities `σ > 1` (varieties) and `γ` (aggregate), with `σ > γ`.

* `chinaPriceIndex`, `china_priceIndex_rpow`: the CES price index `P = Q^{1/(1-σ)}` with
  `Q = Σ nⱼ pⱼ^{1-σ}`, so `P^{1-σ} = Q`.
* `equation_9_30_demand`: with `dⱼ = pⱼ^{-σ} P^{σ-γ}` the marginal utility of a variety equals its
  price, `D^{-1/γ} · D^{1/σ} dⱼ^{-1/σ} = pⱼ` at `D = P^{-γ}`; `equation_9_30_aggregate`: these
  demands give `D = P^{-γ}`.
* `china_markupProfit`: price `σ c/(σ - 1)` gives profit `(p - c) d = p d/σ`; `china_pm_lt_pf`
  (`p_m < p_f ⇔ c_m < c_f + t`); `china_revenue_rpow` (`p · p^{-σ} X = p^{1-σ} X`).
* `chinaEntryGap`, `equation_9_31`: entry iff `(1 - τ) p_m d_m/σ - F ≥ p_f d_f/σ`, written with the
  price index.
* `china_dM_dtau`: when (9.31) holds with equality along `M(τ)`, `dM/dτ < 0`;
  `china_importPrice_deriv`, `china_dM_dt`: along `M(t)`, `dM/dt > 0` (asserted on p. 330; proved
  here for `σ > 1`, `σ > γ`, `F > 0`, `p_m < p_f`, `M ≤ N_f`); instances `china_entry_example_tau`,
  `china_entry_example_t`.
* `chinaObjective` (9.32); `equation_9_33_separable` (the sum (9.33) over provinces moves only
  through province `i` when `τᵢ` changes); `china_foc` (the first order condition
  `∂G/∂M = -M π_m/(∂M/∂τ)`, p. 331).
* `china_eta_sign` (`η = α(σ - 1)(γ - 1)/(σ - γ)` has the sign of `γ - 1`) and
  `china_table_9_2_alpha` (the recovery `α = (α(σ - 1))/σ - 1` reproduces `α̂ ≈ 0.24`, `0.34`,
  `β̂ - α̂ = 1.42` and the "one-seventh" ratio).
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, (9.30b), p. 328: the CES price index `P = Q^{1/(1-σ)}` with
`Q = N_h p_h^{1-σ} + (N_f - M) p_f^{1-σ} + M p_m^{1-σ}`. -/
noncomputable def chinaPriceIndex (σ Q : ℝ) : ℝ := Q ^ (1 / (1 - σ))

/-- Feenstra, (9.30b), p. 328: `P^{1-σ} = Q`. -/
theorem china_priceIndex_rpow {σ Q : ℝ} (hσ : 1 < σ) (hQ : 0 < Q) :
    chinaPriceIndex σ Q ^ (1 - σ) = Q := by
  unfold chinaPriceIndex
  rw [← Real.rpow_mul hQ.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]

/-- Feenstra, (9.30), p. 328: CES demand. With `dⱼ = pⱼ^{-σ} P^{σ-γ}` and `D = P^{-γ}`, the
marginal utility of a variety, `dU/dD · ∂D/∂dⱼ = D^{-1/γ} · D^{1/σ} dⱼ^{-1/σ}`, equals its
price. -/
theorem equation_9_30_demand {σ γ P p : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hP : 0 < P) (hp : 0 < p) :
    (P ^ (-γ)) ^ (-1 / γ) * (P ^ (-γ)) ^ (1 / σ) * (p ^ (-σ) * P ^ (σ - γ)) ^ (-1 / σ) = p := by
  rw [← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hP.le]
  have e1 : -σ * (-1 / σ) = 1 := by field_simp
  have e2 : -γ * (-1 / γ) + -γ * (1 / σ) + (σ - γ) * (-1 / σ) = 0 := by field_simp; ring
  calc P ^ (-γ * (-1 / γ)) * P ^ (-γ * (1 / σ)) * (p ^ (-σ * (-1 / σ)) * P ^ ((σ - γ) * (-1 / σ)))
      = p ^ (-σ * (-1 / σ)) * P ^ (-γ * (-1 / γ) + -γ * (1 / σ) + (σ - γ) * (-1 / σ)) := by
        rw [Real.rpow_add hP, Real.rpow_add hP]; ring
    _ = p := by rw [e1, e2, Real.rpow_one, Real.rpow_zero, mul_one]

/-- Feenstra, (9.30b), p. 328: a single variety's term in the aggregate. With
`dⱼ = pⱼ^{-σ} P^{σ-γ}`, `dⱼ^{(σ-1)/σ} = pⱼ^{1-σ} P^{(σ-γ)(σ-1)/σ}`. -/
theorem china_variety_term {σ γ P p : ℝ} (hσ : 0 < σ) (hP : 0 < P) (hp : 0 < p) :
    (p ^ (-σ) * P ^ (σ - γ)) ^ ((σ - 1) / σ) = p ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp.le,
    ← Real.rpow_mul hP.le]
  congr 2
  · field_simp
    ring
  · ring

/-- Feenstra, (9.30b), p. 328: the CES demands `dⱼ = pⱼ^{-σ} P^{σ-γ}` aggregate to
`D = [N_h d_h^{(σ-1)/σ} + (N_f - M) d_f^{(σ-1)/σ} + M d_m^{(σ-1)/σ}]^{σ/(σ-1)} = P^{-γ}`, where
`P` is the price index. -/
theorem equation_9_30_aggregate {σ γ Nh Nf M ph pf pm : ℝ} (hσ : 1 < σ) (hph : 0 < ph)
    (hpf : 0 < pf) (hpm : 0 < pm)
    (hQ : 0 < Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) + M * pm ^ (1 - σ)) :
    (Nh * (ph ^ (-σ) * chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) +
        M * pm ^ (1 - σ)) ^ (σ - γ)) ^ ((σ - 1) / σ) +
      (Nf - M) * (pf ^ (-σ) * chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) +
        M * pm ^ (1 - σ)) ^ (σ - γ)) ^ ((σ - 1) / σ) +
      M * (pm ^ (-σ) * chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) +
        M * pm ^ (1 - σ)) ^ (σ - γ)) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)) =
    chinaPriceIndex σ (Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) + M * pm ^ (1 - σ)) ^ (-γ) := by
  set Q := Nh * ph ^ (1 - σ) + (Nf - M) * pf ^ (1 - σ) + M * pm ^ (1 - σ) with hQdef
  set P := chinaPriceIndex σ Q with hPdef
  have hσ0 : 0 < σ := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hQ _
  rw [china_variety_term hσ0 hP hph, china_variety_term hσ0 hP hpf, china_variety_term hσ0 hP hpm]
  have hsum : Nh * (ph ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ)) +
      (Nf - M) * (pf ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ)) +
      M * (pm ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ)) =
      P ^ (1 - σ) * P ^ ((σ - γ) * (σ - 1) / σ) := by
    rw [hPdef, china_priceIndex_rpow hσ hQ, hQdef]
    ring
  rw [hsum, ← Real.rpow_add hP, ← Real.rpow_mul hP.le]
  congr 1
  have : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, p. 329: markup pricing. With price `p = σ c/(σ - 1)` and `σ > 1`, profit per variety
is `(p - c) d = p d/σ`. -/
theorem china_markupProfit {σ c d : ℝ} (hσ : 1 < σ) :
    (σ * c / (σ - 1) - c) * d = (σ * c / (σ - 1)) * d / σ := by
  have h1 : σ - 1 ≠ 0 := by linarith
  have h2 : σ ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, p. 329: with markup pricing over `c_m` and `c_f + t`, multinationals undercut
imports, `p_m < p_f`, if and only if `c_m < c_f + t`. -/
theorem china_pm_lt_pf {σ cm cf t : ℝ} (hσ : 1 < σ) :
    σ * cm / (σ - 1) < σ * (cf + t) / (σ - 1) ↔ cm < cf + t := by
  have h : 0 < σ - 1 := by linarith
  rw [div_lt_div_iff_of_pos_right h]
  constructor
  · intro hlt; nlinarith
  · intro hlt; nlinarith

/-- Revenue per variety with CES demand: `p · (p^{-σ} X) = p^{1-σ} X`. -/
theorem china_revenue_rpow {σ p X : ℝ} (hp : 0 < p) : p * (p ^ (-σ) * X) = p ^ (1 - σ) * X := by
  rw [← mul_assoc, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]

/-- Feenstra, (9.31), p. 330: the gain from entering as a multinational rather than exporting,
`(1 - τ) p_m d_m/σ - F - p_f d_f/σ`. -/
noncomputable def chinaEntryGap (σ τ F pm dm pf df : ℝ) : ℝ :=
  (1 - τ) * (pm * dm) / σ - F - pf * df / σ

/-- Feenstra, (9.31), p. 330: a foreign firm enters iff `(1 - τ)π_m - F ≥ π_f` with
`π_j = p_j d_j/σ`. With CES demands `dⱼ = pⱼ^{-σ} P^{σ-γ}`, the entry gap is
`((1 - τ) p_m^{1-σ} - p_f^{1-σ}) P^{σ-γ}/σ - F`. -/
theorem equation_9_31 {σ γ τ F pm pf P : ℝ} (hpm : 0 < pm) (hpf : 0 < pf) :
    ((1 - τ) * (pm * (pm ^ (-σ) * P ^ (σ - γ))) / σ - F ≥ pf * (pf ^ (-σ) * P ^ (σ - γ)) / σ ↔
      0 ≤ chinaEntryGap σ τ F pm (pm ^ (-σ) * P ^ (σ - γ)) pf (pf ^ (-σ) * P ^ (σ - γ))) ∧
    chinaEntryGap σ τ F pm (pm ^ (-σ) * P ^ (σ - γ)) pf (pf ^ (-σ) * P ^ (σ - γ)) =
      ((1 - τ) * pm ^ (1 - σ) - pf ^ (1 - σ)) * P ^ (σ - γ) / σ - F := by
  refine ⟨?_, ?_⟩
  · unfold chinaEntryGap
    constructor <;> intro h <;> linarith
  · unfold chinaEntryGap
    rw [china_revenue_rpow hpm, china_revenue_rpow hpf]
    ring

/-- Feenstra, p. 330: `P^{σ-γ} = Q^{-(σ-γ)/(σ-1)}` for the price index `P = Q^{1/(1-σ)}`. -/
theorem china_priceIndex_pow {σ γ Q : ℝ} (hσ : 1 < σ) (hQ : 0 < Q) :
    chinaPriceIndex σ Q ^ (σ - γ) = Q ^ (-((σ - γ) / (σ - 1))) := by
  unfold chinaPriceIndex
  rw [← Real.rpow_mul hQ.le]
  congr 1
  have : 1 - σ ≠ 0 := by linarith
  have : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, p. 330: entry falls with the profit tax. Write `a_j = p_j^{1-σ}`, `e = (σ-γ)/(σ-1)`
and `Q(M) = N_h a_h + N_f a_f + M (a_m - a_f)` (so `P^{σ-γ} = Q^{-e}`). Suppose the zero-profit
entry condition (9.31) holds with equality along a differentiable `M(τ)`:
`((1 - τ) a_m - a_f) Q(M(τ))^{-e}/σ - F = 0`. With `σ > 1`, `σ > γ`, `F > 0`, `a_m > a_f > 0`
(i.e. `p_m < p_f`) and `Q > 0`, `dM/dτ = -a_m Q/(e A (a_m - a_f)) < 0`, where
`A = (1 - τ) a_m - a_f > 0`. -/
theorem china_dM_dtau {M : ℝ → ℝ} {τ0 Mτ σ γ F Nh ah Nf af am : ℝ} (hσ : 1 < σ) (hσγ : γ < σ)
    (hF : 0 < F) (haf : 0 < af) (hamf : af < am)
    (hQ : 0 < Nh * ah + Nf * af + M τ0 * (am - af))
    (hzero : ∀ᶠ τ in 𝓝 τ0, ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0)
    (hM : HasDerivAt M Mτ τ0) :
    0 < (1 - τ0) * am - af ∧
    Mτ = -am * (Nh * ah + Nf * af + M τ0 * (am - af)) /
      ((σ - γ) / (σ - 1) * ((1 - τ0) * am - af) * (am - af)) ∧ Mτ < 0 := by
  set e := (σ - γ) / (σ - 1) with he
  set Q := Nh * ah + Nf * af + M τ0 * (am - af) with hQdef
  set A := (1 - τ0) * am - af with hA
  have hσ0 : 0 < σ := by linarith
  have he0 : 0 < e := div_pos (by linarith) (by linarith)
  have hR : 0 < Q ^ (-e) := Real.rpow_pos_of_pos hQ _
  have hA0 : 0 < A := by
    have h0 := hzero.self_of_nhds
    have : A * Q ^ (-e) / σ = F := by rw [hA, hQdef]; linarith
    have hpos : 0 < A * Q ^ (-e) / σ := by rw [this]; exact hF
    have := (div_pos_iff_of_pos_right hσ0).1 hpos
    exact (pos_iff_pos_of_mul_pos this).2 hR
  -- differentiate the zero-profit condition
  have h1 : HasDerivAt (fun τ => (1 - τ) * am - af) (-am) τ0 := by
    have := (((hasDerivAt_id' τ0).const_sub 1).mul_const am).sub_const af
    simpa using this
  have h2 : HasDerivAt (fun τ => Nh * ah + Nf * af + M τ * (am - af)) (Mτ * (am - af)) τ0 :=
    (hM.mul_const (am - af)).const_add _
  have h3 : HasDerivAt (fun τ => (Nh * ah + Nf * af + M τ * (am - af)) ^ (-e))
      (-e * Q ^ (-e - 1) * (Mτ * (am - af))) τ0 :=
    have hr : HasDerivAt (fun q : ℝ => q ^ (-e)) (-e * Q ^ (-e - 1)) Q :=
      Real.hasDerivAt_rpow_const (Or.inl hQ.ne')
    hr.comp (h₂ := fun q : ℝ => q ^ (-e)) τ0 h2
  have h4 := ((h1.mul h3).div_const σ).sub_const F
  have h5 : HasDerivAt (fun τ => ((1 - τ) * am - af) *
      (Nh * ah + Nf * af + M τ * (am - af)) ^ (-e) / σ - F) 0 τ0 :=
    (hasDerivAt_const τ0 (0 : ℝ)).congr_of_eventuallyEq hzero
  have h := h4.unique h5
  rw [Real.rpow_sub_one hQ.ne'] at h
  have hkey : -am * Q + A * (-e) * (Mτ * (am - af)) = 0 := by
    have hσne : σ ≠ 0 := hσ0.ne'
    have hRne : Q ^ (-e) ≠ 0 := hR.ne'
    field_simp at h
    have : Q ^ (-e) * (-am * Q + A * (-e) * (Mτ * (am - af))) = 0 := by
      rw [hA]; linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · exact h0
  have hden : 0 < e * A * (am - af) := by
    have := sub_pos.2 hamf
    positivity
  have hformula : Mτ = -am * Q / (e * A * (am - af)) := by
    rw [eq_div_iff hden.ne']
    linarith
  refine ⟨hA0, hformula, ?_⟩
  rw [hformula]
  exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- Feenstra, p. 329: the CES import price term `a_f(t) = (μ(c_f + t))^{1-σ}` (markup `μ`) falls
with the specific tariff: its derivative is `(1 - σ)(μ(c_f + t))^{-σ} μ < 0` for `σ > 1`. -/
theorem china_importPrice_deriv {σ μ cf t : ℝ} (hσ : 1 < σ) (hμ : 0 < μ) (hc : 0 < cf + t) :
    HasDerivAt (fun s => (μ * (cf + s)) ^ (1 - σ)) ((1 - σ) * (μ * (cf + t)) ^ (1 - σ - 1) * μ) t ∧
      (1 - σ) * (μ * (cf + t)) ^ (1 - σ - 1) * μ < 0 := by
  have hp : 0 < μ * (cf + t) := mul_pos hμ hc
  refine ⟨?_, ?_⟩
  · have hin : HasDerivAt (fun s => μ * (cf + s)) μ t := by
      simpa using ((hasDerivAt_id' t).const_add cf).const_mul μ
    exact (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).comp t hin
  · have : 0 < (μ * (cf + t)) ^ (1 - σ - 1) := Real.rpow_pos_of_pos hp _
    have h1 : 1 - σ < 0 := by linarith
    have := mul_neg_of_neg_of_pos h1 this
    exact mul_neg_of_neg_of_pos this hμ

/-- Feenstra, p. 330: entry rises with the tariff. With the import term `a_f(t)` decreasing
(`a_f' < 0`, `china_importPrice_deriv`) and `Q(M, t) = N_h a_h + (N_f - M) a_f(t) + M a_m`,
suppose (9.31) holds with equality along a differentiable `M(t)`:
`((1 - τ) a_m - a_f(t)) Q(M(t), t)^{-e}/σ - F = 0`. With `σ > 1`, `σ > γ`, `F > 0`,
`a_m > a_f`, `Q > 0` and `M ≤ N_f`, `dM/dt > 0`. -/
theorem china_dM_dt {M af : ℝ → ℝ} {t0 Mt af' σ γ τ F Nh ah Nf am : ℝ} (hσ : 1 < σ)
    (hσγ : γ < σ) (hF : 0 < F) (hamf : af t0 < am) (haf' : af' < 0)
    (hMN : M t0 ≤ Nf) (hQ : 0 < Nh * ah + (Nf - M t0) * af t0 + M t0 * am)
    (hzero : ∀ᶠ t in 𝓝 t0, ((1 - τ) * am - af t) *
      (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-((σ - γ) / (σ - 1))) / σ - F = 0)
    (hM : HasDerivAt M Mt t0) (hafd : HasDerivAt af af' t0) : 0 < Mt := by
  set e := (σ - γ) / (σ - 1) with he
  set Q := Nh * ah + (Nf - M t0) * af t0 + M t0 * am with hQdef
  set A := (1 - τ) * am - af t0 with hA
  have hσ0 : 0 < σ := by linarith
  have he0 : 0 < e := div_pos (by linarith) (by linarith)
  have hR : 0 < Q ^ (-e) := Real.rpow_pos_of_pos hQ _
  have hA0 : 0 < A := by
    have h0 := hzero.self_of_nhds
    have : A * Q ^ (-e) / σ = F := by rw [hA, hQdef]; linarith
    have hpos : 0 < A * Q ^ (-e) / σ := by rw [this]; exact hF
    have := (div_pos_iff_of_pos_right hσ0).1 hpos
    exact (pos_iff_pos_of_mul_pos this).2 hR
  have h1 : HasDerivAt (fun t => (1 - τ) * am - af t) (-af') t0 := by
    simpa using hafd.const_sub ((1 - τ) * am)
  have h2 : HasDerivAt (fun t => Nh * ah + (Nf - M t) * af t + M t * am)
      ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am) t0 := by
    have := ((hM.const_sub Nf).mul hafd).const_add (Nh * ah) |>.add (hM.mul_const am)
    convert this using 1
  have h3 : HasDerivAt (fun t => (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-e))
      (-e * Q ^ (-e - 1) * ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am)) t0 :=
    have hr : HasDerivAt (fun q : ℝ => q ^ (-e)) (-e * Q ^ (-e - 1)) Q :=
      Real.hasDerivAt_rpow_const (Or.inl hQ.ne')
    hr.comp (h₂ := fun q : ℝ => q ^ (-e)) t0 h2
  have h4 := ((h1.mul h3).div_const σ).sub_const F
  have h5 : HasDerivAt (fun t => ((1 - τ) * am - af t) *
      (Nh * ah + (Nf - M t) * af t + M t * am) ^ (-e) / σ - F) 0 t0 :=
    (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hzero
  have h := h4.unique h5
  rw [Real.rpow_sub_one hQ.ne'] at h
  have hkey : -af' * Q + A * (-e) * ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am) = 0 := by
    have hσne : σ ≠ 0 := hσ0.ne'
    have hRne : Q ^ (-e) ≠ 0 := hR.ne'
    field_simp at h
    have : Q ^ (-e) * (-af' * Q + A * (-e) * ((-Mt) * af t0 + (Nf - M t0) * af' + Mt * am)) =
        0 := by
      rw [hA]; linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hRne
    · exact h0
  -- `e A (a_m - a_f) M' = -a_f' Q - e A (N_f - M) a_f'`, and both terms on the right are positive
  have hlin : e * A * (am - af t0) * Mt = -af' * Q - e * A * ((Nf - M t0) * af') := by
    linear_combination (-1 : ℝ) * hkey
  have hrhs : 0 < -af' * Q - e * A * ((Nf - M t0) * af') := by
    have h1 : 0 < -af' * Q := mul_pos (by linarith) hQ
    have h2 : (Nf - M t0) * af' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) haf'.le
    have h3 : 0 ≤ e * A := (mul_pos he0 hA0).le
    nlinarith
  have hc : 0 < e * A * (am - af t0) := by
    have := sub_pos.2 hamf
    positivity
  by_contra hcon
  have hcon : Mt ≤ 0 := not_lt.1 hcon
  nlinarith

/-- Feenstra, p. 330: non-vacuity of `china_dM_dtau`. With `σ = 2`, `γ = 1` (so `e = 1`),
`F = 1/8`, `N_h = 0`, `N_f = 1`, `a_f = 1`, `a_m = 2`, the entry condition holds with equality
along `M(τ) = 3 - 8τ`, and the formula gives `dM/dτ = -8`. -/
theorem china_entry_example_tau :
    (∀ᶠ τ in 𝓝 (0 : ℝ), ((1 - τ) * 2 - 1) * (0 * 0 + 1 * 1 + (3 - 8 * τ) * (2 - 1)) ^
      (-(((2 : ℝ) - 1) / (2 - 1))) / 2 - 1 / 8 = 0) ∧
    HasDerivAt (fun τ : ℝ => 3 - 8 * τ) (-8) 0 ∧
    (-8 : ℝ) = -2 * (0 * 0 + 1 * 1 + (3 - 8 * 0) * (2 - 1)) /
      ((2 - 1) / (2 - 1) * ((1 - 0) * 2 - 1) * (2 - 1)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with τ hτ
    have h : (4 : ℝ) - 8 * τ ≠ 0 := by linarith
    have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
    have hb : (0 : ℝ) * 0 + 1 * 1 + (3 - 8 * τ) * (2 - 1) = 4 - 8 * τ := by ring
    rw [e, Real.rpow_neg_one, hb, show (1 - τ) * 2 - 1 = (4 - 8 * τ) / 4 by ring,
      div_mul_eq_mul_div, mul_inv_cancel₀ h]
    norm_num
  · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 8).const_sub 3

/-- Feenstra, p. 330: non-vacuity of `china_dM_dt`. With `σ = 2`, `γ = 1`, `τ = 0`, `F = 1/6`,
`N_h = 0`, `N_f = 2`, `a_m = 2` and the import term `a_f(t) = 1/(1 + t)`, the entry condition
holds with equality along `M(t) = 3 - 2/(1 + 2t)` (`M(0) = 1 ≤ N_f`), and `dM/dt = 4 > 0`. -/
theorem china_entry_example_t :
    (∀ᶠ t in 𝓝 (0 : ℝ), ((1 - 0) * 2 - 1 / (1 + t)) *
      (0 * 0 + (2 - (3 - 2 / (1 + 2 * t))) * (1 / (1 + t)) + (3 - 2 / (1 + 2 * t)) * 2) ^
      (-(((2 : ℝ) - 1) / (2 - 1))) / 2 - 1 / 6 = 0) ∧
    HasDerivAt (fun t : ℝ => 3 - 2 / (1 + 2 * t)) 4 0 ∧
    HasDerivAt (fun t : ℝ => 1 / (1 + t)) (-1) 0 ∧ (0 : ℝ) < 4 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · filter_upwards [eventually_gt_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)] with t ht
    have hu : (1 : ℝ) + t ≠ 0 := by linarith
    have hv : (1 : ℝ) + 2 * t ≠ 0 := by linarith
    have hQ : 0 * 0 + (2 - (3 - 2 / (1 + 2 * t))) * (1 / (1 + t)) + (3 - 2 / (1 + 2 * t)) * 2 =
        3 * (1 + 2 * t) / (1 + t) := by
      field_simp
      ring
    have e : (-(((2 : ℝ) - 1) / (2 - 1))) = -1 := by norm_num
    have hA : (1 - 0) * 2 - 1 / (1 + t) = (1 + 2 * t) / (1 + t) := by field_simp; ring
    rw [hQ, e, Real.rpow_neg_one, hA, inv_div, div_mul_div_comm,
      show (1 + 2 * t) * (1 + t) = 3⁻¹ * (3 * (1 + 2 * t) * (1 + t)) by ring,
      show (1 + t) * (3 * (1 + 2 * t)) = 3 * (1 + 2 * t) * (1 + t) by ring,
      mul_div_assoc, div_self (mul_ne_zero (mul_ne_zero three_ne_zero hv) hu)]
    norm_num
  · have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).inv (by norm_num)
    convert (h.const_mul 2).const_sub 3 using 1
    · funext t; simp [div_eq_mul_inv]
    · norm_num
  · have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).inv (by norm_num)
    convert h using 1
    · funext t; simp
    · norm_num

/-- Feenstra, (9.32), p. 330: a province's objective, consumer welfare with weight `α`, profits of
state-owned firms with weight `β`, rents `M τ π_m` from multinationals and tariff revenue
`(N_f - M) t d_f`. -/
def chinaObjective (α β U Nh πh M τ πm Nf t df : ℝ) : ℝ :=
  α * U + β * (Nh * πh) + M * τ * πm + (Nf - M) * t * df

/-- Feenstra, (9.33), p. 330: the joint objective `Σᵢ Gᵢ[Mᵢ(τᵢ, t), τᵢ, t]` is additively separable
across provinces (no trade between provinces), so changing province `i`'s tax `τᵢ` moves only
`Gᵢ`: the derivative of the sum in `τᵢ` is that of `Gᵢ`. -/
theorem equation_9_33_separable {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (G : ι → ℝ → ℝ) (τv : ι → ℝ) {g' : ℝ} (h : HasDerivAt (G i) g' (τv i)) :
    HasDerivAt (fun x => ∑ j ∈ s, G j (Function.update τv i x j)) g' (τv i) := by
  have hfun : (fun x => ∑ j ∈ s, G j (Function.update τv i x j)) =
      fun x => G i x + ∑ j ∈ s.erase i, G j (τv j) := by
    funext x
    rw [← Finset.add_sum_erase s _ hi, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]
  exact h.add_const _

/-- Feenstra, p. 331: the first order condition for the profit tax. Write the provincial objective
as `G(M, τ) = H(M) + τ R(M)`, where `R(M) = M π_m` is the multinationals' profit base (τ enters
(9.32) only through the rent `M τ π_m`), so `∂G/∂M = H'(M) + τ R'(M)`. If `τ₀` is a critical
point of `τ ↦ G(M(τ), τ)` and `∂M/∂τ ≠ 0`, then `∂G/∂M = -M π_m/(∂M/∂τ)`. -/
theorem china_foc {H R M : ℝ → ℝ} {τ0 H' R' M' : ℝ} (hH : HasDerivAt H H' (M τ0))
    (hR : HasDerivAt R R' (M τ0)) (hM : HasDerivAt M M' τ0) (hM' : M' ≠ 0)
    (hfoc : HasDerivAt (fun τ => H (M τ) + τ * R (M τ)) 0 τ0) :
    H' + τ0 * R' = -R (M τ0) / M' := by
  have h1 : HasDerivAt (fun τ => H (M τ) + τ * R (M τ))
      (H' * M' + (1 * R (M τ0) + τ0 * (R' * M'))) τ0 :=
    (hH.comp τ0 hM).add ((hasDerivAt_id' τ0).mul (hR.comp τ0 hM))
  have h := h1.unique hfoc
  rw [eq_div_iff hM']
  linarith

/-- Feenstra, p. 331: with `α > 0`, `σ > 1` and `σ > γ > 0`, the coefficient
`η = α(σ - 1)(γ - 1)/(σ - γ)` on the wage premium in (9.34) is positive if `γ > 1` and negative
if `γ < 1` ("of ambiguous sign"); the coefficient `α(σ - 1)` is positive. -/
theorem china_eta_sign {α σ γ : ℝ} (hα : 0 < α) (hσ : 1 < σ) (hσγ : γ < σ) :
    (1 < γ → 0 < α * (σ - 1) * (γ - 1) / (σ - γ)) ∧
    (γ < 1 → α * (σ - 1) * (γ - 1) / (σ - γ) < 0) ∧ 0 < α * (σ - 1) := by
  have h1 : 0 < σ - 1 := by linarith
  have h2 : 0 < σ - γ := by linarith
  refine ⟨fun hγ => div_pos (mul_pos (mul_pos hα h1) (by linarith)) h2,
    fun hγ => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hα h1) (by linarith)) h2,
    mul_pos hα h1⟩

/-- Feenstra, pp. 333–334 and Table 9.2: recovering `α` from the Table 9.1 coefficients
`α(σ - 1)` and `σ`. Weighted TSLS: `3.62/(15.9 - 1) ≈ 0.243` (reported `0.24`); TSLS:
`2.19/(7.4 - 1) ≈ 0.342` (reported `0.34`); `β̂ - α̂ = 1.66 - 0.24 = 1.42`; and
`α̂/β̂ = 0.24/1.66 ≈ 0.145`, about one-seventh (`0.143`). -/
theorem china_table_9_2_alpha :
    (0.24 : ℝ) < 3.62 / (15.9 - 1) ∧ 3.62 / (15.9 - 1) < (0.245 : ℝ) ∧
    (0.34 : ℝ) < 2.19 / (7.4 - 1) ∧ 2.19 / (7.4 - 1) < (0.345 : ℝ) ∧
    (1.66 : ℝ) - 0.24 = 1.42 ∧ |(0.24 : ℝ) / 1.66 - 1 / 7| < 0.003 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [abs_lt]
  constructor <;> norm_num

end Feenstra.PoliticalEconomy
