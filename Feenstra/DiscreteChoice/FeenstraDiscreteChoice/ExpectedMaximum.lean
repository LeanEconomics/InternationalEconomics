/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.LogitProbability
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! # Expected maximum utility in the logit model

Feenstra, Appendix B, Theorem 1 and (B.5), p. 431: `G = ln H(e^{u})` is the expected maximum
utility "up to a constant". For the logit `H(x) = Σ x_j` the constant is Euler's `γ`.

* `gumbel_integral_log_mul_exp_neg`: `∫_0^∞ ln t · e^{-t} dt = -γ` (the value `Γ'(1) = -γ`,
  from Mathlib's `Complex.hasDerivAt_GammaIntegral` and `Complex.hasDerivAt_Gamma_one`).
* `gumbelMean`: the standard Gumbel law has mean `γ` (substitution `t = e^{-x}`);
  `gumbelMeasure_integrable_id`.
* `logitMax V ε = max_k (V k + ε k)`; `logitMax_law`: under iid Gumbel errors the maximum is
  Gumbel with location `ln Σ_k e^{V_k}`.
* `expectedMaximum_logit`: `E[max_k (V_k + ε_k)] = ln Σ_k e^{V_k} + γ`.
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology

/-- `Γ'(1) = -γ` as an integral: `∫_0^∞ ln t · e^{-t} dt = -γ`. -/
theorem gumbel_integral_log_mul_exp_neg :
    ∫ t in Ioi (0 : ℝ), log t * exp (-t) = -eulerMascheroniConstant := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have hev : Complex.Gamma =ᶠ[𝓝 1] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have h2 := Complex.hasDerivAt_Gamma_one.congr_of_eventuallyEq hev.symm
  have h3 := h2.unique h1
  simp only [sub_self, Complex.cpow_zero, one_mul] at h3
  have h4 : (∫ t in Ioi (0 : ℝ), ((log t : ℂ) * (exp (-t) : ℂ))) =
      ((∫ t in Ioi (0 : ℝ), log t * exp (-t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp
  rw [h4] at h3
  exact_mod_cast h3.symm

/-- The Gumbel density times `x` integrates to `γ`. -/
theorem gumbelPDF_mul_id_integral : ∫ x : ℝ, gumbelPDF x * x = eulerMascheroniConstant := by
  rw [← integral_neg_eq_self]
  have h : (fun x : ℝ => gumbelPDF (-x) * -x) =
      fun x : ℝ => exp x • (fun t : ℝ => -(log t * exp (-t))) (exp x) := by
    funext x
    simp only [gumbelPDF, neg_neg, smul_eq_mul, log_exp]
    ring
  rw [h, integral_comp_exp (fun t : ℝ => -(log t * exp (-t))), integral_neg,
    gumbel_integral_log_mul_exp_neg, neg_neg]

theorem gumbelMeasure_integral_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂gumbelMeasure = ∫ x, gumbelPDF x * f x := by
  rw [gumbelMeasure, integral_withDensity_eq_integral_toReal_smul
    gumbelPDF_continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => by simp)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (gumbelPDF_pos x).le]

/-- The mean of the standard Gumbel law is Euler's constant `γ`. -/
theorem gumbelMean : ∫ x, x ∂gumbelMeasure = eulerMascheroniConstant := by
  rw [gumbelMeasure_integral_eq, gumbelPDF_mul_id_integral]

/-- The identity is integrable under the Gumbel law (its integral `γ` is nonzero). -/
theorem gumbelMeasure_integrable_id : Integrable (fun x : ℝ => x) gumbelMeasure := by
  by_contra h
  have h0 := integral_undef h
  rw [gumbelMean] at h0
  have := one_half_lt_eulerMascheroniConstant
  linarith

/-- The maximum utility `max_k (V_k + ε_k)` over alternatives `Fin (n + 1)`. -/
noncomputable def logitMax {n : ℕ} (V : Fin (n + 1) → ℝ) (ε : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => V k + ε k

theorem logitMax_measurable {n : ℕ} (V : Fin (n + 1) → ℝ) : Measurable (logitMax V) := by
  have h := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (f := fun k (ε : Fin (n + 1) → ℝ) => V k + ε k)
    (fun k _ => measurable_const.add (measurable_pi_apply k))
  convert h using 1
  funext ε
  simp [logitMax, Finset.sup'_apply]

theorem logitMax_preimage_Iic {n : ℕ} (V : Fin (n + 1) → ℝ) (t : ℝ) :
    logitMax V ⁻¹' Iic t = Set.pi univ fun k => Iic (t - V k) := by
  ext ε
  simp only [mem_preimage, mem_Iic, logitMax, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
    Set.mem_pi, Set.mem_univ]
  exact forall_congr' fun k => by constructor <;> intro h <;> linarith

/-- Under iid Gumbel errors the maximum utility is Gumbel with location `ln Σ_k e^{V_k}`. -/
theorem logitMax_law {n : ℕ} (V : Fin (n + 1) → ℝ) :
    (gumbelPi n).map (logitMax V) =
      gumbelMeasure.map fun x => x + log (∑ k, exp (V k)) := by
  have := gumbelPi_isProbabilityMeasure n
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (logitMax_measurable V) measurableSet_Iic, logitMax_preimage_Iic,
    gumbelPi, equation_B_8, gumbelMeasure_map_add_Iic]
  congr 3
  have hS : 0 < ∑ k, exp (V k) := Finset.sum_pos (fun k _ => exp_pos _) Finset.univ_nonempty
  rw [neg_sub, exp_sub, exp_log hS, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_sub, exp_sub]

/-- **Expected maximum utility** (Theorem 1, (B.5), with the constant made explicit), logit case:
with iid Gumbel errors, `E[max_k (V_k + ε_k)] = ln Σ_k e^{V_k} + γ`. -/
theorem expectedMaximum_logit {n : ℕ} (V : Fin (n + 1) → ℝ) :
    ∫ ε, logitMax V ε ∂gumbelPi n = log (∑ k, exp (V k)) + eulerMascheroniConstant := by
  have := gumbelMeasure_isProbabilityMeasure
  rw [show (∫ ε, logitMax V ε ∂gumbelPi n) = ∫ x, x ∂((gumbelPi n).map (logitMax V)) from
      (integral_map (logitMax_measurable V).aemeasurable aestronglyMeasurable_id).symm,
    logitMax_law, integral_map (measurable_add_const _).aemeasurable
      (aestronglyMeasurable_id (α := ℝ)) (f := fun x : ℝ => x),
    integral_add gumbelMeasure_integrable_id (integrable_const _), gumbelMean]
  simp [add_comm]

end Feenstra.DiscreteChoice
