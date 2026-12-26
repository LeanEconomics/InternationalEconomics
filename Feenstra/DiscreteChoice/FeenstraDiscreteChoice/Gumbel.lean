/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Probability.CDF

/-! # The Gumbel (type-I extreme value) distribution

Feenstra, Appendix B, (B.7)–(B.8), pp. 431–432: the random utility terms of the logit model are iid
"double exponential" (extreme value). Mathlib has no Gumbel distribution, so this module builds it.

* `gumbelCDF x = exp (-exp (-x))` and `gumbelPDF x = exp (-x) * exp (-exp (-x))`;
  `gumbelCDF_hasDerivAt`: the density is the derivative of the CDF; limits `0` and `1`.
* `gumbel_integral_scaled`: `∫ exp (-x) * exp (-(a * exp (-x))) dx = 1 / a` for `a > 0`
  (by the substitution `t = exp (-x)`); `gumbelPDF_integral`: the density integrates to `1`.
* `gumbelMeasure`: the law with density `gumbelPDF` w.r.t. Lebesgue measure;
  `gumbelMeasure_isProbabilityMeasure`, `gumbelMeasure_Iic` and `gumbelMeasure_cdf`: its CDF is
  `gumbelCDF`.
* `gumbelMeasure_map_add_Iic`: the location-shifted law `ε + m` has CDF `exp (-exp (-(t - m)))`.
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology

/-- The standard Gumbel (type-I extreme value) CDF `F(ε) = exp(-e^{-ε})`, Feenstra (B.8), p. 432. -/
noncomputable def gumbelCDF (x : ℝ) : ℝ := exp (-exp (-x))

/-- The standard Gumbel density `f(ε) = e^{-ε} exp(-e^{-ε})`. -/
noncomputable def gumbelPDF (x : ℝ) : ℝ := exp (-x) * exp (-exp (-x))

theorem gumbelCDF_pos (x : ℝ) : 0 < gumbelCDF x := exp_pos _

theorem gumbelPDF_pos (x : ℝ) : 0 < gumbelPDF x := mul_pos (exp_pos _) (exp_pos _)

/-- The Gumbel density is the derivative of the Gumbel CDF. -/
theorem gumbelCDF_hasDerivAt (x : ℝ) : HasDerivAt gumbelCDF (gumbelPDF x) x := by
  have h : HasDerivAt (fun x => exp (-exp (-x))) (exp (-exp (-x)) * (-(exp (-x) * -1))) x :=
    ((hasDerivAt_neg x).exp.neg).exp
  unfold gumbelCDF gumbelPDF
  convert h using 1
  ring

theorem gumbelCDF_tendsto_atBot : Tendsto gumbelCDF atBot (𝓝 0) :=
  tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

theorem gumbelCDF_tendsto_atTop : Tendsto gumbelCDF atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => -exp (-x)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have h2 := (continuous_exp.tendsto 0).comp h
  rw [exp_zero] at h2
  exact h2

/-- Integrability of the scaled kernel `e^{-x} exp(-a e^{-x})`, `a > 0`. -/
theorem gumbel_integrable_scaled {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => exp (-x) * exp (-(a * exp (-x)))) := by
  have h1 : IntegrableOn (fun t : ℝ => exp (-a * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 ha
  have h2 := ((integrable_comp_exp (fun t : ℝ => exp (-a * t))).2 h1).comp_neg
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp [smul_eq_mul, neg_mul]

/-- The key one-dimensional integral: `∫ e^{-x} exp(-a e^{-x}) dx = 1 / a` for `a > 0`. -/
theorem gumbel_integral_scaled {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, exp (-x) * exp (-(a * exp (-x))) = 1 / a := by
  rw [← integral_neg_eq_self]
  have h : (fun x : ℝ => exp (- -x) * exp (-(a * exp (- -x)))) =
      fun x : ℝ => exp x • (fun t : ℝ => exp (-a * t)) (exp x) := by
    funext x
    simp [smul_eq_mul, neg_mul]
  rw [h, integral_comp_exp (fun t : ℝ => exp (-a * t)),
    integral_exp_mul_Ioi (by linarith : -a < 0) 0]
  simp only [mul_zero, exp_zero]
  field_simp

theorem gumbelPDF_eq_scaled (x : ℝ) : gumbelPDF x = exp (-x) * exp (-(1 * exp (-x))) := by
  simp [gumbelPDF]

theorem gumbelPDF_integrable : Integrable gumbelPDF := by
  have h := gumbel_integrable_scaled (a := 1) one_pos
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [gumbelPDF]

/-- The Gumbel density integrates to one. -/
theorem gumbelPDF_integral : ∫ x : ℝ, gumbelPDF x = 1 := by
  simp_rw [gumbelPDF_eq_scaled]
  rw [gumbel_integral_scaled one_pos]
  simp

/-- `∫_{-∞}^t f = F(t)`. -/
theorem gumbelPDF_integral_Iic (t : ℝ) : ∫ x in Iic t, gumbelPDF x = gumbelCDF t := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => gumbelCDF_hasDerivAt x)
    gumbelPDF_integrable.integrableOn gumbelCDF_tendsto_atBot, sub_zero]

/-- The standard Gumbel law on `ℝ`: Lebesgue measure with density `gumbelPDF`. -/
noncomputable def gumbelMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (gumbelPDF x)

/-- The Gumbel law of an interval `(-∞, t]` is `F(t) = exp(-e^{-t})`. -/
theorem gumbelMeasure_Iic (t : ℝ) : gumbelMeasure (Iic t) = ENNReal.ofReal (gumbelCDF t) := by
  rw [gumbelMeasure, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal gumbelPDF_integrable.integrableOn
      (Eventually.of_forall fun x => (gumbelPDF_pos x).le), gumbelPDF_integral_Iic]

theorem gumbelMeasure_univ : gumbelMeasure univ = 1 := by
  rw [gumbelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal gumbelPDF_integrable
      (Eventually.of_forall fun x => (gumbelPDF_pos x).le), gumbelPDF_integral, ENNReal.ofReal_one]

/-- The Gumbel law is a probability measure (its density integrates to one). -/
theorem gumbelMeasure_isProbabilityMeasure : IsProbabilityMeasure gumbelMeasure :=
  ⟨gumbelMeasure_univ⟩

/-- The CDF (in Mathlib's sense) of `gumbelMeasure` is `gumbelCDF`. -/
theorem gumbelMeasure_cdf : ProbabilityTheory.cdf gumbelMeasure = gumbelCDF := by
  have := gumbelMeasure_isProbabilityMeasure
  funext x
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, gumbelMeasure_Iic,
    ENNReal.toReal_ofReal (gumbelCDF_pos x).le]

/-- The Gumbel law with location `m` (the law of `ε + m`) has CDF `exp(-e^{-(t - m)})`. -/
theorem gumbelMeasure_map_add_Iic (m t : ℝ) :
    (gumbelMeasure.map fun x => x + m) (Iic t) = ENNReal.ofReal (exp (-exp (-(t - m)))) := by
  rw [Measure.map_apply (measurable_add_const m) measurableSet_Iic, preimage_add_const_Iic,
    gumbelMeasure_Iic, gumbelCDF]

end Feenstra.DiscreteChoice
