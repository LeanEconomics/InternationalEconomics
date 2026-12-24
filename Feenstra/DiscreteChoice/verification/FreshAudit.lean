import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import RealExchangeRate.CESIndex
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Logit choice probabilities from iid Gumbel errors

Feenstra, Appendix B, (B.1)–(B.2), (B.8)–(B.9), pp. 429–432. Alternatives are indexed by
`Fin (n + 1)`; the random utility of `k` is `V k + ε k` with `ε` drawn from the joint law
`gumbelPi n = Measure.pi (fun _ => gumbelMeasure)` (iid standard Gumbel).

* `equation_B_8`: the joint CDF of iid Gumbels is `∏ exp(-e^{-ε_k}) = exp(-Σ e^{-ε_k})`.
* `logitChoiceEvent V j`: the event (B.2) that `j` has the highest utility.
* `logitChoice_lintegral`: independence turns the probability into the one-dimensional integral
  `∫ ∏_{k ≠ j} F(V_j - V_k + ε) dF(ε)` (via `measurePreserving_piFinSuccAbove` and Fubini).
* `logitChoice_integral_formula`: the same as a real integral `∫ f(ε) ∏_{k≠j} F(V_j - V_k + ε) dε`.
* `logitChoiceProbability` (the logit theorem, (B.9)):
  `P(V_j + ε_j ≥ V_k + ε_k ∀ k) = e^{V_j} / Σ_k e^{V_k}`; `logitChoiceProbability_real`.
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter

/-- The joint law of `n + 1` iid standard Gumbel errors `(ε_0, …, ε_n)`. -/
noncomputable def gumbelPi (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ => gumbelMeasure

theorem gumbelPi_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (gumbelPi n) := by
  have := gumbelMeasure_isProbabilityMeasure
  unfold gumbelPi
  infer_instance

theorem gumbelPDF_continuous : Continuous gumbelPDF := by
  unfold gumbelPDF
  fun_prop

theorem gumbelCDF_continuous : Continuous gumbelCDF := by
  unfold gumbelCDF
  fun_prop

/-- Feenstra (B.8), p. 432: with `H(x) = Σ x_j` (B.7), the joint CDF of the errors is the product
of `N` Gumbel CDFs, `F(ε) = ∏ exp(-e^{-ε_j}) = exp(-Σ e^{-ε_j})`: the iid Gumbel joint law has
exactly this CDF. -/
theorem equation_B_8 {ι : Type*} [Fintype ι] (ε : ι → ℝ) :
    (Measure.pi fun _ : ι => gumbelMeasure) (Set.pi univ fun k => Iic (ε k)) =
      ENNReal.ofReal (exp (-∑ k, exp (-ε k))) := by
  have := gumbelMeasure_isProbabilityMeasure
  rw [Measure.pi_pi]
  simp_rw [gumbelMeasure_Iic]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (gumbelCDF_pos _).le), ← Finset.sum_neg_distrib,
    Real.exp_sum]
  rfl

/-- The choice event (B.2): alternative `j` gives the (weakly) highest utility `V k + ε k`. -/
def logitChoiceEvent {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {ε | ∀ k, V k + ε k ≤ V j + ε j}

/-- The choice event in the coordinates `(ε_j, (ε_k)_{k ≠ j})`. -/
def logitChoiceEventSplit {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Set (ℝ × (Fin n → ℝ)) :=
  {p | ∀ m, p.2 m ≤ V j - V (j.succAbove m) + p.1}

theorem logitChoiceEventSplit_measurableSet {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (logitChoiceEventSplit V j) := by
  unfold logitChoiceEventSplit
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun m =>
    measurableSet_le ((measurable_pi_apply m).comp measurable_snd)
      (measurable_const.add measurable_fst)

theorem logitChoice_piFinSuccAbove_apply {n : ℕ} (j : Fin (n + 1)) (ε : Fin (n + 1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j ε = (ε j, fun m => ε (j.succAbove m)) :=
  rfl

theorem logitChoiceEvent_eq_preimage {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    logitChoiceEvent V j =
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j ⁻¹' logitChoiceEventSplit V j := by
  ext ε
  simp only [logitChoiceEvent, logitChoiceEventSplit, mem_ofPred_eq, mem_preimage,
    logitChoice_piFinSuccAbove_apply]
  rw [Fin.forall_iff_succAbove j]
  constructor
  · rintro ⟨-, h⟩ m
    have := h m
    linarith
  · intro h
    refine ⟨le_rfl, fun m => ?_⟩
    have := h m
    linarith

/-- Independence reduces the choice probability to a one-dimensional integral over `ε_j` of the
product of the other Gumbel CDFs. -/
theorem logitChoice_lintegral {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gumbelPi n (logitChoiceEvent V j) =
      ∫⁻ x, ∏ m : Fin n, gumbelMeasure (Iic (V j - V (j.succAbove m) + x)) ∂gumbelMeasure := by
  have := gumbelMeasure_isProbabilityMeasure
  rw [logitChoiceEvent_eq_preimage, gumbelPi,
    (measurePreserving_piFinSuccAbove (fun _ => gumbelMeasure) j).measure_preimage
      (logitChoiceEventSplit_measurableSet V j).nullMeasurableSet,
    Measure.prod_apply (logitChoiceEventSplit_measurableSet V j)]
  refine lintegral_congr fun x => ?_
  have hx : Prod.mk x ⁻¹' logitChoiceEventSplit V j =
      Set.pi univ fun m => Iic (V j - V (j.succAbove m) + x) := by
    ext y
    simp [logitChoiceEventSplit, Pi.le_def]
  rw [hx, Measure.pi_pi]

/-- The integrand `f(x) ∏_{k ≠ j} F(V_j - V_k + x)` is the scaled kernel with
`a = 1 + Σ_{k ≠ j} e^{V_k - V_j}`. -/
theorem logitChoice_integrand_eq {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (x : ℝ) :
    gumbelPDF x * ∏ m : Fin n, gumbelCDF (V j - V (j.succAbove m) + x) =
      exp (-x) * exp (-((1 + ∑ m : Fin n, exp (V (j.succAbove m) - V j)) * exp (-x))) := by
  unfold gumbelPDF gumbelCDF
  rw [← Real.exp_sum, mul_assoc, ← exp_add]
  congr 2
  rw [add_mul, one_mul, Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← exp_add]
  congr 2
  ring

theorem logitChoice_scale_pos {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    0 < 1 + ∑ m : Fin n, exp (V (j.succAbove m) - V j) := by
  have : 0 ≤ ∑ m : Fin n, exp (V (j.succAbove m) - V j) :=
    Finset.sum_nonneg fun m _ => (exp_pos _).le
  linarith

theorem logitChoice_scale_inv {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    1 / (1 + ∑ m : Fin n, exp (V (j.succAbove m) - V j)) = exp (V j) / ∑ k, exp (V k) := by
  rw [Fin.sum_univ_succAbove (fun k => exp (V k)) j]
  have h1 : (1 + ∑ m : Fin n, exp (V (j.succAbove m) - V j)) * exp (V j) =
      exp (V j) + ∑ m : Fin n, exp (V (j.succAbove m)) := by
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← exp_add]
    congr 1
    ring
  rw [← h1]
  have := exp_pos (V j)
  have := logitChoice_scale_pos V j
  field_simp

theorem logitChoice_integrand_integrable {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Integrable fun x => gumbelPDF x * ∏ m : Fin n, gumbelCDF (V j - V (j.succAbove m) + x) := by
  simp_rw [logitChoice_integrand_eq]
  exact gumbel_integrable_scaled (logitChoice_scale_pos V j)

/-- The choice probability as the real integral `∫ f(ε) ∏_{k≠j} F(V_j - V_k + ε) dε`. -/
theorem logitChoice_integral_formula {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gumbelPi n (logitChoiceEvent V j) =
      ENNReal.ofReal (∫ x, gumbelPDF x * ∏ m : Fin n, gumbelCDF (V j - V (j.succAbove m) + x)) := by
  rw [logitChoice_lintegral]
  simp_rw [gumbelMeasure_Iic]
  have hm : Measurable fun x =>
      ∏ m : Fin n, ENNReal.ofReal (gumbelCDF (V j - V (j.succAbove m) + x)) :=
    Finset.measurable_prod _ fun m _ =>
      (gumbelCDF_continuous.measurable.comp (measurable_const.add measurable_id)).ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal (logitChoice_integrand_integrable V j)
    (Eventually.of_forall fun x => mul_nonneg (gumbelPDF_pos x).le
      (Finset.prod_nonneg fun m _ => (gumbelCDF_pos _).le)),
    gumbelMeasure, lintegral_withDensity_eq_lintegral_mul _
      (gumbelPDF_continuous.measurable.ennreal_ofReal)
      hm]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun m _ => (gumbelCDF_pos _).le),
    ← ENNReal.ofReal_mul (gumbelPDF_pos x).le]

/-- **The logit theorem**, Feenstra (B.9), p. 432 (the iid Gumbel case of Theorem 1): if
`ε_0, …, ε_n` are iid standard Gumbel, the probability that `j` maximises `V_k + ε_k` is
`e^{V_j} / Σ_k e^{V_k}`. -/
theorem logitChoiceProbability {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gumbelPi n (logitChoiceEvent V j) = ENNReal.ofReal (exp (V j) / ∑ k, exp (V k)) := by
  rw [logitChoice_integral_formula]
  simp_rw [logitChoice_integrand_eq]
  rw [gumbel_integral_scaled (logitChoice_scale_pos V j), logitChoice_scale_inv]

/-- The logit theorem with the probability as a real number. -/
theorem logitChoiceProbability_real {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (gumbelPi n).real (logitChoiceEvent V j) = exp (V j) / ∑ k, exp (V k) := by
  rw [measureReal_def, logitChoiceProbability,
    ENNReal.toReal_ofReal (div_pos (exp_pos _) (Finset.sum_pos (fun k _ => exp_pos _)
      Finset.univ_nonempty)).le]

/-- Feenstra (B.2), p. 430: the choice event, written as `ε_j - ε_k ≥ u_k - u_j` for all `k`. -/
theorem equation_B_2 {n : ℕ} (V : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    logitChoiceEvent V j = {ε | ∀ k, V k - V j ≤ ε j - ε k} := by
  ext ε
  simp only [logitChoiceEvent, mem_ofPred_eq]
  exact forall_congr' fun k => by constructor <;> intro h <;> linarith

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # McFadden's generalised extreme value theorem (Theorem 1)

Feenstra, Appendix B, Theorem 1 (McFadden 1978, 1981), (B.4)–(B.6) and (B.5′), pp. 430–431.

* `gevCDF H ε = exp(-H(e^{-ε}))` (B.4) and `gevG H u = ln H(e^{u})` (B.5); `gevHomogeneous`
  (condition (i)), `gevUnbounded` (condition (ii)), `gevFirstOrderSign` (condition (iii) for
  `k = 1`).
* `gevPartial_homogeneous_zero`: under (i) the partials of `H` are homogeneous of degree zero.
* `gevG_hasDerivAt`: `∂G/∂u_j = e^{u_j} H_j(e^{u}) / H(e^{u})`.
* `gevCDF_hasDerivAt_coord`: the `j`-th partial of `F` is `gevDensityJ`
  `= F(ε) H_j(e^{-ε}) e^{-ε_j}`.
* `gev_diagonal_integral`: `∫ ∂_j F(t + u_j - u_1, …, t + u_j - u_N) dt = e^{u_j}H_j(e^u)/H(e^u)`.
* **Theorem 1, (B.6)** `mcfadden_choiceProbability`: if the choice probability is the diagonal
  integral of the `j`-th partial of `F` (the standard formula for a law with CDF `F`; taken as a
  hypothesis), then `P_j = ∂G/∂u_j`. `mcfadden_logit_instance`: the hypothesis holds for the iid
  Gumbel law (`gumbelPi`), so the theorem is not vacuous; `mcfadden_logit` is (B.6) for it.
* `mcfadden_choiceProbabilities_sum_one`: Euler's theorem gives `Σ_j ∂G/∂u_j = 1`.
* `gevG_add_const`: `G(u + c) = G(u) + c`; `equation_B_5_prime`: `G̃ = y + ln H(e^{β'z-αp+ξ})`;
  `gev_roy_identity`: `∂G̃/∂y = 1`, `∂G̃/∂p_j = -α ∂G/∂u_j`, so with `α = 1`,
  `P_j = -(∂G̃/∂p_j)/(∂G̃/∂y)` (Roy's identity at the aggregate level).
* `mcfadden_expectedUtility_logit`: for the logit, `E max_k (u_k + ε_k) = G(u) + γ` (the constant
  of (B.5) is Euler's `γ`).
* Logit generator (B.7): `gevLogitH`; `gevLogitH_homogeneous`, `gevLogitH_unbounded`,
  `gevLogitH_firstOrderSign`, `equation_B_7_B_8` (`F` is the product of Gumbel CDFs).
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology Function

variable {ι : Type*}

/-- The generalised extreme value CDF, Feenstra (B.4): `F(ε) = exp[-H(e^{-ε_1}, …, e^{-ε_N})]`. -/
noncomputable def gevCDF (H : (ι → ℝ) → ℝ) (ε : ι → ℝ) : ℝ :=
  exp (-H fun k => exp (-ε k))

/-- The aggregate utility function, Feenstra (B.5): `G(u) = ln H(e^{u_1}, …, e^{u_N})`. -/
noncomputable def gevG (H : (ι → ℝ) → ℝ) (u : ι → ℝ) : ℝ :=
  log (H fun k => exp (u k))

/-- Condition (i) of Theorem 1: `H` is homogeneous of degree one (on the positive orthant). -/
def gevHomogeneous (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ k, 0 < x k) → ∀ c : ℝ, 0 < c → H (c • x) = c * H x

/-- Condition (ii) of Theorem 1: `H → ∞` as any one argument tends to infinity. -/
def gevUnbounded [DecidableEq ι] (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ k, 0 < x k) → ∀ j, Tendsto (fun t => H (update x j t)) atTop atTop

/-- Condition (iii) of Theorem 1 for `k = 1`: `H_j` is the `j`-th partial derivative of `H` on the
positive orthant and is nonnegative. -/
def gevFirstOrderSign [DecidableEq ι] (H : (ι → ℝ) → ℝ) (Hj : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ k, 0 < x k) → ∀ j,
    HasDerivAt (fun t => H (update x j t)) (Hj j x) (x j) ∧ 0 ≤ Hj j x

/-- The `j`-th partial derivative of the GEV CDF: `F(ε) H_j(e^{-ε}) e^{-ε_j}`. -/
noncomputable def gevDensityJ (H : (ι → ℝ) → ℝ) (Hj : (ι → ℝ) → ℝ) (j : ι) (ε : ι → ℝ) : ℝ :=
  gevCDF H ε * Hj (fun k => exp (-ε k)) * exp (-ε j)

theorem gev_update_smul [DecidableEq ι] (x : ι → ℝ) (j : ι) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    update (c • x) j t = c • update x j (t / c) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [mul_div_cancel₀ t hc]
  · simp [hk]

theorem gev_update_pos [DecidableEq ι] {x : ι → ℝ} (hx : ∀ k, 0 < x k) (j : ι) {t : ℝ}
    (ht : 0 < t) :
    ∀ k, 0 < update x j t k := by
  intro k
  by_cases hk : k = j
  · subst hk
    simpa using ht
  · simpa [hk] using hx k

/-- Under (i), the partial derivatives of `H` are homogeneous of degree zero. -/
theorem gevPartial_homogeneous_zero [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    {x : ι → ℝ} (hx : ∀ k, 0 < x k) {c : ℝ} (hc : 0 < c) : Hj (c • x) = Hj x := by
  have hcx : ∀ k, 0 < (c • x) k := fun k => by simpa using mul_pos hc (hx k)
  have h1 := hder (c • x) hcx
  have hdiv : HasDerivAt (fun t : ℝ => t / c) (1 / c) (c * x j) := by
    simpa using (hasDerivAt_id (c * x j)).div_const c
  have h2 : HasDerivAt (fun t => c * H (update x j (t / c))) (c * (Hj x * (1 / c))) (c * x j) :=
    (HasDerivAt.comp_of_eq (c * x j) (hder x hx) hdiv (by field_simp)).const_mul c
  have hev : (fun t => H (update (c • x) j t)) =ᶠ[𝓝 (c * x j)]
      fun t => c * H (update x j (t / c)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (mul_pos hc (hx j) : (0 : ℝ) < c * x j)] with t ht
    rw [gev_update_smul x j hc.ne', hhom _ (gev_update_pos hx j (div_pos ht hc)) c hc]
  have h3 := h2.congr_of_eventuallyEq hev
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1.unique h3]
  field_simp

theorem gev_exp_update [DecidableEq ι] (u : ι → ℝ) (j : ι) (t : ℝ) :
    (fun k => exp (update u j t k)) = update (fun k => exp (u k)) j (exp t) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- The gradient of the aggregate utility: `∂G/∂u_j = e^{u_j} H_j(e^{u}) / H(e^{u})`. -/
theorem gevG_hasDerivAt [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι} (u : ι → ℝ)
    (hder : HasDerivAt (fun t => H (update (fun k => exp (u k)) j t)) (Hj fun k => exp (u k))
      (exp (u j)))
    (hpos : 0 < H fun k => exp (u k)) :
    HasDerivAt (fun t => gevG H (update u j t))
      (exp (u j) * Hj (fun k => exp (u k)) / H fun k => exp (u k)) (u j) := by
  have h1 : HasDerivAt (fun t => H (update (fun k => exp (u k)) j (exp t)))
      (Hj (fun k => exp (u k)) * exp (u j)) (u j) := hder.comp (u j) (hasDerivAt_exp (u j))
  have h2 : H (update (fun k => exp (u k)) j (exp (u j))) = H fun k => exp (u k) := by simp
  have h3 := h1.log (by rw [h2]; exact hpos.ne')
  simp only [gevG, gev_exp_update]
  convert h3 using 1
  rw [h2]
  ring

/-- The `j`-th partial derivative of `F = exp(-H(e^{-ε}))` is `F(ε) H_j(e^{-ε}) e^{-ε_j}`. -/
theorem gevCDF_hasDerivAt_coord [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (ε : ι → ℝ)
    (hder : HasDerivAt (fun t => H (update (fun k => exp (-ε k)) j t)) (Hj fun k => exp (-ε k))
      (exp (-ε j))) :
    HasDerivAt (fun t => gevCDF H (update ε j t)) (gevDensityJ H Hj j ε) (ε j) := by
  have hneg : ∀ t, update (fun k => exp (-ε k)) j (exp (-t)) =
      fun k => exp (-update ε j t k) := by
    intro t
    ext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  have h0 := hder.comp (ε j) (hasDerivAt_neg (ε j)).exp
  have h1 : HasDerivAt (fun t => H fun k => exp (-update ε j t k))
      (Hj (fun k => exp (-ε k)) * (exp (-ε j) * -1)) (ε j) := by
    convert h0 using 1
    funext t
    simp only [comp_apply]
    rw [← hneg t]
  have h2 := h1.neg.exp
  unfold gevCDF gevDensityJ
  convert h2 using 1
  simp only [Pi.neg_apply, update_eq_self, gevCDF]
  ring

/-- The diagonal integral of the `j`-th partial of `F`:
`∫ ∂_j F(t + u_j - u_1, …, t + u_j - u_N) dt = e^{u_j} H_j(e^{u}) / H(e^{u})`. -/
theorem gev_diagonal_integral [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    (u : ι → ℝ) (hpos : 0 < H fun k => exp (u k)) :
    ∫ t, gevDensityJ H Hj j (fun k => t + u j - u k) =
      exp (u j) * Hj (fun k => exp (u k)) / H fun k => exp (u k) := by
  have hxu : ∀ k, 0 < (fun k => exp (u k)) k := fun k => exp_pos _
  set a := exp (-u j) * H (fun k => exp (u k)) with ha
  have hapos : 0 < a := mul_pos (exp_pos _) hpos
  have hpt : ∀ t : ℝ, gevDensityJ H Hj j (fun k => t + u j - u k) =
      Hj (fun k => exp (u k)) * (exp (-t) * exp (-(a * exp (-t)))) := by
    intro t
    have hsm : (fun k => exp (-(t + u j - u k))) = exp (-t - u j) • fun k => exp (u k) := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, ← exp_add]
      congr 1
      ring
    unfold gevDensityJ gevCDF
    simp only []
    rw [hsm, hhom _ hxu _ (exp_pos _), gevPartial_homogeneous_zero hhom hder hxu (exp_pos _)]
    have he : exp (-t - u j) = exp (-t) * exp (-u j) := by rw [← exp_add]; ring_nf
    rw [he, ha]
    have : -(t + u j - u j) = -t := by ring
    rw [this]
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, gumbel_integral_scaled hapos, ha, exp_neg]
  field_simp

/-- **Theorem 1 (McFadden 1978, 1981)**, Feenstra (B.6), p. 431: for `H` homogeneous of degree
one (i) with partial derivatives `H_j`, if the choice probability `P_j` of (B.2) is given by the
diagonal integral of `∂_j F` (the formula valid for any law with CDF `F` of (B.4) and a density;
this is the hypothesis `hP`), then `P_j = ∂G/∂u_j` with `G = ln H(e^{u})` of (B.5). -/
theorem mcfadden_choiceProbability [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    (u : ι → ℝ) (hpos : 0 < H fun k => exp (u k)) {P : ℝ}
    (hP : P = ∫ t, gevDensityJ H Hj j (fun k => t + u j - u k)) :
    HasDerivAt (fun t => gevG H (update u j t)) P (u j) := by
  rw [hP, gev_diagonal_integral hhom hder u hpos]
  exact gevG_hasDerivAt u (hder _ fun k => exp_pos _) hpos

/-- Euler's theorem for `H`: the choice probabilities `e^{u_j}H_j(e^u)/H(e^u)` sum to one. -/
theorem mcfadden_choiceProbabilities_sum_one [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    {Hj : ι → (ι → ℝ) → ℝ}
    (hhom : gevHomogeneous H) (u : ι → ℝ) (hpos : 0 < H fun k => exp (u k))
    {L : (ι → ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt H L fun k => exp (u k))
    (hHj : ∀ j, Hj j (fun k => exp (u k)) = L (Pi.single j 1)) :
    ∑ j, exp (u j) * Hj j (fun k => exp (u k)) / H (fun k => exp (u k)) = 1 := by
  set x : ι → ℝ := fun k => exp (u k) with hx
  have hxpos : ∀ k, 0 < x k := fun k => exp_pos _
  have h1 : HasDerivAt (fun c : ℝ => H (c • x)) (L x) 1 := by
    have hs : HasDerivAt (fun c : ℝ => c • x) ((1 : ℝ) • x) 1 := (hasDerivAt_id 1).smul_const x
    rw [one_smul] at hs
    have hL' : HasFDerivAt H L ((1 : ℝ) • x) := by rw [one_smul]; exact hL
    exact hL'.comp_hasDerivAt (1 : ℝ) hs
  have h2 : HasDerivAt (fun c : ℝ => c * H x) (H x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (H x)
  have hev : (fun c : ℝ => H (c • x)) =ᶠ[𝓝 1] fun c => c * H x := by
    filter_upwards [isOpen_Ioi.mem_nhds (one_pos : (0 : ℝ) < 1)] with c hc
    exact hhom x hxpos c hc
  have h3 : L x = H x := h1.unique (h2.congr_of_eventuallyEq hev)
  have h4 : L x = ∑ j, x j * L (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum, map_smul]
  rw [← Finset.sum_div]
  simp_rw [hHj]
  rw [div_eq_one_iff_eq hpos.ne', ← h3, h4]

/-- Translation: `G(u_1 + c, …, u_N + c) = G(u) + c`, by the linear homogeneity of `H`. -/
theorem gevG_add_const {H : (ι → ℝ) → ℝ} (hhom : gevHomogeneous H) (u : ι → ℝ)
    (hpos : 0 < H fun k => exp (u k)) (c : ℝ) :
    gevG H (fun k => u k + c) = gevG H u + c := by
  unfold gevG
  have : (fun k => exp (u k + c)) = exp c • fun k => exp (u k) := by
    ext k
    simp [exp_add, mul_comm]
  rw [this, hhom _ (fun k => exp_pos _) _ (exp_pos _), log_mul (exp_pos _).ne' hpos.ne', log_exp,
    add_comm]

/-- Berry's linear utility (B.3): `u_j = y + β'z_j - αp_j + ξ_j`. -/
noncomputable def gevBerryUtility {m : ℕ} (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (j : ι) : ℝ :=
  y + ∑ l, β l * z j l - α * p j + ξ j

/-- The transformed aggregate utility `G̃(p, z, y) = G(u(p, z, y))` of (B.5′). -/
noncomputable def gevGTilde {m : ℕ} (H : (ι → ℝ) → ℝ) (β : Fin m → ℝ) (α : ℝ)
    (z : ι → Fin m → ℝ) (ξ : ι → ℝ) (p : ι → ℝ) (y : ℝ) : ℝ :=
  gevG H (gevBerryUtility β α y z p ξ)

/-- Feenstra (B.5′), p. 431: `G̃ = y + ln H(e^{β'z_1 - αp_1 + ξ_1}, …)`. -/
theorem equation_B_5_prime {m : ℕ} {H : (ι → ℝ) → ℝ} (hhom : gevHomogeneous H)
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ)
    (hpos : 0 < H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)) :
    gevGTilde H β α z ξ p y = y + log (H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)) := by
  have h := gevG_add_const hhom (fun k => ∑ l, β l * z k l - α * p k + ξ k) hpos y
  unfold gevGTilde gevBerryUtility
  have he : (fun j => y + ∑ l, β l * z j l - α * p j + ξ j) =
      fun k => (∑ l, β l * z k l - α * p k + ξ k) + y := by
    funext j
    ring
  rw [he, h, gevG, add_comm]

/-- Roy's identity at the aggregate level, Feenstra p. 431: `∂G̃/∂y = 1` and
`∂G̃/∂p_j = -α ∂G/∂u_j`. -/
theorem gev_roy_identity [DecidableEq ι] {m : ℕ} {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ)
    (hposall : ∀ v : ι → ℝ, 0 < H fun k => exp (v k)) :
    HasDerivAt (fun y' => gevGTilde H β α z ξ p y') 1 y ∧
      HasDerivAt (fun q => gevGTilde H β α z ξ (update p j q) y)
        (-α * (exp (gevBerryUtility β α y z p ξ j) *
          Hj (fun k => exp (gevBerryUtility β α y z p ξ k)) /
            H fun k => exp (gevBerryUtility β α y z p ξ k))) (p j) := by
  constructor
  · have h : (fun y' => gevGTilde H β α z ξ p y') =
        fun y' => y' + log (H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)) := by
      funext y'
      exact equation_B_5_prime hhom β α y' z p ξ (hposall _)
    rw [h]
    simpa using (hasDerivAt_id y).add_const
      (log (H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)))
  · set u := gevBerryUtility β α y z p ξ with hu
    have hG := gevG_hasDerivAt u (hder _ fun k => exp_pos _) (hposall u)
    have hlin : HasDerivAt (fun q => u j + (-α) * (q - p j)) (-α) (p j) := by
      have := (((hasDerivAt_id (p j)).sub_const (p j)).const_mul (-α)).const_add (u j)
      simpa using this
    have hcomp := HasDerivAt.comp_of_eq (p j) hG hlin (by simp)
    have heq : (fun q => gevGTilde H β α z ξ (update p j q) y) =
        (fun t => gevG H (update u j t)) ∘ fun q => u j + (-α) * (q - p j) := by
      funext q
      simp only [comp_apply, gevGTilde]
      congr 1
      ext k
      by_cases hk : k = j
      · subst hk
        simp [hu, gevBerryUtility]
        ring
      · simp [hu, gevBerryUtility, hk]
    rw [heq]
    convert hcomp using 1
    ring

/-- The logit generator (B.7): `H(x) = Σ_j x_j`. -/
def gevLogitH [Fintype ι] (x : ι → ℝ) : ℝ := ∑ k, x k

theorem gevLogitH_homogeneous [Fintype ι] : gevHomogeneous (ι := ι) gevLogitH := by
  intro x _ c _
  simp [gevLogitH, Finset.mul_sum]

theorem gevLogitH_hasDerivAt [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevLogitH (update x j t)) 1 (x j) := by
  have h : (fun t => gevLogitH (update x j t)) = fun t => t + ∑ k ∈ Finset.univ.erase j, x k := by
    funext t
    unfold gevLogitH
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [h]
  simpa using (hasDerivAt_id (x j)).add_const (∑ k ∈ Finset.univ.erase j, x k)

/-- Condition (iii), first order, for the logit generator: `H_j = 1 ≥ 0`. -/
theorem gevLogitH_firstOrderSign [Fintype ι] [DecidableEq ι] :
    gevFirstOrderSign (ι := ι) gevLogitH fun _ _ => 1 :=
  fun x _ j => ⟨gevLogitH_hasDerivAt x j, zero_le_one⟩

/-- Condition (ii) for the logit generator. -/
theorem gevLogitH_unbounded [Fintype ι] [DecidableEq ι] : gevUnbounded (ι := ι) gevLogitH := by
  intro x _ j
  have h : (fun t => gevLogitH (update x j t)) = fun t => t + ∑ k ∈ Finset.univ.erase j, x k := by
    funext t
    unfold gevLogitH
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [h]
  exact tendsto_atTop_add_const_right _ _ tendsto_id

/-- Feenstra (B.7)–(B.8), p. 432: with the logit generator, `F` of (B.4) is the product of the
Gumbel CDFs, `F(ε) = ∏_j exp(-e^{-ε_j})`. -/
theorem equation_B_7_B_8 [Fintype ι] (ε : ι → ℝ) : gevCDF gevLogitH ε = ∏ k, gumbelCDF (ε k) := by
  unfold gevCDF gevLogitH gumbelCDF
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

/-- Non-vacuity of the hypothesis of `mcfadden_choiceProbability`: for iid Gumbel errors (the joint
law `gumbelPi n`, whose CDF is `gevCDF gevLogitH`), the choice probability equals the diagonal
integral of `∂_j F`. -/
theorem mcfadden_logit_instance {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (gumbelPi n).real (logitChoiceEvent u j) =
      ∫ t, gevDensityJ gevLogitH (fun _ => 1) j (fun k => t + u j - u k) := by
  rw [logitChoiceProbability_real, gev_diagonal_integral gevLogitH_homogeneous
    (fun x _ => gevLogitH_hasDerivAt x j) u
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)]
  simp [gevLogitH]

/-- Theorem 1 (B.6) for the logit: the Gumbel choice probability is `∂G/∂u_j` with
`G = ln Σ_k e^{u_k}`. -/
theorem mcfadden_logit {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    HasDerivAt (fun t => gevG gevLogitH (update u j t)) ((gumbelPi n).real (logitChoiceEvent u j))
      (u j) :=
  mcfadden_choiceProbability gevLogitH_homogeneous (fun x _ => gevLogitH_hasDerivAt x j) u
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) (mcfadden_logit_instance u j)

/-- Theorem 1, the expected-utility claim of (B.5), logit case: expected maximum utility is
`G(u) + γ`, so `G` is expected utility up to the constant `γ`. -/
theorem mcfadden_expectedUtility_logit {n : ℕ} (u : Fin (n + 1) → ℝ) :
    ∫ ε, logitMax u ε ∂gumbelPi n = gevG gevLogitH u + eulerMascheroniConstant := by
  rw [expectedMaximum_logit]
  rfl

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Example 1: the logit demand system

Feenstra, Appendix B, Example 1, (B.9)–(B.13) and IIA, pp. 431–433.

* `logitShare u j = e^{u_j} / Σ_k e^{u_k}`; positive, sums to one, below one when there is a
  second alternative.
* `equation_B_9`: the shares are the gradient of `G = ln Σ_k e^{u_k}` (Theorem 1 with (B.7)), and
  `equation_B_9_berry`: with (B.3) income `y` cancels.
* `logitShare_eq_gumbel`: the shares are the iid Gumbel choice probabilities.
* `equation_B_10`: `ln s_j - ln s_0 = β'z_j - αp_j + ξ_j` when the outside option's utility is `y`;
  `equation_B_10_outside_zero`: with `u_0 = 0` literally, income `y` stays in the equation.
* `logit_logShare_hasDerivAt`: `∂ ln s_j / ∂u_i = 1{i = j} - s_i`;
  `logit_logShare_price_hasDerivAt`: `∂ ln s_j / ∂p_j = -α(1 - s_j)`.
* `logit_iia`, `logit_iia_independent`: `s_j / s_k = e^{u_j - u_k}`, independent of any third
  product; `logit_crossElasticity_equal`: `∂ ln s_j/∂u_i = ∂ ln s_k/∂u_i` for `i ≠ j, k`.
* `equation_B_11_B_12`: the single-product pricing condition `p = g - s/(∂s/∂p) = g - (∂ ln s/∂p)⁻¹`
  at a profit maximum; `equation_B_13`: `p_j = γ'z_j + 1/(α(1 - s_j)) + ω_j` for the logit.
-/

namespace Feenstra.DiscreteChoice

open Real Filter Function

variable {ι : Type*}

/-- Logit choice probabilities / market shares, Feenstra (B.9): `s_j = e^{u_j} / Σ_k e^{u_k}`. -/
noncomputable def logitShare [Fintype ι] (u : ι → ℝ) (j : ι) : ℝ :=
  exp (u j) / ∑ k, exp (u k)

theorem logit_sum_exp_pos [Fintype ι] [Nonempty ι] (u : ι → ℝ) : 0 < ∑ k, exp (u k) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem logitShare_pos [Fintype ι] [Nonempty ι] (u : ι → ℝ) (j : ι) : 0 < logitShare u j :=
  div_pos (exp_pos _) (logit_sum_exp_pos u)

theorem logitShare_sum_one [Fintype ι] [Nonempty ι] (u : ι → ℝ) : ∑ j, logitShare u j = 1 := by
  unfold logitShare
  rw [← Finset.sum_div, div_self (logit_sum_exp_pos u).ne']

/-- With a second alternative, every logit share is below one. -/
theorem logitShare_lt_one [Fintype ι] (u : ι → ℝ) {j k : ι} (hkj : k ≠ j) :
    logitShare u j < 1 := by
  classical
  have hne : Nonempty ι := ⟨j⟩
  unfold logitShare
  rw [div_lt_one (logit_sum_exp_pos u), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h1 : exp (u k) ≤ ∑ i ∈ Finset.univ.erase j, exp (u i) :=
    Finset.single_le_sum (fun _ _ => (exp_pos _).le) (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
  have h2 := exp_pos (u k)
  linarith

/-- Feenstra (B.9), p. 432: the logit shares are `∂G/∂u_j` for `G = ln Σ_k e^{u_k}`, Theorem 1 with
the generator (B.7). -/
theorem equation_B_9 [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevG gevLogitH (update u j t)) (logitShare u j) (u j) := by
  have h := gevG_hasDerivAt (H := gevLogitH) (Hj := fun _ => 1) (j := j) u
    (gevLogitH_hasDerivAt _ j) (logit_sum_exp_pos u)
  simpa [logitShare, gevLogitH] using h

/-- (B.9) in Berry's utilities (B.3): income `y` cancels,
`s_j = e^{β'z_j - αp_j + ξ_j} / Σ_k e^{β'z_k - αp_k + ξ_k}`. -/
theorem equation_B_9_berry [Fintype ι] {m : ℕ} (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (j : ι) :
    logitShare (gevBerryUtility β α y z p ξ) j =
      exp (∑ l, β l * z j l - α * p j + ξ j) / ∑ k, exp (∑ l, β l * z k l - α * p k + ξ k) := by
  unfold logitShare gevBerryUtility
  have h : ∀ k, exp (y + ∑ l, β l * z k l - α * p k + ξ k) =
      exp y * exp (∑ l, β l * z k l - α * p k + ξ k) := by
    intro k
    rw [← exp_add]
    ring_nf
  simp_rw [h]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (exp_pos y).ne']

/-- The logit shares are the iid Gumbel choice probabilities of (B.2) (the logit theorem). -/
theorem logitShare_eq_gumbel {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    logitShare u j = (gumbelPi n).real (logitChoiceEvent u j) :=
  (logitChoiceProbability_real u j).symm

theorem logit_log_share [Fintype ι] [Nonempty ι] (u : ι → ℝ) (j : ι) :
    log (logitShare u j) = u j - log (∑ k, exp (u k)) := by
  unfold logitShare
  rw [log_div (exp_pos _).ne' (logit_sum_exp_pos u).ne', log_exp]

/-- Feenstra (B.10), p. 432: with an outside option `o` whose utility is income `y` (so that the
utility of `j` relative to it is `β'z_j - αp_j + ξ_j`), `ln s_j - ln s_0 = β'z_j - αp_j + ξ_j`. -/
theorem equation_B_10 [Fintype ι] [Nonempty ι] {m : ℕ} (β : Fin m → ℝ) (α y : ℝ)
    (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (o : ι) (u : ι → ℝ) (hu : ∀ j, j ≠ o →
      u j = gevBerryUtility β α y z p ξ j) (ho : u o = y) (j : ι) (hj : j ≠ o) :
    log (logitShare u j) - log (logitShare u o) = ∑ l, β l * z j l - α * p j + ξ j := by
  rw [logit_log_share, logit_log_share, hu j hj, ho, gevBerryUtility]
  ring

/-- (B.10) with the outside utility literally `u_0 = 0` and `u_j` from (B.3): income stays,
`ln s_j - ln s_0 = y + β'z_j - αp_j + ξ_j`. -/
theorem equation_B_10_outside_zero [Fintype ι] [Nonempty ι] {m : ℕ} (β : Fin m → ℝ) (α y : ℝ)
    (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (o : ι) (u : ι → ℝ) (hu : ∀ j, j ≠ o →
      u j = gevBerryUtility β α y z p ξ j) (ho : u o = 0) (j : ι) (hj : j ≠ o) :
    log (logitShare u j) - log (logitShare u o) = y + ∑ l, β l * z j l - α * p j + ξ j := by
  rw [logit_log_share, logit_log_share, hu j hj, ho, gevBerryUtility]
  ring

/-- The gradient of log-sum-exp: `∂ ln Σ_k e^{u_k} / ∂u_i = s_i`. -/
theorem logit_logSumExp_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => log (∑ k, exp (update u i t k))) (logitShare u i) (u i) := by
  simpa [gevG, gevLogitH] using equation_B_9 u i

/-- `∂ ln s_j / ∂u_i = 1{i = j} - s_i`. -/
theorem logit_logShare_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t => log (logitShare (update u i t) j))
      ((if j = i then 1 else 0) - logitShare u i) (u i) := by
  simp_rw [logit_log_share]
  refine HasDerivAt.sub ?_ (logit_logSumExp_hasDerivAt u i)
  by_cases h : j = i
  · subst h
    simpa using hasDerivAt_id' (u j)
  · simpa [h] using hasDerivAt_const (u i) (u j)

/-- The own-price derivative of the log logit share, Feenstra p. 432: with
`u_j = y + β'z_j - αp_j + ξ_j`, `∂ ln s_j / ∂p_j = -α(1 - s_j)`. -/
theorem logit_logShare_price_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (j : ι) :
    HasDerivAt (fun q => log (logitShare (gevBerryUtility β α y z (update p j q) ξ) j))
      (-α * (1 - logitShare (gevBerryUtility β α y z p ξ) j)) (p j) := by
  set u := gevBerryUtility β α y z p ξ with hu
  have h1 := logit_logShare_hasDerivAt u j j
  simp only [↓reduceIte] at h1
  have hlin : HasDerivAt (fun q => u j + (-α) * (q - p j)) (-α) (p j) := by
    have := (((hasDerivAt_id (p j)).sub_const (p j)).const_mul (-α)).const_add (u j)
    simpa using this
  have h2 := HasDerivAt.comp_of_eq (p j) h1 hlin (by simp)
  have heq : (fun q => log (logitShare (gevBerryUtility β α y z (update p j q) ξ) j)) =
      (fun t => log (logitShare (update u j t) j)) ∘ fun q => u j + (-α) * (q - p j) := by
    funext q
    simp only [comp_apply]
    congr 2
    ext k
    by_cases hk : k = j
    · subst hk
      simp [hu, gevBerryUtility]
      ring
    · simp [hu, gevBerryUtility, hk]
  rw [heq]
  convert h2 using 1
  ring

/-- Independence of irrelevant alternatives, Feenstra p. 433: `s_j / s_k = e^{u_j - u_k}`. -/
theorem logit_iia [Fintype ι] [Nonempty ι] (u : ι → ℝ) (j k : ι) :
    logitShare u j / logitShare u k = exp (u j - u k) := by
  unfold logitShare
  rw [div_div_div_cancel_right₀ (logit_sum_exp_pos u).ne', exp_sub]

/-- IIA: `s_j / s_k` does not depend on the utility (price, characteristics) of any third
product: it is the same at any `u'` with the same `u_j, u_k`. -/
theorem logit_iia_independent [Fintype ι] [Nonempty ι] (u u' : ι → ℝ) (j k : ι)
    (hj : u' j = u j) (hk : u' k = u k) :
    logitShare u' j / logitShare u' k = logitShare u j / logitShare u k := by
  rw [logit_iia, logit_iia, hj, hk]

/-- The consequence of IIA noted on p. 433: the cross-effects of a third product `i` on `j` and on
`k` are equal, `∂ ln s_j/∂u_i = ∂ ln s_k/∂u_i = -s_i`. -/
theorem logit_crossElasticity_equal [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ)
    {i j k : ι} (hj : j ≠ i) (hk : k ≠ i) :
    HasDerivAt (fun t => log (logitShare (update u i t) j)) (-logitShare u i) (u i) ∧
      HasDerivAt (fun t => log (logitShare (update u i t) k)) (-logitShare u i) (u i) := by
  constructor
  · simpa [hj] using logit_logShare_hasDerivAt u i j
  · simpa [hk] using logit_logShare_hasDerivAt u i k

/-- Feenstra (B.11)–(B.12), p. 432: if price `p` maximises (locally) the single-product profit
`π(q) = (q - g) s(q)` and `s` has derivative `s' ≠ 0` at `p`, then
`p = g - s/(∂s/∂p) = g - (∂ ln s/∂p)⁻¹`. -/
theorem equation_B_11_B_12 {s : ℝ → ℝ} {s' p g : ℝ} (hs : HasDerivAt s s' p) (hs' : s' ≠ 0)
    (hmax : IsLocalMax (fun q => (q - g) * s q) p) :
    p = g - s p / s' ∧ p = g - (s' / s p)⁻¹ := by
  have hπ : HasDerivAt (fun q => (q - g) * s q) (1 * s p + (p - g) * s') p :=
    ((hasDerivAt_id p).sub_const g).mul hs
  have h0 := hmax.hasDerivAt_eq_zero hπ
  have hp : p = g - s p / s' := by
    field_simp
    linarith
  refine ⟨hp, ?_⟩
  rw [inv_div]
  exact hp

/-- Feenstra (B.13), p. 432: for the logit with marginal cost `g_j = γ'z_j + ω_j`, a locally
profit-maximising price satisfies `p_j = γ'z_j + 1/(α(1 - s_j)) + ω_j`. -/
theorem equation_B_13 [Fintype ι] [DecidableEq ι] {m : ℕ} (β γ : Fin m → ℝ) {α : ℝ} (hα : 0 < α)
    (y : ℝ) (z : ι → Fin m → ℝ) (p ξ ω : ι → ℝ) {j k : ι} (hkj : k ≠ j)
    (hmax : IsLocalMax (fun q => (q - (∑ l, γ l * z j l + ω j)) *
      logitShare (gevBerryUtility β α y z (update p j q) ξ) j) (p j)) :
    p j = ∑ l, γ l * z j l + 1 / (α * (1 - logitShare (gevBerryUtility β α y z p ξ) j)) + ω j := by
  have : Nonempty ι := ⟨j⟩
  set u := gevBerryUtility β α y z p ξ with hu
  set S := fun q => logitShare (gevBerryUtility β α y z (update p j q) ξ) j with hS
  have hSpos : ∀ q, 0 < S q := fun q => logitShare_pos _ _
  have hlog := logit_logShare_price_hasDerivAt β α y z p ξ j
  have hderS : HasDerivAt S (S (p j) * (-α * (1 - logitShare u j))) (p j) := by
    have h : HasDerivAt (fun q => exp (log (S q)))
        (exp (log (S (p j))) * (-α * (1 - logitShare u j))) (p j) := hlog.exp
    have he : (fun q => exp (log (S q))) = S := by
      funext q
      exact exp_log (hSpos q)
    rw [he, exp_log (hSpos _)] at h
    exact h
  have hlt := logitShare_lt_one u hkj
  have hne : S (p j) * (-α * (1 - logitShare u j)) ≠ 0 := by
    have := hSpos (p j)
    have : 0 < 1 - logitShare u j := by linarith
    have : 0 < S (p j) * (α * (1 - logitShare u j)) := by positivity
    nlinarith
  obtain ⟨h1, -⟩ := equation_B_11_B_12 hderS hne hmax
  rw [h1]
  have := hSpos (p j)
  have : 0 < 1 - logitShare u j := by linarith
  field_simp
  ring

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Example 2: the nested logit demand system

Feenstra, Appendix B, Example 2, (B.14)–(B.20), pp. 433–435. Products (the outside option
included) are indexed by a finite type `ι`, groups by `Γ`; `grp j` is the group of `j` and
`0 ≤ ρ_g < 1`.

* `nestedLogitH` (B.14): `H(x) = Σ_g (Σ_{j ∈ J_g} x_j^{1/(1-ρ_g)})^{1-ρ_g}`;
  `nestedLogitH_homogeneous` (condition (i)), `nestedLogitH_unbounded` (condition (ii)),
  `nestedLogitH_hasDerivAt` and `nestedLogitH_firstOrderSign` (condition (iii) for `k = 1`).
* `equation_B_15`: the CDF (B.4) for this `H` is `exp(-Σ_g (Σ_j e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`;
  `equation_B_15_printed_false`: the printed (B.15), with the minus sign inside the inner sum, is
  a different function (identically `1` for one product and `ρ = 1/2`).
* `nestedLogitD` (inclusive value `D_g`), `nestedLogitShare` (B.16) `= s_{j|g} · s̄_g`;
  `equation_B_16`: the shares are `∂G/∂u_j` for `G = ln H(e^{u})` (Theorem 1);
  `nestedLogit_mcfadden`: Theorem 1 (B.6) for the nested logit (given the diagonal formula);
  `nestedLogitShare_sum_one`.
* `equation_B_18`, `nestedLogit_groupShare_ratio` (`s̄_g / s_0 = D_g^{1-ρ_g}`), `equation_B_19`.
* `nestedLogit_logShare_hasDerivAt`: `∂ ln s_j/∂u_j = [1 - ρ_g s_{j|g} - (1-ρ_g)s_j]/(1-ρ_g)`;
  `equation_B_20`: the pricing rule `p_j = γ'z_j + (1-ρ_g)/(α[1 - ρ_g s_{j|g} - (1-ρ_g)s_j]) + ω_j`.
* `nestedLogitShare_rho_zero`: with all `ρ_g = 0` the nested logit is the logit.
-/

namespace Feenstra.DiscreteChoice

open Real Filter Function

variable {ι Γ : Type*}

/-- The inner sum of (B.14) for group `g`: `Σ_{k ∈ J_g} x_k^{1/(1-ρ_g)}`. -/
noncomputable def nestedLogitInner [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (x : ι → ℝ) (g : Γ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => grp k = g), x k ^ (1 / (1 - ρ g))

/-- McFadden's nested-logit generator, Feenstra (B.14):
`H(x) = Σ_g (Σ_{j ∈ J_g} x_j^{1/(1-ρ_g)})^{1-ρ_g}`. -/
noncomputable def nestedLogitH [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (x : ι → ℝ) : ℝ :=
  ∑ g, nestedLogitInner grp ρ x g ^ (1 - ρ g)

/-- The inclusive value of group `g`, Feenstra p. 434: `D_g = Σ_{k ∈ J_g} e^{u_k/(1-ρ_g)}`. -/
noncomputable def nestedLogitD [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (g : Γ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => grp k = g), exp (u k / (1 - ρ g))

/-- The within-group share `s_{j|g} = e^{u_j/(1-ρ_g)} / D_g`. -/
noncomputable def nestedLogitCondShare [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) : ℝ :=
  exp (u j / (1 - ρ (grp j))) / nestedLogitD grp ρ u (grp j)

/-- The group share `s̄_g = D_g^{1-ρ_g} / Σ_h D_h^{1-ρ_h}`. -/
noncomputable def nestedLogitGroupShare [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) (g : Γ) : ℝ :=
  nestedLogitD grp ρ u g ^ (1 - ρ g) / ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h)

/-- The nested logit choice probabilities, Feenstra (B.16): `s_j = s_{j|g} · s̄_g`. -/
noncomputable def nestedLogitShare [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) (j : ι) : ℝ :=
  nestedLogitCondShare grp ρ u j * nestedLogitGroupShare grp ρ u (grp j)

theorem nestedLogit_one_sub_pos {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (g : Γ) :
    0 < 1 - ρ g := by
  linarith [(hρ g).2]

theorem nestedLogitInner_exp [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (g : Γ) : nestedLogitInner grp ρ (fun k => exp (u k)) g = nestedLogitD grp ρ u g := by
  unfold nestedLogitInner nestedLogitD
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← exp_mul]
  ring_nf

theorem nestedLogitD_pos [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (j : ι) : 0 < nestedLogitD grp ρ u (grp j) :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨j, by simp⟩

theorem nestedLogitD_nonneg [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (g : Γ) : 0 ≤ nestedLogitD grp ρ u g :=
  Finset.sum_nonneg fun _ _ => (exp_pos _).le

theorem nestedLogit_denom_pos [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) : 0 < ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h) := by
  have h1 : nestedLogitD grp ρ u (grp j) ^ (1 - ρ (grp j)) ≤
      ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h) :=
    Finset.single_le_sum (f := fun h => nestedLogitD grp ρ u h ^ (1 - ρ h))
      (fun h _ => rpow_nonneg (nestedLogitD_nonneg grp ρ u h) _) (Finset.mem_univ _)
  have h2 := rpow_pos_of_pos (nestedLogitD_pos grp ρ u j) (1 - ρ (grp j))
  linarith

/-- The generator (B.14) evaluated at `e^{u}` is `Σ_g D_g^{1-ρ_g}`. -/
theorem nestedLogitH_exp [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) :
    nestedLogitH grp ρ (fun k => exp (u k)) = ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h) := by
  unfold nestedLogitH
  simp_rw [nestedLogitInner_exp]

/-- Condition (i) of Theorem 1 for (B.14): `H` is homogeneous of degree one. -/
theorem nestedLogitH_homogeneous [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) : gevHomogeneous (nestedLogitH grp ρ) := by
  intro x hx c hc
  unfold nestedLogitH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hin : nestedLogitInner grp ρ (c • x) g =
      c ^ (1 / (1 - ρ g)) * nestedLogitInner grp ρ x g := by
    unfold nestedLogitInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_rpow hc.le (hx k).le]
  have hnn : 0 ≤ nestedLogitInner grp ρ x g :=
    Finset.sum_nonneg fun k _ => rpow_nonneg (hx k).le _
  rw [hin, mul_rpow (rpow_nonneg hc.le _) hnn, ← rpow_mul hc.le]
  have h1 := nestedLogit_one_sub_pos hρ g
  rw [show 1 / (1 - ρ g) * (1 - ρ g) = 1 by field_simp, rpow_one]

/-- The `j`-th partial derivative of (B.14):
`H_j(x) = (Σ_{k ∈ J_g} x_k^{1/(1-ρ_g)})^{-ρ_g} x_j^{1/(1-ρ_g) - 1}` with `g = grp j`. -/
noncomputable def nestedLogitHj [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (j : ι)
    (x : ι → ℝ) : ℝ :=
  nestedLogitInner grp ρ x (grp j) ^ (-ρ (grp j)) * x j ^ (1 / (1 - ρ (grp j)) - 1)

theorem nestedLogitInner_update_of_ne [Fintype ι] [DecidableEq ι] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (x : ι → ℝ) (j : ι) (t : ℝ) {h : Γ} (hh : h ≠ grp j) :
    nestedLogitInner grp ρ (update x j t) h = nestedLogitInner grp ρ x h := by
  unfold nestedLogitInner
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : grp k = h := (Finset.mem_filter.1 hk).2
  have : k ≠ j := fun hkj => hh (hkj ▸ hk'.symm)
  rw [update_of_ne this]

theorem nestedLogitInner_update_self [Fintype ι] [DecidableEq ι] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (x : ι → ℝ) (j : ι) (t : ℝ) :
    nestedLogitInner grp ρ (update x j t) (grp j) = t ^ (1 / (1 - ρ (grp j))) +
      ∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, x k ^ (1 / (1 - ρ (grp j))) := by
  unfold nestedLogitInner
  rw [← Finset.add_sum_erase _ _ (by simp : j ∈ Finset.univ.filter fun k => grp k = grp j)]
  simp only [update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hk)]

theorem nestedLogitInner_pos [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) {x : ι → ℝ}
    (hx : ∀ k, 0 < x k) (j : ι) : 0 < nestedLogitInner grp ρ x (grp j) :=
  Finset.sum_pos (fun k _ => rpow_pos_of_pos (hx k) _) ⟨j, by simp⟩

/-- The partial derivative of the nested-logit generator (B.14) along `x_j`. -/
theorem nestedLogitH_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {x : ι → ℝ} (hx : ∀ k, 0 < x k)
    (j : ι) :
    HasDerivAt (fun t => nestedLogitH grp ρ (update x j t)) (nestedLogitHj grp ρ j x) (x j) := by
  set g := grp j with hg
  set a := 1 / (1 - ρ g) with ha
  have hpos := nestedLogit_one_sub_pos hρ g
  have hI : HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) g) (a * x j ^ (a - 1))
      (x j) := by
    have h1 := (hasDerivAt_rpow_const (p := a) (Or.inl (hx j).ne')).add_const
      (∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, x k ^ a)
    convert h1 using 1
    funext t
    rw [hg, nestedLogitInner_update_self]
  have hIx : nestedLogitInner grp ρ (update x j (x j)) g = nestedLogitInner grp ρ x g := by
    rw [update_eq_self]
  have hg2 : HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) g ^ (1 - ρ g))
      (a * x j ^ (a - 1) * (1 - ρ g) * nestedLogitInner grp ρ x g ^ (1 - ρ g - 1)) (x j) := by
    have h2 := hI.rpow_const (p := 1 - ρ g)
      (Or.inl (by rw [hIx]; exact (nestedLogitInner_pos grp ρ hx j).ne'))
    rw [hIx] at h2
    exact h2
  have hall : ∀ h ∈ (Finset.univ : Finset Γ),
      HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) h ^ (1 - ρ h))
        (if h = g then a * x j ^ (a - 1) * (1 - ρ g) * nestedLogitInner grp ρ x g ^ (1 - ρ g - 1)
          else 0) (x j) := by
    intro h _
    by_cases hh : h = g
    · subst hh
      simpa using hg2
    · simp only [hh, ↓reduceIte]
      have : (fun t => nestedLogitInner grp ρ (update x j t) h ^ (1 - ρ h)) =
          fun _ => nestedLogitInner grp ρ x h ^ (1 - ρ h) := by
        funext t
        rw [nestedLogitInner_update_of_ne grp ρ x j t hh]
      rw [this]
      exact hasDerivAt_const _ _
  have hsum := HasDerivAt.fun_sum hall
  rw [Finset.sum_ite_eq' Finset.univ g] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  unfold nestedLogitH nestedLogitHj
  convert hsum using 1
  rw [← hg, show 1 - ρ g - 1 = -ρ g by ring, ha]
  field_simp

/-- Condition (iii) of Theorem 1 for `k = 1` for (B.14): the first partials are nonnegative. -/
theorem nestedLogitH_firstOrderSign [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    gevFirstOrderSign (nestedLogitH grp ρ) fun j => nestedLogitHj grp ρ j := by
  intro x hx j
  refine ⟨nestedLogitH_hasDerivAt grp hρ hx j, ?_⟩
  unfold nestedLogitHj
  exact mul_nonneg (rpow_nonneg (nestedLogitInner_pos grp ρ hx j).le _) (rpow_nonneg (hx j).le _)

/-- Condition (ii) of Theorem 1 for (B.14): `H → ∞` as any argument tends to infinity. -/
theorem nestedLogitH_unbounded [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    gevUnbounded (nestedLogitH grp ρ) := by
  intro x hx j
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hxt : ∀ k, 0 < update x j t k := gev_update_pos hx j ht
  have h1 : t ^ (1 / (1 - ρ (grp j))) ≤ nestedLogitInner grp ρ (update x j t) (grp j) := by
    rw [nestedLogitInner_update_self]
    have : 0 ≤ ∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j,
        x k ^ (1 / (1 - ρ (grp j))) := Finset.sum_nonneg fun k _ => rpow_nonneg (hx k).le _
    linarith
  have h2 : t ≤ nestedLogitInner grp ρ (update x j t) (grp j) ^ (1 - ρ (grp j)) := by
    calc t = (t ^ (1 / (1 - ρ (grp j)))) ^ (1 - ρ (grp j)) := by
          rw [← rpow_mul ht.le, show 1 / (1 - ρ (grp j)) * (1 - ρ (grp j)) = 1 by field_simp,
            rpow_one]
      _ ≤ _ := rpow_le_rpow (rpow_nonneg ht.le _) h1 hpos.le
  have h3 : nestedLogitInner grp ρ (update x j t) (grp j) ^ (1 - ρ (grp j)) ≤
      nestedLogitH grp ρ (update x j t) :=
    Finset.single_le_sum (f := fun h => nestedLogitInner grp ρ (update x j t) h ^ (1 - ρ h))
      (fun h _ => rpow_nonneg (Finset.sum_nonneg fun k _ => rpow_nonneg (hxt k).le _) _)
      (Finset.mem_univ _)
  exact h2.trans h3

/-- Feenstra (B.15), p. 433, corrected: the GEV CDF (B.4) for the generator (B.14) is
`F(ε) = exp(-Σ_g (Σ_{j ∈ J_g} e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`. -/
theorem equation_B_15 [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (ε : ι → ℝ) :
    gevCDF (nestedLogitH grp ρ) ε =
      exp (-∑ g, (∑ k ∈ Finset.univ.filter (fun k => grp k = g), exp (-ε k / (1 - ρ g))) ^
        (1 - ρ g)) := by
  unfold gevCDF
  rw [nestedLogitH_exp grp ρ (fun k => -ε k)]
  rfl

/-- The CDF (B.15) as printed, with the minus sign inside the inner sum:
`exp(Σ_g (Σ_{j ∈ J_g} -e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`. -/
noncomputable def nestedLogitPrintedCDF [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (ε : ι → ℝ) : ℝ :=
  exp (∑ g, (∑ k ∈ Finset.univ.filter (fun k => grp k = g), -exp (-ε k / (1 - ρ g))) ^ (1 - ρ g))

/-- The printed (B.15) is not the CDF (B.4) of the generator (B.14): with one product, one group
and `ρ = 1/2`, the printed formula is `exp(Re (-e^{-2ε})^{1/2}) = 1` at `ε = 0`, while (B.4)
gives `e^{-1}`. -/
theorem equation_B_15_printed_false :
    ¬ ∀ ε : Unit → ℝ, nestedLogitPrintedCDF (fun _ : Unit => ()) (fun _ => (1 / 2 : ℝ)) ε =
      gevCDF (nestedLogitH (fun _ : Unit => ()) fun _ => (1 / 2 : ℝ)) ε := by
  intro h
  have h0 := h fun _ => 0
  rw [equation_B_15] at h0
  unfold nestedLogitPrintedCDF at h0
  have hneg : ((-1 : ℝ)) ^ (1 - (1 / 2 : ℝ)) = 0 := by
    rw [rpow_def_of_neg (by norm_num), show (1 - 1 / 2 : ℝ) * π = π / 2 by ring, cos_pi_div_two,
      mul_zero]
  simp only [Finset.univ_unique, Finset.filter_singleton, ↓reduceIte, Finset.sum_singleton,
    neg_zero, zero_div, exp_zero, one_rpow] at h0
  rw [hneg, exp_zero] at h0
  have : exp (-1 : ℝ) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (by norm_num)
  linarith

/-- Feenstra (B.16), p. 434: the nested logit shares are `∂G/∂u_j` with `G = ln H(e^{u})` for the
generator (B.14) (Theorem 1 applied to (B.14)). -/
theorem equation_B_16 [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevG (nestedLogitH grp ρ) (update u j t)) (nestedLogitShare grp ρ u j)
      (u j) := by
  have hH : 0 < nestedLogitH grp ρ fun k => exp (u k) := by
    rw [nestedLogitH_exp]
    exact nestedLogit_denom_pos grp ρ u j
  have h := gevG_hasDerivAt (H := nestedLogitH grp ρ) (Hj := nestedLogitHj grp ρ j) u
    (nestedLogitH_hasDerivAt grp hρ (fun k => exp_pos (u k)) j) hH
  convert h using 1
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hD := nestedLogitD_pos grp ρ u j
  unfold nestedLogitShare nestedLogitCondShare nestedLogitGroupShare nestedLogitHj
  rw [nestedLogitH_exp, nestedLogitInner_exp, ← exp_mul,
    show -ρ (grp j) = (1 - ρ (grp j)) - 1 by ring, rpow_sub_one hD.ne']
  have he : exp (u j) * exp (u j * (1 / (1 - ρ (grp j)) - 1)) = exp (u j / (1 - ρ (grp j))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [← he]
  ring

/-- Theorem 1 (B.6) for the nested logit: if the choice probability `P_j` is the diagonal
integral of `∂_j F` for the CDF (B.15), then `P_j` is the nested logit share (B.16). -/
theorem nestedLogit_mcfadden [Fintype ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) (j : ι) {P : ℝ}
    (hP : P = ∫ t, gevDensityJ (nestedLogitH grp ρ) (nestedLogitHj grp ρ j) j
      (fun k => t + u j - u k)) :
    P = nestedLogitShare grp ρ u j := by
  classical
  have hH : 0 < nestedLogitH grp ρ fun k => exp (u k) := by
    rw [nestedLogitH_exp]
    exact nestedLogit_denom_pos grp ρ u j
  have h1 := mcfadden_choiceProbability (nestedLogitH_homogeneous grp hρ)
    (fun x hx => nestedLogitH_hasDerivAt grp hρ hx j) u hH hP
  exact h1.unique (equation_B_16 grp hρ u j)

/-- The nested logit shares sum to one. -/
theorem nestedLogitShare_sum_one [Fintype ι] [Fintype Γ] [DecidableEq Γ] [Nonempty ι]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) :
    ∑ j, nestedLogitShare grp ρ u j = 1 := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hS := nestedLogit_denom_pos grp ρ u j0
  rw [← Finset.sum_fiberwise Finset.univ grp]
  have hfib : ∀ g, ∑ i ∈ Finset.univ.filter (fun i => grp i = g), nestedLogitShare grp ρ u i =
      nestedLogitGroupShare grp ρ u g := by
    intro g
    have h1 : ∀ i ∈ Finset.univ.filter (fun i => grp i = g), nestedLogitShare grp ρ u i =
        exp (u i / (1 - ρ g)) / nestedLogitD grp ρ u g * nestedLogitGroupShare grp ρ u g := by
      intro i hi
      have hgi : grp i = g := (Finset.mem_filter.1 hi).2
      unfold nestedLogitShare nestedLogitCondShare
      rw [hgi]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_div]
    by_cases hD : nestedLogitD grp ρ u g = 0
    · have : nestedLogitGroupShare grp ρ u g = 0 := by
        unfold nestedLogitGroupShare
        rw [hD, zero_rpow (nestedLogit_one_sub_pos hρ g).ne', zero_div]
      rw [this, mul_zero]
    · change nestedLogitD grp ρ u g / nestedLogitD grp ρ u g * _ = _
      rw [div_self hD, one_mul]
  simp_rw [hfib]
  unfold nestedLogitGroupShare
  rw [← Finset.sum_div, div_self hS.ne']

theorem nestedLogitD_update_self [Fintype ι] [DecidableEq ι] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) (j : ι) (t : ℝ) :
    nestedLogitD grp ρ (update u j t) (grp j) = exp (t / (1 - ρ (grp j))) +
      ∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, exp (u k / (1 - ρ (grp j))) := by
  unfold nestedLogitD
  rw [← Finset.add_sum_erase _ _ (by simp : j ∈ Finset.univ.filter fun k => grp k = grp j)]
  simp only [update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- `ln s_{j|g} = u_j/(1-ρ_g) - ln D_g`. -/
theorem nestedLogit_log_condShare [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) :
    log (nestedLogitCondShare grp ρ u j) =
      u j / (1 - ρ (grp j)) - log (nestedLogitD grp ρ u (grp j)) := by
  unfold nestedLogitCondShare
  rw [log_div (exp_pos _).ne' (nestedLogitD_pos grp ρ u j).ne', log_exp]

/-- `ln s_j = u_j/(1-ρ_g) - ρ_g ln D_g - ln Σ_h D_h^{1-ρ_h}`. -/
theorem nestedLogit_log_share [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) :
    log (nestedLogitShare grp ρ u j) = u j / (1 - ρ (grp j)) -
      ρ (grp j) * log (nestedLogitD grp ρ u (grp j)) -
        log (∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h)) := by
  have hD := nestedLogitD_pos grp ρ u j
  have hS := nestedLogit_denom_pos grp ρ u j
  have hc : 0 < nestedLogitCondShare grp ρ u j := div_pos (exp_pos _) hD
  unfold nestedLogitShare nestedLogitGroupShare
  rw [log_mul hc.ne' (div_pos (rpow_pos_of_pos hD _) hS).ne',
    nestedLogit_log_condShare, log_div (rpow_pos_of_pos hD _).ne' hS.ne', log_rpow hD]
  ring

theorem nestedLogitD_outside [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) :
    nestedLogitD grp ρ u (grp o) = 1 := by
  unfold nestedLogitD
  rw [Finset.sum_eq_single o (fun b hb hbo => absurd (ho b (Finset.mem_filter.1 hb).2) hbo)
    (fun h => absurd (by simp) h), hu0, zero_div, exp_zero]

/-- The outside option (alone in its group, `u_0 = 0`, so `D_0 = 1`) has share
`s_0 = [Σ_g D_g^{1-ρ_g}]⁻¹`. -/
theorem nestedLogitShare_outside [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) :
    nestedLogitShare grp ρ u o = (∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h))⁻¹ := by
  unfold nestedLogitShare nestedLogitCondShare nestedLogitGroupShare
  rw [nestedLogitD_outside grp ρ u ho hu0, hu0, zero_div, exp_zero, one_rpow]
  ring

/-- Feenstra (B.18), p. 434: with the outside option `0` alone in its group and `u_0 = 0`,
`ln s_j - ln s_0 = (β'z_j - αp_j + ξ_j)/(1-ρ_g) - ρ_g ln D_g`. -/
theorem equation_B_18 [Fintype ι] [Fintype Γ] [DecidableEq Γ] {m : ℕ} (grp : ι → Γ)
    (ρ : Γ → ℝ) (β : Fin m → ℝ) (α : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (u : ι → ℝ) {o : ι}
    (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) (j : ι)
    (hu : u j = ∑ l, β l * z j l - α * p j + ξ j) :
    log (nestedLogitShare grp ρ u j) - log (nestedLogitShare grp ρ u o) =
      (∑ l, β l * z j l - α * p j + ξ j) / (1 - ρ (grp j)) -
        ρ (grp j) * log (nestedLogitD grp ρ u (grp j)) := by
  rw [nestedLogit_log_share, nestedLogitShare_outside grp ρ u ho hu0, log_inv, hu]
  ring

/-- Feenstra p. 435: `s̄_g / s_0 = D_g^{1-ρ_g}`, so `ln s̄_g - ln s_0 = (1-ρ_g) ln D_g`. -/
theorem nestedLogit_groupShare_ratio [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0)
    (j : ι) :
    nestedLogitGroupShare grp ρ u (grp j) / nestedLogitShare grp ρ u o =
        nestedLogitD grp ρ u (grp j) ^ (1 - ρ (grp j)) ∧
      log (nestedLogitGroupShare grp ρ u (grp j)) - log (nestedLogitShare grp ρ u o) =
        (1 - ρ (grp j)) * log (nestedLogitD grp ρ u (grp j)) := by
  have hS := nestedLogit_denom_pos grp ρ u j
  have hD := nestedLogitD_pos grp ρ u j
  rw [nestedLogitShare_outside grp ρ u ho hu0]
  unfold nestedLogitGroupShare
  refine ⟨by field_simp, ?_⟩
  rw [log_div (rpow_pos_of_pos hD _).ne' hS.ne', log_inv, log_rpow hD]
  ring

/-- Feenstra (B.19), p. 435: `ln s_j - ln s_0 = β'z_j - αp_j + ρ_g ln s_{j|g} + ξ_j`. -/
theorem equation_B_19 [Fintype ι] [Fintype Γ] [DecidableEq Γ] {m : ℕ} (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (β : Fin m → ℝ) (α : ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) (j : ι)
    (hu : u j = ∑ l, β l * z j l - α * p j + ξ j) :
    log (nestedLogitShare grp ρ u j) - log (nestedLogitShare grp ρ u o) =
      ∑ l, β l * z j l - α * p j + ρ (grp j) * log (nestedLogitCondShare grp ρ u j) + ξ j := by
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  rw [equation_B_18 grp ρ β α z p ξ u ho hu0 j hu, nestedLogit_log_condShare, hu]
  field_simp
  ring

/-- The own derivative of the log nested-logit share, Feenstra p. 435:
`∂ ln s_j/∂u_j = [1 - ρ_g s_{j|g} - (1-ρ_g) s_j]/(1-ρ_g)`. -/
theorem nestedLogit_logShare_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => log (nestedLogitShare grp ρ (update u j t) j))
      ((1 - ρ (grp j) * nestedLogitCondShare grp ρ u j -
        (1 - ρ (grp j)) * nestedLogitShare grp ρ u j) / (1 - ρ (grp j))) (u j) := by
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hD := nestedLogitD_pos grp ρ u j
  have hfun : (fun t => log (nestedLogitShare grp ρ (update u j t) j)) = fun t =>
      t / (1 - ρ (grp j)) - ρ (grp j) * log (nestedLogitD grp ρ (update u j t) (grp j)) -
        gevG (nestedLogitH grp ρ) (update u j t) := by
    funext t
    rw [nestedLogit_log_share, update_self, gevG, nestedLogitH_exp]
  have hDd : HasDerivAt (fun t => nestedLogitD grp ρ (update u j t) (grp j))
      (exp (u j / (1 - ρ (grp j))) * (1 / (1 - ρ (grp j)))) (u j) := by
    have h1 := ((hasDerivAt_id' (u j)).div_const (1 - ρ (grp j))).exp.add_const
      (∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, exp (u k / (1 - ρ (grp j))))
    convert h1 using 1
    funext t
    rw [nestedLogitD_update_self]
  have hDu : nestedLogitD grp ρ (update u j (u j)) (grp j) = nestedLogitD grp ρ u (grp j) := by
    rw [update_eq_self]
  have hlogD := hDd.log (by rw [hDu]; exact hD.ne')
  rw [hDu] at hlogD
  have htot := (((hasDerivAt_id' (u j)).div_const (1 - ρ (grp j))).sub
    (hlogD.const_mul (ρ (grp j)))).sub (equation_B_16 grp hρ u j)
  rw [hfun]
  refine htot.congr_deriv ?_
  unfold nestedLogitCondShare
  field_simp

/-- With Berry's utility (B.3): `∂ ln s_j/∂p_j = -α/(1-ρ_g) [1 - ρ_g s_{j|g} - (1-ρ_g) s_j]`. -/
theorem nestedLogit_logShare_price_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ]
    [DecidableEq Γ] (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {m : ℕ}
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (j : ι) :
    HasDerivAt (fun q => log (nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j))
      (-α / (1 - ρ (grp j)) *
        (1 - ρ (grp j) * nestedLogitCondShare grp ρ (gevBerryUtility β α y z p ξ) j -
          (1 - ρ (grp j)) * nestedLogitShare grp ρ (gevBerryUtility β α y z p ξ) j)) (p j) := by
  set u := gevBerryUtility β α y z p ξ with hu
  have h1 := nestedLogit_logShare_hasDerivAt grp hρ u j
  have hlin : HasDerivAt (fun q => u j + (-α) * (q - p j)) (-α) (p j) := by
    have := (((hasDerivAt_id (p j)).sub_const (p j)).const_mul (-α)).const_add (u j)
    simpa using this
  have h2 := HasDerivAt.comp_of_eq (p j) h1 hlin (by simp)
  have heq : (fun q => log (nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j)) =
      (fun t => log (nestedLogitShare grp ρ (update u j t) j)) ∘
        fun q => u j + (-α) * (q - p j) := by
    funext q
    simp only [comp_apply]
    congr 2
    ext k
    by_cases hk : k = j
    · subst hk
      simp [hu, gevBerryUtility]
      ring
    · simp [hu, gevBerryUtility, hk]
  rw [heq]
  convert h2 using 1
  ring

/-- The bracket `1 - ρ_g s_{j|g} - (1-ρ_g) s_j` is positive when some product (e.g. the outside
option) lies in another group. -/
theorem nestedLogit_bracket_pos [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) {j o : ι} (hjo : grp o ≠ grp j) :
    0 < 1 - ρ (grp j) * nestedLogitCondShare grp ρ u j -
      (1 - ρ (grp j)) * nestedLogitShare grp ρ u j := by
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hρ0 := (hρ (grp j)).1
  have hD := nestedLogitD_pos grp ρ u j
  have hS := nestedLogit_denom_pos grp ρ u j
  have hc : 0 < nestedLogitCondShare grp ρ u j := div_pos (exp_pos _) hD
  have hc1 : nestedLogitCondShare grp ρ u j ≤ 1 := by
    unfold nestedLogitCondShare
    rw [div_le_one hD]
    exact Finset.single_le_sum (f := fun k => exp (u k / (1 - ρ (grp j))))
      (fun _ _ => (exp_pos _).le) (by simp)
  have hG : nestedLogitGroupShare grp ρ u (grp j) < 1 := by
    unfold nestedLogitGroupShare
    rw [div_lt_one hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ (grp j))]
    have h1 : nestedLogitD grp ρ u (grp o) ^ (1 - ρ (grp o)) ≤
        ∑ h ∈ Finset.univ.erase (grp j), nestedLogitD grp ρ u h ^ (1 - ρ h) :=
      Finset.single_le_sum (f := fun h => nestedLogitD grp ρ u h ^ (1 - ρ h))
        (fun h _ => rpow_nonneg (nestedLogitD_nonneg grp ρ u h) _)
        (Finset.mem_erase.2 ⟨hjo, Finset.mem_univ _⟩)
    have h2 := rpow_pos_of_pos (nestedLogitD_pos grp ρ u o) (1 - ρ (grp o))
    linarith
  unfold nestedLogitShare
  have h3 : (1 - ρ (grp j)) * (nestedLogitCondShare grp ρ u j *
      nestedLogitGroupShare grp ρ u (grp j)) <
        (1 - ρ (grp j)) * nestedLogitCondShare grp ρ u j := by
    have := mul_lt_mul_of_pos_left hG (mul_pos hpos hc)
    linarith
  nlinarith

/-- Feenstra (B.20), p. 435: for the nested logit with marginal cost `γ'z_j + ω_j`, a locally
profit-maximising price satisfies
`p_j = γ'z_j + (1-ρ_g)/(α[1 - ρ_g s_{j|g} - (1-ρ_g) s_j]) + ω_j` (from the first-order condition
(B.12); the text's "from (B.11)" means (B.12)). -/
theorem equation_B_20 [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {m : ℕ} (β γ : Fin m → ℝ) {α : ℝ} (hα : 0 < α)
    (y : ℝ) (z : ι → Fin m → ℝ) (p ξ ω : ι → ℝ) {j o : ι} (hjo : grp o ≠ grp j)
    (hmax : IsLocalMax (fun q => (q - (∑ l, γ l * z j l + ω j)) *
      nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j) (p j)) :
    p j = ∑ l, γ l * z j l + (1 - ρ (grp j)) /
      (α * (1 - ρ (grp j) * nestedLogitCondShare grp ρ (gevBerryUtility β α y z p ξ) j -
        (1 - ρ (grp j)) * nestedLogitShare grp ρ (gevBerryUtility β α y z p ξ) j)) + ω j := by
  set u := gevBerryUtility β α y z p ξ with hu
  set S := fun q => nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j with hS
  set B := 1 - ρ (grp j) * nestedLogitCondShare grp ρ u j -
    (1 - ρ (grp j)) * nestedLogitShare grp ρ u j with hB
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hBpos : 0 < B := nestedLogit_bracket_pos grp hρ u hjo
  have hSpos : ∀ q, 0 < S q := fun q => by
    simp only [hS]
    unfold nestedLogitShare nestedLogitGroupShare
    exact mul_pos (div_pos (exp_pos _) (nestedLogitD_pos _ _ _ _))
      (div_pos (rpow_pos_of_pos (nestedLogitD_pos _ _ _ _) _) (nestedLogit_denom_pos _ _ _ j))
  have hlog := nestedLogit_logShare_price_hasDerivAt grp hρ β α y z p ξ j
  have hderS : HasDerivAt S (S (p j) * (-α / (1 - ρ (grp j)) * B)) (p j) := by
    have h : HasDerivAt (fun q => exp (log (S q)))
        (exp (log (S (p j))) * (-α / (1 - ρ (grp j)) * B)) (p j) := hlog.exp
    have he : (fun q => exp (log (S q))) = S := by
      funext q
      exact exp_log (hSpos q)
    rw [he, exp_log (hSpos _)] at h
    exact h
  have hne : S (p j) * (-α / (1 - ρ (grp j)) * B) ≠ 0 := by
    have := hSpos (p j)
    have : 0 < S (p j) * (α / (1 - ρ (grp j)) * B) := by positivity
    have h2 : S (p j) * (-α / (1 - ρ (grp j)) * B) = -(S (p j) * (α / (1 - ρ (grp j)) * B)) := by
      ring
    rw [h2]
    linarith
  obtain ⟨h1, -⟩ := equation_B_11_B_12 hderS hne hmax
  rw [h1]
  have := hSpos (p j)
  field_simp
  ring

/-- With every `ρ_g = 0` the nested logit (B.16) is the logit (B.9). -/
theorem nestedLogitShare_rho_zero [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (u : ι → ℝ) (j : ι) : nestedLogitShare grp (fun _ => 0) u j = logitShare u j := by
  have hD := nestedLogitD_pos grp (fun _ => 0) u j
  have hsum : ∑ h, nestedLogitD grp (fun _ => 0) u h ^ (1 - (fun _ => (0 : ℝ)) h) =
      ∑ k, exp (u k) := by
    simp only [sub_zero, rpow_one, nestedLogitD, div_one]
    exact Finset.sum_fiberwise Finset.univ grp fun k => exp (u k)
  unfold nestedLogitShare nestedLogitGroupShare nestedLogitCondShare logitShare
  rw [hsum]
  simp only [sub_zero, div_one, rpow_one]
  field_simp

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Discrete choice with continuous quantities (Feenstra, Appendix B, pp. 437–438)

Products `j : ι`; the price-and-characteristics term `φ(p_j, z_j)` is a function `φ j` of the
price `p_j` (the characteristics `z_j` are held fixed and absorbed into the index `j`).

* (B.21) `continuousChoiceUtility`: the deterministic part `ln y − ln φ(p_j)` of utility.
* (B.23) `equation_B_23`: Roy's identity applied to (B.21) gives `c_j = y · φ'(p_j)/φ(p_j)`,
  with exact derivatives (`HasDerivAt`).
* (B.24) `continuousChoiceExpectedDemand`: `X_j = c_j P_j`.
* (B.25) `continuousChoiceAggregate`: `G = ln y + ln H(φ⁻¹)`; (B.25′)
  `continuousChoiceAggregateExp`, `equation_B_25_prime`: `exp G = y H(φ⁻¹)`, and
  `continuousChoice_log_H_exp_utility`: `ln H(e^{V}) = G` by linear homogeneity of `H`.
* **Theorem 2 (a)** `continuousChoiceTheorem2_a`: if the choice probability is McFadden's
  `P_j = ∂ ln H(e^u)/∂u_j` at `u_k = ln y − ln φ_k` (the conclusion (B.6) of Theorem 1, taken
  as a hypothesis), then `c_j P_j = −(∂G/∂p_j)/(∂G/∂y)`.
* **Theorem 2 (b)** `continuousChoiceTheorem2_b`: if the expected maximum of `u_k + ε_k` equals
  `ln H(e^u)` plus a constant (the expected-maximum identity of the extreme-value model, an
  explicit hypothesis), then the expected maximum of the utilities (B.21) is `G` plus the same
  constant. `continuousChoiceTheorem2_b_instance` exhibits an instance (`H` linear).
* `continuousChoice_roy_ratio_exp`: Roy's ratio is the same for `G` and `G̃ = exp G`.
* `continuousChoice_logSumExp_hasDerivAt`: the logit gradient of `ln Σ e^{u_k}` (used for the
  instance `H = Σ` of Theorem 2 in Example 3).
-/

namespace Feenstra.DiscreteChoice

open Real

variable {ι : Type*}

/-- Feenstra, (B.21), p. 437: the deterministic part `ln y − ln φ(p_j, z_j)` of the utility of
product `j` (the random term `ε_j` is added separately). -/
noncomputable def continuousChoiceUtility (φ : ι → ℝ → ℝ) (p : ι → ℝ) (y : ℝ) (j : ι) : ℝ :=
  Real.log y - Real.log (φ j (p j))

/-- Feenstra, (B.24), p. 437: expected demand `X_j = c_j P_j`. -/
def continuousChoiceExpectedDemand (c P : ℝ) : ℝ := c * P

/-- Feenstra, (B.25), p. 438: the aggregate indirect utility `G = ln y + ln H(φ_1⁻¹, …, φ_N⁻¹)`. -/
noncomputable def continuousChoiceAggregate (H : (ι → ℝ) → ℝ) (φ : ι → ℝ → ℝ) (p : ι → ℝ)
    (y : ℝ) : ℝ :=
  Real.log y + Real.log (H fun k => (φ k (p k))⁻¹)

/-- Feenstra, (B.25′), p. 438: the transformed aggregate utility `G̃ = y H(φ_1⁻¹, …, φ_N⁻¹)`. -/
noncomputable def continuousChoiceAggregateExp (H : (ι → ℝ) → ℝ) (φ : ι → ℝ → ℝ) (p : ι → ℝ)
    (y : ℝ) : ℝ :=
  y * H fun k => (φ k (p k))⁻¹

/-- Feenstra, Theorem 1 (i), p. 430: `H` is homogeneous of degree one (on the positive orthant). -/
def continuousChoiceHomogeneous (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : ι → ℝ, (∀ k, 0 < x k) → H (t • x) = t * H x

/-- The linear generator `H(x) = Σ x_k` of (B.7) is homogeneous of degree one. -/
theorem continuousChoiceHomogeneous_sum [Fintype ι] :
    continuousChoiceHomogeneous (fun x : ι → ℝ => ∑ k, x k) := by
  intro t _ x _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Feenstra, (B.23), p. 437: Roy's identity applied to (B.21) gives the quantity demanded
`c_j = −(∂V_j/∂p_j)/(∂V_j/∂y) = y · ∂ ln φ/∂p_j`, for any random term `ε`. -/
theorem equation_B_23 {φ : ℝ → ℝ} {p y ε φ' Vp Vy : ℝ} (hy : 0 < y) (hφ : 0 < φ p)
    (hφ' : HasDerivAt φ φ' p)
    (hVp : HasDerivAt (fun t => Real.log y - Real.log (φ t) + ε) Vp p)
    (hVy : HasDerivAt (fun t => Real.log t - Real.log (φ p) + ε) Vy y) :
    -(Vp / Vy) = y * (φ' / φ p) := by
  have h1 : HasDerivAt (fun t => Real.log y - Real.log (φ t) + ε) (-(φ' / φ p)) p := by
    have := ((hφ'.log hφ.ne').const_sub (Real.log y)).add_const ε
    simpa [zero_sub] using this
  have h2 : HasDerivAt (fun t => Real.log t - Real.log (φ p) + ε) y⁻¹ y := by
    have := ((Real.hasDerivAt_log hy.ne').sub_const (Real.log (φ p))).add_const ε
    simpa using this
  rw [hVp.unique h1, hVy.unique h2]
  field_simp

/-- Existence of the derivatives used in (B.23): `∂V_j/∂p_j = −φ'/φ`. -/
theorem continuousChoiceUtility_hasDerivAt_price {φ : ℝ → ℝ} {p y ε φ' : ℝ} (hφ : 0 < φ p)
    (hφ' : HasDerivAt φ φ' p) :
    HasDerivAt (fun t => Real.log y - Real.log (φ t) + ε) (-(φ' / φ p)) p := by
  have := ((hφ'.log hφ.ne').const_sub (Real.log y)).add_const ε
  simpa [zero_sub] using this

/-- Existence of the derivatives used in (B.23): `∂V_j/∂y = 1/y`. -/
theorem continuousChoiceUtility_hasDerivAt_income {φ : ℝ → ℝ} {p y ε : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => Real.log t - Real.log (φ p) + ε) y⁻¹ y := by
  have := ((Real.hasDerivAt_log hy.ne').sub_const (Real.log (φ p))).add_const ε
  simpa using this

/-- Linear homogeneity of `H` at the utilities (B.21): `H(e^{V_1}, …, e^{V_N}) = y H(φ⁻¹)`. -/
theorem continuousChoice_H_exp_utility {H : (ι → ℝ) → ℝ} (hH : continuousChoiceHomogeneous H)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k)) :
    H (fun k => Real.exp (continuousChoiceUtility φ p y k)) =
      continuousChoiceAggregateExp H φ p y := by
  have hfun : (fun k => Real.exp (continuousChoiceUtility φ p y k)) =
      y • fun k => (φ k (p k))⁻¹ := by
    funext k
    simp only [continuousChoiceUtility, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_sub, Real.exp_log hy, Real.exp_log (hφ k), div_eq_mul_inv]
  rw [hfun, hH y hy _ (fun k => inv_pos.mpr (hφ k))]
  rfl

/-- Feenstra, p. 438: by linear homogeneity, `G = ln H(e^{V_1}, …, e^{V_N})`, McFadden's (B.5)
evaluated at the utilities (B.21). -/
theorem continuousChoice_log_H_exp_utility {H : (ι → ℝ) → ℝ}
    (hH : continuousChoiceHomogeneous H) {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y)
    (hφ : ∀ k, 0 < φ k (p k)) (hHpos : 0 < H fun k => (φ k (p k))⁻¹) :
    Real.log (H fun k => Real.exp (continuousChoiceUtility φ p y k)) =
      continuousChoiceAggregate H φ p y := by
  rw [continuousChoice_H_exp_utility hH hy hφ, continuousChoiceAggregateExp,
    Real.log_mul hy.ne' hHpos.ne']
  rfl

/-- Feenstra, (B.25′), p. 438: `G̃ = exp(G) = y H(φ_1⁻¹, …, φ_N⁻¹)`. -/
theorem equation_B_25_prime {H : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ}
    (hy : 0 < y) (hHpos : 0 < H fun k => (φ k (p k))⁻¹) :
    Real.exp (continuousChoiceAggregate H φ p y) = continuousChoiceAggregateExp H φ p y := by
  rw [continuousChoiceAggregate, Real.exp_add, Real.exp_log hy, Real.exp_log hHpos]
  rfl

/-- Changing the price of product `j` changes only the `j`-th argument of `H` in (B.25). -/
theorem continuousChoice_update_inv [DecidableEq ι] (φ : ι → ℝ → ℝ) (p : ι → ℝ) (j : ι) (t : ℝ) :
    (fun k => (φ k (Function.update p j t k))⁻¹) =
      Function.update (fun k => (φ k (p k))⁻¹) j (φ j t)⁻¹ := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- The derivative of (B.25) in the price `p_j`: `∂G/∂p_j = H_j(φ⁻¹) (−φ_j'/φ_j²) / H(φ⁻¹)`,
where `H_j` is the partial derivative of `H` in its `j`-th argument. -/
theorem continuousChoiceAggregate_hasDerivAt_price [DecidableEq ι] {H : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ}
    {p : ι → ℝ} {y Hj φ' : ℝ} (j : ι) (hφ : 0 < φ j (p j))
    (hHpos : 0 < H fun k => (φ k (p k))⁻¹)
    (hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) Hj
      (φ j (p j))⁻¹)
    (hφ' : HasDerivAt (φ j) φ' (p j)) :
    HasDerivAt (fun t => continuousChoiceAggregate H φ (Function.update p j t) y)
      (Hj * (-φ' / φ j (p j) ^ 2) / H fun k => (φ k (p k))⁻¹) (p j) := by
  set q : ι → ℝ := fun k => (φ k (p k))⁻¹ with hq
  have hinv : HasDerivAt (fun t => (φ j t)⁻¹) (-φ' / φ j (p j) ^ 2) (p j) :=
    hφ'.fun_inv hφ.ne'
  have hcomp := hHj.comp (p j) hinv
  simp only [Function.comp_def] at hcomp
  have hval : H (Function.update q j (φ j (p j))⁻¹) = H q := by
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp [hq]
    · simp [Function.update_of_ne hk]
  have hlog := (hcomp.log (by rw [hval]; exact hHpos.ne')).const_add (Real.log y)
  rw [hval] at hlog
  have hfun : (fun t => continuousChoiceAggregate H φ (Function.update p j t) y) =
      fun t => Real.log y + Real.log (H (Function.update q j (φ j t)⁻¹)) := by
    funext t
    simp only [continuousChoiceAggregate]
    rw [continuousChoice_update_inv]
  rw [hfun]
  exact hlog

/-- The derivative of (B.25) in income: `∂G/∂y = 1/y`. -/
theorem continuousChoiceAggregate_hasDerivAt_income {H : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ}
    {p : ι → ℝ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => continuousChoiceAggregate H φ p t) y⁻¹ y := by
  have := (Real.hasDerivAt_log hy.ne').add_const (Real.log (H fun k => (φ k (p k))⁻¹))
  simpa [continuousChoiceAggregate] using this

/-- McFadden's choice probability (B.6), `P_j = ∂ ln H(e^u)/∂u_j`, evaluated at the utilities
(B.21), equals `H_j(φ⁻¹) φ_j⁻¹ / H(φ⁻¹)` (by linear homogeneity of `H`). -/
theorem continuousChoice_choiceProb_eq [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : continuousChoiceHomogeneous H)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y Hj P : ℝ} (j : ι) (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k))
    (hHpos : 0 < H fun k => (φ k (p k))⁻¹)
    (hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) Hj
      (φ j (p j))⁻¹)
    (hP : HasDerivAt
      (fun t => Real.log (H fun k =>
        Real.exp (Function.update (continuousChoiceUtility φ p y) j t k)))
      P (continuousChoiceUtility φ p y j)) :
    P = Hj * (φ j (p j))⁻¹ / H fun k => (φ k (p k))⁻¹ := by
  set q : ι → ℝ := fun k => (φ k (p k))⁻¹ with hq
  set u := continuousChoiceUtility φ p y with hu
  have hqpos : ∀ k, 0 < q k := fun k => inv_pos.mpr (hφ k)
  have hexpu : ∀ k, Real.exp (u k) = y * q k := by
    intro k
    simp only [hu, hq, continuousChoiceUtility]
    rw [Real.exp_sub, Real.exp_log hy, Real.exp_log (hφ k), div_eq_mul_inv]
  have hfun : (fun t => Real.log (H fun k => Real.exp (Function.update u j t k))) =
      fun t => Real.log (y * H (Function.update q j (Real.exp t / y))) := by
    funext t
    have hpos : ∀ k, 0 < Function.update q j (Real.exp t / y) k := by
      intro k
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]; positivity
      · rw [Function.update_of_ne hk]; exact hqpos k
    rw [← hH y hy _ hpos]
    congr 2
    funext k
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]; field_simp
    · simp only [Function.update_of_ne hk, Pi.smul_apply, smul_eq_mul]; exact hexpu k
  have hg : HasDerivAt (fun t => Real.exp t / y) (Real.exp (u j) / y) (u j) :=
    (Real.hasDerivAt_exp (u j)).div_const y
  have hgj : Real.exp (u j) / y = q j := by rw [hexpu j]; field_simp
  rw [hgj] at hg
  have hHj' : HasDerivAt (fun s => H (Function.update q j s)) Hj (Real.exp (u j) / y) := by
    rw [hgj]; exact hHj
  have hcomp := hHj'.comp (u j) hg
  have hval : H (Function.update q j (Real.exp (u j) / y)) = H q := by
    rw [hgj, Function.update_eq_self]
  have hmul := hcomp.const_mul y
  have hlog := hmul.log (by
    simp only [Function.comp_apply]; rw [hval]; exact (mul_pos hy hHpos).ne')
  simp only [Function.comp_apply] at hlog
  rw [hval] at hlog
  rw [hfun] at hP
  rw [hP.unique hlog, hq]
  field_simp

/-- Feenstra, **Theorem 2 (a)**, p. 438. Let `H` be homogeneous of degree one and
differentiable in its `j`-th argument at `φ⁻¹`. Suppose the probability of choosing `j` is
McFadden's `P_j = ∂ ln H(e^{u})/∂u_j` at the utilities `u_k = ln y − ln φ_k` of (B.21) (the
conclusion (B.6) of Theorem 1, taken as a hypothesis), and the quantity `c_j` is given by Roy's
identity (B.23). Then the expected demand (B.24) `c_j P_j` equals `−(∂G/∂p_j)/(∂G/∂y)` with
`G` from (B.25). -/
theorem continuousChoiceTheorem2_a [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : continuousChoiceHomogeneous H)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y Hj φ' P ε Vp Vy Gp Gy : ℝ} (j : ι) (hy : 0 < y)
    (hφ : ∀ k, 0 < φ k (p k)) (hHpos : 0 < H fun k => (φ k (p k))⁻¹)
    (hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) Hj
      (φ j (p j))⁻¹)
    (hφ' : HasDerivAt (φ j) φ' (p j))
    (hP : HasDerivAt
      (fun t => Real.log (H fun k =>
        Real.exp (Function.update (continuousChoiceUtility φ p y) j t k)))
      P (continuousChoiceUtility φ p y j))
    (hVp : HasDerivAt (fun t => Real.log y - Real.log (φ j t) + ε) Vp (p j))
    (hVy : HasDerivAt (fun t => Real.log t - Real.log (φ j (p j)) + ε) Vy y)
    (hGp : HasDerivAt (fun t => continuousChoiceAggregate H φ (Function.update p j t) y) Gp
      (p j))
    (hGy : HasDerivAt (fun t => continuousChoiceAggregate H φ p t) Gy y) :
    continuousChoiceExpectedDemand (-(Vp / Vy)) P = -(Gp / Gy) := by
  have hc := equation_B_23 hy (hφ j) hφ' hVp hVy
  have hPe := continuousChoice_choiceProb_eq hH j hy hφ hHpos hHj hP
  have hGp' := hGp.unique
    (continuousChoiceAggregate_hasDerivAt_price (y := y) j (hφ j) hHpos hHj hφ')
  have hGy' := hGy.unique (continuousChoiceAggregate_hasDerivAt_income (H := H) (φ := φ)
    (p := p) hy)
  have hφj := (hφ j).ne'
  have hHne := hHpos.ne'
  rw [continuousChoiceExpectedDemand, hc, hPe, hGp', hGy']
  field_simp

/-- Feenstra, **Theorem 2 (b)**, p. 438. Suppose the extreme-value model with generator `H`
satisfies the expected-maximum identity `E max_k (u_k + ε_k) = ln H(e^{u}) + C` for every
utility vector `u` (for `H` linear this is the Gumbel expected maximum, with `C` Euler's
constant). Then the expected maximum of the utilities (B.21) equals `G` of (B.25) plus the same
constant `C`. -/
theorem continuousChoiceTheorem2_b {H : (ι → ℝ) → ℝ} (hH : continuousChoiceHomogeneous H)
    {Emax : (ι → ℝ) → ℝ} {C : ℝ}
    (hEmax : ∀ u : ι → ℝ, Emax u = Real.log (H fun k => Real.exp (u k)) + C)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k))
    (hHpos : 0 < H fun k => (φ k (p k))⁻¹) :
    Emax (continuousChoiceUtility φ p y) = continuousChoiceAggregate H φ p y + C := by
  rw [hEmax, continuousChoice_log_H_exp_utility hH hy hφ hHpos]

/-- An instance of the hypotheses of Theorem 2 (b): `H` linear (B.7), the expected maximum
`ln Σ e^{u_k} + γ` with Euler's constant `γ`, and (B.21) with `φ_k = p_k` and income `y = 1`
(any positive prices). -/
theorem continuousChoiceTheorem2_b_instance [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ k, 0 < p k) :
    (fun u : ι → ℝ => Real.log (∑ k, Real.exp (u k)) + Real.eulerMascheroniConstant)
        (continuousChoiceUtility (fun _ t => t) p 1) =
      continuousChoiceAggregate (fun x : ι → ℝ => ∑ k, x k) (fun _ t => t) p 1 +
        Real.eulerMascheroniConstant := by
  refine continuousChoiceTheorem2_b continuousChoiceHomogeneous_sum (fun _ => rfl) one_pos hp ?_
  exact Finset.sum_pos (fun k _ => inv_pos.mpr (hp k)) Finset.univ_nonempty

/-- Feenstra, p. 438 (and survey misprint on (B.27), (B.29)): Roy's ratio is the same for `G`
and for the monotone transform `G̃ = exp(G)`, so demands may be computed from either. -/
theorem continuousChoice_roy_ratio_exp {a b : ℝ → ℝ} {x y Ga Gb Ta Tb : ℝ} (hab : a x = b y)
    (ha : HasDerivAt a Ga x) (hb : HasDerivAt b Gb y)
    (hTa : HasDerivAt (fun t => Real.exp (a t)) Ta x)
    (hTb : HasDerivAt (fun t => Real.exp (b t)) Tb y) :
    -(Ta / Tb) = -(Ga / Gb) := by
  rw [hTa.unique ha.exp, hTb.unique hb.exp, hab]
  have := Real.exp_pos (b y)
  by_cases hG : Gb = 0
  · simp [hG]
  · field_simp

/-- A sum over products in which only the `j`-th price varies has the derivative of the `j`-th
term. -/
theorem continuousChoice_hasDerivAt_sum_update [Fintype ι] [DecidableEq ι] (g : ι → ℝ → ℝ)
    (p : ι → ℝ) (j : ι) {d : ℝ}
    (hg : HasDerivAt (g j) d (p j)) :
    HasDerivAt (fun t => ∑ k, g k (Function.update p j t k)) d (p j) := by
  have h : ∀ k ∈ (Finset.univ : Finset ι), HasDerivAt (fun t => g k (Function.update p j t k))
      (if k = j then d else 0) (p j) := by
    intro k _
    by_cases hk : k = j
    · subst hk; simpa using hg
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := HasDerivAt.fun_sum h
  simpa using this

/-- The logit gradient: `∂ ln Σ_k e^{u_k}/∂u_j = e^{u_j}/Σ_k e^{u_k}` (McFadden's (B.6) for the
linear generator (B.7)). -/
theorem continuousChoice_logSumExp_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => Real.log (∑ k, Real.exp (Function.update u j t k)))
      (Real.exp (u j) / ∑ k, Real.exp (u k)) (u j) := by
  have hs := continuousChoice_hasDerivAt_sum_update (fun _ t => Real.exp t) u j
    (Real.hasDerivAt_exp (u j))
  have hpos : 0 < ∑ k, Real.exp (Function.update u j (u j) k) := by
    rw [Function.update_eq_self]
    exact Finset.sum_pos (fun k _ => Real.exp_pos (u k)) Finset.univ_nonempty
  have := hs.log hpos.ne'
  simpa [Function.update_eq_self] using this

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example 3: the CES demand system (Feenstra, Appendix B, pp. 438–439)

Utility (B.26) `V_j = ln y − α ln(p_j/f_j) + ε_j` with `α > 0` (`f_j = f(z_j)` the perceived
quality), `H` linear (B.7).

* (B.26) `equation_B_26`: (B.26) is (B.21) with `φ_j(p) = (p/f_j)^α` (`cesChoicePhi`).
* (B.27) `equation_B_27`: `exp G = y Σ_j (p_j/f_j)^{−α}` (`cesChoiceAggregate`); the printed
  label `G` is really `G̃ = exp G`: `equation_B_27_printed_false`.
* (B.28) `equation_B_28`: Roy's identity on `G̃` gives
  `X_j = y α p_j^{−α−1} f_j^{α} / Σ_k (p_k/f_k)^{−α}` (`cesChoiceDemand`), with exact
  derivatives.
* `equation_B_28_theorem2`: the same demand is `c_j P_j` with the Roy quantity `c_j = αy/p_j`
  and the logit probability `P_j = e^{V_j}/Σ e^{V_k}`, obtained by applying Theorem 2 (a)
  (`continuousChoiceTheorem2_a`) with every hypothesis discharged — this is the instance
  showing that Theorem 2 (a)'s hypotheses are satisfiable.
* σ = 1 + α: `cesChoice_relativeDemand` (`X_i/X_j = (f_i/f_j)^α (p_i/p_j)^{−(1+α)}`),
  `cesChoice_elasticity` (`d ln(X_i/X_j)/d ln(p_i/p_j) = −(1+α)`), and
  `cesChoice_twoGood_obstfeldRogoff`: with two products this is the Obstfeld–Rogoff CES demand
  with `θ = 1 + α`, so their `cesDemand_elasticity` gives elasticity `1 + α`.
-/

namespace Feenstra.DiscreteChoice

open Real Filter Topology

variable {ι : Type*}

/-- Feenstra, (B.26), p. 438: the price term `φ_j(p) = (p/f(z_j))^α` of Example 3. -/
noncomputable def cesChoicePhi (α : ℝ) (f : ι → ℝ) : ι → ℝ → ℝ := fun k t => (t / f k) ^ α

/-- Feenstra, (B.27), p. 439 (corrected label): `G̃ = y Σ_j [p_j/f(z_j)]^{−α}`. -/
noncomputable def cesChoiceAggregate [Fintype ι] (α : ℝ) (f p : ι → ℝ) (y : ℝ) : ℝ :=
  y * ∑ k, (p k / f k) ^ (-α)

/-- Feenstra, (B.28), p. 439: `X_j = y · (α p_j^{−α−1}/f(z_j)^{−α}) / Σ_k [p_k/f(z_k)]^{−α}`. -/
noncomputable def cesChoiceDemand [Fintype ι] (α : ℝ) (f p : ι → ℝ) (y : ℝ) (j : ι) : ℝ :=
  y * (α * p j ^ (-α - 1) / f j ^ (-α) / ∑ k, (p k / f k) ^ (-α))

/-- Feenstra, (B.26), p. 438: `ln y − α ln(p_j/f_j) + ε` is the utility (B.21) with
`φ_j(p) = (p/f_j)^α`. -/
theorem equation_B_26 {α ε y : ℝ} {f p : ι → ℝ} (j : ι) (hf : 0 < f j) (hp : 0 < p j) :
    Real.log y - α * Real.log (p j / f j) + ε =
      continuousChoiceUtility (cesChoicePhi α f) p y j + ε := by
  simp only [continuousChoiceUtility, cesChoicePhi]
  rw [Real.log_rpow (div_pos hp hf)]

/-- `φ_j⁻¹ = (p_j/f_j)^{−α}` in Example 3. -/
theorem cesChoicePhi_inv {α : ℝ} {f p : ι → ℝ} (k : ι) (hf : 0 < f k) (hp : 0 < p k) :
    (cesChoicePhi α f k (p k))⁻¹ = (p k / f k) ^ (-α) := by
  simp only [cesChoicePhi]
  rw [Real.rpow_neg (div_pos hp hf).le]

/-- Feenstra, (B.27), p. 439: with `H` linear (B.7), `exp G = y Σ_j (p_j/f_j)^{−α}`. -/
theorem equation_B_27 [Fintype ι] [Nonempty ι] {α y : ℝ} {f p : ι → ℝ} (hy : 0 < y)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    Real.exp (continuousChoiceAggregate (fun x : ι → ℝ => ∑ k, x k) (cesChoicePhi α f) p y) =
      cesChoiceAggregate α f p y := by
  have hpos : 0 < ∑ k, (cesChoicePhi α f k (p k))⁻¹ := by
    refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    rw [cesChoicePhi_inv k (hf k) (hp k)]
    exact Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _
  rw [equation_B_25_prime hy hpos, continuousChoiceAggregateExp, cesChoiceAggregate]
  congr 1
  exact Finset.sum_congr rfl fun k _ => cesChoicePhi_inv k (hf k) (hp k)

/-- Feenstra, (B.27), p. 439, as printed: the label `G` cannot be right, since `G` of (B.25)
is `ln y + ln H`, not `y Σ (p_j/f_j)^{−α}` (which is `G̃ = exp G`). Counterexample: one product,
`α = y = p = f = 1`, where `G = 0` but `y Σ (p/f)^{−α} = 1`. -/
theorem equation_B_27_printed_false :
    ¬ ∀ (α y : ℝ) (f p : Fin 1 → ℝ), 0 < α → 0 < y → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      continuousChoiceAggregate (fun x : Fin 1 → ℝ => ∑ k, x k) (cesChoicePhi α f) p y =
        cesChoiceAggregate α f p y := by
  intro h
  have h1 := h 1 1 (fun _ => 1) (fun _ => 1) one_pos one_pos (fun _ => one_pos) fun _ => one_pos
  simp [continuousChoiceAggregate, cesChoiceAggregate, cesChoicePhi] at h1

/-- The derivative of `(t/f)^{−α}`: `−α p^{−α−1}/f^{−α}` (at `p, f > 0`). -/
theorem cesChoice_term_hasDerivAt {α p fk : ℝ} (hf : 0 < fk) (hp : 0 < p) :
    HasDerivAt (fun t => (t / fk) ^ (-α)) (-(α * p ^ (-α - 1) / fk ^ (-α))) p := by
  have h := ((hasDerivAt_id' p).div_const fk).rpow_const (p := -α)
    (Or.inl (div_pos hp hf).ne')
  convert h using 1
  rw [Real.div_rpow hp.le hf.le]
  have hfa : fk ^ (-α) = fk ^ (-α - 1) * fk := by
    rw [← Real.rpow_add_one hf.ne']; ring_nf
  have h1 := Real.rpow_pos_of_pos hf (-α - 1)
  rw [hfa]
  field_simp

/-- The price derivative of (B.27): `∂G̃/∂p_j = −y α p_j^{−α−1}/f_j^{−α}`. -/
theorem cesChoiceAggregate_hasDerivAt_price [Fintype ι] [DecidableEq ι] {α y : ℝ}
    {f p : ι → ℝ} (j : ι) (hf : 0 < f j) (hp : 0 < p j) :
    HasDerivAt (fun t => cesChoiceAggregate α f (Function.update p j t) y)
      (y * -(α * p j ^ (-α - 1) / f j ^ (-α))) (p j) := by
  have hs := continuousChoice_hasDerivAt_sum_update (fun k t => (t / f k) ^ (-α)) p j
    (cesChoice_term_hasDerivAt hf hp)
  exact hs.const_mul y

/-- The income derivative of (B.27): `∂G̃/∂y = Σ_k (p_k/f_k)^{−α}`. -/
theorem cesChoiceAggregate_hasDerivAt_income [Fintype ι] {α y : ℝ} {f p : ι → ℝ} :
    HasDerivAt (fun t => cesChoiceAggregate α f p t) (∑ k, (p k / f k) ^ (-α)) y := by
  have := (hasDerivAt_id y).mul_const (∑ k, (p k / f k) ^ (-α))
  simpa [cesChoiceAggregate] using this

/-- Feenstra, (B.28), p. 439: Roy's identity on the CES aggregate utility (B.27),
`−(∂G̃/∂p_j)/(∂G̃/∂y) = y α p_j^{−α−1} f_j^{α} / Σ_k (p_k/f_k)^{−α}`. -/
theorem equation_B_28 [Fintype ι] [DecidableEq ι] {α y Gp Gy : ℝ} {f p : ι → ℝ} (j : ι)
    (hf : 0 < f j) (hp : 0 < p j)
    (hGp : HasDerivAt (fun t => cesChoiceAggregate α f (Function.update p j t) y) Gp (p j))
    (hGy : HasDerivAt (fun t => cesChoiceAggregate α f p t) Gy y) :
    -(Gp / Gy) = cesChoiceDemand α f p y j := by
  rw [hGp.unique (cesChoiceAggregate_hasDerivAt_price j hf hp),
    hGy.unique cesChoiceAggregate_hasDerivAt_income, cesChoiceDemand]
  ring

/-- Feenstra, Example 3, p. 439: the CES demand (B.28) is the Theorem 2 (a) expected demand
`c_j P_j`, with `c_j = α y/p_j` (Roy's identity (B.23) on (B.26)) and the logit probability
`P_j = e^{V_j}/Σ_k e^{V_k}`; obtained by applying `continuousChoiceTheorem2_a` (all its
hypotheses discharged for `H` linear) and the invariance of Roy's ratio under `G̃ = exp G`. -/
theorem equation_B_28_theorem2 [Fintype ι] [Nonempty ι] {α y : ℝ}
    {f p : ι → ℝ} (j : ι) (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    continuousChoiceExpectedDemand (α * y / p j)
        (Real.exp (continuousChoiceUtility (cesChoicePhi α f) p y j) /
          ∑ k, Real.exp (continuousChoiceUtility (cesChoicePhi α f) p y k)) =
      cesChoiceDemand α f p y j := by
  classical
  set φ := cesChoicePhi α f with hφdef
  set H : (ι → ℝ) → ℝ := fun x => ∑ k, x k with hHdef
  have hφ : ∀ k, 0 < φ k (p k) := fun k => Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _
  have hHpos : 0 < H fun k => (φ k (p k))⁻¹ :=
    Finset.sum_pos (fun k _ => inv_pos.mpr (hφ k)) Finset.univ_nonempty
  have hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) 1
      (φ j (p j))⁻¹ :=
    continuousChoice_hasDerivAt_sum_update (fun _ t => t) (fun k => (φ k (p k))⁻¹) j
      (hasDerivAt_id _)
  set φ' := (f j)⁻¹ * α * (p j / f j) ^ (α - 1) with hφ'def
  have hφ' : HasDerivAt (φ j) φ' (p j) := by
    have h0 := ((hasDerivAt_id (p j)).div_const (f j)).rpow_const (p := α)
      (Or.inl (div_pos (hp j) (hf j)).ne')
    simp only [id_eq, one_div] at h0
    exact h0
  have hP := continuousChoice_logSumExp_hasDerivAt (continuousChoiceUtility φ p y) j
  have hVp := continuousChoiceUtility_hasDerivAt_price (y := y) (ε := 0) (hφ j) hφ'
  have hVy := continuousChoiceUtility_hasDerivAt_income (φ := φ j) (p := p j) (ε := 0) hy
  have hGp := continuousChoiceAggregate_hasDerivAt_price (H := H) (y := y) j (hφ j) hHpos hHj hφ'
  have hGy := continuousChoiceAggregate_hasDerivAt_income (H := H) (φ := φ) (p := p) hy
  have hT := continuousChoiceTheorem2_a continuousChoiceHomogeneous_sum j hy hφ hHpos hHj hφ'
    hP hVp hVy hGp hGy
  -- the Roy quantity `c_j = α y / p_j`
  have hc : -(-(φ' / φ j (p j)) / y⁻¹) = α * y / p j := by
    have hpf := div_pos (hp j) (hf j)
    simp only [hφ'def, hφdef, cesChoicePhi]
    rw [Real.rpow_sub_one hpf.ne']
    have := Real.rpow_pos_of_pos hpf α
    have := hf j
    field_simp
  rw [hc] at hT
  rw [hT]
  -- `exp G = G̃` near `p`, so Roy's ratio of `G` equals that of `G̃`
  have hev : ∀ᶠ t in 𝓝 (p j), Real.exp (continuousChoiceAggregate H φ (Function.update p j t) y)
      = cesChoiceAggregate α f (Function.update p j t) y := by
    filter_upwards [Ioi_mem_nhds (hp j)] with t ht
    refine equation_B_27 hy hf fun k => ?_
    by_cases hk : k = j
    · subst hk; simpa using ht
    · rw [Function.update_of_ne hk]; exact hp k
  have hTa := (cesChoiceAggregate_hasDerivAt_price (α := α) (y := y) j (hf j)
    (hp j)).congr_of_eventuallyEq hev
  have hev' : ∀ᶠ t in 𝓝 y, Real.exp (continuousChoiceAggregate H φ p t)
      = cesChoiceAggregate α f p t := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact equation_B_27 ht hf hp
  have hTb := (cesChoiceAggregate_hasDerivAt_income (α := α) (f := f) (p := p)
    (y := y)).congr_of_eventuallyEq hev'
  rw [← continuousChoice_roy_ratio_exp
    (a := fun t => continuousChoiceAggregate H φ (Function.update p j t) y)
    (b := fun t => continuousChoiceAggregate H φ p t)
    (by simp only [Function.update_eq_self]) hGp hGy hTa hTb]
  rw [cesChoiceDemand]
  ring

/-- Feenstra, p. 439: relative CES demand,
`X_i/X_j = (f_i/f_j)^α (p_i/p_j)^{−(1+α)}`. -/
theorem cesChoice_relativeDemand [Fintype ι] [Nonempty ι] {α y : ℝ} {f p : ι → ℝ} (i j : ι)
    (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    cesChoiceDemand α f p y i / cesChoiceDemand α f p y j =
      (f i / f j) ^ α * (p i / p j) ^ (-(1 + α)) := by
  have hS : 0 < ∑ k, (p k / f k) ^ (-α) :=
    Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _)
      Finset.univ_nonempty
  have he : -α - 1 = -(1 + α) := by ring
  simp only [cesChoiceDemand, he]
  rw [Real.div_rpow (hf i).le (hf j).le, Real.div_rpow (hp i).le (hp j).le,
    Real.rpow_neg (hf i).le, Real.rpow_neg (hf j).le]
  have := Real.rpow_pos_of_pos (hf i) α
  have := Real.rpow_pos_of_pos (hf j) α
  have := Real.rpow_pos_of_pos (hp i) (-(1 + α))
  have := Real.rpow_pos_of_pos (hp j) (-(1 + α))
  field_simp

/-- A relative demand of the form `C r^{−σ}` has elasticity `σ` in `ln r`:
`d ln(C e^{−σ s})/ds = −σ`. -/
theorem cesChoice_logRatio_hasDerivAt {C σ : ℝ} (hC : 0 < C) (s : ℝ) :
    HasDerivAt (fun s => Real.log (C * Real.exp s ^ (-σ))) (-σ) s := by
  have hfun : (fun s => Real.log (C * Real.exp s ^ (-σ))) = fun s => Real.log C + -σ * s := by
    funext s
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (Real.exp_pos s) _).ne',
      Real.log_rpow (Real.exp_pos s), Real.log_exp]
  rw [hfun]
  simpa using ((hasDerivAt_id s).const_mul (-σ)).const_add (Real.log C)

/-- Feenstra, p. 439: the elasticity of substitution of the CES system (B.27)–(B.28) is
`σ = 1 + α`: along relative prices `p_i/p_j = e^s`, `d ln(X_i/X_j)/ds = −(1 + α)`. -/
theorem cesChoice_elasticity {α fi fj : ℝ} (hfi : 0 < fi) (hfj : 0 < fj) (s : ℝ) :
    HasDerivAt (fun s => Real.log ((fi / fj) ^ α * Real.exp s ^ (-(1 + α)))) (-(1 + α)) s :=
  cesChoice_logRatio_hasDerivAt (Real.rpow_pos_of_pos (div_pos hfi hfj) α) s

/-- Feenstra, Example 3 with two products and the first price normalised to one: the CES
demand ratio `X_0/X_1` equals the Obstfeld–Rogoff ratio `C_T/C_N` of their (16), with
elasticity `θ = 1 + α` and weight `γ = f_0^α/(f_0^α + f_1^α)`. -/
theorem cesChoice_twoGood_obstfeldRogoff {α y p1 Z : ℝ} {f : Fin 2 → ℝ} (hα : 0 < α)
    (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp1 : 0 < p1) (hZ : Z ≠ 0) :
    cesChoiceDemand α f ![1, p1] y 0 / cesChoiceDemand α f ![1, p1] y 1 =
      ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandT
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) p1 Z /
        ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandN
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) p1 Z := by
  have hp : ∀ k, 0 < (![1, p1] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hp1
  rw [cesChoice_relativeDemand 0 1 hα hy hf hp]
  have ha := Real.rpow_pos_of_pos (hf 0) α
  have hb := Real.rpow_pos_of_pos (hf 1) α
  have hγ0 : 0 < f 0 ^ α / (f 0 ^ α + f 1 ^ α) := by positivity
  have hγ1 : f 0 ^ α / (f 0 ^ α + f 1 ^ α) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hD := (ObstfeldRogoff.RealExchangeRate.CESIndex.cesDenom_pos (θ := 1 + α) hγ0 hγ1
    hp1).ne'
  have hq := Real.rpow_pos_of_pos hp1 (-(1 + α))
  simp only [ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandT,
    ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandN]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.div_rpow (hf 0).le (hf 1).le, one_div, Real.inv_rpow hp1.le,
    ← Real.rpow_neg hp1.le]
  have hab : f 0 ^ α + f 1 ^ α ≠ 0 := by positivity
  field_simp
  rw [← Real.rpow_add hp1, add_neg_cancel, Real.rpow_zero, add_sub_cancel_left, div_self hb.ne']

/-- Feenstra, p. 439: with two products the elasticity of substitution is `1 + α`, from the
Obstfeld–Rogoff elasticity theorem `cesDemand_elasticity` applied with `θ = 1 + α`. -/
theorem cesChoice_twoGood_elasticity {α y : ℝ} {f : Fin 2 → ℝ} (hα : 0 < α) (hy : 0 < y)
    (hf : ∀ k, 0 < f k) (x : ℝ) :
    HasDerivAt (fun x => Real.log (cesChoiceDemand α f ![1, Real.exp x] y 0 /
      cesChoiceDemand α f ![1, Real.exp x] y 1)) (1 + α) x := by
  have ha := Real.rpow_pos_of_pos (hf 0) α
  have hb := Real.rpow_pos_of_pos (hf 1) α
  have hγ0 : 0 < f 0 ^ α / (f 0 ^ α + f 1 ^ α) := by positivity
  have hγ1 : f 0 ^ α / (f 0 ^ α + f 1 ^ α) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hfun : (fun x => Real.log (cesChoiceDemand α f ![1, Real.exp x] y 0 /
      cesChoiceDemand α f ![1, Real.exp x] y 1)) = fun x => Real.log
        (ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandT
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) (Real.exp x) 1 /
        ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandN
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) (Real.exp x) 1) := by
    funext x
    rw [cesChoice_twoGood_obstfeldRogoff hα hy hf (Real.exp_pos x) one_ne_zero]
  rw [hfun]
  exact ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemand_elasticity hγ0 hγ1 one_ne_zero x

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example 4: the nested CES demand system (Feenstra, Appendix B, pp. 439–441)

Products `j : ι` are assigned to groups `grp j : κ` (the groups `g = 0, …, G` of the book, the
outside option among them), with nesting parameters `ρ g < 1` and `α > 0`. The inclusive value is
`D_g = Σ_{j ∈ J_g} (p_j/f_j)^{−α/(1−ρ_g)}` (`nestedCesInclusive`) and the aggregate utility
(B.29) is `G̃ = y Σ_g D_g^{1−ρ_g}` (`nestedCesAggregate`).

* (B.29) `equation_B_29_printed_false`: the printed label `G` is really `G̃ = exp G`.
* (B.30) `equation_B_30`: Roy's identity on (B.29) gives the three-factor demand
  `X_j = (αy/p_j) · (p_j/f_j)^{−α/(1−ρ_g)}/D_g · D_g^{1−ρ_g}/Σ_{g=0}^{G} D_g^{1−ρ_g}`
  (`nestedCesDemand`), with exact derivatives; `equation_B_30_printed_false`: the printed sum
  from `g = 1` is wrong.
* (B.31) `equation_B_31`: within-group relative demand; `equation_B_31_elasticity`: the
  within-group elasticity of substitution is `1 + α/(1−ρ_g) > 1`.
* (B.32) `equation_B_32_expenditure`, `equation_B_32`: group expenditure ratio
  `D_g^{1−ρ_g}/D_h^{1−ρ_h}`.
* `nestedCesPriceIndex` `P_g = D_g^{−(1−ρ_g)/α}`, `nestedCesPriceIndex_rpow`
  (`P_g^{−α} = D_g^{1−ρ_g}`); `nestedCesPriceIndex_printed_false`: the printed summand exponent
  `−α(1−ρ_g)` is wrong (it must be `−α/(1−ρ_g)`).
* (B.33) `equation_B_33`: the real-expenditure ratio is `(P_g/P_h)^{−α−1}`;
  `equation_B_33_elasticity`: the between-group elasticity is `1 + α`.
-/

namespace Feenstra.DiscreteChoice

open Real

variable {ι κ : Type*}

/-- Feenstra, p. 440: the inclusive value `D_g = Σ_{j ∈ J_g} [p_j/f(z_j)]^{−α/(1−ρ_g)}`. -/
noncomputable def nestedCesInclusive [Fintype ι] [DecidableEq κ] (α : ℝ) (ρ : κ → ℝ)
    (grp : ι → κ) (f p : ι → ℝ) (g : κ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => grp k = g), (p k / f k) ^ (-α / (1 - ρ g))

/-- Feenstra, (B.29), p. 439 (corrected label `G̃`): `G̃ = y Σ_{g=0}^{G} D_g^{1−ρ_g}`. -/
noncomputable def nestedCesAggregate [Fintype ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (ρ : κ → ℝ) (grp : ι → κ) (f p : ι → ℝ) (y : ℝ) : ℝ :=
  y * ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)

/-- Feenstra, (B.30), p. 440 (corrected: the group sum runs over `g = 0, …, G`): the
three-factor demand `(αy/p_j) · ([p_j/f_j]^{−α/(1−ρ_g)}/D_g) · (D_g^{1−ρ_g}/Σ_g D_g^{1−ρ_g})`. -/
noncomputable def nestedCesDemand [Fintype ι] [Fintype κ] [DecidableEq κ] (α : ℝ) (ρ : κ → ℝ)
    (grp : ι → κ) (f p : ι → ℝ) (y : ℝ) (j : ι) : ℝ :=
  α * y / p j *
    ((p j / f j) ^ (-α / (1 - ρ (grp j))) / nestedCesInclusive α ρ grp f p (grp j)) *
    (nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) /
      ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g))

/-- Feenstra, p. 440 (corrected exponent): the group price index `P_g = D_g^{−(1−ρ_g)/α}`. -/
noncomputable def nestedCesPriceIndex [Fintype ι] [DecidableEq κ] (α : ℝ) (ρ : κ → ℝ)
    (grp : ι → κ) (f p : ι → ℝ) (g : κ) : ℝ :=
  nestedCesInclusive α ρ grp f p g ^ (-(1 - ρ g) / α)

/-- The inclusive value of a nonempty group is positive. -/
theorem nestedCesInclusive_pos [Fintype ι] [DecidableEq κ] {α : ℝ} {ρ : κ → ℝ} {grp : ι → κ}
    {f p : ι → ℝ} (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) (j : ι) :
    0 < nestedCesInclusive α ρ grp f p (grp j) :=
  Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _)
    ⟨j, by simp⟩

/-- The sum `Σ_g D_g^{1−ρ_g}` is positive when some group is nonempty. -/
theorem nestedCes_sum_pos [Fintype ι] [Fintype κ] [DecidableEq κ] {α : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) (j : ι) :
    0 < ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
  refine Finset.sum_pos' (fun g _ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ =>
    (Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _).le) _) ⟨grp j, Finset.mem_univ _, ?_⟩
  exact Real.rpow_pos_of_pos (nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j) _

/-- The inclusive value of another group does not depend on the price of `j`. -/
theorem nestedCesInclusive_update_of_ne [Fintype ι] [DecidableEq ι] [DecidableEq κ] {α : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} {j : ι} {h : κ} (hh : grp j ≠ h) (t : ℝ) :
    nestedCesInclusive α ρ grp f (Function.update p j t) h = nestedCesInclusive α ρ grp f p h := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≠ j := by
    rintro rfl
    exact hh (Finset.mem_filter.mp hk).2
  rw [Function.update_of_ne hkj]

/-- The derivative of the own-group inclusive value in `p_j`:
`(1/f_j) e (p_j/f_j)^{e−1}` with `e = −α/(1−ρ_g)`. -/
theorem nestedCesInclusive_hasDerivAt [Fintype ι] [DecidableEq ι] [DecidableEq κ] {α : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι) (hf : 0 < f j) (hp : 0 < p j) :
    HasDerivAt (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) (grp j))
      (1 / f j * (-α / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1)) (p j) := by
  have hfun : (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) (grp j)) =
      fun t => ∑ k, (fun k s => if grp k = grp j then (s / f k) ^ (-α / (1 - ρ (grp j)))
        else 0) k (Function.update p j t k) := by
    funext t
    simp only [nestedCesInclusive, Finset.sum_filter]
  have hg : HasDerivAt (fun s => if grp j = grp j then (s / f j) ^ (-α / (1 - ρ (grp j)))
      else 0)
      (1 / f j * (-α / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1)) (p j) := by
    simp only [ite_true]
    exact ((hasDerivAt_id' (p j)).div_const (f j)).rpow_const (Or.inl (div_pos hp hf).ne')
  rw [hfun]
  exact continuousChoice_hasDerivAt_sum_update
    (fun k s => if grp k = grp j then (s / f k) ^ (-α / (1 - ρ (grp j))) else 0) p j hg

/-- The price derivative of (B.29). -/
theorem nestedCesAggregate_hasDerivAt_price [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    HasDerivAt (fun t => nestedCesAggregate α ρ grp f (Function.update p j t) y)
      (y * (1 / f j * (-α / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1) *
        (1 - ρ (grp j)) * nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j) - 1)))
      (p j) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have h : ∀ g ∈ (Finset.univ : Finset κ), HasDerivAt
      (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) g ^ (1 - ρ g))
      (if g = grp j then 1 / f j * (-α / (1 - ρ (grp j))) *
        (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1) * (1 - ρ (grp j)) *
          nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j) - 1) else 0) (p j) := by
    intro g _
    by_cases hg : g = grp j
    · subst hg
      simp only [ite_true]
      have h1 := (nestedCesInclusive_hasDerivAt (α := α) (ρ := ρ) j (hf j) (hp j)).rpow_const
        (p := 1 - ρ (grp j)) (Or.inl (by rw [Function.update_eq_self]; exact hD.ne'))
      rw [Function.update_eq_self] at h1
      exact h1
    · simp only [hg, ↓reduceIte]
      have hc : (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) g ^ (1 - ρ g)) =
          fun _ => nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
        funext t
        rw [nestedCesInclusive_update_of_ne (Ne.symm hg)]
      rw [hc]
      exact hasDerivAt_const _ _
  have hs := (HasDerivAt.fun_sum h).const_mul y
  simpa [nestedCesAggregate] using hs

/-- The income derivative of (B.29): `∂G̃/∂y = Σ_g D_g^{1−ρ_g}`. -/
theorem nestedCesAggregate_hasDerivAt_income [Fintype ι] [Fintype κ] [DecidableEq κ]
    {α y : ℝ} {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} :
    HasDerivAt (fun t => nestedCesAggregate α ρ grp f p t)
      (∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)) y := by
  have := (hasDerivAt_id y).mul_const (∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g))
  simpa [nestedCesAggregate] using this

/-- Feenstra, (B.30), p. 440: Roy's identity on the nested CES aggregate utility (B.29) gives
the three-factor demand `nestedCesDemand` (Cobb–Douglas term × within-group share × group share,
the group sum over all `g = 0, …, G`). -/
theorem equation_B_30 [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {α y Gp Gy : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι) (hρ : ∀ g, ρ g < 1)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k)
    (hGp : HasDerivAt (fun t => nestedCesAggregate α ρ grp f (Function.update p j t) y) Gp
      (p j))
    (hGy : HasDerivAt (fun t => nestedCesAggregate α ρ grp f p t) Gy y) :
    -(Gp / Gy) = nestedCesDemand α ρ grp f p y j := by
  rw [hGp.unique (nestedCesAggregate_hasDerivAt_price j hf hp),
    hGy.unique nestedCesAggregate_hasDerivAt_income, nestedCesDemand]
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hpf := div_pos (hp j) (hf j)
  have h1 : (1 - ρ (grp j)) ≠ 0 := (sub_pos.mpr (hρ (grp j))).ne'
  rw [Real.rpow_sub_one hpf.ne', Real.rpow_sub_one hD.ne']
  have := hp j
  have := hf j
  field_simp

/-- Feenstra, (B.30), p. 440, as printed: the group-share denominator `Σ_{g=1}^{G} D_g^{1−ρ_g}`
omits the outside option `g = 0` and does not give Roy's demand. Counterexample: one product in
the outside group `0` and one in group `1`, `α = y = p = f = 1`, `ρ = 0`; the demand for the
inside product is `1/2`, the printed formula gives `1`. -/
theorem equation_B_30_printed_false :
    ¬ ∀ (α y : ℝ) (ρ : Fin 2 → ℝ) (grp : Fin 2 → Fin 2) (f p : Fin 2 → ℝ) (j : Fin 2),
      0 < α → 0 < y → (∀ g, ρ g < 1) → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      nestedCesDemand α ρ grp f p y j =
        α * y / p j *
          ((p j / f j) ^ (-α / (1 - ρ (grp j))) / nestedCesInclusive α ρ grp f p (grp j)) *
          (nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) /
            ∑ g ∈ Finset.univ.erase 0, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)) := by
  intro h
  have h1 := h 1 1 (fun _ => 0) id (fun _ => 1) (fun _ => 1) 1 one_pos one_pos
    (fun _ => by norm_num) (fun _ => one_pos) (fun _ => one_pos)
  have hfil : ∀ g : Fin 2, Finset.univ.filter (fun k : Fin 2 => k = g) = {g} := by decide
  have hD : ∀ g : Fin 2,
      nestedCesInclusive 1 (fun _ => 0) id (fun _ => 1) (fun _ => 1) g = 1 := by
    intro g
    simp only [nestedCesInclusive, id, hfil, div_one, Real.one_rpow, Finset.sum_singleton]
  have hE : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  simp only [nestedCesDemand, hD, hE, id, Fin.sum_univ_two, Finset.sum_singleton] at h1
  norm_num at h1

/-- Feenstra, (B.29), p. 439, as printed: the label `G` cannot be right, since
`G = ln y + ln H` differs from `y Σ_g D_g^{1−ρ_g}` (which is `G̃ = exp G`). Counterexample:
one product in one group, `α = y = p = f = 1`, `ρ = 0`: `ln y + ln Σ_g D_g^{1−ρ_g} = 0` but
`y Σ_g D_g^{1−ρ_g} = 1`. -/
theorem equation_B_29_printed_false :
    ¬ ∀ (α y : ℝ) (ρ : Fin 1 → ℝ) (grp : Fin 1 → Fin 1) (f p : Fin 1 → ℝ),
      0 < α → 0 < y → (∀ g, ρ g < 1) → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      Real.log y + Real.log (∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)) =
        nestedCesAggregate α ρ grp f p y := by
  intro h
  have h1 := h 1 1 (fun _ => 0) id (fun _ => 1) (fun _ => 1) one_pos one_pos
    (fun _ => by norm_num) (fun _ => one_pos) (fun _ => one_pos)
  have hfil : ∀ g : Fin 1, Finset.univ.filter (fun k : Fin 1 => k = g) = {g} := by decide
  simp [nestedCesAggregate, nestedCesInclusive, hfil] at h1

/-- Feenstra, (B.31), p. 440: for `i, j ∈ J_g`,
`X_i/X_j = (f_i/f_j)^{α/(1−ρ_g)} (p_i/p_j)^{−[α/(1−ρ_g)]−1}`. -/
theorem equation_B_31 [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} {g : κ} (i j : ι) (hi : grp i = g) (hj : grp j = g)
    (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    nestedCesDemand α ρ grp f p y i / nestedCesDemand α ρ grp f p y j =
      (f i / f j) ^ (α / (1 - ρ g)) * (p i / p j) ^ (-(α / (1 - ρ g)) - 1) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hDr := Real.rpow_pos_of_pos hD (1 - ρ (grp j))
  simp only [nestedCesDemand]
  rw [hi, hj]
  rw [hj] at hD hDr
  set a := α / (1 - ρ g)
  have he : -α / (1 - ρ g) = -a := by simp only [a]; ring
  have he1 : -a - 1 = -(a + 1) := by ring
  rw [he, he1, Real.rpow_neg (div_pos (hp i) (hf i)).le, Real.rpow_neg (div_pos (hp j) (hf j)).le,
    Real.rpow_neg (div_pos (hp i) (hp j)).le, Real.rpow_add_one (div_pos (hp i) (hp j)).ne',
    Real.div_rpow (hp i).le (hf i).le, Real.div_rpow (hp j).le (hf j).le,
    Real.div_rpow (hf i).le (hf j).le, Real.div_rpow (hp i).le (hp j).le]
  have := Real.rpow_pos_of_pos (hp i) a
  have := Real.rpow_pos_of_pos (hp j) a
  have := Real.rpow_pos_of_pos (hf i) a
  have := Real.rpow_pos_of_pos (hf j) a
  have := hp i
  have := hp j
  field_simp

/-- Feenstra, p. 440: the within-group elasticity of substitution is `σ_g = 1 + α/(1−ρ_g)`,
which exceeds one: along `p_i/p_j = e^s`, `d ln(X_i/X_j)/ds = −σ_g`. -/
theorem equation_B_31_elasticity {α ρg fi fj : ℝ} (hα : 0 < α) (hρ : ρg < 1) (hfi : 0 < fi)
    (hfj : 0 < fj) (s : ℝ) :
    HasDerivAt (fun s => Real.log ((fi / fj) ^ (α / (1 - ρg)) *
        Real.exp s ^ (-(1 + α / (1 - ρg))))) (-(1 + α / (1 - ρg))) s ∧
      1 < 1 + α / (1 - ρg) := by
  refine ⟨cesChoice_logRatio_hasDerivAt (Real.rpow_pos_of_pos (div_pos hfi hfj) _) s, ?_⟩
  have : 0 < α / (1 - ρg) := div_pos hα (sub_pos.mpr hρ)
  linarith

/-- Feenstra, (B.32), p. 440: spending on group `g` is `Σ_{i∈J_g} p_i X_i = αy D_g^{1−ρ_g}/Σ_h
D_h^{1−ρ_h}`. -/
theorem equation_B_32_expenditure [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι) (hf : ∀ k, 0 < f k)
    (hp : ∀ k, 0 < p k) :
    ∑ i ∈ Finset.univ.filter (fun i => grp i = grp j), p i * nestedCesDemand α ρ grp f p y i =
      α * y * nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) /
        ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  set D := nestedCesInclusive α ρ grp f p (grp j) with hDdef
  set S := ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) with hSdef
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => grp i = grp j),
      p i * nestedCesDemand α ρ grp f p y i =
        α * y * D ^ (1 - ρ (grp j)) / (S * D) * (p i / f i) ^ (-α / (1 - ρ (grp j))) := by
    intro i hi
    have hg : grp i = grp j := (Finset.mem_filter.mp hi).2
    simp only [nestedCesDemand, hg, ← hDdef, ← hSdef]
    have := hp i
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change α * y * D ^ (1 - ρ (grp j)) / (S * D) * D = _
  field_simp

/-- Feenstra, (B.32), p. 440: the ratio of spending on groups `g ∋ i` and `h ∋ j` is
`D_g^{1−ρ_g}/D_h^{1−ρ_h}`. -/
theorem equation_B_32 [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (i j : ι) (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k)
    (hp : ∀ k, 0 < p k) :
    (∑ k ∈ Finset.univ.filter (fun k => grp k = grp i), p k * nestedCesDemand α ρ grp f p y k) /
        (∑ k ∈ Finset.univ.filter (fun k => grp k = grp j),
          p k * nestedCesDemand α ρ grp f p y k) =
      nestedCesInclusive α ρ grp f p (grp i) ^ (1 - ρ (grp i)) /
        nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) := by
  rw [equation_B_32_expenditure i hf hp, equation_B_32_expenditure j hf hp]
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have := Real.rpow_pos_of_pos (nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j)
    (1 - ρ (grp j))
  field_simp

/-- Feenstra, p. 440: `P_g^{−α} = D_g^{1−ρ_g}`. -/
theorem nestedCesPriceIndex_rpow [Fintype ι] [DecidableEq κ] {α : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (hα : 0 < α) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k)
    (j : ι) :
    nestedCesPriceIndex α ρ grp f p (grp j) ^ (-α) =
      nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) := by
  rw [nestedCesPriceIndex,
    ← Real.rpow_mul (nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j).le]
  congr 1
  field_simp

/-- Feenstra, p. 440, the price index as printed: the summand exponent `−α(1−ρ_g)` does not give
`D_g^{−(1−ρ_g)/α}`. Counterexample: one product, `p/f = 2`, `α = 1`, `ρ_g = 1/2`: the printed
expression is `2^{1/4}`, while `D_g^{−(1−ρ_g)/α} = 2`. -/
theorem nestedCesPriceIndex_printed_false :
    ¬ ∀ (α : ℝ) (ρ : Fin 1 → ℝ) (grp : Fin 1 → Fin 1) (f p : Fin 1 → ℝ) (g : Fin 1),
      0 < α → (∀ g, ρ g < 1) → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      (∑ k ∈ Finset.univ.filter (fun k => grp k = g), (p k / f k) ^ (-α * (1 - ρ g))) ^
          (-(1 - ρ g) / α) = nestedCesPriceIndex α ρ grp f p g := by
  intro h
  have h1 := h 1 (fun _ => 1 / 2) id (fun _ => 1) (fun _ => 2) 0 one_pos
    (fun _ => by norm_num) (fun _ => one_pos) (fun _ => two_pos)
  simp only [nestedCesPriceIndex, nestedCesInclusive, id, div_one] at h1
  have hfil : Finset.univ.filter (fun k : Fin 1 => k = 0) = {0} := by decide
  rw [hfil, Finset.sum_singleton, Finset.sum_singleton,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    at h1
  norm_num at h1
  have hlt : (2 : ℝ) ^ (1 / 4 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by norm_num)
  rw [Real.rpow_one] at hlt
  linarith

/-- The algebra behind (B.33): if `E_g/E_h = P_g^{−α}/P_h^{−α}` then
`(E_g/P_g)/(E_h/P_h) = (P_g/P_h)^{−α−1}`. -/
theorem nestedCes_realExpenditure_ratio {α Eg Eh Pg Ph : ℝ} (hEh : 0 < Eh) (hPg : 0 < Pg)
    (hPh : 0 < Ph) (hE : Eg / Eh = Pg ^ (-α) / Ph ^ (-α)) :
    (Eg / Pg) / (Eh / Ph) = (Pg / Ph) ^ (-α - 1) := by
  have hEg : Eg = Eh * (Pg ^ (-α) / Ph ^ (-α)) := by
    rw [← hE]; field_simp
  rw [hEg, Real.rpow_sub_one (div_pos hPg hPh).ne', Real.div_rpow hPg.le hPh.le]
  have := Real.rpow_pos_of_pos hPg (-α)
  have := Real.rpow_pos_of_pos hPh (-α)
  field_simp

/-- Feenstra, (B.33), p. 441: deflating group spending by the price indexes, the
real-expenditure ratio is `(P_g/P_h)^{−α−1}`. -/
theorem equation_B_33 [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (i j : ι) (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k)
    (hp : ∀ k, 0 < p k) :
    ((∑ k ∈ Finset.univ.filter (fun k => grp k = grp i), p k * nestedCesDemand α ρ grp f p y k) /
        nestedCesPriceIndex α ρ grp f p (grp i)) /
      ((∑ k ∈ Finset.univ.filter (fun k => grp k = grp j),
          p k * nestedCesDemand α ρ grp f p y k) /
        nestedCesPriceIndex α ρ grp f p (grp j)) =
      (nestedCesPriceIndex α ρ grp f p (grp i) / nestedCesPriceIndex α ρ grp f p (grp j)) ^
        (-α - 1) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp
  have hE := equation_B_32 (α := α) (ρ := ρ) (grp := grp) (y := y) i j hα hy hf hp
  rw [← nestedCesPriceIndex_rpow hα hf hp i, ← nestedCesPriceIndex_rpow hα hf hp j] at hE
  refine nestedCes_realExpenditure_ratio ?_ (Real.rpow_pos_of_pos (hD i) _)
    (Real.rpow_pos_of_pos (hD j) _) hE
  rw [equation_B_32_expenditure j hf hp]
  exact div_pos (mul_pos (mul_pos hα hy) (Real.rpow_pos_of_pos (hD j) _))
    (nestedCes_sum_pos hf hp j)

/-- Feenstra, p. 441: the between-group elasticity of real expenditure with respect to relative
price indexes is `1 + α > 1`: along `P_g/P_h = e^s`, `d ln((P_g/P_h)^{−α−1})/ds = −(1 + α)`. -/
theorem equation_B_33_elasticity {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (fun s => Real.log (1 * Real.exp s ^ (-(1 + α)))) (-(1 + α)) s ∧ 1 < 1 + α :=
  ⟨cesChoice_logRatio_hasDerivAt one_pos s, by linarith⟩

end Feenstra.DiscreteChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# BLP random coefficients (Feenstra, Appendix B, pp. 435–436)

Definitions for the random-coefficients model of Berry, Levinsohn and Pakes: characteristics
`z_j ∈ ℝ^K`, individual taste coefficients `β^h = β̄ + η^h`.

* (B.3′) `blpUtility`: `u_j^h = β^h · z_j − α p_j + ξ_j`.
* (B.1′) `blpRandomUtility`, `equation_B_1_prime`: substituting `β^h = β̄ + η^h` gives
  `V_j^h = β̄ · z_j − α p_j + ξ_j + (η^h · z_j + ε_j^h)`, the mean utility `blpMeanUtility`
  plus a composite error; `blpRandomUtility_eta_zero`: with no taste heterogeneity the error is
  `ε_j^h` alone, as in (B.1)–(B.3).
* `blpSimulatedShare`: the simulated choice probability, the fraction of draws for which `j`
  has the highest utility (`blpSimulatedShare_nonneg`, `blpSimulatedShare_le_one`).

The estimation by simulation itself (matching simulated to observed shares) is computation and
is not formalised.
-/

namespace Feenstra.DiscreteChoice

variable {ι : Type*} {K : Type*} [Fintype K]

/-- Feenstra, (B.3′), p. 435: utility with individual coefficients,
`u_j^h = β^h · z_j − α p_j + ξ_j`. -/
def blpUtility (βh : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ : ι → ℝ) (j : ι) : ℝ :=
  βh ⬝ᵥ z j - α * p j + ξ j

/-- Feenstra, p. 436: the mean utility `β̄ · z_j − α p_j + ξ_j` common to all consumers. -/
def blpMeanUtility (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ : ι → ℝ) (j : ι) : ℝ :=
  βbar ⬝ᵥ z j - α * p j + ξ j

/-- Feenstra, (B.1′), p. 436: `V_j^h = β̄ · z_j − α p_j + ξ_j + (η^h · z_j + ε_j^h)`. -/
def blpRandomUtility (βbar ηh : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ εh : ι → ℝ) (j : ι) : ℝ :=
  blpMeanUtility βbar α z p ξ j + (ηh ⬝ᵥ z j + εh j)

/-- Feenstra, (B.1′), p. 436: with `β^h = β̄ + η^h`, the utility (B.3′) plus `ε_j^h` is the
mean utility plus the composite error `η^h · z_j + ε_j^h`. -/
theorem equation_B_1_prime (βbar ηh : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ εh : ι → ℝ)
    (j : ι) :
    blpUtility (βbar + ηh) α z p ξ j + εh j = blpRandomUtility βbar ηh α z p ξ εh j := by
  simp only [blpUtility, blpRandomUtility, blpMeanUtility, add_dotProduct]
  ring

/-- Without taste heterogeneity (`η^h = 0`) the composite error of (B.1′) is `ε_j^h`, as in
(B.1). -/
theorem blpRandomUtility_eta_zero (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ) (p ξ εh : ι → ℝ)
    (j : ι) :
    blpRandomUtility βbar 0 α z p ξ εh j = blpMeanUtility βbar α z p ξ j + εh j := by
  simp [blpRandomUtility]

/-- Feenstra, p. 436: the simulated choice probability of product `j`: given draws
`r ↦ (η^r, ε^r)`, the fraction of draws for which `j` has the highest utility (B.1′). -/
noncomputable def blpSimulatedShare [Fintype ι] {R : ℕ} (βbar : K → ℝ) (α : ℝ)
    (z : ι → K → ℝ) (p ξ : ι → ℝ) (η : Fin R → K → ℝ) (ε : Fin R → ι → ℝ) (j : ι) : ℝ := by
  classical
  exact ((Finset.univ.filter fun r : Fin R => ∀ k, blpRandomUtility βbar (η r) α z p ξ (ε r) k ≤
    blpRandomUtility βbar (η r) α z p ξ (ε r) j).card : ℝ) / R

/-- The simulated share is nonnegative. -/
theorem blpSimulatedShare_nonneg [Fintype ι] {R : ℕ} (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ)
    (p ξ : ι → ℝ) (η : Fin R → K → ℝ) (ε : Fin R → ι → ℝ) (j : ι) :
    0 ≤ blpSimulatedShare βbar α z p ξ η ε j := by
  unfold blpSimulatedShare
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The simulated share is at most one. -/
theorem blpSimulatedShare_le_one [Fintype ι] {R : ℕ} (βbar : K → ℝ) (α : ℝ) (z : ι → K → ℝ)
    (p ξ : ι → ℝ) (η : Fin R → K → ℝ) (ε : Fin R → ι → ℝ) (j : ι) :
    blpSimulatedShare βbar α z p ξ η ε j ≤ 1 := by
  classical
  unfold blpSimulatedShare
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR; simp
  · rw [div_le_one (by exact_mod_cast hR)]
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin R)) (fun r => ∀ k,
      blpRandomUtility βbar (η r) α z p ξ (ε r) k ≤ blpRandomUtility βbar (η r) α z p ξ (ε r) j)
    rw [Finset.card_univ, Fintype.card_fin] at h
    convert (Nat.cast_le (α := ℝ)).mpr h

end Feenstra.DiscreteChoice

set_option linter.style.longLine false
#print axioms Feenstra.DiscreteChoice.gumbelCDF
#print axioms Feenstra.DiscreteChoice.gumbelPDF
#print axioms Feenstra.DiscreteChoice.gumbelCDF_pos
#print axioms Feenstra.DiscreteChoice.gumbelPDF_pos
#print axioms Feenstra.DiscreteChoice.gumbelCDF_hasDerivAt
#print axioms Feenstra.DiscreteChoice.gumbelCDF_tendsto_atBot
#print axioms Feenstra.DiscreteChoice.gumbelCDF_tendsto_atTop
#print axioms Feenstra.DiscreteChoice.gumbel_integrable_scaled
#print axioms Feenstra.DiscreteChoice.gumbel_integral_scaled
#print axioms Feenstra.DiscreteChoice.gumbelPDF_eq_scaled
#print axioms Feenstra.DiscreteChoice.gumbelPDF_integrable
#print axioms Feenstra.DiscreteChoice.gumbelPDF_integral
#print axioms Feenstra.DiscreteChoice.gumbelPDF_integral_Iic
#print axioms Feenstra.DiscreteChoice.gumbelMeasure
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_Iic
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_univ
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_isProbabilityMeasure
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_cdf
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_map_add_Iic
#print axioms Feenstra.DiscreteChoice.gumbelPi
#print axioms Feenstra.DiscreteChoice.gumbelPi_isProbabilityMeasure
#print axioms Feenstra.DiscreteChoice.gumbelPDF_continuous
#print axioms Feenstra.DiscreteChoice.gumbelCDF_continuous
#print axioms Feenstra.DiscreteChoice.equation_B_8
#print axioms Feenstra.DiscreteChoice.logitChoiceEvent
#print axioms Feenstra.DiscreteChoice.logitChoiceEventSplit
#print axioms Feenstra.DiscreteChoice.logitChoiceEventSplit_measurableSet
#print axioms Feenstra.DiscreteChoice.logitChoice_piFinSuccAbove_apply
#print axioms Feenstra.DiscreteChoice.logitChoiceEvent_eq_preimage
#print axioms Feenstra.DiscreteChoice.logitChoice_lintegral
#print axioms Feenstra.DiscreteChoice.logitChoice_integrand_eq
#print axioms Feenstra.DiscreteChoice.logitChoice_scale_pos
#print axioms Feenstra.DiscreteChoice.logitChoice_scale_inv
#print axioms Feenstra.DiscreteChoice.logitChoice_integrand_integrable
#print axioms Feenstra.DiscreteChoice.logitChoice_integral_formula
#print axioms Feenstra.DiscreteChoice.logitChoiceProbability
#print axioms Feenstra.DiscreteChoice.logitChoiceProbability_real
#print axioms Feenstra.DiscreteChoice.equation_B_2
#print axioms Feenstra.DiscreteChoice.gumbel_integral_log_mul_exp_neg
#print axioms Feenstra.DiscreteChoice.gumbelPDF_mul_id_integral
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_integral_eq
#print axioms Feenstra.DiscreteChoice.gumbelMean
#print axioms Feenstra.DiscreteChoice.gumbelMeasure_integrable_id
#print axioms Feenstra.DiscreteChoice.logitMax
#print axioms Feenstra.DiscreteChoice.logitMax_measurable
#print axioms Feenstra.DiscreteChoice.logitMax_preimage_Iic
#print axioms Feenstra.DiscreteChoice.logitMax_law
#print axioms Feenstra.DiscreteChoice.expectedMaximum_logit
#print axioms Feenstra.DiscreteChoice.gevCDF
#print axioms Feenstra.DiscreteChoice.gevG
#print axioms Feenstra.DiscreteChoice.gevHomogeneous
#print axioms Feenstra.DiscreteChoice.gevUnbounded
#print axioms Feenstra.DiscreteChoice.gevFirstOrderSign
#print axioms Feenstra.DiscreteChoice.gevDensityJ
#print axioms Feenstra.DiscreteChoice.gev_update_smul
#print axioms Feenstra.DiscreteChoice.gev_update_pos
#print axioms Feenstra.DiscreteChoice.gevPartial_homogeneous_zero
#print axioms Feenstra.DiscreteChoice.gev_exp_update
#print axioms Feenstra.DiscreteChoice.gevG_hasDerivAt
#print axioms Feenstra.DiscreteChoice.gevCDF_hasDerivAt_coord
#print axioms Feenstra.DiscreteChoice.gev_diagonal_integral
#print axioms Feenstra.DiscreteChoice.mcfadden_choiceProbability
#print axioms Feenstra.DiscreteChoice.mcfadden_choiceProbabilities_sum_one
#print axioms Feenstra.DiscreteChoice.gevG_add_const
#print axioms Feenstra.DiscreteChoice.gevBerryUtility
#print axioms Feenstra.DiscreteChoice.gevGTilde
#print axioms Feenstra.DiscreteChoice.equation_B_5_prime
#print axioms Feenstra.DiscreteChoice.gev_roy_identity
#print axioms Feenstra.DiscreteChoice.gevLogitH
#print axioms Feenstra.DiscreteChoice.gevLogitH_homogeneous
#print axioms Feenstra.DiscreteChoice.gevLogitH_hasDerivAt
#print axioms Feenstra.DiscreteChoice.gevLogitH_firstOrderSign
#print axioms Feenstra.DiscreteChoice.gevLogitH_unbounded
#print axioms Feenstra.DiscreteChoice.equation_B_7_B_8
#print axioms Feenstra.DiscreteChoice.mcfadden_logit_instance
#print axioms Feenstra.DiscreteChoice.mcfadden_logit
#print axioms Feenstra.DiscreteChoice.mcfadden_expectedUtility_logit
#print axioms Feenstra.DiscreteChoice.logitShare
#print axioms Feenstra.DiscreteChoice.logit_sum_exp_pos
#print axioms Feenstra.DiscreteChoice.logitShare_pos
#print axioms Feenstra.DiscreteChoice.logitShare_sum_one
#print axioms Feenstra.DiscreteChoice.logitShare_lt_one
#print axioms Feenstra.DiscreteChoice.equation_B_9
#print axioms Feenstra.DiscreteChoice.equation_B_9_berry
#print axioms Feenstra.DiscreteChoice.logitShare_eq_gumbel
#print axioms Feenstra.DiscreteChoice.logit_log_share
#print axioms Feenstra.DiscreteChoice.equation_B_10
#print axioms Feenstra.DiscreteChoice.equation_B_10_outside_zero
#print axioms Feenstra.DiscreteChoice.logit_logSumExp_hasDerivAt
#print axioms Feenstra.DiscreteChoice.logit_logShare_hasDerivAt
#print axioms Feenstra.DiscreteChoice.logit_logShare_price_hasDerivAt
#print axioms Feenstra.DiscreteChoice.logit_iia
#print axioms Feenstra.DiscreteChoice.logit_iia_independent
#print axioms Feenstra.DiscreteChoice.logit_crossElasticity_equal
#print axioms Feenstra.DiscreteChoice.equation_B_11_B_12
#print axioms Feenstra.DiscreteChoice.equation_B_13
#print axioms Feenstra.DiscreteChoice.nestedLogitInner
#print axioms Feenstra.DiscreteChoice.nestedLogitH
#print axioms Feenstra.DiscreteChoice.nestedLogitD
#print axioms Feenstra.DiscreteChoice.nestedLogitCondShare
#print axioms Feenstra.DiscreteChoice.nestedLogitGroupShare
#print axioms Feenstra.DiscreteChoice.nestedLogitShare
#print axioms Feenstra.DiscreteChoice.nestedLogit_one_sub_pos
#print axioms Feenstra.DiscreteChoice.nestedLogitInner_exp
#print axioms Feenstra.DiscreteChoice.nestedLogitD_pos
#print axioms Feenstra.DiscreteChoice.nestedLogitD_nonneg
#print axioms Feenstra.DiscreteChoice.nestedLogit_denom_pos
#print axioms Feenstra.DiscreteChoice.nestedLogitH_exp
#print axioms Feenstra.DiscreteChoice.nestedLogitH_homogeneous
#print axioms Feenstra.DiscreteChoice.nestedLogitHj
#print axioms Feenstra.DiscreteChoice.nestedLogitInner_update_of_ne
#print axioms Feenstra.DiscreteChoice.nestedLogitInner_update_self
#print axioms Feenstra.DiscreteChoice.nestedLogitInner_pos
#print axioms Feenstra.DiscreteChoice.nestedLogitH_hasDerivAt
#print axioms Feenstra.DiscreteChoice.nestedLogitH_firstOrderSign
#print axioms Feenstra.DiscreteChoice.nestedLogitH_unbounded
#print axioms Feenstra.DiscreteChoice.equation_B_15
#print axioms Feenstra.DiscreteChoice.nestedLogitPrintedCDF
#print axioms Feenstra.DiscreteChoice.equation_B_15_printed_false
#print axioms Feenstra.DiscreteChoice.equation_B_16
#print axioms Feenstra.DiscreteChoice.nestedLogit_mcfadden
#print axioms Feenstra.DiscreteChoice.nestedLogitShare_sum_one
#print axioms Feenstra.DiscreteChoice.nestedLogitD_update_self
#print axioms Feenstra.DiscreteChoice.nestedLogit_log_condShare
#print axioms Feenstra.DiscreteChoice.nestedLogit_log_share
#print axioms Feenstra.DiscreteChoice.nestedLogitD_outside
#print axioms Feenstra.DiscreteChoice.nestedLogitShare_outside
#print axioms Feenstra.DiscreteChoice.equation_B_18
#print axioms Feenstra.DiscreteChoice.nestedLogit_groupShare_ratio
#print axioms Feenstra.DiscreteChoice.equation_B_19
#print axioms Feenstra.DiscreteChoice.nestedLogit_logShare_hasDerivAt
#print axioms Feenstra.DiscreteChoice.nestedLogit_logShare_price_hasDerivAt
#print axioms Feenstra.DiscreteChoice.nestedLogit_bracket_pos
#print axioms Feenstra.DiscreteChoice.equation_B_20
#print axioms Feenstra.DiscreteChoice.nestedLogitShare_rho_zero
#print axioms Feenstra.DiscreteChoice.continuousChoiceUtility
#print axioms Feenstra.DiscreteChoice.continuousChoiceExpectedDemand
#print axioms Feenstra.DiscreteChoice.continuousChoiceAggregate
#print axioms Feenstra.DiscreteChoice.continuousChoiceAggregateExp
#print axioms Feenstra.DiscreteChoice.continuousChoiceHomogeneous
#print axioms Feenstra.DiscreteChoice.continuousChoiceHomogeneous_sum
#print axioms Feenstra.DiscreteChoice.equation_B_23
#print axioms Feenstra.DiscreteChoice.continuousChoiceUtility_hasDerivAt_price
#print axioms Feenstra.DiscreteChoice.continuousChoiceUtility_hasDerivAt_income
#print axioms Feenstra.DiscreteChoice.continuousChoice_H_exp_utility
#print axioms Feenstra.DiscreteChoice.continuousChoice_log_H_exp_utility
#print axioms Feenstra.DiscreteChoice.equation_B_25_prime
#print axioms Feenstra.DiscreteChoice.continuousChoice_update_inv
#print axioms Feenstra.DiscreteChoice.continuousChoiceAggregate_hasDerivAt_price
#print axioms Feenstra.DiscreteChoice.continuousChoiceAggregate_hasDerivAt_income
#print axioms Feenstra.DiscreteChoice.continuousChoice_choiceProb_eq
#print axioms Feenstra.DiscreteChoice.continuousChoiceTheorem2_a
#print axioms Feenstra.DiscreteChoice.continuousChoiceTheorem2_b
#print axioms Feenstra.DiscreteChoice.continuousChoiceTheorem2_b_instance
#print axioms Feenstra.DiscreteChoice.continuousChoice_roy_ratio_exp
#print axioms Feenstra.DiscreteChoice.continuousChoice_hasDerivAt_sum_update
#print axioms Feenstra.DiscreteChoice.continuousChoice_logSumExp_hasDerivAt
#print axioms Feenstra.DiscreteChoice.cesChoicePhi
#print axioms Feenstra.DiscreteChoice.cesChoiceAggregate
#print axioms Feenstra.DiscreteChoice.cesChoiceDemand
#print axioms Feenstra.DiscreteChoice.equation_B_26
#print axioms Feenstra.DiscreteChoice.cesChoicePhi_inv
#print axioms Feenstra.DiscreteChoice.equation_B_27
#print axioms Feenstra.DiscreteChoice.equation_B_27_printed_false
#print axioms Feenstra.DiscreteChoice.cesChoice_term_hasDerivAt
#print axioms Feenstra.DiscreteChoice.cesChoiceAggregate_hasDerivAt_price
#print axioms Feenstra.DiscreteChoice.cesChoiceAggregate_hasDerivAt_income
#print axioms Feenstra.DiscreteChoice.equation_B_28
#print axioms Feenstra.DiscreteChoice.equation_B_28_theorem2
#print axioms Feenstra.DiscreteChoice.cesChoice_relativeDemand
#print axioms Feenstra.DiscreteChoice.cesChoice_logRatio_hasDerivAt
#print axioms Feenstra.DiscreteChoice.cesChoice_elasticity
#print axioms Feenstra.DiscreteChoice.cesChoice_twoGood_obstfeldRogoff
#print axioms Feenstra.DiscreteChoice.cesChoice_twoGood_elasticity
#print axioms Feenstra.DiscreteChoice.nestedCesInclusive
#print axioms Feenstra.DiscreteChoice.nestedCesAggregate
#print axioms Feenstra.DiscreteChoice.nestedCesDemand
#print axioms Feenstra.DiscreteChoice.nestedCesPriceIndex
#print axioms Feenstra.DiscreteChoice.nestedCesInclusive_pos
#print axioms Feenstra.DiscreteChoice.nestedCes_sum_pos
#print axioms Feenstra.DiscreteChoice.nestedCesInclusive_update_of_ne
#print axioms Feenstra.DiscreteChoice.nestedCesInclusive_hasDerivAt
#print axioms Feenstra.DiscreteChoice.nestedCesAggregate_hasDerivAt_price
#print axioms Feenstra.DiscreteChoice.nestedCesAggregate_hasDerivAt_income
#print axioms Feenstra.DiscreteChoice.equation_B_30
#print axioms Feenstra.DiscreteChoice.equation_B_30_printed_false
#print axioms Feenstra.DiscreteChoice.equation_B_29_printed_false
#print axioms Feenstra.DiscreteChoice.equation_B_31
#print axioms Feenstra.DiscreteChoice.equation_B_31_elasticity
#print axioms Feenstra.DiscreteChoice.equation_B_32_expenditure
#print axioms Feenstra.DiscreteChoice.equation_B_32
#print axioms Feenstra.DiscreteChoice.nestedCesPriceIndex_rpow
#print axioms Feenstra.DiscreteChoice.nestedCesPriceIndex_printed_false
#print axioms Feenstra.DiscreteChoice.nestedCes_realExpenditure_ratio
#print axioms Feenstra.DiscreteChoice.equation_B_33
#print axioms Feenstra.DiscreteChoice.equation_B_33_elasticity
#print axioms Feenstra.DiscreteChoice.blpUtility
#print axioms Feenstra.DiscreteChoice.blpMeanUtility
#print axioms Feenstra.DiscreteChoice.blpRandomUtility
#print axioms Feenstra.DiscreteChoice.equation_B_1_prime
#print axioms Feenstra.DiscreteChoice.blpRandomUtility_eta_zero
#print axioms Feenstra.DiscreteChoice.blpSimulatedShare
#print axioms Feenstra.DiscreteChoice.blpSimulatedShare_nonneg
#print axioms Feenstra.DiscreteChoice.blpSimulatedShare_le_one
