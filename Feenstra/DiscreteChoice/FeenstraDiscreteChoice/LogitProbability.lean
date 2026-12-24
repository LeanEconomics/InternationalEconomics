/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.Gumbel
import Mathlib.MeasureTheory.Constructions.Pi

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
