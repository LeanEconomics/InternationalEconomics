/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.NestedLogit
import TIOMonopoly.Multiproduct

/-! # Subsidies to commercial aircraft: logit and nested-logit demand, multiproduct pricing

Feenstra, Chapter 8, "Subsidies to Commercial Aircraft", pp. 293–296, (8.33)–(8.37) (Irwin and
Pavcnik 2001), reusing Appendix B (`FeenstraDiscreteChoice`) and Tirole's multiproduct
first-order condition (`TIO.Monopoly.eq_1_6_separable`).

Quality-adjusted prices are `q_j = αp_j - β'z_j - ξ_j` (`aircraftQualityAdjPrice`), so the mean
utility of product `j` is `-q_j`.

* `equation_8_33`: with the outside good `0` (utility normalised to `q_0 = 0`) included, the
  logit share of product `i` is `e^{-q_i}/(1 + Σ_{j=1}^N e^{-q_j})`.
* `equation_8_34`: `ln s_i - ln s_0 = β'z_i - αp_i + ξ_i`.
* `equation_8_33_printed_sum_one`, `equation_8_34_printed_false`: correction. As printed, the
  denominator of (8.33) runs over `j = 1, …, N` only; the shares then sum to one, the outside
  share `1 - Σ sⱼ` is zero, and (8.34) fails.
* `equation_8_35`: the nested logit, `ln s_i - ln s_0 = β'z_i - αp_i + ρ ln s_{i|g} + ξ_i`
  (Appendix B, (B.19)); `aircraft_rho_estimate_admissible`: the estimate `ρ = 0.41` lies in
  `[0, 1)`.
* `aircraftProfit` (8.36) and `equation_8_37`: the multiproduct Bertrand first-order conditions
  `s_i + Σ_j (p_j - g_j) ∂s_j/∂p_i = 0`.

The estimates, the A-380 simulations and the 1992 agreement are empirical and not formalised.
-/

namespace Feenstra.QuotasSubsidies

open Real Finset Feenstra.DiscreteChoice

variable {ι : Type*}

/-- Quality-adjusted prices, Feenstra p. 294: `q_j = αp_j - β'z_j - ξ_j`. -/
def aircraftQualityAdjPrice {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ)
    (j : ι) : ℝ :=
  α * p j - ∑ l, β l * z j l - ξ j

/-- Mean utilities with the outside good `none` (`q_0 = 0`) and products `some j` with utility
`-q_j`. -/
def aircraftUtility {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) :
    Option ι → ℝ
  | none => 0
  | some j => -aircraftQualityAdjPrice α β z p ξ j

/-- Feenstra (8.33), p. 294, with the outside good included in the denominator: the logit share
of product `i` is `e^{-q_i}/(1 + Σ_{j=1}^N e^{-q_j})`. -/
theorem equation_8_33 [Fintype ι] {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (i : ι) :
    logitShare (aircraftUtility α β z p ξ) (some i) =
      exp (-aircraftQualityAdjPrice α β z p ξ i) /
        (1 + ∑ j, exp (-aircraftQualityAdjPrice α β z p ξ j)) := by
  unfold logitShare
  rw [Fintype.sum_option]
  simp [aircraftUtility]

/-- Feenstra (8.34), p. 294: differencing log shares against the outside good,
`ln s_i - ln s_0 = β'z_i - αp_i + ξ_i`. -/
theorem equation_8_34 [Fintype ι] {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (i : ι) :
    log (logitShare (aircraftUtility α β z p ξ) (some i)) -
        log (logitShare (aircraftUtility α β z p ξ) none) =
      ∑ l, β l * z i l - α * p i + ξ i := by
  rw [logit_log_share, logit_log_share]
  simp only [aircraftUtility, aircraftQualityAdjPrice]
  ring

/-- Correction to (8.33) as printed: with the denominator summed over the products `j = 1, …, N`
only, the shares already sum to one, so no share is left for an outside good. -/
theorem equation_8_33_printed_sum_one [Fintype ι] [Nonempty ι] (q : ι → ℝ) :
    ∑ j, logitShare (fun k => -q k) j = 1 :=
  logitShare_sum_one _

/-- Correction to (8.33)–(8.34) as printed: with the printed denominator `Σ_{j=1}^N e^{-q_j}`,
taking the outside share to be the remainder `1 - Σ_j s_j` (which is `0`), (8.34)
`ln s_i - ln s_0 = -q_i` fails, for example with two products and `q = 0`. -/
theorem equation_8_34_printed_false :
    ¬ ∀ (q : Fin 2 → ℝ) (i : Fin 2), log (logitShare (fun k => -q k) i) -
        log (1 - ∑ j, logitShare (fun k => -q k) j) = -q i := by
  intro h
  have h0 := h (fun _ => 0) 0
  rw [equation_8_33_printed_sum_one, sub_self, log_zero, sub_zero] at h0
  have hs : logitShare (fun k : Fin 2 => -(fun _ => (0 : ℝ)) k) 0 = 1 / 2 := by
    simp [logitShare]
  rw [hs] at h0
  have : log (1 / 2 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  simp at h0
  linarith [log_inv (2 : ℝ), this]

/-- Feenstra (8.35), p. 295, from Appendix B (B.19): products are grouped (`grp`), the outside
good `o` is alone in its group with utility `0`, and `ρ_g ∈ [0, 1)`. Then
`ln s_i - ln s_0 = β'z_i - αp_i + ρ_g ln s_{i|g} + ξ_i`. -/
theorem equation_8_35 {Γ : Type*} [Fintype ι] [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (β : Fin m → ℝ) (α : ℝ)
    (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o)
    (hu0 : u o = 0) (i : ι) (hu : u i = ∑ l, β l * z i l - α * p i + ξ i) :
    log (nestedLogitShare grp ρ u i) - log (nestedLogitShare grp ρ u o) =
      ∑ l, β l * z i l - α * p i + ρ (grp i) * log (nestedLogitCondShare grp ρ u i) + ξ i :=
  equation_B_19 grp hρ β α z p ξ u ho hu0 i hu

/-- Feenstra p. 295: the Irwin–Pavcnik estimate `ρ = 0.41` satisfies the restriction
`0 ≤ ρ < 1` under which (8.35) is a nested logit. -/
theorem aircraft_rho_estimate_admissible : 0 ≤ (0.41 : ℝ) ∧ (0.41 : ℝ) < 1 := by
  norm_num

/-- The multiproduct firm's profit, Feenstra (8.36), p. 295: `Σ_{i=1}^M [p_i - g_i] s_i H`, with
shares `s_i(p)` (prices of other firms held fixed), marginal costs `g_i` and total demand `H`. -/
def aircraftProfit [Fintype ι] (s : ι → (ι → ℝ) → ℝ) (g : ι → ℝ) (H : ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j, (p j - g j) * s j p * H

/-- Feenstra (8.37), p. 295: if prices `p` maximise (8.36) locally in `p_i`, the shares are
differentiable in `p_i` with `∂s_j/∂p_i = ds_j` and `H > 0`, then
`s_i + Σ_j (p_j - g_j) ∂s_j/∂p_i = 0`. Derived from Tirole's (1.6) with demands `s_j H` and costs
`g_j s_j H`. -/
theorem equation_8_37 [Fintype ι] [DecidableEq ι] {s : ι → (ι → ℝ) → ℝ} {g : ι → ℝ} {H : ℝ}
    {p : ι → ℝ} {i : ι} {ds : ι → ℝ} (hH : 0 < H)
    (hmax : IsLocalMax (fun t => aircraftProfit s g H (Function.update p i t)) (p i))
    (hs : ∀ j, HasDerivAt (fun t => s j (Function.update p i t)) (ds j) (p i)) :
    s i p + ∑ j, (p j - g j) * ds j = 0 := by
  have hprof : (fun t => aircraftProfit s g H (Function.update p i t)) =
      fun t => TIO.Monopoly.multiProfit (fun j q => s j q * H) (fun q => ∑ j, g j * q j)
        (Function.update p i t) := by
    funext t
    unfold aircraftProfit TIO.Monopoly.multiProfit
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hprof] at hmax
  have h := TIO.Monopoly.eq_1_6_separable (D := fun j q => s j q * H)
    (Cs := fun j y => g j * y) (dD := fun j => ds j * H) (MC := g) hmax
    (fun j => (hs j).mul_const H) (fun j => (hasDerivAt_id _).const_mul (g j) |>.congr_deriv
      (by simp))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : (s i p + ((p i - g i) * ds i + ∑ j ∈ univ.erase i, (p j - g j) * ds j)) * H = 0 := by
    rw [add_mul, add_mul, Finset.sum_mul]
    have : ∑ j ∈ univ.erase i, (p j - g j) * ds j * H =
        ∑ j ∈ univ.erase i, (p j - g j) * (ds j * H) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
    linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

end Feenstra.QuotasSubsidies
