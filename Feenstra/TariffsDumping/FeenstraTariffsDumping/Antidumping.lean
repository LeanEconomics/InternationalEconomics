/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.ReciprocalDumping

/-!
# The impact of antidumping duties (Feenstra, Ch. 7, pp. 246–249; Problem 7.9)

The importing country's Department of Commerce compares the exporter's f.o.b. price `p₁/T`
with its home price `p*`; the duty factor is `1 + τ = p*/(f.o.b. price)`.

* `antidumpingDuty`; `antidumping_lessThanFairValue`: dumping `p₁/T < p*` gives a duty
  `1 + τ₂ = p*/(p₁/T) > 1`.
* `antidumping_initial_investigation_loss`: with no tariff revenue and free entry, welfare is
  `W(p, L) = V(p) + L`, and any rise in the import price lowers it.
* `antidumping_continuation`: the review duty `1 + τ₃ = p*/[p₂/(T(1 + τ₂))]` equals
  `(1 + τ₂)[p*/(p₂/T)]`, and is `1 + τ₂` when `p* = p₂/T`.
* `equation_7_43`: no dumping in the review iff `p₂ ≥ p* T(1 + τ₂)`, which exceeds
  `p₁(1 + τ₂)`; `antidumping_overshifting`: avoiding the continued duty needs
  `p₂/p₁ > 1 + τ₂`.
* `antidumping_passThrough_gt_one`: pass-through above one means `dp*/dt > 0`;
  `antidumping_freeEntry_loss`: with free entry, (7.26) is negative at free trade, so a small
  duty lowers welfare.
* `antidumpingThreatObjective` (7.44), `problem_7_9_foc`, `problem_7_9_marginal_profit`,
  `problem_7_9_price_rises`, `problem_7_9_equilibrium`, `problem_7_9_example`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, p. 247: the antidumping duty factor `1 + τ = p*/(f.o.b. price)`. -/
noncomputable def antidumpingDuty (pstar pfob : ℝ) : ℝ := pstar / pfob

/-- Feenstra, p. 247: pricing at "less than fair value", `p₁/T < p*` (with `p₁, T > 0`), gives a
period-2 duty factor `1 + τ₂ = p*/(p₁/T) > 1`. -/
theorem antidumping_lessThanFairValue {p₁ T pstar : ℝ} (hp : 0 < p₁) (hT : 0 < T)
    (h : p₁ / T < pstar) : 1 < antidumpingDuty pstar (p₁ / T) := by
  unfold antidumpingDuty
  rw [one_lt_div (by positivity)]
  exact h

/-- Feenstra, p. 247 (initial investigation): with free entry of home firms and no tariff
revenue, welfare is `W(p, L) = V(p) + L` with `V'(p) = -d(p) < 0`, so a rise in the import price
`p₁ < p₁'` lowers welfare. -/
theorem antidumping_initial_investigation_loss {V d : ℝ → ℝ} (hV : ∀ q, HasDerivAt V (-d q) q)
    (hd : ∀ q, 0 < d q) (L : ℝ) {p₁ p₁' : ℝ} (h : p₁ < p₁') : V p₁' + L < V p₁ + L :=
  (reciprocalDumping_freeEntry_welfare hV hd L p₁' p₁).2 h

/-- Feenstra, p. 248 (continuing investigations): the duty after an administrative review,
`1 + τ₃ = p*/[p₂/(T(1 + τ₂))]`, equals `(1 + τ₂)[p*/(p₂/T)]`; in particular, if `p* = p₂/T`
(no evidence of dumping before the duty), `1 + τ₃ = 1 + τ₂`. -/
theorem antidumping_continuation {pstar p₂ T τ₂ : ℝ} (hp : p₂ ≠ 0) (hT : T ≠ 0)
    (hτ : 1 + τ₂ ≠ 0) :
    antidumpingDuty pstar (p₂ / (T * (1 + τ₂))) = (1 + τ₂) * antidumpingDuty pstar (p₂ / T) ∧
      (pstar = p₂ / T → antidumpingDuty pstar (p₂ / (T * (1 + τ₂))) = 1 + τ₂) := by
  have h1 : antidumpingDuty pstar (p₂ / (T * (1 + τ₂))) =
      (1 + τ₂) * antidumpingDuty pstar (p₂ / T) := by
    unfold antidumpingDuty
    field_simp
  refine ⟨h1, fun h => ?_⟩
  rw [h1, h]
  unfold antidumpingDuty
  rw [div_self (div_ne_zero hp hT), mul_one]

/-- Feenstra, (7.43), p. 248: with `T > 0`, `1 + τ₂ > 0`, a charge of dumping is avoided in the
review iff `p₂/[T(1 + τ₂)] ≥ p*`, iff `p₂ ≥ p* T(1 + τ₂)`; and since dumping occurred in period
1 (`p₁/T < p*`), `p* T(1 + τ₂) > p₁(1 + τ₂)`. -/
theorem equation_7_43 {p₁ p₂ pstar T τ₂ : ℝ} (hT : 0 < T) (hτ : 0 < 1 + τ₂)
    (hdump : p₁ / T < pstar) :
    (pstar ≤ p₂ / (T * (1 + τ₂)) ↔ pstar * T * (1 + τ₂) ≤ p₂) ∧
      p₁ * (1 + τ₂) < pstar * T * (1 + τ₂) := by
  constructor
  · rw [le_div_iff₀ (by positivity), mul_assoc]
  · rw [div_lt_iff₀ hT] at hdump
    exact mul_lt_mul_of_pos_right (by linarith) hτ

/-- Feenstra, p. 248: to avoid continuing duties the import price must rise by more than the
duty, `p₂/p₁ > 1 + τ₂` (more than complete pass-through). -/
theorem antidumping_overshifting {p₁ p₂ pstar T τ₂ : ℝ} (hp : 0 < p₁) (hT : 0 < T)
    (hτ : 0 < 1 + τ₂) (hdump : p₁ / T < pstar) (hok : pstar ≤ p₂ / (T * (1 + τ₂))) :
    1 + τ₂ < p₂ / p₁ := by
  obtain ⟨h1, h2⟩ := equation_7_43 hT hτ hdump
  rw [lt_div_iff₀ hp]
  linarith [h1.1 hok]

/-- Feenstra, p. 249: with a specific duty, `p = p* + t`, so `dp/dt = dp*/dt + 1`, and a
pass-through above one means `dp*/dt > 0`: a terms-of-trade loss. -/
theorem antidumping_passThrough_gt_one {p' q : ℝ} (h : p' = q + 1) : 1 < p' ↔ 0 < q := by
  constructor <;> intro h' <;> linarith

/-- Feenstra, p. 249: with free entry the welfare criterion is (7.26); when imports do not
exceed consumption (`0 ≤ m ≤ d(p)`, `d(p) > 0`) and the pass-through of the duty exceeds one,
`dp/dt > 1 ≥ m/d(p)`, the derivative of welfare at free trade is negative and a small duty
lowers welfare. -/
theorem antidumping_freeEntry_loss {V p m : ℝ → ℝ} {L D p' m' : ℝ}
    (hV : HasDerivAt V (-D) (p 0)) (hp : HasDerivAt p p' 0) (hm : HasDerivAt m m' 0)
    (hD : 0 < D) (hm0 : m 0 ≤ D) (hpt : 1 < p') :
    -D * p' + m 0 + 0 * m' < 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, freeEntryWelfare V p m L t < freeEntryWelfare V p m L 0 := by
  have hneg : -D * p' + m 0 + 0 * m' < 0 := by nlinarith
  refine ⟨hneg, ?_⟩
  obtain ⟨δ, hδ, h⟩ := tariff_small_gain_of_deriv_pos (equation_7_26 (L := L) hV hp hm).neg
    (by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have := h t ht
  simp only [Pi.neg_apply] at this
  linarith

/-- Feenstra, the exporter's period-1 problem (7.44), p. 253: with period-1 profits `P₁(p₁)`
(given the home price `q₁`), period-2 profits `P₂(τ₂)` under the duty, `P₂⁰` without it,
discount factor `δ` and probability `θ` of the duty `1 + τ₂ = p*/p₁`, the objective is
`P₁(p₁) + δ[θ P₂(p*/p₁ - 1) + (1 - θ) P₂⁰]`. -/
noncomputable def antidumpingThreatObjective (P₁ P₂ : ℝ → ℝ) (δ θ pstar P₂₀ p₁ : ℝ) : ℝ :=
  P₁ p₁ + δ * (θ * P₂ (pstar / p₁ - 1) + (1 - θ) * P₂₀)

/-- Feenstra, Problem 7.9, p. 253 (first-order condition of the foreign firm): the derivative
of (7.44) is `P₁'(p₁) + δθ P₂'(τ₂)(-p*/p₁²)`. -/
theorem problem_7_9_foc {P₁ P₂ : ℝ → ℝ} {δ θ pstar P₂₀ p₁ π₁' π₂' : ℝ} (hp : p₁ ≠ 0)
    (h₁ : HasDerivAt P₁ π₁' p₁) (h₂ : HasDerivAt P₂ π₂' (pstar / p₁ - 1)) :
    HasDerivAt (antidumpingThreatObjective P₁ P₂ δ θ pstar P₂₀)
      (π₁' + δ * θ * π₂' * (-pstar / p₁ ^ 2)) p₁ := by
  have hτ : HasDerivAt (fun p => pstar / p - 1) (-pstar / p₁ ^ 2) p₁ := by
    have := ((hasDerivAt_id' p₁).inv hp).const_mul pstar
    convert this.sub_const 1 using 1
    · funext p
      simp [div_eq_mul_inv]
    · ring
  have h := h₁.fun_add ((((h₂.comp p₁ hτ).const_mul θ).add_const ((1 - θ) * P₂₀)).const_mul δ)
  unfold antidumpingThreatObjective
  refine h.congr_deriv ?_
  ring

/-- Feenstra, Problem 7.9, p. 253: at the exporter's optimum (the derivative of (7.44) is zero),
if the threat is effective (`δθ > 0`), duties lower period-2 profits (`P₂' < 0`, Problem 7.8)
and `p* > 0`, then period-1 marginal profit is negative: `P₁'(p₁) < 0`. -/
theorem problem_7_9_marginal_profit {δ θ pstar p₁ π₁' π₂' : ℝ} (hδθ : 0 < δ * θ)
    (hπ₂ : π₂' < 0) (hps : 0 < pstar) (hp : p₁ ≠ 0)
    (hcrit : π₁' + δ * θ * π₂' * (-pstar / p₁ ^ 2) = 0) : π₁' < 0 := by
  have hsq : 0 < p₁ ^ 2 := by positivity
  have : 0 < δ * θ * π₂' * (-pstar / p₁ ^ 2) := by
    apply mul_pos_of_neg_of_neg
    · exact mul_neg_of_pos_of_neg hδθ hπ₂
    · exact div_neg_of_neg_of_pos (by linarith) hsq
  linarith

/-- Feenstra, Problem 7.9, p. 253 (holding `q₁` fixed): if period-1 marginal profit `P₁'` is
strictly decreasing (strict concavity), the static best response `p̄` has `P₁'(p̄) = 0`, and at
the threatened optimum `P₁'(p₁) < 0`, then `p₁ > p̄`: the threatened duty raises the period-1
price. -/
theorem problem_7_9_price_rises {dP₁ : ℝ → ℝ} (hanti : StrictAnti dP₁) {pbar p₁ : ℝ}
    (hbar : dP₁ pbar = 0) (h : dP₁ p₁ < 0) : pbar < p₁ := by
  by_contra hle
  have := hanti.antitone (not_lt.1 hle)
  linarith

/-- Feenstra, Problem 7.9, p. 253 (Bertrand equilibrium): totally differentiating the two
first-order conditions in `(p₁, q₁)` with respect to the threat `δθ`, with the home firm's
second derivative negative, a positive cross partial in the home condition (prices are
strategic complements: the home reaction curve slopes up), stability `Δ > 0` and a positive
shift `b = -P₂' p*/p₁² > 0` of the foreign condition, both prices rise. -/
theorem problem_7_9_equilibrium {a11 a12 a21 a22 b dp dq : ℝ} (h22 : a22 < 0)
    (h21 : 0 < a21) (hΔ : 0 < a11 * a22 - a12 * a21) (hb : 0 < b)
    (ha : a11 * dp + a12 * dq + b = 0) (hh : a21 * dp + a22 * dq = 0) : 0 < dp ∧ 0 < dq := by
  have hdp : dp = -(b * a22) / (a11 * a22 - a12 * a21) := by
    rw [eq_div_iff hΔ.ne']
    linear_combination a22 * ha - a12 * hh
  have hdp0 : 0 < dp := by
    rw [hdp]
    apply div_pos _ hΔ
    nlinarith
  refine ⟨hdp0, ?_⟩
  have : a22 * dq = -(a21 * dp) := by linarith
  nlinarith

/-- An instance of Problem 7.9: `P₁(p) = -(p - 2)²` (static best response `p̄ = 2`),
`P₂(τ) = -τ`, `δ = θ = 1`, `p* = 4`: the objective `-(p - 2)² - (4/p - 1)` has zero derivative
at the root `p₁ ∈ (2, 3)` of `p²(p - 2) = 2`, where `P₁'(p₁) < 0` and `p₁ > 2`. -/
theorem problem_7_9_example :
    ∃ p₁ : ℝ, 2 < p₁ ∧ p₁ < 3 ∧
      HasDerivAt (antidumpingThreatObjective (fun p => -(p - 2) ^ 2) (fun τ => -τ) 1 1 4 0) 0 p₁ ∧
      -2 * (p₁ - 2) < 0 := by
  have hcont : ContinuousOn (fun p : ℝ => p ^ 2 * (p - 2)) (Icc 2 3) := by fun_prop
  obtain ⟨p₁, ⟨h2, h3⟩, hval⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont
    (show (2 : ℝ) ∈ Icc ((fun p : ℝ => p ^ 2 * (p - 2)) 2) ((fun p : ℝ => p ^ 2 * (p - 2)) 3) by
      norm_num)
  simp only at hval
  have hp2 : 2 < p₁ := by
    rcases h2.lt_or_eq with h | h
    · exact h
    · subst h
      norm_num at hval
  have hp3 : p₁ < 3 := by
    rcases h3.lt_or_eq with h | h
    · exact h
    · subst h
      norm_num at hval
  have hp0 : p₁ ≠ 0 := by positivity
  refine ⟨p₁, hp2, hp3, ?_, by linarith⟩
  have h₁ : HasDerivAt (fun p : ℝ => -(p - 2) ^ 2) (-(2 * (p₁ - 2))) p₁ := by
    have := (((hasDerivAt_id' p₁).sub_const 2).pow 2).neg
    refine this.congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun τ : ℝ => -τ) (-1) (4 / p₁ - 1) := (hasDerivAt_id' _).neg
  refine (problem_7_9_foc hp0 h₁ h₂).congr_deriv ?_
  field_simp
  linear_combination (-2) * hval

end Feenstra.TariffsDumping
