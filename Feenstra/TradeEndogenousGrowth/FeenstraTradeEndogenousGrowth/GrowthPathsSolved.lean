/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.AutarkyGrowth
import FeenstraTradeEndogenousGrowth.ProblemsE2

/-!
# Growth paths without assuming differentiability (Feenstra, Ch. 10, pp. 349–357, 369–370)

`AutarkyGrowth` takes the wage `w(t)` and the number of inputs `N(t)` as differentiable. Here an
innovating economy is given in levels, `VarietyEconomy`: the present value of profits equals the
fixed cost `αw/N` at every date, (10.23), and `N` is the cumulated flow of new inputs, the integral
form of the R&D equation in (10.26). Integrability is the only regularity assumed.

* Cumulated flows and present values: `growthPaths_cumulated_continuousAt`,
  `growthPaths_cumulated_hasDerivAt`, `growthPaths_tail`; the value `growthPathsValue` at a general
  interest rate, with `V̇ = ṘV − π` (`growthPathsValue_hasDerivAt`).
* `VarietyEconomy.continuousAt_variety`, `VarietyEconomy.continuousAt_wage` (`w = VN/α`) and
  `VarietyEconomy.hasDerivAt`: `N` and `w` are differentiable where production labour `X` is
  continuous and `R` is differentiable. Zero profits alone determine only `w/N`; the R&D equation
  determines `N`, hence `w`.
* `equation_10_25_solved`: in autarky, constant expenditure (`E ≡ 1`) makes `X` a function of the
  wage, so all paths are differentiable, and (10.24), (10.25) and (10.27) hold.
* Instance: the balanced growth path, `autarkyPath_bgp`.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology MeasureTheory

/-! ### Cumulated flows and present values -/

/-- A cumulated flow `F(s) = F(a) + ∫ₐˢ f` is continuous at every `t > a`; `f` need only be
integrable. -/
theorem growthPaths_cumulated_continuousAt {f F : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hint : ∀ s, a ≤ s → IntervalIntegrable f volume a s)
    (hF : ∀ s, a ≤ s → F s = F a + ∫ τ in a..s, f τ) : ContinuousAt F t := by
  have hab : a ≤ t + 1 := by linarith
  have hi : IntegrableOn f (uIcc a (t + 1)) := by
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hint _ hab)
    rwa [uIcc_of_le hab]
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hab] at hc
  have hc' : ContinuousAt (fun s => ∫ τ in a..s, f τ) t :=
    hc.continuousAt (Icc_mem_nhds hat (by linarith))
  refine (hc'.const_add (F a)).congr ?_
  filter_upwards [lt_mem_nhds hat] with s hs using (hF s hs.le).symm

/-- A cumulated flow `F(s) = F(a) + ∫ₐˢ f` has derivative `f(t)` wherever the flow is
continuous. -/
theorem growthPaths_cumulated_hasDerivAt {f F : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hint : ∀ s, a ≤ s → IntervalIntegrable f volume a s)
    (hF : ∀ s, a ≤ s → F s = F a + ∫ τ in a..s, f τ) (hf : ContinuousAt f t) :
    HasDerivAt F (f t) t := by
  have hab : a ≤ t + 1 := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hint _ hab)
  have hm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ⟨Icc a (t + 1), Icc_mem_nhds hat (by linarith), hi.aestronglyMeasurable⟩
  have h := (intervalIntegral.integral_hasDerivAt_right (hint t hat.le) hm hf).const_add (F a)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hat] with s hs using hF s hs.le

/-- Feenstra, (10.23), p. 351, and p. 354: the present value at `t` of the profit stream `π` when
the cumulative nominal interest rate is `R`, `V(t) = ∫_t^∞ e^{−(R(τ) − R(t))}π(τ)dτ`. -/
noncomputable def growthPathsValue (R prof : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioi t, Real.exp (-(R τ - R t)) * prof τ

/-- With `R(τ) = ρτ` the value is (10.23), `varietyGrowthValue`. -/
theorem growthPathsValue_autarky (ρ : ℝ) (prof : ℝ → ℝ) :
    growthPathsValue (fun τ => ρ * τ) prof = varietyGrowthValue ρ prof := by
  funext t
  unfold growthPathsValue varietyGrowthValue
  congr 1
  funext τ
  ring_nf

/-- `V(s) = e^{R(s)}(∫ₐ^∞ e^{−R}π − ∫ₐˢ e^{−R}π)` for `s ≥ a`. -/
theorem growthPathsValue_eq {R prof : ℝ → ℝ} {a s : ℝ} (has : a ≤ s)
    (hint : IntegrableOn (fun τ => Real.exp (-R τ) * prof τ) (Ioi a)) :
    growthPathsValue R prof s = Real.exp (R s) *
      ((∫ τ in Ioi a, Real.exp (-R τ) * prof τ) - ∫ τ in a..s, Real.exp (-R τ) * prof τ) := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hint has, sub_sub_cancel, ← integral_const_mul]
  unfold growthPathsValue
  congr 1
  funext τ
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The present value `∫ₛ^∞ e^{−R}π` at date-`a` prices is continuous in `s > a`, and has derivative
`−e^{−R(t)}π(t)` where `e^{−R}π` is continuous. -/
theorem growthPaths_tail {f : ℝ → ℝ} {a t : ℝ} (hat : a < t) (hint : IntegrableOn f (Ioi a)) :
    ContinuousAt (fun s => (∫ τ in Ioi a, f τ) - ∫ τ in a..s, f τ) t ∧
      (ContinuousAt f t →
        HasDerivAt (fun s => (∫ τ in Ioi a, f τ) - ∫ τ in a..s, f τ) (-f t) t) := by
  have hi : ∀ s, a ≤ s → IntervalIntegrable f volume a s := fun s hs =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hF : ∀ s, a ≤ s → (fun s => ∫ τ in a..s, f τ) s =
      (fun s => ∫ τ in a..s, f τ) a + ∫ τ in a..s, f τ := fun s _ => by simp
  exact ⟨continuousAt_const.sub (growthPaths_cumulated_continuousAt hat hi hF),
    fun hf => (growthPaths_cumulated_hasDerivAt hat hi hF hf).const_sub _⟩

/-- Feenstra, (10.24), p. 351, with a general interest rate: `V̇ = ṘV − π` at any `t > a` where the
profit stream is continuous and `R` is differentiable. Compared with `equation_10_24`, nothing is
assumed about `π` away from `t` but integrability. -/
theorem growthPathsValue_hasDerivAt {R prof : ℝ → ℝ} {a t R' : ℝ} (hat : a < t)
    (hint : IntegrableOn (fun τ => Real.exp (-R τ) * prof τ) (Ioi a))
    (hR : HasDerivAt R R' t) (hπ : ContinuousAt prof t) :
    HasDerivAt (growthPathsValue R prof) (R' * growthPathsValue R prof t - prof t) t := by
  have hf : ContinuousAt (fun τ => Real.exp (-R τ) * prof τ) t :=
    hR.continuousAt.neg.rexp.mul hπ
  have h := hR.exp.mul ((growthPaths_tail hat hint).2 hf)
  have hev : growthPathsValue R prof =ᶠ[𝓝 t] fun s => Real.exp (R s) *
      ((∫ τ in Ioi a, Real.exp (-R τ) * prof τ) - ∫ τ in a..s, Real.exp (-R τ) * prof τ) := by
    filter_upwards [lt_mem_nhds hat] with s hs using growthPathsValue_eq hs.le hint
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [growthPathsValue_eq hat.le hint]
  have : Real.exp (R t) * Real.exp (-R t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-prof t) * this

/-! ### One innovating economy -/

/-- An economy with expanding input variety, on the dates `s > a` (`a = 0` in the book), in levels
and with no regularity beyond integrability. `R` is the cumulative interest rate, `w` the wage, `N`
the number of inputs and `X` production labour.
* `value`: zero profits (10.23), the present value of profits `π = wx/(σ − 1)`, `x = X/N`, is the
  fixed cost `αw/N`;
* `variety`: the R&D equation (10.26), `Ṅ = (N/α)(L − X)`, in integral form: the stock of
  varieties is the cumulated flow of new ones. -/
structure VarietyEconomy (σ α L a : ℝ) (R w N X : ℝ → ℝ) : Prop where
  sigma : 1 < σ
  alpha : 0 < α
  wage_pos : ∀ s, a < s → 0 < w s
  variety_pos : ∀ s, a < s → 0 < N s
  value : ∀ s, a < s → growthPathsValue R (fun τ => w τ * (X τ / N τ) / (σ - 1)) s = α * w s / N s
  value_int : IntegrableOn (fun τ => Real.exp (-R τ) * (w τ * (X τ / N τ) / (σ - 1))) (Ioi a)
  variety : ∀ s, a ≤ s → N s = N a + ∫ τ in a..s, N τ / α * (L - X τ)
  variety_int : ∀ s, a ≤ s → IntervalIntegrable (fun τ => N τ / α * (L - X τ)) volume a s

/-- The number of varieties is continuous, because it is cumulated R&D. -/
theorem VarietyEconomy.continuousAt_variety {σ α L a : ℝ} {R w N X : ℝ → ℝ}
    (h : VarietyEconomy σ α L a R w N X) {t : ℝ} (ht : a < t) : ContinuousAt N t :=
  growthPaths_cumulated_continuousAt ht h.variety_int h.variety

/-- Zero profits determine the wage: `w = VN/α`. -/
theorem VarietyEconomy.wage_eq {σ α L a : ℝ} {R w N X : ℝ → ℝ}
    (h : VarietyEconomy σ α L a R w N X) {s : ℝ} (hs : a < s) :
    w s = growthPathsValue R (fun τ => w τ * (X τ / N τ) / (σ - 1)) s * N s / α := by
  have h1 := (h.variety_pos s hs).ne'
  have h2 := h.alpha.ne'
  rw [h.value s hs]
  field_simp

/-- The wage is continuous where the interest rate path is: `w = VN/α`, a present value times a
cumulated stock. -/
theorem VarietyEconomy.continuousAt_wage {σ α L a : ℝ} {R w N X : ℝ → ℝ}
    (h : VarietyEconomy σ α L a R w N X) {t : ℝ} (ht : a < t) (hR : ContinuousAt R t) :
    ContinuousAt w t := by
  have hV : ContinuousAt (growthPathsValue R (fun τ => w τ * (X τ / N τ) / (σ - 1))) t := by
    refine (hR.rexp.mul (growthPaths_tail ht h.value_int).1).congr ?_
    filter_upwards [lt_mem_nhds ht] with s hs using (growthPathsValue_eq hs.le h.value_int).symm
  refine ((hV.mul (h.continuousAt_variety ht)).div_const α).congr ?_
  filter_upwards [lt_mem_nhds ht] with s hs using (h.wage_eq hs).symm

/-- Feenstra, (10.24)–(10.26), pp. 351–352: varieties and the wage are differentiable at any date
where production labour `X` is continuous and `R` is differentiable:
`Ṅ = N(L − X)/α` and `ẇ = w[Ṙ + (L − X)/α − X/(α(σ − 1))]`. -/
theorem VarietyEconomy.hasDerivAt {σ α L a : ℝ} {R w N X : ℝ → ℝ}
    (h : VarietyEconomy σ α L a R w N X) {t R' : ℝ} (ht : a < t) (hR : HasDerivAt R R' t)
    (hX : ContinuousAt X t) :
    HasDerivAt N (N t * ((L - X t) / α)) t ∧
      HasDerivAt w (w t * (R' + (L - X t) / α - X t / (α * (σ - 1)))) t := by
  have hNc := h.continuousAt_variety ht
  have hwc := h.continuousAt_wage ht hR.continuousAt
  have hN0 := (h.variety_pos t ht).ne'
  have hα := h.alpha.ne'
  have hσ : σ - 1 ≠ 0 := by linarith [h.sigma]
  have hN : HasDerivAt N (N t * ((L - X t) / α)) t := by
    refine (growthPaths_cumulated_hasDerivAt ht h.variety_int h.variety
      ((hNc.div_const α).mul (continuousAt_const.sub hX))).congr_deriv ?_
    ring
  refine ⟨hN, ?_⟩
  have hπ : ContinuousAt (fun τ => w τ * (X τ / N τ) / (σ - 1)) t :=
    (hwc.mul (hX.div hNc hN0)).div_const _
  have hV := growthPathsValue_hasDerivAt ht h.value_int hR hπ
  have hev : w =ᶠ[𝓝 t] fun s =>
      growthPathsValue R (fun τ => w τ * (X τ / N τ) / (σ - 1)) s * N s / α := by
    filter_upwards [lt_mem_nhds ht] with s hs using h.wage_eq hs
  refine (((hV.mul hN).div_const α).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [h.value t ht]
  field_simp
  ring

/-! ### Autarky -/

/-- Feenstra, p. 350: in autarky with expenditure constant (the normalisation `E ≡ 1`) the final
good's zero-profit condition `pX = E`, `p = wσ/(σ − 1)`, makes production labour continuous. -/
theorem autarkyPath_production_eq {σ w X E0 : ℝ} (hσ : 1 < σ) (hw : 0 < w)
    (h : w * (σ / (σ - 1)) * X = E0) : X = E0 * (σ - 1) / (σ * w) := by
  have h1 : σ - 1 ≠ 0 := by linarith
  have h2 : σ ≠ 0 := by linarith
  rw [← h]
  field_simp

/-- Feenstra, (10.24)–(10.27), pp. 351–352, with the paths solved. In an autarky equilibrium with
expenditure normalised to a constant `E₀` (`E ≡ 1` in the book, so `Ṙ = ρ`), given only in
levels (zero profits (10.23) at every date, cumulated R&D (10.26), and `pX = E₀`), the paths of
`N`, `w` and `X` are differentiable at every `t > a`, the fixed cost `αw/N` has the derivative
in (10.24), and the arbitrage condition (10.25) and (10.27) hold. -/
theorem equation_10_25_solved {σ α ρ L a E0 t : ℝ} {w N X : ℝ → ℝ}
    (h : VarietyEconomy σ α L a (fun τ => ρ * τ) w N X)
    (hE : ∀ s, a < s → w s * (σ / (σ - 1)) * X s = E0) (ht : a < t) :
    ∃ w' N' X' : ℝ, HasDerivAt w w' t ∧ HasDerivAt N N' t ∧ HasDerivAt X X' t ∧
      HasDerivAt (fun s => α * w s / N s) (α * w' / N t - α * w t * N' / N t ^ 2) t ∧
      N' / N t = (L - X t) / α ∧
      1 / (σ - 1) * (X t / α) + (w' / w t - N' / N t) = ρ ∧
      1 / (σ - 1) * ((L - α * (N' / N t)) / α) + (w' / w t - N' / N t) = ρ := by
  have hR : HasDerivAt (fun τ => ρ * τ) ρ t := by
    simpa using (hasDerivAt_id' t).const_mul ρ
  have hw0 := (h.wage_pos t ht).ne'
  have hN0 := (h.variety_pos t ht).ne'
  have hα := h.alpha.ne'
  have hσ0 : σ ≠ 0 := by linarith [h.sigma]
  have hσ : σ - 1 ≠ 0 := by linarith [h.sigma]
  have hev : X =ᶠ[𝓝 t] fun s => E0 * (σ - 1) / (σ * w s) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact autarkyPath_production_eq h.sigma (h.wage_pos s hs) (hE s hs)
  have hXc : ContinuousAt X t := by
    refine (ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (h.continuousAt_wage ht hR.continuousAt)) ?_).congr hev.symm
    exact mul_ne_zero hσ0 hw0
  obtain ⟨hN, hw⟩ := h.hasDerivAt ht hR hXc
  have hX := ((hasDerivAt_const t (E0 * (σ - 1))).div (hw.const_mul σ)
    (mul_ne_zero hσ0 hw0)).congr_of_eventuallyEq hev
  refine ⟨_, _, _, hw, hN, hX, equation_10_24_fixed_cost hw hN hN0, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring

/-- Non-vacuity of `equation_10_25_solved`: the balanced growth path (10.28), with `w = 1`,
`g = g_a`, `X = L − αg_a`, `N(t) = N₀e^{gt}` and `R = ρt`. -/
theorem autarkyPath_bgp {σ α L ρ N0 a : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hN0 : 0 < N0)
    (hρ : 0 < ρ) (hL : (σ - 1) * ρ < L / α) :
    VarietyEconomy σ α L a (fun τ => ρ * τ) (fun _ => 1)
      (fun s => N0 * Real.exp (spilloverGrowthRate σ α ρ L * s))
      (fun _ => L - α * spilloverGrowthRate σ α ρ L) := by
  set g := spilloverGrowthRate σ α ρ L with hgdef
  have hg : 0 < g := (equation_10_28_pos hσ).mpr hL
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hd : ∀ s, HasDerivAt (fun s => N0 * Real.exp (g * s))
      (N0 * Real.exp (g * s) / α * (L - (L - α * g))) s := by
    intro s
    refine ((((hasDerivAt_id' s).const_mul g).exp).const_mul N0).congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun s => N0 * Real.exp (g * s) / α * (L - (L - α * g)) := by fun_prop
  refine ⟨hσ, hα, fun _ _ => one_pos, fun s _ => by positivity, fun s _ => ?_, ?_, fun s _ => ?_,
    fun s _ => hc.intervalIntegrable _ _⟩
  · rw [growthPathsValue_autarky]
    exact varietyGrowth_bgp_value hσ hα hN0 hρ hL s
  · have hfun : (fun τ => Real.exp (-(ρ * τ)) *
        (1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1))) =
        fun τ => (L - α * g) / (N0 * (σ - 1)) * Real.exp ((-(ρ + g)) * τ) := by
      funext τ
      rw [show -(ρ + g) * τ = -(ρ * τ) + -(g * τ) by ring, Real.exp_add, Real.exp_neg (g * τ)]
      field_simp
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (by linarith) _).const_mul _
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
    ring

end Feenstra.TradeEndogenousGrowth
