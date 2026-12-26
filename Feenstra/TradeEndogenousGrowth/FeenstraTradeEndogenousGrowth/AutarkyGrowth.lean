/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.CESMonopolisticCompetition
import Mathlib

/-!
# Endogenous growth with expanding input variety: autarky (Feenstra, Ch. 10, pp. 348–352)

The Grossman–Helpman model: final output is a CES aggregate of `N` intermediate inputs, each
made one-for-one from labour by a monopolistic competitor, and a new input costs `α/N` units of
labour.

* (10.16)–(10.17), p. 349: with equal input quantities `xᵢ = x`, the CES output
  (`varietyGrowthCES`) is `y = N^{σ/(σ−1)}x = N^{1/(σ−1)}X`, `X = Nx` (`equation_10_17`); for
  fixed `X`, output rises with `N` (`varietyGrowth_output_strictMonoOn`).
* (10.20), p. 350: the pointwise first-order condition `e^{−ρτ}/E = λe^{−R(τ)}` gives
  `Ė/E = Ṙ − ρ` (`equation_10_20`); with the normalisation `E ≡ 1`, `Ṙ = ρ`
  (`equation_10_20_normalisation`).
* (10.21), p. 350: the monopoly price `p(1 − 1/σ) = w`, i.e. `p = wσ/(σ − 1)` (`equation_10_21`),
  the unique profit-maximising price for CES demand (`equation_10_21_monopoly`, from Ch. 5).
* (10.22), p. 351: profit `π = (p − w)x = wx/(σ − 1)` (`equation_10_22`).
* (10.23)–(10.24), p. 351: the value `V(t) = ∫_t^∞ e^{−ρ(τ−t)}π(τ)dτ` (`varietyGrowthValue`)
  satisfies `V̇ = ρV − π` (`equation_10_24`), and the fixed cost `αw/N` has derivative
  `αẇ/N − αwṄ/N²` (`equation_10_24_fixed_cost`).
* (10.25), p. 351: the no-arbitrage condition
  `[1/(σ − 1)](Nx/α) + ẇ/w − Ṅ/N = ρ` (`equation_10_25`).
* (10.26)–(10.27), p. 352: full employment `L = Nx + (α/N)Ṅ` gives `X = L − αg`
  (`equation_10_26`) and `[1/(σ − 1)][(L − αg)/α] + ẇ/w − g = ρ` (`equation_10_27`).
* (10.28), p. 352: in a steady state (`ẇ = 0`), `g_a = [L/α − (σ − 1)ρ]/σ` (`equation_10_28`),
  positive iff `L/α > (σ − 1)ρ` (`equation_10_28_pos`); production labour
  `X = L − αg_a > 0` (`varietyGrowth_production_labour_pos`).
* p. 352: GDP grows at `ẏ/y = g_a/(σ − 1)` (`varietyGrowth_output_growth`,
  `varietyGrowth_output_rate`), which is `[L/(α(σ − 1)) − ρ]/σ`, the form of Acemoglu's corrected
  §13.4 growth rate.
* Non-vacuity: on the balanced growth path (`w = 1`, `N = N₀e^{g_a t}`, `x = X/N`) the value of a
  firm equals the fixed cost at every date (`varietyGrowth_bgp_value`, from
  `varietyGrowthValue_exp`), and `equation_10_25` applies to it (`varietyGrowth_bgp`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology MeasureTheory

/-- Feenstra, (10.16), p. 349: the CES production function `y = (∑ᵢ xᵢ^{(σ−1)/σ})^{σ/(σ−1)}`
over `N` input varieties. -/
noncomputable def varietyGrowthCES {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i, x i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Feenstra, (10.17), p. 349: with all inputs used in the same quantity `x ≥ 0`,
`y = N^{σ/(σ−1)}x = N^{1/(σ−1)}X` with `X = Nx`. -/
theorem equation_10_17 {N : ℕ} {σ x : ℝ} (hN : 0 < N) (hσ : 1 < σ) (hx : 0 ≤ x) :
    varietyGrowthCES σ (fun _ : Fin N => x) = (N : ℝ) ^ (σ / (σ - 1)) * x ∧
      varietyGrowthCES σ (fun _ : Fin N => x) = (N : ℝ) ^ (1 / (σ - 1)) * (N * x) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : varietyGrowthCES σ (fun _ : Fin N => x) = (N : ℝ) ^ (σ / (σ - 1)) * x := by
    simp only [varietyGrowthCES, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Real.mul_rpow hNpos.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
    have : (σ - 1) / σ * (σ / (σ - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨h1, ?_⟩
  rw [h1, show σ / (σ - 1) = 1 / (σ - 1) + 1 by field_simp; ring, Real.rpow_add hNpos,
    Real.rpow_one]
  ring

/-- Feenstra, p. 349: holding the aggregate input `X > 0` fixed, output `N^{1/(σ−1)}X` rises
with the number of varieties `N` (`σ > 1`). -/
theorem varietyGrowth_output_strictMonoOn {σ X : ℝ} (hσ : 1 < σ) (hX : 0 < X) :
    StrictMonoOn (fun N : ℝ => N ^ (1 / (σ - 1)) * X) (Ioi 0) := by
  intro a ha b _ hab
  have hk : 0 < 1 / (σ - 1) := by apply div_pos one_pos; linarith
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (le_of_lt ha) hab hk) hX

/-- Feenstra, (10.20), p. 350 (via the first-order condition of Problem 10.3): if
`e^{−ρs}/E(s) = λe^{−R(s)}` at every date, with `E > 0`, then `Ė = E(Ṙ − ρ)`, i.e.
`Ė/E = Ṙ − ρ`. -/
theorem equation_10_20 {E R : ℝ → ℝ} {ρ lam R' τ : ℝ} (hE : ∀ s, 0 < E s)
    (hfoc : ∀ s, Real.exp (-ρ * s) / E s = lam * Real.exp (-R s)) (hR : HasDerivAt R R' τ) :
    HasDerivAt E (E τ * (R' - ρ)) τ := by
  have hlam : lam ≠ 0 := by
    intro h0
    have := hfoc 0
    rw [h0, zero_mul] at this
    exact (div_pos (Real.exp_pos _) (hE 0)).ne' this
  have hEf : E = fun s => Real.exp (R s - ρ * s) / lam := by
    funext s
    have h := hfoc s
    have hEs := (hE s).ne'
    rw [div_eq_iff hEs] at h
    rw [eq_div_iff hlam, sub_eq_add_neg, Real.exp_add, show -(ρ * s) = -ρ * s by ring, h,
      show Real.exp (R s) * (lam * Real.exp (-R s) * E s) =
        lam * E s * (Real.exp (R s) * Real.exp (-R s)) by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    ring
  have hd : HasDerivAt (fun s => Real.exp (R s - ρ * s) / lam)
      (Real.exp (R τ - ρ * τ) * (R' - ρ * 1) / lam) τ :=
    ((hR.sub ((hasDerivAt_id' τ).const_mul ρ)).exp).div_const lam
  rw [hEf]
  convert hd using 1
  ring

/-- Feenstra, p. 350: with the normalisation `E(t) ≡ 1`, the Euler equation (10.20) gives
`Ṙ = ρ`. -/
theorem equation_10_20_normalisation {R : ℝ → ℝ} {ρ lam R' τ : ℝ}
    (hfoc : ∀ s, Real.exp (-ρ * s) / 1 = lam * Real.exp (-R s)) (hR : HasDerivAt R R' τ) :
    R' = ρ := by
  have h := equation_10_20 (E := fun _ => (1 : ℝ)) (fun _ => one_pos) hfoc hR
  have h0 := h.unique (hasDerivAt_const τ (1 : ℝ))
  linarith

/-- Feenstra, (10.21), p. 350: marginal revenue equals marginal cost,
`p(1 − 1/σ) = w`, iff `p = w σ/(σ − 1)`. -/
theorem equation_10_21 {p w σ : ℝ} (hσ : 1 < σ) : p * (1 - 1 / σ) = w ↔ p = w * (σ / (σ - 1)) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- Feenstra, (10.21), p. 350: for CES demand `k p^{−σ}` and unit labour cost `w > 0`, the price
`wσ/(σ − 1)` maximises profit and is the only maximiser (Ch. 5, `equation_5_10_markup`). -/
theorem equation_10_21_monopoly {k w σ : ℝ} (hk : 0 < k) (hw : 0 < w) (hσ : 1 < σ) :
    TIO.Monopoly.IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => 1 * w * q)
        (w * (σ / (σ - 1))) ∧
      ∀ pm, TIO.Monopoly.IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => 1 * w * q) pm →
        pm = w * (σ / (σ - 1)) := by
  have h := Feenstra.GravityIncreasingReturns.equation_5_10_markup (β := 1) hk
    (by rw [one_mul]; exact hw) hσ
  have e : σ * (1 * w) / (σ - 1) = w * (σ / (σ - 1)) := by ring
  rw [e] at h
  exact h

/-- Feenstra, (10.22), p. 351: at the price (10.21), instantaneous profit is
`π = (p − w)x = wx/(σ − 1)`. -/
theorem equation_10_22 {w x σ : ℝ} (hσ : 1 < σ) :
    (w * (σ / (σ - 1)) - w) * x = 1 / (σ - 1) * (w * x) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, (10.23), p. 351: the present value at `t` of the profit stream `π`,
`V(t) = ∫_t^∞ e^{−ρ(τ−t)}π(τ)dτ`. -/
noncomputable def varietyGrowthValue (ρ : ℝ) (prof : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioi t, Real.exp (-ρ * (τ - t)) * prof τ

/-- `V(t) = e^{ρt}∫_t^∞ e^{−ρτ}π(τ)dτ`. -/
theorem varietyGrowthValue_eq (ρ : ℝ) (prof : ℝ → ℝ) (t : ℝ) :
    varietyGrowthValue ρ prof t =
      Real.exp (ρ * t) * ∫ τ in Ioi t, Real.exp (-ρ * τ) * prof τ := by
  unfold varietyGrowthValue
  rw [← integral_const_mul]
  congr 1
  funext τ
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- Feenstra, (10.24), p. 351: differentiating (10.23), `V̇ = ρV − π`, when `π` is continuous
and `e^{−ρτ}π(τ)` is integrable on `(a, ∞)` for some `a < t`. -/
theorem equation_10_24 {ρ a t : ℝ} {prof : ℝ → ℝ} (hπ : Continuous prof) (hat : a < t)
    (hint : IntegrableOn (fun τ => Real.exp (-ρ * τ) * prof τ) (Ioi a)) :
    HasDerivAt (varietyGrowthValue ρ prof) (ρ * varietyGrowthValue ρ prof t - prof t) t := by
  set f : ℝ → ℝ := fun τ => Real.exp (-ρ * τ) * prof τ with hfdef
  have hfc : Continuous f := by
    simp only [hfdef]
    fun_prop
  set I := ∫ τ in Ioi a, f τ
  have hval : ∀ s, a ≤ s →
      varietyGrowthValue ρ prof s = Real.exp (ρ * s) * (I - ∫ τ in a..s, f τ) := by
    intro s hs
    rw [varietyGrowthValue_eq, ← intervalIntegral.integral_Ioi_sub_Ioi hint hs]
    ring
  have hev : (fun s => Real.exp (ρ * s) * (I - ∫ τ in a..s, f τ)) =ᶠ[𝓝 t]
      varietyGrowthValue ρ prof := by
    filter_upwards [lt_mem_nhds hat] with s hs using (hval s hs.le).symm
  have hF : HasDerivAt (fun s => ∫ τ in a..s, f τ) (f t) t :=
    (hfc.integral_hasStrictDerivAt a t).hasDerivAt
  have hE : HasDerivAt (fun s => Real.exp (ρ * s)) (Real.exp (ρ * t) * (ρ * 1)) t :=
    ((hasDerivAt_id' t).const_mul ρ).exp
  have h := (hE.mul (hF.const_sub I)).congr_of_eventuallyEq hev.symm
  convert h using 1
  rw [hval t hat.le]
  simp only [hfdef]
  have : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (prof t) * this

/-- Feenstra, (10.24), p. 351 (right side): the fixed cost `αw/N` has time derivative
`αẇ/N − αwṄ/N²`. -/
theorem equation_10_24_fixed_cost {w N : ℝ → ℝ} {α t w' N' : ℝ} (hw : HasDerivAt w w' t)
    (hN : HasDerivAt N N' t) (hN0 : N t ≠ 0) :
    HasDerivAt (fun s => α * w s / N s) (α * w' / N t - α * w t * N' / N t ^ 2) t := by
  have h := (hw.const_mul α).div hN hN0
  convert h using 1
  field_simp

/-- Feenstra, (10.25), p. 351 (no arbitrage): if at every date the value of a firm (10.23), with
profit `π = wx/(σ − 1)`, equals the fixed cost `αw/N`, then
`[1/(σ − 1)](Nx/α) + (ẇ/w − Ṅ/N) = ρ`: dividends plus capital gains equal the interest rate. -/
theorem equation_10_25 {ρ σ α a t w' N' : ℝ} {w x N : ℝ → ℝ} (hσ : 1 < σ)
    (hcont : Continuous fun τ => w τ * x τ / (σ - 1)) (hat : a < t)
    (hint : IntegrableOn (fun τ => Real.exp (-ρ * τ) * (w τ * x τ / (σ - 1))) (Ioi a))
    (hzero : ∀ s, varietyGrowthValue ρ (fun τ => w τ * x τ / (σ - 1)) s = α * w s / N s)
    (hw : HasDerivAt w w' t) (hN : HasDerivAt N N' t) (hα : α ≠ 0) (hw0 : w t ≠ 0)
    (hN0 : N t ≠ 0) :
    1 / (σ - 1) * (N t * x t / α) + (w' / w t - N' / N t) = ρ := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hV := equation_10_24 hcont hat hint
  have hfun : varietyGrowthValue ρ (fun τ => w τ * x τ / (σ - 1)) = fun s => α * w s / N s :=
    funext hzero
  rw [hfun] at hV
  have hu := hV.unique (equation_10_24_fixed_cost (α := α) hw hN hN0)
  field_simp at hu ⊢
  linear_combination (-1) * hu

/-- Feenstra, (10.26), p. 352: full employment `L = Nx + (α/N)Ṅ` means production labour is
`X = Nx = L − αg` with `g = Ṅ/N`. -/
theorem equation_10_26 {L N x α N' : ℝ} (hN : N ≠ 0) (hL : L = N * x + α / N * N') :
    N * x = L - α * (N' / N) := by
  rw [hL]; field_simp; ring

/-- Feenstra, (10.27), p. 352: substituting `X = L − αg` into (10.25),
`[1/(σ − 1)][(L − αg)/α] + (ŵ − g) = ρ`. -/
theorem equation_10_27 {σ α L g X wh ρ : ℝ} (hX : X = L - α * g)
    (h : 1 / (σ - 1) * (X / α) + (wh - g) = ρ) :
    1 / (σ - 1) * ((L - α * g) / α) + (wh - g) = ρ := by
  rw [← hX]; exact h

/-- Feenstra, (10.28), p. 352: in a steady state with `ẇ = 0`, (10.27) holds iff
`g = g_a = [L/α − (σ − 1)ρ]/σ`. -/
theorem equation_10_28 {σ α L ρ g : ℝ} (hσ : 1 < σ) (hα : 0 < α) :
    1 / (σ - 1) * ((L - α * g) / α) + (0 - g) = ρ ↔ g = (L / α - (σ - 1) * ρ) / σ := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  have hα0 : α ≠ 0 := hα.ne'
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- Feenstra, p. 352: the autarky growth rate is positive iff `L/α > (σ − 1)ρ`. -/
theorem equation_10_28_pos {σ α L ρ : ℝ} (hσ : 1 < σ) :
    0 < (L / α - (σ - 1) * ρ) / σ ↔ (σ - 1) * ρ < L / α := by
  rw [div_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 352: with `g = g_a`, production labour `X = L − αg_a` is constant, and positive
when `L > 0`, `ρ ≥ 0`. -/
theorem varietyGrowth_production_labour_pos {σ α L ρ : ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (hL : 0 < L) (hρ : 0 ≤ ρ) : 0 < L - α * ((L / α - (σ - 1) * ρ) / σ) := by
  have hσ0 : 0 < σ := by linarith
  have e : L - α * ((L / α - (σ - 1) * ρ) / σ) = (σ - 1) * (L + α * ρ) / σ := by
    field_simp; ring
  rw [e]
  have : 0 < σ - 1 := by linarith
  positivity

/-- Feenstra, p. 352: with `N(t) = N₀e^{gt}` and fixed `X`, output `y = N^{1/(σ−1)}X` grows at
`ẏ = y·g/(σ − 1)`. -/
theorem varietyGrowth_output_growth {σ g N0 X t : ℝ} (hN0 : 0 < N0) :
    HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ (1 / (σ - 1)) * X)
      ((N0 * Real.exp (g * t)) ^ (1 / (σ - 1)) * X * (g / (σ - 1))) t := by
  have hfun : (fun s => (N0 * Real.exp (g * s)) ^ (1 / (σ - 1)) * X) =
      fun s => N0 ^ (1 / (σ - 1)) * X * Real.exp (g * s * (1 / (σ - 1))) := by
    funext s
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring
  rw [hfun]
  have h := (((hasDerivAt_id' t).const_mul g).mul_const (1 / (σ - 1))).exp.const_mul
    (N0 ^ (1 / (σ - 1)) * X)
  convert h using 1
  rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
  ring

/-- Feenstra, p. 352: on the steady state, GDP grows at `ẏ/y = g_a/(σ − 1)
= [L/(α(σ − 1)) − ρ]/σ`; this is the form of the corrected §13.4 growth rate in the Acemoglu
formalisation (`L_R` there, `1/α = η`). -/
theorem varietyGrowth_output_rate {σ α L ρ y : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hy : y ≠ 0) :
    y * ((L / α - (σ - 1) * ρ) / σ / (σ - 1)) / y = (L / (α * (σ - 1)) - ρ) / σ := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  field_simp

/-- The value (10.23) of an exponentially declining profit stream `ce^{−gτ}` is
`ce^{−gt}/(ρ + g)` when `ρ + g > 0`. -/
theorem varietyGrowthValue_exp {ρ g c t : ℝ} (h : 0 < ρ + g) :
    varietyGrowthValue ρ (fun τ => c * Real.exp (-g * τ)) t =
      c * Real.exp (-g * t) / (ρ + g) := by
  rw [varietyGrowthValue_eq]
  have hint : (fun τ => Real.exp (-ρ * τ) * (c * Real.exp (-g * τ))) =
      fun τ => c * Real.exp (-(ρ + g) * τ) := by
    funext τ
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [hint, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have : Real.exp (ρ * t) * Real.exp (-(ρ + g) * t) = Real.exp (-g * t) := by
    rw [← Real.exp_add]; ring_nf
  have hne : ρ + g ≠ 0 := h.ne'
  field_simp
  rw [show -(t * (ρ + g)) = -(ρ + g) * t by ring, show -(t * g) = -g * t by ring, ← this]
  ring

/-- Feenstra, pp. 351–352 (non-vacuity of (10.25)): on the balanced growth path with `w = 1`,
`g = g_a`, `X = L − αg_a`, `N(t) = N₀e^{gt}` and `x = X/N`, the value of a firm equals the fixed
cost `αw/N` at every date. -/
theorem varietyGrowth_bgp_value {σ α L ρ N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hN0 : 0 < N0)
    (hρ : 0 < ρ) (hL : (σ - 1) * ρ < L / α) (t : ℝ) :
    let g := (L / α - (σ - 1) * ρ) / σ
    varietyGrowthValue ρ
        (fun τ => 1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1)) t =
      α * 1 / (N0 * Real.exp (g * t)) := by
  intro g
  have hg : 0 < g := (equation_10_28_pos hσ).mpr hL
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hfun : (fun τ => 1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1)) =
      fun τ => (L - α * g) / (N0 * (σ - 1)) * Real.exp (-g * τ) := by
    funext τ
    rw [neg_mul, Real.exp_neg]
    field_simp
  rw [hfun, varietyGrowthValue_exp (by linarith)]
  have hX : L - α * g = α * (σ - 1) * (ρ + g) := by
    simp only [g]; field_simp; ring
  rw [hX, neg_mul, Real.exp_neg]
  have : ρ + g ≠ 0 := by linarith
  field_simp

/-- Feenstra, (10.25)–(10.28), pp. 351–352 (non-vacuity): the balanced growth path satisfies all
hypotheses of `equation_10_25`, and there the no-arbitrage condition reads (10.27) with
`ẇ = 0` and `g = g_a`. -/
theorem varietyGrowth_bgp {σ α L ρ N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hN0 : 0 < N0)
    (hρ : 0 < ρ) (hL : (σ - 1) * ρ < L / α) (t : ℝ) :
    let g := (L / α - (σ - 1) * ρ) / σ
    1 / (σ - 1) * (N0 * Real.exp (g * t) * ((L - α * g) / (N0 * Real.exp (g * t))) / α) +
        (0 / 1 - N0 * Real.exp (g * t) * g / (N0 * Real.exp (g * t))) = ρ := by
  intro g
  have hg : 0 < g := (equation_10_28_pos hσ).mpr hL
  have hσ1 : 0 < σ - 1 := by linarith
  have hNt : ∀ s, N0 * Real.exp (g * s) ≠ 0 := fun s => (mul_pos hN0 (Real.exp_pos _)).ne'
  have hN : HasDerivAt (fun s => N0 * Real.exp (g * s)) (N0 * Real.exp (g * t) * g) t := by
    have h := (((hasDerivAt_id' t).const_mul g).exp).const_mul N0
    convert h using 1; ring
  have hfun : (fun τ => Real.exp (-ρ * τ) *
      (1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1))) =
      fun τ => (L - α * g) / (N0 * (σ - 1)) * Real.exp ((-(ρ + g)) * τ) := by
    funext τ
    rw [show -(ρ + g) * τ = -ρ * τ + -(g * τ) by ring, Real.exp_add, Real.exp_neg]
    field_simp
  have hint : IntegrableOn (fun τ => Real.exp (-ρ * τ) *
      (1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1))) (Ioi (t - 1)) := by
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (by linarith) _).const_mul _
  have hcont : Continuous fun τ => 1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1) := by
    refine Continuous.div_const (continuous_const.mul (continuous_const.div (by fun_prop) hNt)) _
  exact equation_10_25 (w := fun _ => 1) (x := fun τ => (L - α * g) / (N0 * Real.exp (g * τ)))
    (N := fun s => N0 * Real.exp (g * s)) hσ hcont (by linarith : t - 1 < t) hint
    (varietyGrowth_bgp_value hσ hα hN0 hρ hL) (hasDerivAt_const t 1) hN hα.ne' one_ne_zero (hNt t)

end Feenstra.TradeEndogenousGrowth
