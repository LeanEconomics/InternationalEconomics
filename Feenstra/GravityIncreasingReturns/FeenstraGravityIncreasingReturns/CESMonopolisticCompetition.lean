/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.Krugman
import TIOProductDifferentiation.DixitStiglitz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Monopolistic competition with CES utility

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 143–144, equations (5.10)–(5.12).

With `v(c) = c^ρ`, `ρ = (σ − 1)/σ`, `σ > 1` (5.10):

* the elasticity `η = −v'/(c v'')` of (5.4) equals `σ` at every `c > 0`
  (`equation_5_10_elasticity`), so the PP curve is flat at `βσ/(σ − 1)`
  (`equation_5_10_markup_PP`);
* the profit-maximising price for demand `k p^{−σ}` and marginal cost `βw` is the unique
  `p = σβw/(σ − 1)` (`equation_5_10_markup`, from Tirole's `eq_7_19`);
* (5.11) profit is `w(βy/(σ − 1) − α)` (`equation_5_11`), and (5.12) zero profit holds iff
  `y = (σ − 1)α/β` (`equation_5_12`, from Tirole's `eq_7_20`);
* there is no scale and no selection effect: firm output and the number of varieties produced in
  each country, `N = L/(α + βy) = L/(σα)`, do not depend on the size of the trading world, while
  the varieties consumed rise with trade (`ces_no_scale_no_selection`);
* the CES utility is homothetic (`ces_homothetic`), but the claim on p. 144 that no other `v`
  gives homothetic preferences is false: `v = log` does (`ces_log_homothetic`), and `log` is not of
  the form `a c^ρ + b` (`ces_homotheticOnly_printed_false`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Set TIO.ProductDifferentiation TIO.Monopoly

/-- Feenstra, (5.10), p. 143: for `v(c) = c^ρ`, `v'(c) = ρ c^{ρ−1}` and `v''(c) = ρ(ρ−1)c^{ρ−2}`
at `c > 0`. -/
theorem equation_5_10_derivs {ρ c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ => x ^ ρ) (ρ * c ^ (ρ - 1)) c ∧
      HasDerivAt (fun x : ℝ => ρ * x ^ (ρ - 1)) (ρ * (ρ - 1) * c ^ (ρ - 2)) c := by
  refine ⟨hasDerivAt_rpow_const (Or.inl hc.ne'), ?_⟩
  have h := (hasDerivAt_rpow_const (p := ρ - 1) (Or.inl hc.ne')).const_mul ρ
  have e : ρ - 1 - 1 = ρ - 2 := by ring
  rw [e] at h
  convert h using 1
  ring

/-- Feenstra, (5.10), p. 143: with `v(c) = c^ρ`, `ρ = (σ − 1)/σ`, `σ > 1`, the elasticity of
demand (5.4), `−v'/(c v'')`, equals `σ` at every `c > 0`. -/
theorem equation_5_10_elasticity {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) :
    krugmanElasticity (fun x => (σ - 1) / σ * x ^ ((σ - 1) / σ - 1))
      (fun x => (σ - 1) / σ * ((σ - 1) / σ - 1) * x ^ ((σ - 1) / σ - 2)) c = σ := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hpow : c * c ^ ((σ - 1) / σ - 2) = c ^ ((σ - 1) / σ - 1) := by
    have : (σ - 1) / σ - 1 = ((σ - 1) / σ - 2) + 1 := by ring
    rw [this, rpow_add_one hc.ne', mul_comm]
  have hne : c ^ ((σ - 1) / σ - 1) ≠ 0 := (rpow_pos_of_pos hc _).ne'
  simp only [krugmanElasticity]
  have e : c * ((σ - 1) / σ * ((σ - 1) / σ - 1) * c ^ ((σ - 1) / σ - 2)) =
      (σ - 1) / σ * ((σ - 1) / σ - 1) * c ^ ((σ - 1) / σ - 1) := by
    rw [← hpow]; ring
  rw [e]
  field_simp
  ring

/-- Feenstra, p. 143: with a constant elasticity `η ≡ σ` the PP curve (5.6) is flat at the fixed
markup `p/w = βσ/(σ − 1)`, i.e. `p/(βw) = σ/(σ − 1)`. -/
theorem equation_5_10_markup_PP (β σ c : ℝ) :
    krugmanPP β (fun _ => σ) c = β * σ / (σ - 1) := rfl

/-- Feenstra, p. 143: for the CES demand `k p^{−σ}` (`k > 0`, `σ > 1`) and constant marginal
cost `βw > 0`, the price `σβw/(σ − 1)` maximises profit and is the only maximiser; the markup over
marginal cost is `σ/(σ − 1)`. From Tirole's `eq_7_19` with `ρ = (σ − 1)/σ`. -/
theorem equation_5_10_markup {k β w σ : ℝ} (hk : 0 < k) (hβw : 0 < β * w) (hσ : 1 < σ) :
    IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => β * w * q) (σ * (β * w) / (σ - 1)) ∧
      ∀ pm, IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => β * w * q) pm →
        pm = σ * (β * w) / (σ - 1) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hρ0 : 0 < (σ - 1) / σ := div_pos (by linarith) (by linarith)
  have hρ1 : (σ - 1) / σ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have he : -(1 / (1 - (σ - 1) / σ)) = -σ := by field_simp; ring
  have hp : β * w / ((σ - 1) / σ) = σ * (β * w) / (σ - 1) := by field_simp
  have h := eq_7_19 hk hβw hρ0 hρ1
  rw [he, hp] at h
  exact h

/-- Feenstra, (5.11), p. 144: at the price `p = σβw/(σ − 1)`, profit
`py − w(α + βy)` equals `w(βy/(σ − 1) − α)`. -/
theorem equation_5_11 {σ β w α y : ℝ} (hσ : 1 < σ) :
    σ * (β * w) / (σ - 1) * y - w * (α + β * y) = w * (β * y / (σ - 1) - α) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, (5.12), p. 144: zero profit at the CES markup price holds iff firm output is
`y = (σ − 1)α/β` (`β, w > 0`, `σ > 1`). From Tirole's `eq_7_20`. -/
theorem equation_5_12 {σ β w α y : ℝ} (hσ : 1 < σ) (hβ : 0 < β) (hw : 0 < w) :
    σ * (β * w) / (σ - 1) * y - w * (α + β * y) = 0 ↔ y = (σ - 1) * α / β := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hρ0 : 0 < (σ - 1) / σ := div_pos (by linarith) (by linarith)
  have hρ1 : (σ - 1) / σ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := eq_7_20 (f := w * α) (q := y) (mul_pos hβ hw) hρ0 hρ1
  have e1 : σ * (β * w) / (σ - 1) * y - w * (α + β * y) = 0 ↔
      (β * w / ((σ - 1) / σ) - β * w) * y = w * α := by
    have : β * w / ((σ - 1) / σ) = σ * (β * w) / (σ - 1) := by field_simp
    rw [this]
    constructor <;> intro h' <;> linarith
  have e2 : (σ - 1) / σ * (w * α) / (β * w * (1 - (σ - 1) / σ)) = (σ - 1) * α / β := by
    field_simp
    ring
  rw [e1, h, e2]

/-- Feenstra, p. 144: no scale and no selection effect with CES. Firm output
`y = (σ − 1)α/β` does not involve the labour force, and a country with labour `Lₕ` produces
`N = Lₕ/(α + βy) = Lₕ/(σα)` varieties whatever the size of the trading world; the varieties
consumed in a world of countries with labour `Lₖ`, `Σₖ Lₖ/(σα)`, are at least those produced at
home, strictly more when another country has positive labour. -/
theorem ces_no_scale_no_selection {σ α β Lₕ : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hβ : 0 < β)
    {ι : Type*} (s : Finset ι) (L : ι → ℝ) (h : ι) (hh : h ∈ s) (hL : ∀ i ∈ s, 0 ≤ L i)
    (hLh : L h = Lₕ) :
    Lₕ / (α + β * ((σ - 1) * α / β)) = Lₕ / (σ * α) ∧
      Lₕ / (σ * α) ≤ ∑ i ∈ s, L i / (σ * α) ∧
      (∀ j ∈ s, j ≠ h → 0 < L j → Lₕ / (σ * α) < ∑ i ∈ s, L i / (σ * α)) := by
  classical
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  refine ⟨?_, ?_, fun j hj hjh hLj => ?_⟩
  · congr 1; field_simp; ring
  · rw [← hLh]
    exact Finset.single_le_sum (f := fun i => L i / (σ * α))
      (fun i hi => div_nonneg (hL i hi) hσα.le) hh
  · rw [← hLh, ← Finset.add_sum_erase _ _ hh]
    have hpos : 0 < ∑ i ∈ s.erase h, L i / (σ * α) := by
      apply lt_of_lt_of_le (div_pos hLj hσα)
      exact Finset.single_le_sum (f := fun i => L i / (σ * α))
        (fun i hi => div_nonneg (hL i (Finset.mem_of_mem_erase hi)) hσα.le)
        (Finset.mem_erase.mpr ⟨hjh, hj⟩)
    linarith

/-- Homothetic preferences over positive bundles of `n` goods: the ranking of two bundles is
unchanged by scaling both by `t > 0` (p. 144). -/
def cesIsHomothetic {n : ℕ} (U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ t : ℝ, 0 < t →
    (U x ≤ U y ↔ U (t • x) ≤ U (t • y))

/-- Feenstra, p. 144: the CES utility `Σᵢ cᵢ^ρ` (5.10) is homothetic. -/
theorem ces_homothetic {n : ℕ} (ρ : ℝ) :
    cesIsHomothetic (fun x : Fin n → ℝ => ∑ i, x i ^ ρ) := by
  intro x y hx hy t ht
  have hsc : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → ∑ i, (t • z) i ^ ρ = t ^ ρ * ∑ i, z i ^ ρ := by
    intro z hz
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_rpow ht.le (hz i).le
  simp only
  rw [hsc x hx, hsc y hy]
  exact (mul_le_mul_iff_right₀ (rpow_pos_of_pos ht ρ)).symm

/-- Feenstra, p. 144 (correction): the additively separable utility `Σᵢ log cᵢ`, with `log`
increasing and strictly concave, is homothetic. -/
theorem ces_log_homothetic {n : ℕ} :
    StrictMonoOn log (Ioi 0) ∧ StrictConcaveOn ℝ (Ioi 0) log ∧
      cesIsHomothetic (fun x : Fin n → ℝ => ∑ i, log (x i)) := by
  refine ⟨strictMonoOn_log, strictConcaveOn_log_Ioi, ?_⟩
  intro x y hx hy t ht
  have hsc : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      ∑ i, log ((t • z) i) = n * log t + ∑ i, log (z i) := by
    intro z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => log_mul ht.ne' (hz i).ne', Finset.sum_add_distrib]
    simp
  simp only
  rw [hsc x hx, hsc y hy]
  constructor <;> intro h <;> linarith

/-- `log` is not of the form `a c^ρ + b` on `c > 0` (evaluate at `1`, `e`, `e²`). -/
theorem ces_log_not_power : ¬ ∃ a ρ b : ℝ, ∀ c : ℝ, 0 < c → log c = a * c ^ ρ + b := by
  rintro ⟨a, ρ, b, h⟩
  have h1 := h 1 one_pos
  have h2 := h (exp 1) (exp_pos 1)
  have h3 := h (exp 2) (exp_pos 2)
  rw [log_one, one_rpow] at h1
  rw [log_exp, exp_one_rpow] at h2
  rw [log_exp, rpow_def_of_pos (exp_pos 2), log_exp,
    show 2 * ρ = ρ + ρ by ring, exp_add] at h3
  set u := exp ρ
  have hb : b = -a := by linarith
  rw [hb] at h2 h3
  have hu : u = 1 := by nlinarith
  rw [hu] at h2
  linarith

/-- Feenstra, p. 144, printed claim false: "homotheticity will not hold for any other choice of
`v`" than the CES power. The claim, read as "every increasing strictly concave `v` for which
`Σᵢ v(cᵢ)` is homothetic has the form `a c^ρ + b`", fails for `v = log` (two goods). -/
theorem ces_homotheticOnly_printed_false :
    ¬ (∀ v : ℝ → ℝ, StrictMonoOn v (Ioi 0) → StrictConcaveOn ℝ (Ioi 0) v →
      cesIsHomothetic (fun x : Fin 2 → ℝ => ∑ i, v (x i)) →
        ∃ a ρ b : ℝ, ∀ c : ℝ, 0 < c → v c = a * c ^ ρ + b) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := ces_log_homothetic (n := 2)
  exact ces_log_not_power (h log h1 h2 h3)

end Feenstra.GravityIncreasingReturns
