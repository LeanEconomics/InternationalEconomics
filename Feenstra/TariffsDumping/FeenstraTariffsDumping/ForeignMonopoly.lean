/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.LargeCountry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tariffs against a foreign monopolist (Feenstra, Ch. 7, pp. 221–224)

A foreign monopolist sells `x` in the home market with inverse demand `p(x)` (derivatives `dP`,
`d2P`) and costs `C*(x)` (derivatives `dCs`, `d2Cs`). Comparative statics are exact derivatives
along a differentiable path `x(t)` of solutions of the first-order condition (an implicit-function
argument in one variable, with the second-order condition as hypothesis).

Specific tariff:
* `foreignMonopolyProfit` (7.13); `equation_7_14` (first-order condition), `equation_7_14_second`
  (`π*'' = 2p' + xp'' - C*''`).
* `equation_7_15`: `dx/dt = 1/π*'' < 0`; `equation_7_16`: `dp/dt = p'/π*'' > 0`;
  `equation_7_17`: `dp/dt < 1 ⇔ p' > π*''`, and `dp*/dt < 0 ⇔ dp/dt < 1`;
  `equation_7_17_prime`: with `C*'' = 0`, `⇔ p' + xp'' < 0`; `foreignMonopoly_concave_demand`
  (linear or concave demand satisfies (7.17′)).
* `foreignMonopoly_constElasticity_hasDerivAt`, `foreignMonopoly_constElasticity`: with constant
  elasticity `η = 1/k > 1`, `p(x) = A x^(-k)`, marginal revenue `(1 - k) p` is flatter than demand,
  (7.17′) fails and the pass-through is `1/(1 - k) > 1`, so `dp*/dt > 0` (an import subsidy is
  optimal).
* `foreignMonopolyWelfare`, `foreignMonopoly_welfare_deriv`: `dW/dt = t dx/dt - x dp*/dt`;
  `figure_7_3_areas`; `branderSpencer_a`: Brander–Spencer theorem (a), p. 223, with the instance
  `branderSpencer_a_example`.

Ad valorem tariff:
* `foreignMonopolyAdValoremProfit` (7.18), `equation_7_18`; `foreignMonopolyElasticity`
  `η = -p/(x p')`; `equation_7_19`, `equation_7_19_prime`; `equation_7_19_printed_false`: with the
  elasticity as printed, `η = p/(x p')`, (7.19) is false (sign misprint).
* `foreignMonopoly_adValorem_dx`: `dx/dτ < 0`, `dp/dτ > 0`; `equation_7_20`:
  `dp*/dτ = -η' C*' (dx/dτ)/(η - 1)²` and `dp*/dτ < 0 ⇔ η' < 0`.
* `adValoremWelfare`, `adValoremWelfare_deriv`, `branderSpencer_b`: Brander–Spencer theorem (b),
  p. 223, with the instance `branderSpencer_b_example`.

* `problem_7_2`, `problem_7_2_welfare_max`: linear demand `p = a - bx`, constant marginal cost
  `c`: pass-through `1/2`, and the optimal specific tariff (7.12) is `(a - c)/3`, a global
  maximum of welfare.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, foreign profits (7.13), p. 221: `π*(x) = x[p(x) - t] - C*(x)`. -/
def foreignMonopolyProfit (P Cs : ℝ → ℝ) (t x : ℝ) : ℝ := x * (P x - t) - Cs x

/-- Feenstra, (7.14), p. 221: `π*'(x) = p(x) + x p'(x) - [C*'(x) + t]`. -/
theorem equation_7_14 {P Cs : ℝ → ℝ} {t x p' c' : ℝ} (hP : HasDerivAt P p' x)
    (hC : HasDerivAt Cs c' x) :
    HasDerivAt (foreignMonopolyProfit P Cs t) (P x + x * p' - (c' + t)) x := by
  have h := ((hasDerivAt_id' x).fun_mul (hP.sub_const t)).fun_sub hC
  unfold foreignMonopolyProfit
  convert h using 1
  ring

/-- Feenstra, second-order condition below (7.15), p. 221: the derivative of the first-order
condition (7.14) in `x` is `π*''(x) = 2p'(x) + x p''(x) - C*''(x)`. -/
theorem equation_7_14_second {P dP dCs : ℝ → ℝ} {t x p'' c'' : ℝ} (hP : HasDerivAt P (dP x) x)
    (hdP : HasDerivAt dP p'' x) (hdC : HasDerivAt dCs c'' x) :
    HasDerivAt (fun x => P x + x * dP x - (dCs x + t)) (2 * dP x + x * p'' - c'') x := by
  have h := (hP.fun_add ((hasDerivAt_id' x).fun_mul hdP)).fun_sub (hdC.add_const t)
  convert h using 1
  ring

/-- Feenstra, (7.15), p. 221: along a differentiable path `x(t)` of solutions of (7.14), with the
second-order condition `π*'' < 0`, `dx/dt = 1/π*'' < 0`. -/
theorem equation_7_15 {P dP dCs xp : ℝ → ℝ} {t₀ x' p'' c'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s) = 0)
    (hx : HasDerivAt xp x' t₀) (hP : HasDerivAt P (dP (xp t₀)) (xp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀)) (hdC : HasDerivAt dCs c'' (xp t₀))
    (hsoc : 2 * dP (xp t₀) + xp t₀ * p'' - c'' < 0) :
    x' = 1 / (2 * dP (xp t₀) + xp t₀ * p'' - c'') ∧ x' < 0 := by
  set π2 := 2 * dP (xp t₀) + xp t₀ * p'' - c''
  have hF := equation_7_14_second (t := 0) hP hdP hdC
  have hG : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s))
      (π2 * x' - 1) t₀ := by
    have := (hF.comp t₀ hx).fun_sub (hasDerivAt_id' t₀)
    convert this using 1
    · funext s
      simp only [Function.comp_apply]
      ring
  have hz : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfoc
  have h := hG.unique hz
  have hx' : x' = 1 / π2 := by
    rw [eq_div_iff hsoc.ne]
    linarith
  refine ⟨hx', ?_⟩
  rw [hx']
  exact one_div_neg.2 hsoc

/-- Feenstra, (7.16), p. 221: the import price `p(x(t))` rises with the tariff,
`dp/dt = p'(x)/π*''(x) > 0`. -/
theorem equation_7_16 {P dP dCs xp : ℝ → ℝ} {t₀ x' p'' c'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, P (xp s) + xp s * dP (xp s) - (dCs (xp s) + s) = 0)
    (hx : HasDerivAt xp x' t₀) (hP : HasDerivAt P (dP (xp t₀)) (xp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀)) (hdC : HasDerivAt dCs c'' (xp t₀))
    (hsoc : 2 * dP (xp t₀) + xp t₀ * p'' - c'' < 0) (hslope : dP (xp t₀) < 0) :
    HasDerivAt (fun s => P (xp s)) (dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * p'' - c'')) t₀ ∧
      0 < dP (xp t₀) / (2 * dP (xp t₀) + xp t₀ * p'' - c'') := by
  obtain ⟨hx', -⟩ := equation_7_15 hfoc hx hP hdP hdC hsoc
  refine ⟨?_, div_pos_of_neg_of_neg hslope hsoc⟩
  have := hP.comp t₀ hx
  rw [hx', mul_one_div] at this
  exact this

/-- Feenstra, (7.17), p. 221: with `π*'' < 0`, the pass-through `p'/π*''` is below one if and only
if `p' > π*''`; and since `p* = p - t`, `dp*/dt < 0` if and only if `dp/dt < 1`. -/
theorem equation_7_17 {p' π2 : ℝ} (hsoc : π2 < 0) :
    (p' / π2 < 1 ↔ π2 < p') ∧ (p' / π2 - 1 < 0 ↔ p' / π2 < 1) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  rw [div_lt_one_of_neg hsoc]

/-- Feenstra, (7.17′), p. 222: with constant marginal cost (`C*'' = 0`), `p' > π*'' = 2p' + xp''`
if and only if `p' + x p'' < 0`: marginal revenue is steeper than demand. -/
theorem equation_7_17_prime (p' p'' x : ℝ) : 2 * p' + x * p'' - 0 < p' ↔ p' + x * p'' < 0 := by
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 222: (7.17′) holds for linear or concave demand curves. -/
theorem foreignMonopoly_concave_demand {p' p'' x : ℝ} (hp : p' < 0) (hpp : p'' ≤ 0)
    (hx : 0 ≤ x) : p' + x * p'' < 0 := by
  nlinarith

/-- Derivatives of the constant-elasticity inverse demand `p(x) = A x^(-k)` (elasticity
`η = 1/k`) at `x > 0`. -/
theorem foreignMonopoly_constElasticity_hasDerivAt (A k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => A * x ^ (-k)) (-k * A * x ^ (-k - 1)) x ∧
      HasDerivAt (fun x => -k * A * x ^ (-k - 1)) (k * (k + 1) * A * x ^ (-k - 2)) x := by
  constructor
  · have := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hx.ne')).const_mul A
    convert this using 1
    ring
  · have := (Real.hasDerivAt_rpow_const (p := -k - 1) (Or.inl hx.ne')).const_mul (-k * A)
    rw [show -k - 1 - 1 = -k - 2 by ring] at this
    convert this using 1
    ring

/-- Feenstra, pp. 222–223: with constant elasticity `η = 1/k > 1` (`p = A x^(-k)`, `0 < k < 1`),
marginal revenue is `(1 - k) p`, so `-mr' = -(1 - k) p' < -p'`: marginal revenue is flatter than
demand; (7.17′) fails (`p' + x p'' > 0`) although the second-order condition holds, and the
pass-through is `1/(1 - k) > 1`, so the foreign price rises with the tariff. -/
theorem foreignMonopoly_constElasticity {A k x : ℝ} (hA : 0 < A) (hk0 : 0 < k) (hk1 : k < 1)
    (hx : 0 < x) :
    A * x ^ (-k) + x * (-k * A * x ^ (-k - 1)) = (1 - k) * (A * x ^ (-k)) ∧
      -((1 - k) * (-k * A * x ^ (-k - 1))) < -(-k * A * x ^ (-k - 1)) ∧
      0 < -k * A * x ^ (-k - 1) + x * (k * (k + 1) * A * x ^ (-k - 2)) ∧
      2 * (-k * A * x ^ (-k - 1)) + x * (k * (k + 1) * A * x ^ (-k - 2)) < 0 ∧
      (-k * A * x ^ (-k - 1)) / (2 * (-k * A * x ^ (-k - 1)) +
        x * (k * (k + 1) * A * x ^ (-k - 2))) = 1 / (1 - k) ∧ 1 < 1 / (1 - k) := by
  have e1 : x * x ^ (-k - 1) = x ^ (-k) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    ring_nf
  have e2 : x * x ^ (-k - 2) = x ^ (-k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']
    ring_nf
  have hpos : 0 < x ^ (-k - 1) := Real.rpow_pos_of_pos hx _
  have h2 : x * (k * (k + 1) * A * x ^ (-k - 2)) = k * (k + 1) * A * x ^ (-k - 1) := by
    rw [← e2]
    ring
  have hden : 2 * (-k * A * x ^ (-k - 1)) + x * (k * (k + 1) * A * x ^ (-k - 2)) =
      k * (k - 1) * A * x ^ (-k - 1) := by
    rw [h2]
    ring
  have hkA : 0 < k * A * x ^ (-k - 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : x * (-k * A * x ^ (-k - 1)) = -k * A * (x * x ^ (-k - 1)) := by ring
    rw [this, e1]
    ring
  · nlinarith
  · rw [h2]
    nlinarith
  · rw [hden]
    have : 0 < 1 - k := by linarith
    nlinarith
  · rw [hden]
    have hk1' : 1 - k ≠ 0 := by linarith
    have hne : k * (k - 1) * A * x ^ (-k - 1) ≠ 0 := by
      have : k * (k - 1) * A * x ^ (-k - 1) = (k - 1) * (k * A * x ^ (-k - 1)) := by ring
      rw [this]
      exact mul_ne_zero (by linarith) hkA.ne'
    rw [div_eq_div_iff hne hk1']
    ring
  · rw [lt_one_div (by norm_num) (by linarith)]
    linarith

/-- Feenstra, welfare (7.2), p. 214, under foreign monopoly: imports `x(t)`, import price
`p(x(t))`, no domestic industry. -/
def foreignMonopolyWelfare (V P xp : ℝ → ℝ) (L t : ℝ) : ℝ :=
  tariffWelfare V (fun _ => 0) (fun s => P (xp s)) xp (fun _ => 0) L t

/-- Feenstra, (7.3) and (7.8), pp. 215–218, under foreign monopoly: with `V'(p) = -x` (home
consumption equals imports), `dW/dt = t dx/dt - x dp*/dt`, where `dp*/dt = dp/dt - 1`. -/
theorem foreignMonopoly_welfare_deriv {V P xp : ℝ → ℝ} {L t x' p' : ℝ}
    (hV : HasDerivAt V (-xp t) (P (xp t))) (hx : HasDerivAt xp x' t)
    (hP : HasDerivAt P p' (xp t)) :
    HasDerivAt (foreignMonopolyWelfare V P xp L) (t * x' - xp t * (p' * x' - 1)) t := by
  have hV' : HasDerivAt V (-(xp t + (fun _ => (0 : ℝ)) t)) ((fun s => P (xp s)) t) := by
    simpa using hV
  have h := equation_7_3 (L := L) (C := fun _ => 0) hV' (hP.comp t hx) hx (hasDerivAt_const t 0)
    (hasDerivAt_const _ 0)
  unfold foreignMonopolyWelfare
  convert h using 1
  · exact rfl
  · ring

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223: against a foreign monopolist with
constant marginal cost `c`, if marginal revenue is steeper than demand (`p' + x p'' < 0`, (7.17′))
then a specific tariff improves the terms of trade (`dp*/dt < 0`) and a small tariff raises home
welfare. -/
theorem branderSpencer_a {V P dP xp : ℝ → ℝ} {L c x' p'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 0, P (xp s) + xp s * dP (xp s) - (c + s) = 0)
    (hx : HasDerivAt xp x' 0) (hP : HasDerivAt P (dP (xp 0)) (xp 0))
    (hdP : HasDerivAt dP p'' (xp 0)) (hslope : dP (xp 0) < 0)
    (hmr : dP (xp 0) + xp 0 * p'' < 0) (hx0 : 0 < xp 0)
    (hV : HasDerivAt V (-xp 0) (P (xp 0))) :
    dP (xp 0) * x' - 1 < 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
        foreignMonopolyWelfare V P xp L 0 < foreignMonopolyWelfare V P xp L t := by
  have hsoc : 2 * dP (xp 0) + xp 0 * p'' - 0 < 0 := by linarith
  obtain ⟨hx', -⟩ := equation_7_15 (dCs := fun _ => c) hfoc hx hP hdP (hasDerivAt_const _ c) hsoc
  have hpt : dP (xp 0) * x' < 1 := by
    rw [hx', ← div_eq_mul_one_div]
    exact (equation_7_17 hsoc).1.2 (by linarith)
  have hq : dP (xp 0) * x' - 1 < 0 := by linarith
  refine ⟨hq, tariff_small_gain_of_deriv_pos (foreignMonopoly_welfare_deriv (L := L) hV hx hP) ?_⟩
  simp only [zero_mul, zero_sub]
  nlinarith

/-- Feenstra, Theorem (Brander and Spencer 1984) (a), p. 223, an instance: inverse demand
`p(x) = 10 - x` (consumer surplus `V(p) = (10 - p)²/2`), marginal cost `2`, sales
`x(t) = (8 - t)/2`; every hypothesis of `branderSpencer_a` holds. -/
theorem branderSpencer_a_example (L : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - x) (fun t => (8 - t) / 2)
          L 0 <
        foreignMonopolyWelfare (fun p => (10 - p) ^ 2 / 2) (fun x => 10 - x)
          (fun t => (8 - t) / 2) L t := by
  have hP : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 10 - x) (-1) x := fun x => by
    simpa using (hasDerivAt_id' x).const_sub 10
  have hx : HasDerivAt (fun t : ℝ => (8 - t) / 2) (-1 / 2) 0 := by
    simpa [neg_div] using ((hasDerivAt_id' (0 : ℝ)).const_sub 8).div_const 2
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-((8 - 0) / 2)) (10 - (8 - 0) / 2) := by
    have := (((hasDerivAt_id' (10 - (8 - 0) / 2 : ℝ)).const_sub 10).pow 2).div_const 2
    convert this using 1
    norm_num
  exact (branderSpencer_a (dP := fun _ => -1) (c := 2) (p'' := 0)
    (Eventually.of_forall fun s => by ring) hx (hP _) (hasDerivAt_const _ _) (by norm_num)
    (by norm_num) (by norm_num) hV).2

/-- Feenstra, Figure 7.3, p. 222: the consumer surplus loss `-(c + d)` and the tariff revenue
`c + e` sum to `e - d`. -/
theorem figure_7_3_areas (c d e : ℝ) : -(c + d) + (c + e) = e - d := by
  ring

/-- Feenstra, foreign profits under an ad valorem tariff (7.18), p. 223:
`π*(x) = x p(x)/(1 + τ) - C*(x)`. -/
noncomputable def foreignMonopolyAdValoremProfit (P Cs : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  x * P x / (1 + τ) - Cs x

/-- Feenstra, first-order condition for (7.18), p. 223: `π*' = (p + x p')/(1 + τ) - C*'`. -/
theorem equation_7_18 {P Cs : ℝ → ℝ} {τ x p' c' : ℝ} (hP : HasDerivAt P p' x)
    (hC : HasDerivAt Cs c' x) :
    HasDerivAt (foreignMonopolyAdValoremProfit P Cs τ) ((P x + x * p') / (1 + τ) - c') x := by
  have h := (((hasDerivAt_id' x).fun_mul hP).div_const (1 + τ)).fun_sub hC
  unfold foreignMonopolyAdValoremProfit
  convert h using 1
  ring

/-- Feenstra, the elasticity of demand used in (7.19), p. 223, with the sign that makes (7.19)
true: `η(x) = -(dx/dp)(p/x) = -p/(x p'(x))`. -/
noncomputable def foreignMonopolyElasticity (p x p' : ℝ) : ℝ := -p / (x * p')

/-- Feenstra, (7.19), p. 223: with `η = -p/(x p')`, marginal revenue is `p + x p' = p(1 - 1/η)`,
so the first-order condition `p + x p' = (1 + τ) C*'` reads `p(1 - 1/η) = (1 + τ) C*'`. -/
theorem equation_7_19 {p x p' τ c : ℝ} (hp : p ≠ 0) :
    p * (1 - 1 / foreignMonopolyElasticity p x p') = p + x * p' ∧
      (p + x * p' = (1 + τ) * c ↔
        p * (1 - 1 / foreignMonopolyElasticity p x p') = (1 + τ) * c) := by
  have h : p * (1 - 1 / foreignMonopolyElasticity p x p') = p + x * p' := by
    unfold foreignMonopolyElasticity
    rw [one_div_div]
    field_simp
    ring
  exact ⟨h, by rw [h]⟩

/-- Feenstra, p. 223, misprint: with the elasticity as printed, `η = (dx/dp)(p/x) = p/(x p')`
(without the minus sign), (7.19) `p(1 - 1/η) = p + x p'` is false: at `p = x = 1`, `p' = -1` the
left side is `2` and the right side `0`. -/
theorem equation_7_19_printed_false :
    ¬ ∀ p x p' : ℝ, p ≠ 0 → x * p' ≠ 0 → p * (1 - 1 / (p / (x * p'))) = p + x * p' := by
  intro h
  have := h 1 1 (-1) one_ne_zero (by norm_num)
  norm_num at this

/-- Feenstra, (7.19′), p. 223: from (7.19), the price received by the exporter is
`p* = p/(1 + τ) = [η/(η - 1)] C*'`. -/
theorem equation_7_19_prime {p τ c η : ℝ} (hτ : 1 + τ ≠ 0) (hη0 : η ≠ 0) (hη1 : η - 1 ≠ 0)
    (hfoc : p * (1 - 1 / η) = (1 + τ) * c) : p / (1 + τ) = η / (η - 1) * c := by
  have h1 : p * (η - 1) = (1 + τ) * c * η := by
    rw [← hfoc]
    field_simp
  field_simp
  linarith

/-- Feenstra, p. 223 (above (7.19′)): under an ad valorem tariff with constant marginal cost
`c > 0` and downward-sloping marginal revenue `2p' + x p'' < 0` (the second-order condition),
along a differentiable path of solutions of `p + x p' = (1 + τ) c`,
`dx/dτ = c/(2p' + xp'') < 0`, and `dp/dτ = p' dx/dτ > 0` when `p' < 0`. -/
theorem foreignMonopoly_adValorem_dx {P dP xp : ℝ → ℝ} {τ₀ x' p'' c : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 τ₀, P (xp s) + xp s * dP (xp s) - (1 + s) * c = 0)
    (hx : HasDerivAt xp x' τ₀) (hP : HasDerivAt P (dP (xp τ₀)) (xp τ₀))
    (hdP : HasDerivAt dP p'' (xp τ₀)) (hmr : 2 * dP (xp τ₀) + xp τ₀ * p'' < 0) (hc : 0 < c)
    (hslope : dP (xp τ₀) < 0) :
    x' = c / (2 * dP (xp τ₀) + xp τ₀ * p'') ∧ x' < 0 ∧ 0 < dP (xp τ₀) * x' := by
  have hF := equation_7_14_second (t := 0) (dCs := fun _ => 0) hP hdP (hasDerivAt_const _ 0)
  have hG : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (1 + s) * c)
      ((2 * dP (xp τ₀) + xp τ₀ * p'' - 0) * x' - c) τ₀ := by
    have := (hF.comp τ₀ hx).fun_sub (((hasDerivAt_id' τ₀).const_add 1).mul_const c)
    convert this using 1
    · funext s
      simp only [Function.comp_apply]
      ring
    · ring
  have hz : HasDerivAt (fun s => P (xp s) + xp s * dP (xp s) - (1 + s) * c) 0 τ₀ :=
    (hasDerivAt_const τ₀ (0 : ℝ)).congr_of_eventuallyEq hfoc
  have h := hG.unique hz
  have hx' : x' = c / (2 * dP (xp τ₀) + xp τ₀ * p'') := by
    rw [eq_div_iff hmr.ne]
    linear_combination h
  have hneg : x' < 0 := by rw [hx']; exact div_neg_of_pos_of_neg hc hmr
  exact ⟨hx', hneg, mul_pos_of_neg_of_neg hslope hneg⟩

/-- Feenstra, (7.20), p. 223: with constant marginal cost `c`, if `p*(τ) = c η/(η - 1)` along the
path `x(τ)` ((7.19′)), then `dp*/dτ = [η'/(η - 1) - η η'/(η - 1)²] c dx/dτ
= -η' c (dx/dτ)/(η - 1)²`. -/
theorem equation_7_20 {pstar η xp : ℝ → ℝ} {τ₀ x' η' c : ℝ}
    (hps : ∀ᶠ s in 𝓝 τ₀, pstar s = c * (η (xp s) / (η (xp s) - 1)))
    (hx : HasDerivAt xp x' τ₀) (hη : HasDerivAt η η' (xp τ₀)) (hη1 : η (xp τ₀) - 1 ≠ 0) :
    HasDerivAt pstar (-(η' * x') * c / (η (xp τ₀) - 1) ^ 2) τ₀ ∧
      (η' / (η (xp τ₀) - 1) - η (xp τ₀) * η' / (η (xp τ₀) - 1) ^ 2) * x' * c =
        -(η' * x') * c / (η (xp τ₀) - 1) ^ 2 := by
  have hcomp := hη.comp τ₀ hx
  have hq := ((hcomp.fun_div (hcomp.sub_const 1) hη1).const_mul c)
  simp only [Function.comp_apply] at hq
  constructor
  · refine HasDerivAt.congr_of_eventuallyEq ?_ hps
    convert hq using 1
    field_simp
    ring
  · field_simp
    ring

/-- Feenstra, p. 223 (below (7.20)): since `dx/dτ < 0` and `c > 0`, the ad valorem tariff lowers
the foreign price, `dp*/dτ < 0`, if and only if `η'(x) < 0`. -/
theorem equation_7_20_sign {η1 x' η' c : ℝ} (hx : x' < 0) (hc : 0 < c) (hη1 : η1 - 1 ≠ 0) :
    -(η' * x') * c / (η1 - 1) ^ 2 < 0 ↔ η' < 0 := by
  have hsq : 0 < (η1 - 1) ^ 2 := by positivity
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · linarith
    · by_contra hcon
      have h3 : η' * x' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hx.le
      nlinarith
  · intro h
    right
    have : 0 < η' * x' := mul_pos_of_neg_of_neg h hx
    exact ⟨by nlinarith, hsq⟩

/-- Feenstra, welfare (7.2), p. 214, under an ad valorem tariff on a foreign monopolist: the import
price is `p = (1 + τ) p*(τ)` and tariff revenue is `τ p* x`. -/
def adValoremWelfare (V pstar xp : ℝ → ℝ) (L τ : ℝ) : ℝ :=
  V ((1 + τ) * pstar τ) + (L + τ * pstar τ * xp τ)

/-- Feenstra, p. 223: with `V'(p) = -x`, at free trade `dW/dτ = -x dp*/dτ`. -/
theorem adValoremWelfare_deriv {V pstar xp : ℝ → ℝ} {L q x' : ℝ}
    (hV : HasDerivAt V (-xp 0) ((1 + 0) * pstar 0)) (hps : HasDerivAt pstar q 0)
    (hx : HasDerivAt xp x' 0) :
    HasDerivAt (adValoremWelfare V pstar xp L) (-xp 0 * q) 0 := by
  have hp : HasDerivAt (fun τ => (1 + τ) * pstar τ) (1 * pstar 0 + (1 + 0) * q) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_mul hps
  have h := (hV.comp (h := fun τ => (1 + τ) * pstar τ) 0 hp).fun_add
    ((hasDerivAt_const (0 : ℝ) L).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_mul hps).fun_mul hx))
  unfold adValoremWelfare
  convert h using 1
  · funext τ
    simp only [Function.comp_apply]
  · ring

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223: against a foreign monopolist with
constant marginal cost `c > 0`, if the elasticity of demand rises as imports fall (`η'(x) < 0`),
then a small ad valorem tariff lowers the foreign price (`dp*/dτ < 0`) and raises home welfare.
The path `x(τ)` solves the first-order condition (7.19) with downward-sloping marginal revenue,
and `p*(τ) = c η/(η - 1)` is (7.19′). -/
theorem branderSpencer_b {V P dP xp pstar η : ℝ → ℝ} {L c x' p'' η' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 0, P (xp s) + xp s * dP (xp s) - (1 + s) * c = 0)
    (hx : HasDerivAt xp x' 0) (hP : HasDerivAt P (dP (xp 0)) (xp 0))
    (hdP : HasDerivAt dP p'' (xp 0)) (hmr : 2 * dP (xp 0) + xp 0 * p'' < 0) (hc : 0 < c)
    (hslope : dP (xp 0) < 0)
    (hps : ∀ᶠ s in 𝓝 0, pstar s = c * (η (xp s) / (η (xp s) - 1)))
    (hη : HasDerivAt η η' (xp 0)) (hη1 : η (xp 0) - 1 ≠ 0) (hηd : η' < 0) (hx0 : 0 < xp 0)
    (hV : HasDerivAt V (-xp 0) ((1 + 0) * pstar 0)) :
    -(η' * x') * c / (η (xp 0) - 1) ^ 2 < 0 ∧
      ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
        adValoremWelfare V pstar xp L 0 < adValoremWelfare V pstar xp L τ := by
  obtain ⟨-, hxneg, -⟩ := foreignMonopoly_adValorem_dx hfoc hx hP hdP hmr hc hslope
  have hq := (equation_7_20_sign hxneg hc hη1).2 hηd
  refine ⟨hq, tariff_small_gain_of_deriv_pos
    (adValoremWelfare_deriv (L := L) hV (equation_7_20 hps hx hη hη1).1 hx) ?_⟩
  nlinarith

/-- Feenstra, Theorem (Brander and Spencer 1984) (b), p. 223, an instance: inverse demand
`p(x) = 10 - x` (elasticity `η(x) = (10 - x)/x`, decreasing), consumer surplus
`V(p) = (10 - p)²/2`, marginal cost `2`, sales `x(τ) = 4 - τ` solving `p + xp' = (1 + τ) 2`, and
`p*(τ) = 2η/(η - 1)`; every hypothesis of `branderSpencer_b` holds. -/
theorem branderSpencer_b_example (L : ℝ) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
      adValoremWelfare (fun p => (10 - p) ^ 2 / 2)
          (fun s => 2 * ((10 - (4 - s)) / (4 - s) / ((10 - (4 - s)) / (4 - s) - 1)))
          (fun s => 4 - s) L 0 <
        adValoremWelfare (fun p => (10 - p) ^ 2 / 2)
          (fun s => 2 * ((10 - (4 - s)) / (4 - s) / ((10 - (4 - s)) / (4 - s) - 1)))
          (fun s => 4 - s) L τ := by
  have hP : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 10 - x) (-1) x := fun x => by
    simpa using (hasDerivAt_id' x).const_sub 10
  have hx : HasDerivAt (fun s : ℝ => 4 - s) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 4
  have hη : HasDerivAt (fun x : ℝ => (10 - x) / x) (-5 / 8) (4 - 0) := by
    have := ((hasDerivAt_id' (4 - 0 : ℝ)).const_sub 10).fun_div (hasDerivAt_id' (4 - 0 : ℝ))
      (by norm_num)
    convert this using 1
    norm_num
  have hpt : (1 + 0) * (2 * ((10 - (4 - 0)) / (4 - 0) / ((10 - (4 - 0)) / (4 - 0) - 1)) : ℝ) =
      10 - 4 := by norm_num
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2) (-(4 - 0))
      ((1 + 0) * (2 * ((10 - (4 - 0)) / (4 - 0) / ((10 - (4 - 0)) / (4 - 0) - 1)))) := by
    rw [hpt]
    have := (((hasDerivAt_id' (10 - 4 : ℝ)).const_sub 10).pow 2).div_const 2
    convert this using 1
    norm_num
  exact (branderSpencer_b (dP := fun _ => -1) (c := 2) (p'' := 0)
    (η := fun x => (10 - x) / x) (Eventually.of_forall fun s => by ring) hx (hP _)
    (hasDerivAt_const _ _) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => rfl) hη (by norm_num) (by norm_num) (by norm_num) hV).2

/-- Feenstra, Problem 7.2, p. 251: a foreign monopolist facing linear inverse demand
`p(x) = a - bx` with constant marginal cost `c`. Sales `x(t) = (a - c - t)/(2b)` solve the
first-order condition (7.14); the pass-through (7.16) is `dp/dt = (-b)/(2(-b)) = 1/2`
(`dp*/dt = -1/2`); and the optimal-tariff condition from (7.8)/(7.12),
`t (dm/dp)(dp/dt) = m dp*/dt` with `dm/dp = -1/b`, holds if and only if `t = (a - c)/3`. -/
theorem problem_7_2 {a b c : ℝ} (hb : 0 < b) (t : ℝ) :
    (a - b * ((a - c - t) / (2 * b))) + (a - c - t) / (2 * b) * (-b) - (c + t) = 0 ∧
      (-b) / (2 * (-b) + (a - c - t) / (2 * b) * 0 - 0) = 1 / 2 ∧
      (t * (-1 / b) * (1 / 2) - (a - c - t) / (2 * b) * (-1 / 2) = 0 ↔ t = (a - c) / 3) := by
  have hb' : b ≠ 0 := hb.ne'
  refine ⟨by field_simp; ring, by field_simp; ring, ?_⟩
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Feenstra, Problem 7.2, p. 251: home welfare (consumer surplus `b x²/2` plus tariff revenue
`t x`, with `x(t) = (a - c - t)/(2b)`) is maximised at `t* = (a - c)/3`. -/
theorem problem_7_2_welfare_max {a b c : ℝ} (hb : 0 < b) (t : ℝ) :
    b * ((a - c - t) / (2 * b)) ^ 2 / 2 + t * ((a - c - t) / (2 * b)) ≤
      b * ((a - c - (a - c) / 3) / (2 * b)) ^ 2 / 2 + (a - c) / 3 *
        ((a - c - (a - c) / 3) / (2 * b)) := by
  have hb' : b ≠ 0 := hb.ne'
  have key : b * ((a - c - (a - c) / 3) / (2 * b)) ^ 2 / 2 + (a - c) / 3 *
        ((a - c - (a - c) / 3) / (2 * b)) -
      (b * ((a - c - t) / (2 * b)) ^ 2 / 2 + t * ((a - c - t) / (2 * b))) =
      3 * (t - (a - c) / 3) ^ 2 / (8 * b) := by
    field_simp
    ring
  have : 0 ≤ 3 * (t - (a - c) / 3) ^ 2 / (8 * b) := by positivity
  linarith

end Feenstra.TariffsDumping
