/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.ForeignMonopoly

/-!
# Tariffs under Cournot duopoly (Feenstra, Ch. 7, pp. 224–228)

A foreign firm sells `x` and a home firm `y` in the home market, `z = x + y`, inverse demand
`p(z)` (derivatives `dP`, `d2P`), costs `C*(x)` and `C(y)`. Comparative statics are exact
derivatives along differentiable paths of solutions of the first-order conditions; the 2 × 2
system is solved by hand, with the second-order and stability conditions as hypotheses.

* `cournotForeignProfit`, `cournotHomeProfit` (7.21a,b); `equation_7_22a`, `equation_7_22b` (the
  first-order conditions); `cournotTariff_partials` (`π*ₓₓ`, `π*ₓᵧ`, `π_yy`, `π_yx`).
* `problem_7_3_foreign`, `problem_7_3_home`: reaction-curve slopes `r*' = -π*ₓᵧ/π*ₓₓ`,
  `r' = -π_yx/π_yy`, negative iff `p' + x p'' < 0`, resp. `p' + y p'' < 0`;
  `cournotTariff_stability_iff`: stability `π*ₓₓπ_yy - π*ₓᵧπ_yx > 0` ⇔ the home curve cuts the
  foreign curve from above.
* `cournotTariff_reaction_shift`: holding `y`, `dx/dt = 1/π*ₓₓ < 0`, from the foreign condition
  (7.22a) (the book cites (7.22b)).
* `cournotTariff_totalDiff`, `cournotTariff_comparativeStatics`: the totally differentiated
  system and `dx/dt = π_yy/Δ < 0`, `dy/dt = -π_yx/Δ`; `problem_7_4_a`: `dy/dt > 0` iff
  `p' + y p'' < 0`; `problem_7_4_a_constMC`: with constant marginal costs
  `dz/dt = 1/(3p' + zp'')` and `dy/dt = -(p' + yp'')(dz/dt)/p'`.
* `equation_7_23` (summed first-order conditions), `equation_7_24a`, `equation_7_24b`,
  `equation_7_25` (`dp/dt < 1 ⇔ 2p' + zp'' < 0`), `cournotTariff_constElasticity`.
* `cournotTariff_perceivedMR`, `cournotTariff_perceivedMR_weaker`: `p' + y p'' < 0` says the home
  firm's perceived marginal revenue `p + y p'` is steeper than demand (the book says "foreign
  firm"), and it follows from (7.17′) at `z`.
* `cournotWelfare`, `equation_7_3_prime`; `cournotTariff_small_tariff_gain`: with constant
  marginal costs, (7.25) and `p' + yp'' < 0`, a small tariff raises welfare (terms of trade and
  efficiency gains), with the linear-demand instance `cournotTariff_example`;
  `problem_7_4_b`: home profits rise, `dπ/dt = y p' dx/dt > 0`;
  `cournotTariff_lastTerm_sign_example`: the efficiency term can be negative while home profits
  rise.
* `freeEntryWelfare`, `equation_7_26`, `freeEntry_small_tariff_iff` (a small tariff raises welfare
  iff `dp/dt < m/d(p)`), `freeEntry_passThrough_lt_one_not_sufficient`.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, foreign profits (7.21a), p. 224: `π* = x[p(x + y) - t] - C*(x)`. -/
def cournotForeignProfit (P Cs : ℝ → ℝ) (t x y : ℝ) : ℝ := x * (P (x + y) - t) - Cs x

/-- Feenstra, home profits (7.21b), p. 224: `π = y p(x + y) - C(y)`. -/
def cournotHomeProfit (P C : ℝ → ℝ) (x y : ℝ) : ℝ := y * P (x + y) - C y

/-- Feenstra, (7.22a), p. 224: `π*ₓ = p(z) + x p'(z) - [C*'(x) + t]`. -/
theorem equation_7_22a {P Cs : ℝ → ℝ} {t x y p' c' : ℝ} (hP : HasDerivAt P p' (x + y))
    (hC : HasDerivAt Cs c' x) :
    HasDerivAt (fun x => cournotForeignProfit P Cs t x y) (P (x + y) + x * p' - (c' + t)) x := by
  have hPx : HasDerivAt (fun x => P (x + y)) p' x := by
    have := hP.comp x ((hasDerivAt_id' x).add_const y)
    rwa [mul_one] at this
  have h := ((hasDerivAt_id' x).fun_mul (hPx.sub_const t)).fun_sub hC
  unfold cournotForeignProfit
  convert h using 1
  ring

/-- Feenstra, (7.22b), p. 224: `π_y = p(z) + y p'(z) - C'(y)`. -/
theorem equation_7_22b {P C : ℝ → ℝ} {x y p' c' : ℝ} (hP : HasDerivAt P p' (x + y))
    (hC : HasDerivAt C c' y) :
    HasDerivAt (fun y => cournotHomeProfit P C x y) (P (x + y) + y * p' - c') y := by
  have hPy : HasDerivAt (fun y => P (x + y)) p' y := smallCountry_hasDerivAt_shift hP
  have h := ((hasDerivAt_id' y).fun_mul hPy).fun_sub hC
  unfold cournotHomeProfit
  convert h using 1
  ring

/-- Feenstra, second-order and cross partials below (7.22), p. 224: differentiating the
first-order conditions, `π*ₓₓ = 2p' + xp'' - C*''`, `π*ₓᵧ = p' + xp''`,
`π_yy = 2p' + yp'' - C''` and `π_yx = p' + yp''` (all at `z = x + y`). -/
theorem cournotTariff_partials {P dP dCs dC : ℝ → ℝ} {t x y p'' cs'' c'' : ℝ}
    (hP : HasDerivAt P (dP (x + y)) (x + y)) (hdP : HasDerivAt dP p'' (x + y))
    (hdCs : HasDerivAt dCs cs'' x) (hdC : HasDerivAt dC c'' y) :
    HasDerivAt (fun x => P (x + y) + x * dP (x + y) - (dCs x + t))
        (2 * dP (x + y) + x * p'' - cs'') x ∧
      HasDerivAt (fun y => P (x + y) + x * dP (x + y) - (dCs x + t)) (dP (x + y) + x * p'') y ∧
      HasDerivAt (fun y => P (x + y) + y * dP (x + y) - dC y)
        (2 * dP (x + y) + y * p'' - c'') y ∧
      HasDerivAt (fun x => P (x + y) + y * dP (x + y) - dC y) (dP (x + y) + y * p'') x := by
  have hPx : HasDerivAt (fun x => P (x + y)) (dP (x + y)) x := by
    have := hP.comp x ((hasDerivAt_id' x).add_const y)
    rwa [mul_one] at this
  have hdPx : HasDerivAt (fun x => dP (x + y)) p'' x := by
    have := hdP.comp x ((hasDerivAt_id' x).add_const y)
    rwa [mul_one] at this
  have hPy : HasDerivAt (fun y => P (x + y)) (dP (x + y)) y := smallCountry_hasDerivAt_shift hP
  have hdPy : HasDerivAt (fun y => dP (x + y)) p'' y := smallCountry_hasDerivAt_shift hdP
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hPx.fun_add ((hasDerivAt_id' x).fun_mul hdPx)).fun_sub (hdCs.add_const t)
    convert this using 1
    ring
  · have := (hPy.fun_add (hdPy.const_mul x)).sub_const (dCs x + t)
    convert this using 1
  · have := (hPy.fun_add ((hasDerivAt_id' y).fun_mul hdPy)).fun_sub hdC
    convert this using 1
    ring
  · have := (hPx.fun_add (hdPx.const_mul y)).sub_const (dC y)
    convert this using 1

/-- Feenstra, Problem 7.3, p. 251 (foreign reaction curve, Figure 7.4): along a differentiable
reaction curve `x = r*(y)` solving (7.22a), `r*' = -π*ₓᵧ/π*ₓₓ`; with `π*ₓₓ < 0` it slopes down iff
`p' + x p'' < 0`. -/
theorem problem_7_3_foreign {P dP dCs r : ℝ → ℝ} {t y₀ r' p'' cs'' : ℝ}
    (hfoc : ∀ᶠ y in 𝓝 y₀, P (r y + y) + r y * dP (r y + y) - (dCs (r y) + t) = 0)
    (hr : HasDerivAt r r' y₀) (hP : HasDerivAt P (dP (r y₀ + y₀)) (r y₀ + y₀))
    (hdP : HasDerivAt dP p'' (r y₀ + y₀)) (hdCs : HasDerivAt dCs cs'' (r y₀))
    (hsoc : 2 * dP (r y₀ + y₀) + r y₀ * p'' - cs'' < 0) :
    r' = -(dP (r y₀ + y₀) + r y₀ * p'') / (2 * dP (r y₀ + y₀) + r y₀ * p'' - cs'') ∧
      (r' < 0 ↔ dP (r y₀ + y₀) + r y₀ * p'' < 0) := by
  have hz : HasDerivAt (fun y => r y + y) (r' + 1) y₀ := hr.fun_add (hasDerivAt_id' y₀)
  have hG : HasDerivAt (fun y => P (r y + y) + r y * dP (r y + y) - (dCs (r y) + t))
      (dP (r y₀ + y₀) * (r' + 1) + (r' * dP (r y₀ + y₀) + r y₀ * (p'' * (r' + 1))) -
        (cs'' * r' + 0)) y₀ :=
    ((hP.comp (h := fun y => r y + y) y₀ hz).fun_add
      (hr.fun_mul (hdP.comp (h := fun y => r y + y) y₀ hz))).fun_sub
      ((hdCs.comp y₀ hr).add (hasDerivAt_const y₀ t))
  have h := hG.unique ((hasDerivAt_const y₀ (0 : ℝ)).congr_of_eventuallyEq hfoc)
  have hr' : r' = -(dP (r y₀ + y₀) + r y₀ * p'') / (2 * dP (r y₀ + y₀) + r y₀ * p'' - cs'') := by
    rw [eq_div_iff hsoc.ne]
    linear_combination h
  refine ⟨hr', ?_⟩
  rw [hr', div_neg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hsoc⟩

/-- Feenstra, Problem 7.3, p. 251 (home reaction curve, Figure 7.4): along a differentiable
reaction curve `y = r(x)` solving (7.22b), `r' = -π_yx/π_yy`; with `π_yy < 0` it slopes down iff
`p' + y p'' < 0`. -/
theorem problem_7_3_home {P dP dC r : ℝ → ℝ} {x₀ r' p'' c'' : ℝ}
    (hfoc : ∀ᶠ x in 𝓝 x₀, P (x + r x) + r x * dP (x + r x) - dC (r x) = 0)
    (hr : HasDerivAt r r' x₀) (hP : HasDerivAt P (dP (x₀ + r x₀)) (x₀ + r x₀))
    (hdP : HasDerivAt dP p'' (x₀ + r x₀)) (hdC : HasDerivAt dC c'' (r x₀))
    (hsoc : 2 * dP (x₀ + r x₀) + r x₀ * p'' - c'' < 0) :
    r' = -(dP (x₀ + r x₀) + r x₀ * p'') / (2 * dP (x₀ + r x₀) + r x₀ * p'' - c'') ∧
      (r' < 0 ↔ dP (x₀ + r x₀) + r x₀ * p'' < 0) := by
  have hz : HasDerivAt (fun x => x + r x) (1 + r') x₀ := (hasDerivAt_id' x₀).fun_add hr
  have hG : HasDerivAt (fun x => P (x + r x) + r x * dP (x + r x) - dC (r x))
      (dP (x₀ + r x₀) * (1 + r') + (r' * dP (x₀ + r x₀) + r x₀ * (p'' * (1 + r'))) -
        c'' * r') x₀ :=
    ((hP.comp (h := fun x => x + r x) x₀ hz).fun_add
      (hr.fun_mul (hdP.comp (h := fun x => x + r x) x₀ hz))).fun_sub (hdC.comp x₀ hr)
  have h := hG.unique ((hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq hfoc)
  have hr' : r' = -(dP (x₀ + r x₀) + r x₀ * p'') / (2 * dP (x₀ + r x₀) + r x₀ * p'' - c'') := by
    rw [eq_div_iff hsoc.ne]
    linear_combination h
  refine ⟨hr', ?_⟩
  rw [hr', div_neg_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hsoc⟩

/-- Feenstra, stability condition, pp. 224–225 (Figure 7.4): with the second-order conditions,
`π*ₓₓπ_yy - π*ₓᵧπ_yx > 0` if and only if the product of the reaction-curve slopes is below one;
when the home curve slopes down this says that, in the `(y, x)` plane, the home curve
(slope `1/r'`) is steeper than the foreign curve (slope `r*'`): it cuts it from above. -/
theorem cournotTariff_stability_iff {sxx sxy syy syx rs' rh' : ℝ} (hsxx : sxx < 0) (hsyy : syy < 0)
    (hrs : rs' = -sxy / sxx) (hrh : rh' = -syx / syy) (hneg : rh' < 0) :
    (0 < sxx * syy - sxy * syx ↔ rs' * rh' < 1) ∧ (rs' * rh' < 1 ↔ 1 / rh' < rs') := by
  have hpos : 0 < sxx * syy := mul_pos_of_neg_of_neg hsxx hsyy
  have hprod : rs' * rh' = (sxy * syx) / (sxx * syy) := by
    rw [hrs, hrh]
    field_simp
  constructor
  · rw [hprod, div_lt_one hpos]
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff_of_neg hneg]

/-- Feenstra, p. 225 (Figure 7.5): holding home sales `y` fixed, the tariff shifts the foreign
reaction curve down, `dx/dt = 1/π*ₓₓ < 0`. This comes from the foreign first-order condition
(7.22a); the book cites (7.22b). -/
theorem cournotTariff_reaction_shift {P dP dCs xp : ℝ → ℝ} {y t₀ x' p'' cs'' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, P (xp s + y) + xp s * dP (xp s + y) - (dCs (xp s) + s) = 0)
    (hx : HasDerivAt xp x' t₀) (hP : HasDerivAt P (dP (xp t₀ + y)) (xp t₀ + y))
    (hdP : HasDerivAt dP p'' (xp t₀ + y)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hsoc : 2 * dP (xp t₀ + y) + xp t₀ * p'' - cs'' < 0) :
    x' = 1 / (2 * dP (xp t₀ + y) + xp t₀ * p'' - cs'') ∧ x' < 0 := by
  have hP' : HasDerivAt (fun x => P (x + y)) (dP (xp t₀ + y)) (xp t₀) := by
    have := hP.comp (xp t₀) ((hasDerivAt_id' (xp t₀)).add_const y)
    rwa [mul_one] at this
  have hdP' : HasDerivAt (fun x => dP (x + y)) p'' (xp t₀) := by
    have := hdP.comp (xp t₀) ((hasDerivAt_id' (xp t₀)).add_const y)
    rwa [mul_one] at this
  exact equation_7_15 (P := fun x => P (x + y)) (dP := fun x => dP (x + y)) hfoc hx hP' hdP' hdCs
    hsoc

/-- Feenstra, p. 225: totally differentiating the first-order conditions (7.22a,b) along a
differentiable equilibrium path `(x(t), y(t))` gives
`π*ₓₓ dx/dt + π*ₓᵧ dy/dt - 1 = 0` and `π_yx dx/dt + π_yy dy/dt = 0`. -/
theorem cournotTariff_totalDiff {P dP dCs dC xp yp : ℝ → ℝ} {t₀ x' y' p'' cs'' c'' : ℝ}
    (hfa : ∀ᶠ s in 𝓝 t₀,
      P (xp s + yp s) + xp s * dP (xp s + yp s) - (dCs (xp s) + s) = 0)
    (hfb : ∀ᶠ s in 𝓝 t₀, P (xp s + yp s) + yp s * dP (xp s + yp s) - dC (yp s) = 0)
    (hx : HasDerivAt xp x' t₀) (hy : HasDerivAt yp y' t₀)
    (hP : HasDerivAt P (dP (xp t₀ + yp t₀)) (xp t₀ + yp t₀))
    (hdP : HasDerivAt dP p'' (xp t₀ + yp t₀)) (hdCs : HasDerivAt dCs cs'' (xp t₀))
    (hdC : HasDerivAt dC c'' (yp t₀)) :
    (2 * dP (xp t₀ + yp t₀) + xp t₀ * p'' - cs'') * x' +
        (dP (xp t₀ + yp t₀) + xp t₀ * p'') * y' - 1 = 0 ∧
      (dP (xp t₀ + yp t₀) + yp t₀ * p'') * x' +
        (2 * dP (xp t₀ + yp t₀) + yp t₀ * p'' - c'') * y' = 0 := by
  have hz : HasDerivAt (fun s => xp s + yp s) (x' + y') t₀ := hx.fun_add hy
  have hPz := hP.comp t₀ hz
  have hdPz := hdP.comp t₀ hz
  have hGa : HasDerivAt
      (fun s => P (xp s + yp s) + xp s * dP (xp s + yp s) - (dCs (xp s) + s))
      (dP (xp t₀ + yp t₀) * (x' + y') + (x' * dP (xp t₀ + yp t₀) + xp t₀ * (p'' * (x' + y'))) -
        (cs'' * x' + 1)) t₀ :=
    (hPz.fun_add (hx.fun_mul hdPz)).fun_sub ((hdCs.comp t₀ hx).fun_add (hasDerivAt_id' t₀))
  have hGb : HasDerivAt
      (fun s => P (xp s + yp s) + yp s * dP (xp s + yp s) - dC (yp s))
      (dP (xp t₀ + yp t₀) * (x' + y') + (y' * dP (xp t₀ + yp t₀) + yp t₀ * (p'' * (x' + y'))) -
        c'' * y') t₀ :=
    (hPz.fun_add (hy.fun_mul hdPz)).fun_sub (hdC.comp t₀ hy)
  have ha := hGa.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfa)
  have hb := hGb.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfb)
  exact ⟨by linear_combination ha, by linear_combination hb⟩

/-- Feenstra, pp. 225–226: solving the totally differentiated system with
`Δ = π*ₓₓπ_yy - π*ₓᵧπ_yx ≠ 0`: `dx/dt = π_yy/Δ` and `dy/dt = -π_yx/Δ`; with `π_yy < 0 < Δ`,
foreign sales fall. -/
theorem cournotTariff_comparativeStatics {sxx sxy syx syy x' y' : ℝ}
    (ha : sxx * x' + sxy * y' - 1 = 0) (hb : syx * x' + syy * y' = 0)
    (hΔ : sxx * syy - sxy * syx ≠ 0) :
    x' = syy / (sxx * syy - sxy * syx) ∧ y' = -syx / (sxx * syy - sxy * syx) ∧
      (syy < 0 → 0 < sxx * syy - sxy * syx → x' < 0) := by
  have hx : x' = syy / (sxx * syy - sxy * syx) := by
    rw [eq_div_iff hΔ]
    linear_combination syy * ha - sxy * hb
  refine ⟨hx, ?_, fun hs hpos => by rw [hx]; exact div_neg_of_neg_of_pos hs hpos⟩
  rw [eq_div_iff hΔ]
  linear_combination sxx * hb - syx * ha

/-- Feenstra, Problem 7.4(a), p. 251 (and fn 4, p. 227): with stability `Δ > 0`, home sales rise
with the tariff, `dy/dt = -π_yx/Δ > 0`, if and only if `π_yx = p' + y p'' < 0`. -/
theorem problem_7_4_a {syx Δ y' : ℝ} (hy : y' = -syx / Δ) (hΔ : 0 < Δ) : 0 < y' ↔ syx < 0 := by
  rw [hy, div_pos_iff]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hΔ⟩

/-- Feenstra, Problem 7.4(a), p. 251, and (7.24a), p. 225, with constant marginal costs
(`C*'' = C'' = 0`): `Δ = p'(3p' + zp'')`, total sales move by `dz/dt = 1/(3p' + zp'')`, and
`dy/dt = -(p' + y p'') (dz/dt)/p'`. -/
theorem problem_7_4_a_constMC {p' p'' x y x' y' : ℝ}
    (ha : (2 * p' + x * p'' - 0) * x' + (p' + x * p'') * y' - 1 = 0)
    (hb : (p' + y * p'') * x' + (2 * p' + y * p'' - 0) * y' = 0) (hp : p' ≠ 0)
    (h3 : 3 * p' + (x + y) * p'' ≠ 0) :
    (2 * p' + x * p'' - 0) * (2 * p' + y * p'' - 0) - (p' + x * p'') * (p' + y * p'') =
        p' * (3 * p' + (x + y) * p'') ∧
      x' + y' = 1 / (3 * p' + (x + y) * p'') ∧
      y' = -(p' + y * p'') * (x' + y') / p' := by
  have hΔ : (2 * p' + x * p'' - 0) * (2 * p' + y * p'' - 0) - (p' + x * p'') * (p' + y * p'') =
      p' * (3 * p' + (x + y) * p'') := by ring
  have hΔ0 : p' * (3 * p' + (x + y) * p'') ≠ 0 := mul_ne_zero hp h3
  obtain ⟨hx, hy, -⟩ := cournotTariff_comparativeStatics ha hb (by rw [hΔ]; exact hΔ0)
  rw [hΔ] at hx hy
  have hz : x' + y' = 1 / (3 * p' + (x + y) * p'') := by
    rw [hx, hy]
    field_simp
    ring
  refine ⟨hΔ, hz, ?_⟩
  rw [hz, hy]
  field_simp

/-- Feenstra, (7.23), p. 225: adding the first-order conditions (7.22a,b),
`2p(z) + z p'(z) = C'(y) + [C*'(x) + t]`. -/
theorem equation_7_23 {p p' x y cs' c' t : ℝ} (ha : p + x * p' - (cs' + t) = 0)
    (hb : p + y * p' - c' = 0) : 2 * p + (x + y) * p' = c' + (cs' + t) := by
  linarith

/-- Feenstra, (7.24a), p. 225: with constant marginal costs `c`, `c*`, differentiating the summed
condition (7.23) along a differentiable path `z(t)` gives `dz/dt = 1/(3p' + zp'')`. -/
theorem equation_7_24a {P dP zp : ℝ → ℝ} {t₀ z' p'' c cs : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, 2 * P (zp s) + zp s * dP (zp s) - (c + (cs + s)) = 0)
    (hz : HasDerivAt zp z' t₀) (hP : HasDerivAt P (dP (zp t₀)) (zp t₀))
    (hdP : HasDerivAt dP p'' (zp t₀)) (h3 : 3 * dP (zp t₀) + zp t₀ * p'' ≠ 0) :
    z' = 1 / (3 * dP (zp t₀) + zp t₀ * p'') := by
  have hG : HasDerivAt (fun s => 2 * P (zp s) + zp s * dP (zp s) - (c + (cs + s)))
      (2 * (dP (zp t₀) * z') + (z' * dP (zp t₀) + zp t₀ * (p'' * z')) - 1) t₀ := by
    have := (((hP.comp t₀ hz).const_mul 2).fun_add (hz.fun_mul (hdP.comp t₀ hz))).fun_sub
      ((hasDerivAt_id' t₀).const_add (c + cs))
    convert this using 1
    · funext s
      simp only [Function.comp_apply]
      ring
    · rfl
  have h := hG.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hfoc)
  rw [eq_div_iff h3]
  linear_combination h

/-- Feenstra, (7.24b), p. 226: the import price moves by `dp/dt = p'/(3p' + zp'')`. -/
theorem equation_7_24b {P dP zp : ℝ → ℝ} {t₀ z' p'' c cs : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 t₀, 2 * P (zp s) + zp s * dP (zp s) - (c + (cs + s)) = 0)
    (hz : HasDerivAt zp z' t₀) (hP : HasDerivAt P (dP (zp t₀)) (zp t₀))
    (hdP : HasDerivAt dP p'' (zp t₀)) (h3 : 3 * dP (zp t₀) + zp t₀ * p'' ≠ 0) :
    HasDerivAt (fun s => P (zp s)) (dP (zp t₀) / (3 * dP (zp t₀) + zp t₀ * p'')) t₀ := by
  have := hP.comp t₀ hz
  rw [equation_7_24a hfoc hz hP hdP h3, mul_one_div] at this
  exact this

/-- Feenstra, (7.25), p. 226: when `3p' + zp'' < 0`, the pass-through `p'/(3p' + zp'')` is below
one if and only if `2p' + zp'' < 0` (industry marginal revenue slopes down). -/
theorem equation_7_25 {p' p'' z : ℝ} (h3 : 3 * p' + z * p'' < 0) :
    p' / (3 * p' + z * p'') < 1 ↔ 2 * p' + z * p'' < 0 := by
  rw [div_lt_one_of_neg h3]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 226: the constant-elasticity demand `p(z) = A z^(-k)` (`η = 1/k > 1`) satisfies
(7.25), `2p' + zp'' < 0`, and `3p' + zp'' < 0`; marginal revenue `(1 - k) p` slopes down. -/
theorem cournotTariff_constElasticity {A k z : ℝ} (hA : 0 < A) (hk0 : 0 < k) (hk1 : k < 1)
    (hz : 0 < z) :
    2 * (-k * A * z ^ (-k - 1)) + z * (k * (k + 1) * A * z ^ (-k - 2)) < 0 ∧
      3 * (-k * A * z ^ (-k - 1)) + z * (k * (k + 1) * A * z ^ (-k - 2)) < 0 ∧
      (1 - k) * (-k * A * z ^ (-k - 1)) < 0 := by
  have e2 : z * z ^ (-k - 2) = z ^ (-k - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hz.ne']
    ring_nf
  have hpos : 0 < z ^ (-k - 1) := Real.rpow_pos_of_pos hz _
  have h2 : z * (k * (k + 1) * A * z ^ (-k - 2)) = k * (k + 1) * A * z ^ (-k - 1) := by
    rw [← e2]
    ring
  have hkA : 0 < k * A * z ^ (-k - 1) := by positivity
  have hk1' : 0 < 1 - k := by linarith
  rw [h2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Feenstra, p. 227: `p' + y p'' < 0` says that the "perceived" marginal revenue
`p(z) + y p'(z)` of the home firm (whose sales are `y`; the book says "foreign firm"), whose slope
in `y` is `2p' + yp''`, is steeper than demand. -/
theorem cournotTariff_perceivedMR (p' p'' y : ℝ) : 2 * p' + y * p'' < p' ↔ p' + y * p'' < 0 := by
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 227: the condition `p' + y p'' < 0` is weaker than (7.17′) at total sales `z`:
`p' < 0`, `p' + z p'' < 0` and `0 ≤ y ≤ z` imply it. -/
theorem cournotTariff_perceivedMR_weaker {p' p'' y z : ℝ} (hp : p' < 0) (hz : p' + z * p'' < 0)
    (hy0 : 0 ≤ y) (hyz : y ≤ z) : p' + y * p'' < 0 := by
  rcases le_or_gt p'' 0 with h | h
  · nlinarith
  · nlinarith

/-- Feenstra, welfare (7.2), p. 214, under Cournot duopoly: imports are foreign sales `x(t)`,
domestic output `y(t)`, and the price `p(x(t) + y(t))`. -/
def cournotWelfare (V C P xp yp : ℝ → ℝ) (L t : ℝ) : ℝ :=
  tariffWelfare V C (fun s => P (xp s + yp s)) xp yp L t

/-- Feenstra, (7.3′), p. 227: with `V'(p) = -(x + y)`,
`dW/dt = t dx/dt - x dp*/dt + [p - C'(y)] dy/dt`, where `dp*/dt = dp/dt - 1` and
`dp/dt = p'(z)(dx/dt + dy/dt)`. -/
theorem equation_7_3_prime {V C P xp yp : ℝ → ℝ} {L t x' y' p' c' : ℝ}
    (hV : HasDerivAt V (-(xp t + yp t)) (P (xp t + yp t))) (hx : HasDerivAt xp x' t)
    (hy : HasDerivAt yp y' t) (hP : HasDerivAt P p' (xp t + yp t)) (hC : HasDerivAt C c' (yp t)) :
    HasDerivAt (cournotWelfare V C P xp yp L)
      (t * x' - xp t * (p' * (x' + y') - 1) + (P (xp t + yp t) - c') * y') t := by
  have h := equation_7_3 (L := L) (p := fun s => P (xp s + yp s)) hV
    (hP.comp (h := fun s => xp s + yp s) t (hx.fun_add hy)) hx hy hC
  unfold cournotWelfare
  convert h using 1
  ring

/-- Feenstra, pp. 226–227: under Cournot duopoly with constant marginal costs `c`, `c*`, if
industry marginal revenue slopes down (7.25) and `p' + y p'' < 0`, then along a differentiable
equilibrium path a small tariff improves the terms of trade (`dp/dt < 1`), raises home output
(`dy/dt > 0`) and raises home welfare. -/
theorem cournotTariff_small_tariff_gain {V C P dP xp yp : ℝ → ℝ} {L c cs x' y' p'' : ℝ}
    (hfa : ∀ᶠ s in 𝓝 0, P (xp s + yp s) + xp s * dP (xp s + yp s) - (cs + s) = 0)
    (hfb : ∀ᶠ s in 𝓝 0, P (xp s + yp s) + yp s * dP (xp s + yp s) - c = 0)
    (hx : HasDerivAt xp x' 0) (hy : HasDerivAt yp y' 0)
    (hP : HasDerivAt P (dP (xp 0 + yp 0)) (xp 0 + yp 0))
    (hdP : HasDerivAt dP p'' (xp 0 + yp 0)) (hC : HasDerivAt C c (yp 0))
    (hV : HasDerivAt V (-(xp 0 + yp 0)) (P (xp 0 + yp 0)))
    (hslope : dP (xp 0 + yp 0) < 0) (h725 : 2 * dP (xp 0 + yp 0) + (xp 0 + yp 0) * p'' < 0)
    (hmr : dP (xp 0 + yp 0) + yp 0 * p'' < 0) (hx0 : 0 < xp 0) (hy0 : 0 < yp 0) :
    dP (xp 0 + yp 0) * (x' + y') < 1 ∧ 0 < y' ∧
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, cournotWelfare V C P xp yp L 0 < cournotWelfare V C P xp yp L t := by
  set p' := dP (xp 0 + yp 0)
  obtain ⟨ha, hb⟩ := cournotTariff_totalDiff (dCs := fun _ => cs) (dC := fun _ => c)
    (by simpa using hfa) hfb hx hy hP hdP (hasDerivAt_const _ cs) (hasDerivAt_const _ c)
  have h3 : 3 * p' + (xp 0 + yp 0) * p'' < 0 := by linarith
  obtain ⟨hΔ, hz, hyform⟩ := problem_7_4_a_constMC ha hb hslope.ne h3.ne
  have hΔpos : 0 < (2 * p' + xp 0 * p'' - 0) * (2 * p' + yp 0 * p'' - 0) -
      (p' + xp 0 * p'') * (p' + yp 0 * p'') := by
    rw [hΔ]
    exact mul_pos_of_neg_of_neg hslope h3
  obtain ⟨-, hy', -⟩ := cournotTariff_comparativeStatics ha hb hΔpos.ne'
  have hypos : 0 < y' := (problem_7_4_a hy' hΔpos).2 hmr
  have hpt : p' * (x' + y') < 1 := by
    rw [hz, mul_one_div]
    exact (equation_7_25 h3).2 h725
  refine ⟨hpt, hypos, tariff_small_gain_of_deriv_pos
    (equation_7_3_prime (L := L) hV hx hy hP hC) ?_⟩
  have hmargin : P (xp 0 + yp 0) - c = -(yp 0 * p') := by
    have := hfb.self_of_nhds
    linarith
  rw [hmargin]
  have h1 : 0 < -(xp 0 * (p' * (x' + y') - 1)) := by nlinarith
  have h2 : 0 < -(yp 0 * p') * y' := by
    have : 0 < -(yp 0 * p') := by nlinarith
    exact mul_pos this hypos
  nlinarith

/-- Feenstra, pp. 226–227, an instance of `cournotTariff_small_tariff_gain`: inverse demand
`p(z) = 10 - z` (consumer surplus `V(p) = (10 - p)²/2`), marginal costs `1` for both firms, and
the Cournot equilibrium `x(t) = (9 - 2t)/3`, `y(t) = (9 + t)/3`. -/
theorem cournotTariff_example (L : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - z)
          (fun s => (9 - 2 * s) / 3) (fun s => (9 + s) / 3) L 0 <
        cournotWelfare (fun p => (10 - p) ^ 2 / 2) (fun y => y) (fun z => 10 - z)
          (fun s => (9 - 2 * s) / 3) (fun s => (9 + s) / 3) L t := by
  have hP : ∀ z : ℝ, HasDerivAt (fun z : ℝ => 10 - z) (-1) z := fun z => by
    simpa using (hasDerivAt_id' z).const_sub 10
  have hx : HasDerivAt (fun s : ℝ => (9 - 2 * s) / 3) (-2 / 3) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 9).div_const 3
    convert this using 1
    ring
  have hy : HasDerivAt (fun s : ℝ => (9 + s) / 3) (1 / 3) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add 9).div_const 3
  have hV : HasDerivAt (fun p : ℝ => (10 - p) ^ 2 / 2)
      (-((9 - 2 * 0) / 3 + (9 + 0) / 3)) (10 - ((9 - 2 * 0) / 3 + (9 + 0) / 3)) := by
    have := (((hasDerivAt_id' (10 - ((9 - 2 * 0) / 3 + (9 + 0) / 3) : ℝ)).const_sub 10).pow
      2).div_const 2
    convert this using 1
    norm_num
  exact (cournotTariff_small_tariff_gain (dP := fun _ => -1) (c := 1) (cs := 1) (p'' := 0)
    (Eventually.of_forall fun s => by ring) (Eventually.of_forall fun s => by ring) hx hy
    (hP _) (hasDerivAt_const _ _) (hasDerivAt_id' _) hV (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2

/-- Feenstra, Problem 7.4(b), p. 251 (and p. 227): along a differentiable equilibrium path, with
the home first-order condition holding at `t₀`, home profits `y p(x + y) - C(y)` change by
`dπ/dt = y p'(z) dx/dt`, positive when `y > 0`, `p' < 0` and `dx/dt < 0`. -/
theorem problem_7_4_b {P C xp yp : ℝ → ℝ} {t₀ x' y' p' c' : ℝ} (hx : HasDerivAt xp x' t₀)
    (hy : HasDerivAt yp y' t₀) (hP : HasDerivAt P p' (xp t₀ + yp t₀))
    (hC : HasDerivAt C c' (yp t₀)) (hfoc : P (xp t₀ + yp t₀) + yp t₀ * p' - c' = 0) :
    HasDerivAt (fun s => cournotHomeProfit P C (xp s) (yp s)) (yp t₀ * p' * x') t₀ ∧
      (0 < yp t₀ → p' < 0 → x' < 0 → 0 < yp t₀ * p' * x') := by
  have h := (hy.fun_mul (hP.comp (h := fun s => xp s + yp s) t₀ (hx.fun_add hy))).fun_sub
    (hC.comp t₀ hy)
  refine ⟨?_, fun hy0 hp hx' => ?_⟩
  · have hv : yp t₀ * p' * x' = y' * P (xp t₀ + yp t₀) + yp t₀ * (p' * (x' + y')) - c' * y' := by
      linear_combination (-y') * hfoc
    rw [hv]
    exact h
  · have : yp t₀ * p' < 0 := mul_neg_of_pos_of_neg hy0 hp
    nlinarith

/-- Feenstra, p. 227 (and fn 5): there is no direct link between the sign of the efficiency term
`[p - C'] dy/dt` of (7.3′) and the change in home profits. With constant marginal costs,
`p' = -1`, `p'' = 3/2`, `x = 1/10`, `y = 1`, both second-order conditions and stability hold,
home output falls (`dy/dt = -π_yx/Δ < 0`), yet home profits rise (`y p' dx/dt > 0`). -/
theorem cournotTariff_lastTerm_sign_example :
    ∃ p' p'' x y : ℝ, 0 < x ∧ 0 < y ∧ 2 * p' + x * p'' < 0 ∧ 2 * p' + y * p'' < 0 ∧
      0 < (2 * p' + x * p'') * (2 * p' + y * p'') - (p' + x * p'') * (p' + y * p'') ∧
      -(p' + y * p'') / ((2 * p' + x * p'') * (2 * p' + y * p'') - (p' + x * p'') * (p' + y * p''))
        < 0 ∧
      0 < y * p' * ((2 * p' + y * p'') /
        ((2 * p' + x * p'') * (2 * p' + y * p'') - (p' + x * p'') * (p' + y * p''))) :=
  ⟨-1, 3 / 2, 1 / 10, 1, by norm_num⟩

/-- Feenstra, welfare with free entry of home firms, p. 228: with zero profits,
`W = V(p(t)) + L + t m(t)`. -/
def freeEntryWelfare (V p m : ℝ → ℝ) (L t : ℝ) : ℝ := V (p t) + (L + t * m t)

/-- Feenstra, (7.26), p. 228: with `V'(p) = -d(p)`, `dW/dt = -d(p) dp/dt + m + t dm/dt`. -/
theorem equation_7_26 {V p m : ℝ → ℝ} {L t D p' m' : ℝ} (hV : HasDerivAt V (-D) (p t))
    (hp : HasDerivAt p p' t) (hm : HasDerivAt m m' t) :
    HasDerivAt (freeEntryWelfare V p m L) (-D * p' + m t + t * m') t := by
  have h := (hV.comp t hp).fun_add ((hasDerivAt_const t L).fun_add ((hasDerivAt_id' t).fun_mul hm))
  unfold freeEntryWelfare
  convert h using 1
  · funext s
    simp only [Function.comp_apply]
  · ring

/-- Feenstra, p. 228: with free entry, at `t = 0` the derivative (7.26) is positive (a small
tariff raises welfare) if and only if the pass-through is below the import share,
`dp/dt < m/d(p)`. -/
theorem freeEntry_small_tariff_iff {D p' m m' : ℝ} (hD : 0 < D) :
    0 < -D * p' + m + 0 * m' ↔ p' < m / D := by
  rw [lt_div_iff₀ hD]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 228: with free entry, a terms-of-trade gain (`dp/dt < 1`) is not enough: with
import share `m/d = 1/2` and pass-through `3/4`, the derivative (7.26) at free trade is
negative. -/
theorem freeEntry_passThrough_lt_one_not_sufficient :
    ∃ D p' m : ℝ, 0 < m ∧ m < D ∧ p' < 1 ∧ -D * p' + m + 0 * 0 < 0 :=
  ⟨1, 3 / 4, 1 / 2, by norm_num⟩

end Feenstra.TariffsDumping
