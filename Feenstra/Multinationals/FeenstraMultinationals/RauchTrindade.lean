/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraMultinationals.MatchingJointVenture

/-!
# Matching of firms across countries: Rauch and Trindade (2003) (Feenstra, Ch. 11, pp. 399–405)

Iso-elastic joint-venture profit `π(w) = b w^{−γ}` (`b, γ > 0`), labour demand per unit distance
`D(w) = −π′(w) = γ b w^{−γ−1}`. Write `x = w/w*` for the relative home wage and `u = x^{−γ}`.

* (11.11): the autarky wage solving `−π′(w_a)/4 = L` exists and is unique
  (`equation_11_11`), `L* > L` gives `w_a* < w_a` (`equation_11_11_compare`), and the autarky
  elasticity of `w_a/w_a*` in `L*/L` is `1/(1+γ)` (`equation_11_11_elasticity`);
* (11.12): the break-even distance `z̄ = (1/4)[1 + π(w)/π(w*)]` (`equation_11_12`), with
  `π(w)/π(w*) = x^{−γ}` (`equation_11_12_isoElastic`), and `z̄ ≤ 1/2` iff `w ≥ w*`
  (`rauchTrindadeZbar_le_half_iff`);
* (11.13): the success probability `P = (1 − 2z̄)/k` (`equation_11_13`), in `[0, 1]` iff
  `z̄ ∈ [1/2 − k/2, 1/2]` (`rauchTrindadeProb_mem_Icc_iff`), falling in `z̄` and in `k`
  (`rauchTrindadeProb_antitone`);
* (11.14)–(11.16): the labour market conditions (`rauchTrindadeHomeDemand`,
  `rauchTrindadeForeignDemand`, `rauchTrindadeEquilibrium`) reduce to (11.16)
  `LHS(w/w*) = L*/L` (`equation_11_16`, and the converse `equation_11_16_converse`);
  footnote 22 (`footnote_22`); the closed form of the left side (`rauchTrindadeLHS_eq`);
  the home wage is below autarky (`rauchTrindade_wage_lt_autarky`);
* footnote 23 and the corrected p. 404 claim: the left side of (11.16) is strictly increasing on
  its domain (`rauchTrindadeLHS_strictMonoOn`, `footnote_23`), equals `1` at `w = w*`
  (`rauchTrindadeLHS_one`); its domain is `[1, x̄)` with `x̄ = (1 − 2k)^{−1/γ}` when `k < 1/2`
  (`rauchTrindadeDomain_iff_of_lt_half`) and `[1, ∞)` when `k ≥ 1/2`
  (`rauchTrindadeDomain_iff_of_half_le`); it tends to infinity as `x → x̄⁻` when `k < 1/2`
  (`rauchTrindadeLHS_tendsto_of_lt_half`) and as `x → ∞` when `k ≥ 1/2`
  (`rauchTrindadeLHS_tendsto_of_half_le`). As printed ("approaches infinity as `w/w* → ∞`")
  the claim is false for `k < 1/2`: `rauchTrindadeLHS_printed_false`;
* Theorem (Rauch and Trindade 2003): (a) unique relative wage (`rauchTrindade_a_ratio`) and a
  unique equilibrium `(w, w*)` (`rauchTrindade_a`); (b) `w/w* → 1` as `k → 0`
  (`rauchTrindade_b`, `rauchTrindade_b_exists`); (c) `w` rises and `w*` falls with `k`
  (`rauchTrindade_c`, with `w/w*` rising: `rauchTrindade_c_ratio`); (d) the elasticity of
  `w/w*` in `L*/L` is at most `1/(1+γ)` in arc form (`rauchTrindade_d`) and as a derivative
  (`rauchTrindade_d_deriv`), equals `1/(1+γ)` with `z̄` held fixed
  (`rauchTrindade_d_fixedZbar`), and the arc elasticity tends to `0` as `k → 0`
  (`rauchTrindade_d_limit`). The monotonicity of the elasticity in `k` is not formalised.
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology

/-! ### Autarky, (11.11) -/

theorem rauchTrindade_rpow_solve {A γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) :
    (A ^ (-1 / (γ + 1))) ^ (-γ - 1) = A := by
  rw [← Real.rpow_mul hA.le, show -1 / (γ + 1) * (-γ - 1) = 1 by field_simp; ring,
    Real.rpow_one]

theorem rauchTrindadeLaborDemand_lt_iff {b γ x y : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hx : 0 < x)
    (hy : 0 < y) : rauchTrindadeLaborDemand b γ x < rauchTrindadeLaborDemand b γ y ↔ y < x :=
  (rauchTrindadeLaborDemand_strictAntiOn hb hγ).lt_iff_gt hx hy

/-- `D(w*) = (w/w*)^{γ+1} D(w)`: the ratio of labour demands is `π′(w*)/π′(w) = (w/w*)^{γ+1}`
(used in (11.16), p. 404). -/
theorem rauchTrindadeLaborDemand_ratio (b γ : ℝ) {w ws : ℝ} (hw : 0 < w) (hws : 0 < ws) :
    rauchTrindadeLaborDemand b γ ws = (w / ws) ^ (γ + 1) * rauchTrindadeLaborDemand b γ w := by
  unfold rauchTrindadeLaborDemand
  rw [Real.div_rpow hw.le hws.le, show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg hw.le,
    Real.rpow_neg hws.le]
  have h1 : 0 < w ^ (γ + 1) := Real.rpow_pos_of_pos hw _
  have h2 : 0 < ws ^ (γ + 1) := Real.rpow_pos_of_pos hws _
  field_simp

/-- Feenstra, (11.11), p. 401: with `b, γ, L > 0` there is a unique autarky wage `w_a > 0` with
labour demand `−π′(w_a)/4 = L` (one half of producers matched at distance `1/2`). -/
theorem equation_11_11 {b γ L : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hL : 0 < L) :
    ∃! wa, 0 < wa ∧ rauchTrindadeLaborDemand b γ wa / 4 = L := by
  have hA : 0 < 4 * L / (γ * b) := by positivity
  refine ⟨(4 * L / (γ * b)) ^ (-1 / (γ + 1)), ⟨Real.rpow_pos_of_pos hA _, ?_⟩, ?_⟩
  · unfold rauchTrindadeLaborDemand
    rw [rauchTrindade_rpow_solve hA hγ]
    field_simp
  · rintro y ⟨hy, hy'⟩
    have hx : 0 < (4 * L / (γ * b)) ^ (-1 / (γ + 1)) := Real.rpow_pos_of_pos hA _
    have hD : rauchTrindadeLaborDemand b γ ((4 * L / (γ * b)) ^ (-1 / (γ + 1))) =
        rauchTrindadeLaborDemand b γ y := by
      unfold rauchTrindadeLaborDemand at hy' ⊢
      rw [rauchTrindade_rpow_solve hA hγ]
      field_simp; linarith
    exact (rauchTrindadeLaborDemand_strictAntiOn hb hγ).injOn hy hx hD.symm

/-- Feenstra, p. 401: if the foreign country has the same technology and more labour, `L* > L`,
its autarky wage is lower, `w_a* < w_a`. -/
theorem equation_11_11_compare {b γ L Ls wa was : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hLLs : L < Ls)
    (hwa : 0 < wa) (hwas : 0 < was) (h : rauchTrindadeLaborDemand b γ wa / 4 = L)
    (hs : rauchTrindadeLaborDemand b γ was / 4 = Ls) : was < wa :=
  (rauchTrindadeLaborDemand_lt_iff hb hγ hwa hwas).1 (by linarith)

/-- Feenstra, p. 405: in autarky `ln(w_a/w_a*) = ln(L*/L)/(1+γ)`, so the elasticity of relative
wages in relative endowments is `1/(1+γ)`. -/
theorem equation_11_11_elasticity {b γ L Ls wa was : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hwa : 0 < wa) (hwas : 0 < was) (h : rauchTrindadeLaborDemand b γ wa / 4 = L)
    (hs : rauchTrindadeLaborDemand b γ was / 4 = Ls) :
    Real.log (wa / was) = Real.log (Ls / L) / (1 + γ) := by
  have hr := rauchTrindadeLaborDemand_ratio b γ hwa hwas
  have hD : 0 < rauchTrindadeLaborDemand b γ wa := rauchTrindadeLaborDemand_pos hb hγ hwa
  have : Ls / L = (wa / was) ^ (γ + 1) := by
    rw [← hs, ← h, hr]; field_simp
  rw [this, Real.log_rpow (div_pos hwa hwas)]
  field_simp; ring

/-! ### (11.12) and (11.13) -/

/-- Feenstra, (11.12), p. 402: the break-even distance `z̄ = (1/4)[1 + x^{−γ}]` as a function of
the relative home wage `x = w/w*` (iso-elastic case). -/
noncomputable def rauchTrindadeZbar (γ x : ℝ) : ℝ := (1 / 4) * (1 + x ^ (-γ))

/-- Feenstra, (11.13), p. 403: the probability `P = (1 − 2z̄)/k` that an international match is
successful (search distance uniform on `[1/2 − k/2, 1/2]`). -/
noncomputable def rauchTrindadeProb (k zbar : ℝ) : ℝ := (1 - 2 * zbar) / k

/-- Feenstra, (11.12), p. 402: an international venture at distance `z` (labour hired abroad)
breaks even with the two domestic status-quo payoffs, `z π(w*) = π(w)/4 + π(w*)/4`, exactly when
`z = (1/4)[1 + π(w)/π(w*)]`. -/
theorem equation_11_12 {πw πws z : ℝ} (h : 0 < πws) :
    z * πws = πw / 4 + πws / 4 ↔ z = (1 / 4) * (1 + πw / πws) := by
  constructor
  · intro hz; field_simp; linarith
  · intro hz; rw [hz]; field_simp; ring

/-- Feenstra, p. 402: with `π(w) = b w^{−γ}`, `π(w)/π(w*) = (w*/w)^γ = x^{−γ}`, so the break-even
distance in (11.12) is `rauchTrindadeZbar γ (w/w*)`. -/
theorem equation_11_12_isoElastic {b γ w ws : ℝ} (hb : 0 < b) (hw : 0 < w) (hws : 0 < ws) :
    rauchTrindadeProfit b γ w / rauchTrindadeProfit b γ ws = (w / ws) ^ (-γ) ∧
      (1 / 4) * (1 + rauchTrindadeProfit b γ w / rauchTrindadeProfit b γ ws) =
        rauchTrindadeZbar γ (w / ws) := by
  have h : rauchTrindadeProfit b γ w / rauchTrindadeProfit b γ ws = (w / ws) ^ (-γ) := by
    unfold rauchTrindadeProfit
    rw [Real.div_rpow hw.le hws.le]
    have : 0 < ws ^ (-γ) := Real.rpow_pos_of_pos hws _
    field_simp
  exact ⟨h, by rw [h, rauchTrindadeZbar]⟩

theorem rauchTrindade_u_le_one {γ x : ℝ} (hγ : 0 < γ) (hx : 1 ≤ x) : x ^ (-γ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)

theorem rauchTrindade_u_lt_one {γ x : ℝ} (hγ : 0 < γ) (hx : 1 < x) : x ^ (-γ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)

theorem rauchTrindade_u_strictAnti {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hxy : x < y) :
    y ^ (-γ) < x ^ (-γ) :=
  Real.rpow_lt_rpow_of_neg hx hxy (by linarith)

/-- Feenstra, p. 402: `z̄ ≤ 1/2` exactly when foreign wages are no higher, `w* ≤ w`. -/
theorem rauchTrindadeZbar_le_half_iff {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    rauchTrindadeZbar γ x ≤ 1 / 2 ↔ 1 ≤ x := by
  unfold rauchTrindadeZbar
  constructor
  · intro h
    by_contra hlt
    have : 1 < x ^ (-γ) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx (not_le.1 hlt) (by linarith)
    linarith
  · intro h
    have := rauchTrindade_u_le_one hγ h
    linarith

/-- Feenstra, (11.13), p. 403: the length of `[z̄, 1/2]` relative to `[1/2 − k/2, 1/2]` is
`(1 − 2z̄)/k`. -/
theorem equation_11_13 (k zbar : ℝ) :
    ((1 / 2) - zbar) / ((1 / 2) - ((1 / 2) - k / 2)) = rauchTrindadeProb k zbar := by
  unfold rauchTrindadeProb
  rw [show (1 / 2 : ℝ) - (1 / 2 - k / 2) = k / 2 by ring, div_div_eq_mul_div]
  congr 1
  ring

/-- Feenstra, p. 403 and footnote 22: `P ∈ [0, 1]` exactly when `z̄ ∈ [1/2 − k/2, 1/2]`. -/
theorem rauchTrindadeProb_mem_Icc_iff {k zbar : ℝ} (hk : 0 < k) :
    (0 ≤ rauchTrindadeProb k zbar ∧ rauchTrindadeProb k zbar ≤ 1) ↔
      (1 / 2 - k / 2 ≤ zbar ∧ zbar ≤ 1 / 2) := by
  unfold rauchTrindadeProb
  rw [div_nonneg_iff, div_le_one hk]
  constructor
  · rintro ⟨h | h, h2⟩
    · constructor <;> linarith [h.1]
    · linarith [h.2]
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨by linarith, hk.le⟩, by linarith⟩

/-- Feenstra, p. 403: the success probability is higher when `z̄` is lower (lower relative
foreign wage) and, for `z̄ < 1/2`, when the uncertainty `k` is lower. -/
theorem rauchTrindadeProb_antitone {k k' z z' : ℝ} (hk : 0 < k) (hkk : k < k') (hzz : z < z')
    (hz : z < 1 / 2) :
    rauchTrindadeProb k z' < rauchTrindadeProb k z ∧
      rauchTrindadeProb k' z < rauchTrindadeProb k z := by
  unfold rauchTrindadeProb
  constructor
  · exact div_lt_div_of_pos_right (by linarith) hk
  · exact div_lt_div_of_pos_left (by linarith) hk hkk

/-! ### The left side of (11.16) and its closed form -/

/-- Feenstra, (11.16), p. 404: the left side
`(w/w*)^{γ+1} [1 + 8/(k(1 − P)) ∫_{z̄}^{1/2} z dz]` as a function of `x = w/w*`. -/
noncomputable def rauchTrindadeLHS (γ k x : ℝ) : ℝ :=
  x ^ (γ + 1) * (1 + 8 / (k * (1 - rauchTrindadeProb k (rauchTrindadeZbar γ x))) *
    ∫ z in rauchTrindadeZbar γ x..(1 / 2), z)

/-- The domain of (11.16): `w ≥ w*` (so `z̄ ≤ 1/2`, p. 402) and `P < 1` (footnote 22), i.e.
`x ≥ 1` and `x^{−γ} + 2k − 1 > 0`. -/
def rauchTrindadeDomain (γ k x : ℝ) : Prop := 1 ≤ x ∧ 0 < x ^ (-γ) + 2 * k - 1

/-- The closed form `(1 − u)(3 + u)/(2(u + 2k − 1))` of `8/(k(1 − P)) ∫_{z̄}^{1/2} z dz` in
`u = x^{−γ}`. -/
noncomputable def rauchTrindadeH (k u : ℝ) : ℝ := (1 - u) * (3 + u) / (2 * (u + 2 * k - 1))

theorem rauchTrindadeProb_zbar {γ k x : ℝ} (hk : k ≠ 0) :
    rauchTrindadeProb k (rauchTrindadeZbar γ x) = (1 - x ^ (-γ)) / (2 * k) := by
  unfold rauchTrindadeProb rauchTrindadeZbar
  field_simp
  ring

theorem rauchTrindade_integral (γ x : ℝ) :
    ∫ z in rauchTrindadeZbar γ x..(1 / 2), z = (1 - x ^ (-γ)) * (3 + x ^ (-γ)) / 32 := by
  rw [integral_id]
  unfold rauchTrindadeZbar
  ring

/-- The closed form of the left side of (11.16): `x^{γ+1} (1 + (1 − u)(3 + u)/(2(u + 2k − 1)))`
with `u = x^{−γ}`. -/
theorem rauchTrindadeLHS_eq {γ k x : ℝ} (hk : k ≠ 0) (hD : x ^ (-γ) + 2 * k - 1 ≠ 0) :
    rauchTrindadeLHS γ k x = x ^ (γ + 1) * (1 + rauchTrindadeH k (x ^ (-γ))) := by
  unfold rauchTrindadeLHS rauchTrindadeH
  rw [rauchTrindadeProb_zbar hk, rauchTrindade_integral]
  have h1 : k * (1 - (1 - x ^ (-γ)) / (2 * k)) = (x ^ (-γ) + 2 * k - 1) / 2 := by
    field_simp; ring
  rw [h1]
  congr 2
  field_simp
  ring

theorem rauchTrindadeDomain_pos {γ k x : ℝ} (h : rauchTrindadeDomain γ k x) : 0 < x :=
  lt_of_lt_of_le one_pos h.1

theorem rauchTrindadeH_nonneg {k u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hD : 0 < u + 2 * k - 1) :
    0 ≤ rauchTrindadeH k u := by
  unfold rauchTrindadeH
  apply div_nonneg _ (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

theorem rauchTrindadeH_pos {k u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hD : 0 < u + 2 * k - 1) :
    0 < rauchTrindadeH k u := by
  unfold rauchTrindadeH
  apply div_pos _ (by linarith)
  exact mul_pos (by linarith) (by linarith)

theorem rauchTrindadeH_strictAnti {k u₁ u₂ : ℝ} (h0 : 0 < u₁) (hD : 0 < u₁ + 2 * k - 1)
    (h12 : u₁ < u₂) (h2 : u₂ ≤ 1) : rauchTrindadeH k u₂ < rauchTrindadeH k u₁ := by
  unfold rauchTrindadeH
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hN2 : 0 ≤ (1 - u₂) * (3 + u₂) := mul_nonneg (by linarith) (by linarith)
  have hN : (1 - u₂) * (3 + u₂) < (1 - u₁) * (3 + u₁) := by nlinarith
  nlinarith

theorem rauchTrindadeH_strictAnti_k {k₁ k₂ u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hD : 0 < u + 2 * k₁ - 1) (hk : k₁ < k₂) : rauchTrindadeH k₂ u < rauchTrindadeH k₁ u := by
  unfold rauchTrindadeH
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hN : 0 < (1 - u) * (3 + u) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem rauchTrindadeDomain_u {γ k x : ℝ} (hγ : 0 < γ) (h : rauchTrindadeDomain γ k x) :
    0 < x ^ (-γ) ∧ x ^ (-γ) ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (rauchTrindadeDomain_pos h) _, rauchTrindade_u_le_one hγ h.1⟩

theorem rauchTrindadeLHS_eq_of_domain {γ k x : ℝ} (hk : 0 < k) (h : rauchTrindadeDomain γ k x) :
    rauchTrindadeLHS γ k x = x ^ (γ + 1) * (1 + rauchTrindadeH k (x ^ (-γ))) :=
  rauchTrindadeLHS_eq hk.ne' h.2.ne'

/-- Feenstra, p. 404: the left side of (11.16) starts at unity when `w = w*`. -/
theorem rauchTrindadeLHS_one (γ k : ℝ) : rauchTrindadeLHS γ k 1 = 1 := by
  have h : rauchTrindadeZbar γ 1 = 1 / 2 := by
    simp only [rauchTrindadeZbar, Real.one_rpow]; norm_num
  simp [rauchTrindadeLHS, h]

/-- Feenstra, footnote 23, p. 404: on the domain, raising `x = w/w*` lowers `z̄` and raises `P`
and the integral `∫_{z̄}^{1/2} z dz`. -/
theorem footnote_23 {γ k x₁ x₂ : ℝ} (hγ : 0 < γ) (hk : 0 < k) (h₁ : rauchTrindadeDomain γ k x₁)
    (h12 : x₁ < x₂) :
    rauchTrindadeZbar γ x₂ < rauchTrindadeZbar γ x₁ ∧
      rauchTrindadeProb k (rauchTrindadeZbar γ x₁) < rauchTrindadeProb k (rauchTrindadeZbar γ x₂) ∧
      (∫ z in rauchTrindadeZbar γ x₁..(1 / 2), z) < ∫ z in rauchTrindadeZbar γ x₂..(1 / 2), z := by
  have hu := rauchTrindade_u_strictAnti hγ (rauchTrindadeDomain_pos h₁) h12
  have hu2 : 0 < x₂ ^ (-γ) := Real.rpow_pos_of_pos (by linarith [rauchTrindadeDomain_pos h₁]) _
  have hu1 := rauchTrindade_u_le_one hγ h₁.1
  refine ⟨?_, ?_, ?_⟩
  · unfold rauchTrindadeZbar; linarith
  · rw [rauchTrindadeProb_zbar hk.ne', rauchTrindadeProb_zbar hk.ne']
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · rw [rauchTrindade_integral, rauchTrindade_integral]
    nlinarith

/-- Feenstra, p. 404 (corrected): the left side of (11.16) is strictly increasing in `w/w*` on
its domain `{x ≥ 1, P < 1}`. -/
theorem rauchTrindadeLHS_strictMonoOn {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    StrictMonoOn (rauchTrindadeLHS γ k) {x | rauchTrindadeDomain γ k x} := by
  intro x₁ h₁ x₂ h₂ h12
  rw [rauchTrindadeLHS_eq_of_domain hk h₁, rauchTrindadeLHS_eq_of_domain hk h₂]
  have hx1 := rauchTrindadeDomain_pos h₁
  have hu := rauchTrindade_u_strictAnti hγ hx1 h12
  obtain ⟨hu20, -⟩ := rauchTrindadeDomain_u hγ h₂
  have hH := rauchTrindadeH_strictAnti hu20 h₂.2 hu (rauchTrindade_u_le_one hγ h₁.1)
  have hH0 := rauchTrindadeH_nonneg hu20 (rauchTrindade_u_le_one hγ h₂.1) h₂.2
  have hX : x₁ ^ (γ + 1) < x₂ ^ (γ + 1) := Real.rpow_lt_rpow hx1.le h12 (by linarith)
  have hX0 : 0 < x₁ ^ (γ + 1) := Real.rpow_pos_of_pos hx1 _
  have hH1 : 0 ≤ rauchTrindadeH k (x₁ ^ (-γ)) :=
    rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ h₁).1 (rauchTrindade_u_le_one hγ h₁.1) h₁.2
  exact mul_lt_mul'' hX (by linarith) hX0.le (by linarith)

/-! ### Domain, unboundedness and part (a) -/

/-- Feenstra, p. 404, footnote 22 (domain, corrected): for `k < 1/2` the domain of (11.16) is
`1 ≤ x < x̄` with `x̄ = (1 − 2k)^{−1/γ}`, where `P` reaches one. -/
theorem rauchTrindadeDomain_iff_of_lt_half {γ k x : ℝ} (hγ : 0 < γ) (hk : k < 1 / 2) :
    rauchTrindadeDomain γ k x ↔ 1 ≤ x ∧ x < (1 - 2 * k) ^ (-1 / γ) := by
  have hc : 0 < 1 - 2 * k := by linarith
  unfold rauchTrindadeDomain
  refine and_congr_right fun hx => ?_
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hx0 _
  rw [show (0 : ℝ) < x ^ (-γ) + 2 * k - 1 ↔ 1 - 2 * k < x ^ (-γ) by
      constructor <;> intro h <;> linarith,
    Real.rpow_neg hx0.le, lt_inv_comm₀ hc hxγ,
    show -1 / γ = -γ⁻¹ by ring, Real.rpow_neg hc.le, ← Real.inv_rpow hc.le,
    Real.lt_rpow_inv_iff_of_pos hx0.le (inv_nonneg.2 hc.le) hγ]

/-- Feenstra, p. 404: for `k ≥ 1/2` the domain of (11.16) is all `x ≥ 1` (`P < 1` always). -/
theorem rauchTrindadeDomain_iff_of_half_le {γ k x : ℝ} (hk : 1 / 2 ≤ k) :
    rauchTrindadeDomain γ k x ↔ 1 ≤ x := by
  unfold rauchTrindadeDomain
  constructor
  · exact fun h => h.1
  · intro hx
    have : 0 < x ^ (-γ) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hx) _
    exact ⟨hx, by linarith⟩

theorem rauchTrindadeLHS_continuousOn {γ k : ℝ} (hk : 0 < k) {s : Set ℝ}
    (hs : ∀ x ∈ s, rauchTrindadeDomain γ k x) : ContinuousOn (rauchTrindadeLHS γ k) s := by
  have hpos : ∀ x ∈ s, 0 < x := fun x hx => rauchTrindadeDomain_pos (hs x hx)
  have hu : ContinuousOn (fun x : ℝ => x ^ (-γ)) s :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hX : ContinuousOn (fun x : ℝ => x ^ (γ + 1)) s :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hH : ContinuousOn (fun x : ℝ => 1 + rauchTrindadeH k (x ^ (-γ))) s := by
    unfold rauchTrindadeH
    refine continuousOn_const.add (((continuousOn_const.sub hu).mul
      (continuousOn_const.add hu)).div (continuousOn_const.mul
      ((hu.add continuousOn_const).sub continuousOn_const)) fun x hx => ?_)
    have := (hs x hx).2
    positivity
  exact (hX.mul hH).congr fun x hx => rauchTrindadeLHS_eq_of_domain hk (hs x hx)

/-- Feenstra, p. 404 (corrected): the left side of (11.16) is unbounded above on its domain. -/
theorem rauchTrindadeLHS_unbounded {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (M : ℝ) :
    ∃ x, rauchTrindadeDomain γ k x ∧ M ≤ rauchTrindadeLHS γ k x := by
  set R := max M 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hMR : M ≤ R := le_max_left _ _
  rcases lt_or_ge k (1 / 2) with hk2 | hk2
  · -- `u₀ = 1 − 2k + δ` close to the edge of the domain
    set δ := min k (3 * k / (2 * R)) with hδ
    have hδ0 : 0 < δ := lt_min hk (by positivity)
    have hδk : δ ≤ k := min_le_left _ _
    have hδR : δ ≤ 3 * k / (2 * R) := min_le_right _ _
    set u₀ := 1 - 2 * k + δ with hu₀
    have hu₀0 : 0 < u₀ := by linarith
    have hu₀1 : u₀ < 1 := by linarith
    refine ⟨u₀ ^ (-1 / γ), ?_, ?_⟩
    · have hpow : (u₀ ^ (-1 / γ)) ^ (-γ) = u₀ := by
        rw [← Real.rpow_mul hu₀0.le, show -1 / γ * -γ = 1 by field_simp, Real.rpow_one]
      have hx1 : 1 ≤ u₀ ^ (-1 / γ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₀0 hu₀1.le (by
          rw [div_nonpos_iff]; right; exact ⟨by norm_num, hγ.le⟩)
      exact ⟨hx1, by rw [hpow]; linarith⟩
    · have hpow : (u₀ ^ (-1 / γ)) ^ (-γ) = u₀ := by
        rw [← Real.rpow_mul hu₀0.le, show -1 / γ * -γ = 1 by field_simp, Real.rpow_one]
      have hx1 : 1 ≤ u₀ ^ (-1 / γ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₀0 hu₀1.le (by
          rw [div_nonpos_iff]; right; exact ⟨by norm_num, hγ.le⟩)
      have hdom : rauchTrindadeDomain γ k (u₀ ^ (-1 / γ)) := ⟨hx1, by rw [hpow]; linarith⟩
      rw [rauchTrindadeLHS_eq_of_domain hk hdom, hpow]
      have hX : 1 ≤ (u₀ ^ (-1 / γ)) ^ (γ + 1) := Real.one_le_rpow hx1 (by linarith)
      have hH : R ≤ rauchTrindadeH k u₀ := by
        unfold rauchTrindadeH
        rw [show u₀ + 2 * k - 1 = δ by rw [hu₀]; ring, le_div_iff₀ (by positivity)]
        have h1 : k ≤ 1 - u₀ := by linarith
        have h2 : 3 ≤ 3 + u₀ := by linarith
        have h3 : R * (2 * δ) ≤ 3 * k := by
          rw [le_div_iff₀ (by positivity)] at hδR; linarith
        nlinarith
      have hH0 : 0 ≤ rauchTrindadeH k u₀ := by linarith
      nlinarith
  · refine ⟨R, (rauchTrindadeDomain_iff_of_half_le hk2).2 hR1, ?_⟩
    have hdom : rauchTrindadeDomain γ k R := (rauchTrindadeDomain_iff_of_half_le hk2).2 hR1
    rw [rauchTrindadeLHS_eq_of_domain hk hdom]
    have hX : R ≤ R ^ (γ + 1) := by
      conv_lhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have hH0 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ hdom).1
      (rauchTrindade_u_le_one hγ hR1) hdom.2
    have hX0 : 0 ≤ R ^ (γ + 1) := by linarith
    nlinarith

/-- Feenstra, Theorem (Rauch and Trindade 2003) (a), relative wage, p. 404: for `γ, k > 0` and
`L*/L = R ≥ 1` there is exactly one `x = w/w*` in the domain of (11.16) solving (11.16). -/
theorem rauchTrindade_a_ratio {γ k R : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hR : 1 ≤ R) :
    ∃! x, rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = R := by
  obtain ⟨x₀, hx₀, hRx₀⟩ := rauchTrindadeLHS_unbounded hγ hk R
  have hsub : ∀ x ∈ Icc 1 x₀, rauchTrindadeDomain γ k x := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases hx.2.lt_or_eq with h | h
    · have := rauchTrindade_u_strictAnti hγ (lt_of_lt_of_le one_pos hx.1) h
      linarith [hx₀.2]
    · rw [h]; exact hx₀.2
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hx₀.1 (rauchTrindadeLHS_continuousOn hk hsub)
    ⟨by rw [rauchTrindadeLHS_one]; exact hR, hRx₀⟩
  refine ⟨x, ⟨hsub x hx, hfx⟩, fun y hy => ?_⟩
  exact (rauchTrindadeLHS_strictMonoOn hγ hk).injOn hy.1 (hsub x hx) (hy.2.trans hfx.symm)

/-- Feenstra, p. 404 (corrected): for `k < 1/2` the left side of (11.16) tends to infinity as
`w/w*` rises to `x̄ = (1 − 2k)^{−1/γ}`, the edge of its domain where `P = 1`. -/
theorem rauchTrindadeLHS_tendsto_of_lt_half {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hk2 : k < 1 / 2) :
    Tendsto (rauchTrindadeLHS γ k) (𝓝[<] ((1 - 2 * k) ^ (-1 / γ))) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨x₀, hx₀, hM⟩ := rauchTrindadeLHS_unbounded hγ hk M
  have hlt := ((rauchTrindadeDomain_iff_of_lt_half hγ hk2).1 hx₀).2
  filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
  have hdom : rauchTrindadeDomain γ k x :=
    (rauchTrindadeDomain_iff_of_lt_half hγ hk2).2 ⟨hx₀.1.trans hx.1.le, hx.2⟩
  exact hM.trans ((rauchTrindadeLHS_strictMonoOn hγ hk) hx₀ hdom hx.1).le

/-- Feenstra, p. 404: for `k ≥ 1/2` the left side of (11.16) tends to infinity as `w/w* → ∞`
(the printed claim, which holds in this case). -/
theorem rauchTrindadeLHS_tendsto_of_half_le {γ k : ℝ} (hγ : 0 < γ) (hk2 : 1 / 2 ≤ k) :
    Tendsto (rauchTrindadeLHS γ k) atTop atTop := by
  have hk : 0 < k := by linarith
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hdom : rauchTrindadeDomain γ k x := (rauchTrindadeDomain_iff_of_half_le hk2).2 hx
  rw [rauchTrindadeLHS_eq_of_domain hk hdom]
  have hX : x ≤ x ^ (γ + 1) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hH0 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ hdom).1
    (rauchTrindade_u_le_one hγ hx) hdom.2
  simp only [id]
  nlinarith

/-- Feenstra, p. 404, as printed: "the left side of (11.16) approaches infinity as
`(w/w*) → ∞`" (as a formula in `x`). This is false for `k < 1/2`: with `γ = 1`, `k = 1/4`, the
formula is negative for every `x > 2 = x̄` (there `P > 1`), so it does not tend to infinity. -/
theorem rauchTrindadeLHS_printed_false :
    ¬ (∀ γ k : ℝ, 0 < γ → 0 < k → k ≤ 1 → Tendsto (rauchTrindadeLHS γ k) atTop atTop) := by
  intro h
  have hneg : ∀ x : ℝ, 2 < x → rauchTrindadeLHS 1 (1 / 4) x < 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hu : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
    have hu' : x⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ hx0 (by norm_num)]; linarith
    have hu0 : 0 < x⁻¹ := inv_pos.2 hx0
    rw [rauchTrindadeLHS_eq (by norm_num) (by rw [hu]; linarith), hu]
    have hX : 0 < x ^ ((1 : ℝ) + 1) := Real.rpow_pos_of_pos hx0 _
    refine mul_neg_of_pos_of_neg hX ?_
    unfold rauchTrindadeH
    have hD : 2 * (x⁻¹ + 2 * (1 / 4) - 1) < 0 := by linarith
    have : 1 + (1 - x⁻¹) * (3 + x⁻¹) / (2 * (x⁻¹ + 2 * (1 / 4) - 1)) =
        (2 - x⁻¹ ^ 2) / (2 * (x⁻¹ + 2 * (1 / 4) - 1)) := by
      rw [one_add_div hD.ne]; congr 1; ring
    rw [this]
    exact div_neg_of_pos_of_neg (by nlinarith) hD
  have := (h 1 (1 / 4) one_pos (by norm_num) (by norm_num)).eventually (eventually_ge_atTop 0)
  obtain ⟨x, hx⟩ := (this.and (eventually_gt_atTop 2)).exists
  linarith [hneg x hx.2, hx.1]

/-! ### Labour markets (11.14)–(11.16) and the full equilibrium -/

/-- Feenstra, (11.14), p. 403: home labour demand `(1 − P) (−π′(w))/4`, from the home producers
whose international match failed. -/
noncomputable def rauchTrindadeHomeDemand (b γ k w ws : ℝ) : ℝ :=
  (1 - rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws))) * rauchTrindadeLaborDemand b γ w / 4

/-- Feenstra, (11.15), p. 403: foreign labour demand
`(1 − P)(−π′(w*))/4 + (2/k) ∫_{z̄}^{1/2} z (−π′(w*)) dz`. -/
noncomputable def rauchTrindadeForeignDemand (b γ k w ws : ℝ) : ℝ :=
  (1 - rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws))) * rauchTrindadeLaborDemand b γ ws / 4 +
    (2 / k) * ∫ z in rauchTrindadeZbar γ (w / ws)..(1 / 2), z * rauchTrindadeLaborDemand b γ ws

/-- Feenstra, pp. 402–404: a trade equilibrium with international joint ventures: positive wages
with `w ≥ w*` and `P < 1` (the domain of (11.16)), and both labour markets (11.14), (11.15)
clear. -/
def rauchTrindadeEquilibrium (b γ k L Ls w ws : ℝ) : Prop :=
  0 < w ∧ 0 < ws ∧ rauchTrindadeDomain γ k (w / ws) ∧
    rauchTrindadeHomeDemand b γ k w ws = L ∧ rauchTrindadeForeignDemand b γ k w ws = Ls

/-- Closed form of (11.15): foreign demand is `−π′(w*) (1/4 + P(1 + u)/8)`, `u = (w/w*)^{−γ}`. -/
theorem rauchTrindadeForeignDemand_eq {b γ k w ws : ℝ} (hk : k ≠ 0) :
    rauchTrindadeForeignDemand b γ k w ws = rauchTrindadeLaborDemand b γ ws *
      (1 / 4 + rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) * (1 + (w / ws) ^ (-γ)) / 8) := by
  unfold rauchTrindadeForeignDemand
  rw [intervalIntegral.integral_mul_const, rauchTrindade_integral, rauchTrindadeProb_zbar hk]
  field_simp
  ring

/-- Dividing (11.15) by (11.14), p. 404: on the domain, foreign demand equals the left side of
(11.16) times home demand. -/
theorem rauchTrindadeForeignDemand_eq_LHS_mul {b γ k w ws : ℝ} (hk : 0 < k) (hw : 0 < w)
    (hws : 0 < ws) (hdom : rauchTrindadeDomain γ k (w / ws)) :
    rauchTrindadeForeignDemand b γ k w ws =
      rauchTrindadeLHS γ k (w / ws) * rauchTrindadeHomeDemand b γ k w ws := by
  rw [rauchTrindadeForeignDemand_eq hk.ne', rauchTrindadeLHS_eq_of_domain hk hdom,
    rauchTrindadeLaborDemand_ratio b γ hw hws]
  unfold rauchTrindadeHomeDemand rauchTrindadeH
  rw [rauchTrindadeProb_zbar hk.ne']
  have hD := hdom.2.ne'
  have hk0 := hk.ne'
  generalize (w / ws) ^ (-γ) = u at hD ⊢
  field_simp
  ring

/-- Feenstra, (11.16), p. 404: in an equilibrium with `L > 0`, the relative wage solves
`LHS(w/w*) = L*/L`. -/
theorem equation_11_16 {b γ k L Ls w ws : ℝ} (hk : 0 < k) (hL : 0 < L)
    (h : rauchTrindadeEquilibrium b γ k L Ls w ws) : rauchTrindadeLHS γ k (w / ws) = Ls / L := by
  obtain ⟨hw, hws, hdom, hh, hf⟩ := h
  rw [← hf, rauchTrindadeForeignDemand_eq_LHS_mul hk hw hws hdom, hh]
  field_simp

/-- Feenstra, (11.16), p. 404, converse: on the domain, home clearing (11.14) and (11.16) give
foreign clearing (11.15). -/
theorem equation_11_16_converse {b γ k L Ls w ws : ℝ} (hk : 0 < k) (hL : 0 < L) (hw : 0 < w)
    (hws : 0 < ws) (hdom : rauchTrindadeDomain γ k (w / ws))
    (hh : rauchTrindadeHomeDemand b γ k w ws = L) (h16 : rauchTrindadeLHS γ k (w / ws) = Ls / L) :
    rauchTrindadeEquilibrium b γ k L Ls w ws := by
  refine ⟨hw, hws, hdom, hh, ?_⟩
  rw [rauchTrindadeForeignDemand_eq_LHS_mul hk hw hws hdom, hh, h16]
  field_simp

theorem rauchTrindade_one_sub_prob_pos {γ k x : ℝ} (hk : 0 < k) (hdom : rauchTrindadeDomain γ k x) :
    0 < 1 - rauchTrindadeProb k (rauchTrindadeZbar γ x) := by
  rw [rauchTrindadeProb_zbar hk.ne']
  have := hdom.2
  rw [sub_pos, div_lt_one (by positivity)]
  linarith

/-- Feenstra, footnote 22, p. 403: if home labour demand (11.14) equals an endowment `L > 0`
then `P < 1`, i.e. `z̄ > 1/2 − k/2` (otherwise every home producer would match abroad and home
labour demand would be zero). -/
theorem footnote_22 {b γ k L w ws : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hk : 0 < k) (hw : 0 < w)
    (hL : 0 < L) (hh : rauchTrindadeHomeDemand b γ k w ws = L) :
    rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) < 1 ∧
      1 / 2 - k / 2 < rauchTrindadeZbar γ (w / ws) := by
  have hD := rauchTrindadeLaborDemand_pos hb hγ hw
  unfold rauchTrindadeHomeDemand at hh
  have hP : rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) < 1 := by
    by_contra hc
    have : (1 - rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws))) *
        rauchTrindadeLaborDemand b γ w ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) hD.le
    linarith
  refine ⟨hP, ?_⟩
  unfold rauchTrindadeProb at hP
  rw [div_lt_one hk] at hP
  linarith

/-- Feenstra, Theorem (Rauch and Trindade 2003) (a), p. 404: for `b, γ, k > 0` and
`0 < L ≤ L*` there is exactly one trade equilibrium `(w, w*)` with international joint ventures
(with `w ≥ w*` and `P < 1`). -/
theorem rauchTrindade_a {b γ k L Ls : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hk : 0 < k) (hL : 0 < L)
    (hLLs : L ≤ Ls) : ∃! p : ℝ × ℝ, rauchTrindadeEquilibrium b γ k L Ls p.1 p.2 := by
  have hR : 1 ≤ Ls / L := by rw [le_div_iff₀ hL]; linarith
  obtain ⟨x, ⟨hdom, hx⟩, huniq⟩ := rauchTrindade_a_ratio hγ hk hR
  have hx0 := rauchTrindadeDomain_pos hdom
  set A := 1 - rauchTrindadeProb k (rauchTrindadeZbar γ x) with hA
  have hA0 : 0 < A := rauchTrindade_one_sub_prob_pos hk hdom
  have hc : 0 < 4 * L / (A * (γ * b)) := by positivity
  set w := (4 * L / (A * (γ * b))) ^ (-1 / (γ + 1)) with hwdef
  have hw : 0 < w := Real.rpow_pos_of_pos hc _
  have hws : 0 < w / x := div_pos hw hx0
  have hwx : w / (w / x) = x := by field_simp
  have hh : rauchTrindadeHomeDemand b γ k w (w / x) = L := by
    unfold rauchTrindadeHomeDemand rauchTrindadeLaborDemand
    rw [hwx, ← hA, hwdef, rauchTrindade_rpow_solve hc hγ]
    field_simp
  refine ⟨(w, w / x), equation_11_16_converse hk hL hw hws (by rw [hwx]; exact hdom) hh
    (by rw [hwx]; exact hx), ?_⟩
  rintro ⟨w', ws'⟩ he
  have hx' : w' / ws' = x := huniq _ ⟨he.2.2.1, equation_11_16 hk hL he⟩
  obtain ⟨hw', hws', -, hh', -⟩ := he
  have hDw : rauchTrindadeLaborDemand b γ w' = rauchTrindadeLaborDemand b γ w := by
    unfold rauchTrindadeHomeDemand at hh hh'
    rw [hx'] at hh'
    rw [hwx] at hh
    have := hh'.trans hh.symm
    rw [← hA] at this
    field_simp at this
    exact this
  have hww : w' = w := (rauchTrindadeLaborDemand_strictAntiOn hb hγ).injOn hw' hw hDw
  have hwsws : ws' = w / x := by
    rw [← hx', hww] at *
    field_simp
  simp only [Prod.mk.injEq]
  exact ⟨hww, hwsws⟩

/-- Feenstra, p. 403: if `w > w*` in the trade equilibrium (so `P > 0`), home labour demand has
fallen from autarky and the home wage is below its autarky level, `w < w_a`. -/
theorem rauchTrindade_wage_lt_autarky {b γ k L Ls w ws wa : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hk : 0 < k) (h : rauchTrindadeEquilibrium b γ k L Ls w ws) (hx : 1 < w / ws) (hwa : 0 < wa)
    (ha : rauchTrindadeLaborDemand b γ wa / 4 = L) : w < wa := by
  obtain ⟨hw, -, hdom, hh, -⟩ := h
  have hA0 := rauchTrindade_one_sub_prob_pos hk hdom
  have hP0 : 0 < rauchTrindadeProb k (rauchTrindadeZbar γ (w / ws)) := by
    rw [rauchTrindadeProb_zbar hk.ne']
    have := rauchTrindade_u_lt_one hγ hx
    exact div_pos (by linarith) (by positivity)
  have hD := rauchTrindadeLaborDemand_pos hb hγ hw
  unfold rauchTrindadeHomeDemand at hh
  have : rauchTrindadeLaborDemand b γ wa < rauchTrindadeLaborDemand b γ w := by nlinarith
  exact (rauchTrindadeLaborDemand_lt_iff hb hγ hwa hw).1 this

/-! ### Parts (b), (c), (d) -/

/-- On the domain, a solution of (11.16) with `L*/L = R` has `1 − k·4(R − 1)/3 ≤ x^{−γ} ≤ 1`. -/
theorem rauchTrindade_u_bound {γ k R x : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hdom : rauchTrindadeDomain γ k x) (hx : rauchTrindadeLHS γ k x = R) :
    1 - k * (4 * (R - 1) / 3) ≤ x ^ (-γ) ∧ x ^ (-γ) ≤ 1 := by
  obtain ⟨hu0, hu1⟩ := rauchTrindadeDomain_u hγ hdom
  refine ⟨?_, hu1⟩
  rw [rauchTrindadeLHS_eq_of_domain hk hdom] at hx
  have hX : 1 ≤ x ^ (γ + 1) := Real.one_le_rpow hdom.1 (by linarith)
  have hH0 := rauchTrindadeH_nonneg hu0 hu1 hdom.2
  have hHR : rauchTrindadeH k (x ^ (-γ)) ≤ R - 1 := by nlinarith
  have hD := hdom.2
  have hlow : 3 * (1 - x ^ (-γ)) / (4 * k) ≤ rauchTrindadeH k (x ^ (-γ)) := by
    unfold rauchTrindadeH
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : 0 ≤ 1 - x ^ (-γ) := by linarith
    have h2 : 6 * (x ^ (-γ) + 2 * k - 1) ≤ 4 * k * (3 + x ^ (-γ)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]
  have := hlow.trans hHR
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith

/-- Feenstra, Theorem (Rauch and Trindade 2003) (b), p. 404: as the uncertainty `k → 0⁺`, any
solution `w/w*` of (11.16) (in its domain) tends to one: wages equalise. -/
theorem rauchTrindade_b {γ R : ℝ} (hγ : 0 < γ) {xs : ℝ → ℝ}
    (hxs : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs k) ∧ rauchTrindadeLHS γ k (xs k) = R) :
    Tendsto xs (𝓝[>] 0) (𝓝 1) := by
  have hev := hxs.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
  have hu : Tendsto (fun k => xs k ^ (-γ)) (𝓝[>] 0) (𝓝 1) := by
    have hg : Tendsto (fun k : ℝ => 1 - k * (4 * (R - 1) / 3)) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun k : ℝ => 1 - k * (4 * (R - 1) / 3)) (𝓝 0)
          (𝓝 (1 - 0 * (4 * (R - 1) / 3))) :=
        (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with k hk
      exact (rauchTrindade_u_bound hγ hk.2 hk.1.1 hk.1.2).1
    · filter_upwards [hev] with k hk
      exact (rauchTrindade_u_bound hγ hk.2 hk.1.1 hk.1.2).2
  have hc : Tendsto (fun k => (xs k ^ (-γ)) ^ (-1 / γ)) (𝓝[>] 0) (𝓝 1) := by
    have := ((Real.continuousAt_rpow_const 1 (-1 / γ) (Or.inl one_ne_zero)).tendsto).comp hu
    rw [Real.one_rpow] at this
    exact this
  refine hc.congr' ?_
  filter_upwards [hev] with k hk
  have hx0 := rauchTrindadeDomain_pos hk.1.1
  rw [← Real.rpow_mul hx0.le, show -γ * (-1 / γ) = 1 by field_simp, Real.rpow_one]

/-- Feenstra, Theorem (b), p. 404, non-vacuity: for `R ≥ 1` the solutions of (11.16) exist for
every `k > 0` and tend to one as `k → 0⁺`. -/
theorem rauchTrindade_b_exists {γ R : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R) :
    ∃ xs : ℝ → ℝ, (∀ k > 0, rauchTrindadeDomain γ k (xs k) ∧ rauchTrindadeLHS γ k (xs k) = R) ∧
      Tendsto xs (𝓝[>] 0) (𝓝 1) := by
  have h : ∀ k : ℝ, ∃ x, 0 < k → rauchTrindadeDomain γ k x ∧ rauchTrindadeLHS γ k x = R := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨x, hx, -⟩ := rauchTrindade_a_ratio hγ hk hR
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose xs hxs using h
  refine ⟨xs, fun k hk => hxs k hk, rauchTrindade_b (R := R) hγ ?_⟩
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact hxs k hk

/-- Feenstra, Theorem (Rauch and Trindade 2003) (c), relative wage, p. 404: with `L < L*`, the
equilibrium relative wage `w/w*` is strictly increasing in the uncertainty `k`. -/
theorem rauchTrindade_c_ratio {γ k₁ k₂ R x₁ x₂ : ℝ} (hγ : 0 < γ) (hk₁ : 0 < k₁) (hk : k₁ < k₂)
    (hR : 1 < R) (h₁ : rauchTrindadeDomain γ k₁ x₁ ∧ rauchTrindadeLHS γ k₁ x₁ = R)
    (h₂ : rauchTrindadeDomain γ k₂ x₂ ∧ rauchTrindadeLHS γ k₂ x₂ = R) : x₁ < x₂ := by
  have hk₂ : 0 < k₂ := by linarith
  have hx1 : 1 < x₁ := by
    rcases h₁.1.1.lt_or_eq with h | h
    · exact h
    · have := h₁.2; rw [← h, rauchTrindadeLHS_one] at this; linarith
  obtain ⟨hu0, -⟩ := rauchTrindadeDomain_u hγ h₁.1
  have hu1 := rauchTrindade_u_lt_one hγ hx1
  have hdom12 : rauchTrindadeDomain γ k₂ x₁ := ⟨h₁.1.1, by linarith [h₁.1.2]⟩
  have hlt : rauchTrindadeLHS γ k₂ x₁ < rauchTrindadeLHS γ k₁ x₁ := by
    rw [rauchTrindadeLHS_eq_of_domain hk₂ hdom12, rauchTrindadeLHS_eq_of_domain hk₁ h₁.1]
    have hX : 0 < x₁ ^ (γ + 1) := Real.rpow_pos_of_pos (by linarith) _
    have := rauchTrindadeH_strictAnti_k hu0 hu1 h₁.1.2 hk
    nlinarith
  rw [h₁.2, ← h₂.2] at hlt
  exact ((rauchTrindadeLHS_strictMonoOn hγ hk₂).lt_iff_lt hdom12 h₂.1).1 hlt

/-- `x^{γ+1} x^{−γ} = x`. -/
theorem rauchTrindade_X_mul_u {γ x : ℝ} (hx : 0 < x) : x ^ (γ + 1) * x ^ (-γ) = x := by
  rw [← Real.rpow_add hx, show γ + 1 + -γ = 1 by ring, Real.rpow_one]

/-- Feenstra, Theorem (Rauch and Trindade 2003) (c), p. 404: with `L < L*`, raising the
uncertainty from `k₁` to `k₂` raises the home wage and lowers the foreign wage:
`w(k₁) < w(k₂)` and `w*(k₂) < w*(k₁)` (the monotone form of `dw/dk > 0`, `dw*/dk < 0`). -/
theorem rauchTrindade_c {b γ k₁ k₂ L Ls w₁ ws₁ w₂ ws₂ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hL : 0 < L) (hLLs : L < Ls)
    (h₁ : rauchTrindadeEquilibrium b γ k₁ L Ls w₁ ws₁)
    (h₂ : rauchTrindadeEquilibrium b γ k₂ L Ls w₂ ws₂) : w₁ < w₂ ∧ ws₂ < ws₁ := by
  have hk₂ : 0 < k₂ := by linarith
  have hR : 1 < Ls / L := by rw [lt_div_iff₀ hL]; linarith
  have e₁ := equation_11_16 hk₁ hL h₁
  have e₂ := equation_11_16 hk₂ hL h₂
  obtain ⟨hw₁, hws₁, hd₁, hh₁, hf₁⟩ := h₁
  obtain ⟨hw₂, hws₂, hd₂, hh₂, hf₂⟩ := h₂
  have hx12 := rauchTrindade_c_ratio hγ hk₁ hk hR ⟨hd₁, e₁⟩ ⟨hd₂, e₂⟩
  set x₁ := w₁ / ws₁ with hx₁
  set x₂ := w₂ / ws₂ with hx₂
  have hx1p := rauchTrindadeDomain_pos hd₁
  have hx2p := rauchTrindadeDomain_pos hd₂
  set u₁ := x₁ ^ (-γ) with hu₁
  set u₂ := x₂ ^ (-γ) with hu₂
  have hu12 : u₂ < u₁ := rauchTrindade_u_strictAnti hγ hx1p hx12
  obtain ⟨hu10, hu11⟩ := rauchTrindadeDomain_u hγ hd₁
  obtain ⟨hu20, hu21⟩ := rauchTrindadeDomain_u hγ hd₂
  set P₁ := rauchTrindadeProb k₁ (rauchTrindadeZbar γ x₁) with hP₁
  set P₂ := rauchTrindadeProb k₂ (rauchTrindadeZbar γ x₂) with hP₂
  have hP₁e : P₁ = (1 - u₁) / (2 * k₁) := rauchTrindadeProb_zbar hk₁.ne'
  have hP₂e : P₂ = (1 - u₂) / (2 * k₂) := rauchTrindadeProb_zbar hk₂.ne'
  have hA₁ : 0 < 1 - P₁ := rauchTrindade_one_sub_prob_pos hk₁ hd₁
  have hA₂ : 0 < 1 - P₂ := rauchTrindade_one_sub_prob_pos hk₂ hd₂
  have hP₁0 : 0 ≤ P₁ := by rw [hP₁e]; exact div_nonneg (by linarith) (by linarith)
  have hP₂0 : 0 ≤ P₂ := by rw [hP₂e]; exact div_nonneg (by linarith) (by linarith)
  -- `H = (P/(1 − P)) (3 + u)/2`
  have hH : ∀ {k u P : ℝ}, 0 < k → 0 < u + 2 * k - 1 → P = (1 - u) / (2 * k) →
      rauchTrindadeH k u = P / (1 - P) * (3 + u) / 2 := by
    intro k u P hk hD hP
    unfold rauchTrindadeH
    rw [hP]
    have : 1 - (1 - u) / (2 * k) = (u + 2 * k - 1) / (2 * k) := by field_simp; ring
    rw [this]
    field_simp
  have hR₁ := e₁
  have hR₂ := e₂
  rw [rauchTrindadeLHS_eq_of_domain hk₁ hd₁, hH hk₁ hd₁.2 hP₁e] at hR₁
  rw [rauchTrindadeLHS_eq_of_domain hk₂ hd₂, hH hk₂ hd₂.2 hP₂e] at hR₂
  have hXu₁ := rauchTrindade_X_mul_u (γ := γ) hx1p
  have hXu₂ := rauchTrindade_X_mul_u (γ := γ) hx2p
  have hX12 : x₁ ^ (γ + 1) < x₂ ^ (γ + 1) := Real.rpow_lt_rpow hx1p.le hx12 (by linarith)
  have hX1 : 0 < x₁ ^ (γ + 1) := Real.rpow_pos_of_pos hx1p _
  -- the probability of success falls with `k`
  have hPP : P₂ < P₁ := by
    by_contra hc
    have hc' : P₁ ≤ P₂ := not_lt.1 hc
    set c₁ := P₁ / (1 - P₁)
    set c₂ := P₂ / (1 - P₂)
    have hc12 : c₁ ≤ c₂ := by
      rw [div_le_div_iff₀ hA₁ hA₂]; nlinarith
    have hc10 : 0 ≤ c₁ := div_nonneg hP₁0 hA₁.le
    have hlhs : x₁ ^ (γ + 1) * (1 + c₁ * (3 + u₁) / 2) =
        x₁ ^ (γ + 1) + 3 / 2 * (c₁ * x₁ ^ (γ + 1)) + c₁ * (x₁ ^ (γ + 1) * u₁) / 2 := by ring
    have hrhs : x₂ ^ (γ + 1) * (1 + c₂ * (3 + u₂) / 2) =
        x₂ ^ (γ + 1) + 3 / 2 * (c₂ * x₂ ^ (γ + 1)) + c₂ * (x₂ ^ (γ + 1) * u₂) / 2 := by ring
    rw [hXu₁] at hlhs
    rw [hXu₂] at hrhs
    have ha : c₁ * x₁ ^ (γ + 1) ≤ c₂ * x₂ ^ (γ + 1) :=
      mul_le_mul hc12 hX12.le hX1.le (hc10.trans hc12)
    have hb' : c₁ * x₁ ≤ c₂ * x₂ := mul_le_mul hc12 hx12.le hx1p.le (hc10.trans hc12)
    have : x₁ ^ (γ + 1) * (1 + c₁ * (3 + u₁) / 2) < x₂ ^ (γ + 1) * (1 + c₂ * (3 + u₂) / 2) := by
      rw [hlhs, hrhs]; linarith
    rw [hR₁, hR₂] at this
    exact lt_irrefl _ this
  have hD₁ := rauchTrindadeLaborDemand_pos hb hγ hw₁
  have hD₂ := rauchTrindadeLaborDemand_pos hb hγ hw₂
  have hDs₁ := rauchTrindadeLaborDemand_pos hb hγ hws₁
  have hDs₂ := rauchTrindadeLaborDemand_pos hb hγ hws₂
  constructor
  · unfold rauchTrindadeHomeDemand at hh₁ hh₂
    rw [← hx₁, ← hP₁] at hh₁
    rw [← hx₂, ← hP₂] at hh₂
    have : rauchTrindadeLaborDemand b γ w₂ < rauchTrindadeLaborDemand b γ w₁ := by
      by_contra hc
      have h' := not_lt.1 hc
      have : (1 - P₁) * rauchTrindadeLaborDemand b γ w₁ <
          (1 - P₂) * rauchTrindadeLaborDemand b γ w₂ :=
        calc (1 - P₁) * rauchTrindadeLaborDemand b γ w₁
            < (1 - P₂) * rauchTrindadeLaborDemand b γ w₁ :=
              mul_lt_mul_of_pos_right (by linarith) hD₁
          _ ≤ (1 - P₂) * rauchTrindadeLaborDemand b γ w₂ :=
              mul_le_mul_of_nonneg_left h' hA₂.le
      linarith
    exact (rauchTrindadeLaborDemand_lt_iff hb hγ hw₂ hw₁).1 this
  · rw [rauchTrindadeForeignDemand_eq hk₁.ne', ← hx₁, ← hP₁, ← hu₁] at hf₁
    rw [rauchTrindadeForeignDemand_eq hk₂.ne', ← hx₂, ← hP₂, ← hu₂] at hf₂
    have hB : P₂ * (1 + u₂) < P₁ * (1 + u₁) :=
      calc P₂ * (1 + u₂) < P₁ * (1 + u₂) := mul_lt_mul_of_pos_right hPP (by linarith)
        _ ≤ P₁ * (1 + u₁) := mul_le_mul_of_nonneg_left (by linarith) hP₁0
    have hB2 : 0 < 1 / 4 + P₂ * (1 + u₂) / 8 := by
      have : 0 ≤ P₂ * (1 + u₂) := mul_nonneg hP₂0 (by linarith)
      linarith
    have : rauchTrindadeLaborDemand b γ ws₁ < rauchTrindadeLaborDemand b γ ws₂ := by
      by_contra hc
      have h' := not_lt.1 hc
      have : rauchTrindadeLaborDemand b γ ws₂ * (1 / 4 + P₂ * (1 + u₂) / 8) <
          rauchTrindadeLaborDemand b γ ws₁ * (1 / 4 + P₁ * (1 + u₁) / 8) :=
        calc rauchTrindadeLaborDemand b γ ws₂ * (1 / 4 + P₂ * (1 + u₂) / 8)
            ≤ rauchTrindadeLaborDemand b γ ws₁ * (1 / 4 + P₂ * (1 + u₂) / 8) :=
              mul_le_mul_of_nonneg_right h' hB2.le
          _ < rauchTrindadeLaborDemand b γ ws₁ * (1 / 4 + P₁ * (1 + u₁) / 8) :=
              mul_lt_mul_of_pos_left (by linarith) hDs₁
      linarith
    exact (rauchTrindadeLaborDemand_lt_iff hb hγ hws₁ hws₂).1 this

/-- Feenstra, Theorem (Rauch and Trindade 2003) (d), arc form, p. 404: for solutions
`x₁, x₂` of (11.16) at `1 ≤ R₁ ≤ R₂` (same `k`), `0 ≤ ln x₂ − ln x₁ ≤ (ln R₂ − ln R₁)/(1 + γ)`:
the elasticity of `w/w*` in `L*/L` is at most `1/(1 + γ)`. -/
theorem rauchTrindade_d {γ k R₁ R₂ x₁ x₂ : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hR12 : R₁ ≤ R₂)
    (h₁ : rauchTrindadeDomain γ k x₁ ∧ rauchTrindadeLHS γ k x₁ = R₁)
    (h₂ : rauchTrindadeDomain γ k x₂ ∧ rauchTrindadeLHS γ k x₂ = R₂) :
    0 ≤ Real.log x₂ - Real.log x₁ ∧
      Real.log x₂ - Real.log x₁ ≤ (Real.log R₂ - Real.log R₁) / (1 + γ) := by
  have hmono := rauchTrindadeLHS_strictMonoOn hγ hk
  have hx12 : x₁ ≤ x₂ := by
    by_contra hc
    have := hmono h₂.1 h₁.1 (not_le.1 hc)
    rw [h₁.2, h₂.2] at this; linarith
  have hx1 := rauchTrindadeDomain_pos h₁.1
  have hx2 := rauchTrindadeDomain_pos h₂.1
  have hH : rauchTrindadeH k (x₁ ^ (-γ)) ≤ rauchTrindadeH k (x₂ ^ (-γ)) := by
    rcases hx12.lt_or_eq with h | h
    · exact (rauchTrindadeH_strictAnti (rauchTrindadeDomain_u hγ h₂.1).1 h₂.1.2
        (rauchTrindade_u_strictAnti hγ hx1 h) (rauchTrindade_u_le_one hγ h₁.1.1)).le
    · rw [h]
  have hH1 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ h₁.1).1
    (rauchTrindade_u_le_one hγ h₁.1.1) h₁.1.2
  have hlog : ∀ x, rauchTrindadeDomain γ k x → Real.log (rauchTrindadeLHS γ k x) =
      (γ + 1) * Real.log x + Real.log (1 + rauchTrindadeH k (x ^ (-γ))) := by
    intro x hx
    have hx0 := rauchTrindadeDomain_pos hx
    have hH0 := rauchTrindadeH_nonneg (rauchTrindadeDomain_u hγ hx).1
      (rauchTrindade_u_le_one hγ hx.1) hx.2
    rw [rauchTrindadeLHS_eq_of_domain hk hx, Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
      (by linarith), Real.log_rpow hx0]
  have l1 := hlog x₁ h₁.1
  have l2 := hlog x₂ h₂.1
  rw [h₁.2] at l1
  rw [h₂.2] at l2
  have hlogH : Real.log (1 + rauchTrindadeH k (x₁ ^ (-γ))) ≤
      Real.log (1 + rauchTrindadeH k (x₂ ^ (-γ))) :=
    Real.log_le_log (by linarith) (by linarith)
  refine ⟨by linarith [Real.log_le_log hx1 hx12], ?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Feenstra, Theorem (d), derivative form, p. 404: if `xs(R)` solves (11.16) for every
`R ≥ 1` and `s ↦ ln xs(e^s)` has derivative `ε` at `s₀ ≥ 0`, then `0 ≤ ε ≤ 1/(1 + γ)`. -/
theorem rauchTrindade_d_deriv {γ k ε s₀ : ℝ} (hγ : 0 < γ) (hk : 0 < k) {xs : ℝ → ℝ}
    (hxs : ∀ R, 1 ≤ R → rauchTrindadeDomain γ k (xs R) ∧ rauchTrindadeLHS γ k (xs R) = R)
    (hs₀ : 0 ≤ s₀) (hd : HasDerivAt (fun s => Real.log (xs (Real.exp s))) ε s₀) :
    0 ≤ ε ∧ ε ≤ 1 / (1 + γ) := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono s₀ (fun s (hs : s ∈ Ioi s₀) => (Set.mem_Ioi.1 hs).ne'))
  have hb : ∀ s, s₀ < s → 0 ≤ slope (fun s => Real.log (xs (Real.exp s))) s₀ s ∧
      slope (fun s => Real.log (xs (Real.exp s))) s₀ s ≤ 1 / (1 + γ) := by
    intro s hs
    have h0 : 1 ≤ Real.exp s₀ := Real.one_le_exp hs₀
    have h1 : 1 ≤ Real.exp s := Real.one_le_exp (by linarith)
    obtain ⟨d1, d2⟩ := rauchTrindade_d hγ hk (Real.exp_le_exp.2 hs.le) (hxs _ h0) (hxs _ h1)
    rw [Real.log_exp, Real.log_exp] at d2
    rw [slope_def_field]
    have hss : 0 < s - s₀ := by linarith
    constructor
    · exact div_nonneg d1 hss.le
    · rw [div_le_iff₀ hss]
      calc Real.log (xs (Real.exp s)) - Real.log (xs (Real.exp s₀)) ≤ (s - s₀) / (1 + γ) := d2
        _ = 1 / (1 + γ) * (s - s₀) := by ring
  have hev : ∀ᶠ s in 𝓝[>] s₀, 0 ≤ slope (fun s => Real.log (xs (Real.exp s))) s₀ s ∧
      slope (fun s => Real.log (xs (Real.exp s))) s₀ s ≤ 1 / (1 + γ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hb s hs
  exact ⟨ge_of_tendsto ht (hev.mono fun _ h => h.1), le_of_tendsto ht (hev.mono fun _ h => h.2)⟩

/-- Feenstra, p. 405: holding `z̄` (and so `P` and the bracket `C` in (11.16)) fixed,
`x^{γ+1} C = L*/L` gives `ln x = (ln(L*/L) − ln C)/(1 + γ)`, elasticity exactly `1/(1 + γ)`. -/
theorem rauchTrindade_d_fixedZbar {γ C R x : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hx : 0 < x)
    (h : x ^ (γ + 1) * C = R) : Real.log x = (Real.log R - Real.log C) / (1 + γ) := by
  rw [← h, Real.log_mul (Real.rpow_pos_of_pos hx _).ne' hC.ne', Real.log_rpow hx]
  field_simp
  ring

/-- Feenstra, Theorem (d), limit, p. 404: for fixed `1 ≤ R₁ < R₂` the arc elasticity
`(ln x₂ − ln x₁)/(ln R₂ − ln R₁)` of the solutions of (11.16) tends to `0` as `k → 0⁺`
(complete integration of labour markets in the limit). -/
theorem rauchTrindade_d_limit {γ R₁ R₂ : ℝ} (hγ : 0 < γ) {xs₁ xs₂ : ℝ → ℝ}
    (h₁ : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs₁ k) ∧ rauchTrindadeLHS γ k (xs₁ k) = R₁)
    (h₂ : ∀ᶠ k in 𝓝[>] 0, rauchTrindadeDomain γ k (xs₂ k) ∧ rauchTrindadeLHS γ k (xs₂ k) = R₂) :
    Tendsto (fun k => (Real.log (xs₂ k) - Real.log (xs₁ k)) / (Real.log R₂ - Real.log R₁))
      (𝓝[>] 0) (𝓝 0) := by
  have t₁ := ((Real.continuousAt_log one_ne_zero).tendsto).comp (rauchTrindade_b hγ h₁)
  have t₂ := ((Real.continuousAt_log one_ne_zero).tendsto).comp (rauchTrindade_b hγ h₂)
  rw [Real.log_one] at t₁ t₂
  simpa using (t₂.sub t₁).div_const (Real.log R₂ - Real.log R₁)

end Feenstra.Multinationals
