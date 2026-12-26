/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.ProtectionForSale

/-!
# Endogenous lobbies (Feenstra, Chapter 9, pp. 311–315)

Mitra's (1999) extension of protection for sale with lobby formation.

* under symmetry (`H_j = h` in every industry), `λ_o = λ_k n_o` with `λ_k = H/L` and
  `n_o = N_o/N`, and the organised share of owners is `N_o/N` (`lobby_lambda_symmetric`,
  `lobby_ownerShare_symmetric`);
* (9.17), the tariff formula (9.15) with `λ_o = λ_k n_o` (`equation_9_17`);
* (9.18), `d(t_j/p_j)/d(λ_k n_o) = ((α + δ_j)/(α + λ_k n_o)²)(y_j/m_j)(m_j′ p_j/m_j)⁻¹`
  (`equation_9_18`), negative for imports and exports alike (`equation_9_18_neg`, via
  `lobby_elasticityTerm_neg`);
* (9.19) and (9.20), gross and net benefits of forming a lobby (`lobbyGrossBenefit`,
  `lobbyNetBenefit`), with `ΔW > 0` when protection raises the organised price above the
  unorganised one (`lobbyGrossBenefit_pos`);
* the lobby-formation equilibrium `NB(n_o λ_k) = C(n_o)` with `NB` strictly decreasing (Mitra's
  result, a hypothesis here as in the book): with rising costs `C′ > 0` a fall in `λ_k` raises the
  number of lobbies but lowers `n_o λ_k` (`lobby_mitra_increasingCost`, Figure 9.1); with
  constant costs `n_o λ_k` is unchanged (`lobby_mitra_constantCost`, Figure 9.2); instances
  `lobby_mitra_increasingCost_instance`, `lobby_mitra_constantCost_instance`.
-/

namespace Feenstra.PoliticalEconomy

open Finset

/-- Feenstra, p. 311: with the same number `h` of owners in every industry, the share of the
population owning capital in organised industries is `λ_o = λ_k n_o`, where `λ_k = H/L` and
`n_o = N_o/N`. -/
theorem lobby_lambda_symmetric {ι : Type*} [Fintype ι] [Nonempty ι] (Jo : Finset ι)
    {H : ι → ℝ} {h L : ℝ} (hH : ∀ i, H i = h) :
    ∑ j ∈ Jo, H j / L = (∑ i, H i) / L * (Jo.card / Fintype.card ι) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [hH, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Feenstra, p. 311: under symmetry with `h ≠ 0`, the share of capital owners who are organised
is the share of organised industries: `Σ_{J_o} H_j/H = N_o/N`. -/
theorem lobby_ownerShare_symmetric {ι : Type*} [Fintype ι] [Nonempty ι] (Jo : Finset ι)
    {H : ι → ℝ} {h : ℝ} (hh : h ≠ 0) (hH : ∀ i, H i = h) :
    ∑ j ∈ Jo, H j / ∑ i, H i = Jo.card / Fintype.card ι := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [hH, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Feenstra, (9.17), p. 311: substituting `λ_o = λ_k n_o` into (9.15) (the book cites (9.16)),
the first-order condition is equivalent to
`t_j/p_j = −((δ_j − λ_k n_o)/(α + λ_k n_o)) (y_j/m_j) (m_j′ p_j/m_j)⁻¹`. -/
theorem equation_9_17 {y m m' p t δ lamk no α : ℝ} (hα : α + lamk * no ≠ 0) (hm : m ≠ 0)
    (hm' : m' ≠ 0) (hp : p ≠ 0) :
    y * (δ - lamk * no) + (α + lamk * no) * t * m' = 0 ↔
      t / p = -((δ - lamk * no) / (α + lamk * no)) * (y / m) * (m' * p / m)⁻¹ :=
  equation_9_15 hα hm hm' hp

/-- Feenstra, (9.18), p. 311: holding the output/import ratio and the elasticity fixed, the
derivative of (9.17) in `x = λ_k n_o` is `((α + δ)/(α + x)²) (y/m)(m′p/m)⁻¹`. -/
theorem equation_9_18 {δ α x₀ c : ℝ} (hα : α + x₀ ≠ 0) :
    HasDerivAt (fun x => -((δ - x) / (α + x)) * c) ((α + δ) / (α + x₀) ^ 2 * c) x₀ := by
  have h := ((((hasDerivAt_const x₀ δ).sub (hasDerivAt_id' x₀)).div
    ((hasDerivAt_id' x₀).const_add α) hα).neg).mul_const c
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- Feenstra, p. 312: the term `(y/m)(m′p/m)⁻¹` equals `y/(m′p)`, so it is negative whenever
`y > 0`, `p > 0` and `m′ < 0`, for imports (`m > 0`) and exports (`m < 0`) alike. -/
theorem lobby_elasticityTerm_neg {y m m' p : ℝ} (hy : 0 < y) (hm : m ≠ 0) (hm' : m' < 0)
    (hp : 0 < p) : y / m * (m' * p / m)⁻¹ < 0 := by
  have e : y / m * (m' * p / m)⁻¹ = y / (m' * p) := by
    rw [inv_div]
    field_simp
  rw [e]
  exact div_neg_of_pos_of_neg hy (mul_neg_of_neg_of_pos hm' hp)

/-- Feenstra, (9.18), p. 311: with `α + δ > 0`, a rise in `λ_k n_o` lowers `t_j/p_j` in every
industry. -/
theorem equation_9_18_neg {y m m' p δ α x₀ : ℝ} (hy : 0 < y) (hm : m ≠ 0) (hm' : m' < 0)
    (hp : 0 < p) (hαδ : 0 < α + δ) (hα : α + x₀ ≠ 0) :
    (α + δ) / (α + x₀) ^ 2 * (y / m * (m' * p / m)⁻¹) < 0 :=
  mul_neg_of_pos_of_neg (div_pos hαδ (by positivity)) (lobby_elasticityTerm_neg hy hm hm' hp)

/-- Feenstra, (9.19), p. 312: the gross benefit of organising, `ΔW = π(p_o) − π(p_u)`, with world
prices normalised to one, `p_o = 1 + t_o` and `p_u = 1 + t_u` (functions of `x = n_o λ_k`). -/
def lobbyGrossBenefit (π tOrg tu : ℝ → ℝ) (x : ℝ) : ℝ := π (1 + tOrg x) - π (1 + tu x)

/-- Feenstra, (9.20), p. 312: net benefits `NB = ΔW − R_o`, subtracting the contribution `R_o`. -/
def lobbyNetBenefit (π tOrg tu Ro : ℝ → ℝ) (x : ℝ) : ℝ := lobbyGrossBenefit π tOrg tu x - Ro x

/-- Feenstra, p. 313: if the return `π` to the specific factor is strictly increasing and the
organised industry gets the higher policy, `t_u < t_o`, the gross benefit is positive. -/
theorem lobbyGrossBenefit_pos {π tOrg tu : ℝ → ℝ} {x : ℝ} (hπ : StrictMono π)
    (ht : tu x < tOrg x) :
    0 < lobbyGrossBenefit π tOrg tu x := by
  simp only [lobbyGrossBenefit]
  linarith [hπ (show 1 + tu x < 1 + tOrg x by linarith)]

/-- Feenstra, pp. 313–314 and Figure 9.1 (Mitra 1999): lobbies form until net benefits equal the
cost of organising, `NB(n_o λ_k) = C(n_o)`. With `NB` strictly decreasing and `C` strictly
increasing, a fall in `λ_k` (from `λ` to `λ' ≥ 0`, a more unequal distribution) raises the number
of lobbies, `n_o < n_o′`, but less than proportionally: `n_o′ λ' < n_o λ`, so protection (9.17)
rises. -/
theorem lobby_mitra_increasingCost {NB C : ℝ → ℝ} (hNB : StrictAnti NB) (hC : StrictMono C)
    {lam lam' n n' : ℝ} (hlam : lam' < lam) (hlam' : 0 ≤ lam') (hn : 0 < n)
    (heq : NB (n * lam) = C n) (heq' : NB (n' * lam') = C n') :
    n' * lam' < n * lam ∧ n < n' := by
  have h1 : n' * lam' < n * lam := by
    by_contra hc
    rw [not_lt] at hc
    have hNBle : NB (n' * lam') ≤ NB (n * lam) := hNB.antitone hc
    rw [heq, heq'] at hNBle
    have hnn : n' ≤ n := hC.le_iff_le.1 hNBle
    nlinarith
  refine ⟨h1, ?_⟩
  have hgt : NB (n * lam) < NB (n' * lam') := hNB h1
  rw [heq, heq'] at hgt
  exact hC.lt_iff_lt.1 hgt

/-- Feenstra, p. 314 and Figure 9.2 (Mitra 1999): with a constant cost of organising, the
equilibrium `NB(n_o λ_k) = C` pins down `n_o λ_k`; a fall in `λ_k` is exactly offset by entry of
lobbies, leaving `n_o λ_k` and hence protection unchanged. -/
theorem lobby_mitra_constantCost {NB : ℝ → ℝ} (hNB : StrictAnti NB) {c lam lam' n n' : ℝ}
    (heq : NB (n * lam) = c) (heq' : NB (n' * lam') = c) : n' * lam' = n * lam :=
  hNB.injective (heq'.trans heq.symm)

/-- Non-vacuity of `lobby_mitra_increasingCost`: with `NB(x) = 1 − x` and `C(n) = n`, the
equilibrium is `n_o = 1/(1 + λ_k)`; at `λ_k = 1` it is `n_o = 1/2`, and at `λ_k = 1/2` it is
`n_o = 2/3`, with `n_o λ_k` falling from `1/2` to `1/3`. -/
theorem lobby_mitra_increasingCost_instance :
    (2 / 3 : ℝ) * (1 / 2) < 1 / 2 * 1 ∧ (1 / 2 : ℝ) < 2 / 3 :=
  lobby_mitra_increasingCost (NB := fun x => 1 - x) (C := fun n => n)
    (fun a b hab => by simp only; linarith) (fun a b hab => hab) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity of `lobby_mitra_constantCost`: with `NB(x) = 1 − x` and `C = 1/4`, the equilibria
`n_o = 3/4` at `λ_k = 1` and `n_o = 3/2` at `λ_k = 1/2` have the same `n_o λ_k = 3/4`. -/
theorem lobby_mitra_constantCost_instance : (3 / 2 : ℝ) * (1 / 2) = 3 / 4 * 1 :=
  lobby_mitra_constantCost (NB := fun x => 1 - x) (c := 1 / 4)
    (fun a b hab => by simp only; linarith) (by norm_num) (by norm_num)

end Feenstra.PoliticalEconomy
