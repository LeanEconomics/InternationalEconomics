/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.Krugman
import FeenstraGravityIncreasingReturns.CESMonopolisticCompetition
import FeenstraGravityIncreasingReturns.BorderEffects
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chapter 5 problems

Feenstra, *Advanced International Trade* (2004), Chapter 5, Problems 5.1–5.4, pp. 171–173.

* **5.1**: with `v(0) = 0`, `v` increasing and strictly concave, fixed income and equal prices,
  the best utility with `N` goods is the symmetric one (`problem_5_1_symmetric`, by Jensen), and it
  rises strictly with `N` (`problem_5_1`, by the strictly decreasing slope `v(c)/c`).
* **5.2**: two-good CES `c₁^θ + c₂^θ`, `θ = (σ−1)/σ`: the demands `cᵢ = pᵢ^{−σ}I/Σₖpₖ^{1−σ}`
  maximise utility (`problem_5_2_c`, from `equation_5_24`); relative demand `(p₁/p₂)^{−σ}`
  (`problem_5_2_a`); elasticity of substitution `σ = 1/(1−θ)` (`problem_5_2_b`); own-price
  elasticity `−σ + (σ−1)s₁`, which tends to `−σ` as the share `s₁ → 0` (`problem_5_2_d`).
* **5.3**: fixed costs `αc₁(w,r)` in the proportions of marginal cost: zero profit gives firm
  output `(σ−1)α` and price `p₁ = (σ/(σ−1))c₁(w,r)` (`problem_5_3_price`), so with unit-input
  coefficients Stolper–Samuelson (`problem_5_3_a`) and Rybczynski for the output index
  `N(α + y)` (`problem_5_3_b`) hold. With fixed costs in different proportions the price is still
  the markup over marginal cost, but firm output `(σ−1)FC/MC` varies with factor prices
  (`problem_5_3_c`, `problem_5_3_c_example`).
* **5.4**: the symmetric translog (5.51)–(5.52): homogeneity of degree one
  (`problem_5_4_a`), shares `sᵢ = 1/N + Σⱼbᵢⱼ ln pⱼ` as log-derivatives (`problem_5_4_b`), the
  demand elasticity `η = 1 − bᵢᵢ/sᵢ = 1 + γ(N−1)/(Nsᵢ)` at fixed income (`problem_5_4_c`), and the
  markup `η/(η−1) = 1 + Nsᵢ/(γ(N−1))`, increasing in rivals' prices (`problem_5_4_d`).

The empirical exercises (STATA gravity regressions on Table 5.2 data) are not formalised.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Set Filter Topology TIO.Monopoly

/-! ### Problem 5.1 -/

/-- Feenstra, Problem 5.1, p. 171, part one: with `v` concave and nondecreasing on `[0, ∞)`,
equal prices `p > 0` and income `I`, any affordable bundle of `N ≥ 1` goods gives utility (5.1) at
most `N v(I/(pN))`, the utility of the symmetric bundle. -/
theorem problem_5_1_symmetric {N : ℕ} (hN : 0 < N) {v : ℝ → ℝ} (hv : ConcaveOn ℝ (Ici 0) v)
    (hmono : MonotoneOn v (Ici 0)) {p I : ℝ} (hp : 0 < p) (hI : 0 ≤ I) (c : Fin N → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hbud : ∑ i, p * c i ≤ I) :
    krugmanUtility v c ≤ N * v (I / (p * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hJ := hv.le_map_sum (t := univ) (w := fun _ => 1 / (N : ℝ)) (p := c)
    (fun _ _ => by positivity) hw (fun i _ => hc i)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hsum : ∑ i, c i ≤ I / p := by
    rw [le_div_iff₀ hp, mul_comm, mul_sum]; exact hbud
  have hmem : 1 / (N : ℝ) * ∑ i, c i ∈ Ici (0 : ℝ) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => hc i)
  have hmem' : I / (p * N) ∈ Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ I / (p * N)
    positivity
  have hle : 1 / (N : ℝ) * ∑ i, c i ≤ I / (p * N) := by
    rw [show I / (p * N) = 1 / (N : ℝ) * (I / p) by field_simp]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have h2 := hmono hmem hmem' hle
  rw [krugmanUtility]
  have h3 : 1 / (N : ℝ) * ∑ i, v (c i) ≤ v (I / (p * N)) := le_trans hJ h2
  rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 1 / N)] at h3
  calc ∑ i, v (c i) ≤ v (I / (p * N)) / (1 / N) := h3
    _ = N * v (I / (p * N)) := by field_simp

/-- Feenstra, Problem 5.1, p. 171: with `v(0) = 0` and `v` strictly concave on `[0, ∞)`, and
real income `y = I/p > 0`, the symmetric utility `N v(y/N)` is strictly increasing in the number
of goods: `N v(y/N) < M v(y/M)` for `0 < N < M`. -/
theorem problem_5_1 {v : ℝ → ℝ} (hv : StrictConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0) {y N M : ℝ}
    (hy : 0 < y) (hN : 0 < N) (hNM : N < M) : N * v (y / N) < M * v (y / M) := by
  have hM : 0 < M := lt_trans hN hNM
  have hx : y / M < y / N := div_lt_div_of_pos_left hy hN hNM
  have hxpos : 0 < y / M := div_pos hy hM
  have key := hv.secant_strict_mono (a := 0) (x := y / M) (y := y / N) (mem_Ici.2 le_rfl)
    hxpos.le (div_pos hy hN).le hxpos.ne' (div_pos hy hN).ne' hx
  simp only [h0, sub_zero] at key
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_lt_div_iff_of_pos_right hy] at key
  linarith [key]

/-- Feenstra, Problem 5.1, p. 171, conclusion: under the hypotheses of both parts, with
`N ≥ 1` goods and income `I > 0`, every affordable bundle of `N` goods is strictly worse than the
symmetric bundle of `N + 1` goods. -/
theorem problem_5_1_better_off {N : ℕ} (hN : 0 < N) {v : ℝ → ℝ}
    (hv : StrictConcaveOn ℝ (Ici 0) v) (hmono : MonotoneOn v (Ici 0)) (h0 : v 0 = 0)
    {p I : ℝ} (hp : 0 < p) (hI : 0 < I) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbud : ∑ i, p * c i ≤ I) :
    krugmanUtility v c < krugmanUtility v (fun _ : Fin (N + 1) => I / (p * (N + 1 : ℕ))) := by
  have h1 := problem_5_1_symmetric hN hv.concaveOn hmono hp hI.le c hc hbud
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := problem_5_1 hv h0 (div_pos hI hp) hN' (by linarith : (N : ℝ) < N + 1)
  have e : krugmanUtility v (fun _ : Fin (N + 1) => I / (p * (N + 1 : ℕ))) =
      (N + 1 : ℝ) * v (I / p / (N + 1)) := by
    rw [krugmanUtility, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [div_div]
  rw [e]
  calc krugmanUtility v c ≤ N * v (I / (p * N)) := h1
    _ = N * v (I / p / N) := by rw [div_div]
    _ < _ := h2

/-! ### Problem 5.2 -/

/-- Feenstra, Problem 5.2(c), p. 172: with one product per good (`N ≡ 1`), the CES demands are
`cᵢ = pᵢ^{−σ}I/Σₖpₖ^{1−σ}`, and they maximise `Σ cᵢ^θ`, `θ = (σ−1)/σ`, subject to
`Σ pᵢcᵢ ≤ I` (`σ > 1`). Stated for any finite set of goods; Problem 5.2 is `Fin 2`. -/
theorem problem_5_2_c {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} {σ I : ℝ}
    (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hI : 0 < I) :
    (∀ i, borderDemand (fun _ => 1) p σ I i = p i ^ (-σ) * I / ∑ k, p k ^ (1 - σ)) ∧
      ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∑ i, p i * c i ≤ I →
        ∑ i, c i ^ ((σ - 1) / σ) ≤ ∑ i, borderDemand (fun _ => 1) p σ I i ^ ((σ - 1) / σ) := by
  have hN : ∀ _i : ι, (0 : ℝ) < 1 := fun _ => one_pos
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have hPr := borderPriceIndex_rpow (σ := σ) hN hp (ne_of_gt hσ)
  simp only [one_mul] at hPr
  refine ⟨fun i => ?_, fun c hc hbud => ?_⟩
  · rw [borderDemand, div_rpow (hp i).le hP.le, ← hPr, rpow_neg hP.le, rpow_neg (hp i).le,
      rpow_sub hP, rpow_one]
    have := rpow_pos_of_pos hP σ
    have := rpow_pos_of_pos (hp i) σ
    field_simp
  · have h := equation_5_24 hN hp hσ hI c hc (by simpa using hbud)
    simpa using h

/-- Feenstra, Problem 5.2(a), p. 172: relative demand `c₁/c₂ = (p₁/p₂)^{−σ}`. -/
theorem problem_5_2_a {p : Fin 2 → ℝ} {σ I : ℝ} (hp : ∀ i, 0 < p i) (hI : 0 < I) :
    borderDemand (fun _ => 1) p σ I 0 / borderDemand (fun _ => 1) p σ I 1 =
      (p 0 / p 1) ^ (-σ) := by
  have hP := borderPriceIndex_pos (σ := σ) (fun _ => one_pos) hp
  rw [borderDemand, borderDemand, div_rpow (hp 0).le hP.le, div_rpow (hp 1).le hP.le,
    div_rpow (hp 0).le (hp 1).le]
  have := rpow_pos_of_pos (hp 0) (-σ)
  have := rpow_pos_of_pos (hp 1) (-σ)
  have := rpow_pos_of_pos hP (-σ)
  field_simp

/-- Feenstra, Problem 5.2(b), p. 172: the elasticity of substitution
`d ln(c₁/c₂)/d ln(p₂/p₁)` is `σ = 1/(1−θ)`: at prices `(p₁, p₂) = (1, eˣ)`, `ln(c₁/c₂) = σx`. -/
theorem problem_5_2_b {σ θ I x₀ : ℝ} (hθ : θ = (σ - 1) / σ) (hσ : 0 < σ) (hI : 0 < I) :
    σ = 1 / (1 - θ) ∧
      HasDerivAt (fun x => log (borderDemand (fun _ => 1) ![1, exp x] σ I 0 /
        borderDemand (fun _ => 1) ![1, exp x] σ I 1)) σ x₀ := by
  refine ⟨by rw [hθ]; field_simp; ring, ?_⟩
  have e : (fun x => log (borderDemand (fun _ => 1) ![1, exp x] σ I 0 /
      borderDemand (fun _ => 1) ![1, exp x] σ I 1)) = fun x => σ * x := by
    funext x
    have hp : ∀ i, 0 < (![1, exp x] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> simp [exp_pos]
    rw [problem_5_2_a hp hI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [log_rpow (div_pos one_pos (exp_pos x)), one_div, log_inv, log_exp]
    ring
  rw [e]
  simpa using (hasDerivAt_id x₀).const_mul σ

/-- Feenstra, Problem 5.2(d), p. 172: own-price elasticity of the demand
`c₁ = p₁^{−σ}I/(p₁^{1−σ} + q)` (`q = p₂^{1−σ} > 0`): with `x = ln p₁`,
`d ln c₁/dx = −σ + (σ−1)s₁`, `s₁ = p₁^{1−σ}/(p₁^{1−σ} + q)` the expenditure share; so the
elasticity lies between `−σ` and `−1` for `σ > 1` and tends to `−σ` as `s₁ → 0` (many goods). -/
theorem problem_5_2_d {σ I q x₀ : ℝ} (hI : 0 < I) (hq : 0 < q) :
    HasDerivAt (fun x => log (exp x ^ (-σ) * I / (exp x ^ (1 - σ) + q)))
      (-σ + (σ - 1) * (exp x₀ ^ (1 - σ) / (exp x₀ ^ (1 - σ) + q))) x₀ ∧
      Tendsto (fun s : ℝ => -σ + (σ - 1) * s) (𝓝 0) (𝓝 (-σ)) := by
  refine ⟨?_, ?_⟩
  · have e : (fun x => log (exp x ^ (-σ) * I / (exp x ^ (1 - σ) + q))) =
        fun x => -σ * x + log I - log (exp ((1 - σ) * x) + q) := by
      funext x
      rw [← exp_mul, ← exp_mul, log_div (by positivity) (by positivity),
        log_mul (exp_pos _).ne' hI.ne', log_exp]
      ring_nf
    rw [e]
    have h1 : HasDerivAt (fun x => exp ((1 - σ) * x) + q) (exp ((1 - σ) * x₀) * (1 - σ)) x₀ := by
      have := ((hasDerivAt_id x₀).const_mul (1 - σ)).exp
      simpa using this.add_const q
    have h2 := h1.log (by positivity)
    have h3 := (((hasDerivAt_id x₀).const_mul (-σ)).add_const (log I)).sub h2
    convert h3 using 1
    · funext x
      simp
    · rw [← exp_mul]
      have : 0 < exp ((1 - σ) * x₀) + q := by positivity
      field_simp
      ring
  · have : Tendsto (fun s : ℝ => -σ + (σ - 1) * s) (𝓝 0) (𝓝 (-σ + (σ - 1) * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    simpa using this

/-! ### Problem 5.3 -/

/-- Feenstra, Problem 5.3, p. 172: industry 1 with CES demand `k p^{−σ}` and marginal cost
`m = c₁(w,r) > 0` sets the price `p₁ = σm/(σ−1)` (from `equation_5_10_markup`); with fixed cost
`αm` (same factor proportions), zero profit `p₁y = m(α + y)` holds iff `y = (σ−1)α`, and then
`p₁` equals average cost `m(α + y)/y`, a fixed multiple `σ/(σ−1)` of the unit cost `c₁(w,r)`. -/
theorem problem_5_3_price {k m σ α y : ℝ} (hk : 0 < k) (hm : 0 < m) (hσ : 1 < σ)
    (hα : 0 < α) :
    IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => m * 1 * q) (σ * (m * 1) / (σ - 1)) ∧
      (σ * m / (σ - 1) * y = m * (α + y) ↔ y = (σ - 1) * α) ∧
      (y = (σ - 1) * α → m * (α + y) / y = σ / (σ - 1) * m) := by
  have hs : σ - 1 ≠ 0 := by linarith
  refine ⟨(equation_5_10_markup (β := m) (w := 1) hk (by rw [mul_one]; exact hm) hσ).1,
    ⟨fun h => ?_, fun h => ?_⟩,
    fun h => ?_⟩
  · field_simp at h
    linear_combination h
  · rw [h]; field_simp; ring
  · have hy : y ≠ 0 := by rw [h]; exact mul_ne_zero hs hα.ne'
    rw [h]
    rw [h] at hy
    field_simp
    ring

/-- Feenstra, Problem 5.3(a), p. 172, Stolper–Samuelson with the monopolistically competitive
industry: unit costs `c₁ = a_{L1}w + a_{K1}r` (marginal, and fixed cost in the same proportions),
`c₂ = a_{L2}w + a_{K2}r`, prices `p₁ = κc₁` (`κ = σ/(σ−1)`) and `p₂ = c₂`. If industry 1 is labour
intensive (`a_{L1}a_{K2} > a_{K1}a_{L2}`), a rise in `p₁` with `p₂` fixed raises `w` more than in
proportion and lowers `r`. -/
theorem problem_5_3_a {aL1 aK1 aL2 aK2 κ w r w' r' p1 p1' p2 : ℝ} (hκ : 0 < κ)
    (hL1 : 0 < aL1) (hK1 : 0 < aK1) (hL2 : 0 < aL2) (hK2 : 0 < aK2)
    (hint : aK1 * aL2 < aL1 * aK2) (hw : 0 < w) (hr : 0 < r)
    (e1 : κ * (aL1 * w + aK1 * r) = p1) (e2 : aL2 * w + aK2 * r = p2)
    (e1' : κ * (aL1 * w' + aK1 * r') = p1') (e2' : aL2 * w' + aK2 * r' = p2) (hp : p1 < p1') :
    r' < r ∧ p1' / p1 < w' / w := by
  have hp1 : 0 < p1 := by rw [← e1]; positivity
  have hdr : aK2 * (r' - r) = -(aL2 * (w' - w)) := by linarith
  have hdw : 0 < w' - w := by
    by_contra hneg
    push Not at hneg
    have h1 : 0 ≤ r' - r := by nlinarith
    have : κ * (aL1 * (w' - w) + aK1 * (r' - r)) > 0 := by nlinarith
    -- `aK2 * (aL1 Δw + aK1 Δr) = (aL1 aK2 − aK1 aL2) Δw ≤ 0`
    have h2 : aK2 * (aL1 * (w' - w) + aK1 * (r' - r)) = (aL1 * aK2 - aK1 * aL2) * (w' - w) := by
      linear_combination aK1 * hdr
    have h3 : (aL1 * aK2 - aK1 * aL2) * (w' - w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    have h4 : 0 < aL1 * (w' - w) + aK1 * (r' - r) := by
      by_contra h5
      push Not at h5
      nlinarith
    nlinarith
  have hdr' : r' - r < 0 := by
    have : aK2 * (r' - r) < 0 := by rw [hdr]; nlinarith
    by_contra h6
    push Not at h6
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ hp1 hw, ← e1, ← e1']
  have key : w' * (κ * (aL1 * w + aK1 * r)) - κ * (aL1 * w' + aK1 * r') * w =
      κ * aK1 * (w' * r - w * r') := by ring
  have h7 : w * r' < w' * r := by nlinarith
  have h8 : 0 < κ * aK1 * (w' * r - w * r') := mul_pos (mul_pos hκ hK1) (by linarith)
  linarith

/-- Feenstra, Problem 5.3(b), p. 172, Rybczynski: with full employment
`a_{L1}Q₁ + a_{L2}Q₂ = L`, `a_{K1}Q₁ + a_{K2}Q₂ = K` for the output index `Q₁ = N(α + y)` of the
monopolistically competitive industry (inputs per unit of `α + y` are those of `c₁`) and fixed
factor prices, a rise in `L` with `K` fixed raises `Q₁` (hence `N` and industry output `Ny`, as
`y = (σ−1)α` is fixed) and lowers `Q₂` when industry 1 is labour intensive. -/
theorem problem_5_3_b {aL1 aK1 aL2 aK2 Q1 Q2 Q1' Q2' L L' K : ℝ} (hK1 : 0 < aK1)
    (hK2 : 0 < aK2) (hint : aK1 * aL2 < aL1 * aK2) (eL : aL1 * Q1 + aL2 * Q2 = L)
    (eK : aK1 * Q1 + aK2 * Q2 = K) (eL' : aL1 * Q1' + aL2 * Q2' = L')
    (eK' : aK1 * Q1' + aK2 * Q2' = K) (hL : L < L') : Q1 < Q1' ∧ Q2' < Q2 := by
  have hdQ : aK1 * (Q1' - Q1) = -(aK2 * (Q2' - Q2)) := by linarith
  have key : (aL1 * aK2 - aK1 * aL2) * (Q1' - Q1) = aK2 * (L' - L) := by
    linear_combination aK2 * (eL' - eL) - aL2 * (eK' - eK)
  have h1 : 0 < Q1' - Q1 := by
    have : 0 < aK2 * (L' - L) := mul_pos hK2 (by linarith)
    rw [← key] at this
    exact pos_of_mul_pos_right this (by linarith)
  refine ⟨by linarith, ?_⟩
  have : aK2 * (Q2' - Q2) < 0 := by nlinarith
  by_contra h
  push Not at h
  nlinarith

/-- Feenstra, Problem 5.3, p. 172, fixed costs in different proportions: with marginal cost
`MC > 0` and fixed cost `FC > 0`, the markup price `σMC/(σ−1)` and zero profit give firm output
`y = (σ−1)FC/MC` and price `p₁ = σMC/(σ−1)` (so the price–cost relation of part (a) is unchanged,
with factor intensities those of marginal cost), but `y` now depends on factor prices through
`FC/MC`. -/
theorem problem_5_3_c {MC FC σ y : ℝ} (hMC : 0 < MC) (hσ : 1 < σ) :
    σ * MC / (σ - 1) * y = MC * y + FC ↔ y = (σ - 1) * FC / MC := by
  have hs : σ - 1 ≠ 0 := by linarith
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Feenstra, Problem 5.3, p. 172: an example where firm output changes with factor prices when
the fixed cost uses only capital (`FC = r`) and the marginal cost only labour (`MC = w`), `σ = 2`:
`y = r/w` is `1` at `(w, r) = (1, 1)` and `2` at `(1, 2)`. Then the output index `N(α + y)` of
part (b) is not proportional to industry output across factor prices. -/
theorem problem_5_3_c_example :
    (2 - 1) * (1 : ℝ) / 1 = 1 ∧ (2 - 1) * (2 : ℝ) / 1 = 2 := by norm_num

/-! ### Problem 5.4 -/

/-- Feenstra, (5.51), p. 172: the translog expenditure function in log prices `xᵢ = ln pᵢ`,
`ln E = ln U + a₀ + Σᵢ aᵢxᵢ + ½ΣᵢΣⱼ bᵢⱼxᵢxⱼ`. -/
noncomputable def translogLogE {ι : Type*} [Fintype ι] (lnU a0 : ℝ) (a : ι → ℝ)
    (b : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  lnU + a0 + ∑ i, a i * x i + 1 / 2 * ∑ i, ∑ j, b i j * x i * x j

/-- The translog share `sᵢ = aᵢ + Σⱼ bᵢⱼxⱼ`. -/
def translogShare {ι : Type*} [Fintype ι] (a : ι → ℝ) (b : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    ℝ :=
  a i + ∑ j, b i j * x j

/-- Feenstra, (5.52), p. 172: `bᵢⱼ = γ/N − γ[i = j]`, i.e. `bᵢᵢ = −γ(N−1)/N`, `bᵢⱼ = γ/N`. -/
noncomputable def translogB {ι : Type*} [DecidableEq ι] (γ : ℝ) (N : ℕ) (i j : ι) : ℝ :=
  γ / N - if i = j then γ else 0

/-- Picking out a coordinate: `Σₖ fₖ·[k = i] = fᵢ`. -/
theorem translog_single_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    ∑ k, f k * (Pi.single i 1 : ι → ℝ) k = f i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- Expansion of (5.51) along a line: `ln E(x + th) = ln E(x) + tD + t²Q` with
`D = Σᵢ aᵢhᵢ + ½ΣΣ bᵢⱼ(xᵢhⱼ + hᵢxⱼ)` and `Q = ½ΣΣ bᵢⱼhᵢhⱼ`. -/
theorem translog_line {ι : Type*} [Fintype ι] (lnU a0 : ℝ) (a : ι → ℝ) (b : ι → ι → ℝ)
    (x h : ι → ℝ) (t : ℝ) :
    translogLogE lnU a0 a b (fun i => x i + t * h i) =
      translogLogE lnU a0 a b x + t * (∑ i, a i * h i +
        1 / 2 * ∑ i, ∑ j, b i j * (x i * h j + h i * x j)) +
        t ^ 2 * (1 / 2 * ∑ i, ∑ j, b i j * h i * h j) := by
  have e1 : ∀ i, a i * (x i + t * h i) = a i * x i + t * (a i * h i) := fun i => by ring
  have e2 : ∀ i j, b i j * (x i + t * h i) * (x j + t * h j) = b i j * x i * x j +
      t * (b i j * (x i * h j + h i * x j)) + t ^ 2 * (b i j * h i * h j) := fun i j => by ring
  simp only [translogLogE, e1, e2, sum_add_distrib, ← mul_sum]
  ring

/-- The restrictions (5.52) give `Σaᵢ = 1` and zero row and column sums of `b`, with
`bᵢᵢ = −γ(N−1)/N` and `bᵢⱼ = γ/N` for `i ≠ j`, and `b` symmetric. -/
theorem translogB_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ) :
    ∑ _i : ι, (1 / (Fintype.card ι : ℝ)) = 1 ∧
      (∀ i : ι, ∑ j : ι, translogB γ (Fintype.card ι) i j = 0) ∧
      (∀ j : ι, ∑ i : ι, translogB γ (Fintype.card ι) i j = 0) ∧
      (∀ i j : ι, translogB γ (Fintype.card ι) i j = translogB γ (Fintype.card ι) j i) ∧
      (∀ i : ι, translogB γ (Fintype.card ι) i i =
        -γ * ((Fintype.card ι : ℝ) - 1) / Fintype.card ι) ∧
      ∀ i j : ι, i ≠ j → translogB γ (Fintype.card ι) i j = γ / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, fun i => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  · simp only [translogB, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
    ring
  · simp only [translogB, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  · simp only [translogB, eq_comm]
  · simp only [translogB, ite_true]
    field_simp
    ring
  · simp [translogB, hij]

/-- Feenstra, Problem 5.4(a), p. 172: under (5.52) the expenditure function is homogeneous of
degree one in prices: `ln E(x + t·1) = ln E(x) + t`, i.e. `E(λp) = λE(p)` with `t = ln λ`. -/
theorem problem_5_4_a {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (lnU a0 γ : ℝ)
    (x : ι → ℝ) (t : ℝ) :
    translogLogE lnU a0 (fun _ => 1 / (Fintype.card ι : ℝ)) (translogB γ (Fintype.card ι))
        (fun i => x i + t * 1) =
      translogLogE lnU a0 (fun _ => 1 / (Fintype.card ι : ℝ)) (translogB γ (Fintype.card ι)) x +
        t := by
  obtain ⟨ha, hrow, hcol, -, -, -⟩ := translogB_spec (ι := ι) γ
  rw [translog_line]
  set b := translogB (ι := ι) γ (Fintype.card ι)
  have h1 : ∑ i, ∑ j, b i j * (x i * 1 + 1 * x j) = 0 := by
    have e : ∀ i j, b i j * (x i * 1 + 1 * x j) = x i * b i j + b i j * x j := fun i j => by ring
    have h1a : ∑ i, ∑ j, x i * b i j = 0 := by simp [← mul_sum, hrow]
    have h1b : ∑ i, ∑ j, b i j * x j = 0 := by rw [sum_comm]; simp [← sum_mul, hcol]
    simp only [e, sum_add_distrib, h1a, h1b, add_zero]
  have h2 : ∑ i, ∑ j, b i j * 1 * 1 = 0 := by simp [hrow]
  simp only [mul_one] at h1 h2 ⊢
  rw [h1, h2, ha]
  ring

/-- Feenstra, Problem 5.4(b), p. 172: for symmetric `b`, the log-derivative of (5.51) with
respect to `ln pᵢ` is the share `sᵢ = aᵢ + Σⱼbᵢⱼ ln pⱼ`; under (5.52),
`sᵢ = 1/N + Σⱼ bᵢⱼ ln pⱼ`. -/
theorem problem_5_4_b {ι : Type*} [Fintype ι] [DecidableEq ι] (lnU a0 : ℝ) (a : ι → ℝ)
    (b : ι → ι → ℝ) (hsym : ∀ i j, b i j = b j i) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => translogLogE lnU a0 a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k))
      (translogShare a b x i) 0 := by
  set D := ∑ k, a k * (Pi.single i 1 : ι → ℝ) k + 1 / 2 * ∑ k, ∑ l, b k l *
    (x k * (Pi.single i 1 : ι → ℝ) l + (Pi.single i 1 : ι → ℝ) k * x l) with hD
  set Q := 1 / 2 * ∑ k, ∑ l, b k l * (Pi.single i 1 : ι → ℝ) k *
    (Pi.single i 1 : ι → ℝ) l with hQ
  have e : (fun t => translogLogE lnU a0 a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k)) =
      fun t => translogLogE lnU a0 a b x + t * D + t ^ 2 * Q := by
    funext t
    exact translog_line lnU a0 a b x _ t
  have hDv : D = translogShare a b x i := by
    rw [hD, translogShare, translog_single_sum]
    have e2 : ∀ k l, b k l * (x k * (Pi.single i 1 : ι → ℝ) l + (Pi.single i 1 : ι → ℝ) k * x l) =
        b k l * x k * (Pi.single i 1 : ι → ℝ) l + (b k l * x l) * (Pi.single i 1 : ι → ℝ) k :=
      fun k l => by ring
    simp only [e2, sum_add_distrib, ← sum_mul]
    rw [sum_congr rfl fun k _ => translog_single_sum (fun l => b k l * x k) i,
      translog_single_sum (fun k => ∑ l, b k l * x l) i]
    have : ∑ k, b k i * x k = ∑ k, b i k * x k := sum_congr rfl fun k _ => by rw [hsym]
    rw [this]
    ring
  rw [e, ← hDv]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const D).const_add (translogLogE lnU a0 a b x)
  have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const Q)
  convert h.add h2 using 1
  · funext t; simp
  · simp

/-- Feenstra, Problem 5.4(c), p. 173: at fixed income `Y`, demand is `qᵢ = sᵢY/pᵢ`. Along
`ln pᵢ ↦ ln pᵢ + t` the share moves to `sᵢ + tbᵢᵢ`, so `d ln qᵢ/d ln pᵢ = bᵢᵢ/sᵢ − 1`: the
elasticity is `η = 1 − bᵢᵢ/sᵢ`, which under (5.52) is `1 + γ(N−1)/(Nsᵢ)`. -/
theorem problem_5_4_c {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (b : ι → ι → ℝ)
    (x : ι → ℝ) (i : ι) (Y : ℝ) (hY : 0 < Y) (hs : 0 < translogShare a b x i) :
    (∀ t, translogShare a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k) i =
      translogShare a b x i + t * b i i) ∧
    HasDerivAt (fun t => log ((translogShare a b x i + t * b i i) * Y / exp (x i + t)))
      (b i i / translogShare a b x i - 1) 0 := by
  have hsh : ∀ t, translogShare a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k) i =
      translogShare a b x i + t * b i i := by
    intro t
    have e : ∀ k, b i k * (x k + t * (Pi.single i 1 : ι → ℝ) k) =
        b i k * x k + (t * b i k) * (Pi.single i 1 : ι → ℝ) k := fun k => by ring
    simp only [translogShare, e, sum_add_distrib]
    rw [translog_single_sum (fun k => t * b i k) i]
    ring
  refine ⟨hsh, ?_⟩
  set s := translogShare a b x i
  have hlin : HasDerivAt (fun t => (s + t * b i i) * Y) (b i i * Y) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (b i i)).const_add s).mul_const Y
    simpa using this
  have hexp : HasDerivAt (fun t => exp (x i + t)) (exp (x i)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add (x i)).exp
    simpa using this
  have hq := (hlin.div hexp (exp_pos _).ne').log
    (by simp only [Pi.div_apply, zero_mul, add_zero]; positivity)
  convert hq using 1
  have := exp_pos (x i)
  simp only [Pi.div_apply, zero_mul, add_zero]
  field_simp

/-- Feenstra, Problem 5.4(d), p. 173: with `η = 1 + γ(N−1)/(Nsᵢ)` (`γ > 0`, `N ≥ 2`, `sᵢ > 0`),
profit maximisation `p(1 − 1/η) = mc` gives `p/mc = η/(η − 1) = 1 + Nsᵢ/(γ(N−1))`; since
`∂sᵢ/∂ln pⱼ = bᵢⱼ = γ/N > 0` for `j ≠ i`, the markup rises with every rival's price. -/
theorem problem_5_4_d {γ N s s' : ℝ} (hγ : 0 < γ) (hN : 1 < N) (hs : 0 < s) (hss : s < s') :
    (1 + γ * (N - 1) / (N * s)) / (1 + γ * (N - 1) / (N * s) - 1) = 1 + N * s / (γ * (N - 1)) ∧
      1 + N * s / (γ * (N - 1)) < 1 + N * s' / (γ * (N - 1)) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp
    ring
  · have : N * s < N * s' := mul_lt_mul_of_pos_left hss hN0
    have := div_lt_div_of_pos_right this (mul_pos hγ hN1)
    linarith

/-- Feenstra, Problem 5.4(d), p. 173: a rival's log price `ln pⱼ`, `j ≠ i`, raises the share
`sᵢ` at rate `bᵢⱼ = γ/N`. -/
theorem problem_5_4_d_share {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ι → ℝ)
    (γ : ℝ) (x : ι → ℝ) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    translogShare a (translogB γ (Fintype.card ι))
        (fun k => x k + t * (Pi.single j 1 : ι → ℝ) k) i =
      translogShare a (translogB γ (Fintype.card ι)) x i + t * (γ / Fintype.card ι) := by
  have h := (translogB_spec (ι := ι) γ).2.2.2.2.2 i j hij
  have e : ∀ k, translogB γ (Fintype.card ι) i k * (x k + t * (Pi.single j 1 : ι → ℝ) k) =
      translogB γ (Fintype.card ι) i k * x k +
        (t * translogB γ (Fintype.card ι) i k) * (Pi.single j 1 : ι → ℝ) k := fun k => by ring
  simp only [translogShare, e, sum_add_distrib]
  rw [translog_single_sum (fun k => t * translogB γ (Fintype.card ι) i k) j, h]
  ring

end Feenstra.GravityIncreasingReturns
