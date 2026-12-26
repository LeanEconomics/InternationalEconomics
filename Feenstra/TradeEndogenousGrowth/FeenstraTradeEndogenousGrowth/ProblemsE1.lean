/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.JonesAlgebra
import FeenstraIndexNumbers.TranslogCCD

/-!
# Problems 10.1–10.2 (Feenstra, Ch. 10, pp. 367–368)

* Problem 10.1 (2×2 model at constant prices, Hicks-neutral progress `Â₁ > 0` in the
  labour-intensive good 1, Jones's algebra):
  (a) `ŵ > Â₁ > 0 > r̂` (`problem_10_1_a`, from Ch. 1's `equation_1_13` with effective price
  change `p̂₁ + Â₁ = Â₁`);
  (b) `ŷ₁ > Â₁ > 0 > ŷ₂` when some industry can substitute between factors
  (`problem_10_1_b`); with Leontief technologies (`σ₁ = σ₂ = 0`) one gets `ŷ₁ = Â₁` and `ŷ₂ = 0`,
  so the strict claim needs that hypothesis (`problem_10_1_b_needs_substitution`). The weak
  inequalities `ŷ₁ ≥ Â₁`, `ŷ₂ ≤ 0` hold in general (`problem_10_1_b_weak`). Part (c) (Lerner
  diagram) is graphical and not formalised.
* Problem 10.2 (translog GDP function, effective prices `Aᵢpᵢ`; the problem cites the GDP
  function as "(10.12)", it is (10.13)):
  (a) `∂ln yᵢ/∂ln pᵢ = γᵢᵢ/sᵢ + sᵢ − 1` (`problem_10_2_a`), positive iff `γᵢᵢ > sᵢ(1 − sᵢ)`
  (`problem_10_2_a_pos_iff`);
  (b) `∂ln yᵢ/∂ln Aᵢ = γᵢᵢ/sᵢ + sᵢ`, one more than (a), so greater than one under the restriction
  of (a) (`problem_10_2_b`, `problem_10_2_b_gt_one`); `ln yᵢ = ln sᵢ + ln G − ln pᵢ`
  (`problem_10_2_log_output`); an instance (`problem_10_2_instance`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Feenstra.TwoSectorModels Feenstra.IndexNumbers

/-- **Feenstra, Problem 10.1(a), p. 368**: with constant prices, the zero-profit conditions in
changes are `θ₁ₗŵ + θ₁ₖr̂ = Â₁` (unit cost `c₁(w, r)/A₁ = p₁`) and `θ₂ₗŵ + θ₂ₖr̂ = 0`; if good 1
is labour intensive (`θ₁ₗ > θ₂ₗ`) and `θ₁ₖ, θ₂ₗ > 0`, then `ŵ > Â₁ > 0 > r̂`. -/
theorem problem_10_1_a {θ1L θ1K θ2L θ2K Ah wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h1K : 0 < θ1K) (h2L : 0 < θ2L) (hA : 0 < Ah)
    (e1 : θ1L * wh + θ1K * rh = Ah) (e2 : θ2L * wh + θ2K * rh = 0) :
    Ah < wh ∧ 0 < Ah ∧ rh < 0 :=
  equation_1_13 h1 h2 hθ h1K h2L e1.symm e2.symm hA

/-- The two full-employment conditions of Problem 10.1(b) solved by Cramer's rule: with
`d = ŵ − r̂`, `D_L = (λ₁ₗθ₁ₖσ₁ + λ₂ₗθ₂ₖσ₂)d` and `D_K = (λ₁ₖθ₁ₗσ₁ + λ₂ₖθ₂ₗσ₂)d`,
`|λ|(ŷ₁ − Â₁) = λ₂ₖD_L + λ₂ₗD_K` and `|λ|ŷ₂ = −λ₁ₗD_K − λ₁ₖD_L`. -/
theorem problem_10_1_b_cramer {lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ}
    (eL : lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0)
    (eK : lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0) :
    (lam1L * lam2K - lam2L * lam1K) * (y1 - Ah) =
        lam2K * ((lam1L * θ1K * σ1 + lam2L * θ2K * σ2) * (wh - rh)) +
          lam2L * ((lam1K * θ1L * σ1 + lam2K * θ2L * σ2) * (wh - rh)) ∧
      (lam1L * lam2K - lam2L * lam1K) * y2 =
        -(lam1L * ((lam1K * θ1L * σ1 + lam2K * θ2L * σ2) * (wh - rh))) -
          lam1K * ((lam1L * θ1K * σ1 + lam2L * θ2K * σ2) * (wh - rh)) := by
  constructor
  · linear_combination lam2K * eL - lam2L * eK
  · linear_combination lam1L * eK - lam1K * eL

/-- Feenstra, Problem 10.1(b), p. 368 (weak form): full employment at fixed endowments,
`λ₁ⱼ(â₁ⱼ + ŷ₁) + λ₂ⱼ(â₂ⱼ + ŷ₂) = 0` for `j = L, K`, with Hicks-neutral progress
`â₁ₗ = −Â₁ − θ₁ₖσ₁(ŵ − r̂)`, `â₁ₖ = −Â₁ + θ₁ₗσ₁(ŵ − r̂)` and `â₂ₗ = −θ₂ₖσ₂(ŵ − r̂)`,
`â₂ₖ = θ₂ₗσ₂(ŵ − r̂)` (cost minimisation, elasticities of substitution `σᵢ ≥ 0`). If good 1 is
labour intensive (`λ₁ₗ > λ₁ₖ`) and `ŵ > r̂` (part (a)), then `ŷ₁ ≥ Â₁` and `ŷ₂ ≤ 0`. -/
theorem problem_10_1_b_weak
    {lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ}
    (hL : lam1L + lam2L = 1) (hK : lam1K + lam2K = 1) (hint : lam1K < lam1L)
    (h1L : 0 ≤ lam1L) (h2L : 0 ≤ lam2L) (h1K : 0 ≤ lam1K) (h2K : 0 ≤ lam2K)
    (hθ1L : 0 ≤ θ1L) (hθ1K : 0 ≤ θ1K) (hθ2L : 0 ≤ θ2L) (hθ2K : 0 ≤ θ2K) (hσ1 : 0 ≤ σ1)
    (hσ2 : 0 ≤ σ2) (hwr : rh < wh)
    (eL : lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0)
    (eK : lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0) :
    Ah ≤ y1 ∧ y2 ≤ 0 := by
  obtain ⟨c1, c2⟩ := problem_10_1_b_cramer eL eK
  have hdet : 0 < lam1L * lam2K - lam2L * lam1K := by
    have : lam1L * lam2K - lam2L * lam1K = lam1L - lam1K := by
      rw [show lam2K = 1 - lam1K by linarith, show lam2L = 1 - lam1L by linarith]; ring
    linarith
  have hd : 0 ≤ wh - rh := by linarith
  have hDL : 0 ≤ (lam1L * θ1K * σ1 + lam2L * θ2K * σ2) * (wh - rh) := by positivity
  have hDK : 0 ≤ (lam1K * θ1L * σ1 + lam2K * θ2L * σ2) * (wh - rh) := by positivity
  constructor
  · have : 0 ≤ (lam1L * lam2K - lam2L * lam1K) * (y1 - Ah) := by rw [c1]; positivity
    have := (mul_nonneg_iff_of_pos_left hdet).mp this
    linarith
  · have : (lam1L * lam2K - lam2L * lam1K) * y2 ≤ 0 := by
      rw [c2]; nlinarith [mul_nonneg h1L hDK, mul_nonneg h1K hDL]
    by_contra hy
    push Not at hy
    nlinarith

/-- **Feenstra, Problem 10.1(b), p. 368** (corrected: needs some substitution): in the setting of
`problem_10_1_b_weak`, with all cost and factor shares positive, `Â₁ > 0`, and at least one
industry with a positive elasticity of substitution, `ŷ₁ > Â₁ > 0 > ŷ₂`. -/
theorem problem_10_1_b
    {lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ}
    (hL : lam1L + lam2L = 1) (hK : lam1K + lam2K = 1) (hint : lam1K < lam1L)
    (h1L : 0 < lam1L) (h2L : 0 < lam2L) (h1K : 0 < lam1K) (h2K : 0 < lam2K)
    (hθ1L : 0 < θ1L) (hθ1K : 0 < θ1K) (hθ2L : 0 < θ2L) (hθ2K : 0 < θ2K) (hσ1 : 0 ≤ σ1)
    (hσ2 : 0 ≤ σ2) (hσ : 0 < σ1 ∨ 0 < σ2) (hA : 0 < Ah) (hwr : rh < wh)
    (eL : lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0)
    (eK : lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0) :
    Ah < y1 ∧ 0 < Ah ∧ y2 < 0 := by
  obtain ⟨c1, c2⟩ := problem_10_1_b_cramer eL eK
  have hdet : 0 < lam1L * lam2K - lam2L * lam1K := by
    have : lam1L * lam2K - lam2L * lam1K = lam1L - lam1K := by
      rw [show lam2K = 1 - lam1K by linarith, show lam2L = 1 - lam1L by linarith]; ring
    linarith
  have hd : 0 < wh - rh := by linarith
  have hsL : 0 < lam1L * θ1K * σ1 + lam2L * θ2K * σ2 := by
    rcases hσ with h | h
    · have := mul_pos (mul_pos h1L hθ1K) h
      have := mul_nonneg (mul_nonneg h2L.le hθ2K.le) hσ2
      linarith
    · have := mul_nonneg (mul_nonneg h1L.le hθ1K.le) hσ1
      have := mul_pos (mul_pos h2L hθ2K) h
      linarith
  have hsK : 0 < lam1K * θ1L * σ1 + lam2K * θ2L * σ2 := by
    rcases hσ with h | h
    · have := mul_pos (mul_pos h1K hθ1L) h
      have := mul_nonneg (mul_nonneg h2K.le hθ2L.le) hσ2
      linarith
    · have := mul_nonneg (mul_nonneg h1K.le hθ1L.le) hσ1
      have := mul_pos (mul_pos h2K hθ2L) h
      linarith
  have hDL := mul_pos hsL hd
  have hDK := mul_pos hsK hd
  refine ⟨?_, hA, ?_⟩
  · have hp : 0 < (lam1L * lam2K - lam2L * lam1K) * (y1 - Ah) := by
      rw [c1]; exact add_pos (mul_pos h2K hDL) (mul_pos h2L hDK)
    have := pos_of_mul_pos_right hp hdet.le
    linarith
  · have hn : (lam1L * lam2K - lam2L * lam1K) * y2 < 0 := by
      rw [c2]; nlinarith [mul_pos h1L hDK, mul_pos h1K hDL]
    by_contra hy
    push Not at hy
    nlinarith

/-- Feenstra, Problem 10.1(b), p. 368 (the strict claim needs substitution): with Leontief
technologies (`σ₁ = σ₂ = 0`) and `λ₁ₗ = 2/3`, `λ₁ₖ = 1/3`, `Â₁ = 1`, `ŵ − r̂ = 1`, the
full-employment conditions hold with `ŷ₁ = Â₁` and `ŷ₂ = 0`, so `ŷ₁ > Â₁` and `ŷ₂ < 0` fail. -/
theorem problem_10_1_b_needs_substitution :
    ∃ lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ,
      lam1L + lam2L = 1 ∧ lam1K + lam2K = 1 ∧ lam1K < lam1L ∧ 0 < Ah ∧ rh < wh ∧
      lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0 ∧
      lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0 ∧
      ¬ (Ah < y1) ∧ ¬ (y2 < 0) := by
  refine ⟨2 / 3, 1 / 3, 1 / 3, 2 / 3, 1 / 2, 1 / 2, 1 / 4, 3 / 4, 0, 0, 1, 1, 0, 1, 0, ?_⟩
  norm_num

/-- The log-price path `t ↦ exp(ln qₖ + t·1[k = i])`, moving the `i`-th effective price. -/
noncomputable def translogOwnPath {N : ℕ} (q : Fin N → ℝ) (i : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun k => Real.exp (Real.log (q k) + t * if k = i then 1 else 0)

/-- Along `translogOwnPath`, the translog share `sᵢ` changes at rate `γᵢᵢ`. -/
theorem problem_10_2_share_hasDerivAt {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (q : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun t => translogShare θ (translogOwnPath q i t) v i) (θ.γ i i) 0 := by
  have hfun : (fun t => translogShare θ (translogOwnPath q i t) v i) =
      fun t => translogShare θ (fun k => Real.exp (Real.log (q k))) v i + θ.γ i i * t := by
    funext t
    simp only [translogShare, translogOwnPath, Real.log_exp, mul_add, Finset.sum_add_distrib]
    simp
    ring
  rw [hfun]
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (θ.γ i i)).const_add
    (translogShare θ (fun k => Real.exp (Real.log (q k))) v i)

/-- Along `translogOwnPath` (symmetric `γ`), `ln G` changes at rate `sᵢ` (Hotelling in logs,
Appendix A). -/
theorem problem_10_2_logG_hasDerivAt {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (hγ : ∀ i j, θ.γ i j = θ.γ j i) (q : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun t => translogLogCost θ (translogOwnPath q i t) v)
      (translogShare θ q v i) 0 := by
  have h := translogShare_hasDerivAt θ hγ q (fun k => if k = i then 1 else 0) v
  have hfun : (fun t => translogLogCost θ (translogOwnPath q i t) v) = fun t =>
      translogLogCost θ (fun k => Real.exp (Real.log (q k) + t * if k = i then 1 else 0)) v :=
    rfl
  rw [hfun]
  convert h using 1
  simp

/-- Feenstra, Problem 10.2, p. 368: with `yᵢ = sᵢG/pᵢ` (all positive),
`ln yᵢ = ln sᵢ + ln G − ln pᵢ`. -/
theorem problem_10_2_log_output {s lnG p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    Real.log (s * Real.exp lnG / p) = Real.log s + lnG - Real.log p := by
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul hs.ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- **Feenstra, Problem 10.2(a), p. 368**: for the translog GDP function in effective prices
`qⱼ = Aⱼpⱼ` (symmetric `γ`), raising `ln pᵢ` by `t` moves `ln yᵢ = ln sᵢ + ln G − ln pᵢ` at rate
`∂ln yᵢ/∂ln pᵢ = γᵢᵢ/sᵢ + sᵢ − 1` (when `sᵢ > 0`). -/
theorem problem_10_2_a {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (hγ : ∀ i j, θ.γ i j = θ.γ j i) (A p : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N)
    (hs : 0 < translogShare θ (fun k => A k * p k) v i) (hA : ∀ k, 0 < A k)
    (hp : ∀ k, 0 < p k) :
    HasDerivAt (fun t => Real.log (translogShare θ (translogOwnPath (fun k => A k * p k) i t) v i)
        + translogLogCost θ (translogOwnPath (fun k => A k * p k) i t) v - (Real.log (p i) + t))
      (θ.γ i i / translogShare θ (fun k => A k * p k) v i +
        translogShare θ (fun k => A k * p k) v i - 1) 0 := by
  have hq : (fun k => Real.exp (Real.log (A k * p k))) = fun k => A k * p k :=
    funext fun k => Real.exp_log (mul_pos (hA k) (hp k))
  have hs0 : translogShare θ (translogOwnPath (fun k => A k * p k) i 0) v i =
      translogShare θ (fun k => A k * p k) v i := by
    change translogShare θ (fun k => Real.exp (Real.log (A k * p k) +
      0 * if k = i then 1 else 0)) v i = _
    simp only [zero_mul, add_zero]
    rw [hq]
  have h1 := (problem_10_2_share_hasDerivAt θ (fun k => A k * p k) v i).log (by rw [hs0]; exact
    hs.ne')
  rw [hs0] at h1
  have h2 := problem_10_2_logG_hasDerivAt θ hγ (fun k => A k * p k) v i
  have h3 := (hasDerivAt_id' (0 : ℝ)).const_add (Real.log (p i))
  have h := (h1.add h2).sub h3
  convert h using 1

/-- Feenstra, Problem 10.2(a), p. 368: the own-price output elasticity `γᵢᵢ/sᵢ + sᵢ − 1` is
positive iff `γᵢᵢ > sᵢ(1 − sᵢ)` (`sᵢ > 0`). -/
theorem problem_10_2_a_pos_iff {γ s : ℝ} (hs : 0 < s) : 0 < γ / s + s - 1 ↔ s * (1 - s) < γ := by
  have e : γ / s + s - 1 = (γ - s * (1 - s)) / s := by field_simp; ring
  rw [e, div_pos_iff_of_pos_right hs, sub_pos]

/-- **Feenstra, Problem 10.2(b), p. 368**: raising `ln Aᵢ` by `t` moves the same effective price,
but not `pᵢ`, so the "Rybczynski-like" elasticity is `∂ln yᵢ/∂ln Aᵢ = γᵢᵢ/sᵢ + sᵢ`, one more than
the elasticity in (a). -/
theorem problem_10_2_b {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (hγ : ∀ i j, θ.γ i j = θ.γ j i) (A p : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N)
    (hs : 0 < translogShare θ (fun k => A k * p k) v i) (hA : ∀ k, 0 < A k)
    (hp : ∀ k, 0 < p k) :
    HasDerivAt (fun t => Real.log (translogShare θ (translogOwnPath (fun k => A k * p k) i t) v i)
        + translogLogCost θ (translogOwnPath (fun k => A k * p k) i t) v - Real.log (p i))
      ((θ.γ i i / translogShare θ (fun k => A k * p k) v i +
        translogShare θ (fun k => A k * p k) v i - 1) + 1) 0 := by
  have h := (problem_10_2_a θ hγ A p v i hs hA hp).add (hasDerivAt_id' (0 : ℝ))
  convert h using 1
  funext t
  simp only [Pi.add_apply]
  ring

/-- Feenstra, Problem 10.2(b), p. 368: under the restriction of (a), the elasticity with respect
to `Aᵢ` exceeds one: output rises by more than productivity (the translog form of (10.15)). -/
theorem problem_10_2_b_gt_one {γ s : ℝ} (hs : 0 < s) (h : s * (1 - s) < γ) :
    1 < (γ / s + s - 1) + 1 := by
  have := (problem_10_2_a_pos_iff hs).mpr h
  linarith

/-- Non-vacuity of Problem 10.2: one good, one factor, `α₁ = 1` and all other parameters zero
give the share `s₁ = 1 > 0`, and with `γ₁₁ = 1 > s₁(1 − s₁) = 0` the elasticities are `1` and
`2`. -/
theorem problem_10_2_instance :
    let θ : TranslogParams (Fin 1) (Fin 1) :=
      { α₀ := 0, α := fun _ => 1, β := fun _ => 0, γ := fun _ _ => 1, δ := fun _ _ => 0,
        φ := fun _ _ => 0 }
    translogShare θ (fun _ => 1) (fun _ => 1) 0 = 1 ∧
      translogShare θ (fun _ => 1) (fun _ => 1) 0 *
        (1 - translogShare θ (fun _ => 1) (fun _ => 1) 0) < θ.γ 0 0 ∧
      θ.γ 0 0 / 1 + 1 - 1 = (1 : ℝ) := by
  norm_num [translogShare]

end Feenstra.TradeEndogenousGrowth
