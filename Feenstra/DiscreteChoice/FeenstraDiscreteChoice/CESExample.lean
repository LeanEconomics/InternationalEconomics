/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.ContinuousQuantities
import RealExchangeRate.CESIndex

/-!
# Example 3: the CES demand system (Feenstra, Appendix B, pp. 438–439)

Utility (B.26) `V_j = ln y − α ln(p_j/f_j) + ε_j` with `α > 0` (`f_j = f(z_j)` the perceived
quality), `H` linear (B.7).

* (B.26) `equation_B_26`: (B.26) is (B.21) with `φ_j(p) = (p/f_j)^α` (`cesChoicePhi`).
* (B.27) `equation_B_27`: `exp G = y Σ_j (p_j/f_j)^{−α}` (`cesChoiceAggregate`); the printed
  label `G` is really `G̃ = exp G`: `equation_B_27_printed_false`.
* (B.28) `equation_B_28`: Roy's identity on `G̃` gives
  `X_j = y α p_j^{−α−1} f_j^{α} / Σ_k (p_k/f_k)^{−α}` (`cesChoiceDemand`), with exact
  derivatives.
* `equation_B_28_theorem2`: the same demand is `c_j P_j` with the Roy quantity `c_j = αy/p_j`
  and the logit probability `P_j = e^{V_j}/Σ e^{V_k}`, obtained by applying Theorem 2 (a)
  (`continuousChoiceTheorem2_a`) with every hypothesis discharged — this is the instance
  showing that Theorem 2 (a)'s hypotheses are satisfiable.
* σ = 1 + α: `cesChoice_relativeDemand` (`X_i/X_j = (f_i/f_j)^α (p_i/p_j)^{−(1+α)}`),
  `cesChoice_elasticity` (`d ln(X_i/X_j)/d ln(p_i/p_j) = −(1+α)`), and
  `cesChoice_twoGood_obstfeldRogoff`: with two products this is the Obstfeld–Rogoff CES demand
  with `θ = 1 + α`, so their `cesDemand_elasticity` gives elasticity `1 + α`.
-/

namespace Feenstra.DiscreteChoice

open Real Filter Topology

variable {ι : Type*}

/-- Feenstra, (B.26), p. 438: the price term `φ_j(p) = (p/f(z_j))^α` of Example 3. -/
noncomputable def cesChoicePhi (α : ℝ) (f : ι → ℝ) : ι → ℝ → ℝ := fun k t => (t / f k) ^ α

/-- Feenstra, (B.27), p. 439 (corrected label): `G̃ = y Σ_j [p_j/f(z_j)]^{−α}`. -/
noncomputable def cesChoiceAggregate [Fintype ι] (α : ℝ) (f p : ι → ℝ) (y : ℝ) : ℝ :=
  y * ∑ k, (p k / f k) ^ (-α)

/-- Feenstra, (B.28), p. 439: `X_j = y · (α p_j^{−α−1}/f(z_j)^{−α}) / Σ_k [p_k/f(z_k)]^{−α}`. -/
noncomputable def cesChoiceDemand [Fintype ι] (α : ℝ) (f p : ι → ℝ) (y : ℝ) (j : ι) : ℝ :=
  y * (α * p j ^ (-α - 1) / f j ^ (-α) / ∑ k, (p k / f k) ^ (-α))

/-- Feenstra, (B.26), p. 438: `ln y − α ln(p_j/f_j) + ε` is the utility (B.21) with
`φ_j(p) = (p/f_j)^α`. -/
theorem equation_B_26 {α ε y : ℝ} {f p : ι → ℝ} (j : ι) (hf : 0 < f j) (hp : 0 < p j) :
    Real.log y - α * Real.log (p j / f j) + ε =
      continuousChoiceUtility (cesChoicePhi α f) p y j + ε := by
  simp only [continuousChoiceUtility, cesChoicePhi]
  rw [Real.log_rpow (div_pos hp hf)]

/-- `φ_j⁻¹ = (p_j/f_j)^{−α}` in Example 3. -/
theorem cesChoicePhi_inv {α : ℝ} {f p : ι → ℝ} (k : ι) (hf : 0 < f k) (hp : 0 < p k) :
    (cesChoicePhi α f k (p k))⁻¹ = (p k / f k) ^ (-α) := by
  simp only [cesChoicePhi]
  rw [Real.rpow_neg (div_pos hp hf).le]

/-- Feenstra, (B.27), p. 439: with `H` linear (B.7), `exp G = y Σ_j (p_j/f_j)^{−α}`. -/
theorem equation_B_27 [Fintype ι] [Nonempty ι] {α y : ℝ} {f p : ι → ℝ} (hy : 0 < y)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    Real.exp (continuousChoiceAggregate (fun x : ι → ℝ => ∑ k, x k) (cesChoicePhi α f) p y) =
      cesChoiceAggregate α f p y := by
  have hpos : 0 < ∑ k, (cesChoicePhi α f k (p k))⁻¹ := by
    refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    rw [cesChoicePhi_inv k (hf k) (hp k)]
    exact Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _
  rw [equation_B_25_prime hy hpos, continuousChoiceAggregateExp, cesChoiceAggregate]
  congr 1
  exact Finset.sum_congr rfl fun k _ => cesChoicePhi_inv k (hf k) (hp k)

/-- Feenstra, (B.27), p. 439, as printed: the label `G` cannot be right, since `G` of (B.25)
is `ln y + ln H`, not `y Σ (p_j/f_j)^{−α}` (which is `G̃ = exp G`). Counterexample: one product,
`α = y = p = f = 1`, where `G = 0` but `y Σ (p/f)^{−α} = 1`. -/
theorem equation_B_27_printed_false :
    ¬ ∀ (α y : ℝ) (f p : Fin 1 → ℝ), 0 < α → 0 < y → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      continuousChoiceAggregate (fun x : Fin 1 → ℝ => ∑ k, x k) (cesChoicePhi α f) p y =
        cesChoiceAggregate α f p y := by
  intro h
  have h1 := h 1 1 (fun _ => 1) (fun _ => 1) one_pos one_pos (fun _ => one_pos) fun _ => one_pos
  simp [continuousChoiceAggregate, cesChoiceAggregate, cesChoicePhi] at h1

/-- The derivative of `(t/f)^{−α}`: `−α p^{−α−1}/f^{−α}` (at `p, f > 0`). -/
theorem cesChoice_term_hasDerivAt {α p fk : ℝ} (hf : 0 < fk) (hp : 0 < p) :
    HasDerivAt (fun t => (t / fk) ^ (-α)) (-(α * p ^ (-α - 1) / fk ^ (-α))) p := by
  have h := ((hasDerivAt_id' p).div_const fk).rpow_const (p := -α)
    (Or.inl (div_pos hp hf).ne')
  convert h using 1
  rw [Real.div_rpow hp.le hf.le]
  have hfa : fk ^ (-α) = fk ^ (-α - 1) * fk := by
    rw [← Real.rpow_add_one hf.ne']; ring_nf
  have h1 := Real.rpow_pos_of_pos hf (-α - 1)
  rw [hfa]
  field_simp

/-- The price derivative of (B.27): `∂G̃/∂p_j = −y α p_j^{−α−1}/f_j^{−α}`. -/
theorem cesChoiceAggregate_hasDerivAt_price [Fintype ι] [DecidableEq ι] {α y : ℝ}
    {f p : ι → ℝ} (j : ι) (hf : 0 < f j) (hp : 0 < p j) :
    HasDerivAt (fun t => cesChoiceAggregate α f (Function.update p j t) y)
      (y * -(α * p j ^ (-α - 1) / f j ^ (-α))) (p j) := by
  have hs := continuousChoice_hasDerivAt_sum_update (fun k t => (t / f k) ^ (-α)) p j
    (cesChoice_term_hasDerivAt hf hp)
  exact hs.const_mul y

/-- The income derivative of (B.27): `∂G̃/∂y = Σ_k (p_k/f_k)^{−α}`. -/
theorem cesChoiceAggregate_hasDerivAt_income [Fintype ι] {α y : ℝ} {f p : ι → ℝ} :
    HasDerivAt (fun t => cesChoiceAggregate α f p t) (∑ k, (p k / f k) ^ (-α)) y := by
  have := (hasDerivAt_id y).mul_const (∑ k, (p k / f k) ^ (-α))
  simpa [cesChoiceAggregate] using this

/-- Feenstra, (B.28), p. 439: Roy's identity on the CES aggregate utility (B.27),
`−(∂G̃/∂p_j)/(∂G̃/∂y) = y α p_j^{−α−1} f_j^{α} / Σ_k (p_k/f_k)^{−α}`. -/
theorem equation_B_28 [Fintype ι] [DecidableEq ι] {α y Gp Gy : ℝ} {f p : ι → ℝ} (j : ι)
    (hf : 0 < f j) (hp : 0 < p j)
    (hGp : HasDerivAt (fun t => cesChoiceAggregate α f (Function.update p j t) y) Gp (p j))
    (hGy : HasDerivAt (fun t => cesChoiceAggregate α f p t) Gy y) :
    -(Gp / Gy) = cesChoiceDemand α f p y j := by
  rw [hGp.unique (cesChoiceAggregate_hasDerivAt_price j hf hp),
    hGy.unique cesChoiceAggregate_hasDerivAt_income, cesChoiceDemand]
  ring

/-- Feenstra, Example 3, p. 439: the CES demand (B.28) is the Theorem 2 (a) expected demand
`c_j P_j`, with `c_j = α y/p_j` (Roy's identity (B.23) on (B.26)) and the logit probability
`P_j = e^{V_j}/Σ_k e^{V_k}`; obtained by applying `continuousChoiceTheorem2_a` (all its
hypotheses discharged for `H` linear) and the invariance of Roy's ratio under `G̃ = exp G`. -/
theorem equation_B_28_theorem2 [Fintype ι] [Nonempty ι] {α y : ℝ}
    {f p : ι → ℝ} (j : ι) (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    continuousChoiceExpectedDemand (α * y / p j)
        (Real.exp (continuousChoiceUtility (cesChoicePhi α f) p y j) /
          ∑ k, Real.exp (continuousChoiceUtility (cesChoicePhi α f) p y k)) =
      cesChoiceDemand α f p y j := by
  classical
  set φ := cesChoicePhi α f with hφdef
  set H : (ι → ℝ) → ℝ := fun x => ∑ k, x k with hHdef
  have hφ : ∀ k, 0 < φ k (p k) := fun k => Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _
  have hHpos : 0 < H fun k => (φ k (p k))⁻¹ :=
    Finset.sum_pos (fun k _ => inv_pos.mpr (hφ k)) Finset.univ_nonempty
  have hHj : HasDerivAt (fun s => H (Function.update (fun k => (φ k (p k))⁻¹) j s)) 1
      (φ j (p j))⁻¹ :=
    continuousChoice_hasDerivAt_sum_update (fun _ t => t) (fun k => (φ k (p k))⁻¹) j
      (hasDerivAt_id _)
  set φ' := (f j)⁻¹ * α * (p j / f j) ^ (α - 1) with hφ'def
  have hφ' : HasDerivAt (φ j) φ' (p j) := by
    have h0 := ((hasDerivAt_id (p j)).div_const (f j)).rpow_const (p := α)
      (Or.inl (div_pos (hp j) (hf j)).ne')
    simp only [id_eq, one_div] at h0
    exact h0
  have hP := continuousChoice_logSumExp_hasDerivAt (continuousChoiceUtility φ p y) j
  have hVp := continuousChoiceUtility_hasDerivAt_price (y := y) (ε := 0) (hφ j) hφ'
  have hVy := continuousChoiceUtility_hasDerivAt_income (φ := φ j) (p := p j) (ε := 0) hy
  have hGp := continuousChoiceAggregate_hasDerivAt_price (H := H) (y := y) j (hφ j) hHpos hHj hφ'
  have hGy := continuousChoiceAggregate_hasDerivAt_income (H := H) (φ := φ) (p := p) hy
  have hT := continuousChoiceTheorem2_a continuousChoiceHomogeneous_sum j hy hφ hHpos hHj hφ'
    hP hVp hVy hGp hGy
  -- the Roy quantity `c_j = α y / p_j`
  have hc : -(-(φ' / φ j (p j)) / y⁻¹) = α * y / p j := by
    have hpf := div_pos (hp j) (hf j)
    simp only [hφ'def, hφdef, cesChoicePhi]
    rw [Real.rpow_sub_one hpf.ne']
    have := Real.rpow_pos_of_pos hpf α
    have := hf j
    field_simp
  rw [hc] at hT
  rw [hT]
  -- `exp G = G̃` near `p`, so Roy's ratio of `G` equals that of `G̃`
  have hev : ∀ᶠ t in 𝓝 (p j), Real.exp (continuousChoiceAggregate H φ (Function.update p j t) y)
      = cesChoiceAggregate α f (Function.update p j t) y := by
    filter_upwards [Ioi_mem_nhds (hp j)] with t ht
    refine equation_B_27 hy hf fun k => ?_
    by_cases hk : k = j
    · subst hk; simpa using ht
    · rw [Function.update_of_ne hk]; exact hp k
  have hTa := (cesChoiceAggregate_hasDerivAt_price (α := α) (y := y) j (hf j)
    (hp j)).congr_of_eventuallyEq hev
  have hev' : ∀ᶠ t in 𝓝 y, Real.exp (continuousChoiceAggregate H φ p t)
      = cesChoiceAggregate α f p t := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact equation_B_27 ht hf hp
  have hTb := (cesChoiceAggregate_hasDerivAt_income (α := α) (f := f) (p := p)
    (y := y)).congr_of_eventuallyEq hev'
  rw [← continuousChoice_roy_ratio_exp
    (a := fun t => continuousChoiceAggregate H φ (Function.update p j t) y)
    (b := fun t => continuousChoiceAggregate H φ p t)
    (by simp only [Function.update_eq_self]) hGp hGy hTa hTb]
  rw [cesChoiceDemand]
  ring

/-- Feenstra, p. 439: relative CES demand,
`X_i/X_j = (f_i/f_j)^α (p_i/p_j)^{−(1+α)}`. -/
theorem cesChoice_relativeDemand [Fintype ι] [Nonempty ι] {α y : ℝ} {f p : ι → ℝ} (i j : ι)
    (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    cesChoiceDemand α f p y i / cesChoiceDemand α f p y j =
      (f i / f j) ^ α * (p i / p j) ^ (-(1 + α)) := by
  have hS : 0 < ∑ k, (p k / f k) ^ (-α) :=
    Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _)
      Finset.univ_nonempty
  have he : -α - 1 = -(1 + α) := by ring
  simp only [cesChoiceDemand, he]
  rw [Real.div_rpow (hf i).le (hf j).le, Real.div_rpow (hp i).le (hp j).le,
    Real.rpow_neg (hf i).le, Real.rpow_neg (hf j).le]
  have := Real.rpow_pos_of_pos (hf i) α
  have := Real.rpow_pos_of_pos (hf j) α
  have := Real.rpow_pos_of_pos (hp i) (-(1 + α))
  have := Real.rpow_pos_of_pos (hp j) (-(1 + α))
  field_simp

/-- A relative demand of the form `C r^{−σ}` has elasticity `σ` in `ln r`:
`d ln(C e^{−σ s})/ds = −σ`. -/
theorem cesChoice_logRatio_hasDerivAt {C σ : ℝ} (hC : 0 < C) (s : ℝ) :
    HasDerivAt (fun s => Real.log (C * Real.exp s ^ (-σ))) (-σ) s := by
  have hfun : (fun s => Real.log (C * Real.exp s ^ (-σ))) = fun s => Real.log C + -σ * s := by
    funext s
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (Real.exp_pos s) _).ne',
      Real.log_rpow (Real.exp_pos s), Real.log_exp]
  rw [hfun]
  simpa using ((hasDerivAt_id s).const_mul (-σ)).const_add (Real.log C)

/-- Feenstra, p. 439: the elasticity of substitution of the CES system (B.27)–(B.28) is
`σ = 1 + α`: along relative prices `p_i/p_j = e^s`, `d ln(X_i/X_j)/ds = −(1 + α)`. -/
theorem cesChoice_elasticity {α fi fj : ℝ} (hfi : 0 < fi) (hfj : 0 < fj) (s : ℝ) :
    HasDerivAt (fun s => Real.log ((fi / fj) ^ α * Real.exp s ^ (-(1 + α)))) (-(1 + α)) s :=
  cesChoice_logRatio_hasDerivAt (Real.rpow_pos_of_pos (div_pos hfi hfj) α) s

/-- Feenstra, Example 3 with two products and the first price normalised to one: the CES
demand ratio `X_0/X_1` equals the Obstfeld–Rogoff ratio `C_T/C_N` of their (16), with
elasticity `θ = 1 + α` and weight `γ = f_0^α/(f_0^α + f_1^α)`. -/
theorem cesChoice_twoGood_obstfeldRogoff {α y p1 Z : ℝ} {f : Fin 2 → ℝ} (hα : 0 < α)
    (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp1 : 0 < p1) (hZ : Z ≠ 0) :
    cesChoiceDemand α f ![1, p1] y 0 / cesChoiceDemand α f ![1, p1] y 1 =
      ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandT
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) p1 Z /
        ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandN
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) p1 Z := by
  have hp : ∀ k, 0 < (![1, p1] : Fin 2 → ℝ) k := by
    intro k; fin_cases k
    · simp
    · simpa using hp1
  rw [cesChoice_relativeDemand 0 1 hα hy hf hp]
  have ha := Real.rpow_pos_of_pos (hf 0) α
  have hb := Real.rpow_pos_of_pos (hf 1) α
  have hγ0 : 0 < f 0 ^ α / (f 0 ^ α + f 1 ^ α) := by positivity
  have hγ1 : f 0 ^ α / (f 0 ^ α + f 1 ^ α) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hD := (ObstfeldRogoff.RealExchangeRate.CESIndex.cesDenom_pos (θ := 1 + α) hγ0 hγ1
    hp1).ne'
  have hq := Real.rpow_pos_of_pos hp1 (-(1 + α))
  simp only [ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandT,
    ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandN]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.div_rpow (hf 0).le (hf 1).le, one_div, Real.inv_rpow hp1.le,
    ← Real.rpow_neg hp1.le]
  have hab : f 0 ^ α + f 1 ^ α ≠ 0 := by positivity
  field_simp
  rw [← Real.rpow_add hp1, add_neg_cancel, Real.rpow_zero, add_sub_cancel_left, div_self hb.ne']

/-- Feenstra, p. 439: with two products the elasticity of substitution is `1 + α`, from the
Obstfeld–Rogoff elasticity theorem `cesDemand_elasticity` applied with `θ = 1 + α`. -/
theorem cesChoice_twoGood_elasticity {α y : ℝ} {f : Fin 2 → ℝ} (hα : 0 < α) (hy : 0 < y)
    (hf : ∀ k, 0 < f k) (x : ℝ) :
    HasDerivAt (fun x => Real.log (cesChoiceDemand α f ![1, Real.exp x] y 0 /
      cesChoiceDemand α f ![1, Real.exp x] y 1)) (1 + α) x := by
  have ha := Real.rpow_pos_of_pos (hf 0) α
  have hb := Real.rpow_pos_of_pos (hf 1) α
  have hγ0 : 0 < f 0 ^ α / (f 0 ^ α + f 1 ^ α) := by positivity
  have hγ1 : f 0 ^ α / (f 0 ^ α + f 1 ^ α) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hfun : (fun x => Real.log (cesChoiceDemand α f ![1, Real.exp x] y 0 /
      cesChoiceDemand α f ![1, Real.exp x] y 1)) = fun x => Real.log
        (ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandT
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) (Real.exp x) 1 /
        ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemandN
          (f 0 ^ α / (f 0 ^ α + f 1 ^ α)) (1 + α) (Real.exp x) 1) := by
    funext x
    rw [cesChoice_twoGood_obstfeldRogoff hα hy hf (Real.exp_pos x) one_ne_zero]
  rw [hfun]
  exact ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemand_elasticity hγ0 hγ1 one_ne_zero x

end Feenstra.DiscreteChoice
