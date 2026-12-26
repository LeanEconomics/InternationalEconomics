/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.GEV

/-! # Example 1: the logit demand system

Feenstra, Appendix B, Example 1, (B.9)–(B.13) and IIA, pp. 431–433.

* `logitShare u j = e^{u_j} / Σ_k e^{u_k}`; positive, sums to one, below one when there is a
  second alternative.
* `equation_B_9`: the shares are the gradient of `G = ln Σ_k e^{u_k}` (Theorem 1 with (B.7)), and
  `equation_B_9_berry`: with (B.3) income `y` cancels.
* `logitShare_eq_gumbel`: the shares are the iid Gumbel choice probabilities.
* `equation_B_10`: `ln s_j - ln s_0 = β'z_j - αp_j + ξ_j` when the outside option's utility is `y`;
  `equation_B_10_outside_zero`: with `u_0 = 0` literally, income `y` stays in the equation.
* `logit_logShare_hasDerivAt`: `∂ ln s_j / ∂u_i = 1{i = j} - s_i`;
  `logit_logShare_price_hasDerivAt`: `∂ ln s_j / ∂p_j = -α(1 - s_j)`.
* `logit_iia`, `logit_iia_independent`: `s_j / s_k = e^{u_j - u_k}`, independent of any third
  product; `logit_crossElasticity_equal`: `∂ ln s_j/∂u_i = ∂ ln s_k/∂u_i` for `i ≠ j, k`.
* `equation_B_11_B_12`: the single-product pricing condition `p = g - s/(∂s/∂p) = g - (∂ ln s/∂p)⁻¹`
  at a profit maximum; `equation_B_13`: `p_j = γ'z_j + 1/(α(1 - s_j)) + ω_j` for the logit.
-/

namespace Feenstra.DiscreteChoice

open Real Filter Function

variable {ι : Type*}

/-- Logit choice probabilities / market shares, Feenstra (B.9): `s_j = e^{u_j} / Σ_k e^{u_k}`. -/
noncomputable def logitShare [Fintype ι] (u : ι → ℝ) (j : ι) : ℝ :=
  exp (u j) / ∑ k, exp (u k)

theorem logit_sum_exp_pos [Fintype ι] [Nonempty ι] (u : ι → ℝ) : 0 < ∑ k, exp (u k) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem logitShare_pos [Fintype ι] [Nonempty ι] (u : ι → ℝ) (j : ι) : 0 < logitShare u j :=
  div_pos (exp_pos _) (logit_sum_exp_pos u)

theorem logitShare_sum_one [Fintype ι] [Nonempty ι] (u : ι → ℝ) : ∑ j, logitShare u j = 1 := by
  unfold logitShare
  rw [← Finset.sum_div, div_self (logit_sum_exp_pos u).ne']

/-- With a second alternative, every logit share is below one. -/
theorem logitShare_lt_one [Fintype ι] (u : ι → ℝ) {j k : ι} (hkj : k ≠ j) :
    logitShare u j < 1 := by
  classical
  have hne : Nonempty ι := ⟨j⟩
  unfold logitShare
  rw [div_lt_one (logit_sum_exp_pos u), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h1 : exp (u k) ≤ ∑ i ∈ Finset.univ.erase j, exp (u i) :=
    Finset.single_le_sum (fun _ _ => (exp_pos _).le) (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
  have h2 := exp_pos (u k)
  linarith

/-- Feenstra (B.9), p. 432: the logit shares are `∂G/∂u_j` for `G = ln Σ_k e^{u_k}`, Theorem 1 with
the generator (B.7). -/
theorem equation_B_9 [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevG gevLogitH (update u j t)) (logitShare u j) (u j) := by
  have h := gevG_hasDerivAt (H := gevLogitH) (Hj := fun _ => 1) (j := j) u
    (gevLogitH_hasDerivAt _ j) (logit_sum_exp_pos u)
  simpa [logitShare, gevLogitH] using h

/-- (B.9) in Berry's utilities (B.3): income `y` cancels,
`s_j = e^{β'z_j - αp_j + ξ_j} / Σ_k e^{β'z_k - αp_k + ξ_k}`. -/
theorem equation_B_9_berry [Fintype ι] {m : ℕ} (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (j : ι) :
    logitShare (gevBerryUtility β α y z p ξ) j =
      exp (∑ l, β l * z j l - α * p j + ξ j) / ∑ k, exp (∑ l, β l * z k l - α * p k + ξ k) := by
  unfold logitShare gevBerryUtility
  have h : ∀ k, exp (y + ∑ l, β l * z k l - α * p k + ξ k) =
      exp y * exp (∑ l, β l * z k l - α * p k + ξ k) := by
    intro k
    rw [← exp_add]
    ring_nf
  simp_rw [h]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (exp_pos y).ne']

/-- The logit shares are the iid Gumbel choice probabilities of (B.2) (the logit theorem). -/
theorem logitShare_eq_gumbel {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    logitShare u j = (gumbelPi n).real (logitChoiceEvent u j) :=
  (logitChoiceProbability_real u j).symm

theorem logit_log_share [Fintype ι] [Nonempty ι] (u : ι → ℝ) (j : ι) :
    log (logitShare u j) = u j - log (∑ k, exp (u k)) := by
  unfold logitShare
  rw [log_div (exp_pos _).ne' (logit_sum_exp_pos u).ne', log_exp]

/-- Feenstra (B.10), p. 432: with an outside option `o` whose utility is income `y` (so that the
utility of `j` relative to it is `β'z_j - αp_j + ξ_j`), `ln s_j - ln s_0 = β'z_j - αp_j + ξ_j`. -/
theorem equation_B_10 [Fintype ι] [Nonempty ι] {m : ℕ} (β : Fin m → ℝ) (α y : ℝ)
    (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (o : ι) (u : ι → ℝ) (hu : ∀ j, j ≠ o →
      u j = gevBerryUtility β α y z p ξ j) (ho : u o = y) (j : ι) (hj : j ≠ o) :
    log (logitShare u j) - log (logitShare u o) = ∑ l, β l * z j l - α * p j + ξ j := by
  rw [logit_log_share, logit_log_share, hu j hj, ho, gevBerryUtility]
  ring

/-- (B.10) with the outside utility literally `u_0 = 0` and `u_j` from (B.3): income stays,
`ln s_j - ln s_0 = y + β'z_j - αp_j + ξ_j`. -/
theorem equation_B_10_outside_zero [Fintype ι] [Nonempty ι] {m : ℕ} (β : Fin m → ℝ) (α y : ℝ)
    (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (o : ι) (u : ι → ℝ) (hu : ∀ j, j ≠ o →
      u j = gevBerryUtility β α y z p ξ j) (ho : u o = 0) (j : ι) (hj : j ≠ o) :
    log (logitShare u j) - log (logitShare u o) = y + ∑ l, β l * z j l - α * p j + ξ j := by
  rw [logit_log_share, logit_log_share, hu j hj, ho, gevBerryUtility]
  ring

/-- The gradient of log-sum-exp: `∂ ln Σ_k e^{u_k} / ∂u_i = s_i`. -/
theorem logit_logSumExp_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => log (∑ k, exp (update u i t k))) (logitShare u i) (u i) := by
  simpa [gevG, gevLogitH] using equation_B_9 u i

/-- `∂ ln s_j / ∂u_i = 1{i = j} - s_i`. -/
theorem logit_logShare_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t => log (logitShare (update u i t) j))
      ((if j = i then 1 else 0) - logitShare u i) (u i) := by
  simp_rw [logit_log_share]
  refine HasDerivAt.sub ?_ (logit_logSumExp_hasDerivAt u i)
  by_cases h : j = i
  · subst h
    simpa using hasDerivAt_id' (u j)
  · simpa [h] using hasDerivAt_const (u i) (u j)

/-- The own-price derivative of the log logit share, Feenstra p. 432: with
`u_j = y + β'z_j - αp_j + ξ_j`, `∂ ln s_j / ∂p_j = -α(1 - s_j)`. -/
theorem logit_logShare_price_hasDerivAt [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (j : ι) :
    HasDerivAt (fun q => log (logitShare (gevBerryUtility β α y z (update p j q) ξ) j))
      (-α * (1 - logitShare (gevBerryUtility β α y z p ξ) j)) (p j) := by
  set u := gevBerryUtility β α y z p ξ with hu
  have h1 := logit_logShare_hasDerivAt u j j
  simp only [↓reduceIte] at h1
  have hlin : HasDerivAt (fun q => u j + (-α) * (q - p j)) (-α) (p j) := by
    have := (((hasDerivAt_id (p j)).sub_const (p j)).const_mul (-α)).const_add (u j)
    simpa using this
  have h2 := HasDerivAt.comp_of_eq (p j) h1 hlin (by simp)
  have heq : (fun q => log (logitShare (gevBerryUtility β α y z (update p j q) ξ) j)) =
      (fun t => log (logitShare (update u j t) j)) ∘ fun q => u j + (-α) * (q - p j) := by
    funext q
    simp only [comp_apply]
    congr 2
    ext k
    by_cases hk : k = j
    · subst hk
      simp [hu, gevBerryUtility]
      ring
    · simp [hu, gevBerryUtility, hk]
  rw [heq]
  convert h2 using 1
  ring

/-- Independence of irrelevant alternatives, Feenstra p. 433: `s_j / s_k = e^{u_j - u_k}`. -/
theorem logit_iia [Fintype ι] [Nonempty ι] (u : ι → ℝ) (j k : ι) :
    logitShare u j / logitShare u k = exp (u j - u k) := by
  unfold logitShare
  rw [div_div_div_cancel_right₀ (logit_sum_exp_pos u).ne', exp_sub]

/-- IIA: `s_j / s_k` does not depend on the utility (price, characteristics) of any third
product: it is the same at any `u'` with the same `u_j, u_k`. -/
theorem logit_iia_independent [Fintype ι] [Nonempty ι] (u u' : ι → ℝ) (j k : ι)
    (hj : u' j = u j) (hk : u' k = u k) :
    logitShare u' j / logitShare u' k = logitShare u j / logitShare u k := by
  rw [logit_iia, logit_iia, hj, hk]

/-- The consequence of IIA noted on p. 433: the cross-effects of a third product `i` on `j` and on
`k` are equal, `∂ ln s_j/∂u_i = ∂ ln s_k/∂u_i = -s_i`. -/
theorem logit_crossElasticity_equal [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : ι → ℝ)
    {i j k : ι} (hj : j ≠ i) (hk : k ≠ i) :
    HasDerivAt (fun t => log (logitShare (update u i t) j)) (-logitShare u i) (u i) ∧
      HasDerivAt (fun t => log (logitShare (update u i t) k)) (-logitShare u i) (u i) := by
  constructor
  · simpa [hj] using logit_logShare_hasDerivAt u i j
  · simpa [hk] using logit_logShare_hasDerivAt u i k

/-- Feenstra (B.11)–(B.12), p. 432: if price `p` maximises (locally) the single-product profit
`π(q) = (q - g) s(q)` and `s` has derivative `s' ≠ 0` at `p`, then
`p = g - s/(∂s/∂p) = g - (∂ ln s/∂p)⁻¹`. -/
theorem equation_B_11_B_12 {s : ℝ → ℝ} {s' p g : ℝ} (hs : HasDerivAt s s' p) (hs' : s' ≠ 0)
    (hmax : IsLocalMax (fun q => (q - g) * s q) p) :
    p = g - s p / s' ∧ p = g - (s' / s p)⁻¹ := by
  have hπ : HasDerivAt (fun q => (q - g) * s q) (1 * s p + (p - g) * s') p :=
    ((hasDerivAt_id p).sub_const g).mul hs
  have h0 := hmax.hasDerivAt_eq_zero hπ
  have hp : p = g - s p / s' := by
    field_simp
    linarith
  refine ⟨hp, ?_⟩
  rw [inv_div]
  exact hp

/-- Feenstra (B.13), p. 432: for the logit with marginal cost `g_j = γ'z_j + ω_j`, a locally
profit-maximising price satisfies `p_j = γ'z_j + 1/(α(1 - s_j)) + ω_j`. -/
theorem equation_B_13 [Fintype ι] [DecidableEq ι] {m : ℕ} (β γ : Fin m → ℝ) {α : ℝ} (hα : 0 < α)
    (y : ℝ) (z : ι → Fin m → ℝ) (p ξ ω : ι → ℝ) {j k : ι} (hkj : k ≠ j)
    (hmax : IsLocalMax (fun q => (q - (∑ l, γ l * z j l + ω j)) *
      logitShare (gevBerryUtility β α y z (update p j q) ξ) j) (p j)) :
    p j = ∑ l, γ l * z j l + 1 / (α * (1 - logitShare (gevBerryUtility β α y z p ξ) j)) + ω j := by
  have : Nonempty ι := ⟨j⟩
  set u := gevBerryUtility β α y z p ξ with hu
  set S := fun q => logitShare (gevBerryUtility β α y z (update p j q) ξ) j with hS
  have hSpos : ∀ q, 0 < S q := fun q => logitShare_pos _ _
  have hlog := logit_logShare_price_hasDerivAt β α y z p ξ j
  have hderS : HasDerivAt S (S (p j) * (-α * (1 - logitShare u j))) (p j) := by
    have h : HasDerivAt (fun q => exp (log (S q)))
        (exp (log (S (p j))) * (-α * (1 - logitShare u j))) (p j) := hlog.exp
    have he : (fun q => exp (log (S q))) = S := by
      funext q
      exact exp_log (hSpos q)
    rw [he, exp_log (hSpos _)] at h
    exact h
  have hlt := logitShare_lt_one u hkj
  have hne : S (p j) * (-α * (1 - logitShare u j)) ≠ 0 := by
    have := hSpos (p j)
    have : 0 < 1 - logitShare u j := by linarith
    have : 0 < S (p j) * (α * (1 - logitShare u j)) := by positivity
    nlinarith
  obtain ⟨h1, -⟩ := equation_B_11_B_12 hderS hne hmax
  rw [h1]
  have := hSpos (p j)
  have : 0 < 1 - logitShare u j := by linarith
  field_simp
  ring

end Feenstra.DiscreteChoice
