/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.ExpectedMaximum

/-! # McFadden's generalised extreme value theorem (Theorem 1)

Feenstra, Appendix B, Theorem 1 (McFadden 1978, 1981), (B.4)–(B.6) and (B.5′), pp. 430–431.

* `gevCDF H ε = exp(-H(e^{-ε}))` (B.4) and `gevG H u = ln H(e^{u})` (B.5); `gevHomogeneous`
  (condition (i)), `gevUnbounded` (condition (ii)), `gevFirstOrderSign` (condition (iii) for
  `k = 1`).
* `gevPartial_homogeneous_zero`: under (i) the partials of `H` are homogeneous of degree zero.
* `gevG_hasDerivAt`: `∂G/∂u_j = e^{u_j} H_j(e^{u}) / H(e^{u})`.
* `gevCDF_hasDerivAt_coord`: the `j`-th partial of `F` is `gevDensityJ`
  `= F(ε) H_j(e^{-ε}) e^{-ε_j}`.
* `gev_diagonal_integral`: `∫ ∂_j F(t + u_j - u_1, …, t + u_j - u_N) dt = e^{u_j}H_j(e^u)/H(e^u)`.
* **Theorem 1, (B.6)** `mcfadden_choiceProbability`: if the choice probability is the diagonal
  integral of the `j`-th partial of `F` (the standard formula for a law with CDF `F`; taken as a
  hypothesis), then `P_j = ∂G/∂u_j`. `mcfadden_logit_instance`: the hypothesis holds for the iid
  Gumbel law (`gumbelPi`), so the theorem is not vacuous; `mcfadden_logit` is (B.6) for it.
* `mcfadden_choiceProbabilities_sum_one`: Euler's theorem gives `Σ_j ∂G/∂u_j = 1`.
* `gevG_add_const`: `G(u + c) = G(u) + c`; `equation_B_5_prime`: `G̃ = y + ln H(e^{β'z-αp+ξ})`;
  `gev_roy_identity`: `∂G̃/∂y = 1`, `∂G̃/∂p_j = -α ∂G/∂u_j`, so with `α = 1`,
  `P_j = -(∂G̃/∂p_j)/(∂G̃/∂y)` (Roy's identity at the aggregate level).
* `mcfadden_expectedUtility_logit`: for the logit, `E max_k (u_k + ε_k) = G(u) + γ` (the constant
  of (B.5) is Euler's `γ`).
* Logit generator (B.7): `gevLogitH`; `gevLogitH_homogeneous`, `gevLogitH_unbounded`,
  `gevLogitH_firstOrderSign`, `equation_B_7_B_8` (`F` is the product of Gumbel CDFs).
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology Function

variable {ι : Type*}

/-- The generalised extreme value CDF, Feenstra (B.4): `F(ε) = exp[-H(e^{-ε_1}, …, e^{-ε_N})]`. -/
noncomputable def gevCDF (H : (ι → ℝ) → ℝ) (ε : ι → ℝ) : ℝ :=
  exp (-H fun k => exp (-ε k))

/-- The aggregate utility function, Feenstra (B.5): `G(u) = ln H(e^{u_1}, …, e^{u_N})`. -/
noncomputable def gevG (H : (ι → ℝ) → ℝ) (u : ι → ℝ) : ℝ :=
  log (H fun k => exp (u k))

/-- Condition (i) of Theorem 1: `H` is homogeneous of degree one (on the positive orthant). -/
def gevHomogeneous (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ k, 0 < x k) → ∀ c : ℝ, 0 < c → H (c • x) = c * H x

/-- Condition (ii) of Theorem 1: `H → ∞` as any one argument tends to infinity. -/
def gevUnbounded [DecidableEq ι] (H : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ k, 0 < x k) → ∀ j, Tendsto (fun t => H (update x j t)) atTop atTop

/-- Condition (iii) of Theorem 1 for `k = 1`: `H_j` is the `j`-th partial derivative of `H` on the
positive orthant and is nonnegative. -/
def gevFirstOrderSign [DecidableEq ι] (H : (ι → ℝ) → ℝ) (Hj : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ k, 0 < x k) → ∀ j,
    HasDerivAt (fun t => H (update x j t)) (Hj j x) (x j) ∧ 0 ≤ Hj j x

/-- The `j`-th partial derivative of the GEV CDF: `F(ε) H_j(e^{-ε}) e^{-ε_j}`. -/
noncomputable def gevDensityJ (H : (ι → ℝ) → ℝ) (Hj : (ι → ℝ) → ℝ) (j : ι) (ε : ι → ℝ) : ℝ :=
  gevCDF H ε * Hj (fun k => exp (-ε k)) * exp (-ε j)

theorem gev_update_smul [DecidableEq ι] (x : ι → ℝ) (j : ι) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    update (c • x) j t = c • update x j (t / c) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [mul_div_cancel₀ t hc]
  · simp [hk]

theorem gev_update_pos [DecidableEq ι] {x : ι → ℝ} (hx : ∀ k, 0 < x k) (j : ι) {t : ℝ}
    (ht : 0 < t) :
    ∀ k, 0 < update x j t k := by
  intro k
  by_cases hk : k = j
  · subst hk
    simpa using ht
  · simpa [hk] using hx k

/-- Under (i), the partial derivatives of `H` are homogeneous of degree zero. -/
theorem gevPartial_homogeneous_zero [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    {x : ι → ℝ} (hx : ∀ k, 0 < x k) {c : ℝ} (hc : 0 < c) : Hj (c • x) = Hj x := by
  have hcx : ∀ k, 0 < (c • x) k := fun k => by simpa using mul_pos hc (hx k)
  have h1 := hder (c • x) hcx
  have hdiv : HasDerivAt (fun t : ℝ => t / c) (1 / c) (c * x j) := by
    simpa using (hasDerivAt_id (c * x j)).div_const c
  have h2 : HasDerivAt (fun t => c * H (update x j (t / c))) (c * (Hj x * (1 / c))) (c * x j) :=
    (HasDerivAt.comp_of_eq (c * x j) (hder x hx) hdiv (by field_simp)).const_mul c
  have hev : (fun t => H (update (c • x) j t)) =ᶠ[𝓝 (c * x j)]
      fun t => c * H (update x j (t / c)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (mul_pos hc (hx j) : (0 : ℝ) < c * x j)] with t ht
    rw [gev_update_smul x j hc.ne', hhom _ (gev_update_pos hx j (div_pos ht hc)) c hc]
  have h3 := h2.congr_of_eventuallyEq hev
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1.unique h3]
  field_simp

theorem gev_exp_update [DecidableEq ι] (u : ι → ℝ) (j : ι) (t : ℝ) :
    (fun k => exp (update u j t k)) = update (fun k => exp (u k)) j (exp t) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- The gradient of the aggregate utility: `∂G/∂u_j = e^{u_j} H_j(e^{u}) / H(e^{u})`. -/
theorem gevG_hasDerivAt [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι} (u : ι → ℝ)
    (hder : HasDerivAt (fun t => H (update (fun k => exp (u k)) j t)) (Hj fun k => exp (u k))
      (exp (u j)))
    (hpos : 0 < H fun k => exp (u k)) :
    HasDerivAt (fun t => gevG H (update u j t))
      (exp (u j) * Hj (fun k => exp (u k)) / H fun k => exp (u k)) (u j) := by
  have h1 : HasDerivAt (fun t => H (update (fun k => exp (u k)) j (exp t)))
      (Hj (fun k => exp (u k)) * exp (u j)) (u j) := hder.comp (u j) (hasDerivAt_exp (u j))
  have h2 : H (update (fun k => exp (u k)) j (exp (u j))) = H fun k => exp (u k) := by simp
  have h3 := h1.log (by rw [h2]; exact hpos.ne')
  simp only [gevG, gev_exp_update]
  convert h3 using 1
  rw [h2]
  ring

/-- The `j`-th partial derivative of `F = exp(-H(e^{-ε}))` is `F(ε) H_j(e^{-ε}) e^{-ε_j}`. -/
theorem gevCDF_hasDerivAt_coord [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (ε : ι → ℝ)
    (hder : HasDerivAt (fun t => H (update (fun k => exp (-ε k)) j t)) (Hj fun k => exp (-ε k))
      (exp (-ε j))) :
    HasDerivAt (fun t => gevCDF H (update ε j t)) (gevDensityJ H Hj j ε) (ε j) := by
  have hneg : ∀ t, update (fun k => exp (-ε k)) j (exp (-t)) =
      fun k => exp (-update ε j t k) := by
    intro t
    ext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  have h0 := hder.comp (ε j) (hasDerivAt_neg (ε j)).exp
  have h1 : HasDerivAt (fun t => H fun k => exp (-update ε j t k))
      (Hj (fun k => exp (-ε k)) * (exp (-ε j) * -1)) (ε j) := by
    convert h0 using 1
    funext t
    simp only [comp_apply]
    rw [← hneg t]
  have h2 := h1.neg.exp
  unfold gevCDF gevDensityJ
  convert h2 using 1
  simp only [Pi.neg_apply, update_eq_self, gevCDF]
  ring

/-- The diagonal integral of the `j`-th partial of `F`:
`∫ ∂_j F(t + u_j - u_1, …, t + u_j - u_N) dt = e^{u_j} H_j(e^{u}) / H(e^{u})`. -/
theorem gev_diagonal_integral [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    (u : ι → ℝ) (hpos : 0 < H fun k => exp (u k)) :
    ∫ t, gevDensityJ H Hj j (fun k => t + u j - u k) =
      exp (u j) * Hj (fun k => exp (u k)) / H fun k => exp (u k) := by
  have hxu : ∀ k, 0 < (fun k => exp (u k)) k := fun k => exp_pos _
  set a := exp (-u j) * H (fun k => exp (u k)) with ha
  have hapos : 0 < a := mul_pos (exp_pos _) hpos
  have hpt : ∀ t : ℝ, gevDensityJ H Hj j (fun k => t + u j - u k) =
      Hj (fun k => exp (u k)) * (exp (-t) * exp (-(a * exp (-t)))) := by
    intro t
    have hsm : (fun k => exp (-(t + u j - u k))) = exp (-t - u j) • fun k => exp (u k) := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, ← exp_add]
      congr 1
      ring
    unfold gevDensityJ gevCDF
    simp only []
    rw [hsm, hhom _ hxu _ (exp_pos _), gevPartial_homogeneous_zero hhom hder hxu (exp_pos _)]
    have he : exp (-t - u j) = exp (-t) * exp (-u j) := by rw [← exp_add]; ring_nf
    rw [he, ha]
    have : -(t + u j - u j) = -t := by ring
    rw [this]
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, gumbel_integral_scaled hapos, ha, exp_neg]
  field_simp

/-- **Theorem 1 (McFadden 1978, 1981)**, Feenstra (B.6), p. 431: for `H` homogeneous of degree
one (i) with partial derivatives `H_j`, if the choice probability `P_j` of (B.2) is given by the
diagonal integral of `∂_j F` (the formula valid for any law with CDF `F` of (B.4) and a density;
this is the hypothesis `hP`), then `P_j = ∂G/∂u_j` with `G = ln H(e^{u})` of (B.5). -/
theorem mcfadden_choiceProbability [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    (u : ι → ℝ) (hpos : 0 < H fun k => exp (u k)) {P : ℝ}
    (hP : P = ∫ t, gevDensityJ H Hj j (fun k => t + u j - u k)) :
    HasDerivAt (fun t => gevG H (update u j t)) P (u j) := by
  rw [hP, gev_diagonal_integral hhom hder u hpos]
  exact gevG_hasDerivAt u (hder _ fun k => exp_pos _) hpos

/-- Euler's theorem for `H`: the choice probabilities `e^{u_j}H_j(e^u)/H(e^u)` sum to one. -/
theorem mcfadden_choiceProbabilities_sum_one [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    {Hj : ι → (ι → ℝ) → ℝ}
    (hhom : gevHomogeneous H) (u : ι → ℝ) (hpos : 0 < H fun k => exp (u k))
    {L : (ι → ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt H L fun k => exp (u k))
    (hHj : ∀ j, Hj j (fun k => exp (u k)) = L (Pi.single j 1)) :
    ∑ j, exp (u j) * Hj j (fun k => exp (u k)) / H (fun k => exp (u k)) = 1 := by
  set x : ι → ℝ := fun k => exp (u k) with hx
  have hxpos : ∀ k, 0 < x k := fun k => exp_pos _
  have h1 : HasDerivAt (fun c : ℝ => H (c • x)) (L x) 1 := by
    have hs : HasDerivAt (fun c : ℝ => c • x) ((1 : ℝ) • x) 1 := (hasDerivAt_id 1).smul_const x
    rw [one_smul] at hs
    have hL' : HasFDerivAt H L ((1 : ℝ) • x) := by rw [one_smul]; exact hL
    exact hL'.comp_hasDerivAt (1 : ℝ) hs
  have h2 : HasDerivAt (fun c : ℝ => c * H x) (H x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (H x)
  have hev : (fun c : ℝ => H (c • x)) =ᶠ[𝓝 1] fun c => c * H x := by
    filter_upwards [isOpen_Ioi.mem_nhds (one_pos : (0 : ℝ) < 1)] with c hc
    exact hhom x hxpos c hc
  have h3 : L x = H x := h1.unique (h2.congr_of_eventuallyEq hev)
  have h4 : L x = ∑ j, x j * L (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum, map_smul]
  rw [← Finset.sum_div]
  simp_rw [hHj]
  rw [div_eq_one_iff_eq hpos.ne', ← h3, h4]

/-- Translation: `G(u_1 + c, …, u_N + c) = G(u) + c`, by the linear homogeneity of `H`. -/
theorem gevG_add_const {H : (ι → ℝ) → ℝ} (hhom : gevHomogeneous H) (u : ι → ℝ)
    (hpos : 0 < H fun k => exp (u k)) (c : ℝ) :
    gevG H (fun k => u k + c) = gevG H u + c := by
  unfold gevG
  have : (fun k => exp (u k + c)) = exp c • fun k => exp (u k) := by
    ext k
    simp [exp_add, mul_comm]
  rw [this, hhom _ (fun k => exp_pos _) _ (exp_pos _), log_mul (exp_pos _).ne' hpos.ne', log_exp,
    add_comm]

/-- Berry's linear utility (B.3): `u_j = y + β'z_j - αp_j + ξ_j`. -/
noncomputable def gevBerryUtility {m : ℕ} (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (j : ι) : ℝ :=
  y + ∑ l, β l * z j l - α * p j + ξ j

/-- The transformed aggregate utility `G̃(p, z, y) = G(u(p, z, y))` of (B.5′). -/
noncomputable def gevGTilde {m : ℕ} (H : (ι → ℝ) → ℝ) (β : Fin m → ℝ) (α : ℝ)
    (z : ι → Fin m → ℝ) (ξ : ι → ℝ) (p : ι → ℝ) (y : ℝ) : ℝ :=
  gevG H (gevBerryUtility β α y z p ξ)

/-- Feenstra (B.5′), p. 431: `G̃ = y + ln H(e^{β'z_1 - αp_1 + ξ_1}, …)`. -/
theorem equation_B_5_prime {m : ℕ} {H : (ι → ℝ) → ℝ} (hhom : gevHomogeneous H)
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ)
    (hpos : 0 < H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)) :
    gevGTilde H β α z ξ p y = y + log (H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)) := by
  have h := gevG_add_const hhom (fun k => ∑ l, β l * z k l - α * p k + ξ k) hpos y
  unfold gevGTilde gevBerryUtility
  have he : (fun j => y + ∑ l, β l * z j l - α * p j + ξ j) =
      fun k => (∑ l, β l * z k l - α * p k + ξ k) + y := by
    funext j
    ring
  rw [he, h, gevG, add_comm]

/-- Roy's identity at the aggregate level, Feenstra p. 431: `∂G̃/∂y = 1` and
`∂G̃/∂p_j = -α ∂G/∂u_j`. -/
theorem gev_roy_identity [DecidableEq ι] {m : ℕ} {H : (ι → ℝ) → ℝ} {Hj : (ι → ℝ) → ℝ} {j : ι}
    (hhom : gevHomogeneous H)
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j))
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ)
    (hposall : ∀ v : ι → ℝ, 0 < H fun k => exp (v k)) :
    HasDerivAt (fun y' => gevGTilde H β α z ξ p y') 1 y ∧
      HasDerivAt (fun q => gevGTilde H β α z ξ (update p j q) y)
        (-α * (exp (gevBerryUtility β α y z p ξ j) *
          Hj (fun k => exp (gevBerryUtility β α y z p ξ k)) /
            H fun k => exp (gevBerryUtility β α y z p ξ k))) (p j) := by
  constructor
  · have h : (fun y' => gevGTilde H β α z ξ p y') =
        fun y' => y' + log (H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)) := by
      funext y'
      exact equation_B_5_prime hhom β α y' z p ξ (hposall _)
    rw [h]
    simpa using (hasDerivAt_id y).add_const
      (log (H fun k => exp (∑ l, β l * z k l - α * p k + ξ k)))
  · set u := gevBerryUtility β α y z p ξ with hu
    have hG := gevG_hasDerivAt u (hder _ fun k => exp_pos _) (hposall u)
    have hlin : HasDerivAt (fun q => u j + (-α) * (q - p j)) (-α) (p j) := by
      have := (((hasDerivAt_id (p j)).sub_const (p j)).const_mul (-α)).const_add (u j)
      simpa using this
    have hcomp := HasDerivAt.comp_of_eq (p j) hG hlin (by simp)
    have heq : (fun q => gevGTilde H β α z ξ (update p j q) y) =
        (fun t => gevG H (update u j t)) ∘ fun q => u j + (-α) * (q - p j) := by
      funext q
      simp only [comp_apply, gevGTilde]
      congr 1
      ext k
      by_cases hk : k = j
      · subst hk
        simp [hu, gevBerryUtility]
        ring
      · simp [hu, gevBerryUtility, hk]
    rw [heq]
    convert hcomp using 1
    ring

/-- The logit generator (B.7): `H(x) = Σ_j x_j`. -/
def gevLogitH [Fintype ι] (x : ι → ℝ) : ℝ := ∑ k, x k

theorem gevLogitH_homogeneous [Fintype ι] : gevHomogeneous (ι := ι) gevLogitH := by
  intro x _ c _
  simp [gevLogitH, Finset.mul_sum]

theorem gevLogitH_hasDerivAt [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevLogitH (update x j t)) 1 (x j) := by
  have h : (fun t => gevLogitH (update x j t)) = fun t => t + ∑ k ∈ Finset.univ.erase j, x k := by
    funext t
    unfold gevLogitH
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [h]
  simpa using (hasDerivAt_id (x j)).add_const (∑ k ∈ Finset.univ.erase j, x k)

/-- Condition (iii), first order, for the logit generator: `H_j = 1 ≥ 0`. -/
theorem gevLogitH_firstOrderSign [Fintype ι] [DecidableEq ι] :
    gevFirstOrderSign (ι := ι) gevLogitH fun _ _ => 1 :=
  fun x _ j => ⟨gevLogitH_hasDerivAt x j, zero_le_one⟩

/-- Condition (ii) for the logit generator. -/
theorem gevLogitH_unbounded [Fintype ι] [DecidableEq ι] : gevUnbounded (ι := ι) gevLogitH := by
  intro x _ j
  have h : (fun t => gevLogitH (update x j t)) = fun t => t + ∑ k ∈ Finset.univ.erase j, x k := by
    funext t
    unfold gevLogitH
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  rw [h]
  exact tendsto_atTop_add_const_right _ _ tendsto_id

/-- Feenstra (B.7)–(B.8), p. 432: with the logit generator, `F` of (B.4) is the product of the
Gumbel CDFs, `F(ε) = ∏_j exp(-e^{-ε_j})`. -/
theorem equation_B_7_B_8 [Fintype ι] (ε : ι → ℝ) : gevCDF gevLogitH ε = ∏ k, gumbelCDF (ε k) := by
  unfold gevCDF gevLogitH gumbelCDF
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

/-- Non-vacuity of the hypothesis of `mcfadden_choiceProbability`: for iid Gumbel errors (the joint
law `gumbelPi n`, whose CDF is `gevCDF gevLogitH`), the choice probability equals the diagonal
integral of `∂_j F`. -/
theorem mcfadden_logit_instance {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (gumbelPi n).real (logitChoiceEvent u j) =
      ∫ t, gevDensityJ gevLogitH (fun _ => 1) j (fun k => t + u j - u k) := by
  rw [logitChoiceProbability_real, gev_diagonal_integral gevLogitH_homogeneous
    (fun x _ => gevLogitH_hasDerivAt x j) u
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)]
  simp [gevLogitH]

/-- Theorem 1 (B.6) for the logit: the Gumbel choice probability is `∂G/∂u_j` with
`G = ln Σ_k e^{u_k}`. -/
theorem mcfadden_logit {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    HasDerivAt (fun t => gevG gevLogitH (update u j t)) ((gumbelPi n).real (logitChoiceEvent u j))
      (u j) :=
  mcfadden_choiceProbability gevLogitH_homogeneous (fun x _ => gevLogitH_hasDerivAt x j) u
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty) (mcfadden_logit_instance u j)

/-- Theorem 1, the expected-utility claim of (B.5), logit case: expected maximum utility is
`G(u) + γ`, so `G` is expected utility up to the constant `γ`. -/
theorem mcfadden_expectedUtility_logit {n : ℕ} (u : Fin (n + 1) → ℝ) :
    ∫ ε, logitMax u ε ∂gumbelPi n = gevG gevLogitH u + eulerMascheroniConstant := by
  rw [expectedMaximum_logit]
  rfl

end Feenstra.DiscreteChoice
