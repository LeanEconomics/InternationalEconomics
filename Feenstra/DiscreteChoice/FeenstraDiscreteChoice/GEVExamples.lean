/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.GEVChoice
import FeenstraDiscreteChoice.NestedCESExample
import FeenstraDiscreteChoice.NestedLogit

/-! # The nested logit and the logit as instances of the general Theorem 1

Feenstra, Appendix B, Examples 1, 2 and 4, pp. 431–435 and 439–440.

* `nestedLogitMixed`: the mixed partials of the generator (B.14),
  `σ(σ-1)⋯(σ-n+1) I_g^{σ-n} ∏_{k ∈ S} x_k^{1/σ-1}/σ` with `σ = 1-ρ_g`, `n = |S|`, if all of `S` lies
  in group `g`, and zero otherwise; `nestedLogitH_mixedSigns` and `nestedLogitH_conditions`: (B.14)
  satisfies (i)–(iii) when `0 ≤ ρ_g < 1`.
* `equation_B_15_law`: there is exactly one probability law with the CDF (B.15);
  `equation_B_16_probability`: its choice probabilities are the nested logit shares (B.16);
  `nestedLogit_expectedMaximum`: `E max = ln Σ_g D_g^{1-ρ_g} + γ`.
* `gevLogitH_conditions`, `gevLogit_law_iff`: for `H = Σ x_j` the law is the product of standard
  Gumbel laws; `equation_B_9_gev`: (B.9) for any finite set of alternatives.
* `nestedLogit_law_ne_gumbel`: with two products in one group and `ρ = 1/2` the nested logit law is
  not the iid Gumbel law, so the general theorem has instances beyond the logit.
* `equation_B_30_gev`: the nested CES demand (B.30) is `c_j P_j`, (B.24), with `P_j` the choice
  probability under the nested logit law.
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology Function

variable {ι Γ : Type*}

/-- The falling factorial `s(s-1)⋯(s-n+1)` of a real number. -/
noncomputable def nestedLogitCoef (s : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (s - i)

theorem nestedLogitCoef_sign {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (n : ℕ) :
    0 ≤ (-1) ^ (n + 1 + 1) * nestedLogitCoef s (n + 1) := by
  induction n with
  | zero => simpa [nestedLogitCoef] using h0.le
  | succ n ih =>
    unfold nestedLogitCoef at ih ⊢
    rw [Finset.prod_range_succ, pow_succ]
    have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) - s := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast
      linarith
    calc (0 : ℝ) ≤ _ := mul_nonneg ih h2
      _ = _ := by ring

/-- The mixed partial derivatives of the nested-logit generator (B.14) in the variables `S`. -/
noncomputable def nestedLogitMixed [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ g, if ∀ k ∈ S, grp k = g then
    nestedLogitCoef (1 - ρ g) S.card * nestedLogitInner grp ρ x g ^ (1 - ρ g - S.card) *
      ∏ k ∈ S, 1 / (1 - ρ g) * x k ^ (1 / (1 - ρ g) - 1) else 0

theorem nestedLogitInner_hasDerivAt [Fintype ι] [DecidableEq ι] [DecidableEq Γ]
    (grp : ι → Γ) (ρ : Γ → ℝ) {x : ι → ℝ} (hx : ∀ k, 0 < x k) (j : ι) :
    HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) (grp j))
      (1 / (1 - ρ (grp j)) * x j ^ (1 / (1 - ρ (grp j)) - 1)) (x j) := by
  simp_rw [nestedLogitInner_update_self]
  exact (hasDerivAt_rpow_const (Or.inl (hx j).ne')).add_const _

theorem nestedLogitMixed_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) (ρ : Γ → ℝ) (S : Finset ι) {j : ι} (hj : j ∉ S) {x : ι → ℝ}
    (hx : ∀ k, 0 < x k) :
    HasDerivAt (fun t => nestedLogitMixed grp ρ S (update x j t))
      (nestedLogitMixed grp ρ (insert j S) x) (x j) := by
  unfold nestedLogitMixed
  refine HasDerivAt.fun_sum fun g _ => ?_
  have hprod : ∀ t, ∏ k ∈ S, 1 / (1 - ρ g) * update x j t k ^ (1 / (1 - ρ g) - 1) =
      ∏ k ∈ S, 1 / (1 - ρ g) * x k ^ (1 / (1 - ρ g) - 1) := fun t =>
    Finset.prod_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_of_not_mem hk hj)]
  simp_rw [hprod, Finset.forall_mem_insert]
  by_cases hS : ∀ k ∈ S, grp k = g
  · by_cases hg : grp j = g
    · subst hg
      simp only [eq_true hS, and_self, ↓reduceIte]
      have h1 := (nestedLogitInner_hasDerivAt grp ρ hx j).rpow_const
        (p := 1 - ρ (grp j) - S.card)
        (Or.inl (by rw [update_eq_self]; exact (nestedLogitInner_pos grp ρ hx j).ne'))
      have h2 := (h1.const_mul (nestedLogitCoef (1 - ρ (grp j)) S.card)).mul_const
        (∏ k ∈ S, 1 / (1 - ρ (grp j)) * x k ^ (1 / (1 - ρ (grp j)) - 1))
      rw [update_eq_self] at h2
      convert h2 using 1
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, nestedLogitCoef,
        Finset.prod_range_succ, ← nestedLogitCoef]
      push_cast
      rw [← sub_sub]
      ring
    · simp only [eq_true hS, hg, ↓reduceIte, false_and]
      simp_rw [nestedLogitInner_update_of_ne grp ρ x j _ (Ne.symm hg)]
      exact hasDerivAt_const _ _
  · simp only [eq_false hS, and_false, ↓reduceIte]
    exact hasDerivAt_const _ _

theorem nestedLogitMixed_continuousOn [Fintype ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) (ρ : Γ → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    ContinuousOn (nestedLogitMixed grp ρ S) {x | ∀ k, 0 < x k} := by
  unfold nestedLogitMixed
  refine continuousOn_finsetSum _ fun g _ => ?_
  by_cases hg : ∀ k ∈ S, grp k = g
  · simp only [eq_true hg, ↓reduceIte]
    obtain ⟨j, hj⟩ := hS
    have hpow : ∀ (k : ι) (r : ℝ),
        ContinuousOn (fun x : ι → ℝ => x k ^ r) {x | ∀ k, 0 < x k} := fun k r =>
      (continuous_apply k).continuousOn.rpow_const fun x hx => Or.inl (hx k).ne'
    have hin : ContinuousOn (fun x : ι → ℝ => nestedLogitInner grp ρ x g) {x | ∀ k, 0 < x k} := by
      unfold nestedLogitInner
      exact continuousOn_finsetSum _ fun k _ => hpow k _
    refine (continuousOn_const.mul (hin.rpow_const fun x hx => Or.inl ?_)).mul
      (continuousOn_finsetProd _ fun k _ => continuousOn_const.mul (hpow k _))
    rw [← hg j hj]
    exact (nestedLogitInner_pos grp ρ hx j).ne'
  · simp only [eq_false hg, ↓reduceIte]
    exact continuousOn_const

/-- Condition (iii) of Theorem 1 at every order for the nested-logit generator (B.14); this is
where `0 ≤ ρ_g < 1` is needed (Feenstra, p. 433). -/
theorem nestedLogitH_mixedSigns [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    gevMixedSigns (nestedLogitH grp ρ) (nestedLogitMixed grp ρ) := by
  refine ⟨?_, fun S j hj x hx => nestedLogitMixed_hasDerivAt grp ρ S hj hx,
    fun S hS => nestedLogitMixed_continuousOn grp ρ hS, fun S hS x hx => ?_⟩
  · funext x
    simp [nestedLogitMixed, nestedLogitH, nestedLogitCoef]
  · unfold nestedLogitMixed
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    split_ifs
    · have hs := nestedLogit_one_sub_pos hρ g
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hS).ne'
      have h1 := nestedLogitCoef_sign hs (by linarith [(hρ g).1]) n
      rw [show n + 1 = S.card from hn.symm] at h1
      rw [← mul_assoc, ← mul_assoc]
      refine mul_nonneg (mul_nonneg h1 (rpow_nonneg ?_ _)) (Finset.prod_nonneg fun k _ => ?_)
      · exact Finset.sum_nonneg fun k _ => rpow_nonneg (hx k).le _
      · exact mul_nonneg (one_div_pos.2 hs).le (rpow_nonneg (hx k).le _)
    · simp

/-- The nested-logit generator (B.14) satisfies all the conditions (i)–(iii) of Theorem 1. -/
theorem nestedLogitH_conditions [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    gevConditions (nestedLogitH grp ρ) :=
  ⟨nestedLogitH_homogeneous grp hρ, nestedLogitH_unbounded grp hρ, _,
    nestedLogitH_mixedSigns grp hρ⟩

/-- Feenstra (B.15), p. 433 (corrected sign): there is exactly one probability law on the random
utility terms with CDF `F(ε) = exp(-Σ_g (Σ_{j ∈ J_g} e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`. -/
theorem equation_B_15_law [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    ∃! μ : Measure (ι → ℝ), IsProbabilityMeasure μ ∧ ∀ ε : ι → ℝ,
      μ (Set.pi univ fun k => Iic (ε k)) =
        ENNReal.ofReal (exp (-∑ g, (∑ k ∈ Finset.univ.filter (fun k => grp k = g),
          exp (-ε k / (1 - ρ g))) ^ (1 - ρ g))) := by
  classical
  have h := mcfadden_gevLaw_existsUnique (nestedLogitH_conditions grp hρ)
  simpa only [gevLaw, equation_B_15] using h

/-- Feenstra (B.16), p. 434, as a probability: under the nested logit law (B.15) the probability
of choosing `j` is `s_j = s_{j|g} s̄_g`. -/
theorem equation_B_16_probability [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {μ : Measure (ι → ℝ)}
    (hμ : gevLaw (nestedLogitH grp ρ) μ) (u : ι → ℝ) (j : ι) :
    μ.real (gevChoiceEvent u j) = nestedLogitShare grp ρ u j := by
  classical
  exact (gev_choiceProbability_hasDerivAt (nestedLogitH_conditions grp hρ) hμ u j).unique
    (equation_B_16 grp hρ u j)

/-- (B.5) for the nested logit: `E max_k (u_k + ε_k) = ln Σ_g D_g^{1-ρ_g} + γ`. -/
theorem nestedLogit_expectedMaximum [Fintype ι] [Nonempty ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {μ : Measure (ι → ℝ)}
    (hμ : gevLaw (nestedLogitH grp ρ) μ) (u : ι → ℝ) :
    ∫ ε, gevMax u ε ∂μ =
      log (∑ g, nestedLogitD grp ρ u g ^ (1 - ρ g)) + eulerMascheroniConstant := by
  classical
  rw [gev_expectedMaximum (nestedLogitH_conditions grp hρ) hμ, gevG, nestedLogitH_exp]

/-- The logit generator (B.7) satisfies the conditions (i)–(iii): `H_j = 1` and all higher mixed
partials vanish. -/
theorem gevLogitH_conditions [Fintype ι] [DecidableEq ι] :
    gevConditions (ι := ι) gevLogitH := by
  refine ⟨gevLogitH_homogeneous, gevLogitH_unbounded,
    fun S x => if S = ∅ then gevLogitH x else if S.card = 1 then 1 else 0, by simp,
    fun S j hj x _ => ?_, fun S hS => ?_, fun S hS x _ => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa using gevLogitH_hasDerivAt x j
    · have hc : (insert j S).card ≠ 1 := by
        rw [Finset.card_insert_of_notMem hj]
        have := Finset.card_pos.2 hS
        omega
      simp only [hS.ne_empty, hc, Finset.insert_ne_empty, ↓reduceIte]
      exact hasDerivAt_const _ _
  · simp only [hS.ne_empty, ↓reduceIte]
    exact continuousOn_const
  · simp only [hS.ne_empty, ↓reduceIte]
    split_ifs with h
    · simp [h]
    · simp

/-- Logit as a special case, Feenstra (B.7)–(B.8), pp. 431–432: `μ` is the law with generator
`H = Σ x_j` if and only if it is the product of standard Gumbel laws. -/
theorem gevLogit_law_iff [Fintype ι] {μ : Measure (ι → ℝ)} :
    gevLaw gevLogitH μ ↔ μ = Measure.pi fun _ : ι => gumbelMeasure := by
  have := gumbelMeasure_isProbabilityMeasure
  have h : gevLaw gevLogitH (Measure.pi fun _ : ι => gumbelMeasure) :=
    ⟨inferInstance, fun ε => equation_B_8 ε⟩
  exact ⟨fun hμ => gevLaw_unique hμ h, fun hμ => hμ ▸ h⟩

/-- Feenstra (B.9), p. 432, from the general Theorem 1: with iid Gumbel terms over any finite set of
alternatives, `P_j = e^{u_j} / Σ_k e^{u_k}`. -/
theorem equation_B_9_gev [Fintype ι] (u : ι → ℝ) (j : ι) :
    (Measure.pi fun _ : ι => gumbelMeasure).real (gevChoiceEvent u j) =
      exp (u j) / ∑ k, exp (u k) := by
  classical
  have h := gev_choiceProbability gevLogitH_conditions (gevLogit_law_iff.2 rfl) u j
    (gevLogitH_hasDerivAt (fun k => exp (u k)) j)
  rwa [mul_one] at h

/-- The general theorem goes beyond the logit: with two products in one group and `ρ = 1/2`, no law
with the CDF (B.15) is the iid Gumbel law (at `ε = 0` the CDFs are `e^{-√2}` and `e^{-2}`). -/
theorem nestedLogit_law_ne_gumbel {μ : Measure (Fin 2 → ℝ)}
    (hμ : gevLaw (nestedLogitH (fun _ : Fin 2 => ()) fun _ => (1 / 2 : ℝ)) μ) :
    μ ≠ Measure.pi fun _ => gumbelMeasure := by
  intro h
  have h1 := hμ.2 fun _ => 0
  rw [(gevLogit_law_iff.2 h).2 fun _ => 0, gevCDF, gevCDF,
    ENNReal.ofReal_eq_ofReal_iff (exp_pos _).le (exp_pos _).le] at h1
  have h2 := neg_injective (exp_injective h1)
  norm_num [gevLogitH, nestedLogitH, nestedLogitInner, ← sqrt_eq_rpow] at h2
  have h3 := sq_sqrt (two_pos : (0 : ℝ) < 2).le
  rw [← h2] at h3
  norm_num at h3

theorem nestedLogitD_cesUtility [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) {ρ : Γ → ℝ}
    {α y : ℝ} {f p : ι → ℝ} (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) (g : Γ) :
    nestedLogitD grp ρ (continuousChoiceUtility (cesChoicePhi α f) p y) g =
      y ^ (1 / (1 - ρ g)) * nestedCesInclusive α ρ grp f p g := by
  unfold nestedLogitD nestedCesInclusive
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpf := div_pos (hp k) (hf k)
  rw [rpow_def_of_pos hy, rpow_def_of_pos hpf, ← exp_add, continuousChoiceUtility, cesChoicePhi,
    log_rpow hpf]
  congr 1
  ring

/-- Feenstra Example 4, (B.30), p. 440, as an expected demand: with `φ_j(p) = (p/f_j)^α` and the
nested logit law for the random terms, `c_j P_j = (αy/p_j) P_j` of (B.24) is the nested CES
demand. -/
theorem equation_B_30_gev [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {μ : Measure (ι → ℝ)}
    (hμ : gevLaw (nestedLogitH grp ρ) μ) {α y : ℝ} {f p : ι → ℝ} (hy : 0 < y)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) (j : ι) :
    continuousChoiceExpectedDemand (α * y / p j)
        (μ.real (gevChoiceEvent (continuousChoiceUtility (cesChoicePhi α f) p y) j)) =
      nestedCesDemand α ρ grp f p y j := by
  rw [equation_B_16_probability grp hρ hμ]
  unfold continuousChoiceExpectedDemand nestedLogitShare nestedLogitCondShare
    nestedLogitGroupShare nestedCesDemand
  have hpow : ∀ g, nestedLogitD grp ρ (continuousChoiceUtility (cesChoicePhi α f) p y) g ^
      (1 - ρ g) = y * nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
    intro g
    have h1 := (nestedLogit_one_sub_pos hρ g).ne'
    have h2 : 0 ≤ nestedCesInclusive α ρ grp f p g :=
      Finset.sum_nonneg fun k _ => (rpow_pos_of_pos (div_pos (hp k) (hf k)) _).le
    rw [nestedLogitD_cesUtility grp hy hf hp, mul_rpow (rpow_nonneg hy.le _) h2,
      ← rpow_mul hy.le, one_div_mul_cancel h1, rpow_one]
  have hpf := div_pos (hp j) (hf j)
  have hnum : exp (continuousChoiceUtility (cesChoicePhi α f) p y j / (1 - ρ (grp j))) =
      y ^ (1 / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j))) := by
    rw [rpow_def_of_pos hy, rpow_def_of_pos hpf, ← exp_add, continuousChoiceUtility, cesChoicePhi,
      log_rpow hpf]
    congr 1
    ring
  simp_rw [hpow]
  rw [hnum, nestedLogitD_cesUtility grp hy hf hp, ← Finset.mul_sum, mul_div_mul_left _ _ hy.ne',
    mul_div_mul_left _ _ (rpow_pos_of_pos hy _).ne', mul_assoc]

end Feenstra.DiscreteChoice
