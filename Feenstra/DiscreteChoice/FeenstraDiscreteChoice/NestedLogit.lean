/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.Logit

/-! # Example 2: the nested logit demand system

Feenstra, Appendix B, Example 2, (B.14)–(B.20), pp. 433–435. Products (the outside option
included) are indexed by a finite type `ι`, groups by `Γ`; `grp j` is the group of `j` and
`0 ≤ ρ_g < 1`.

* `nestedLogitH` (B.14): `H(x) = Σ_g (Σ_{j ∈ J_g} x_j^{1/(1-ρ_g)})^{1-ρ_g}`;
  `nestedLogitH_homogeneous` (condition (i)), `nestedLogitH_unbounded` (condition (ii)),
  `nestedLogitH_hasDerivAt` and `nestedLogitH_firstOrderSign` (condition (iii) for `k = 1`).
* `equation_B_15`: the CDF (B.4) for this `H` is `exp(-Σ_g (Σ_j e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`;
  `equation_B_15_printed_false`: the printed (B.15), with the minus sign inside the inner sum, is
  a different function (identically `1` for one product and `ρ = 1/2`).
* `nestedLogitD` (inclusive value `D_g`), `nestedLogitShare` (B.16) `= s_{j|g} · s̄_g`;
  `equation_B_16`: the shares are `∂G/∂u_j` for `G = ln H(e^{u})` (Theorem 1);
  `nestedLogit_mcfadden`: Theorem 1 (B.6) for the nested logit (given the diagonal formula);
  `nestedLogitShare_sum_one`.
* `equation_B_18`, `nestedLogit_groupShare_ratio` (`s̄_g / s_0 = D_g^{1-ρ_g}`), `equation_B_19`.
* `nestedLogit_logShare_hasDerivAt`: `∂ ln s_j/∂u_j = [1 - ρ_g s_{j|g} - (1-ρ_g)s_j]/(1-ρ_g)`;
  `equation_B_20`: the pricing rule `p_j = γ'z_j + (1-ρ_g)/(α[1 - ρ_g s_{j|g} - (1-ρ_g)s_j]) + ω_j`.
* `nestedLogitShare_rho_zero`: with all `ρ_g = 0` the nested logit is the logit.
-/

namespace Feenstra.DiscreteChoice

open Real Filter Function

variable {ι Γ : Type*}

/-- The inner sum of (B.14) for group `g`: `Σ_{k ∈ J_g} x_k^{1/(1-ρ_g)}`. -/
noncomputable def nestedLogitInner [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (x : ι → ℝ) (g : Γ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => grp k = g), x k ^ (1 / (1 - ρ g))

/-- McFadden's nested-logit generator, Feenstra (B.14):
`H(x) = Σ_g (Σ_{j ∈ J_g} x_j^{1/(1-ρ_g)})^{1-ρ_g}`. -/
noncomputable def nestedLogitH [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (x : ι → ℝ) : ℝ :=
  ∑ g, nestedLogitInner grp ρ x g ^ (1 - ρ g)

/-- The inclusive value of group `g`, Feenstra p. 434: `D_g = Σ_{k ∈ J_g} e^{u_k/(1-ρ_g)}`. -/
noncomputable def nestedLogitD [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (g : Γ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => grp k = g), exp (u k / (1 - ρ g))

/-- The within-group share `s_{j|g} = e^{u_j/(1-ρ_g)} / D_g`. -/
noncomputable def nestedLogitCondShare [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) : ℝ :=
  exp (u j / (1 - ρ (grp j))) / nestedLogitD grp ρ u (grp j)

/-- The group share `s̄_g = D_g^{1-ρ_g} / Σ_h D_h^{1-ρ_h}`. -/
noncomputable def nestedLogitGroupShare [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) (g : Γ) : ℝ :=
  nestedLogitD grp ρ u g ^ (1 - ρ g) / ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h)

/-- The nested logit choice probabilities, Feenstra (B.16): `s_j = s_{j|g} · s̄_g`. -/
noncomputable def nestedLogitShare [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) (j : ι) : ℝ :=
  nestedLogitCondShare grp ρ u j * nestedLogitGroupShare grp ρ u (grp j)

theorem nestedLogit_one_sub_pos {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (g : Γ) :
    0 < 1 - ρ g := by
  linarith [(hρ g).2]

theorem nestedLogitInner_exp [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (g : Γ) : nestedLogitInner grp ρ (fun k => exp (u k)) g = nestedLogitD grp ρ u g := by
  unfold nestedLogitInner nestedLogitD
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← exp_mul]
  ring_nf

theorem nestedLogitD_pos [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (j : ι) : 0 < nestedLogitD grp ρ u (grp j) :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨j, by simp⟩

theorem nestedLogitD_nonneg [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (u : ι → ℝ)
    (g : Γ) : 0 ≤ nestedLogitD grp ρ u g :=
  Finset.sum_nonneg fun _ _ => (exp_pos _).le

theorem nestedLogit_denom_pos [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) : 0 < ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h) := by
  have h1 : nestedLogitD grp ρ u (grp j) ^ (1 - ρ (grp j)) ≤
      ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h) :=
    Finset.single_le_sum (f := fun h => nestedLogitD grp ρ u h ^ (1 - ρ h))
      (fun h _ => rpow_nonneg (nestedLogitD_nonneg grp ρ u h) _) (Finset.mem_univ _)
  have h2 := rpow_pos_of_pos (nestedLogitD_pos grp ρ u j) (1 - ρ (grp j))
  linarith

/-- The generator (B.14) evaluated at `e^{u}` is `Σ_g D_g^{1-ρ_g}`. -/
theorem nestedLogitH_exp [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) :
    nestedLogitH grp ρ (fun k => exp (u k)) = ∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h) := by
  unfold nestedLogitH
  simp_rw [nestedLogitInner_exp]

/-- Condition (i) of Theorem 1 for (B.14): `H` is homogeneous of degree one. -/
theorem nestedLogitH_homogeneous [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) : gevHomogeneous (nestedLogitH grp ρ) := by
  intro x hx c hc
  unfold nestedLogitH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hin : nestedLogitInner grp ρ (c • x) g =
      c ^ (1 / (1 - ρ g)) * nestedLogitInner grp ρ x g := by
    unfold nestedLogitInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_rpow hc.le (hx k).le]
  have hnn : 0 ≤ nestedLogitInner grp ρ x g :=
    Finset.sum_nonneg fun k _ => rpow_nonneg (hx k).le _
  rw [hin, mul_rpow (rpow_nonneg hc.le _) hnn, ← rpow_mul hc.le]
  have h1 := nestedLogit_one_sub_pos hρ g
  rw [show 1 / (1 - ρ g) * (1 - ρ g) = 1 by field_simp, rpow_one]

/-- The `j`-th partial derivative of (B.14):
`H_j(x) = (Σ_{k ∈ J_g} x_k^{1/(1-ρ_g)})^{-ρ_g} x_j^{1/(1-ρ_g) - 1}` with `g = grp j`. -/
noncomputable def nestedLogitHj [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) (j : ι)
    (x : ι → ℝ) : ℝ :=
  nestedLogitInner grp ρ x (grp j) ^ (-ρ (grp j)) * x j ^ (1 / (1 - ρ (grp j)) - 1)

theorem nestedLogitInner_update_of_ne [Fintype ι] [DecidableEq ι] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (x : ι → ℝ) (j : ι) (t : ℝ) {h : Γ} (hh : h ≠ grp j) :
    nestedLogitInner grp ρ (update x j t) h = nestedLogitInner grp ρ x h := by
  unfold nestedLogitInner
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : grp k = h := (Finset.mem_filter.1 hk).2
  have : k ≠ j := fun hkj => hh (hkj ▸ hk'.symm)
  rw [update_of_ne this]

theorem nestedLogitInner_update_self [Fintype ι] [DecidableEq ι] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (x : ι → ℝ) (j : ι) (t : ℝ) :
    nestedLogitInner grp ρ (update x j t) (grp j) = t ^ (1 / (1 - ρ (grp j))) +
      ∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, x k ^ (1 / (1 - ρ (grp j))) := by
  unfold nestedLogitInner
  rw [← Finset.add_sum_erase _ _ (by simp : j ∈ Finset.univ.filter fun k => grp k = grp j)]
  simp only [update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hk)]

theorem nestedLogitInner_pos [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ) {x : ι → ℝ}
    (hx : ∀ k, 0 < x k) (j : ι) : 0 < nestedLogitInner grp ρ x (grp j) :=
  Finset.sum_pos (fun k _ => rpow_pos_of_pos (hx k) _) ⟨j, by simp⟩

/-- The partial derivative of the nested-logit generator (B.14) along `x_j`. -/
theorem nestedLogitH_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {x : ι → ℝ} (hx : ∀ k, 0 < x k)
    (j : ι) :
    HasDerivAt (fun t => nestedLogitH grp ρ (update x j t)) (nestedLogitHj grp ρ j x) (x j) := by
  set g := grp j with hg
  set a := 1 / (1 - ρ g) with ha
  have hpos := nestedLogit_one_sub_pos hρ g
  have hI : HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) g) (a * x j ^ (a - 1))
      (x j) := by
    have h1 := (hasDerivAt_rpow_const (p := a) (Or.inl (hx j).ne')).add_const
      (∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, x k ^ a)
    convert h1 using 1
    funext t
    rw [hg, nestedLogitInner_update_self]
  have hIx : nestedLogitInner grp ρ (update x j (x j)) g = nestedLogitInner grp ρ x g := by
    rw [update_eq_self]
  have hg2 : HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) g ^ (1 - ρ g))
      (a * x j ^ (a - 1) * (1 - ρ g) * nestedLogitInner grp ρ x g ^ (1 - ρ g - 1)) (x j) := by
    have h2 := hI.rpow_const (p := 1 - ρ g)
      (Or.inl (by rw [hIx]; exact (nestedLogitInner_pos grp ρ hx j).ne'))
    rw [hIx] at h2
    exact h2
  have hall : ∀ h ∈ (Finset.univ : Finset Γ),
      HasDerivAt (fun t => nestedLogitInner grp ρ (update x j t) h ^ (1 - ρ h))
        (if h = g then a * x j ^ (a - 1) * (1 - ρ g) * nestedLogitInner grp ρ x g ^ (1 - ρ g - 1)
          else 0) (x j) := by
    intro h _
    by_cases hh : h = g
    · subst hh
      simpa using hg2
    · simp only [hh, ↓reduceIte]
      have : (fun t => nestedLogitInner grp ρ (update x j t) h ^ (1 - ρ h)) =
          fun _ => nestedLogitInner grp ρ x h ^ (1 - ρ h) := by
        funext t
        rw [nestedLogitInner_update_of_ne grp ρ x j t hh]
      rw [this]
      exact hasDerivAt_const _ _
  have hsum := HasDerivAt.fun_sum hall
  rw [Finset.sum_ite_eq' Finset.univ g] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  unfold nestedLogitH nestedLogitHj
  convert hsum using 1
  rw [← hg, show 1 - ρ g - 1 = -ρ g by ring, ha]
  field_simp

/-- Condition (iii) of Theorem 1 for `k = 1` for (B.14): the first partials are nonnegative. -/
theorem nestedLogitH_firstOrderSign [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    gevFirstOrderSign (nestedLogitH grp ρ) fun j => nestedLogitHj grp ρ j := by
  intro x hx j
  refine ⟨nestedLogitH_hasDerivAt grp hρ hx j, ?_⟩
  unfold nestedLogitHj
  exact mul_nonneg (rpow_nonneg (nestedLogitInner_pos grp ρ hx j).le _) (rpow_nonneg (hx j).le _)

/-- Condition (ii) of Theorem 1 for (B.14): `H → ∞` as any argument tends to infinity. -/
theorem nestedLogitH_unbounded [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) :
    gevUnbounded (nestedLogitH grp ρ) := by
  intro x hx j
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hxt : ∀ k, 0 < update x j t k := gev_update_pos hx j ht
  have h1 : t ^ (1 / (1 - ρ (grp j))) ≤ nestedLogitInner grp ρ (update x j t) (grp j) := by
    rw [nestedLogitInner_update_self]
    have : 0 ≤ ∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j,
        x k ^ (1 / (1 - ρ (grp j))) := Finset.sum_nonneg fun k _ => rpow_nonneg (hx k).le _
    linarith
  have h2 : t ≤ nestedLogitInner grp ρ (update x j t) (grp j) ^ (1 - ρ (grp j)) := by
    calc t = (t ^ (1 / (1 - ρ (grp j)))) ^ (1 - ρ (grp j)) := by
          rw [← rpow_mul ht.le, show 1 / (1 - ρ (grp j)) * (1 - ρ (grp j)) = 1 by field_simp,
            rpow_one]
      _ ≤ _ := rpow_le_rpow (rpow_nonneg ht.le _) h1 hpos.le
  have h3 : nestedLogitInner grp ρ (update x j t) (grp j) ^ (1 - ρ (grp j)) ≤
      nestedLogitH grp ρ (update x j t) :=
    Finset.single_le_sum (f := fun h => nestedLogitInner grp ρ (update x j t) h ^ (1 - ρ h))
      (fun h _ => rpow_nonneg (Finset.sum_nonneg fun k _ => rpow_nonneg (hxt k).le _) _)
      (Finset.mem_univ _)
  exact h2.trans h3

/-- Feenstra (B.15), p. 433, corrected: the GEV CDF (B.4) for the generator (B.14) is
`F(ε) = exp(-Σ_g (Σ_{j ∈ J_g} e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`. -/
theorem equation_B_15 [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (ε : ι → ℝ) :
    gevCDF (nestedLogitH grp ρ) ε =
      exp (-∑ g, (∑ k ∈ Finset.univ.filter (fun k => grp k = g), exp (-ε k / (1 - ρ g))) ^
        (1 - ρ g)) := by
  unfold gevCDF
  rw [nestedLogitH_exp grp ρ (fun k => -ε k)]
  rfl

/-- The CDF (B.15) as printed, with the minus sign inside the inner sum:
`exp(Σ_g (Σ_{j ∈ J_g} -e^{-ε_j/(1-ρ_g)})^{1-ρ_g})`. -/
noncomputable def nestedLogitPrintedCDF [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (ε : ι → ℝ) : ℝ :=
  exp (∑ g, (∑ k ∈ Finset.univ.filter (fun k => grp k = g), -exp (-ε k / (1 - ρ g))) ^ (1 - ρ g))

/-- The printed (B.15) is not the CDF (B.4) of the generator (B.14): with one product, one group
and `ρ = 1/2`, the printed formula is `exp(Re (-e^{-2ε})^{1/2}) = 1` at `ε = 0`, while (B.4)
gives `e^{-1}`. -/
theorem equation_B_15_printed_false :
    ¬ ∀ ε : Unit → ℝ, nestedLogitPrintedCDF (fun _ : Unit => ()) (fun _ => (1 / 2 : ℝ)) ε =
      gevCDF (nestedLogitH (fun _ : Unit => ()) fun _ => (1 / 2 : ℝ)) ε := by
  intro h
  have h0 := h fun _ => 0
  rw [equation_B_15] at h0
  unfold nestedLogitPrintedCDF at h0
  have hneg : ((-1 : ℝ)) ^ (1 - (1 / 2 : ℝ)) = 0 := by
    rw [rpow_def_of_neg (by norm_num), show (1 - 1 / 2 : ℝ) * π = π / 2 by ring, cos_pi_div_two,
      mul_zero]
  simp only [Finset.univ_unique, Finset.filter_singleton, ↓reduceIte, Finset.sum_singleton,
    neg_zero, zero_div, exp_zero, one_rpow] at h0
  rw [hneg, exp_zero] at h0
  have : exp (-1 : ℝ) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (by norm_num)
  linarith

/-- Feenstra (B.16), p. 434: the nested logit shares are `∂G/∂u_j` with `G = ln H(e^{u})` for the
generator (B.14) (Theorem 1 applied to (B.14)). -/
theorem equation_B_16 [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevG (nestedLogitH grp ρ) (update u j t)) (nestedLogitShare grp ρ u j)
      (u j) := by
  have hH : 0 < nestedLogitH grp ρ fun k => exp (u k) := by
    rw [nestedLogitH_exp]
    exact nestedLogit_denom_pos grp ρ u j
  have h := gevG_hasDerivAt (H := nestedLogitH grp ρ) (Hj := nestedLogitHj grp ρ j) u
    (nestedLogitH_hasDerivAt grp hρ (fun k => exp_pos (u k)) j) hH
  convert h using 1
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hD := nestedLogitD_pos grp ρ u j
  unfold nestedLogitShare nestedLogitCondShare nestedLogitGroupShare nestedLogitHj
  rw [nestedLogitH_exp, nestedLogitInner_exp, ← exp_mul,
    show -ρ (grp j) = (1 - ρ (grp j)) - 1 by ring, rpow_sub_one hD.ne']
  have he : exp (u j) * exp (u j * (1 / (1 - ρ (grp j)) - 1)) = exp (u j / (1 - ρ (grp j))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [← he]
  ring

/-- Theorem 1 (B.6) for the nested logit: if the choice probability `P_j` is the diagonal
integral of `∂_j F` for the CDF (B.15), then `P_j` is the nested logit share (B.16). -/
theorem nestedLogit_mcfadden [Fintype ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) (j : ι) {P : ℝ}
    (hP : P = ∫ t, gevDensityJ (nestedLogitH grp ρ) (nestedLogitHj grp ρ j) j
      (fun k => t + u j - u k)) :
    P = nestedLogitShare grp ρ u j := by
  classical
  have hH : 0 < nestedLogitH grp ρ fun k => exp (u k) := by
    rw [nestedLogitH_exp]
    exact nestedLogit_denom_pos grp ρ u j
  have h1 := mcfadden_choiceProbability (nestedLogitH_homogeneous grp hρ)
    (fun x hx => nestedLogitH_hasDerivAt grp hρ hx j) u hH hP
  exact h1.unique (equation_B_16 grp hρ u j)

/-- The nested logit shares sum to one. -/
theorem nestedLogitShare_sum_one [Fintype ι] [Fintype Γ] [DecidableEq Γ] [Nonempty ι]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) :
    ∑ j, nestedLogitShare grp ρ u j = 1 := by
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hS := nestedLogit_denom_pos grp ρ u j0
  rw [← Finset.sum_fiberwise Finset.univ grp]
  have hfib : ∀ g, ∑ i ∈ Finset.univ.filter (fun i => grp i = g), nestedLogitShare grp ρ u i =
      nestedLogitGroupShare grp ρ u g := by
    intro g
    have h1 : ∀ i ∈ Finset.univ.filter (fun i => grp i = g), nestedLogitShare grp ρ u i =
        exp (u i / (1 - ρ g)) / nestedLogitD grp ρ u g * nestedLogitGroupShare grp ρ u g := by
      intro i hi
      have hgi : grp i = g := (Finset.mem_filter.1 hi).2
      unfold nestedLogitShare nestedLogitCondShare
      rw [hgi]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_div]
    by_cases hD : nestedLogitD grp ρ u g = 0
    · have : nestedLogitGroupShare grp ρ u g = 0 := by
        unfold nestedLogitGroupShare
        rw [hD, zero_rpow (nestedLogit_one_sub_pos hρ g).ne', zero_div]
      rw [this, mul_zero]
    · change nestedLogitD grp ρ u g / nestedLogitD grp ρ u g * _ = _
      rw [div_self hD, one_mul]
  simp_rw [hfib]
  unfold nestedLogitGroupShare
  rw [← Finset.sum_div, div_self hS.ne']

theorem nestedLogitD_update_self [Fintype ι] [DecidableEq ι] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) (j : ι) (t : ℝ) :
    nestedLogitD grp ρ (update u j t) (grp j) = exp (t / (1 - ρ (grp j))) +
      ∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, exp (u k / (1 - ρ (grp j))) := by
  unfold nestedLogitD
  rw [← Finset.add_sum_erase _ _ (by simp : j ∈ Finset.univ.filter fun k => grp k = grp j)]
  simp only [update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- `ln s_{j|g} = u_j/(1-ρ_g) - ln D_g`. -/
theorem nestedLogit_log_condShare [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) :
    log (nestedLogitCondShare grp ρ u j) =
      u j / (1 - ρ (grp j)) - log (nestedLogitD grp ρ u (grp j)) := by
  unfold nestedLogitCondShare
  rw [log_div (exp_pos _).ne' (nestedLogitD_pos grp ρ u j).ne', log_exp]

/-- `ln s_j = u_j/(1-ρ_g) - ρ_g ln D_g - ln Σ_h D_h^{1-ρ_h}`. -/
theorem nestedLogit_log_share [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) (j : ι) :
    log (nestedLogitShare grp ρ u j) = u j / (1 - ρ (grp j)) -
      ρ (grp j) * log (nestedLogitD grp ρ u (grp j)) -
        log (∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h)) := by
  have hD := nestedLogitD_pos grp ρ u j
  have hS := nestedLogit_denom_pos grp ρ u j
  have hc : 0 < nestedLogitCondShare grp ρ u j := div_pos (exp_pos _) hD
  unfold nestedLogitShare nestedLogitGroupShare
  rw [log_mul hc.ne' (div_pos (rpow_pos_of_pos hD _) hS).ne',
    nestedLogit_log_condShare, log_div (rpow_pos_of_pos hD _).ne' hS.ne', log_rpow hD]
  ring

theorem nestedLogitD_outside [Fintype ι] [DecidableEq Γ] (grp : ι → Γ) (ρ : Γ → ℝ)
    (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) :
    nestedLogitD grp ρ u (grp o) = 1 := by
  unfold nestedLogitD
  rw [Finset.sum_eq_single o (fun b hb hbo => absurd (ho b (Finset.mem_filter.1 hb).2) hbo)
    (fun h => absurd (by simp) h), hu0, zero_div, exp_zero]

/-- The outside option (alone in its group, `u_0 = 0`, so `D_0 = 1`) has share
`s_0 = [Σ_g D_g^{1-ρ_g}]⁻¹`. -/
theorem nestedLogitShare_outside [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) :
    nestedLogitShare grp ρ u o = (∑ h, nestedLogitD grp ρ u h ^ (1 - ρ h))⁻¹ := by
  unfold nestedLogitShare nestedLogitCondShare nestedLogitGroupShare
  rw [nestedLogitD_outside grp ρ u ho hu0, hu0, zero_div, exp_zero, one_rpow]
  ring

/-- Feenstra (B.18), p. 434: with the outside option `0` alone in its group and `u_0 = 0`,
`ln s_j - ln s_0 = (β'z_j - αp_j + ξ_j)/(1-ρ_g) - ρ_g ln D_g`. -/
theorem equation_B_18 [Fintype ι] [Fintype Γ] [DecidableEq Γ] {m : ℕ} (grp : ι → Γ)
    (ρ : Γ → ℝ) (β : Fin m → ℝ) (α : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (u : ι → ℝ) {o : ι}
    (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) (j : ι)
    (hu : u j = ∑ l, β l * z j l - α * p j + ξ j) :
    log (nestedLogitShare grp ρ u j) - log (nestedLogitShare grp ρ u o) =
      (∑ l, β l * z j l - α * p j + ξ j) / (1 - ρ (grp j)) -
        ρ (grp j) * log (nestedLogitD grp ρ u (grp j)) := by
  rw [nestedLogit_log_share, nestedLogitShare_outside grp ρ u ho hu0, log_inv, hu]
  ring

/-- Feenstra p. 435: `s̄_g / s_0 = D_g^{1-ρ_g}`, so `ln s̄_g - ln s_0 = (1-ρ_g) ln D_g`. -/
theorem nestedLogit_groupShare_ratio [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (ρ : Γ → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0)
    (j : ι) :
    nestedLogitGroupShare grp ρ u (grp j) / nestedLogitShare grp ρ u o =
        nestedLogitD grp ρ u (grp j) ^ (1 - ρ (grp j)) ∧
      log (nestedLogitGroupShare grp ρ u (grp j)) - log (nestedLogitShare grp ρ u o) =
        (1 - ρ (grp j)) * log (nestedLogitD grp ρ u (grp j)) := by
  have hS := nestedLogit_denom_pos grp ρ u j
  have hD := nestedLogitD_pos grp ρ u j
  rw [nestedLogitShare_outside grp ρ u ho hu0]
  unfold nestedLogitGroupShare
  refine ⟨by field_simp, ?_⟩
  rw [log_div (rpow_pos_of_pos hD _).ne' hS.ne', log_inv, log_rpow hD]
  ring

/-- Feenstra (B.19), p. 435: `ln s_j - ln s_0 = β'z_j - αp_j + ρ_g ln s_{j|g} + ξ_j`. -/
theorem equation_B_19 [Fintype ι] [Fintype Γ] [DecidableEq Γ] {m : ℕ} (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (β : Fin m → ℝ) (α : ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o) (hu0 : u o = 0) (j : ι)
    (hu : u j = ∑ l, β l * z j l - α * p j + ξ j) :
    log (nestedLogitShare grp ρ u j) - log (nestedLogitShare grp ρ u o) =
      ∑ l, β l * z j l - α * p j + ρ (grp j) * log (nestedLogitCondShare grp ρ u j) + ξ j := by
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  rw [equation_B_18 grp ρ β α z p ξ u ho hu0 j hu, nestedLogit_log_condShare, hu]
  field_simp
  ring

/-- The own derivative of the log nested-logit share, Feenstra p. 435:
`∂ ln s_j/∂u_j = [1 - ρ_g s_{j|g} - (1-ρ_g) s_j]/(1-ρ_g)`. -/
theorem nestedLogit_logShare_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => log (nestedLogitShare grp ρ (update u j t) j))
      ((1 - ρ (grp j) * nestedLogitCondShare grp ρ u j -
        (1 - ρ (grp j)) * nestedLogitShare grp ρ u j) / (1 - ρ (grp j))) (u j) := by
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hD := nestedLogitD_pos grp ρ u j
  have hfun : (fun t => log (nestedLogitShare grp ρ (update u j t) j)) = fun t =>
      t / (1 - ρ (grp j)) - ρ (grp j) * log (nestedLogitD grp ρ (update u j t) (grp j)) -
        gevG (nestedLogitH grp ρ) (update u j t) := by
    funext t
    rw [nestedLogit_log_share, update_self, gevG, nestedLogitH_exp]
  have hDd : HasDerivAt (fun t => nestedLogitD grp ρ (update u j t) (grp j))
      (exp (u j / (1 - ρ (grp j))) * (1 / (1 - ρ (grp j)))) (u j) := by
    have h1 := ((hasDerivAt_id' (u j)).div_const (1 - ρ (grp j))).exp.add_const
      (∑ k ∈ (Finset.univ.filter fun k => grp k = grp j).erase j, exp (u k / (1 - ρ (grp j))))
    convert h1 using 1
    funext t
    rw [nestedLogitD_update_self]
  have hDu : nestedLogitD grp ρ (update u j (u j)) (grp j) = nestedLogitD grp ρ u (grp j) := by
    rw [update_eq_self]
  have hlogD := hDd.log (by rw [hDu]; exact hD.ne')
  rw [hDu] at hlogD
  have htot := (((hasDerivAt_id' (u j)).div_const (1 - ρ (grp j))).sub
    (hlogD.const_mul (ρ (grp j)))).sub (equation_B_16 grp hρ u j)
  rw [hfun]
  refine htot.congr_deriv ?_
  unfold nestedLogitCondShare
  field_simp

/-- With Berry's utility (B.3): `∂ ln s_j/∂p_j = -α/(1-ρ_g) [1 - ρ_g s_{j|g} - (1-ρ_g) s_j]`. -/
theorem nestedLogit_logShare_price_hasDerivAt [Fintype ι] [DecidableEq ι] [Fintype Γ]
    [DecidableEq Γ] (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {m : ℕ}
    (β : Fin m → ℝ) (α y : ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (j : ι) :
    HasDerivAt (fun q => log (nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j))
      (-α / (1 - ρ (grp j)) *
        (1 - ρ (grp j) * nestedLogitCondShare grp ρ (gevBerryUtility β α y z p ξ) j -
          (1 - ρ (grp j)) * nestedLogitShare grp ρ (gevBerryUtility β α y z p ξ) j)) (p j) := by
  set u := gevBerryUtility β α y z p ξ with hu
  have h1 := nestedLogit_logShare_hasDerivAt grp hρ u j
  have hlin : HasDerivAt (fun q => u j + (-α) * (q - p j)) (-α) (p j) := by
    have := (((hasDerivAt_id (p j)).sub_const (p j)).const_mul (-α)).const_add (u j)
    simpa using this
  have h2 := HasDerivAt.comp_of_eq (p j) h1 hlin (by simp)
  have heq : (fun q => log (nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j)) =
      (fun t => log (nestedLogitShare grp ρ (update u j t) j)) ∘
        fun q => u j + (-α) * (q - p j) := by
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

/-- The bracket `1 - ρ_g s_{j|g} - (1-ρ_g) s_j` is positive when some product (e.g. the outside
option) lies in another group. -/
theorem nestedLogit_bracket_pos [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (u : ι → ℝ) {j o : ι} (hjo : grp o ≠ grp j) :
    0 < 1 - ρ (grp j) * nestedLogitCondShare grp ρ u j -
      (1 - ρ (grp j)) * nestedLogitShare grp ρ u j := by
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hρ0 := (hρ (grp j)).1
  have hD := nestedLogitD_pos grp ρ u j
  have hS := nestedLogit_denom_pos grp ρ u j
  have hc : 0 < nestedLogitCondShare grp ρ u j := div_pos (exp_pos _) hD
  have hc1 : nestedLogitCondShare grp ρ u j ≤ 1 := by
    unfold nestedLogitCondShare
    rw [div_le_one hD]
    exact Finset.single_le_sum (f := fun k => exp (u k / (1 - ρ (grp j))))
      (fun _ _ => (exp_pos _).le) (by simp)
  have hG : nestedLogitGroupShare grp ρ u (grp j) < 1 := by
    unfold nestedLogitGroupShare
    rw [div_lt_one hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ (grp j))]
    have h1 : nestedLogitD grp ρ u (grp o) ^ (1 - ρ (grp o)) ≤
        ∑ h ∈ Finset.univ.erase (grp j), nestedLogitD grp ρ u h ^ (1 - ρ h) :=
      Finset.single_le_sum (f := fun h => nestedLogitD grp ρ u h ^ (1 - ρ h))
        (fun h _ => rpow_nonneg (nestedLogitD_nonneg grp ρ u h) _)
        (Finset.mem_erase.2 ⟨hjo, Finset.mem_univ _⟩)
    have h2 := rpow_pos_of_pos (nestedLogitD_pos grp ρ u o) (1 - ρ (grp o))
    linarith
  unfold nestedLogitShare
  have h3 : (1 - ρ (grp j)) * (nestedLogitCondShare grp ρ u j *
      nestedLogitGroupShare grp ρ u (grp j)) <
        (1 - ρ (grp j)) * nestedLogitCondShare grp ρ u j := by
    have := mul_lt_mul_of_pos_left hG (mul_pos hpos hc)
    linarith
  nlinarith

/-- Feenstra (B.20), p. 435: for the nested logit with marginal cost `γ'z_j + ω_j`, a locally
profit-maximising price satisfies
`p_j = γ'z_j + (1-ρ_g)/(α[1 - ρ_g s_{j|g} - (1-ρ_g) s_j]) + ω_j` (from the first-order condition
(B.12); the text's "from (B.11)" means (B.12)). -/
theorem equation_B_20 [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) {m : ℕ} (β γ : Fin m → ℝ) {α : ℝ} (hα : 0 < α)
    (y : ℝ) (z : ι → Fin m → ℝ) (p ξ ω : ι → ℝ) {j o : ι} (hjo : grp o ≠ grp j)
    (hmax : IsLocalMax (fun q => (q - (∑ l, γ l * z j l + ω j)) *
      nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j) (p j)) :
    p j = ∑ l, γ l * z j l + (1 - ρ (grp j)) /
      (α * (1 - ρ (grp j) * nestedLogitCondShare grp ρ (gevBerryUtility β α y z p ξ) j -
        (1 - ρ (grp j)) * nestedLogitShare grp ρ (gevBerryUtility β α y z p ξ) j)) + ω j := by
  set u := gevBerryUtility β α y z p ξ with hu
  set S := fun q => nestedLogitShare grp ρ (gevBerryUtility β α y z (update p j q) ξ) j with hS
  set B := 1 - ρ (grp j) * nestedLogitCondShare grp ρ u j -
    (1 - ρ (grp j)) * nestedLogitShare grp ρ u j with hB
  have hpos := nestedLogit_one_sub_pos hρ (grp j)
  have hBpos : 0 < B := nestedLogit_bracket_pos grp hρ u hjo
  have hSpos : ∀ q, 0 < S q := fun q => by
    simp only [hS]
    unfold nestedLogitShare nestedLogitGroupShare
    exact mul_pos (div_pos (exp_pos _) (nestedLogitD_pos _ _ _ _))
      (div_pos (rpow_pos_of_pos (nestedLogitD_pos _ _ _ _) _) (nestedLogit_denom_pos _ _ _ j))
  have hlog := nestedLogit_logShare_price_hasDerivAt grp hρ β α y z p ξ j
  have hderS : HasDerivAt S (S (p j) * (-α / (1 - ρ (grp j)) * B)) (p j) := by
    have h : HasDerivAt (fun q => exp (log (S q)))
        (exp (log (S (p j))) * (-α / (1 - ρ (grp j)) * B)) (p j) := hlog.exp
    have he : (fun q => exp (log (S q))) = S := by
      funext q
      exact exp_log (hSpos q)
    rw [he, exp_log (hSpos _)] at h
    exact h
  have hne : S (p j) * (-α / (1 - ρ (grp j)) * B) ≠ 0 := by
    have := hSpos (p j)
    have : 0 < S (p j) * (α / (1 - ρ (grp j)) * B) := by positivity
    have h2 : S (p j) * (-α / (1 - ρ (grp j)) * B) = -(S (p j) * (α / (1 - ρ (grp j)) * B)) := by
      ring
    rw [h2]
    linarith
  obtain ⟨h1, -⟩ := equation_B_11_B_12 hderS hne hmax
  rw [h1]
  have := hSpos (p j)
  field_simp
  ring

/-- With every `ρ_g = 0` the nested logit (B.16) is the logit (B.9). -/
theorem nestedLogitShare_rho_zero [Fintype ι] [Fintype Γ] [DecidableEq Γ] (grp : ι → Γ)
    (u : ι → ℝ) (j : ι) : nestedLogitShare grp (fun _ => 0) u j = logitShare u j := by
  have hD := nestedLogitD_pos grp (fun _ => 0) u j
  have hsum : ∑ h, nestedLogitD grp (fun _ => 0) u h ^ (1 - (fun _ => (0 : ℝ)) h) =
      ∑ k, exp (u k) := by
    simp only [sub_zero, rpow_one, nestedLogitD, div_one]
    exact Finset.sum_fiberwise Finset.univ grp fun k => exp (u k)
  unfold nestedLogitShare nestedLogitGroupShare nestedLogitCondShare logitShare
  rw [hsum]
  simp only [sub_zero, div_one, rpow_one]
  field_simp

end Feenstra.DiscreteChoice
