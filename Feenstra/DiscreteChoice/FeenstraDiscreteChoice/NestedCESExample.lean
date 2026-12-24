/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.CESExample

/-!
# Example 4: the nested CES demand system (Feenstra, Appendix B, pp. 439–441)

Products `j : ι` are assigned to groups `grp j : κ` (the groups `g = 0, …, G` of the book, the
outside option among them), with nesting parameters `ρ g < 1` and `α > 0`. The inclusive value is
`D_g = Σ_{j ∈ J_g} (p_j/f_j)^{−α/(1−ρ_g)}` (`nestedCesInclusive`) and the aggregate utility
(B.29) is `G̃ = y Σ_g D_g^{1−ρ_g}` (`nestedCesAggregate`).

* (B.29) `equation_B_29_printed_false`: the printed label `G` is really `G̃ = exp G`.
* (B.30) `equation_B_30`: Roy's identity on (B.29) gives the three-factor demand
  `X_j = (αy/p_j) · (p_j/f_j)^{−α/(1−ρ_g)}/D_g · D_g^{1−ρ_g}/Σ_{g=0}^{G} D_g^{1−ρ_g}`
  (`nestedCesDemand`), with exact derivatives; `equation_B_30_printed_false`: the printed sum
  from `g = 1` is wrong.
* (B.31) `equation_B_31`: within-group relative demand; `equation_B_31_elasticity`: the
  within-group elasticity of substitution is `1 + α/(1−ρ_g) > 1`.
* (B.32) `equation_B_32_expenditure`, `equation_B_32`: group expenditure ratio
  `D_g^{1−ρ_g}/D_h^{1−ρ_h}`.
* `nestedCesPriceIndex` `P_g = D_g^{−(1−ρ_g)/α}`, `nestedCesPriceIndex_rpow`
  (`P_g^{−α} = D_g^{1−ρ_g}`); `nestedCesPriceIndex_printed_false`: the printed summand exponent
  `−α(1−ρ_g)` is wrong (it must be `−α/(1−ρ_g)`).
* (B.33) `equation_B_33`: the real-expenditure ratio is `(P_g/P_h)^{−α−1}`;
  `equation_B_33_elasticity`: the between-group elasticity is `1 + α`.
-/

namespace Feenstra.DiscreteChoice

open Real

variable {ι κ : Type*}

/-- Feenstra, p. 440: the inclusive value `D_g = Σ_{j ∈ J_g} [p_j/f(z_j)]^{−α/(1−ρ_g)}`. -/
noncomputable def nestedCesInclusive [Fintype ι] [DecidableEq κ] (α : ℝ) (ρ : κ → ℝ)
    (grp : ι → κ) (f p : ι → ℝ) (g : κ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => grp k = g), (p k / f k) ^ (-α / (1 - ρ g))

/-- Feenstra, (B.29), p. 439 (corrected label `G̃`): `G̃ = y Σ_{g=0}^{G} D_g^{1−ρ_g}`. -/
noncomputable def nestedCesAggregate [Fintype ι] [Fintype κ] [DecidableEq κ] (α : ℝ)
    (ρ : κ → ℝ) (grp : ι → κ) (f p : ι → ℝ) (y : ℝ) : ℝ :=
  y * ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)

/-- Feenstra, (B.30), p. 440 (corrected: the group sum runs over `g = 0, …, G`): the
three-factor demand `(αy/p_j) · ([p_j/f_j]^{−α/(1−ρ_g)}/D_g) · (D_g^{1−ρ_g}/Σ_g D_g^{1−ρ_g})`. -/
noncomputable def nestedCesDemand [Fintype ι] [Fintype κ] [DecidableEq κ] (α : ℝ) (ρ : κ → ℝ)
    (grp : ι → κ) (f p : ι → ℝ) (y : ℝ) (j : ι) : ℝ :=
  α * y / p j *
    ((p j / f j) ^ (-α / (1 - ρ (grp j))) / nestedCesInclusive α ρ grp f p (grp j)) *
    (nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) /
      ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g))

/-- Feenstra, p. 440 (corrected exponent): the group price index `P_g = D_g^{−(1−ρ_g)/α}`. -/
noncomputable def nestedCesPriceIndex [Fintype ι] [DecidableEq κ] (α : ℝ) (ρ : κ → ℝ)
    (grp : ι → κ) (f p : ι → ℝ) (g : κ) : ℝ :=
  nestedCesInclusive α ρ grp f p g ^ (-(1 - ρ g) / α)

/-- The inclusive value of a nonempty group is positive. -/
theorem nestedCesInclusive_pos [Fintype ι] [DecidableEq κ] {α : ℝ} {ρ : κ → ℝ} {grp : ι → κ}
    {f p : ι → ℝ} (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) (j : ι) :
    0 < nestedCesInclusive α ρ grp f p (grp j) :=
  Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _)
    ⟨j, by simp⟩

/-- The sum `Σ_g D_g^{1−ρ_g}` is positive when some group is nonempty. -/
theorem nestedCes_sum_pos [Fintype ι] [Fintype κ] [DecidableEq κ] {α : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) (j : ι) :
    0 < ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
  refine Finset.sum_pos' (fun g _ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ =>
    (Real.rpow_pos_of_pos (div_pos (hp k) (hf k)) _).le) _) ⟨grp j, Finset.mem_univ _, ?_⟩
  exact Real.rpow_pos_of_pos (nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j) _

/-- The inclusive value of another group does not depend on the price of `j`. -/
theorem nestedCesInclusive_update_of_ne [Fintype ι] [DecidableEq ι] [DecidableEq κ] {α : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} {j : ι} {h : κ} (hh : grp j ≠ h) (t : ℝ) :
    nestedCesInclusive α ρ grp f (Function.update p j t) h = nestedCesInclusive α ρ grp f p h := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≠ j := by
    rintro rfl
    exact hh (Finset.mem_filter.mp hk).2
  rw [Function.update_of_ne hkj]

/-- The derivative of the own-group inclusive value in `p_j`:
`(1/f_j) e (p_j/f_j)^{e−1}` with `e = −α/(1−ρ_g)`. -/
theorem nestedCesInclusive_hasDerivAt [Fintype ι] [DecidableEq ι] [DecidableEq κ] {α : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι) (hf : 0 < f j) (hp : 0 < p j) :
    HasDerivAt (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) (grp j))
      (1 / f j * (-α / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1)) (p j) := by
  have hfun : (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) (grp j)) =
      fun t => ∑ k, (fun k s => if grp k = grp j then (s / f k) ^ (-α / (1 - ρ (grp j)))
        else 0) k (Function.update p j t k) := by
    funext t
    simp only [nestedCesInclusive, Finset.sum_filter]
  have hg : HasDerivAt (fun s => if grp j = grp j then (s / f j) ^ (-α / (1 - ρ (grp j)))
      else 0)
      (1 / f j * (-α / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1)) (p j) := by
    simp only [ite_true]
    exact ((hasDerivAt_id' (p j)).div_const (f j)).rpow_const (Or.inl (div_pos hp hf).ne')
  rw [hfun]
  exact continuousChoice_hasDerivAt_sum_update
    (fun k s => if grp k = grp j then (s / f k) ^ (-α / (1 - ρ (grp j))) else 0) p j hg

/-- The price derivative of (B.29). -/
theorem nestedCesAggregate_hasDerivAt_price [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    HasDerivAt (fun t => nestedCesAggregate α ρ grp f (Function.update p j t) y)
      (y * (1 / f j * (-α / (1 - ρ (grp j))) * (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1) *
        (1 - ρ (grp j)) * nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j) - 1)))
      (p j) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have h : ∀ g ∈ (Finset.univ : Finset κ), HasDerivAt
      (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) g ^ (1 - ρ g))
      (if g = grp j then 1 / f j * (-α / (1 - ρ (grp j))) *
        (p j / f j) ^ (-α / (1 - ρ (grp j)) - 1) * (1 - ρ (grp j)) *
          nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j) - 1) else 0) (p j) := by
    intro g _
    by_cases hg : g = grp j
    · subst hg
      simp only [ite_true]
      have h1 := (nestedCesInclusive_hasDerivAt (α := α) (ρ := ρ) j (hf j) (hp j)).rpow_const
        (p := 1 - ρ (grp j)) (Or.inl (by rw [Function.update_eq_self]; exact hD.ne'))
      rw [Function.update_eq_self] at h1
      exact h1
    · simp only [hg, ↓reduceIte]
      have hc : (fun t => nestedCesInclusive α ρ grp f (Function.update p j t) g ^ (1 - ρ g)) =
          fun _ => nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
        funext t
        rw [nestedCesInclusive_update_of_ne (Ne.symm hg)]
      rw [hc]
      exact hasDerivAt_const _ _
  have hs := (HasDerivAt.fun_sum h).const_mul y
  simpa [nestedCesAggregate] using hs

/-- The income derivative of (B.29): `∂G̃/∂y = Σ_g D_g^{1−ρ_g}`. -/
theorem nestedCesAggregate_hasDerivAt_income [Fintype ι] [Fintype κ] [DecidableEq κ]
    {α y : ℝ} {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} :
    HasDerivAt (fun t => nestedCesAggregate α ρ grp f p t)
      (∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)) y := by
  have := (hasDerivAt_id y).mul_const (∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g))
  simpa [nestedCesAggregate] using this

/-- Feenstra, (B.30), p. 440: Roy's identity on the nested CES aggregate utility (B.29) gives
the three-factor demand `nestedCesDemand` (Cobb–Douglas term × within-group share × group share,
the group sum over all `g = 0, …, G`). -/
theorem equation_B_30 [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {α y Gp Gy : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι) (hρ : ∀ g, ρ g < 1)
    (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k)
    (hGp : HasDerivAt (fun t => nestedCesAggregate α ρ grp f (Function.update p j t) y) Gp
      (p j))
    (hGy : HasDerivAt (fun t => nestedCesAggregate α ρ grp f p t) Gy y) :
    -(Gp / Gy) = nestedCesDemand α ρ grp f p y j := by
  rw [hGp.unique (nestedCesAggregate_hasDerivAt_price j hf hp),
    hGy.unique nestedCesAggregate_hasDerivAt_income, nestedCesDemand]
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hpf := div_pos (hp j) (hf j)
  have h1 : (1 - ρ (grp j)) ≠ 0 := (sub_pos.mpr (hρ (grp j))).ne'
  rw [Real.rpow_sub_one hpf.ne', Real.rpow_sub_one hD.ne']
  have := hp j
  have := hf j
  field_simp

/-- Feenstra, (B.30), p. 440, as printed: the group-share denominator `Σ_{g=1}^{G} D_g^{1−ρ_g}`
omits the outside option `g = 0` and does not give Roy's demand. Counterexample: one product in
the outside group `0` and one in group `1`, `α = y = p = f = 1`, `ρ = 0`; the demand for the
inside product is `1/2`, the printed formula gives `1`. -/
theorem equation_B_30_printed_false :
    ¬ ∀ (α y : ℝ) (ρ : Fin 2 → ℝ) (grp : Fin 2 → Fin 2) (f p : Fin 2 → ℝ) (j : Fin 2),
      0 < α → 0 < y → (∀ g, ρ g < 1) → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      nestedCesDemand α ρ grp f p y j =
        α * y / p j *
          ((p j / f j) ^ (-α / (1 - ρ (grp j))) / nestedCesInclusive α ρ grp f p (grp j)) *
          (nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) /
            ∑ g ∈ Finset.univ.erase 0, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)) := by
  intro h
  have h1 := h 1 1 (fun _ => 0) id (fun _ => 1) (fun _ => 1) 1 one_pos one_pos
    (fun _ => by norm_num) (fun _ => one_pos) (fun _ => one_pos)
  have hfil : ∀ g : Fin 2, Finset.univ.filter (fun k : Fin 2 => k = g) = {g} := by decide
  have hD : ∀ g : Fin 2,
      nestedCesInclusive 1 (fun _ => 0) id (fun _ => 1) (fun _ => 1) g = 1 := by
    intro g
    simp only [nestedCesInclusive, id, hfil, div_one, Real.one_rpow, Finset.sum_singleton]
  have hE : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  simp only [nestedCesDemand, hD, hE, id, Fin.sum_univ_two, Finset.sum_singleton] at h1
  norm_num at h1

/-- Feenstra, (B.29), p. 439, as printed: the label `G` cannot be right, since
`G = ln y + ln H` differs from `y Σ_g D_g^{1−ρ_g}` (which is `G̃ = exp G`). Counterexample:
one product in one group, `α = y = p = f = 1`, `ρ = 0`: `ln y + ln Σ_g D_g^{1−ρ_g} = 0` but
`y Σ_g D_g^{1−ρ_g} = 1`. -/
theorem equation_B_29_printed_false :
    ¬ ∀ (α y : ℝ) (ρ : Fin 1 → ℝ) (grp : Fin 1 → Fin 1) (f p : Fin 1 → ℝ),
      0 < α → 0 < y → (∀ g, ρ g < 1) → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      Real.log y + Real.log (∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g)) =
        nestedCesAggregate α ρ grp f p y := by
  intro h
  have h1 := h 1 1 (fun _ => 0) id (fun _ => 1) (fun _ => 1) one_pos one_pos
    (fun _ => by norm_num) (fun _ => one_pos) (fun _ => one_pos)
  have hfil : ∀ g : Fin 1, Finset.univ.filter (fun k : Fin 1 => k = g) = {g} := by decide
  simp [nestedCesAggregate, nestedCesInclusive, hfil] at h1

/-- Feenstra, (B.31), p. 440: for `i, j ∈ J_g`,
`X_i/X_j = (f_i/f_j)^{α/(1−ρ_g)} (p_i/p_j)^{−[α/(1−ρ_g)]−1}`. -/
theorem equation_B_31 [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} {g : κ} (i j : ι) (hi : grp i = g) (hj : grp j = g)
    (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k) :
    nestedCesDemand α ρ grp f p y i / nestedCesDemand α ρ grp f p y j =
      (f i / f j) ^ (α / (1 - ρ g)) * (p i / p j) ^ (-(α / (1 - ρ g)) - 1) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hDr := Real.rpow_pos_of_pos hD (1 - ρ (grp j))
  simp only [nestedCesDemand]
  rw [hi, hj]
  rw [hj] at hD hDr
  set a := α / (1 - ρ g)
  have he : -α / (1 - ρ g) = -a := by simp only [a]; ring
  have he1 : -a - 1 = -(a + 1) := by ring
  rw [he, he1, Real.rpow_neg (div_pos (hp i) (hf i)).le, Real.rpow_neg (div_pos (hp j) (hf j)).le,
    Real.rpow_neg (div_pos (hp i) (hp j)).le, Real.rpow_add_one (div_pos (hp i) (hp j)).ne',
    Real.div_rpow (hp i).le (hf i).le, Real.div_rpow (hp j).le (hf j).le,
    Real.div_rpow (hf i).le (hf j).le, Real.div_rpow (hp i).le (hp j).le]
  have := Real.rpow_pos_of_pos (hp i) a
  have := Real.rpow_pos_of_pos (hp j) a
  have := Real.rpow_pos_of_pos (hf i) a
  have := Real.rpow_pos_of_pos (hf j) a
  have := hp i
  have := hp j
  field_simp

/-- Feenstra, p. 440: the within-group elasticity of substitution is `σ_g = 1 + α/(1−ρ_g)`,
which exceeds one: along `p_i/p_j = e^s`, `d ln(X_i/X_j)/ds = −σ_g`. -/
theorem equation_B_31_elasticity {α ρg fi fj : ℝ} (hα : 0 < α) (hρ : ρg < 1) (hfi : 0 < fi)
    (hfj : 0 < fj) (s : ℝ) :
    HasDerivAt (fun s => Real.log ((fi / fj) ^ (α / (1 - ρg)) *
        Real.exp s ^ (-(1 + α / (1 - ρg))))) (-(1 + α / (1 - ρg))) s ∧
      1 < 1 + α / (1 - ρg) := by
  refine ⟨cesChoice_logRatio_hasDerivAt (Real.rpow_pos_of_pos (div_pos hfi hfj) _) s, ?_⟩
  have : 0 < α / (1 - ρg) := div_pos hα (sub_pos.mpr hρ)
  linarith

/-- Feenstra, (B.32), p. 440: spending on group `g` is `Σ_{i∈J_g} p_i X_i = αy D_g^{1−ρ_g}/Σ_h
D_h^{1−ρ_h}`. -/
theorem equation_B_32_expenditure [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ}
    {ρ : κ → ℝ} {grp : ι → κ} {f p : ι → ℝ} (j : ι) (hf : ∀ k, 0 < f k)
    (hp : ∀ k, 0 < p k) :
    ∑ i ∈ Finset.univ.filter (fun i => grp i = grp j), p i * nestedCesDemand α ρ grp f p y i =
      α * y * nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) /
        ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  set D := nestedCesInclusive α ρ grp f p (grp j) with hDdef
  set S := ∑ g, nestedCesInclusive α ρ grp f p g ^ (1 - ρ g) with hSdef
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => grp i = grp j),
      p i * nestedCesDemand α ρ grp f p y i =
        α * y * D ^ (1 - ρ (grp j)) / (S * D) * (p i / f i) ^ (-α / (1 - ρ (grp j))) := by
    intro i hi
    have hg : grp i = grp j := (Finset.mem_filter.mp hi).2
    simp only [nestedCesDemand, hg, ← hDdef, ← hSdef]
    have := hp i
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change α * y * D ^ (1 - ρ (grp j)) / (S * D) * D = _
  field_simp

/-- Feenstra, (B.32), p. 440: the ratio of spending on groups `g ∋ i` and `h ∋ j` is
`D_g^{1−ρ_g}/D_h^{1−ρ_h}`. -/
theorem equation_B_32 [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (i j : ι) (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k)
    (hp : ∀ k, 0 < p k) :
    (∑ k ∈ Finset.univ.filter (fun k => grp k = grp i), p k * nestedCesDemand α ρ grp f p y k) /
        (∑ k ∈ Finset.univ.filter (fun k => grp k = grp j),
          p k * nestedCesDemand α ρ grp f p y k) =
      nestedCesInclusive α ρ grp f p (grp i) ^ (1 - ρ (grp i)) /
        nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) := by
  rw [equation_B_32_expenditure i hf hp, equation_B_32_expenditure j hf hp]
  have hS := nestedCes_sum_pos (α := α) (ρ := ρ) (grp := grp) hf hp j
  have := Real.rpow_pos_of_pos (nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j)
    (1 - ρ (grp j))
  field_simp

/-- Feenstra, p. 440: `P_g^{−α} = D_g^{1−ρ_g}`. -/
theorem nestedCesPriceIndex_rpow [Fintype ι] [DecidableEq κ] {α : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (hα : 0 < α) (hf : ∀ k, 0 < f k) (hp : ∀ k, 0 < p k)
    (j : ι) :
    nestedCesPriceIndex α ρ grp f p (grp j) ^ (-α) =
      nestedCesInclusive α ρ grp f p (grp j) ^ (1 - ρ (grp j)) := by
  rw [nestedCesPriceIndex,
    ← Real.rpow_mul (nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp j).le]
  congr 1
  field_simp

/-- Feenstra, p. 440, the price index as printed: the summand exponent `−α(1−ρ_g)` does not give
`D_g^{−(1−ρ_g)/α}`. Counterexample: one product, `p/f = 2`, `α = 1`, `ρ_g = 1/2`: the printed
expression is `2^{1/4}`, while `D_g^{−(1−ρ_g)/α} = 2`. -/
theorem nestedCesPriceIndex_printed_false :
    ¬ ∀ (α : ℝ) (ρ : Fin 1 → ℝ) (grp : Fin 1 → Fin 1) (f p : Fin 1 → ℝ) (g : Fin 1),
      0 < α → (∀ g, ρ g < 1) → (∀ k, 0 < f k) → (∀ k, 0 < p k) →
      (∑ k ∈ Finset.univ.filter (fun k => grp k = g), (p k / f k) ^ (-α * (1 - ρ g))) ^
          (-(1 - ρ g) / α) = nestedCesPriceIndex α ρ grp f p g := by
  intro h
  have h1 := h 1 (fun _ => 1 / 2) id (fun _ => 1) (fun _ => 2) 0 one_pos
    (fun _ => by norm_num) (fun _ => one_pos) (fun _ => two_pos)
  simp only [nestedCesPriceIndex, nestedCesInclusive, id, div_one] at h1
  have hfil : Finset.univ.filter (fun k : Fin 1 => k = 0) = {0} := by decide
  rw [hfil, Finset.sum_singleton, Finset.sum_singleton,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    at h1
  norm_num at h1
  have hlt : (2 : ℝ) ^ (1 / 4 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by norm_num)
  rw [Real.rpow_one] at hlt
  linarith

/-- The algebra behind (B.33): if `E_g/E_h = P_g^{−α}/P_h^{−α}` then
`(E_g/P_g)/(E_h/P_h) = (P_g/P_h)^{−α−1}`. -/
theorem nestedCes_realExpenditure_ratio {α Eg Eh Pg Ph : ℝ} (hEh : 0 < Eh) (hPg : 0 < Pg)
    (hPh : 0 < Ph) (hE : Eg / Eh = Pg ^ (-α) / Ph ^ (-α)) :
    (Eg / Pg) / (Eh / Ph) = (Pg / Ph) ^ (-α - 1) := by
  have hEg : Eg = Eh * (Pg ^ (-α) / Ph ^ (-α)) := by
    rw [← hE]; field_simp
  rw [hEg, Real.rpow_sub_one (div_pos hPg hPh).ne', Real.div_rpow hPg.le hPh.le]
  have := Real.rpow_pos_of_pos hPg (-α)
  have := Real.rpow_pos_of_pos hPh (-α)
  field_simp

/-- Feenstra, (B.33), p. 441: deflating group spending by the price indexes, the
real-expenditure ratio is `(P_g/P_h)^{−α−1}`. -/
theorem equation_B_33 [Fintype ι] [Fintype κ] [DecidableEq κ] {α y : ℝ} {ρ : κ → ℝ}
    {grp : ι → κ} {f p : ι → ℝ} (i j : ι) (hα : 0 < α) (hy : 0 < y) (hf : ∀ k, 0 < f k)
    (hp : ∀ k, 0 < p k) :
    ((∑ k ∈ Finset.univ.filter (fun k => grp k = grp i), p k * nestedCesDemand α ρ grp f p y k) /
        nestedCesPriceIndex α ρ grp f p (grp i)) /
      ((∑ k ∈ Finset.univ.filter (fun k => grp k = grp j),
          p k * nestedCesDemand α ρ grp f p y k) /
        nestedCesPriceIndex α ρ grp f p (grp j)) =
      (nestedCesPriceIndex α ρ grp f p (grp i) / nestedCesPriceIndex α ρ grp f p (grp j)) ^
        (-α - 1) := by
  have hD := nestedCesInclusive_pos (α := α) (ρ := ρ) (grp := grp) hf hp
  have hE := equation_B_32 (α := α) (ρ := ρ) (grp := grp) (y := y) i j hα hy hf hp
  rw [← nestedCesPriceIndex_rpow hα hf hp i, ← nestedCesPriceIndex_rpow hα hf hp j] at hE
  refine nestedCes_realExpenditure_ratio ?_ (Real.rpow_pos_of_pos (hD i) _)
    (Real.rpow_pos_of_pos (hD j) _) hE
  rw [equation_B_32_expenditure j hf hp]
  exact div_pos (mul_pos (mul_pos hα hy) (Real.rpow_pos_of_pos (hD j) _))
    (nestedCes_sum_pos hf hp j)

/-- Feenstra, p. 441: the between-group elasticity of real expenditure with respect to relative
price indexes is `1 + α > 1`: along `P_g/P_h = e^s`, `d ln((P_g/P_h)^{−α−1})/ds = −(1 + α)`. -/
theorem equation_B_33_elasticity {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (fun s => Real.log (1 * Real.exp s ^ (-(1 + α)))) (-(1 + α)) s ∧ 1 < 1 + α :=
  ⟨cesChoice_logRatio_hasDerivAt one_pos s, by linarith⟩

end Feenstra.DiscreteChoice
