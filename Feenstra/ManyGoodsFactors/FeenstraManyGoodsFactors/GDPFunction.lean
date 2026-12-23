/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MWGGeneralEquilibriumExamples.FactorMarkets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Equilibrium conditions and the GDP function with N goods and M factors

Feenstra, *Advanced International Trade*, Chapter 3, pp. 65–67. Goods `i : Fin N` are produced
from factors `j : Fin M` by production functions `fᵢ`; factor demands per unit of output are
`aᵢⱼ(w)`.

* (3.1) `gdpZeroProfit`, (3.2) `gdpFullEmployment` and its matrix form `equation_3_2`.
* (3.3) the GDP function `gdpFunction` (maximal value of output given the endowments), and
  `equation_3_3`: at a factor-market equilibrium (MWG's `IsFactorEqm`) GDP equals the value of
  equilibrium output.
* (3.4a) `equation_3_4a`: `∂G/∂pᵢ = yᵢ` wherever `G(·, V)` is differentiable.
* (3.4b) `equation_3_4b`: `∂G/∂Vⱼ = wⱼ` wherever `G(p, ·)` is differentiable (from MWG's
  supergradient property `factorEqm_supergradient`).
* (3.4c) `equation_3_4c`: the reciprocity relations `∂wⱼ/∂pᵢ = ∂yᵢ/∂Vⱼ` for a `C²` GDP function.
* Non-vacuity: `gdp_oneGood_instance` (one good produced one-for-one from one factor) satisfies
  the hypotheses of (3.4a) and (3.4b).
-/

namespace Feenstra.ManyGoodsFactors

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology Matrix

variable {N M : ℕ}

/-- Feenstra (3.1), p. 65: the zero-profit conditions `pᵢ = cᵢ(w)` for every good. -/
def gdpZeroProfit (c : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  ∀ i, p i = c i w

/-- Feenstra (3.2), p. 65: full employment, `∑ᵢ aᵢⱼ yᵢ = Vⱼ` for every factor `j`. -/
def gdpFullEmployment (a : Fin N → Fin M → ℝ) (y : Fin N → ℝ) (V : Fin M → ℝ) : Prop :=
  ∀ j, ∑ i, a i j * y i = V j

/-- Feenstra (3.2′), p. 66: with `A = [a₁(w), …, a_N(w)]` the `M × N` matrix whose columns are
the industries, full employment reads `AY = V`. -/
theorem equation_3_2 (a : Fin N → Fin M → ℝ) (y : Fin N → ℝ) (V : Fin M → ℝ) :
    gdpFullEmployment a y V ↔ (Matrix.of fun j i => a i j) *ᵥ y = V := by
  constructor
  · intro h
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact h j
  · intro h j
    have := congrFun h j
    simpa [Matrix.mulVec, dotProduct] using this

/-- The values of output `∑ᵢ pᵢ fᵢ(vᵢ)` over allocations `vᵢ ≥ 0` with `∑ᵢ vᵢ = V`. -/
def gdpRevenueSet (f : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ) (V : Fin M → ℝ) : Set ℝ :=
  {r | ∃ v : Fin N → Fin M → ℝ, (∀ i, v i ∈ nonnegOrthant M) ∧ ∑ i, v i = V ∧
    r = ∑ i, p i * f i (v i)}

/-- Feenstra (3.3), p. 66: the GDP function `G(p, V) = max {∑ᵢ pᵢ fᵢ(vᵢ) : vᵢ ≥ 0, ∑ᵢ vᵢ = V}`
(the constraint written with equality, as in the text). -/
noncomputable def gdpFunction (f : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ) (V : Fin M → ℝ) :
    ℝ :=
  sSup (gdpRevenueSet f p V)

/-- At a factor-market equilibrium the value of equilibrium output is the largest element of
the revenue set (MWG's `factorEqm_revenue_max`). -/
theorem gdp_isGreatest {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ} {V w : Fin M → ℝ}
    {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z) :
    IsGreatest (gdpRevenueSet f p V) (∑ i, p i * f i (z i)) := by
  refine ⟨⟨z, fun i => (h.2.1 i).1, h.2.2, rfl⟩, ?_⟩
  rintro r ⟨v, hv, hsum, rfl⟩
  exact factorEqm_revenue_max h hv hsum

/-- Feenstra (3.3), p. 66: at a factor-market equilibrium `(w, z)` GDP is the value of the
equilibrium outputs, `G(p, V) = ∑ᵢ pᵢ fᵢ(zᵢ)`. -/
theorem equation_3_3 {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ} {V w : Fin M → ℝ}
    {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z) :
    gdpFunction f p V = ∑ i, p i * f i (z i) :=
  (gdp_isGreatest h).csSup_eq

/-- Fermat's rule for a supporting hyperplane: if `φ ≥ φ(x₀) + ℓ(x - x₀)` near `x₀` and `φ` is
differentiable at `x₀`, then `φ'(x₀) = ℓ`. -/
theorem gdp_fderiv_eq_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' ℓ : E →L[ℝ] ℝ} {x₀ : E} (hφ : HasFDerivAt φ φ' x₀)
    (hsupp : ∀ᶠ x in 𝓝 x₀, φ x₀ + ℓ (x - x₀) ≤ φ x) : φ' = ℓ := by
  have hmin : IsLocalMin (fun x => φ x - ℓ x) x₀ := by
    filter_upwards [hsupp] with x hx
    rw [map_sub] at hx
    linarith
  have := hmin.hasFDerivAt_eq_zero (hφ.sub ℓ.hasFDerivAt)
  exact sub_eq_zero.1 this

/-- The linear functional `x ↦ ∑ₖ cₖ xₖ` on `Fin n → ℝ`. -/
noncomputable def gdpLinear {n : ℕ} (c : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k, c k • ContinuousLinearMap.proj k

theorem gdpLinear_apply {n : ℕ} (c x : Fin n → ℝ) : gdpLinear c x = ∑ k, c k * x k := by
  simp [gdpLinear]

theorem gdpLinear_single {n : ℕ} (c : Fin n → ℝ) (k : Fin n) :
    gdpLinear c (Pi.single k 1) = c k := by
  rw [gdpLinear_apply]
  simp [Pi.single_apply]

/-- Feenstra (3.4a), p. 66: **`∂G/∂pᵢ = yᵢ`**. Let `(w, z)` be a factor-market equilibrium at
prices `p`, let equilibria exist at all prices near `p` (so that GDP is finite there), and let
`G(·, V)` be differentiable at `p`. Then the derivative of GDP in `pᵢ` is the equilibrium output
`yᵢ = fᵢ(zᵢ)`. -/
theorem equation_3_4a {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ} {V w : Fin M → ℝ}
    {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z)
    (hnear : ∀ᶠ p' in 𝓝 p, ∃ w' z', IsFactorEqm f p' V w' z')
    {G' : (Fin N → ℝ) →L[ℝ] ℝ} (hG : HasFDerivAt (fun p' => gdpFunction f p' V) G' p)
    (i : Fin N) : G' (Pi.single i 1) = f i (z i) := by
  have hsupp : ∀ᶠ p' in 𝓝 p, gdpFunction f p V + gdpLinear (fun k => f k (z k)) (p' - p) ≤
      gdpFunction f p' V := by
    filter_upwards [hnear] with p' ⟨w', z', h'⟩
    rw [equation_3_3 h, gdpLinear_apply]
    have hmem : ∑ k, p' k * f k (z k) ∈ gdpRevenueSet f p' V :=
      ⟨z, fun k => (h.2.1 k).1, h.2.2, rfl⟩
    have hle := le_csSup (gdp_isGreatest h').bddAbove hmem
    have : ∑ k, p k * f k (z k) + ∑ k, f k (z k) * (p' - p) k = ∑ k, p' k * f k (z k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [this]
    exact hle
  rw [gdp_fderiv_eq_of_support hG hsupp, gdpLinear_single]

/-- Feenstra (3.4b), p. 66: **`∂G/∂Vⱼ = wⱼ`**. Let `(w, z)` be a factor-market equilibrium at
prices `p` and endowments `V ≫ 0`, and let `G(p, ·)` be differentiable at `V`. Then the
derivative of GDP in `Vⱼ` is the equilibrium factor price `wⱼ`. (There must be at least one good,
`NeZero N`, so that every endowment can be allocated.) -/
theorem equation_3_4b [NeZero N] {f : Fin N → (Fin M → ℝ) → ℝ} {p : Fin N → ℝ}
    {V w : Fin M → ℝ} {z : Fin N → Fin M → ℝ} (h : IsFactorEqm f p V w z) (hV : ∀ k, 0 < V k)
    {G' : (Fin M → ℝ) →L[ℝ] ℝ} (hG : HasFDerivAt (fun V' => gdpFunction f p V') G' V)
    (j : Fin M) : G' (Pi.single j 1) = w j := by
  have hpos : ∀ᶠ V' in 𝓝 V, ∀ k, 0 < V' k :=
    eventually_all.2 fun k => (continuous_apply k).continuousAt.eventually (lt_mem_nhds (hV k))
  have hsupp : ∀ᶠ V' in 𝓝 V, -gdpFunction f p V + gdpLinear (-w) (V' - V) ≤
      -gdpFunction f p V' := by
    filter_upwards [hpos] with V' hV'
    have hne : (gdpRevenueSet f p V').Nonempty := by
      refine ⟨_, fun i => if i = 0 then V' else 0, fun i k => ?_, ?_, rfl⟩
      · by_cases hi : i = 0 <;> simp [hi, (hV' k).le]
      · simp
    have hle : gdpFunction f p V' ≤ gdpFunction f p V + w ⬝ᵥ (V' - V) := by
      refine csSup_le hne ?_
      rintro r ⟨v, hv, hsum, rfl⟩
      have := factorEqm_supergradient h hv
      rw [hsum, equation_3_3 h] at *
      rw [dotProduct_sub]
      linarith
    rw [gdpLinear_apply]
    have : ∑ k, (-w) k * (V' - V) k = -(w ⬝ᵥ (V' - V)) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    rw [this]
    linarith
  have := gdp_fderiv_eq_of_support hG.neg hsupp
  have h2 := congrArg (fun L : (Fin M → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) this
  simp only [gdpLinear_single, Pi.neg_apply] at h2
  have h3 : (-G') (Pi.single j 1) = -G' (Pi.single j 1) := rfl
  linarith

/-- Outputs implied by a GDP function `G(p, V)` on price–endowment space:
`yᵢ(p, V) = ∂G/∂pᵢ`. -/
noncomputable def gdpOutput (G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ) (i : Fin N)
    (x : (Fin N → ℝ) × (Fin M → ℝ)) : ℝ :=
  fderiv ℝ G x (Pi.single i 1, 0)

/-- Factor prices implied by a GDP function: `wⱼ(p, V) = ∂G/∂Vⱼ`. -/
noncomputable def gdpFactorPrice (G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ) (j : Fin M)
    (x : (Fin N → ℝ) × (Fin M → ℝ)) : ℝ :=
  fderiv ℝ G x (0, Pi.single j 1)

/-- The derivative of `x ↦ G'(x) v` is the second derivative applied to `v` second. -/
theorem gdp_fderiv_apply_const {G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ}
    {x : (Fin N → ℝ) × (Fin M → ℝ)} (hG : ContDiffAt ℝ 2 G x)
    (u v : (Fin N → ℝ) × (Fin M → ℝ)) :
    fderiv ℝ (fun x' => fderiv ℝ G x' v) x u = fderiv ℝ (fderiv ℝ G) x u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- Feenstra (3.4c), p. 66: the **reciprocity relations** (Samuelson 1953–54). For a GDP function
that is `C²` at `(p, V)`, `∂wⱼ/∂pᵢ = ∂²G/∂pᵢ∂Vⱼ = ∂yᵢ/∂Vⱼ`: the Stolper–Samuelson derivatives
equal the Rybczynski derivatives (Young's theorem). -/
theorem equation_3_4c {G : (Fin N → ℝ) × (Fin M → ℝ) → ℝ} {x : (Fin N → ℝ) × (Fin M → ℝ)}
    (hG : ContDiffAt ℝ 2 G x) (i : Fin N) (j : Fin M) :
    fderiv ℝ (gdpFactorPrice G j) x (Pi.single i 1, 0) =
      fderiv ℝ (gdpOutput G i) x (0, Pi.single j 1) := by
  have hsymm : IsSymmSndFDerivAt ℝ G x :=
    hG.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  unfold gdpFactorPrice gdpOutput
  rw [gdp_fderiv_apply_const hG, gdp_fderiv_apply_const hG]
  exact hsymm _ _

/-- A one-good, one-factor economy producing `y = v` (the good is the factor). -/
def gdpOneGood : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ v => v 0

/-- In the one-good economy, every price `p ≫ 0` and endowment `V ≥ 0` have the factor-market
equilibrium `w = p`, `z = V`. -/
theorem gdpOneGood_eqm {p : Fin 1 → ℝ} (hp : 0 < p 0) {V : Fin 1 → ℝ} (hV : 0 ≤ V 0) :
    IsFactorEqm gdpOneGood p V (fun _ => p 0) (fun _ => V) := by
  refine ⟨fun l => by fin_cases l; exact hp, fun j => ⟨fun l => by fin_cases l; exact hV,
    fun z' _ => ?_⟩, by simp⟩
  fin_cases j
  simp [gdpOneGood, dotProduct]

/-- In the one-good economy GDP is `G(p, V) = p V` for `V ≥ 0`. -/
theorem gdpOneGood_gdp (p : Fin 1 → ℝ) {V : Fin 1 → ℝ} (hV : 0 ≤ V 0) :
    gdpFunction gdpOneGood p V = p 0 * V 0 := by
  have : gdpRevenueSet gdpOneGood p V = {p 0 * V 0} := by
    ext r
    simp only [gdpRevenueSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, -, hsum, rfl⟩
      simp only [Fin.sum_univ_one] at hsum ⊢
      simp [gdpOneGood, hsum]
    · rintro rfl
      refine ⟨fun _ => V, fun _ l => by fin_cases l; exact hV, by simp, ?_⟩
      simp [gdpOneGood]
  rw [gdpFunction, this, csSup_singleton]

/-- **Non-vacuity of (3.4a) and (3.4b).** In the one-good economy at `p = 1`, `V = 1`: there is
an equilibrium, equilibria exist at all nearby prices, and `G` is differentiable in `p` and in
`V`, so `equation_3_4a` and `equation_3_4b` apply (giving `∂G/∂p = 1 = y` and
`∂G/∂V = 1 = w`). -/
theorem gdp_oneGood_instance :
    IsFactorEqm gdpOneGood (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => fun _ => 1) ∧
    (∀ᶠ p' in 𝓝 (fun _ => (1 : ℝ)), ∃ w' z',
      IsFactorEqm gdpOneGood p' (fun _ => 1) w' z') ∧
    HasFDerivAt (fun p' => gdpFunction gdpOneGood p' (fun _ => 1))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (fun _ => (1 : ℝ)) ∧
    HasFDerivAt (fun V' => gdpFunction gdpOneGood (fun _ => 1) V')
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (fun _ => (1 : ℝ)) := by
  refine ⟨gdpOneGood_eqm one_pos zero_le_one, ?_, ?_, ?_⟩
  · have : ∀ᶠ p' in 𝓝 (fun _ => (1 : ℝ)), 0 < p' (0 : Fin 1) :=
      (continuous_apply 0).continuousAt.eventually (lt_mem_nhds one_pos)
    filter_upwards [this] with p' hp'
    exact ⟨_, _, gdpOneGood_eqm hp' zero_le_one⟩
  · have : (fun p' => gdpFunction gdpOneGood p' (fun _ => 1)) =
        fun p' : Fin 1 → ℝ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 p' := by
      funext p'
      rw [gdpOneGood_gdp p' zero_le_one]
      simp
    rw [this]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  · have hpos : ∀ᶠ V' in 𝓝 (fun _ => (1 : ℝ)), 0 ≤ V' (0 : Fin 1) :=
      (continuous_apply 0).continuousAt.eventually (le_mem_nhds one_pos)
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with V' hV'
    rw [gdpOneGood_gdp _ hV']
    simp

end Feenstra.ManyGoodsFactors
