/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Estimating the HOV model once again (Feenstra, Chapter 3, pp. 93–96)

Davis and Weinstein (2001). Countries `i : ι`, goods `j : γ`, factors `k : κ`; the technology of
country `i` is the matrix `A i : Matrix κ γ ℝ` with entries `a_{ijk}` (factor `k` per unit of
good `j`).

* (3.37) the regression `ln a_{ijk} = αⁱ + β_{jk} + γ_k (Kⁱ/Lⁱ) + ε_{ijk}`: fitted requirements
  (`dfsHOPredictedReq`), residuals (`dfsHOResidual`), the decomposition `a = â · exp ε`
  (`equation_3_37`) and perfect fit (`equation_3_37_perfectFit`).
* pp. 93–94: in the fitted technology, a country with a higher capital–labour endowment uses a
  higher capital–labour ratio in every good when `γ_K > γ_L` (`dfsHO_capitalIntensity_lt`).
* fn 22: `δⁱ = exp(−αⁱ)` turns the uniform-difference fit into Chapter 2's
  `δⁱ Aⁱ = A` with `δⁱ = 1` for the average country (`footnote_22`, `footnote_22_delta_eq_one`,
  `footnote_22_delta_lt_one`).
* (3.38)–(3.39) bilateral factor contents (`bilateralHOVFactorContent`,
  `bilateralHOVPropExports`); (3.40) holds as an identity under full employment with the
  estimated technologies and exports proportional to the importer's GDP share
  (`bilateralHOV_equation_3_40`, the Trefler (1998) identity, Chapter 2's (2.13)), in particular
  when the regression fits perfectly (`bilateralHOV_perfectFit`); then the sign test passes for
  every country and factor (`bilateralHOV_signTest`). With actual exports (3.38) the identity
  can fail (`bilateralHOV_equation_3_40_needs_proportional`).
-/

namespace Feenstra.ManyGoodsFactors

open Finset Matrix

/-- Feenstra (3.37), p. 94: the fitted ("predicted") factor requirements
`â_{ijk} = exp(αⁱ + β_{jk} + γ_k (Kⁱ/Lⁱ))`, as the matrix `Âⁱ` with `(k, j)` entry `â_{ijk}`;
`KL i` is the endowment ratio `Kⁱ/Lⁱ`. -/
noncomputable def dfsHOPredictedReq {ι γ κ : Type*} (α : ι → ℝ) (β : γ → κ → ℝ) (g : κ → ℝ)
    (KL : ι → ℝ) (i : ι) : Matrix κ γ ℝ :=
  fun k j => Real.exp (α i + β j k + g k * KL i)

/-- Feenstra (3.37), p. 94: the regression residual
`ε_{ijk} = ln a_{ijk} − (αⁱ + β_{jk} + γ_k (Kⁱ/Lⁱ))`. -/
noncomputable def dfsHOResidual {ι γ κ : Type*} (A : ι → Matrix κ γ ℝ) (α : ι → ℝ)
    (β : γ → κ → ℝ) (g : κ → ℝ) (KL : ι → ℝ) (i : ι) (j : γ) (k : κ) : ℝ :=
  Real.log (A i k j) - (α i + β j k + g k * KL i)

/-- Feenstra (3.37), p. 94: every positive technology decomposes as fitted requirement times
the exponential of the residual, `a_{ijk} = â_{ijk} · exp ε_{ijk}`. -/
theorem equation_3_37 {ι γ κ : Type*} {A : ι → Matrix κ γ ℝ} {α : ι → ℝ} {β : γ → κ → ℝ}
    {g : κ → ℝ} {KL : ι → ℝ} {i : ι} {j : γ} {k : κ} (hA : 0 < A i k j) :
    A i k j = dfsHOPredictedReq α β g KL i k j * Real.exp (dfsHOResidual A α β g KL i j k) := by
  unfold dfsHOPredictedReq dfsHOResidual
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hA]

/-- Feenstra p. 95: the regression (3.37) fits perfectly (all residuals zero) exactly when the
fitted technology is the true one. -/
theorem equation_3_37_perfectFit {ι γ κ : Type*} {A : ι → Matrix κ γ ℝ} {α : ι → ℝ}
    {β : γ → κ → ℝ} {g : κ → ℝ} {KL : ι → ℝ} (hA : ∀ i k j, 0 < A i k j) :
    (∀ i j k, dfsHOResidual A α β g KL i j k = 0) ↔ A = dfsHOPredictedReq α β g KL := by
  constructor
  · intro h
    funext i k j
    rw [equation_3_37 (hA i k j), h, Real.exp_zero, mul_one]
  · intro h i j k
    rw [dfsHOResidual, h, dfsHOPredictedReq, Real.log_exp, sub_self]

/-- Feenstra pp. 93–94: in the fitted technology (3.37), if `γ_K > γ_L` then a country with a
higher capital–labour endowment uses a strictly higher capital–labour ratio `â_{ijK}/â_{ijL}`
in every good `j` (the DFS chain of factor intensities that motivates (3.37)). -/
theorem dfsHO_capitalIntensity_lt {ι γ κ : Type*} {α : ι → ℝ} {β : γ → κ → ℝ} {g : κ → ℝ}
    {KL : ι → ℝ} {i h : ι} {kK kL : κ} (hg : g kL < g kK) (hKL : KL h < KL i) (j : γ) :
    dfsHOPredictedReq α β g KL h kK j / dfsHOPredictedReq α β g KL h kL j <
      dfsHOPredictedReq α β g KL i kK j / dfsHOPredictedReq α β g KL i kL j := by
  unfold dfsHOPredictedReq
  rw [← Real.exp_sub, ← Real.exp_sub, Real.exp_lt_exp]
  nlinarith

/-- Feenstra fn 22, p. 94: the uniform-difference parameter of Chapter 2 is `δⁱ = exp(−αⁱ)`. -/
noncomputable def dfsHODelta {ι : Type*} (α : ι → ℝ) (i : ι) : ℝ := Real.exp (-α i)

/-- Feenstra fn 22, p. 94: when (3.37) has only `αⁱ` and `β_{jk}` (`γ = 0`), the fitted
technologies satisfy Chapter 2's uniform-difference form `δⁱ Âⁱ = Ā` with `δⁱ = exp(−αⁱ)` and
the average technology `Ā_{kj} = exp β_{jk}`. -/
theorem footnote_22 {ι γ κ : Type*} (α : ι → ℝ) (β : γ → κ → ℝ) (KL : ι → ℝ) (i : ι) :
    dfsHODelta α i • dfsHOPredictedReq α β (fun _ => 0) KL i = fun k j => Real.exp (β j k) := by
  funext k j
  simp only [dfsHODelta, dfsHOPredictedReq, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero,
    ← Real.exp_add]
  congr 1
  ring

/-- Feenstra fn 22, p. 94: `δⁱ = 1` exactly for the average country, `αⁱ = 0`. -/
theorem footnote_22_delta_eq_one {ι : Type*} (α : ι → ℝ) (i : ι) :
    dfsHODelta α i = 1 ↔ α i = 0 := by
  rw [dfsHODelta, Real.exp_eq_one_iff, neg_eq_zero]

/-- Feenstra fn 22, p. 94: `δⁱ < 1` (less efficient than average) exactly when `αⁱ > 0`
(uniformly higher factor requirements). -/
theorem footnote_22_delta_lt_one {ι : Type*} (α : ι → ℝ) (i : ι) :
    dfsHODelta α i < 1 ↔ 0 < α i := by
  rw [dfsHODelta, Real.exp_lt_one_iff, neg_lt_zero]

/-- Feenstra (3.38), p. 95: the factor content of exports from `i` to `j`, measured with the
exporter's (estimated) technology, `F̂ⁱʲ = Âⁱ Xⁱʲ`. -/
def bilateralHOVFactorContent {ι γ κ : Type*} [Fintype γ] (A : ι → Matrix κ γ ℝ)
    (X : ι → ι → γ → ℝ) (i j : ι) : κ → ℝ :=
  A i *ᵥ X i j

/-- Feenstra (3.39), p. 95: exports estimated in proportion to the purchasing country's GDP
share, `X̂ⁱʲ = sʲ Yⁱ`. -/
def bilateralHOVPropExports {ι γ : Type*} (s : ι → ℝ) (Y : ι → γ → ℝ) (i j : ι) : γ → ℝ :=
  s j • Y i

/-- Feenstra (3.40), p. 95 (the Trefler (1998) identity, Chapter 2's (2.13)): if the estimated
technologies satisfy full employment `Âⁱ Yⁱ = Vⁱ`, the shares sum to one, and factor contents
are measured as in (3.39) from exports proportional to the importer's GDP share, then
`Vⁱ − sⁱ ∑ⱼ Vʲ = ∑_{j≠i} F̂ⁱʲ − ∑_{j≠i} F̂ʲⁱ` holds identically. -/
theorem bilateralHOV_equation_3_40 {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (A : ι → Matrix κ γ ℝ) (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j =
      ∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) i j -
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) j i := by
  simp only [bilateralHOVFactorContent, bilateralHOVPropExports, mulVec_smul, hfull]
  rw [← Finset.sum_smul, ← Finset.smul_sum, Finset.sum_erase_eq_sub (mem_univ i), hs,
    ← Finset.add_sum_erase _ _ (mem_univ i), sub_smul, one_smul, smul_add]
  abel

/-- Feenstra p. 95: if the regression (3.37) fits perfectly and the true technologies satisfy
full employment, then with exports proportional to GDP shares, (3.40) holds identically when
the factor contents use the fitted technologies `Âⁱ`. -/
theorem bilateralHOV_perfectFit {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    {A : ι → Matrix κ γ ℝ} {α : ι → ℝ} {β : γ → κ → ℝ} {g : κ → ℝ} {KL : ι → ℝ}
    (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ) (hA : ∀ i k j, 0 < A i k j)
    (hfit : ∀ i j k, dfsHOResidual A α β g KL i j k = 0) (hfull : ∀ i, A i *ᵥ Y i = V i)
    (hs : ∑ i, s i = 1) (i : ι) :
    V i - s i • ∑ j, V j =
      ∑ j ∈ univ.erase i, bilateralHOVFactorContent (dfsHOPredictedReq α β g KL)
          (bilateralHOVPropExports s Y) i j -
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent (dfsHOPredictedReq α β g KL)
          (bilateralHOVPropExports s Y) j i := by
  have hAeq := (equation_3_37_perfectFit hA).1 hfit
  rw [← hAeq]
  exact bilateralHOV_equation_3_40 A Y V s hfull hs i

/-- Feenstra p. 95, the sign test: for factor `k` of country `i`, the two sides of (3.40)
(relative endowment and measured net factor-content of trade) have the same sign, in the
weak sense `0 ≤ lhs · rhs`. -/
def bilateralHOVSignTest (lhs rhs : ℝ) : Prop := 0 ≤ lhs * rhs

/-- Feenstra p. 95 ("no coincidence"): under the hypotheses of (3.40) the sign test passes for
every country and every factor. -/
theorem bilateralHOV_signTest {ι γ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (A : ι → Matrix κ γ ℝ) (Y : ι → γ → ℝ) (V : ι → κ → ℝ) (s : ι → ℝ)
    (hfull : ∀ i, A i *ᵥ Y i = V i) (hs : ∑ i, s i = 1) (i : ι) (k : κ) :
    bilateralHOVSignTest ((V i - s i • ∑ j, V j) k)
      ((∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) i j -
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent A (bilateralHOVPropExports s Y) j i) k) := by
  rw [bilateralHOVSignTest, ← bilateralHOV_equation_3_40 A Y V s hfull hs i]
  exact mul_self_nonneg _

/-- Feenstra (3.38)–(3.40), p. 95: with actual exports (3.38) rather than exports proportional
to GDP (3.39), (3.40) need not hold. Two countries, one good, one factor, unit technology,
`Y = V = (1, 1)`, `s = (1/2, 1/2)`, and Home exporting one unit while Foreign exports nothing:
the left side of (3.40) for Home is `0`, the right side `1`. -/
theorem bilateralHOV_equation_3_40_needs_proportional :
    ¬ ∀ (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (Y : Fin 2 → Fin 1 → ℝ) (V : Fin 2 → Fin 1 → ℝ)
      (s : Fin 2 → ℝ) (X : Fin 2 → Fin 2 → Fin 1 → ℝ), (∀ i, A i *ᵥ Y i = V i) →
      ∑ i, s i = 1 → ∀ i, V i - s i • ∑ j, V j =
        ∑ j ∈ univ.erase i, bilateralHOVFactorContent A X i j -
          ∑ j ∈ univ.erase i, bilateralHOVFactorContent A X j i := by
  intro h
  have := congrFun (h (fun _ _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2)
    (fun i j _ => if i = 0 ∧ j = 1 then 1 else 0) (fun i => by
      funext k; simp [mulVec, dotProduct]) (by norm_num [Fin.sum_univ_two]) 0) 0
  have he : (univ.erase (0 : Fin 2)) = {1} := by decide
  simp [he, bilateralHOVFactorContent] at this
  simp [mulVec, dotProduct] at this

end Feenstra.ManyGoodsFactors
