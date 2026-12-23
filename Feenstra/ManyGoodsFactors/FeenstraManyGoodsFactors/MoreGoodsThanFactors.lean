/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# More goods than factors (Feenstra, Ch. 3, pp. 83–87)

`N` goods, `M < N` factors, and the technique matrix `A` (`M × N`, `A k i = a_ik`, the input of
factor `k` per unit of good `i`) at the factor prices `w` of the equilibrium under study.

Definitions: `moreGoodsFeasible A V` (outputs with `y ≥ 0`, `A y ≤ V`), the GDP function
`moreGoodsGDP A V p` (3.3) of this technology, the Dixit–Norman FPE set `moreGoodsFPESet A D`
(p. 86) and determinacy of production `moreGoodsDeterminate A Y`.

Results:

* `moreGoods_zeroProfit_nongeneric`, `moreGoods_zeroProfit_measure_zero` (pp. 83–84): the
  prices at which all `N` goods break even, `p = Aᵀ w`, form a proper subspace of measure zero;
* `moreGoods_outputs_indeterminate` (p. 84): if all goods are produced, the full-employment
  outputs contain a segment through `y` (a ruled segment); `moreGoods_gdp_eq` and
  `moreGoods_ruled_segment`: at break-even prices every full-employment output maximises GDP,
  so the price plane touches the PPF along the segment;
* `footnote_17` (fn 17, p. 84): then the GDP function is not differentiable in prices;
* `equation_3_26` (world full employment), `moreGoods_fpeSet_iff` (FPE set, p. 86),
  `moreGoods_fpeSet_zonotope`, `moreGoods_fpeSet_foreign`, `moreGoods_chain_mem` and
  `moreGoods_chain_foreign_mem` (Figure 3.8's chains), `moreGoods_fpe_gdp` (FPE) and
  `moreGoods_fpeSet_indeterminate` (indeterminacy inside the set);
* `equation_3_27` (`AB = I` when `N = M`); `bernsteinWeinstein_identity`,
  `bernsteinWeinstein_identity_regressors`, `bernsteinWeinstein_identity_intercept`: under exact
  full employment in every region the OLS coefficients satisfy `AB = I_M` whatever `N`;
  `bernsteinWeinstein_test_uninformative` and `bernsteinWeinstein_test_printed_false`: so the
  test of p. 86 cannot detect indeterminate production.
-/

namespace Feenstra.ManyGoodsFactors

open Matrix MeasureTheory Filter Topology

variable {M N : ℕ}

/-- Feenstra, (3.2), p. 65, with the techniques fixed: outputs `y ≥ 0` with `A y ≤ V`. -/
def moreGoodsFeasible (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ) : Set (Fin N → ℝ) :=
  {y | 0 ≤ y ∧ A *ᵥ y ≤ V}

/-- Feenstra, GDP function (3.3), p. 65, of the fixed-coefficient technology `A`:
`G(p, V) = sup {p · y : y ≥ 0, A y ≤ V}`. -/
noncomputable def moreGoodsGDP (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ) (p : Fin N → ℝ) :
    ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' moreGoodsFeasible A V)

/-- Feenstra, pp. 83–84: with more goods than factors, the prices at which all goods break even
(`pᵢ = cᵢ(w) = Σ_k w_k a_ik` for some `w`, i.e. `p = w A`) form a proper subspace. -/
theorem moreGoods_zeroProfit_nongeneric (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) :
    LinearMap.range A.vecMulLinear ≠ ⊤ := by
  intro h
  have h1 := LinearMap.finrank_range_le A.vecMulLinear
  rw [h, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  omega

/-- Feenstra, p. 84: "for most price vectors" not all goods can break even: the break-even
prices have Lebesgue measure zero. -/
theorem moreGoods_zeroProfit_measure_zero (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) :
    volume {p : Fin N → ℝ | ∃ w, p = w ᵥ* A} = 0 := by
  have h := Measure.addHaar_submodule volume _ (moreGoods_zeroProfit_nongeneric A hMN)
  convert h using 2
  ext p
  simp [eq_comm]

/-- With more goods than factors, `A` has a nonzero kernel vector. -/
lemma moreGoods_exists_ker (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧ A *ᵥ z = 0 := by
  have h : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact hMN
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨z, hz0, hz⟩

/-- Feenstra, p. 84: with more goods than factors and all goods produced (`y ≫ 0`), the full
employment conditions do not pin down outputs: there is a direction `z ≠ 0` along which
`y + t z` stays positive and fully employs `V` for all small `t` (a ruled segment of outputs). -/
theorem moreGoods_outputs_indeterminate (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N)
    (V : Fin M → ℝ) (y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (hFE : A *ᵥ y = V) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), A *ᵥ (y + t • z) = V ∧ ∀ i, 0 < (y + t • z) i := by
  obtain ⟨z, hz0, hz⟩ := moreGoods_exists_ker A hMN
  refine ⟨z, hz0, ?_⟩
  have hpos : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (y + t • z) i := by
    intro i
    have hc : ContinuousAt (fun t : ℝ => (y + t • z) i) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact continuousAt_const.eventually_lt hc (by simpa using hy i)
  refine (eventually_all.2 hpos).mono fun t ht => ⟨?_, ht⟩
  rw [mulVec_add, mulVec_smul, hz, smul_zero, add_zero, hFE]

/-- Feenstra, p. 84: at break-even prices `p = w A` (`w ≥ 0`), GDP equals factor income `w · V`
whenever some output `y₀ ≥ 0` fully employs `V`, and every full-employment output attains it. -/
theorem moreGoods_gdp_eq (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ) (w : Fin M → ℝ)
    (hw : 0 ≤ w) (y₀ : Fin N → ℝ) (hy₀ : 0 ≤ y₀) (hFE : A *ᵥ y₀ = V) :
    moreGoodsGDP A V (w ᵥ* A) = w ⬝ᵥ V := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨y₀, ⟨hy₀, hFE.le⟩, ?_⟩, ?_⟩
  · simp only
    rw [← dotProduct_mulVec, hFE]
  · rintro g ⟨y, ⟨_, hyV⟩, rfl⟩
    simp only
    rw [← dotProduct_mulVec]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hyV k) (hw k)

/-- Feenstra, Figure 3.7, p. 85: at break-even prices the plane `p · y = G` touches the PPF along
the whole ruled segment of full-employment outputs: each `y + t z` of
`moreGoods_outputs_indeterminate` is feasible and attains `G(p, V)`. -/
theorem moreGoods_ruled_segment (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N) (V : Fin M → ℝ)
    (w : Fin M → ℝ) (hw : 0 ≤ w) (y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (hFE : A *ᵥ y = V) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), y + t • z ∈ moreGoodsFeasible A V ∧
      (w ᵥ* A) ⬝ᵥ (y + t • z) = moreGoodsGDP A V (w ᵥ* A) := by
  obtain ⟨z, hz0, hev⟩ := moreGoods_outputs_indeterminate A hMN V y hy hFE
  refine ⟨z, hz0, hev.mono fun t ⟨hA, hpos⟩ => ⟨⟨fun i => (hpos i).le, hA.le⟩, ?_⟩⟩
  rw [moreGoods_gdp_eq A V w hw y (fun i => (hy i).le) hFE, ← dotProduct_mulVec, hA]

/-- With `A ≫ 0` and at least one factor, the feasible outputs are bounded, so GDP is finite. -/
lemma moreGoods_bddAbove (A : Matrix (Fin M) (Fin N) ℝ) (hA : ∀ k i, 0 < A k i) (k₀ : Fin M)
    (V : Fin M → ℝ) (p : Fin N → ℝ) :
    BddAbove ((fun y => p ⬝ᵥ y) '' moreGoodsFeasible A V) := by
  refine ⟨∑ i, |p i| * (V k₀ / A k₀ i), ?_⟩
  rintro g ⟨y, ⟨hy0, hyV⟩, rfl⟩
  have hb : ∀ i, y i ≤ V k₀ / A k₀ i := by
    intro i
    rw [le_div_iff₀ (hA k₀ i)]
    have h1 : A k₀ i * y i ≤ ∑ j, A k₀ j * y j :=
      Finset.single_le_sum (f := fun j => A k₀ j * y j)
        (fun j _ => mul_nonneg (hA k₀ j).le (hy0 j)) (Finset.mem_univ i)
    have h2 : (A *ᵥ y) k₀ ≤ V k₀ := hyV k₀
    simp only [mulVec, dotProduct] at h2
    linarith
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  calc p i * y i ≤ |p i| * y i := mul_le_mul_of_nonneg_right (le_abs_self _) (hy0 i)
    _ ≤ |p i| * (V k₀ / A k₀ i) := mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

/-- If `y_b` is feasible and attains `G` at `p₀`, any derivative of `G` along `eᵢ` at `p₀` equals
`y_b i` (Hotelling's lemma in the direction `eᵢ`). -/
lemma moreGoods_deriv_eq_of_optimal (A : Matrix (Fin M) (Fin N) ℝ) (V : Fin M → ℝ)
    (p₀ : Fin N → ℝ) (i : Fin N) (D : ℝ)
    (hbdd : ∀ q, BddAbove ((fun y => q ⬝ᵥ y) '' moreGoodsFeasible A V))
    (hD : HasDerivAt (fun s : ℝ => moreGoodsGDP A V (p₀ + s • Pi.single i 1)) D 0)
    (yb : Fin N → ℝ) (hyb : yb ∈ moreGoodsFeasible A V) (hopt : p₀ ⬝ᵥ yb = moreGoodsGDP A V p₀) :
    D = yb i := by
  have hmin : IsLocalMin (fun s : ℝ => moreGoodsGDP A V (p₀ + s • Pi.single i 1) - s * yb i) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hle : (p₀ + s • Pi.single i 1) ⬝ᵥ yb ≤ moreGoodsGDP A V (p₀ + s • Pi.single i 1) :=
      le_csSup (hbdd _) ⟨yb, hyb, rfl⟩
    have he : (p₀ + s • Pi.single i 1) ⬝ᵥ yb = p₀ ⬝ᵥ yb + s * yb i := by
      simp [add_dotProduct, smul_dotProduct]
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have h := hmin.hasDerivAt_eq_zero (hD.sub ((hasDerivAt_id (0 : ℝ)).mul_const (yb i)))
  simp only [one_mul] at h
  linarith

/-- Feenstra, fn 17, p. 84: with more goods than factors, at break-even prices `p = w A` at which
all goods are produced, the GDP function is not differentiable in the product prices
(`A ≫ 0`, at least one factor). -/
theorem footnote_17 (A : Matrix (Fin M) (Fin N) ℝ) (hA : ∀ k i, 0 < A k i) (hMN : M < N)
    (hM : 0 < M) (V : Fin M → ℝ) (w : Fin M → ℝ) (hw : 0 ≤ w) (y : Fin N → ℝ)
    (hy : ∀ i, 0 < y i) (hFE : A *ᵥ y = V) :
    ¬ DifferentiableAt ℝ (moreGoodsGDP A V) (w ᵥ* A) := by
  intro hd
  have hbdd := moreGoods_bddAbove A hA ⟨0, hM⟩ V
  obtain ⟨z, hz0, hev⟩ := moreGoods_ruled_segment A hMN V w hw y hy hFE
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hfeas, hopt⟩ := hball ht
  have hne : y + (ε / 2) • z ≠ y := by
    intro h
    apply hz0
    have h2 : (ε / 2) • z = 0 := by
      have := congrArg (fun u => u - y) h
      simpa using this
    exact (smul_eq_zero.1 h2).resolve_left (by positivity)
  obtain ⟨i, hi⟩ : ∃ i, (y + (ε / 2) • z) i ≠ y i := by
    by_contra hcon
    exact hne (funext fun j => not_not.1 (not_exists.1 hcon j))
  have hline : HasDerivAt (fun s : ℝ => w ᵥ* A + s • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add (w ᵥ* A)
  have hD := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hyopt : (w ᵥ* A) ⬝ᵥ y = moreGoodsGDP A V (w ᵥ* A) := by
    rw [moreGoods_gdp_eq A V w hw y (fun j => (hy j).le) hFE, ← dotProduct_mulVec, hFE]
  have e1 := moreGoods_deriv_eq_of_optimal A V (w ᵥ* A) i _ hbdd hD y
    ⟨fun j => (hy j).le, hFE.le⟩ hyopt
  have e2 := moreGoods_deriv_eq_of_optimal A V (w ᵥ* A) i _ hbdd hD _ hfeas hopt
  exact hi (e2.symm.trans e1)

/-- Feenstra, fn 17, p. 84, an instance: one factor, two goods with unit input requirements,
endowment 2, both goods produced: the GDP function is not differentiable at `p = (1, 1)`. -/
theorem footnote_17_instance :
    ¬ DifferentiableAt ℝ (moreGoodsGDP (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) ![2])
      (![1] ᵥ* (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)) := by
  refine footnote_17 _ (fun k i => by fin_cases k; fin_cases i <;> simp) (by norm_num)
    (by norm_num) ![2] ![1] (fun k => by fin_cases k; simp) ![1, 1]
    (fun i => by fin_cases i <;> simp) ?_
  ext k
  fin_cases k
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Feenstra, p. 86: the Dixit–Norman FPE set for world outputs `D` of the integrated
equilibrium: the home endowments `A y` with `0 ≤ y ≤ D` (foreign then produces `D − y`). -/
def moreGoodsFPESet (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) : Set (Fin M → ℝ) :=
  {V | ∃ y, 0 ≤ y ∧ y ≤ D ∧ A *ᵥ y = V}

/-- Feenstra, (3.26), p. 86: world full employment in the integrated equilibrium,
`Σᵢ (a_iL, a_iK) Dᵢʷ = (Lʷ, Kʷ)`, i.e. `A Dʷ = Σᵢ Dᵢʷ aᵢ` with `aᵢ` the `i`-th column of `A`. -/
theorem equation_3_26 (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) :
    A *ᵥ D = ∑ i, D i • (fun k => A k i) := by
  funext k
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Feenstra, p. 86: `V` is in the FPE set iff both countries can fully employ their endowments
(`V`, `Vʷ − V`) with the integrated-equilibrium techniques while together producing `Dʷ`. -/
theorem moreGoods_fpeSet_iff (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) (V : Fin M → ℝ) :
    V ∈ moreGoodsFPESet A D ↔ ∃ y y' : Fin N → ℝ, 0 ≤ y ∧ 0 ≤ y' ∧ A *ᵥ y = V ∧
      A *ᵥ y' = A *ᵥ D - V ∧ y + y' = D := by
  constructor
  · rintro ⟨y, hy0, hyD, hV⟩
    refine ⟨y, D - y, hy0, sub_nonneg.2 hyD, hV, ?_, add_sub_cancel y D⟩
    rw [mulVec_sub, hV]
  · rintro ⟨y, y', hy0, hy'0, hV, _, hsum⟩
    refine ⟨y, hy0, ?_, hV⟩
    rw [← hsum]
    exact le_add_of_nonneg_right hy'0

/-- Feenstra, p. 86: for `Dʷ ≫ 0`, the FPE set is the zonotope `{Σᵢ λᵢ Dᵢʷ aᵢ : λ ∈ [0, 1]ᴺ}`:
`B` is a combination of the vectors `(a_iL, a_iK) Dᵢʷ` with weights in `[0, 1]`. -/
theorem moreGoods_fpeSet_zonotope (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ)
    (hD : ∀ i, 0 < D i) (V : Fin M → ℝ) :
    V ∈ moreGoodsFPESet A D ↔ ∃ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      V = ∑ i, (lam i * D i) • (fun k => A k i) := by
  constructor
  · rintro ⟨y, hy0, hyD, rfl⟩
    refine ⟨fun i => y i / D i, fun i => ⟨div_nonneg (hy0 i) (hD i).le,
      (div_le_one (hD i)).2 (hyD i)⟩, ?_⟩
    have hy : (fun i => y i / D i * D i) = y := funext fun i => div_mul_cancel₀ _ (hD i).ne'
    rw [show (∑ i, (y i / D i * D i) • fun k => A k i) = A *ᵥ (fun i => y i / D i * D i) from
      (equation_3_26 A _).symm, hy]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨fun i => lam i * D i, fun i => mul_nonneg (hlam i).1 (hD i).le,
      fun i => ?_, equation_3_26 A _⟩
    calc lam i * D i ≤ 1 * D i := mul_le_mul_of_nonneg_right (hlam i).2 (hD i).le
      _ = D i := one_mul _

/-- Feenstra, p. 86: from the foreign origin, `Vʷ − B` is the combination with weights `1 − λᵢ`. -/
theorem moreGoods_fpeSet_foreign (A : Matrix (Fin M) (Fin N) ℝ) (D lam : Fin N → ℝ) :
    A *ᵥ D - ∑ i, (lam i * D i) • (fun k => A k i) =
      ∑ i, ((1 - lam i) * D i) • (fun k => A k i) := by
  rw [equation_3_26, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  ring_nf

/-- Feenstra, Figure 3.8, p. 87: the points of the chain from the home origin, `Σ_{i < j} Dᵢʷ aᵢ`,
lie in the FPE set (for `Dʷ ≥ 0`). -/
theorem moreGoods_chain_mem (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) (hD : 0 ≤ D)
    (j : ℕ) :
    A *ᵥ (fun i => if (i : ℕ) < j then D i else 0) ∈ moreGoodsFPESet A D := by
  refine ⟨_, fun i => ?_, fun i => ?_, rfl⟩
  · split_ifs
    · exact hD i
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hD i

/-- Feenstra, Figure 3.8, p. 87: the points of the chain from the foreign origin,
`Vʷ − Σ_{i < j} Dᵢʷ aᵢ`, lie in the FPE set (for `Dʷ ≥ 0`). -/
theorem moreGoods_chain_foreign_mem (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ)
    (hD : 0 ≤ D) (j : ℕ) :
    A *ᵥ D - A *ᵥ (fun i => if (i : ℕ) < j then D i else 0) ∈ moreGoodsFPESet A D := by
  refine ⟨fun i => if (i : ℕ) < j then 0 else D i, fun i => ?_, fun i => ?_, ?_⟩
  · simp only [Pi.zero_apply]
    split_ifs
    · exact le_rfl
    · exact hD i
  · simp only
    split_ifs
    · exact hD i
    · exact le_rfl
  · rw [← mulVec_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    split_ifs <;> ring

/-- Feenstra, p. 86: factor price equalisation on the FPE set. At break-even prices `p = w A`
(`w ≥ 0`) each country's GDP is its factor income at the common factor prices `w`, and the two
GDPs add up to the value `p · Dʷ` of world output. -/
theorem moreGoods_fpe_gdp (A : Matrix (Fin M) (Fin N) ℝ) (D : Fin N → ℝ) (V : Fin M → ℝ)
    (hV : V ∈ moreGoodsFPESet A D) (w : Fin M → ℝ) (hw : 0 ≤ w) :
    moreGoodsGDP A V (w ᵥ* A) = w ⬝ᵥ V ∧
      moreGoodsGDP A (A *ᵥ D - V) (w ᵥ* A) = w ⬝ᵥ (A *ᵥ D - V) ∧
      moreGoodsGDP A V (w ᵥ* A) + moreGoodsGDP A (A *ᵥ D - V) (w ᵥ* A) = (w ᵥ* A) ⬝ᵥ D := by
  obtain ⟨y, y', hy0, hy'0, hyV, hy'V, _⟩ := (moreGoods_fpeSet_iff A D V).1 hV
  have h1 := moreGoods_gdp_eq A V w hw y hy0 hyV
  have h2 := moreGoods_gdp_eq A (A *ᵥ D - V) w hw y' hy'0 hy'V
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, ← dotProduct_add, add_sub_cancel, dotProduct_mulVec]

/-- Feenstra, p. 86: inside the FPE set production is indeterminate. If `0 < y < Dʷ` produces
`B = A y` and there are more goods than factors, a whole segment `y + t z` (`z ≠ 0`) of other
home outputs also produces `B` with foreign output `Dʷ − y − t z` positive. -/
theorem moreGoods_fpeSet_indeterminate (A : Matrix (Fin M) (Fin N) ℝ) (hMN : M < N)
    (D y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (hyD : ∀ i, y i < D i) :
    ∃ z : Fin N → ℝ, z ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), A *ᵥ (y + t • z) = A *ᵥ y ∧
      ∀ i, 0 < (y + t • z) i ∧ (y + t • z) i < D i := by
  obtain ⟨z, hz0, hz⟩ := moreGoods_exists_ker A hMN
  refine ⟨z, hz0, ?_⟩
  have hc : ∀ i, ContinuousAt (fun t : ℝ => (y + t • z) i) 0 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hpos : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (y + t • z) i ∧ (y + t • z) i < D i := fun i =>
    (continuousAt_const.eventually_lt (hc i) (by simpa using hy i)).and
      ((hc i).eventually_lt continuousAt_const (by simpa using hyD i))
  refine (eventually_all.2 hpos).mono fun t ht => ⟨?_, ht⟩
  rw [mulVec_add, mulVec_smul, hz, smul_zero, add_zero]

/-- Feenstra, (3.27), p. 86: with as many goods as factors and `A` nonsingular, the coefficients
`B = A⁻¹` of the regression (3.10) satisfy `A B = I_M`. -/
theorem equation_3_27 (A : Matrix (Fin M) (Fin M) ℝ) (hA : IsUnit A.det) : A * A⁻¹ = 1 :=
  mul_nonsing_inv A hA

/-- Production is determinate (Feenstra, p. 86): in every region `c` the output vector `Y_c` is
the only nonnegative output vector that fully employs that region's endowments `A Y_c`. -/
def moreGoodsDeterminate (A : Matrix (Fin M) (Fin N) ℝ) {C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ) :
    Prop :=
  ∀ c y, 0 ≤ y → A *ᵥ y = A *ᵥ (fun i => Y i c) → y = fun i => Y i c

/-- Feenstra, pp. 86–87 (the Bernstein–Weinstein identity, general regressors): if full employment
`A Y = V` holds exactly in every region and the regressors `X` contain the endowments (`V = E X`),
the OLS coefficients `B = Y Xᵀ (X Xᵀ)⁻¹` of outputs on `X` satisfy `A B = E`, whatever `N`. -/
theorem bernsteinWeinstein_identity_regressors {C K : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin C) ℝ) (X : Matrix (Fin K) (Fin C) ℝ) (E : Matrix (Fin M) (Fin K) ℝ)
    (hFE : A * Y = E * X) (hX : IsUnit (X * X.transpose).det) :
    A * (Y * X.transpose * (X * X.transpose)⁻¹) = E := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFE, Matrix.mul_assoc E, Matrix.mul_assoc E,
    mul_nonsing_inv _ hX, Matrix.mul_one]

/-- Feenstra, (3.27), pp. 86–87 (the Bernstein–Weinstein identity): if full employment `A Yᶜ = Vᶜ`
holds exactly in every region `c`, the OLS coefficients `B = Y Vᵀ (V Vᵀ)⁻¹` of the regression
(3.10) of outputs on endowments satisfy `A B = I_M` automatically, for any number `N` of goods and
whether or not production is determinate. -/
theorem bernsteinWeinstein_identity {C : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin C) ℝ) (V : Matrix (Fin M) (Fin C) ℝ) (hFE : A * Y = V)
    (hV : IsUnit (V * V.transpose).det) :
    A * (Y * V.transpose * (V * V.transpose)⁻¹) = 1 :=
  bernsteinWeinstein_identity_regressors A Y V 1 (by rw [hFE, Matrix.one_mul]) hV

/-- The regressor matrix of (3.10) with an intercept: a row of ones above the endowments. -/
def bernsteinWeinsteinRegressors {C : ℕ} (V : Matrix (Fin M) (Fin C) ℝ) :
    Matrix (Fin (M + 1)) (Fin C) ℝ :=
  Matrix.of fun r c => Fin.cases 1 (fun k => V k c) r

/-- Feenstra, pp. 86–87 (the Bernstein–Weinstein identity with an intercept): with exact full
employment, the OLS regression of outputs on a constant and the endowments has `A · intercept = 0`
and `A · slopes = I_M`. -/
theorem bernsteinWeinstein_identity_intercept {C : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin C) ℝ) (V : Matrix (Fin M) (Fin C) ℝ) (hFE : A * Y = V)
    (hX : IsUnit
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose).det) :
    let B := Y * (bernsteinWeinsteinRegressors V).transpose *
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose)⁻¹
    (∀ k, (A * B) k 0 = 0) ∧ ∀ k l, (A * B) k l.succ = (1 : Matrix (Fin M) (Fin M) ℝ) k l := by
  intro B
  let E : Matrix (Fin M) (Fin (M + 1)) ℝ := Matrix.of fun k r => if r = k.succ then 1 else 0
  have hVE : V = E * bernsteinWeinsteinRegressors V := by
    ext k c
    simp only [E, bernsteinWeinsteinRegressors, Matrix.mul_apply, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.cases_succ]
  have h := bernsteinWeinstein_identity_regressors A Y _ E (by rw [hFE, ← hVE]) hX
  refine ⟨fun k => ?_, fun k l => ?_⟩
  · change (A * (Y * (bernsteinWeinsteinRegressors V).transpose *
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose)⁻¹)) k 0 = 0
    rw [h]
    simp [E, (Fin.succ_ne_zero k).symm]
  · change (A * (Y * (bernsteinWeinsteinRegressors V).transpose *
      (bernsteinWeinsteinRegressors V * (bernsteinWeinsteinRegressors V).transpose)⁻¹)) k l.succ =
      _
    rw [h]
    simp [E, Matrix.one_apply, eq_comm]

/-- Feenstra, pp. 86–87 (correction): with more goods than factors and exact full employment in
every region, the test (3.27) always passes, `A B = I_M`, while production is indeterminate as soon
as one region produces every good. -/
theorem bernsteinWeinstein_test_uninformative {C : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (hMN : M < N) (Y : Matrix (Fin N) (Fin C) ℝ) (V : Matrix (Fin M) (Fin C) ℝ)
    (hFE : A * Y = V) (hV : IsUnit (V * V.transpose).det) (c : Fin C) (hc : ∀ i, 0 < Y i c) :
    A * (Y * V.transpose * (V * V.transpose)⁻¹) = 1 ∧ ¬ moreGoodsDeterminate A Y := by
  refine ⟨bernsteinWeinstein_identity A Y V hFE hV, fun hdet => ?_⟩
  obtain ⟨z, hz0, hev⟩ := moreGoods_outputs_indeterminate A hMN (A *ᵥ fun i => Y i c)
    (fun i => Y i c) hc rfl
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hA, hpos⟩ := hball ht
  have heq := hdet c _ (fun i => (hpos i).le) hA
  apply hz0
  have h2 : (ε / 2) • z = 0 := by
    have := congrArg (fun u => u - fun i => Y i c) heq
    simpa using this
  exact (smul_eq_zero.1 h2).resolve_left (by positivity)

/-- Feenstra, p. 86, as printed: a failure of the restrictions (3.27) is read as evidence of
indeterminate production, i.e. the test presumes that `A B = I_M` reveals determinacy. False:
two factors, three goods, two regions with exact full employment pass the test while production
is indeterminate. -/
theorem bernsteinWeinstein_test_printed_false :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ),
      IsUnit ((A * Y) * (A * Y).transpose).det →
      A * (Y * (A * Y).transpose * ((A * Y) * (A * Y).transpose)⁻¹) = 1 →
      moreGoodsDeterminate A Y := by
  intro h
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 1; 1, 2, 3]
  let Y : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, 2; 1, 3]
  have hV : IsUnit ((A * Y) * (A * Y).transpose).det := by
    rw [isUnit_iff_ne_zero]
    simp only [A, Y, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hu := bernsteinWeinstein_test_uninformative A (by norm_num) Y (A * Y) rfl hV 0
    (fun i => by fin_cases i <;> simp [Y])
  exact hu.2 (h A Y hV hu.1)

end Feenstra.ManyGoodsFactors
