/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.Basic

/-!
# Unit-cost functions and the equilibrium conditions (Feenstra, Ch. 1, pp. 8–9 and 11)

In the 2 × 2 model `M` (`MWG.GeneralEquilibriumExamples.TwoByTwo` with its standing assumptions
`M.IsModel`), with wage `w > 0` and rental `r > 0`:

* (1.5), p. 8: `equation_1_5` (the unit cost is the minimum `min {wL + rK : f(L, K) ≥ 1}`, attained
  at `(a_iL, a_iK)`), and constant returns: `twoSector_cost_eq_mul_unitCost` (the cost of `q` units
  is `q cᵢ`), `twoSector_averageCost_eq_unitCost`, `twoSector_marginalCost_eq_unitCost`.
* p. 8: the unit cost is nondecreasing (`twoSector_unitCost_mono`), concave
  (`twoSector_unitCost_concaveOn`) and homogeneous of degree one (`twoSector_unitCost_hom`).
* (1.6), p. 8 (Shephard's lemma): `equation_1_6_labour` (`∂cᵢ/∂w = a_iL`) and
  `equation_1_6_capital` (`∂cᵢ/∂r = a_iK`), from MWG's `unitCost_hasDerivAt`; and the book's
  envelope argument, `equation_1_6_envelope` (the bracket in (1.6) vanishes), with the instance
  `equation_1_6_envelope_instance`.
* (1.7)–(1.8), p. 9: `equations_1_7_1_8` (with positive outputs, an allocation `Lᵢ = yᵢ a_iL`,
  `Kᵢ = yᵢ a_iK` is a competitive equilibrium iff zero profit (1.7) and full employment (1.8)
  hold), with the Leontief instance `equations_1_7_1_8_instance`.
* Footnote 7, p. 11: `footnote_7` (the iso-cost curve `cᵢ(w, r) = pᵢ` has slope
  `dr/dw = -a_iL/a_iK`, and the gradient `(a_iL, a_iK)` is orthogonal to it), `footnote_7_inputs`
  (`= -Lᵢ/Kᵢ`), and the Leontief instance `footnote_7_instance`.
-/

namespace Feenstra.TwoSectorModels

open MWG.GeneralEquilibriumExamples MWG.ConsumerChoice Filter Topology

variable {M : TwoByTwo}

/-- `![w, r] = ![w/r, 1]` scaled by `r`: the unit cost is `cᵢ(w, r) = r gᵢ(w/r)` with
`gᵢ(ω) = cᵢ(ω, 1)`. -/
theorem twoSector_unitCost_eq_g (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : twoSectorUnitCost M i w r = r * M.g i (w / r) := by
  have := TwoByTwo.c_eq_g hM i (twoSector_factorPrices_pos hw hr)
  simpa [twoSectorUnitCost] using this

/-- The unit input vector depends only on `w/r`. -/
theorem twoSector_a_eq_rel (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    M.a i ![w, r] = M.a i ![w / r, 1] := by
  have := TwoByTwo.a_eq_rel hM i (twoSector_factorPrices_pos hw hr)
  simpa using this

/-- Cost minimisation: `cᵢ(w, r) ≤ w a_iL(w', r') + r a_iK(w', r')` for all positive prices. -/
theorem twoSector_unitCost_le (hM : M.IsModel) (i : Fin 2) {w r w' r' : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hw' : 0 < w') (hr' : 0 < r') :
    twoSectorUnitCost M i w r ≤
      w * twoSectorLabourReq M i w' r' + r * twoSectorCapitalReq M i w' r' := by
  have := TwoByTwo.c_le hM i (twoSector_factorPrices_pos hw' hr') (twoSector_factorPrices_pos hw hr)
  rw [TwoByTwo.dot_two] at this
  simpa [twoSectorUnitCost, twoSectorLabourReq, twoSectorCapitalReq] using this

/-- Feenstra, unit-cost function (1.5), p. 8: in the 2 × 2 model the unit cost `cᵢ(w, r)` is the
minimum of `wLᵢ + rKᵢ` over `Lᵢ, Kᵢ ≥ 0` with `fᵢ(Lᵢ, Kᵢ) ≥ 1`, attained at `(a_iL, a_iK)`. -/
theorem equation_1_5 (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    twoSectorMinUnitCost (M.f i) w r = twoSectorUnitCost M i w r ∧
      M.f i (M.a i ![w, r]) = 1 := by
  have hpos := twoSector_factorPrices_pos hw hr
  have ham := hM.a_mem i ![w, r] hpos
  refine ⟨?_, ham.2⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨M.a i ![w, r], ⟨ham.1, ham.2.ge⟩, ?_⟩, ?_⟩
  · rw [twoSectorUnitCost_eq]; rfl
  · rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
    have := hM.a_min i ![w, r] hpos v hv0 hv1
    simp only [TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [twoSectorUnitCost_eq]
    simpa [twoSectorLabourReq, twoSectorCapitalReq] using this

/-- Feenstra, p. 8: the minimum cost of producing `q` units of good `i`. -/
noncomputable def twoSectorCost (f : (Fin 2 → ℝ) → ℝ) (w r q : ℝ) : ℝ :=
  sInf ((fun v : Fin 2 → ℝ => w * v 0 + r * v 1) '' {v | (∀ l, 0 ≤ v l) ∧ q ≤ f v})

/-- Feenstra, p. 8 (constant returns): the minimum cost of `q > 0` units is `q cᵢ(w, r)`. -/
theorem twoSector_cost_eq_mul_unitCost (hM : M.IsModel) (i : Fin 2) {w r q : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hq : 0 < q) :
    twoSectorCost (M.f i) w r q = q * twoSectorUnitCost M i w r := by
  have hpos := twoSector_factorPrices_pos hw hr
  have ham := hM.a_mem i ![w, r] hpos
  apply IsLeast.csInf_eq
  refine ⟨⟨q • M.a i ![w, r], ⟨fun l => ?_, ?_⟩, ?_⟩, ?_⟩
  · simpa using mul_nonneg hq.le (ham.1 l)
  · rw [hM.hom i _ ham.1 q hq.le, ham.2, mul_one]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [twoSectorUnitCost_eq]
    simp only [twoSectorLabourReq, twoSectorCapitalReq]
    ring
  · rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
    have hv' : q⁻¹ • v ∈ nonnegOrthant 2 := fun l => by
      simpa using mul_nonneg (inv_nonneg.2 hq.le) (hv0 l)
    have hf : 1 ≤ M.f i (q⁻¹ • v) := by
      rw [hM.hom i v hv0 _ (inv_nonneg.2 hq.le), le_inv_mul_iff₀ hq, mul_one]
      exact hv1
    have := hM.a_min i ![w, r] hpos _ hv' hf
    simp only [TwoByTwo.dot_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul] at this
    rw [twoSectorUnitCost_eq]
    simp only [twoSectorLabourReq, twoSectorCapitalReq]
    have h2 := mul_le_mul_of_nonneg_left this hq.le
    have e : q * (w * (q⁻¹ * v 0) + r * (q⁻¹ * v 1)) = w * v 0 + r * v 1 := by
      field_simp
    linarith

/-- Feenstra, p. 8: under constant returns the average cost equals the unit cost. -/
theorem twoSector_averageCost_eq_unitCost (hM : M.IsModel) (i : Fin 2) {w r q : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hq : 0 < q) :
    twoSectorCost (M.f i) w r q / q = twoSectorUnitCost M i w r := by
  rw [twoSector_cost_eq_mul_unitCost hM i hw hr hq]
  field_simp

/-- Feenstra, p. 8: under constant returns the marginal cost equals the unit cost. -/
theorem twoSector_marginalCost_eq_unitCost (hM : M.IsModel) (i : Fin 2) {w r q : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hq : 0 < q) :
    HasDerivAt (fun q' => twoSectorCost (M.f i) w r q') (twoSectorUnitCost M i w r) q := by
  have h := (hasDerivAt_id q).mul_const (twoSectorUnitCost M i w r)
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with q' hq'
  exact twoSector_cost_eq_mul_unitCost hM i hw hr hq'

/-- Feenstra, p. 8: the unit cost is nondecreasing in `(w, r)`. -/
theorem twoSector_unitCost_mono (hM : M.IsModel) (i : Fin 2) {w r w' r' : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hww : w ≤ w') (hrr : r ≤ r') :
    twoSectorUnitCost M i w r ≤ twoSectorUnitCost M i w' r' := by
  have hw' := lt_of_lt_of_le hw hww
  have hr' := lt_of_lt_of_le hr hrr
  have h := twoSector_unitCost_le hM i hw hr hw' hr'
  have hL := hM.a_pos i ![w', r'] 0 (twoSector_factorPrices_pos hw' hr')
  have hK := hM.a_pos i ![w', r'] 1 (twoSector_factorPrices_pos hw' hr')
  rw [twoSectorUnitCost_eq M i w' r']
  simp only [twoSectorLabourReq, twoSectorCapitalReq] at h ⊢
  nlinarith

/-- Feenstra, p. 8: the unit cost is concave in `(w, r)` on the positive quadrant. -/
theorem twoSector_unitCost_concaveOn (hM : M.IsModel) (i : Fin 2) :
    ConcaveOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) (fun x : ℝ × ℝ => twoSectorUnitCost M i x.1 x.2) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  rintro ⟨w, r⟩ ⟨hw, hr⟩ ⟨w', r'⟩ ⟨hw', hr'⟩ a b ha hb hab
  simp only [Set.mem_Ioi] at hw hr hw' hr'
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hm1 : 0 < a * w + b * w' := by
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp only [zero_add] at hab; subst hab; simp [hw']
    · positivity
  have hm2 : 0 < a * r + b * r' := by
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp only [zero_add] at hab; subst hab; simp [hr']
    · positivity
  have h1 := twoSector_unitCost_le hM i hw hr hm1 hm2
  have h2 := twoSector_unitCost_le hM i hw' hr' hm1 hm2
  rw [twoSectorUnitCost_eq M i (a * w + b * w') (a * r + b * r')]
  have e1 := mul_le_mul_of_nonneg_left h1 ha
  have e2 := mul_le_mul_of_nonneg_left h2 hb
  linarith

/-- Feenstra, p. 8: the unit cost is homogeneous of degree one, `cᵢ(tw, tr) = t cᵢ(w, r)`. -/
theorem twoSector_unitCost_hom (hM : M.IsModel) (i : Fin 2) {w r t : ℝ} (hw : 0 < w) (hr : 0 < r)
    (ht : 0 < t) : twoSectorUnitCost M i (t * w) (t * r) = t * twoSectorUnitCost M i w r := by
  have h := TwoByTwo.c_smul hM i (twoSector_factorPrices_pos hw hr) ht
  have e : t • ![w, r] = ![t * w, t * r] := by
    funext l; fin_cases l <;> simp
  rw [e] at h
  exact h

/-- Feenstra, (1.6), p. 8 (Shephard's lemma): `∂cᵢ/∂w = a_iL`. -/
theorem equation_1_6_labour (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    HasDerivAt (fun w' => twoSectorUnitCost M i w' r) (twoSectorLabourReq M i w r) w := by
  have hg := TwoByTwo.unitCost_hasDerivAt hM i (div_pos hw hr)
  have hlin : HasDerivAt (fun w' => w' / r) (1 / r) w := (hasDerivAt_id w).div_const r
  have hcomp := (hg.comp w hlin).const_mul r
  have heq : (fun w' => twoSectorUnitCost M i w' r) =ᶠ[𝓝 w] fun w' => r * M.g i (w' / r) := by
    filter_upwards [Ioi_mem_nhds hw] with w' hw'
    exact twoSector_unitCost_eq_g hM i hw' hr
  rw [twoSectorLabourReq, twoSector_a_eq_rel hM i hw hr]
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp

/-- Feenstra, (1.6), p. 8 (Shephard's lemma): `∂cᵢ/∂r = a_iK`. -/
theorem equation_1_6_capital (hM : M.IsModel) (i : Fin 2) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    HasDerivAt (fun r' => twoSectorUnitCost M i w r') (twoSectorCapitalReq M i w r) r := by
  have hg := TwoByTwo.unitCost_hasDerivAt hM i (div_pos hw hr)
  have hlin : HasDerivAt (fun r' => w / r') ((0 * r - w * 1) / r ^ 2) r :=
    (hasDerivAt_const r w).div (hasDerivAt_id r) hr.ne'
  have hprod := (hasDerivAt_id r).mul (hg.comp r hlin)
  have heq : (fun r' => twoSectorUnitCost M i w r') =ᶠ[𝓝 r] fun r' => id r' * M.g i (w / r') := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    exact twoSector_unitCost_eq_g hM i hw hr'
  rw [twoSectorCapitalReq, twoSector_a_eq_rel hM i hw hr]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Function.comp_apply, id]
  rw [TwoByTwo.g_eq]
  field_simp
  ring

/-- Feenstra, (1.6), p. 8, the book's envelope argument: if the input requirements `a_L(w)`,
`a_K(w)` stay on the isoquant `f(a_L, a_K) = 1` as the wage varies, and the profit-maximisation
conditions `p f_L = w`, `p f_K = r` hold, then the bracket `w ∂a_L/∂w + r ∂a_K/∂w` in (1.6)
vanishes, so the cost `w a_L(w) + r a_K(w)` has derivative `a_L`. -/
theorem equation_1_6_envelope {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {aL aK : ℝ → ℝ}
    {aL' aK' w r p : ℝ} (haL : HasDerivAt aL aL' w) (haK : HasDerivAt aK aK' w)
    (hf : HasFDerivAt f f' (aL w, aK w)) (hiso : ∀ᶠ w' in 𝓝 w, f (aL w', aK w') = 1)
    (hpL : p * f' (1, 0) = w) (hpK : p * f' (0, 1) = r) :
    w * aL' + r * aK' = 0 ∧
      HasDerivAt (fun w' => w' * aL w' + r * aK w') (aL w) w := by
  have hcomp : HasDerivAt (fun w' => f (aL w', aK w')) (f' (aL', aK')) w :=
    hf.comp_hasDerivAt w (haL.prodMk haK)
  have hconst : HasDerivAt (fun w' => f (aL w', aK w')) 0 w :=
    (hasDerivAt_const w (1 : ℝ)).congr_of_eventuallyEq hiso
  have h0 : f' (aL', aK') = 0 := hcomp.unique hconst
  have hdec : f' (aL', aK') = aL' * f' (1, 0) + aK' * f' (0, 1) := by
    have e : ((aL', aK') : ℝ × ℝ) = aL' • ((1 : ℝ), (0 : ℝ)) + aK' • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hbr : w * aL' + r * aK' = 0 := by
    rw [← hpL, ← hpK]
    have : p * f' (aL', aK') = 0 := by rw [h0, mul_zero]
    rw [hdec] at this
    linarith
  refine ⟨hbr, ?_⟩
  have h := ((hasDerivAt_id w).mul haL).add (haK.const_mul r)
  refine h.congr_deriv ?_
  simp only [id]
  linarith

/-- Non-vacuity of `equation_1_6_envelope`: `f(L, K) = L + K` with `a_L = a_K = 1/2` (constant),
`w = r = p = 1`. -/
theorem equation_1_6_envelope_instance :
    HasFDerivAt (fun x : ℝ × ℝ => x.1 + x.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∧
      (∀ w' : ℝ, (fun _ : ℝ => (1 / 2 : ℝ)) w' + (fun _ : ℝ => (1 / 2 : ℝ)) w' = 1) ∧
      (1 : ℝ) * (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 1 ∧
      (1 : ℝ) * (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 := by
  refine ⟨hasFDerivAt_fst.add hasFDerivAt_snd, fun _ => by norm_num, by simp, by simp⟩

/-- Feenstra, (1.7)–(1.8), p. 9: with factor prices `w, r > 0` and outputs `y₁, y₂ > 0`, the
allocation `(Lᵢ, Kᵢ) = yᵢ (a_iL, a_iK)` is a competitive equilibrium of the factor markets (MWG's
`IsFactorEqm`, at output prices `p` and endowments `(L, K)`) if and only if the zero-profit
conditions (1.7) and the full-employment conditions (1.8) hold. -/
theorem equations_1_7_1_8 (hM : M.IsModel) {p y : Fin 2 → ℝ} {w r L K : ℝ} (hw : 0 < w)
    (hr : 0 < r) (hy : ∀ i, 0 < y i) :
    IsFactorEqm M.f p ![L, K] ![w, r] (fun j => y j • M.a j ![w, r]) ↔
      twoSectorZeroProfit M p w r ∧ twoSectorFullEmployment M w r y L K := by
  rw [TwoByTwo.interior_eqm_iff hM (twoSector_factorPrices_pos hw hr) hy]
  have hfe : (∑ j, y j • M.a j ![w, r] = ![L, K]) ↔ twoSectorFullEmployment M w r y L K := by
    rw [twoSectorFullEmployment, twoSectorLabourReq, twoSectorLabourReq, twoSectorCapitalReq,
      twoSectorCapitalReq]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      funext l
      fin_cases l
      · simp [Fin.sum_univ_two]
        linarith
      · simp [Fin.sum_univ_two]
        linarith
  rw [hfe]
  rfl

/-- Non-vacuity of (1.7)–(1.8) (MWG's Leontief model, `a₁ = (2, 1)`, `a₂ = (1, 2)`): at
`p = (3, 3)`, `(w, r) = (1, 1)`, `y = (1, 1)` and `(L, K) = (3, 3)` both hold. -/
theorem equations_1_7_1_8_instance :
    twoSectorZeroProfit leontiefModel ![3, 3] 1 1 ∧
      twoSectorFullEmployment leontiefModel 1 1 ![1, 1] 3 3 := by
  have h := leontief_instances.2.2.1
  have e : (fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) =
      fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1] := rfl
  rw [e] at h
  exact (equations_1_7_1_8 leontiefModel_isModel (L := 3) (K := 3) one_pos one_pos
    (fun j => by fin_cases j <;> norm_num)).1 h

/-- Feenstra, footnote 7, p. 11: along an iso-cost curve `cᵢ(w, ρ(w)) = pᵢ` (with `ρ`
differentiable), the slope is `dr/dw = -a_iL/a_iK`; equivalently the gradient `(a_iL, a_iK)` of
`cᵢ` is orthogonal to the tangent `(1, dr/dw)`. -/
theorem footnote_7 (hM : M.IsModel) (i : Fin 2) {ρ : ℝ → ℝ} {ρ' w p : ℝ} (hw : 0 < w)
    (hρ : 0 < ρ w) (hρd : HasDerivAt ρ ρ' w)
    (hiso : ∀ᶠ w' in 𝓝 w, twoSectorUnitCost M i w' (ρ w') = p) :
    twoSectorLabourReq M i w (ρ w) * 1 + twoSectorCapitalReq M i w (ρ w) * ρ' = 0 ∧
      ρ' = -(twoSectorLabourReq M i w (ρ w) / twoSectorCapitalReq M i w (ρ w)) := by
  have hω : 0 < w / ρ w := div_pos hw hρ
  have hg := TwoByTwo.unitCost_hasDerivAt hM i hω
  have hq : HasDerivAt (fun w' => w' / ρ w') ((1 * ρ w - w * ρ') / ρ w ^ 2) w :=
    (hasDerivAt_id w).div hρd hρ.ne'
  have hprod := hρd.mul (hg.comp w hq)
  have hpos : ∀ᶠ w' in 𝓝 w, 0 < w' ∧ 0 < ρ w' := by
    filter_upwards [Ioi_mem_nhds hw, hρd.continuousAt.eventually (Ioi_mem_nhds hρ)] with w' h1 h2
    exact ⟨h1, h2⟩
  have heq : (fun w' => twoSectorUnitCost M i w' (ρ w')) =ᶠ[𝓝 w]
      fun w' => ρ w' * (M.g i ∘ fun w' => w' / ρ w') w' := by
    filter_upwards [hpos] with w' h
    exact twoSector_unitCost_eq_g hM i h.1 h.2
  have h1 := hprod.congr_of_eventuallyEq heq
  have h2 : HasDerivAt (fun w' => twoSectorUnitCost M i w' (ρ w')) 0 w :=
    (hasDerivAt_const w p).congr_of_eventuallyEq hiso
  have h3 := h1.unique h2
  have hK : 0 < twoSectorCapitalReq M i w (ρ w) :=
    hM.a_pos i _ 1 (twoSector_factorPrices_pos hw hρ)
  have key : twoSectorLabourReq M i w (ρ w) * 1 + twoSectorCapitalReq M i w (ρ w) * ρ' = 0 := by
    rw [twoSectorLabourReq, twoSectorCapitalReq, twoSector_a_eq_rel hM i hw hρ]
    simp only [Function.comp_apply] at h3
    rw [TwoByTwo.g_eq] at h3
    field_simp at h3
    have h4 : ρ w * (M.a i ![w / ρ w, 1] 0 * 1 + M.a i ![w / ρ w, 1] 1 * ρ') = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left hρ.ne'
  refine ⟨key, ?_⟩
  field_simp
  linarith

/-- Feenstra, footnote 7, p. 11: with factor use `Lᵢ = yᵢ a_iL`, `Kᵢ = yᵢ a_iK` (`yᵢ > 0`), the
iso-cost slope `-a_iL/a_iK` equals `-Lᵢ/Kᵢ`, and the gradient `(a_iL, a_iK)` has slope
`a_iK/a_iL = Kᵢ/Lᵢ`. -/
theorem footnote_7_inputs {aL aK y : ℝ} (hy : 0 < y) :
    -(aL / aK) = -((y * aL) / (y * aK)) ∧ aK / aL = (y * aK) / (y * aL) := by
  rw [mul_div_mul_left _ _ hy.ne', mul_div_mul_left _ _ hy.ne']
  exact ⟨rfl, rfl⟩

/-- Non-vacuity of `footnote_7` (Leontief good 1, `c₁(w, r) = 2w + r`): the iso-cost curve
`c₁ = 3` is `ρ(w) = 3 - 2w`, with slope `-2 = -a₁L/a₁K`. -/
theorem footnote_7_instance :
    (∀ w : ℝ, twoSectorUnitCost leontiefModel 0 w (3 - 2 * w) = 3) ∧
      HasDerivAt (fun w : ℝ => 3 - 2 * w) (-2) (1 / 2) ∧
      (-2 : ℝ) = -(twoSectorLabourReq leontiefModel 0 (1 / 2) 2 /
        twoSectorCapitalReq leontiefModel 0 (1 / 2) 2) := by
  refine ⟨fun w => ?_, ?_, ?_⟩
  · rw [twoSectorUnitCost_eq]
    simp only [twoSectorLabourReq, twoSectorCapitalReq, leontiefModel]
    norm_num
    ring
  · have := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 3
    simpa using this
  · simp only [twoSectorLabourReq, twoSectorCapitalReq, leontiefModel]
    norm_num

end Feenstra.TwoSectorModels
