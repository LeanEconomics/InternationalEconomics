/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.Rybczynski

/-!
# Factor price equalisation revisited: the FPE set (Feenstra, Chapter 1, pp. 22–23)

The integrated world equilibrium (Samuelson 1949, Dixit and Norman 1980): with factors mobile,
the world is one economy with endowment `V^w`, factor prices `w` and outputs equal to world
demands `Dᵢʷ`, so `V^w = A₁ + A₂` with `Aᵢ = aᵢ(w) Dᵢʷ`. In the model this is an interior factor
market equilibrium `IsFactorEqm M.f p V^w w (Dᵢ aᵢ(w))` of MWG's `TwoByTwo`. Home's endowment
`V` is measured from the origin `0`, foreign's `V^w − V` from `0* = V^w`.

* The FPE set is the parallelogram `0 A₁ 0* A₂` (`fpeSet`, its interior `fpeSetOpen`; vertices
  `fpeSet_vertices`, `0* = A₁ + A₂` in `fpeSet_world_endowment`).
* Linear algebra: `V` lies in the FPE set if and only if, at the integrated equilibrium's unit
  requirements, both countries' endowments are fully employed with nonnegative outputs
  (`fpeSet_iff`; positive outputs and the open set in `fpeSetOpen_iff`), and the two countries'
  outputs then add up to world demand (`fpeSet_outputs_add`).
* In the model (`factorPriceEqualization_revisited`): `V` lies in the open FPE set if and only if
  there are free-trade equilibria at the integrated equilibrium's product prices with both
  countries producing both goods; and in any such equilibria both countries have the integrated
  equilibrium's factor prices (FPE) and world outputs equal world demands
  (`factorPriceEqualization_fpeSet`). So outside the FPE set (point `B′` of Figure 1.11) at least
  one country must specialise.
* Instances in MWG's Leontief model (`factorPriceEqualization_revisited_instance`).

The demand side (that the integrated equilibrium's product prices still clear goods markets
with trade, given identical homothetic preferences) belongs to Chapter 2 and is not formalised
here.
-/

namespace Feenstra.TwoSectorModels

open MWG.ConsumerChoice MWG.CompetitiveMarkets MWG.GeneralEquilibriumExamples

/-- Feenstra, p. 23, Figure 1.11: the factor price equalisation set, the parallelogram
`0 A₁ 0* A₂` spanned by `A₁` and `A₂`: endowments `s₁ A₁ + s₂ A₂` with `0 ≤ sᵢ ≤ 1`. -/
def fpeSet (A₁ A₂ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {V | ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧ V = s₁ • A₁ + s₂ • A₂}

/-- The interior of the FPE parallelogram: `0 < sᵢ < 1`. -/
def fpeSetOpen (A₁ A₂ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {V | ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ 0 < s₂ ∧ s₂ < 1 ∧ V = s₁ • A₁ + s₂ • A₂}

/-- Feenstra, p. 23: the vertices `0`, `A₁`, `A₂` and `0* = A₁ + A₂` lie in the FPE set. -/
theorem fpeSet_vertices (A₁ A₂ : Fin 2 → ℝ) :
    0 ∈ fpeSet A₁ A₂ ∧ A₁ ∈ fpeSet A₁ A₂ ∧ A₂ ∈ fpeSet A₁ A₂ ∧ A₁ + A₂ ∈ fpeSet A₁ A₂ :=
  ⟨⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩,
    ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩,
    ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by simp⟩,
    ⟨1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by simp⟩⟩

/-- Feenstra, p. 23: in the integrated world equilibrium the world endowment (the foreign
origin `0*`) is `A₁ + A₂` with `Aᵢ = Dᵢʷ aᵢ`. -/
theorem fpeSet_world_endowment {a : Fin 2 → Fin 2 → ℝ} {D Vw : Fin 2 → ℝ}
    (hiwe : ∑ j, D j • a j = Vw) : Vw = D 0 • a 0 + D 1 • a 1 := by
  rw [← hiwe, Fin.sum_univ_two]

/-- A homogeneous 2 × 2 system with nonzero determinant has only the zero solution. -/
theorem fpeSet_det_eq_zero {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {u v : ℝ} (h0 : u * a 0 0 + v * a 1 0 = 0) (h1 : u * a 0 1 + v * a 1 1 = 0) :
    u = 0 ∧ v = 0 := by
  have hu : u * (a 0 0 * a 1 1 - a 1 0 * a 0 1) = 0 := by
    linear_combination a 1 1 * h0 - a 1 0 * h1
  have hv : v * (a 0 0 * a 1 1 - a 1 0 * a 0 1) = 0 := by
    linear_combination a 0 0 * h1 - a 0 1 * h0
  exact ⟨(mul_eq_zero.1 hu).resolve_right hdet, (mul_eq_zero.1 hv).resolve_right hdet⟩

/-- The coordinates of `∑ⱼ yⱼ aⱼ`. -/
theorem fpeSet_sum_apply (y : Fin 2 → ℝ) (a : Fin 2 → Fin 2 → ℝ) (l : Fin 2) :
    (∑ j, y j • a j) l = y 0 * a 0 l + y 1 * a 1 l := by
  simp [Fin.sum_univ_two]

/-- Feenstra, p. 23: if both countries' endowments are fully employed at the integrated
equilibrium's unit requirements, their outputs add up to world demand, `yᵢ + yᵢ* = Dᵢʷ`. -/
theorem fpeSet_outputs_add {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {D V y yf : Fin 2 → ℝ} (hy : ∑ j, y j • a j = V)
    (hyf : ∑ j, yf j • a j = D 0 • a 0 + D 1 • a 1 - V) : ∀ j, y j + yf j = D j := by
  have e : ∀ l, (y 0 + yf 0 - D 0) * a 0 l + (y 1 + yf 1 - D 1) * a 1 l = 0 := by
    intro l
    have h1 := congrFun hy l
    have h2 := congrFun hyf l
    rw [fpeSet_sum_apply] at h1 h2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    linear_combination h1 + h2
  obtain ⟨h0, h1⟩ := fpeSet_det_eq_zero hdet (e 0) (e 1)
  intro j
  fin_cases j
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

/-- Feenstra, p. 23 (Dixit–Norman), linear algebra: with world demands `D ≫ 0` and
`Aᵢ = Dᵢ aᵢ`, the home endowment `V` lies in the FPE parallelogram if and only if, at the unit
requirements `aᵢ`, both `V` and the foreign endowment `A₁ + A₂ − V` are fully employed with
nonnegative outputs. -/
theorem fpeSet_iff {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {D : Fin 2 → ℝ} (hD : ∀ j, 0 < D j) (V : Fin 2 → ℝ) :
    V ∈ fpeSet (D 0 • a 0) (D 1 • a 1) ↔ ∃ y yf : Fin 2 → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j, 0 ≤ yf j) ∧
      ∑ j, y j • a j = V ∧ ∑ j, yf j • a j = D 0 • a 0 + D 1 • a 1 - V := by
  constructor
  · rintro ⟨s₁, s₂, h1, h1', h2, h2', rfl⟩
    refine ⟨![s₁ * D 0, s₂ * D 1], ![(1 - s₁) * D 0, (1 - s₂) * D 1], fun j => ?_, fun j => ?_,
      ?_, ?_⟩
    · fin_cases j
      · exact mul_nonneg h1 (hD 0).le
      · exact mul_nonneg h2 (hD 1).le
    · fin_cases j
      · exact mul_nonneg (by linarith) (hD 0).le
      · exact mul_nonneg (by linarith) (hD 1).le
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨y, yf, hy, hyf, hsy, hsyf⟩
    have hadd := fpeSet_outputs_add hdet hsy hsyf
    refine ⟨y 0 / D 0, y 1 / D 1, div_nonneg (hy 0) (hD 0).le, ?_, div_nonneg (hy 1) (hD 1).le,
      ?_, ?_⟩
    · rw [div_le_one (hD 0)]; linarith [hadd 0, hyf 0]
    · rw [div_le_one (hD 1)]; linarith [hadd 1, hyf 1]
    · rw [← hsy]
      funext l
      rw [fpeSet_sum_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hD 0).ne'
      have := (hD 1).ne'
      field_simp

/-- Feenstra, p. 23, the open FPE set: `V` lies strictly inside the parallelogram if and only if
both countries' endowments are fully employed with positive outputs of both goods at the
integrated equilibrium's unit requirements. -/
theorem fpeSetOpen_iff {a : Fin 2 → Fin 2 → ℝ} (hdet : a 0 0 * a 1 1 - a 1 0 * a 0 1 ≠ 0)
    {D : Fin 2 → ℝ} (hD : ∀ j, 0 < D j) (V : Fin 2 → ℝ) :
    V ∈ fpeSetOpen (D 0 • a 0) (D 1 • a 1) ↔ ∃ y yf : Fin 2 → ℝ, (∀ j, 0 < y j) ∧
      (∀ j, 0 < yf j) ∧ ∑ j, y j • a j = V ∧ ∑ j, yf j • a j = D 0 • a 0 + D 1 • a 1 - V := by
  constructor
  · rintro ⟨s₁, s₂, h1, h1', h2, h2', rfl⟩
    refine ⟨![s₁ * D 0, s₂ * D 1], ![(1 - s₁) * D 0, (1 - s₂) * D 1], fun j => ?_, fun j => ?_,
      ?_, ?_⟩
    · fin_cases j
      · exact mul_pos h1 (hD 0)
      · exact mul_pos h2 (hD 1)
    · fin_cases j
      · exact mul_pos (by linarith) (hD 0)
      · exact mul_pos (by linarith) (hD 1)
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · funext l
      rw [fpeSet_sum_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨y, yf, hy, hyf, hsy, hsyf⟩
    have hadd := fpeSet_outputs_add hdet hsy hsyf
    refine ⟨y 0 / D 0, y 1 / D 1, div_pos (hy 0) (hD 0), ?_, div_pos (hy 1) (hD 1), ?_, ?_⟩
    · rw [div_lt_one (hD 0)]; linarith [hadd 0, hyf 0]
    · rw [div_lt_one (hD 1)]; linarith [hadd 1, hyf 1]
    · rw [← hsy]
      funext l
      rw [fpeSet_sum_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hD 0).ne'
      have := (hD 1).ne'
      field_simp

/-- Feenstra, factor price equalisation revisited, pp. 22–23: let `(p, w)` with outputs `D ≫ 0`
be an integrated world equilibrium with world endowment `V^w`. Home's endowment `V` lies in
the open FPE set `0 A₁ 0* A₂` (with `Aᵢ = Dᵢ aᵢ(w)`) if and only if, at the product prices `p`,
there are equilibria of home (endowment `V`) and foreign (endowment `V^w − V`) in which both
countries produce both goods. -/
theorem factorPriceEqualization_revisited {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {p Vw w D : Fin 2 → ℝ} (hw : StrictlyPositive w)
    (hD : ∀ j, 0 < D j) (hiwe : IsFactorEqm M.f p Vw w (fun j => D j • M.a j w))
    (V : Fin 2 → ℝ) :
    V ∈ fpeSetOpen (D 0 • M.a 0 w) (D 1 • M.a 1 w) ↔
      ∃ wh wf yh yf : Fin 2 → ℝ, StrictlyPositive wh ∧ StrictlyPositive wf ∧
        (∀ j, 0 < yh j) ∧ (∀ j, 0 < yf j) ∧
        IsFactorEqm M.f p V wh (fun j => yh j • M.a j wh) ∧
        IsFactorEqm M.f p (Vw - V) wf (fun j => yf j • M.a j wf) := by
  obtain ⟨hpc, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hD).1 hiwe
  have hVw := fpeSet_world_endowment hsum
  have hdet := (hFI.det_pos hM hw).ne'
  rw [fpeSetOpen_iff (a := fun j => M.a j w) hdet hD]
  constructor
  · rintro ⟨y, yf, hy, hyf, hsy, hsyf⟩
    refine ⟨w, w, y, yf, hw, hw, hy, hyf, (TwoByTwo.interior_eqm_iff hM hw hy).2 ⟨hpc, hsy⟩,
      (TwoByTwo.interior_eqm_iff hM hw hyf).2 ⟨hpc, by rw [hVw]; exact hsyf⟩⟩
  · rintro ⟨wh, wf, yh, yf, hwh, hwf, hyh, hyf, hh, hf⟩
    obtain ⟨hpch, hsumh⟩ := (TwoByTwo.interior_eqm_iff hM hwh hyh).1 hh
    obtain ⟨hpcf, hsumf⟩ := (TwoByTwo.interior_eqm_iff hM hwf hyf).1 hf
    have e1 : wh = w := TwoByTwo.factor_price_equalization hM hFI hwh hw
      (fun j => (hpch j).symm) (fun j => (hpc j).symm)
    have e2 : wf = w := TwoByTwo.factor_price_equalization hM hFI hwf hw
      (fun j => (hpcf j).symm) (fun j => (hpc j).symm)
    subst e1 e2
    exact ⟨yh, yf, hyh, hyf, hsumh, by rw [← hVw]; exact hsumf⟩

/-- Feenstra, p. 23: in any equilibria at the integrated equilibrium's product prices in which
both countries produce both goods, factor prices are equalised at the integrated equilibrium's
`w`, and the two countries' outputs add up to world demand, `yᵢ + yᵢ* = Dᵢʷ`. -/
theorem factorPriceEqualization_fpeSet {M : TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {p Vw w D V wh wf yh yf : Fin 2 → ℝ} (hw : StrictlyPositive w)
    (hD : ∀ j, 0 < D j) (hiwe : IsFactorEqm M.f p Vw w (fun j => D j • M.a j w))
    (hwh : StrictlyPositive wh) (hwf : StrictlyPositive wf) (hyh : ∀ j, 0 < yh j)
    (hyf : ∀ j, 0 < yf j) (hh : IsFactorEqm M.f p V wh (fun j => yh j • M.a j wh))
    (hf : IsFactorEqm M.f p (Vw - V) wf (fun j => yf j • M.a j wf)) :
    wh = w ∧ wf = w ∧ ∀ j, yh j + yf j = D j := by
  obtain ⟨hpc, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hD).1 hiwe
  obtain ⟨hpch, hsumh⟩ := (TwoByTwo.interior_eqm_iff hM hwh hyh).1 hh
  obtain ⟨hpcf, hsumf⟩ := (TwoByTwo.interior_eqm_iff hM hwf hyf).1 hf
  have e1 : wh = w := TwoByTwo.factor_price_equalization hM hFI hwh hw
    (fun j => (hpch j).symm) (fun j => (hpc j).symm)
  have e2 : wf = w := TwoByTwo.factor_price_equalization hM hFI hwf hw
    (fun j => (hpcf j).symm) (fun j => (hpc j).symm)
  subst e1 e2
  refine ⟨rfl, rfl, fpeSet_outputs_add (hFI.det_pos hM hwh).ne' hsumh ?_⟩
  rw [← fpeSet_world_endowment hsum]
  exact hsumf

/-- Non-vacuity in MWG's Leontief model: `p = (3, 3)`, `w = (1, 1)` and world outputs
`D = (1, 1)` with `V^w = (3, 3)` form an integrated world equilibrium; the home endowment
`(3/2, 3/2)` lies in the open FPE set (so both countries can be diversified with equal factor
prices), while `(3, 1/10)` (a point like `B′`) lies outside the FPE set, so at these prices no
pair of equilibria has both countries producing both goods. -/
theorem factorPriceEqualization_revisited_instance :
    IsFactorEqm leontiefModel.f ![3, 3] ![3, 3] ![1, 1]
        (fun j => (![1, 1] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) ∧
      ![3 / 2, 3 / 2] ∈ fpeSetOpen ((![1, 1] : Fin 2 → ℝ) 0 • leontiefModel.a 0 ![1, 1])
        ((![1, 1] : Fin 2 → ℝ) 1 • leontiefModel.a 1 ![1, 1]) ∧
      ![3, 1 / 10] ∉ fpeSet ((![1, 1] : Fin 2 → ℝ) 0 • leontiefModel.a 0 ![1, 1])
        ((![1, 1] : Fin 2 → ℝ) 1 • leontiefModel.a 1 ![1, 1]) ∧
      ¬ ∃ wh wf yh yf : Fin 2 → ℝ, StrictlyPositive wh ∧ StrictlyPositive wf ∧
        (∀ j, 0 < yh j) ∧ (∀ j, 0 < yf j) ∧
        IsFactorEqm leontiefModel.f ![3, 3] ![3, 1 / 10] wh
          (fun j => yh j • leontiefModel.a j wh) ∧
        IsFactorEqm leontiefModel.f ![3, 3] (![3, 3] - ![3, 1 / 10]) wf
          (fun j => yf j • leontiefModel.a j wf) := by
  have hw : StrictlyPositive (![1, 1] : Fin 2 → ℝ) := fun l => by fin_cases l <;> norm_num
  have hD : ∀ j, 0 < (![1, 1] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have hiwe := leontief_instances.2.2.1
  have hout : ![3, 1 / 10] ∉ fpeSet ((![1, 1] : Fin 2 → ℝ) 0 • leontiefModel.a 0 ![1, 1])
      ((![1, 1] : Fin 2 → ℝ) 1 • leontiefModel.a 1 ![1, 1]) := by
    rintro ⟨s₁, s₂, h1, h1', h2, h2', hV⟩
    have e0 := congrFun hV 0
    have e1 := congrFun hV 1
    norm_num [leontiefModel] at e0 e1
    linarith
  refine ⟨hiwe, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, hout, ?_⟩
  · funext l
    fin_cases l <;> norm_num [leontiefModel]
  · intro hex
    have hin := (factorPriceEqualization_revisited leontiefModel_isModel
      leontiefModel_factorIntensity hw hD hiwe _).2 hex
    obtain ⟨s₁, s₂, h1, h1', h2, h2', hV⟩ := hin
    exact hout ⟨s₁, s₂, h1.le, h1'.le, h2.le, h2'.le, hV⟩

end Feenstra.TwoSectorModels
