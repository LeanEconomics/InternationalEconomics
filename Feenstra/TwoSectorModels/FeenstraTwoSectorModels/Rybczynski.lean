/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.StolperSamuelson

/-!
# Changes in endowments: Rybczynski (Feenstra, Chapter 1, pp. 16–21 and Problem 1.5)

At fixed product prices the factor prices, and so the unit requirements `a_iL, a_iK`, are fixed
(the factor price insensitivity lemma; in the model, `rybczynski_factorPrices_fixed`). The full
employment conditions (1.8) `a1L y1 + a2L y2 = L`, `a1K y1 + a2K y2 = K` are then linear in the
outputs, and the endowment comparative statics are proved as exact derivatives along a
differentiable path `s ↦ (L(s), K(s))` of endowments.

* (1.14): `a1L dy1 + a2L dy2 = dL`, `a1K dy1 + a2K dy2 = dK` (`equation_1_14`), and (1.14′)
  `λ1L ŷ1 + λ2L ŷ2 = L̂`, `λ1K ŷ1 + λ2K ŷ2 = K̂` with the employment shares `rybczynskiShare`
  (`equation_1_14_prime`, `rybczynskiShare_add`);
* (1.17) and its general form `ŷ1 > L̂ > K̂ > ŷ2` along the path (`equation_1_17_differential`,
  `rybczynski_differential`);
* the Rybczynski (1955) theorem in the model, global form with magnification, for labour
  (`rybczynski`, from MWG's `proposition_15_D_2` and `exercise_15_D_5`) and for capital
  (`rybczynski_capital`);
* (1.8′) and the cone of diversification: positive outputs solve (1.8′) exactly when `L/K` lies
  strictly between `a2L/a2K` and `a1L/a1K` (`equation_1_8_prime`), the outputs are unique
  (`equation_1_8_prime_unique`), and in the model's equilibrium only one good is produced
  outside the cone (`coneOfDiversification`, `coneOfDiversification_outside`);
* (1.18): the Rybczynski line for `ΔL` is straight with slope `dy2/dy1 = −a1K/a2K`
  (`equation_1_18`, `rybczynskiLine`), that for `ΔK` has slope `−a1L/a2L`
  (`rybczynskiLine_capital`), and the line meets the `y1` axis when `(L, K)` is on the ray of
  `(a1L, a1K)` (`rybczynskiLine_axis`);
* Problem 1.5, the part inside cone A: as capital grows, `y1` falls and `y2` rises linearly, and
  `y1` reaches zero at the cone's capital-intensive edge (`problem_1_5_coneA`);
* instances (`rybczynski_differential_instance`, `equation_1_8_prime_instance`,
  `rybczynski_instance`).
-/

namespace Feenstra.TwoSectorModels

open MWG.ConsumerChoice MWG.CompetitiveMarkets MWG.GeneralEquilibriumExamples Filter Topology

/-- Feenstra, p. 17: the employment share `λ = y a / V` of an industry with output `y` and unit
requirement `a` in the endowment `V` of a factor (`λiL = Li/L`). -/
noncomputable def rybczynskiShare (y a V : ℝ) : ℝ := y * a / V

/-- Feenstra, p. 17: under full employment the employment shares of a factor sum to one,
`λ1L + λ2L = 1`. -/
theorem rybczynskiShare_add {y1 y2 a1 a2 V : ℝ} (hV : 0 < V) (hfe : a1 * y1 + a2 * y2 = V) :
    rybczynskiShare y1 a1 V + rybczynskiShare y2 a2 V = 1 := by
  rw [rybczynskiShare, rybczynskiShare, ← add_div, div_eq_one_iff_eq hV.ne']
  linarith

/-- The employment shares are positive. -/
theorem rybczynskiShare_pos {y a V : ℝ} (hy : 0 < y) (ha : 0 < a) (hV : 0 < V) :
    0 < rybczynskiShare y a V :=
  div_pos (mul_pos hy ha) hV

/-- Feenstra, (1.14), p. 16: at fixed unit requirements (fixed product prices) with
`|A| = a1L a2K − a2L a1K ≠ 0`, if the outputs satisfy full employment (1.8) near `t` along a
differentiable endowment path, then the outputs are differentiable with
`dy1 = (a2K dL − a2L dK)/|A|`, `dy2 = (a1L dK − a1K dL)/|A|`, and these solve
`a1L dy1 + a2L dy2 = dL`, `a1K dy1 + a2K dy2 = dK`. -/
theorem equation_1_14 {a1L a1K a2L a2K : ℝ} (hdet : a1L * a2K - a2L * a1K ≠ 0)
    {L K y1 y2 : ℝ → ℝ} {L' K' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) :
    HasDerivAt y1 ((a2K * L' - a2L * K') / (a1L * a2K - a2L * a1K)) t ∧
      HasDerivAt y2 ((a1L * K' - a1K * L') / (a1L * a2K - a2L * a1K)) t ∧
      a1L * ((a2K * L' - a2L * K') / (a1L * a2K - a2L * a1K)) +
          a2L * ((a1L * K' - a1K * L') / (a1L * a2K - a2L * a1K)) = L' ∧
      a1K * ((a2K * L' - a2L * K') / (a1L * a2K - a2L * a1K)) +
          a2K * ((a1L * K' - a1K * L') / (a1L * a2K - a2L * a1K)) = K' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine HasDerivAt.congr_of_eventuallyEq
      (((hL.const_mul a2K).sub (hK.const_mul a2L)).div_const (a1L * a2K - a2L * a1K)) ?_
    refine hfe.mono fun s hs => ?_
    simp only [Pi.sub_apply]
    rw [eq_div_iff hdet, ← hs.1, ← hs.2]; ring
  · refine HasDerivAt.congr_of_eventuallyEq
      (((hK.const_mul a1L).sub (hL.const_mul a1K)).div_const (a1L * a2K - a2L * a1K)) ?_
    refine hfe.mono fun s hs => ?_
    simp only [Pi.sub_apply]
    rw [eq_div_iff hdet, ← hs.1, ← hs.2]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring

/-- Feenstra, (1.14′), p. 17 (Jones' algebra): along a differentiable endowment path with full
employment and positive outputs and endowments at `t`, the hats `ŷi = yi'/yi`, `L̂ = L'/L`,
`K̂ = K'/K` satisfy `λ1L ŷ1 + λ2L ŷ2 = L̂` and `λ1K ŷ1 + λ2K ŷ2 = K̂`, where `λiL = yi aiL/L`. -/
theorem equation_1_14_prime {a1L a1K a2L a2K : ℝ} {L K y1 y2 : ℝ → ℝ} {L' K' y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1 : HasDerivAt y1 y1' t)
    (hy2 : HasDerivAt y2 y2' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t)
    (hKt : 0 < K t) :
    rybczynskiShare (y1 t) a1L (L t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2L (L t) * (y2' / y2 t) = L' / L t ∧
      rybczynskiShare (y1 t) a1K (K t) * (y1' / y1 t) +
        rybczynskiShare (y2 t) a2K (K t) * (y2' / y2 t) = K' / K t := by
  -- differentiate the two full employment identities
  have hdL : HasDerivAt L (a1L * y1' + a2L * y2') t :=
    HasDerivAt.congr_of_eventuallyEq ((hy1.const_mul a1L).add (hy2.const_mul a2L))
      (hfe.mono fun s hs => hs.1.symm)
  have hdK : HasDerivAt K (a1K * y1' + a2K * y2') t :=
    HasDerivAt.congr_of_eventuallyEq ((hy1.const_mul a1K).add (hy2.const_mul a2K))
      (hfe.mono fun s hs => hs.2.symm)
  rw [hL.unique hdL, hK.unique hdK]
  unfold rybczynskiShare
  constructor
  · field_simp
  · field_simp

/-- The key sign: with positive outputs, full employment and good 1 labour intensive
(`a2L/a2K < a1L/a1K`), industry 1 employs a larger share of labour than of capital,
`λ1K < λ1L`. -/
theorem rybczynskiShare_lt {a1L a1K a2L a2K y1 y2 L K : ℝ} (h1K : 0 < a1K) (h2K : 0 < a2K)
    (hFI : a2L / a2K < a1L / a1K) (hy1 : 0 < y1) (hy2 : 0 < y2) (hL : 0 < L) (hK : 0 < K)
    (hfeL : a1L * y1 + a2L * y2 = L) (hfeK : a1K * y1 + a2K * y2 = K) :
    rybczynskiShare y1 a1K K < rybczynskiShare y1 a1L L := by
  rw [div_lt_div_iff₀ h2K h1K] at hFI
  unfold rybczynskiShare
  rw [div_lt_div_iff₀ hK hL, ← hfeL, ← hfeK]
  nlinarith [mul_pos (mul_pos hy1 hy2) (by linarith : (0 : ℝ) < a1L * a2K - a2L * a1K)]

/-- Feenstra, (1.14′)–(1.17), p. 17, general Rybczynski magnification along an endowment path:
with good 1 labour intensive, positive requirements, outputs and endowments, and `L̂ > K̂`,
the outputs satisfy `ŷ1 > L̂ > K̂ > ŷ2`. -/
theorem rybczynski_differential {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L K y1 y2 : ℝ → ℝ}
    {L' K' y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K s)
    (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t) (hy1 : HasDerivAt y1 y1' t)
    (hy2 : HasDerivAt y2 y2' t) (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t)
    (hKt : 0 < K t) (hLK : K' / K t < L' / L t) :
    L' / L t < y1' / y1 t ∧ K' / K t < L' / L t ∧ y2' / y2 t < K' / K t := by
  obtain ⟨e1, e2⟩ := equation_1_14_prime hfe hL hK hy1 hy2 hy1t hy2t hLt hKt
  obtain ⟨fL, fK⟩ := hfe.self_of_nhds
  exact jonesMagnification_endowments (rybczynskiShare_add hLt fL) (rybczynskiShare_add hKt fK)
    (rybczynskiShare_lt h1K h2K hFI hy1t hy2t hLt hKt fL fK)
    (rybczynskiShare_pos hy1t h1L hLt) (rybczynskiShare_pos hy2t h2L hLt)
    (rybczynskiShare_pos hy1t h1K hKt) (rybczynskiShare_pos hy2t h2K hKt) e1 e2 hLK

/-- Feenstra, (1.17), p. 17, along an endowment path: if labour grows and capital is fixed
(`L̂ > 0 = K̂`), then `ŷ1 > L̂ > 0 > ŷ2`. -/
theorem equation_1_17_differential {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h1K : 0 < a1K)
    (h2L : 0 < a2L) (h2K : 0 < a2K) (hFI : a2L / a2K < a1L / a1K) {L y1 y2 : ℝ → ℝ} {K : ℝ}
    {L' y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hL : HasDerivAt L L' t) (hy1 : HasDerivAt y1 y1' t) (hy2 : HasDerivAt y2 y2' t)
    (hy1t : 0 < y1 t) (hy2t : 0 < y2 t) (hLt : 0 < L t) (hKt : 0 < K) (hL' : 0 < L') :
    L' / L t < y1' / y1 t ∧ 0 < L' / L t ∧ y2' / y2 t < 0 := by
  have h := rybczynski_differential (K := fun _ => K) (K' := 0) h1L h1K h2L h2K hFI hfe hL
    (hasDerivAt_const t K) hy1 hy2 hy1t hy2t hLt hKt (by simp only [zero_div]; positivity)
  simp only [zero_div] at h
  exact h

/-- Feenstra, p. 16: at fixed product prices the factor prices are fixed: two interior
equilibria of the model at the same product prices (with any endowments) have the same factor
prices, hence the same unit requirements `a_ij`. -/
theorem rybczynski_factorPrices_fixed {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V V' w w' q q' : Fin 2 → ℝ} (hw : StrictlyPositive w) (hw' : StrictlyPositive w')
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w))
    (h' : IsFactorEqm M.f p V' w' (fun j => q' j • M.a j w')) :
    w = w' ∧ ∀ j, M.a j w = M.a j w' := by
  obtain ⟨hpc, -⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  obtain ⟨hpc', -⟩ := (TwoByTwo.interior_eqm_iff hM hw' hq').1 h'
  have hww : w = w' := TwoByTwo.factor_price_equalization hM hFI hw hw'
    (fun j => (hpc j).symm) (fun j => (hpc' j).symm)
  exact ⟨hww, fun j => by rw [hww]⟩

/-- Feenstra, Rybczynski (1955) theorem, p. 18, global form in the model, with magnification:
at fixed product prices, raising the labour endowment from `L` to `L + δ` (capital fixed)
between interior equilibria leaves the factor prices unchanged and gives
`y1'/y1 > (L + δ)/L > 1 > y2'/y2`: the labour-intensive output rises proportionally more than
labour and the other output falls. -/
theorem rybczynski {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w w' q q' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : StrictlyPositive w)
    (hw' : StrictlyPositive w') (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w))
    (h' : IsFactorEqm M.f p (V + ![δ, 0]) w' (fun j => q' j • M.a j w')) :
    w = w' ∧ (V 0 + δ) / V 0 < q' 0 / q 0 ∧ 1 < (V 0 + δ) / V 0 ∧ q' 1 / q 1 < 1 := by
  have hww := (rybczynski_factorPrices_fixed hM hFI hw hw' hq hq' h h').1
  have hmag := TwoByTwo.exercise_15_D_5 hM hFI hδ hw hw' hq hq' h h'
  have hRyb := TwoByTwo.proposition_15_D_2 hM hFI hδ hw hw' hq hq' h h'
  obtain ⟨-, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  have hz := congrFun hsum 0
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
  have hV0 : 0 < V 0 := by
    rw [← hz]
    have := hM.a_pos 0 w 0 hw
    have := hM.a_pos 1 w 0 hw
    nlinarith [hq 0, hq 1]
  refine ⟨hww, hmag, ?_, ?_⟩
  · rw [lt_div_iff₀ hV0]; linarith
  · rw [div_lt_one (hq 1)]; exact hRyb.2

/-- Feenstra, Rybczynski (1955) theorem, p. 18, for capital: at fixed product prices, raising
the capital endowment by `δ > 0` (labour fixed) between interior equilibria raises the output
of the capital-intensive good 2 and lowers that of good 1. -/
theorem rybczynski_capital {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w w' q q' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : StrictlyPositive w)
    (hw' : StrictlyPositive w') (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : IsFactorEqm M.f p V w (fun j => q j • M.a j w))
    (h' : IsFactorEqm M.f p (V + ![0, δ]) w' (fun j => q' j • M.a j w')) :
    q' 0 < q 0 ∧ q 1 < q' 1 := by
  obtain ⟨-, hsum⟩ := (TwoByTwo.interior_eqm_iff hM hw hq).1 h
  obtain ⟨-, hsum'⟩ := (TwoByTwo.interior_eqm_iff hM hw' hq').1 h'
  have hww := (rybczynski_factorPrices_fixed hM hFI hw hw' hq hq' h h').1
  subst hww
  have hdet := hFI.det_pos hM hw
  obtain ⟨c0, c1⟩ := TwoByTwo.outputs_cramer (a := fun j => M.a j w) hdet.ne' hsum
  obtain ⟨c0', c1'⟩ := TwoByTwo.outputs_cramer (a := fun j => M.a j w) hdet.ne' hsum'
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at c0' c1'
  have ha10 := hM.a_pos 1 w 0 hw
  have ha00 := hM.a_pos 0 w 0 hw
  constructor
  · rw [c0, c0', div_lt_div_iff_of_pos_right hdet]
    nlinarith
  · rw [c1, c1', div_lt_div_iff_of_pos_right hdet]
    nlinarith

/-- Feenstra, (1.8′), p. 18, and Figure 1.8: with positive capital requirements and good 1
labour intensive, the endowment `(L, K)` with `K > 0` is a positive combination
`y1 (a1L, a1K) + y2 (a2L, a2K)` of the requirement vectors if and only if it lies strictly inside
the cone of diversification, `a2L/a2K < L/K < a1L/a1K`. (Positivity of `a1L`, `a2L` and `L` is
not needed.) -/
theorem equation_1_8_prime {a1L a1K a2L a2K L K : ℝ} (h1K : 0 < a1K) (h2K : 0 < a2K)
    (hFI : a2L / a2K < a1L / a1K) (hK : 0 < K) :
    (∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ a1L * y1 + a2L * y2 = L ∧ a1K * y1 + a2K * y2 = K) ↔
      a2L / a2K < L / K ∧ L / K < a1L / a1K := by
  rw [div_lt_div_iff₀ h2K h1K] at hFI
  have hdet : 0 < a1L * a2K - a2L * a1K := by linarith
  rw [div_lt_div_iff₀ h2K hK, div_lt_div_iff₀ hK h1K]
  constructor
  · rintro ⟨y1, y2, hy1, hy2, e1, e2⟩
    rw [← e1, ← e2]
    constructor
    · nlinarith [mul_pos hy1 hdet]
    · nlinarith [mul_pos hy2 hdet]
  · rintro ⟨hlo, hhi⟩
    refine ⟨(a2K * L - a2L * K) / (a1L * a2K - a2L * a1K),
      (a1L * K - a1K * L) / (a1L * a2K - a2L * a1K), div_pos (by linarith) hdet,
      div_pos (by linarith) hdet, ?_, ?_⟩
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring

/-- Feenstra, p. 18: for any endowment the outputs solving (1.8′) are unique when
`|A| = a1L a2K − a2L a1K ≠ 0`. -/
theorem equation_1_8_prime_unique {a1L a1K a2L a2K L K : ℝ}
    (hdet : a1L * a2K - a2L * a1K ≠ 0) :
    ∃! y : ℝ × ℝ, a1L * y.1 + a2L * y.2 = L ∧ a1K * y.1 + a2K * y.2 = K := by
  refine ⟨((a2K * L - a2L * K) / (a1L * a2K - a2L * a1K),
    (a1L * K - a1K * L) / (a1L * a2K - a2L * a1K)), ⟨?_, ?_⟩, ?_⟩
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · rintro ⟨y1, y2⟩ ⟨e1, e2⟩
    simp only at e1 e2
    ext
    · simp only; rw [eq_div_iff hdet, ← e1, ← e2]; ring
    · simp only; rw [eq_div_iff hdet, ← e1, ← e2]; ring

/-- Feenstra, p. 19, the cone of diversification in the model's equilibrium (MWG's
Exercise 15.D.6(b)): if `ŵ` breaks even in both goods at prices `p` and `(w, q)` is an
equilibrium allowing specialisation with endowment `V ≫ 0`, both goods are produced if and
only if `V` lies strictly inside the cone spanned by `a₂(ŵ)` and `a₁(ŵ)`. -/
theorem coneOfDiversification {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w what q : Fin 2 → ℝ} (hwhat : StrictlyPositive what)
    (hc : ∀ j, M.c j what = p j) (hV : StrictlyPositive V) (hq : ∀ j, 0 ≤ q j)
    (hpc : ∀ j, p j ≤ M.c j w) (hqp : ∀ j, 0 < q j → p j = M.c j w)
    (hw : StrictlyPositive w) (hsum : ∑ j, q j • M.a j w = V) :
    (∀ j, 0 < q j) ↔ M.a 1 what 0 / M.a 1 what 1 < V 0 / V 1 ∧
      V 0 / V 1 < M.a 0 what 0 / M.a 0 what 1 :=
  TwoByTwo.exercise_15_D_6b hM hFI hwhat hc hV hq hpc hqp hw hsum

/-- Feenstra, p. 19: if the endowment lies outside the cone of diversification, exactly one good
is produced. -/
theorem coneOfDiversification_outside {M : TwoByTwo} (hM : M.IsModel) (hFI : M.FactorIntensity)
    {p V w what q : Fin 2 → ℝ} (hwhat : StrictlyPositive what)
    (hc : ∀ j, M.c j what = p j) (hV : StrictlyPositive V) (hq : ∀ j, 0 ≤ q j)
    (hpc : ∀ j, p j ≤ M.c j w) (hqp : ∀ j, 0 < q j → p j = M.c j w)
    (hw : StrictlyPositive w) (hsum : ∑ j, q j • M.a j w = V)
    (hout : ¬ (M.a 1 what 0 / M.a 1 what 1 < V 0 / V 1 ∧
      V 0 / V 1 < M.a 0 what 0 / M.a 0 what 1)) :
    (q 0 = 0 ∧ 0 < q 1) ∨ (0 < q 0 ∧ q 1 = 0) := by
  have hnot := mt (coneOfDiversification hM hFI hwhat hc hV hq hpc hqp hw hsum).1 hout
  have hz := congrFun hsum 0
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
  have hV0 := hV 0
  have ha0 := hM.a_pos 0 w 0 hw
  have ha1 := hM.a_pos 1 w 0 hw
  rcases eq_or_lt_of_le (hq 0) with h0 | h0 <;> rcases eq_or_lt_of_le (hq 1) with h1 | h1
  · rw [← h0, ← h1] at hz; simp at hz; linarith
  · exact Or.inl ⟨h0.symm, h1⟩
  · exact Or.inr ⟨h0, h1.symm⟩
  · exact absurd (fun j => by fin_cases j <;> assumption) hnot

/-- Feenstra, (1.18), p. 21: along a labour-endowment path with capital fixed and full
employment, `a1K dy1 + a2K dy2 = 0`, so the Rybczynski line for `ΔL` has slope
`dy2/dy1 = −a1K/a2K`, constant at fixed product prices. -/
theorem equation_1_18 {a1L a1K a2L a2K : ℝ} (h2K : 0 < a2K) {L y1 y2 : ℝ → ℝ} {K y1' y2' t : ℝ}
    (hfe : ∀ᶠ s in 𝓝 t, a1L * y1 s + a2L * y2 s = L s ∧ a1K * y1 s + a2K * y2 s = K)
    (hy1 : HasDerivAt y1 y1' t) (hy2 : HasDerivAt y2 y2' t) :
    a1K * y1' + a2K * y2' = 0 ∧ y2' = -(a1K / a2K) * y1' := by
  have hdK : HasDerivAt (fun _ : ℝ => K) (a1K * y1' + a2K * y2') t :=
    HasDerivAt.congr_of_eventuallyEq ((hy1.const_mul a1K).add (hy2.const_mul a2K))
      (hfe.mono fun s hs => hs.2.symm)
  have h0 : a1K * y1' + a2K * y2' = 0 := hdK.unique (hasDerivAt_const t K)
  refine ⟨h0, ?_⟩
  field_simp
  linarith

/-- Feenstra, p. 20, the Rybczynski line is straight: any two output points supported by
endowments with the same capital stock (at the same unit requirements) satisfy
`y2 − y2⁰ = −(a1K/a2K)(y1 − y1⁰)`. -/
theorem rybczynskiLine {a1K a2K K y1 y2 y1₀ y2₀ : ℝ} (h2K : 0 < a2K)
    (h : a1K * y1 + a2K * y2 = K) (h₀ : a1K * y1₀ + a2K * y2₀ = K) :
    y2 - y2₀ = -(a1K / a2K) * (y1 - y1₀) := by
  field_simp
  linarith

/-- Feenstra, p. 20, the Rybczynski line for `ΔK`: with labour fixed, output points satisfy
`y2 − y2⁰ = −(a1L/a2L)(y1 − y1⁰)`. -/
theorem rybczynskiLine_capital {a1L a2L L y1 y2 y1₀ y2₀ : ℝ} (h2L : 0 < a2L)
    (h : a1L * y1 + a2L * y2 = L) (h₀ : a1L * y1₀ + a2L * y2₀ = L) :
    y2 - y2₀ = -(a1L / a2L) * (y1 - y1₀) := by
  field_simp
  linarith

/-- Feenstra, p. 21: the Rybczynski line for `ΔL` meets the `y1` axis when the endowment lies on
the ray of `(a1L, a1K)`: then `y2 = 0` and `y1 = K/a1K` (complete specialisation in good 1). -/
theorem rybczynskiLine_axis {a1L a1K a2L a2K L K y1 y2 : ℝ} (h1K : 0 < a1K)
    (hdet : a1L * a2K - a2L * a1K ≠ 0) (hray : L / K = a1L / a1K) (hK : 0 < K)
    (hfeL : a1L * y1 + a2L * y2 = L) (hfeK : a1K * y1 + a2K * y2 = K) :
    y2 = 0 ∧ y1 = K / a1K := by
  rw [div_eq_div_iff hK.ne' h1K.ne'] at hray
  have hy2 : y2 * (a1L * a2K - a2L * a1K) = 0 := by
    linear_combination a1L * hfeK - a1K * hfeL - hray
  have hy2' : y2 = 0 := by
    rcases mul_eq_zero.1 hy2 with h | h
    · exact h
    · exact absurd h hdet
  refine ⟨hy2', ?_⟩
  rw [eq_div_iff h1K.ne', ← hfeK, hy2']
  ring

/-- Feenstra, Problem 1.5, p. 30, the part inside cone A: at fixed unit requirements with good 1
labour intensive (`|A| > 0`) and labour `L` fixed, the outputs supporting `(L, K)` are
`y1(K) = (a2K L − a2L K)/|A|`, `y2(K) = (a1L K − a1K L)/|A|`; as capital grows `y1` falls and
`y2` rises at constant rates, and `y1` reaches zero when `K/L = a2K/a2L`, the cone's
capital-intensive edge, where the economy specialises in good 2. -/
theorem problem_1_5_coneA {a1L a1K a2L a2K : ℝ} (h1L : 0 < a1L) (h2L : 0 < a2L)
    (hdet : 0 < a1L * a2K - a2L * a1K) (L K : ℝ) :
    (a1L * ((a2K * L - a2L * K) / (a1L * a2K - a2L * a1K)) +
        a2L * ((a1L * K - a1K * L) / (a1L * a2K - a2L * a1K)) = L ∧
      a1K * ((a2K * L - a2L * K) / (a1L * a2K - a2L * a1K)) +
        a2K * ((a1L * K - a1K * L) / (a1L * a2K - a2L * a1K)) = K) ∧
      HasDerivAt (fun k => (a2K * L - a2L * k) / (a1L * a2K - a2L * a1K))
        (-a2L / (a1L * a2K - a2L * a1K)) K ∧
      HasDerivAt (fun k => (a1L * k - a1K * L) / (a1L * a2K - a2L * a1K))
        (a1L / (a1L * a2K - a2L * a1K)) K ∧
      -a2L / (a1L * a2K - a2L * a1K) < 0 ∧ 0 < a1L / (a1L * a2K - a2L * a1K) ∧
      (a2K * L - a2L * (a2K * L / a2L)) / (a1L * a2K - a2L * a1K) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, div_neg_of_neg_of_pos (by linarith) hdet, div_pos h1L hdet, ?_⟩
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet.ne']; ring
  · have := (((hasDerivAt_id K).const_mul a2L).const_sub (a2K * L)).div_const
      (a1L * a2K - a2L * a1K)
    simpa using this
  · have := (((hasDerivAt_id K).const_mul a1L).sub_const (a1K * L)).div_const
      (a1L * a2K - a2L * a1K)
    simpa using this
  · field_simp; ring

/-- Non-vacuity of the differential Rybczynski results, by applying (1.17) to a concrete path:
with `a1 = (2, 1)`, `a2 = (1, 2)`, capital `K = 3` and labour `L(s) = 3 + s`, the outputs
`y1(s) = 1 + 2s/3`, `y2(s) = 1 − s/3` satisfy full employment, and at `t = 0`
`ŷ1 = 2/3 > L̂ = 1/3 > 0 > ŷ2 = −1/3`. -/
theorem rybczynski_differential_instance :
    (1 : ℝ) / (3 + 0) < (2 / 3) / (1 + 2 * 0 / 3) ∧ (0 : ℝ) < 1 / (3 + 0) ∧
      (-(1 / 3) : ℝ) / (1 - 0 / 3) < 0 :=
  equation_1_17_differential (a1L := 2) (a1K := 1) (a2L := 1) (a2K := 2)
    (L := fun s => 3 + s) (y1 := fun s => 1 + 2 * s / 3) (y2 := fun s => 1 - s / 3) (K := 3)
    (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun s => ⟨by ring, by ring⟩)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add 3)
    (by simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const 3).const_add 1)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).div_const 3).const_sub 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity of (1.8′): with `a1 = (2, 1)`, `a2 = (1, 2)` the endowment `(3, 3)` is produced
with positive outputs `(1, 1)`, while `(3, 1)`, outside the cone (`L/K = 3 > a1L/a1K = 2`), is not
a positive combination of the requirement vectors. -/
theorem equation_1_8_prime_instance :
    (∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 2 * y1 + 1 * y2 = 3 ∧ 1 * y1 + 2 * y2 = 3) ∧
      ¬ (∃ y1 y2 : ℝ, 0 < y1 ∧ 0 < y2 ∧ 2 * y1 + 1 * y2 = 3 ∧ 1 * y1 + 2 * y2 = 1) := by
  refine ⟨⟨1, 1, by norm_num⟩, ?_⟩
  rw [equation_1_8_prime (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity of the global Rybczynski theorems, by applying them in MWG's Leontief model at
`p = (3, 3)`, `w = (1, 1)`: raising labour from `(3, 3)` to `(4, 3)` moves outputs from `(1, 1)` to
`(5/3, 2/3)` (`y1'/y1 = 5/3 > L'/L = 4/3 > 1 > y2'/y2 = 2/3`), and raising capital to `(3, 4)`
moves them to `(2/3, 5/3)`. -/
theorem rybczynski_instance :
    ((![1, 1] : Fin 2 → ℝ) = ![1, 1] ∧
      ((![3, 3] : Fin 2 → ℝ) 0 + 1) / (![3, 3] : Fin 2 → ℝ) 0 <
        (![5 / 3, 2 / 3] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) 0 ∧
      1 < ((![3, 3] : Fin 2 → ℝ) 0 + 1) / (![3, 3] : Fin 2 → ℝ) 0 ∧
      (![5 / 3, 2 / 3] : Fin 2 → ℝ) 1 / (![1, 1] : Fin 2 → ℝ) 1 < 1) ∧
    ((![2 / 3, 5 / 3] : Fin 2 → ℝ) 0 < (![1, 1] : Fin 2 → ℝ) 0 ∧
      (![1, 1] : Fin 2 → ℝ) 1 < (![2 / 3, 5 / 3] : Fin 2 → ℝ) 1) := by
  have hw : StrictlyPositive (![1, 1] : Fin 2 → ℝ) := fun l => by fin_cases l <;> norm_num
  have hq : ∀ j, 0 < (![1, 1] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have hc1 : ∀ j, leontiefModel.c j ![1, 1] = ![3, 3] j := leontief_instances.1
  have hcap : IsFactorEqm leontiefModel.f ![3, 3] (![3, 3] + ![0, 1]) ![1, 1]
      (fun j => (![2 / 3, 5 / 3] : Fin 2 → ℝ) j • leontiefModel.a j ![1, 1]) := by
    refine (TwoByTwo.interior_eqm_iff (p := ![3, 3]) (zbar := ![3, 3] + ![0, 1])
      (q := ![2 / 3, 5 / 3]) leontiefModel_isModel hw
      (fun j => by fin_cases j <;> norm_num)).2 ⟨fun j => (hc1 j).symm, ?_⟩
    funext l
    fin_cases l <;> norm_num [leontiefModel, Fin.sum_univ_two]
  refine ⟨rybczynski leontiefModel_isModel leontiefModel_factorIntensity one_pos hw hw hq
    (fun j => by fin_cases j <;> norm_num) leontief_instances.2.2.1 leontief_instances.2.2.2,
    rybczynski_capital leontiefModel_isModel leontiefModel_factorIntensity one_pos hw hw hq
    (fun j => by fin_cases j <;> norm_num) leontief_instances.2.2.1 hcap⟩

end Feenstra.TwoSectorModels
