/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTwoSectorModels.FPESet
import Mathlib.Data.Matrix.Mul

/-!
# Vertical multinationals: Helpman (1984c) (Feenstra, Chapter 11, pp. 380–386)

Two factors, unskilled labour `L` and skilled labour `H` (vectors are `(L, H)`). Sector 1 makes
a homogeneous good with unit requirements `(a₁L, a₁H)`; a variety of the differentiated good 2
needs `α` units of `H` (headquarters, fixed cost) and `βȳ` units of `L` (production, at the
zero-profit output `ȳ`). With `Yʲ = (y₁ʲ, N₂ʲ)` (output of good 1, number of varieties) full
employment is `AYʲ = Vʲ` with `A = [[a₁L, βȳ], [a₁H, α]]` (`equation_vertical_AY`). Integrated
world equilibrium: world outputs `(Yʷ, Nʷ)` employ `Vʷ = Yʷ(a₁L, a₁H) + Nʷ(βȳ, α)`.

* Without fragmentation the FPE set is the parallelogram spanned by `Yʷ(a₁L, a₁H)` and
  `Nʷ(βȳ, α)` (Chapter 1's `fpeSet`): `V` lies in it iff both countries are fully employed at
  the integrated equilibrium's techniques with nonnegative outputs (`vertical_parallelogram_iff`,
  from Chapter 1's `fpeSet_iff`).
* With fragmentation, headquarters `(0, α)` and production `(βȳ, 0)` can be located in
  different countries; only sector 2's activity splits (`vertical_sector2_splits`). The FPE set
  becomes the zonotope `verticalZonotope` of the three vectors `Nʷ(βȳ, 0)`, `Yʷ(a₁L, a₁H)`,
  `Nʷ(0, α)` (Dixit–Norman): `V` lies in it iff both countries can be fully employed by some
  split of the world's three activities (`vertical_zonotope_iff`).
* "Vertical multinationals enlarge the FPE set": the parallelogram is contained in the zonotope
  (`vertical_parallelogram_subset_zonotope`), strictly — the corner `Nʷ(βȳ, 0)` (point `R` of
  Figure 11.6) is in the zonotope but not in the parallelogram
  (`vertical_zonotope_strictly_larger`).
* Figure 11.5, p. 382: with industry 1 unskilled-labour intensive (`a₁L/a₁H > βȳ/α`) and the
  trade balanced (`V` and `ADʲ` on a line of slope `−w/q`), a country whose endowment lies above
  its consumption point in skilled labour imports good 1 and is a net exporter of the
  differentiated good (`vertical_trade_pattern`).
* p. 385 and footnote 9: in region `0¹S′Q′` country 1 makes no good 1, so it imports it; its
  multinationals' plants abroad use `L* = βȳN*` unskilled labour, so `N* = L*/(βȳ)`, and their
  headquarters use `αN* = αL*/(βȳ)` of country 1's skilled labour (the segment `C′V′`)
  (`vertical_hq_export`); with zero profits per variety, country 1's goods trade deficit equals
  its "invisible export" `qαN*` of headquarters services (`vertical_current_account`).
* Footnote 7: each country consumes its GDP share of world varieties (`footnote_11_7`).
* Instances (`vertical_instance`).

The figure-reading claims about the minimum-trade selection (balanced intra-industry trade in the
illustrated case, footnote 8, footnote 10, region `0²R′S′Q′`) are not formalised.
-/

namespace Feenstra.Multinationals

open Feenstra.TwoSectorModels

/-- Feenstra, p. 381: factor use `AY = Y₁(a₁L, a₁H) + N₂(βȳ, α)` of outputs `Y = (y₁, N₂)`. -/
def verticalFactorUse (a1L a1H βy α : ℝ) (Y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Y 0 • ![a1L, a1H] + Y 1 • ![βy, α]

/-- Feenstra, p. 383, Figure 11.6: the FPE set with fragmentation, the zonotope (sum of
segments) of the three activity vectors at their world levels: production `Nʷ(βȳ, 0)`, the
homogeneous good `Yʷ(a₁L, a₁H)`, headquarters `Nʷ(0, α)`. -/
def verticalZonotope (a1L a1H βy α Yw Nw : ℝ) : Set (Fin 2 → ℝ) :=
  {V | ∃ s₁ s₂ s₃ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧ 0 ≤ s₃ ∧ s₃ ≤ 1 ∧
    V = s₁ • (Nw • ![βy, 0]) + s₂ • (Yw • ![a1L, a1H]) + s₃ • (Nw • ![0, α])}

/-- Feenstra, p. 381: full employment `AYʲ = Vʲ`, with `A = [[a₁L, βȳ], [a₁H, α]]`. -/
theorem equation_vertical_AY (a1L a1H βy α : ℝ) (Y : Fin 2 → ℝ) :
    (!![a1L, βy; a1H, α] : Matrix (Fin 2) (Fin 2) ℝ).mulVec Y =
      verticalFactorUse a1L a1H βy α Y := by
  funext i
  fin_cases i <;>
    simp [verticalFactorUse, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Feenstra, p. 383: only sector 2's activity fragments: production `(βȳ, 0)` plus
headquarters `(0, α)` is the variety's requirement `(βȳ, α)`; sector 1 keeps the single vector
`(a₁L, a₁H)`. -/
theorem vertical_sector2_splits (βy α : ℝ) : ![βy, 0] + ![0, α] = (![βy, α] : Fin 2 → ℝ) := by
  funext i; fin_cases i <;> simp

/-- Feenstra, p. 381, Figure 11.5: with no fragmentation the FPE set is the parallelogram
spanned by `Yʷ(a₁L, a₁H)` and `Nʷ(βȳ, α)`: `V` lies in it iff, at the integrated equilibrium's
techniques, outputs `Y¹, Y² ≥ 0` fully employ `V` and `Vʷ − V` (Chapter 1's `fpeSet_iff`). -/
theorem vertical_parallelogram_iff {a1L a1H βy α Yw Nw : ℝ} (hdet : a1L * α - βy * a1H ≠ 0)
    (hYw : 0 < Yw) (hNw : 0 < Nw) (V : Fin 2 → ℝ) :
    V ∈ fpeSet (Yw • ![a1L, a1H]) (Nw • ![βy, α]) ↔ ∃ Y Y' : Fin 2 → ℝ, (∀ j, 0 ≤ Y j) ∧
      (∀ j, 0 ≤ Y' j) ∧ verticalFactorUse a1L a1H βy α Y = V ∧
      verticalFactorUse a1L a1H βy α Y' = Yw • ![a1L, a1H] + Nw • ![βy, α] - V := by
  have h := fpeSet_iff (a := ![![a1L, a1H], ![βy, α]]) (D := ![Yw, Nw])
    (by simpa using hdet) (fun j => by fin_cases j <;> simpa) V
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] at h
  simpa [verticalFactorUse] using h

/-- Feenstra, p. 383: fragmentation enlarges the FPE set: the parallelogram is contained in the
zonotope (use the production and headquarters segments in equal proportions). -/
theorem vertical_parallelogram_subset_zonotope (a1L a1H βy α Yw Nw : ℝ) :
    fpeSet (Yw • ![a1L, a1H]) (Nw • ![βy, α]) ⊆ verticalZonotope a1L a1H βy α Yw Nw := by
  rintro V ⟨s₁, s₂, h1, h1', h2, h2', rfl⟩
  refine ⟨s₂, s₁, s₂, h2, h2', h1, h1', h2, h2', ?_⟩
  funext i
  fin_cases i
  · simp; ring
  · simp

/-- Feenstra, p. 383, "This FPE region is clearly larger than the original parallelogram":
with positive requirements and world outputs, the corner `Nʷ(βȳ, 0)` (point `R` of Figure 11.6,
all world production of varieties, no headquarters) lies in the zonotope but not in the
parallelogram. -/
theorem vertical_zonotope_strictly_larger {a1L a1H βy α Yw Nw : ℝ} (ha1H : 0 < a1H)
    (hβy : 0 < βy) (hα : 0 < α) (hYw : 0 < Yw) (hNw : 0 < Nw) :
    Nw • ![βy, 0] ∈ verticalZonotope a1L a1H βy α Yw Nw ∧
      Nw • ![βy, 0] ∉ fpeSet (Yw • ![a1L, a1H]) (Nw • ![βy, α]) := by
  refine ⟨⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩, ?_⟩
  rintro ⟨s₁, s₂, h1, -, h2, -, hV⟩
  have e0 := congrFun hV 0
  have e1 := congrFun hV 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero] at e0 e1
  have t1 := mul_nonneg h1 (mul_pos hYw ha1H).le
  have t2 := mul_nonneg h2 (mul_pos hNw hα).le
  have hs₁ : s₁ * (Yw * a1H) = 0 := by linarith
  have hs₂ : s₂ * (Nw * α) = 0 := by linarith
  have z1 : s₁ = 0 := by
    rcases mul_eq_zero.mp hs₁ with h | h
    · exact h
    · exact absurd h (mul_pos hYw ha1H).ne'
  have z2 : s₂ = 0 := by
    rcases mul_eq_zero.mp hs₂ with h | h
    · exact h
    · exact absurd h (mul_pos hNw hα).ne'
  rw [z1, z2] at e0
  have := mul_pos hNw hβy
  linarith

/-- Feenstra, p. 383 (Dixit–Norman FPE set with three activities): `V` lies in the zonotope iff
the world's three activities can be split between the countries, country 1 doing `y₁ ≤ Yʷ` of
good 1, production of `n_P ≤ Nʷ` varieties and headquarters for `n_H ≤ Nʷ` varieties, so that
country 1 is fully employed at `V` and country 2 at `Vʷ − V`, all at the integrated
equilibrium's factor prices. -/
theorem vertical_zonotope_iff {a1L a1H βy α Yw Nw : ℝ} (hYw : 0 < Yw) (hNw : 0 < Nw)
    (V : Fin 2 → ℝ) :
    V ∈ verticalZonotope a1L a1H βy α Yw Nw ↔ ∃ y₁ nP nH : ℝ, 0 ≤ y₁ ∧ y₁ ≤ Yw ∧ 0 ≤ nP ∧
      nP ≤ Nw ∧ 0 ≤ nH ∧ nH ≤ Nw ∧ y₁ • ![a1L, a1H] + nP • ![βy, 0] + nH • ![0, α] = V ∧
      (Yw - y₁) • ![a1L, a1H] + (Nw - nP) • ![βy, 0] + (Nw - nH) • ![0, α] =
        Yw • ![a1L, a1H] + Nw • ![βy, α] - V := by
  constructor
  · rintro ⟨s₁, s₂, s₃, h1, h1', h2, h2', h3, h3', rfl⟩
    refine ⟨s₂ * Yw, s₁ * Nw, s₃ * Nw, mul_nonneg h2 hYw.le, by nlinarith,
      mul_nonneg h1 hNw.le, by nlinarith, mul_nonneg h3 hNw.le, by nlinarith, ?_, ?_⟩
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
  · rintro ⟨y₁, nP, nH, hy, hy', hP, hP', hH, hH', hV, -⟩
    refine ⟨nP / Nw, y₁ / Yw, nH / Nw, div_nonneg hP hNw.le, (div_le_one hNw).2 hP',
      div_nonneg hy hYw.le, (div_le_one hYw).2 hy', div_nonneg hH hNw.le,
      (div_le_one hNw).2 hH', ?_⟩
    rw [← hV]
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp

/-- Feenstra, p. 382, Figure 11.5: industry 1 unskilled-labour intensive (`a₁L/a₁H > βȳ/α`,
written `βȳ a₁H < a₁L α`), production `Y` employs `V = Y₁a₁ + Y₂a₂`, consumption `D` embodies
`AD = D₁a₁ + D₂a₂`, trade is balanced (`w(V_L − AD_L) + q(V_H − AD_H) = 0`, the line of slope
`−w/q`), and the endowment has more skilled labour than consumption embodies (`AD_H < V_H`).
Then the country imports good 1 (`Y₁ < D₁`) and is a net exporter of the differentiated good
(`D₂ < Y₂`). -/
theorem vertical_trade_pattern {a1L a1H βy α w q Y1 Y2 D1 D2 : ℝ} (ha1L : 0 < a1L)
    (ha1H : 0 < a1H) (hβy : 0 < βy) (hα : 0 < α) (hint : βy * a1H < a1L * α)
    (hw : 0 < w) (hq : 0 < q)
    (hbal : w * ((Y1 * a1L + Y2 * βy) - (D1 * a1L + D2 * βy)) +
      q * ((Y1 * a1H + Y2 * α) - (D1 * a1H + D2 * α)) = 0)
    (hH : D1 * a1H + D2 * α < Y1 * a1H + Y2 * α) : Y1 < D1 ∧ D2 < Y2 := by
  set u := Y1 - D1
  set v := Y2 - D2
  have hdH : 0 < u * a1H + v * α := by simp only [u, v]; linarith
  have hdL : u * a1L + v * βy < 0 := by
    have e : w * (u * a1L + v * βy) = -(q * (u * a1H + v * α)) := by
      simp only [u, v]; linarith
    by_contra hc
    nlinarith [not_lt.mp hc, mul_pos hq hdH]
  have hd : 0 < a1L * α - βy * a1H := by linarith
  have eu : u * (a1L * α - βy * a1H) = α * (u * a1L + v * βy) - βy * (u * a1H + v * α) := by
    ring
  have ev : v * (a1L * α - βy * a1H) = a1L * (u * a1H + v * α) - a1H * (u * a1L + v * βy) := by
    ring
  have hud : u * (a1L * α - βy * a1H) < 0 := by
    rw [eu]; nlinarith [mul_neg_of_pos_of_neg hα hdL, mul_pos hβy hdH]
  have hvd : 0 < v * (a1L * α - βy * a1H) := by
    rw [ev]; nlinarith [mul_neg_of_pos_of_neg ha1H hdL, mul_pos ha1L hdH]
  constructor
  · have : u < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.mp hc) hd.le
      linarith
    simp only [u] at this; linarith
  · have : 0 < v := by
      by_contra hc
      have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) hd.le
      linarith
    simp only [v] at this; linarith

/-- Feenstra, p. 385 and footnote 9, region `0¹S′Q′` of Figure 11.6: country 1 makes no good 1
but world consumption of it is positive, so it imports good 1 (its consumption `s¹Yʷ > 0`).
Its firms make `n_P` varieties at home and run headquarters for `n_H ≥ n_P` varieties; the
`N* = n_H − n_P` plants abroad use `L* = βȳN*` of country 2's unskilled labour. Then
`N* = L*/(βȳ)`, the headquarters services exported use `αN* = αL*/(βȳ)` of country 1's skilled
labour, and country 1's endowment is `n_P(βȳ, α) + (0, αN*)`: the vertical segment `C′V′` has
length `αN*`. -/
theorem vertical_hq_export {βy α nP nH s Yw : ℝ} (hβy : 0 < βy) (hs : 0 < s) (hYw : 0 < Yw) :
    (0 : ℝ) < s * Yw - 0 ∧ (βy * (nH - nP)) / βy = nH - nP ∧
      α * (nH - nP) = α * (βy * (nH - nP)) / βy ∧
      (0 : ℝ) • ![(0 : ℝ), 0] + nP • ![βy, 0] + nH • ![0, α] =
        nP • ![βy, α] + ![0, α * (nH - nP)] := by
  refine ⟨by simpa using mul_pos hs hYw, by field_simp, by field_simp, ?_⟩
  funext i
  fin_cases i
  · simp
  · simp; ring

/-- Feenstra, p. 385: the current account of country 1 in region `0¹S′Q′`. With factor prices
`w` (unskilled) and `q` (skilled), endowment `(L¹, H¹) = n_P(βȳ, α) + (0, αN*)`, zero profits
per variety (`p ȳ = wβȳ + qα`), and spending equal to income `wL¹ + qH¹`, the excess of spending
over the value `n_P p ȳ` of goods produced at home (its balance-of-trade deficit) equals the
"invisible export" `qαN*` of headquarters services. -/
theorem vertical_current_account {w q p ybar βy α nP Ns L1 H1 : ℝ}
    (hL : L1 = nP * βy) (hH : H1 = nP * α + α * Ns) (hzp : p * ybar = w * βy + q * α) :
    (w * L1 + q * H1) - nP * (p * ybar) = q * α * Ns := by
  rw [hL, hH, hzp]; ring

/-- Feenstra, footnote 7, p. 382: country `j` consumes `Dʲ = (d₁ʲ, (N¹ + N²)sʲ)`, its GDP share
of world varieties; with shares summing to one the countries' variety consumption adds up to
world varieties. -/
theorem footnote_11_7 {N1 N2 s1 s2 : ℝ} (hs : s1 + s2 = 1) :
    (N1 + N2) * s1 + (N1 + N2) * s2 = N1 + N2 := by
  rw [← mul_add, hs, mul_one]

/-- Non-vacuity: `a₁ = (2, 1)`, `(βȳ, α) = (1, 2)` (industry 1 unskilled intensive,
`1 · 1 < 2 · 2`), `Yʷ = Nʷ = 1`: the point `(1, 0)` is in the zonotope but not in the
parallelogram. -/
theorem vertical_instance :
    (1 : ℝ) • ![(1 : ℝ), 0] ∈ verticalZonotope 2 1 1 2 1 1 ∧
      (1 : ℝ) • ![(1 : ℝ), 0] ∉ fpeSet ((1 : ℝ) • ![2, 1]) ((1 : ℝ) • ![1, 2]) :=
  vertical_zonotope_strictly_larger (a1L := 2) (a1H := 1) (βy := 1) (α := 2)
    (Yw := 1) (Nw := 1) one_pos one_pos two_pos one_pos one_pos

/-- Non-vacuity of `vertical_trade_pattern`: `a₁ = (2, 1)`, `(βȳ, α) = (1, 2)`; production
`Y = (0, 1)` employs `V = (1, 2)`, consumption `D = (1/2, 1/2)` embodies `(3/2, 3/2)`, trade
balances at `w = q = 1` and `V_H = 2 > 3/2`: the country imports good 1 (`0 < 1/2`) and exports
varieties (`1/2 < 1`). -/
theorem vertical_trade_pattern_instance : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 :=
  vertical_trade_pattern (a1L := 2) (a1H := 1) (βy := 1) (α := 2) (w := 1) (q := 1)
    two_pos one_pos one_pos two_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num)

end Feenstra.Multinationals
