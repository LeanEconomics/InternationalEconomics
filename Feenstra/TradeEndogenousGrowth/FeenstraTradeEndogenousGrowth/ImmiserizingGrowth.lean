/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.Productivity

/-!
# Immiserizing growth (Feenstra, Ch. 10, pp. 343–348)

Two goods, the importable (good 2) is the numeraire, `p` is the relative price of the exportable
and `α` shifts the production possibilities frontier. Outputs `y₁(p, α)`, `y₂(p, α)` maximise
GDP `py₁ + y₂` at each price.

* (10.7), p. 343: `dG = y₁dp + (p dy₁/dα + dy₂/dα)dα`; the term in `dp` is `y₁` by the envelope
  argument `p ∂y₁/∂p + ∂y₂/∂p = 0` (`immiserizing_envelope`, `equation_10_7`).
* (10.8), p. 344: with quasi-linear welfare `W(p, G)`, `W_p = −c₁`, `W_G = 1`, along a price path
  `dW = (y₁ − c₁)dp + G_α dα` (`equation_10_8`); (10.9), the price fall that keeps welfare
  constant (`equation_10_9`).
* (10.10), p. 345: the equilibrium price change from `y₁ − c₁(p) = m₁*(p)` (`equation_10_10`).
* (10.11)–(10.12), p. 345: welfare falls iff (10.11) iff (10.12) (`equation_10_11`,
  `equation_10_12`).
* **Theorem (Bhagwati 1958)**, p. 346: immiserizing growth iff (10.12); it requires inelastic
  foreign demand or `dy₂/dα < 0` (`bhagwati`); the left side of (10.12) exceeds one iff
  `dy₂/dα < 0` (`bhagwati_lhs_gt_one_iff`); instances with inelastic and with elastic foreign
  demand (`bhagwati_inelastic_instance`, `bhagwati_elastic_instance`).
* A concrete immiserizing economy: endowment `y₁ = α`, `y₂ = 1`, utility `ln c₁ + c₂`, perfectly
  inelastic foreign demand `m₁* = 1`; welfare falls from `α = 3/2` to `α = 5/3`
  (`immiserizing_example_discrete`), and (10.8) and (10.10) apply with `dW/dα = −2`
  (`immiserizing_example`).
* (10.13), p. 346: the GDP function `G(pA₁, V) = max pA₁f₁(v₁) + f₂(v₂)` s.t. `v₁ + v₂ = V`
  (`findlayGrubertPPS`, `findlayGrubertGDP`); it is convex in `q = pA₁`
  (`findlayGrubertGDP_convexOn`); at a maximising output, `G′(q) = y₁` (Hotelling,
  `findlayGrubert_hotelling`).
* (10.14), p. 346: `y₁ = ∂G(pA₁)/∂p = G₁(pA₁, V)A₁` (`equation_10_14`).
* (10.15), p. 347 (Findlay–Grubert): `ŷ₁ = Â₁(1 + pA₁G₁₁/G₁) ≥ Â₁` (`equation_10_15`), using
  `G₁₁ ≥ 0` from convexity (`findlayGrubert_G11_nonneg`); `pA₁G₁₁/G₁` is the supply elasticity
  of good 1 (`findlayGrubert_supply_elasticity`); the instance `findlayGrubert_instance`
  (frontier `y₂ = 1 − y₁²/2`, `G(q) = q²/2 + 1`, elasticity `2`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology

/-- Feenstra, p. 343 (envelope step in (10.7)): if `y(p, α)` maximises `py₁ + y₂` over outputs
feasible at `α` (in particular over the outputs `y(p', α)` chosen at other prices), then
`p ∂y₁/∂p + ∂y₂/∂p = 0`. -/
theorem immiserizing_envelope {y1 y2 : ℝ × ℝ → ℝ} {D1 D2 : ℝ × ℝ →L[ℝ] ℝ} {p α : ℝ}
    (hmax : ∀ p' : ℝ, p * y1 (p', α) + y2 (p', α) ≤ p * y1 (p, α) + y2 (p, α))
    (h1 : HasFDerivAt y1 D1 (p, α)) (h2 : HasFDerivAt y2 D2 (p, α)) :
    p * D1 (1, 0) + D2 (1, 0) = 0 := by
  have hpath : HasDerivAt (fun p' : ℝ => ((p', α) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p α)
  have hd1 := h1.comp_hasDerivAt p hpath
  have hd2 := h2.comp_hasDerivAt p hpath
  have hd := (hd1.const_mul p).add hd2
  have hloc : IsLocalMax (fun p' : ℝ => p * y1 (p', α) + y2 (p', α)) p :=
    Filter.Eventually.of_forall hmax
  exact hloc.hasDerivAt_eq_zero hd

/-- Feenstra, (10.7), p. 343: the GDP function `G(p, α) = py₁ + y₂` has total differential
`dG = y₁dp + (p ∂y₁/∂α + ∂y₂/∂α)dα`. -/
theorem equation_10_7 {y1 y2 : ℝ × ℝ → ℝ} {D1 D2 : ℝ × ℝ →L[ℝ] ℝ} {p α : ℝ}
    (hmax : ∀ p' : ℝ, p * y1 (p', α) + y2 (p', α) ≤ p * y1 (p, α) + y2 (p, α))
    (h1 : HasFDerivAt y1 D1 (p, α)) (h2 : HasFDerivAt y2 D2 (p, α)) :
    ∃ DG : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun q : ℝ × ℝ => q.1 * y1 q + y2 q) DG (p, α) ∧
      ∀ dp dα : ℝ, DG (dp, dα) = y1 (p, α) * dp + (p * D1 (0, 1) + D2 (0, 1)) * dα := by
  have henv := immiserizing_envelope hmax h1 h2
  refine ⟨_, (hasFDerivAt_fst.mul h1).add h2, fun dp dα => ?_⟩
  have e1 := productivity_clm_apply D1 dp dα
  have e2 := productivity_clm_apply D2 dp dα
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, e1, e2]
  linear_combination dp * henv

/-- Feenstra, (10.8), p. 344: with social welfare `W(p, G)`, `∂W/∂p = −c₁` and `∂W/∂G = 1`, along
a price path `p = P(α)` welfare changes by `dW/dα = (y₁ − c₁)P′ + G_α`, where
`G_α = p ∂y₁/∂α + ∂y₂/∂α`. -/
theorem equation_10_8 {y1 y2 : ℝ × ℝ → ℝ} {D1 D2 DW : ℝ × ℝ →L[ℝ] ℝ} {W : ℝ × ℝ → ℝ}
    {P : ℝ → ℝ} {α P' c1 : ℝ}
    (hmax : ∀ p' : ℝ, P α * y1 (p', α) + y2 (p', α) ≤ P α * y1 (P α, α) + y2 (P α, α))
    (h1 : HasFDerivAt y1 D1 (P α, α)) (h2 : HasFDerivAt y2 D2 (P α, α))
    (hP : HasDerivAt P P' α)
    (hW : HasFDerivAt W DW (P α, P α * y1 (P α, α) + y2 (P α, α)))
    (hWp : DW (1, 0) = -c1) (hWG : DW (0, 1) = 1) :
    HasDerivAt (fun a => W (P a, P a * y1 (P a, a) + y2 (P a, a)))
      ((y1 (P α, α) - c1) * P' + (P α * D1 (0, 1) + D2 (0, 1))) α := by
  obtain ⟨DG, hG, hDG⟩ := equation_10_7 hmax h1 h2
  have hpath : HasDerivAt (fun a : ℝ => ((P a, a) : ℝ × ℝ)) (P', (1 : ℝ)) α :=
    hP.prodMk (hasDerivAt_id α)
  have hGp := hG.comp_hasDerivAt (f := fun a : ℝ => ((P a, a) : ℝ × ℝ)) α hpath
  have hq : HasDerivAt (fun a : ℝ => ((P a, P a * y1 (P a, a) + y2 (P a, a)) : ℝ × ℝ))
      (P', DG (P', 1)) α := hP.prodMk hGp
  have h := hW.comp_hasDerivAt α hq
  rw [productivity_clm_apply, hWp, hWG, hDG] at h
  convert h using 1
  · rfl
  · ring

/-- Feenstra, (10.9), p. 344: welfare is unchanged, `(y₁ − c₁)dp + G_α dα = 0`, iff the export
price falls by `dp = G_α dα/(c₁ − y₁)`. -/
theorem equation_10_9 {y1 c1 Ga dp dα : ℝ} (h : c1 ≠ y1) :
    (y1 - c1) * dp + Ga * dα = 0 ↔ dp = Ga * dα / (c1 - y1) := by
  have : c1 - y1 ≠ 0 := sub_ne_zero.mpr h
  rw [eq_div_iff this]
  constructor <;> intro h' <;> linarith

/-- Feenstra, (10.10), p. 345: if the export market clears, `y₁(P(a), a) − c₁(P(a)) = m₁*(P(a))`
for `a` near `α`, then the equilibrium price moves by
`P′ = (∂y₁/∂α)/[dm₁*/dp − (∂y₁/∂p − ∂c₁/∂p)]`. -/
theorem equation_10_10 {y1 : ℝ × ℝ → ℝ} {D1 : ℝ × ℝ →L[ℝ] ℝ} {c1 m P : ℝ → ℝ}
    {α P' c1' m' : ℝ} (h1 : HasFDerivAt y1 D1 (P α, α)) (hc : HasDerivAt c1 c1' (P α))
    (hm : HasDerivAt m m' (P α)) (hP : HasDerivAt P P' α)
    (hclear : (fun a => y1 (P a, a) - c1 (P a)) =ᶠ[𝓝 α] fun a => m (P a))
    (hden : m' - (D1 (1, 0) - c1') ≠ 0) :
    P' = D1 (0, 1) / (m' - (D1 (1, 0) - c1')) := by
  have hpath : HasDerivAt (fun a : ℝ => ((P a, a) : ℝ × ℝ)) (P', (1 : ℝ)) α :=
    hP.prodMk (hasDerivAt_id α)
  have hL := (h1.comp_hasDerivAt (f := fun a : ℝ => ((P a, a) : ℝ × ℝ)) α hpath).sub
    (hc.comp α hP)
  have hR := (hm.comp α hP).congr_of_eventuallyEq hclear
  have hu := hL.unique hR
  rw [productivity_clm_apply] at hu
  rw [eq_div_iff hden]
  linarith

/-- Feenstra, (10.11), p. 345: with `dp/dα = (dy₁/dα)/(dm₁*/dp − s)` from (10.10), where
`s = ∂y₁/∂p − ∂c₁/∂p` and the denominator is negative, welfare falls,
`(y₁ − c₁)dp/dα + G_α < 0`, iff `(dy₁/dα)(y₁ − c₁) > G_α(s − dm₁*/dp)`. -/
theorem equation_10_11 {x y1a Ga s mp P' : ℝ} (hden : mp - s < 0) (hP : P' = y1a / (mp - s)) :
    x * P' + Ga < 0 ↔ Ga * (s - mp) < y1a * x := by
  rw [hP, mul_div_assoc', div_add' _ _ _ hden.ne, div_lt_iff_of_neg hden, zero_mul]
  constructor <;> intro h <;> linarith

/-- Feenstra, (10.12), p. 345: dividing (10.11) by `(y₁ − c₁)G_α`, with `x = y₁ − c₁ = m₁* > 0`
and `G_α = p dy₁/dα + dy₂/dα > 0`, the condition is
`p y₁′/(p y₁′ + y₂′) > s p/x + (−(dm₁*/dp) p/x)`: export-supply elasticity plus the foreign
import-demand elasticity. -/
theorem equation_10_12 {p x y1a y2a s mp : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hGa : 0 < p * y1a + y2a) :
    (p * y1a + y2a) * (s - mp) < y1a * x ↔
      s * p / x + -mp * p / x < p * y1a / (p * y1a + y2a) := by
  rw [← add_div, div_lt_div_iff₀ hx hGa]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Feenstra, Theorem (Bhagwati 1958), p. 346**: with `x = y₁ − c₁ > 0`, `G_α > 0`,
export-supply slope `s ≥ 0` and `dm₁*/dp − s < 0`, growth lowers welfare iff (10.12)
holds; and it is necessary that either foreign import demand is inelastic,
`ε* = −(dm₁*/dp)p/m₁* < 1`, or growth lowers the output of the importable, `dy₂/dα < 0`. -/
theorem bhagwati {p x y1a y2a s mp P' : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hGa : 0 < p * y1a + y2a) (hs : 0 ≤ s) (hden : mp - s < 0) (hP : P' = y1a / (mp - s)) :
    (x * P' + (p * y1a + y2a) < 0 ↔ s * p / x + -mp * p / x < p * y1a / (p * y1a + y2a)) ∧
      (x * P' + (p * y1a + y2a) < 0 → -mp * p / x < 1 ∨ y2a < 0) := by
  have hiff : x * P' + (p * y1a + y2a) < 0 ↔
      s * p / x + -mp * p / x < p * y1a / (p * y1a + y2a) :=
    (equation_10_11 hden hP).trans (equation_10_12 hp hx hGa)
  refine ⟨hiff, fun hW => ?_⟩
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h12 := hiff.mp hW
  have hl : p * y1a / (p * y1a + y2a) ≤ 1 := by
    rw [div_le_one hGa]; linarith [hcon.2]
  have hsp : 0 ≤ s * p / x := div_nonneg (mul_nonneg hs hp.le) hx.le
  linarith [hcon.1]

/-- Feenstra, p. 346: the left side of (10.12) exceeds one iff `dy₂/dα < 0`. -/
theorem bhagwati_lhs_gt_one_iff {p y1a y2a : ℝ} (hGa : 0 < p * y1a + y2a) :
    1 < p * y1a / (p * y1a + y2a) ↔ y2a < 0 := by
  rw [one_lt_div hGa]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 345: with inelastic foreign demand (`ε* = 1/4`) immiserizing growth occurs even
though the left side of (10.12) is `1/2 < 1` (`p = 1`, `dy₁/dα = dy₂/dα = 1`, `x = 1`, `s = 0`,
`dm₁*/dp = −1/4`). -/
theorem bhagwati_inelastic_instance :
    let P' : ℝ := 1 / (-(1 / 4 : ℝ) - 0)
    1 * P' + (1 * 1 + 1) < 0 ∧ -(-(1 / 4 : ℝ)) * 1 / 1 < 1 ∧
      (1 : ℝ) * 1 / (1 * 1 + 1) < 1 := by
  norm_num

/-- Feenstra, p. 346: with elastic foreign demand (`ε* = 2`) immiserizing growth needs
`dy₂/dα < 0`; here `dy₂/dα = −9/10` and welfare falls (`p = 1`, `dy₁/dα = 1`, `x = 1`, `s = 0`,
`dm₁*/dp = −2`). -/
theorem bhagwati_elastic_instance :
    let P' : ℝ := 1 / (-(2 : ℝ) - 0)
    1 * P' + (1 * 1 + -(9 / 10 : ℝ)) < 0 ∧ 1 < -(-(2 : ℝ)) * 1 / 1 := by
  norm_num

/-- Welfare `W(p, G) = −ln p + G − 1` of the quasi-linear utility `ln c₁ + c₂` (demand
`c₁ = 1/p`) in the immiserizing example. -/
noncomputable def immiserizingWelfare (q : ℝ × ℝ) : ℝ := -Real.log q.1 + q.2 - 1

/-- The equilibrium export price `P(α) = 1/(α − 1)` in the immiserizing example (endowment
`y₁ = α`, `y₂ = 1`, demand `c₁ = 1/p`, foreign demand `m₁* = 1`). -/
noncomputable def immiserizingPrice (a : ℝ) : ℝ := (a - 1)⁻¹

/-- Feenstra, p. 343 (immiserizing growth, a concrete economy): with endowments `y₁ = α`,
`y₂ = 1`, demand `c₁ = 1/p` and perfectly inelastic foreign demand `m₁* = 1`, the market clears
at `P(α) = 1/(α − 1)`, and welfare falls when `α` grows from `3/2` to `5/3`. -/
theorem immiserizing_example_discrete :
    (∀ a : ℝ, 1 < a → a - (immiserizingPrice a)⁻¹ = 1) ∧
      immiserizingWelfare (immiserizingPrice (5 / 3), immiserizingPrice (5 / 3) * (5 / 3) + 1) <
        immiserizingWelfare
          (immiserizingPrice (3 / 2), immiserizingPrice (3 / 2) * (3 / 2) + 1) := by
  refine ⟨fun a _ => by simp [immiserizingPrice], ?_⟩
  simp only [immiserizingWelfare, immiserizingPrice]
  norm_num
  have h1 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have h43 : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast; ring
  rw [h1]
  linarith

/-- Feenstra, (10.8) and (10.10) in the concrete immiserizing economy at `α = 3/2` (`p = 2`):
the price falls at rate `P′ = −4`, which is (10.10) with `∂y₁/∂α = 1`, `∂y₁/∂p = 0`,
`∂c₁/∂p = −1/4`, `dm₁*/dp = 0`; and welfare changes at `dW/dα = (y₁ − c₁)P′ + G_α
= 1·(−4) + 2 = −2 < 0`. -/
theorem immiserizing_example :
    HasDerivAt immiserizingPrice (-4) (3 / 2) ∧
      (-4 : ℝ) = 1 / (0 - (0 - (-(1 / 4 : ℝ)))) ∧
      HasDerivAt (fun a => immiserizingWelfare (immiserizingPrice a,
        immiserizingPrice a * (fun q : ℝ × ℝ => q.2) (immiserizingPrice a, a) +
          (fun _ : ℝ × ℝ => (1 : ℝ)) (immiserizingPrice a, a))) (-2) (3 / 2) := by
  have hP : HasDerivAt immiserizingPrice (-4) (3 / 2) := by
    have h := ((hasDerivAt_id' (3 / 2 : ℝ)).sub_const 1).inv (by norm_num)
    unfold immiserizingPrice
    convert h using 1; norm_num
  have hP2 : immiserizingPrice (3 / 2) = 2 := by norm_num [immiserizingPrice]
  refine ⟨hP, by norm_num, ?_⟩
  have hW : HasFDerivAt immiserizingWelfare
      (-((immiserizingPrice (3 / 2))⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ContinuousLinearMap.snd ℝ ℝ ℝ)
      (immiserizingPrice (3 / 2), immiserizingPrice (3 / 2) * (fun q : ℝ × ℝ => q.2)
        (immiserizingPrice (3 / 2), 3 / 2) + (fun _ : ℝ × ℝ => (1 : ℝ))
          (immiserizingPrice (3 / 2), 3 / 2)) := by
    have hl := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := (immiserizingPrice (3 / 2), immiserizingPrice (3 / 2) * (3 / 2) + 1))).log
      (by rw [hP2]; norm_num)
    exact (hl.neg.add hasFDerivAt_snd).sub_const 1
  have h := equation_10_8 (y1 := fun q : ℝ × ℝ => q.2) (y2 := fun _ : ℝ × ℝ => (1 : ℝ))
    (D1 := ContinuousLinearMap.snd ℝ ℝ ℝ) (D2 := 0) (c1 := (immiserizingPrice (3 / 2))⁻¹)
    (fun _ => le_rfl) hasFDerivAt_snd (hasFDerivAt_const _ _) hP hW (by simp) (by simp)
  convert h using 1
  rw [hP2]
  norm_num

/-- Feenstra, (10.13), p. 346: the production possibilities set `{(f₁(v₁), f₂(v₂)) : v₁, v₂ ≥ 0,
v₁ + v₂ = V}` before the Hicks-neutral factor `A₁` multiplies good 1. -/
def findlayGrubertPPS {n : ℕ} (f1 f2 : (Fin n → ℝ) → ℝ) (V : Fin n → ℝ) : Set (ℝ × ℝ) :=
  {y | ∃ v1 v2 : Fin n → ℝ, 0 ≤ v1 ∧ 0 ≤ v2 ∧ v1 + v2 = V ∧ y = (f1 v1, f2 v2)}

/-- Feenstra, (10.13), p. 346: the GDP function `G(q) = sup {q y₁ + y₂ : y ∈ S}`, evaluated at
`q = pA₁` (good 2 the numeraire); with `S = findlayGrubertPPS f₁ f₂ V` it is
`G(pA₁, V) = max pA₁f₁(v₁) + f₂(v₂)` subject to `v₁ + v₂ = V`. -/
noncomputable def findlayGrubertGDP (S : Set (ℝ × ℝ)) (q : ℝ) : ℝ :=
  sSup ((fun y : ℝ × ℝ => q * y.1 + y.2) '' S)

/-- Feenstra, (10.13), p. 346: `G(pA₁, V)` is the supremum of `pA₁f₁(v₁) + f₂(v₂)` over feasible
factor allocations. -/
theorem equation_10_13 {n : ℕ} (f1 f2 : (Fin n → ℝ) → ℝ) (V : Fin n → ℝ) (p A1 : ℝ) :
    findlayGrubertGDP (findlayGrubertPPS f1 f2 V) (p * A1) =
      sSup ((fun v : (Fin n → ℝ) × (Fin n → ℝ) => p * A1 * f1 v.1 + f2 v.2) ''
        {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 = V}) := by
  unfold findlayGrubertGDP findlayGrubertPPS
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨v1, v2, h1, h2, h3, rfl⟩, rfl⟩
    exact ⟨(v1, v2), ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(f1 v.1, f2 v.2), ⟨v.1, v.2, h1, h2, h3, rfl⟩, rfl⟩

/-- Feenstra, p. 347: the GDP function is convex in prices (a supremum of linear functions of
`q`), when the production set is nonempty and revenue is bounded at every price. -/
theorem findlayGrubertGDP_convexOn {S : Set (ℝ × ℝ)} (hne : S.Nonempty)
    (hbdd : ∀ q, BddAbove ((fun y : ℝ × ℝ => q * y.1 + y.2) '' S)) :
    ConvexOn ℝ univ (findlayGrubertGDP S) := by
  refine ⟨convex_univ, fun q1 _ q2 _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, findlayGrubertGDP]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  change (a * q1 + b * q2) * y.1 + y.2 ≤ _
  have e1 : q1 * y.1 + y.2 ≤ sSup ((fun y : ℝ × ℝ => q1 * y.1 + y.2) '' S) :=
    le_csSup (hbdd q1) ⟨y, hy, rfl⟩
  have e2 : q2 * y.1 + y.2 ≤ sSup ((fun y : ℝ × ℝ => q2 * y.1 + y.2) '' S) :=
    le_csSup (hbdd q2) ⟨y, hy, rfl⟩
  have : (a * q1 + b * q2) * y.1 + y.2 = a * (q1 * y.1 + y.2) + b * (q2 * y.1 + y.2) := by
    linear_combination (-y.2) * hab
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left e1 ha, mul_le_mul_of_nonneg_left e2 hb]

/-- Feenstra, p. 346 (Hotelling's lemma, from Ch. 1): if `y* ∈ S` maximises `q y₁ + y₂` at `q`
and the GDP function is differentiable there with derivative `G₁`, then `G₁ = y₁*`. -/
theorem findlayGrubert_hotelling {S : Set (ℝ × ℝ)} {q G1 : ℝ} {y : ℝ × ℝ} (hy : y ∈ S)
    (hbdd : ∀ q, BddAbove ((fun y : ℝ × ℝ => q * y.1 + y.2) '' S))
    (hmax : findlayGrubertGDP S q = q * y.1 + y.2)
    (hG : HasDerivAt (findlayGrubertGDP S) G1 q) : G1 = y.1 := by
  have hmin : IsLocalMin (fun q' => findlayGrubertGDP S q' - (q' * y.1 + y.2)) q := by
    refine Filter.Eventually.of_forall fun q' => ?_
    have : q' * y.1 + y.2 ≤ findlayGrubertGDP S q' := le_csSup (hbdd q') ⟨y, hy, rfl⟩
    simp only [hmax, sub_self]
    linarith
  have hd := hG.sub (((hasDerivAt_id q).mul_const y.1).add_const y.2)
  have := hmin.hasDerivAt_eq_zero hd
  simp only [one_mul] at this
  linarith

/-- Feenstra, (10.14), p. 346: since `p` enters `G(pA₁, V)` only through `pA₁`,
`y₁ = ∂G/∂p = G₁(pA₁, V)A₁`. -/
theorem equation_10_14 {G : ℝ → ℝ} {G1 p A1 : ℝ} (hG : HasDerivAt G G1 (p * A1)) :
    HasDerivAt (fun p' => G (p' * A1)) (G1 * A1) p := by
  have h := hG.scomp p (hasDerivAt_mul_const A1)
  rw [smul_eq_mul, mul_comm] at h
  exact h

/-- Feenstra, p. 347: the GDP function is convex in its price argument, so `G₁₁ ≥ 0`. -/
theorem findlayGrubert_G11_nonneg {G G1 : ℝ → ℝ} {G11 q : ℝ} (hconv : ConvexOn ℝ univ G)
    (hG : ∀ x, HasDerivAt G (G1 x) x) (hG11 : HasDerivAt G1 G11 q) : 0 ≤ G11 := by
  have hmono := hconv.monotoneOn_deriv fun x _ => (hG x).differentiableAt
  have hd : deriv G = G1 := funext fun x => (hG x).deriv
  rw [hd] at hmono
  exact hG11.nonneg_of_monotone fun a b hab => hmono (mem_univ a) (mem_univ b) hab

/-- **Feenstra, (10.15), p. 347 (Findlay–Grubert 1959)**: at constant prices, Hicks-neutral
progress in good 1 raises its output `y₁(A₁) = A₁G₁(pA₁)` with elasticity
`(dy₁/dA₁)(A₁/y₁) = 1 + pA₁G₁₁/G₁ ≥ 1`, i.e. `ŷ₁ = Â₁(1 + pA₁G₁₁/G₁) ≥ Â₁` (for `Â₁ ≥ 0`). -/
theorem equation_10_15 {G G1 : ℝ → ℝ} {G11 p A1 Ah : ℝ} (hconv : ConvexOn ℝ univ G)
    (hG : ∀ x, HasDerivAt G (G1 x) x) (hG11 : HasDerivAt G1 G11 (p * A1)) (hp : 0 < p)
    (hA : 0 < A1) (hG1 : 0 < G1 (p * A1)) (hAh : 0 ≤ Ah) :
    HasDerivAt (fun A => A * G1 (p * A)) (G1 (p * A1) + A1 * (G11 * p)) A1 ∧
      (G1 (p * A1) + A1 * (G11 * p)) * (A1 / (A1 * G1 (p * A1))) =
        1 + p * A1 * G11 / G1 (p * A1) ∧
      Ah ≤ Ah * (1 + p * A1 * G11 / G1 (p * A1)) := by
  have hnn := findlayGrubert_G11_nonneg hconv hG hG11
  have hc : HasDerivAt (fun A => G1 (p * A)) (G11 * p) A1 := by
    have h := hG11.scomp A1 ((hasDerivAt_id A1).const_mul p)
    rw [smul_eq_mul, mul_one, mul_comm] at h
    exact h
  have hm := (hasDerivAt_id' A1).mul hc
  rw [one_mul] at hm
  refine ⟨hm, ?_, ?_⟩
  · field_simp
  · have : 0 ≤ p * A1 * G11 / G1 (p * A1) := by positivity
    nlinarith

/-- Feenstra, p. 347: `pA₁G₁₁/G₁` is the price elasticity of supply of good 1,
`(∂y₁/∂p)(p/y₁)` with `y₁ = A₁G₁(pA₁)`, and it is nonnegative. -/
theorem findlayGrubert_supply_elasticity {G G1 : ℝ → ℝ} {G11 p A1 : ℝ}
    (hconv : ConvexOn ℝ univ G) (hG : ∀ x, HasDerivAt G (G1 x) x)
    (hG11 : HasDerivAt G1 G11 (p * A1)) (hp : 0 < p) (hA : 0 < A1) (hG1 : 0 < G1 (p * A1)) :
    HasDerivAt (fun p' => A1 * G1 (p' * A1)) (A1 * (G11 * A1)) p ∧
      A1 * (G11 * A1) * (p / (A1 * G1 (p * A1))) = p * A1 * G11 / G1 (p * A1) ∧
      0 ≤ p * A1 * G11 / G1 (p * A1) := by
  have hnn := findlayGrubert_G11_nonneg hconv hG hG11
  refine ⟨(equation_10_14 hG11).const_mul A1, by field_simp, by positivity⟩

/-- The production set of the Findlay–Grubert instance: the frontier `y₂ = 1 − y₁²/2`. -/
def findlayGrubertExampleSet : Set (ℝ × ℝ) := {y | y.2 = 1 - y.1 ^ 2 / 2}

/-- Revenue on the instance frontier is at most `q²/2 + 1`, with equality at `y₁ = q`. -/
theorem findlayGrubert_example_gdp (q : ℝ) :
    findlayGrubertGDP findlayGrubertExampleSet q = q ^ 2 / 2 + 1 := by
  refine IsGreatest.csSup_eq ⟨⟨(q, 1 - q ^ 2 / 2), rfl, by ring⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simp only [findlayGrubertExampleSet, mem_ofPred_eq] at hy
  change q * y.1 + y.2 ≤ _
  rw [hy]
  nlinarith [sq_nonneg (y.1 - q)]

/-- Non-vacuity of (10.15): for the frontier `y₂ = 1 − y₁²/2` the GDP function is
`G(q) = q²/2 + 1`, convex by `findlayGrubertGDP_convexOn`, with `G₁(q) = q`, `G₁₁ = 1`; at
`p = A₁ = 1` the output elasticity `1 + pA₁G₁₁/G₁` is `2 > 1`. -/
theorem findlayGrubert_instance :
    ConvexOn ℝ univ (findlayGrubertGDP findlayGrubertExampleSet) ∧
      (∀ x, HasDerivAt (findlayGrubertGDP findlayGrubertExampleSet) x x) ∧
      1 + 1 * 1 * 1 / (1 * 1 : ℝ) = 2 := by
  have hbdd : ∀ q, BddAbove ((fun y : ℝ × ℝ => q * y.1 + y.2) '' findlayGrubertExampleSet) := by
    intro q
    refine ⟨q ^ 2 / 2 + 1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [findlayGrubertExampleSet, mem_ofPred_eq] at hy
    change q * y.1 + y.2 ≤ _
    rw [hy]
    nlinarith [sq_nonneg (y.1 - q)]
  refine ⟨findlayGrubertGDP_convexOn ⟨(0, 1), by simp [findlayGrubertExampleSet]⟩ hbdd,
    fun x => ?_, by norm_num⟩
  have hfun : findlayGrubertGDP findlayGrubertExampleSet = fun q => q ^ 2 / 2 + 1 :=
    funext findlayGrubert_example_gdp
  rw [hfun]
  have h := ((hasDerivAt_pow 2 x).div_const 2).add_const 1
  convert h using 1
  push_cast; ring

end Feenstra.TradeEndogenousGrowth
