import Mathlib
import FeenstraGravityIncreasingReturns.CESMonopolisticCompetition
import FeenstraTwoSectorModels.JonesAlgebra
import FeenstraIndexNumbers.TranslogCCD
import FeenstraGravityIncreasingReturns.BorderEffects
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Measurement of productivity (Feenstra, Ch. 10, pp. 339–343)

Output `yᵢ = Aᵢ f(Lᵢ, Kᵢ)`, with `ẑ = ż/z` the growth rate of any variable.

* (10.1), p. 339: by the chain rule, `ẏ = Ȧf + A(f_L L̇ + f_K K̇)` (`productivity_hasDerivAt`),
  so `ŷ = Â + (f_L L/f)L̂ + (f_K K/f)K̂` (`equation_10_1`).
* (10.1′), p. 340 (printed as a second "(10.1)"): under perfect competition the output
  elasticities are the revenue shares, under constant returns `θ_K = 1 − θ_L`, and the Solow
  residual `TFP = ŷ − [θ_L L̂ + (1 − θ_L)K̂]` equals `Â` (`equation_10_1_prime`).
* p. 340, footnote 4: homogeneity of degree `µ` gives Euler's identity
  `µ f = f_L L + f_K K` (`productivity_euler`, with the instance `productivity_euler_instance`).
* (10.2), p. 340: `ŷ = Â + (f_L L/f)(L̂ − K̂) + µK̂` (`equation_10_2`).
* (10.3)–(10.4), p. 341: the markup condition `p(1 − 1/η)Af_L = w` gives the real wage
  (`equation_10_3`) and `θ_L = [(η−1)/η] f_L L/f` (`equation_10_4`).
* (10.5), p. 341: `ŷ = Â + [η/(η−1)]θ_L(L̂ − K̂) + µK̂` (`equation_10_5`); footnote 5:
  `TFP = Â + θ_L(L̂ − K̂)/(η − 1) + (µ − 1)K̂` (`equation_10_5_footnote_5`).
* (10.6), p. 342: with the capital share also observed, `ŷ = Â + [η/(η−1)](θ_L L̂ + θ_K K̂)`
  (`equation_10_6`).
* p. 342, footnote 7: under zero profits `θ_L + θ_K = 1`, `µ = η/(η−1)`, and (10.5) and (10.6)
  give the same `ŷ` (`equation_10_6_footnote_7`).
* p. 342: Harrison's coefficient `β₁ = −0.25` and a rise in import penetration from 0 to 50% cut
  the price–cost ratio by `0.125` (the "12%") (`productivity_harrison_arithmetic`).
-/

namespace Feenstra.TradeEndogenousGrowth

/-- The derivative of `D` along `(a, b)` splits into the two partial derivatives. -/
theorem productivity_clm_apply (D : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = D (1, 0) * a + D (0, 1) * b := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Feenstra, p. 339 (total differentiation before (10.1)): for `y(t) = A(t) f(L(t), K(t))`,
`ẏ = Ȧ f + A (f_L L̇ + f_K K̇)`, where `f_L = D(1,0)` and `f_K = D(0,1)` are the partial
derivatives of `f` at `(L, K)`. -/
theorem productivity_hasDerivAt {A L K : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {t A' L' K' : ℝ} (hA : HasDerivAt A A' t) (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t)
    (hf : HasFDerivAt f D (L t, K t)) :
    HasDerivAt (fun s => A s * f (L s, K s))
      (A' * f (L t, K t) + A t * (D (1, 0) * L' + D (0, 1) * K')) t := by
  have hc : HasDerivAt (fun s => f (L s, K s)) (D (L', K')) t :=
    hf.comp_hasDerivAt (f := fun s => (L s, K s)) t (hL.prodMk hK)
  rw [productivity_clm_apply] at hc
  exact hA.mul hc

/-- Feenstra, (10.1), p. 339: output growth is productivity growth plus the input growth rates
weighted by the output elasticities, `ŷ = Â + (f_L L/f)L̂ + (f_K K/f)K̂`. -/
theorem equation_10_1 {A L K : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {t A' L' K' : ℝ} (hA : HasDerivAt A A' t) (hL : HasDerivAt L L' t) (hK : HasDerivAt K K' t)
    (hf : HasFDerivAt f D (L t, K t)) (hA0 : A t ≠ 0) (hf0 : f (L t, K t) ≠ 0)
    (hL0 : L t ≠ 0) (hK0 : K t ≠ 0) :
    ∃ y', HasDerivAt (fun s => A s * f (L s, K s)) y' t ∧
      y' / (A t * f (L t, K t)) = A' / A t + D (1, 0) * L t / f (L t, K t) * (L' / L t) +
        D (0, 1) * K t / f (L t, K t) * (K' / K t) := by
  refine ⟨_, productivity_hasDerivAt hA hL hK hf, ?_⟩
  field_simp
  ring

/-- Feenstra, (10.1′), p. 340 (the TFP definition, printed as a second "(10.1)"): if marginal
products equal real factor prices, `Af_L = w/p` and `Af_K = r/p`, the output elasticities equal
the revenue shares `θ_L = wL/(py)`, `θ_K = rK/(py)` with `y = Af`; under constant returns,
`f_L L + f_K K = f`, `θ_K = 1 − θ_L`; and then the Solow residual
`ŷ − [θ_L L̂ + (1 − θ_L)K̂]` equals `Â`. -/
theorem productivity_competitive_shares {A f fL fK L K w r p : ℝ} (hA : A ≠ 0) (hf : f ≠ 0)
    (hp : p ≠ 0) (hwL : A * fL = w / p) (hrK : A * fK = r / p) :
    fL * L / f = w * L / (p * (A * f)) ∧ fK * K / f = r * K / (p * (A * f)) := by
  have hw : w = p * A * fL := by field_simp at hwL; linarith
  have hr : r = p * A * fK := by field_simp at hrK; linarith
  subst hw hr
  constructor <;> field_simp

/-- Feenstra, (10.1′), p. 340: under perfect competition and constant returns to scale the
Solow residual `TFP = ŷ − [θ_L L̂ + (1−θ_L)K̂]` measures technical progress `Â`; along the way
the capital share is `θ_K = 1 − θ_L`. -/
theorem equation_10_1_prime {A f fL fK L K w r p yh Ah Lh Kh : ℝ} (hA : A ≠ 0) (hf : f ≠ 0)
    (hp : p ≠ 0) (hwL : A * fL = w / p) (hrK : A * fK = r / p) (hcrs : fL * L + fK * K = f)
    (hy : yh = Ah + fL * L / f * Lh + fK * K / f * Kh) :
    r * K / (p * (A * f)) = 1 - w * L / (p * (A * f)) ∧
      yh - (w * L / (p * (A * f)) * Lh + (1 - w * L / (p * (A * f))) * Kh) = Ah := by
  obtain ⟨h1, h2⟩ := productivity_competitive_shares (L := L) (K := K) hA hf hp hwL hrK
  have hsum : fL * L / f + fK * K / f = 1 := by
    rw [← add_div, hcrs, div_self hf]
  have hK' : r * K / (p * (A * f)) = 1 - w * L / (p * (A * f)) := by
    rw [← h1, ← h2]; linarith
  refine ⟨hK', ?_⟩
  rw [← hK', ← h1, ← h2, hy]
  ring

/-- Feenstra, p. 340, footnote 4 (Euler's theorem, Problem 1.2): if `f(s·x) = s^µ f(x)` for all
`s > 0` and `f` is differentiable at `x = (L, K)`, then `f_L L + f_K K = µ f(L, K)`. -/
theorem productivity_euler {f : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {μ : ℝ} {x : ℝ × ℝ}
    (hhom : ∀ s : ℝ, 0 < s → f (s • x) = s ^ μ * f x) (hf : HasFDerivAt f D x) :
    D (1, 0) * x.1 + D (0, 1) * x.2 = μ * f x := by
  have hline : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun s : ℝ => f (s • x)) (D x) 1 := by
    have hf' : HasFDerivAt f D ((fun s : ℝ => s • x) 1) := by simpa using hf
    have := (hf'.comp (1 : ℝ) hline.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s : ℝ => s ^ μ * f x) (μ * f x) 1 := by
    have := (Real.hasDerivAt_rpow_const (x := 1) (p := μ) (Or.inl one_ne_zero)).mul_const (f x)
    simpa using this
  have hev : (fun s : ℝ => f (s • x)) =ᶠ[nhds 1] fun s => s ^ μ * f x := by
    filter_upwards [lt_mem_nhds one_pos] with s hs using hhom s hs
  have h3 := h1.congr_of_eventuallyEq hev.symm
  have hD := productivity_clm_apply D x.1 x.2
  rw [Prod.mk.eta] at hD
  rw [h2.unique h3, hD]

/-- Non-vacuity of `productivity_euler`: `f(L, K) = LK` is homogeneous of degree 2, and
`f_L L + f_K K = 2LK`. -/
theorem productivity_euler_instance (L K : ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun x : ℝ × ℝ => x.1 * x.2) D (L, K) ∧
      (∀ s : ℝ, 0 < s → (fun x : ℝ × ℝ => x.1 * x.2) (s • (L, K)) =
        s ^ (2 : ℝ) * (fun x : ℝ × ℝ => x.1 * x.2) (L, K)) ∧
      D (1, 0) * L + D (0, 1) * K = 2 * (L * K) := by
  refine ⟨_, hasFDerivAt_fst.mul hasFDerivAt_snd, fun s _ => ?_, ?_⟩
  · simp only [Prod.smul_mk, smul_eq_mul, Real.rpow_two]
    ring
  · have := productivity_euler (f := fun x : ℝ × ℝ => x.1 * x.2) (μ := 2) (x := (L, K))
      (fun s _ => by simp only [Prod.smul_mk, smul_eq_mul, Real.rpow_two]; ring)
      (hasFDerivAt_fst.mul hasFDerivAt_snd)
    simpa using this

/-- Feenstra, (10.2), p. 340: with `µ f = f_L L + f_K K` (degree-`µ` homogeneity),
`ŷ = Â + (f_L L/f)(L̂ − K̂) + µK̂`. -/
theorem equation_10_2 {f fL fK L K μ yh Ah Lh Kh : ℝ} (hf : f ≠ 0)
    (heuler : μ * f = fL * L + fK * K) (hy : yh = Ah + fL * L / f * Lh + fK * K / f * Kh) :
    yh = Ah + fL * L / f * (Lh - Kh) + μ * Kh := by
  have hK : fK * K / f = μ - fL * L / f := by
    field_simp; linarith
  rw [hy, hK]
  ring

/-- Feenstra, (10.3), p. 341: the hiring condition `p(1 − 1/η)Af_L = w` gives the real wage
`w/p = [(η−1)/η]Af_L`. -/
theorem equation_10_3 {p η A fL w : ℝ} (hp : p ≠ 0) (hη : η ≠ 0)
    (h : p * (1 - 1 / η) * A * fL = w) : w / p = (η - 1) / η * A * fL := by
  rw [← h]; field_simp

/-- Feenstra, (10.4), p. 341: under (10.3) the labour share of revenue is
`θ_L = wL/(py) = [(η−1)/η] f_L L/f` when `y = Af`; so it understates the output elasticity
`f_L L/f` when `η > 1`. -/
theorem equation_10_4 {p η A f fL L w : ℝ} (hp : p ≠ 0) (hη : η ≠ 0) (hA : A ≠ 0) (hf : f ≠ 0)
    (h : p * (1 - 1 / η) * A * fL = w) :
    w * L / (p * (A * f)) = (η - 1) / η * (fL * L / f) := by
  rw [← h]; field_simp

/-- Feenstra, (10.4), p. 341: the labour share is below the output elasticity when `η > 1` and
`f_L L/f > 0`. -/
theorem equation_10_4_understates {η e : ℝ} (hη : 1 < η) (he : 0 < e) : (η - 1) / η * e < e := by
  have : (η - 1) / η < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- Feenstra, (10.5), p. 341: substituting (10.4) into (10.2),
`ŷ = Â + [η/(η−1)]θ_L(L̂ − K̂) + µK̂`. -/
theorem equation_10_5 {p η A f fL fK L K w μ yh Ah Lh Kh : ℝ} (hp : p ≠ 0) (hη : η ≠ 0)
    (hη1 : η ≠ 1) (hA : A ≠ 0) (hf : f ≠ 0) (h : p * (1 - 1 / η) * A * fL = w)
    (heuler : μ * f = fL * L + fK * K) (hy : yh = Ah + fL * L / f * Lh + fK * K / f * Kh) :
    yh = Ah + η / (η - 1) * (w * L / (p * (A * f))) * (Lh - Kh) + μ * Kh := by
  rw [equation_10_2 hf heuler hy, equation_10_4 hp hη hA hf h]
  have : η - 1 ≠ 0 := sub_ne_zero.mpr hη1
  field_simp

/-- Feenstra, (10.5), p. 341, footnote 5: subtracting `θ_L L̂ + (1 − θ_L)K̂` from (10.5),
`TFP = Â + θ_L(L̂ − K̂)/(η − 1) + (µ − 1)K̂`. -/
theorem equation_10_5_footnote_5 {η θL μ yh Ah Lh Kh : ℝ} (hη1 : η ≠ 1)
    (h : yh = Ah + η / (η - 1) * θL * (Lh - Kh) + μ * Kh) :
    yh - (θL * Lh + (1 - θL) * Kh) = Ah + θL * (Lh - Kh) / (η - 1) + (μ - 1) * Kh := by
  have : η - 1 ≠ 0 := sub_ne_zero.mpr hη1
  rw [h]; field_simp; ring

/-- Feenstra, (10.6), p. 342: with also `p(1 − 1/η)Af_K = r`, so
`θ_K = [(η−1)/η] f_K K/f`, (10.1) becomes `ŷ = Â + [η/(η−1)](θ_L L̂ + θ_K K̂)`. -/
theorem equation_10_6 {p η A f fL fK L K w r yh Ah Lh Kh : ℝ} (hp : p ≠ 0) (hη : η ≠ 0)
    (hη1 : η ≠ 1) (hA : A ≠ 0) (hf : f ≠ 0) (hw : p * (1 - 1 / η) * A * fL = w)
    (hr : p * (1 - 1 / η) * A * fK = r) (hy : yh = Ah + fL * L / f * Lh + fK * K / f * Kh) :
    yh = Ah + η / (η - 1) * (w * L / (p * (A * f)) * Lh + r * K / (p * (A * f)) * Kh) := by
  rw [hy, equation_10_4 hp hη hA hf hw, equation_10_4 hp hη hA hf hr]
  have : η - 1 ≠ 0 := sub_ne_zero.mpr hη1
  field_simp
  ring

/-- Feenstra, p. 342, footnote 7: under zero profits `py = wL + rK` (with both markup conditions
and Euler's identity `µf = f_L L + f_K K`), the shares sum to one, returns to scale equal the
markup, `µ = η/(η−1)`, and (10.5) and (10.6) give the same output growth. -/
theorem equation_10_6_footnote_7 {p η A f fL fK L K w r μ Ah Lh Kh : ℝ} (hp : p ≠ 0)
    (hη : η ≠ 0) (hη1 : η ≠ 1) (hA : A ≠ 0) (hf : f ≠ 0) (hw : p * (1 - 1 / η) * A * fL = w)
    (hr : p * (1 - 1 / η) * A * fK = r) (heuler : μ * f = fL * L + fK * K)
    (hzero : p * (A * f) = w * L + r * K) :
    w * L / (p * (A * f)) + r * K / (p * (A * f)) = 1 ∧ μ = η / (η - 1) ∧
      Ah + η / (η - 1) * (w * L / (p * (A * f))) * (Lh - Kh) + μ * Kh =
        Ah + η / (η - 1) * (w * L / (p * (A * f)) * Lh + r * K / (p * (A * f)) * Kh) := by
  have hpy : p * (A * f) ≠ 0 := mul_ne_zero hp (mul_ne_zero hA hf)
  have hsum : w * L / (p * (A * f)) + r * K / (p * (A * f)) = 1 := by
    rw [← add_div, ← hzero, div_self hpy]
  have h1 := equation_10_4 (L := L) hp hη hA hf hw
  have h2 := equation_10_4 (L := K) hp hη hA hf hr
  have he : η - 1 ≠ 0 := sub_ne_zero.mpr hη1
  have hμ : μ = η / (η - 1) := by
    rw [h1, h2] at hsum
    have hμf : μ = (fL * L + fK * K) / f := by rw [eq_div_iff hf]; linarith
    have hs : (η - 1) / η * μ = 1 := by rw [hμf]; linear_combination hsum
    rw [eq_div_iff he]
    field_simp at hs
    linarith
  refine ⟨hsum, hμ, ?_⟩
  have hK : r * K / (p * (A * f)) = 1 - w * L / (p * (A * f)) := by linarith
  rw [hK, hμ]
  ring

/-- Feenstra, p. 342 (Harrison 1994): with `β_t = β₀ + β₁M_t` and `β₁ = −0.25`, a rise in import
penetration `M` from 0 to 0.5 changes the price–cost ratio by `−0.125`, the "12%" in the text. -/
theorem productivity_harrison_arithmetic (β₀ : ℝ) :
    (β₀ + (-0.25 : ℝ) * 0.5) - (β₀ + (-0.25 : ℝ) * 0) = (-0.125 : ℝ) := by
  norm_num

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Endogenous growth with expanding input variety: autarky (Feenstra, Ch. 10, pp. 348–352)

The Grossman–Helpman model: final output is a CES aggregate of `N` intermediate inputs, each
made one-for-one from labour by a monopolistic competitor, and a new input costs `α/N` units of
labour.

* (10.16)–(10.17), p. 349: with equal input quantities `xᵢ = x`, the CES output
  (`varietyGrowthCES`) is `y = N^{σ/(σ−1)}x = N^{1/(σ−1)}X`, `X = Nx` (`equation_10_17`); for
  fixed `X`, output rises with `N` (`varietyGrowth_output_strictMonoOn`).
* (10.20), p. 350: the pointwise first-order condition `e^{−ρτ}/E = λe^{−R(τ)}` gives
  `Ė/E = Ṙ − ρ` (`equation_10_20`); with the normalisation `E ≡ 1`, `Ṙ = ρ`
  (`equation_10_20_normalisation`).
* (10.21), p. 350: the monopoly price `p(1 − 1/σ) = w`, i.e. `p = wσ/(σ − 1)` (`equation_10_21`),
  the unique profit-maximising price for CES demand (`equation_10_21_monopoly`, from Ch. 5).
* (10.22), p. 351: profit `π = (p − w)x = wx/(σ − 1)` (`equation_10_22`).
* (10.23)–(10.24), p. 351: the value `V(t) = ∫_t^∞ e^{−ρ(τ−t)}π(τ)dτ` (`varietyGrowthValue`)
  satisfies `V̇ = ρV − π` (`equation_10_24`), and the fixed cost `αw/N` has derivative
  `αẇ/N − αwṄ/N²` (`equation_10_24_fixed_cost`).
* (10.25), p. 351: the no-arbitrage condition
  `[1/(σ − 1)](Nx/α) + ẇ/w − Ṅ/N = ρ` (`equation_10_25`).
* (10.26)–(10.27), p. 352: full employment `L = Nx + (α/N)Ṅ` gives `X = L − αg`
  (`equation_10_26`) and `[1/(σ − 1)][(L − αg)/α] + ẇ/w − g = ρ` (`equation_10_27`).
* (10.28), p. 352: in a steady state (`ẇ = 0`), `g_a = [L/α − (σ − 1)ρ]/σ` (`equation_10_28`),
  positive iff `L/α > (σ − 1)ρ` (`equation_10_28_pos`); production labour
  `X = L − αg_a > 0` (`varietyGrowth_production_labour_pos`).
* p. 352: GDP grows at `ẏ/y = g_a/(σ − 1)` (`varietyGrowth_output_growth`,
  `varietyGrowth_output_rate`), which is `[L/(α(σ − 1)) − ρ]/σ`, the form of Acemoglu's corrected
  §13.4 growth rate.
* Non-vacuity: on the balanced growth path (`w = 1`, `N = N₀e^{g_a t}`, `x = X/N`) the value of a
  firm equals the fixed cost at every date (`varietyGrowth_bgp_value`, from
  `varietyGrowthValue_exp`), and `equation_10_25` applies to it (`varietyGrowth_bgp`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology MeasureTheory

/-- Feenstra, (10.16), p. 349: the CES production function `y = (∑ᵢ xᵢ^{(σ−1)/σ})^{σ/(σ−1)}`
over `N` input varieties. -/
noncomputable def varietyGrowthCES {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i, x i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Feenstra, (10.17), p. 349: with all inputs used in the same quantity `x ≥ 0`,
`y = N^{σ/(σ−1)}x = N^{1/(σ−1)}X` with `X = Nx`. -/
theorem equation_10_17 {N : ℕ} {σ x : ℝ} (hN : 0 < N) (hσ : 1 < σ) (hx : 0 ≤ x) :
    varietyGrowthCES σ (fun _ : Fin N => x) = (N : ℝ) ^ (σ / (σ - 1)) * x ∧
      varietyGrowthCES σ (fun _ : Fin N => x) = (N : ℝ) ^ (1 / (σ - 1)) * (N * x) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : varietyGrowthCES σ (fun _ : Fin N => x) = (N : ℝ) ^ (σ / (σ - 1)) * x := by
    simp only [varietyGrowthCES, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Real.mul_rpow hNpos.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
    have : (σ - 1) / σ * (σ / (σ - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨h1, ?_⟩
  rw [h1, show σ / (σ - 1) = 1 / (σ - 1) + 1 by field_simp; ring, Real.rpow_add hNpos,
    Real.rpow_one]
  ring

/-- Feenstra, p. 349: holding the aggregate input `X > 0` fixed, output `N^{1/(σ−1)}X` rises
with the number of varieties `N` (`σ > 1`). -/
theorem varietyGrowth_output_strictMonoOn {σ X : ℝ} (hσ : 1 < σ) (hX : 0 < X) :
    StrictMonoOn (fun N : ℝ => N ^ (1 / (σ - 1)) * X) (Ioi 0) := by
  intro a ha b _ hab
  have hk : 0 < 1 / (σ - 1) := by apply div_pos one_pos; linarith
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (le_of_lt ha) hab hk) hX

/-- Feenstra, (10.20), p. 350 (via the first-order condition of Problem 10.3): if
`e^{−ρs}/E(s) = λe^{−R(s)}` at every date, with `E > 0`, then `Ė = E(Ṙ − ρ)`, i.e.
`Ė/E = Ṙ − ρ`. -/
theorem equation_10_20 {E R : ℝ → ℝ} {ρ lam R' τ : ℝ} (hE : ∀ s, 0 < E s)
    (hfoc : ∀ s, Real.exp (-ρ * s) / E s = lam * Real.exp (-R s)) (hR : HasDerivAt R R' τ) :
    HasDerivAt E (E τ * (R' - ρ)) τ := by
  have hlam : lam ≠ 0 := by
    intro h0
    have := hfoc 0
    rw [h0, zero_mul] at this
    exact (div_pos (Real.exp_pos _) (hE 0)).ne' this
  have hEf : E = fun s => Real.exp (R s - ρ * s) / lam := by
    funext s
    have h := hfoc s
    have hEs := (hE s).ne'
    rw [div_eq_iff hEs] at h
    rw [eq_div_iff hlam, sub_eq_add_neg, Real.exp_add, show -(ρ * s) = -ρ * s by ring, h,
      show Real.exp (R s) * (lam * Real.exp (-R s) * E s) =
        lam * E s * (Real.exp (R s) * Real.exp (-R s)) by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    ring
  have hd : HasDerivAt (fun s => Real.exp (R s - ρ * s) / lam)
      (Real.exp (R τ - ρ * τ) * (R' - ρ * 1) / lam) τ :=
    ((hR.sub ((hasDerivAt_id' τ).const_mul ρ)).exp).div_const lam
  rw [hEf]
  convert hd using 1
  ring

/-- Feenstra, p. 350: with the normalisation `E(t) ≡ 1`, the Euler equation (10.20) gives
`Ṙ = ρ`. -/
theorem equation_10_20_normalisation {R : ℝ → ℝ} {ρ lam R' τ : ℝ}
    (hfoc : ∀ s, Real.exp (-ρ * s) / 1 = lam * Real.exp (-R s)) (hR : HasDerivAt R R' τ) :
    R' = ρ := by
  have h := equation_10_20 (E := fun _ => (1 : ℝ)) (fun _ => one_pos) hfoc hR
  have h0 := h.unique (hasDerivAt_const τ (1 : ℝ))
  linarith

/-- Feenstra, (10.21), p. 350: marginal revenue equals marginal cost,
`p(1 − 1/σ) = w`, iff `p = w σ/(σ − 1)`. -/
theorem equation_10_21 {p w σ : ℝ} (hσ : 1 < σ) : p * (1 - 1 / σ) = w ↔ p = w * (σ / (σ - 1)) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- Feenstra, (10.21), p. 350: for CES demand `k p^{−σ}` and unit labour cost `w > 0`, the price
`wσ/(σ − 1)` maximises profit and is the only maximiser (Ch. 5, `equation_5_10_markup`). -/
theorem equation_10_21_monopoly {k w σ : ℝ} (hk : 0 < k) (hw : 0 < w) (hσ : 1 < σ) :
    TIO.Monopoly.IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => 1 * w * q)
        (w * (σ / (σ - 1))) ∧
      ∀ pm, TIO.Monopoly.IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => 1 * w * q) pm →
        pm = w * (σ / (σ - 1)) := by
  have h := Feenstra.GravityIncreasingReturns.equation_5_10_markup (β := 1) hk
    (by rw [one_mul]; exact hw) hσ
  have e : σ * (1 * w) / (σ - 1) = w * (σ / (σ - 1)) := by ring
  rw [e] at h
  exact h

/-- Feenstra, (10.22), p. 351: at the price (10.21), instantaneous profit is
`π = (p − w)x = wx/(σ − 1)`. -/
theorem equation_10_22 {w x σ : ℝ} (hσ : 1 < σ) :
    (w * (σ / (σ - 1)) - w) * x = 1 / (σ - 1) * (w * x) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, (10.23), p. 351: the present value at `t` of the profit stream `π`,
`V(t) = ∫_t^∞ e^{−ρ(τ−t)}π(τ)dτ`. -/
noncomputable def varietyGrowthValue (ρ : ℝ) (prof : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioi t, Real.exp (-ρ * (τ - t)) * prof τ

/-- `V(t) = e^{ρt}∫_t^∞ e^{−ρτ}π(τ)dτ`. -/
theorem varietyGrowthValue_eq (ρ : ℝ) (prof : ℝ → ℝ) (t : ℝ) :
    varietyGrowthValue ρ prof t =
      Real.exp (ρ * t) * ∫ τ in Ioi t, Real.exp (-ρ * τ) * prof τ := by
  unfold varietyGrowthValue
  rw [← integral_const_mul]
  congr 1
  funext τ
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- Feenstra, (10.24), p. 351: differentiating (10.23), `V̇ = ρV − π`, when `π` is continuous
and `e^{−ρτ}π(τ)` is integrable on `(a, ∞)` for some `a < t`. -/
theorem equation_10_24 {ρ a t : ℝ} {prof : ℝ → ℝ} (hπ : Continuous prof) (hat : a < t)
    (hint : IntegrableOn (fun τ => Real.exp (-ρ * τ) * prof τ) (Ioi a)) :
    HasDerivAt (varietyGrowthValue ρ prof) (ρ * varietyGrowthValue ρ prof t - prof t) t := by
  set f : ℝ → ℝ := fun τ => Real.exp (-ρ * τ) * prof τ with hfdef
  have hfc : Continuous f := by
    simp only [hfdef]
    fun_prop
  set I := ∫ τ in Ioi a, f τ
  have hval : ∀ s, a ≤ s →
      varietyGrowthValue ρ prof s = Real.exp (ρ * s) * (I - ∫ τ in a..s, f τ) := by
    intro s hs
    rw [varietyGrowthValue_eq, ← intervalIntegral.integral_Ioi_sub_Ioi hint hs]
    ring
  have hev : (fun s => Real.exp (ρ * s) * (I - ∫ τ in a..s, f τ)) =ᶠ[𝓝 t]
      varietyGrowthValue ρ prof := by
    filter_upwards [lt_mem_nhds hat] with s hs using (hval s hs.le).symm
  have hF : HasDerivAt (fun s => ∫ τ in a..s, f τ) (f t) t :=
    (hfc.integral_hasStrictDerivAt a t).hasDerivAt
  have hE : HasDerivAt (fun s => Real.exp (ρ * s)) (Real.exp (ρ * t) * (ρ * 1)) t :=
    ((hasDerivAt_id' t).const_mul ρ).exp
  have h := (hE.mul (hF.const_sub I)).congr_of_eventuallyEq hev.symm
  convert h using 1
  rw [hval t hat.le]
  simp only [hfdef]
  have : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (prof t) * this

/-- Feenstra, (10.24), p. 351 (right side): the fixed cost `αw/N` has time derivative
`αẇ/N − αwṄ/N²`. -/
theorem equation_10_24_fixed_cost {w N : ℝ → ℝ} {α t w' N' : ℝ} (hw : HasDerivAt w w' t)
    (hN : HasDerivAt N N' t) (hN0 : N t ≠ 0) :
    HasDerivAt (fun s => α * w s / N s) (α * w' / N t - α * w t * N' / N t ^ 2) t := by
  have h := (hw.const_mul α).div hN hN0
  convert h using 1
  field_simp

/-- Feenstra, (10.25), p. 351 (no arbitrage): if at every date the value of a firm (10.23), with
profit `π = wx/(σ − 1)`, equals the fixed cost `αw/N`, then
`[1/(σ − 1)](Nx/α) + (ẇ/w − Ṅ/N) = ρ`: dividends plus capital gains equal the interest rate. -/
theorem equation_10_25 {ρ σ α a t w' N' : ℝ} {w x N : ℝ → ℝ} (hσ : 1 < σ)
    (hcont : Continuous fun τ => w τ * x τ / (σ - 1)) (hat : a < t)
    (hint : IntegrableOn (fun τ => Real.exp (-ρ * τ) * (w τ * x τ / (σ - 1))) (Ioi a))
    (hzero : ∀ s, varietyGrowthValue ρ (fun τ => w τ * x τ / (σ - 1)) s = α * w s / N s)
    (hw : HasDerivAt w w' t) (hN : HasDerivAt N N' t) (hα : α ≠ 0) (hw0 : w t ≠ 0)
    (hN0 : N t ≠ 0) :
    1 / (σ - 1) * (N t * x t / α) + (w' / w t - N' / N t) = ρ := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hV := equation_10_24 hcont hat hint
  have hfun : varietyGrowthValue ρ (fun τ => w τ * x τ / (σ - 1)) = fun s => α * w s / N s :=
    funext hzero
  rw [hfun] at hV
  have hu := hV.unique (equation_10_24_fixed_cost (α := α) hw hN hN0)
  field_simp at hu ⊢
  linear_combination (-1) * hu

/-- Feenstra, (10.26), p. 352: full employment `L = Nx + (α/N)Ṅ` means production labour is
`X = Nx = L − αg` with `g = Ṅ/N`. -/
theorem equation_10_26 {L N x α N' : ℝ} (hN : N ≠ 0) (hL : L = N * x + α / N * N') :
    N * x = L - α * (N' / N) := by
  rw [hL]; field_simp; ring

/-- Feenstra, (10.27), p. 352: substituting `X = L − αg` into (10.25),
`[1/(σ − 1)][(L − αg)/α] + (ŵ − g) = ρ`. -/
theorem equation_10_27 {σ α L g X wh ρ : ℝ} (hX : X = L - α * g)
    (h : 1 / (σ - 1) * (X / α) + (wh - g) = ρ) :
    1 / (σ - 1) * ((L - α * g) / α) + (wh - g) = ρ := by
  rw [← hX]; exact h

/-- Feenstra, (10.28), p. 352: in a steady state with `ẇ = 0`, (10.27) holds iff
`g = g_a = [L/α − (σ − 1)ρ]/σ`. -/
theorem equation_10_28 {σ α L ρ g : ℝ} (hσ : 1 < σ) (hα : 0 < α) :
    1 / (σ - 1) * ((L - α * g) / α) + (0 - g) = ρ ↔ g = (L / α - (σ - 1) * ρ) / σ := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  have hα0 : α ≠ 0 := hα.ne'
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- Feenstra, p. 352: the autarky growth rate is positive iff `L/α > (σ − 1)ρ`. -/
theorem equation_10_28_pos {σ α L ρ : ℝ} (hσ : 1 < σ) :
    0 < (L / α - (σ - 1) * ρ) / σ ↔ (σ - 1) * ρ < L / α := by
  rw [div_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 352: with `g = g_a`, production labour `X = L − αg_a` is constant, and positive
when `L > 0`, `ρ ≥ 0`. -/
theorem varietyGrowth_production_labour_pos {σ α L ρ : ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (hL : 0 < L) (hρ : 0 ≤ ρ) : 0 < L - α * ((L / α - (σ - 1) * ρ) / σ) := by
  have hσ0 : 0 < σ := by linarith
  have e : L - α * ((L / α - (σ - 1) * ρ) / σ) = (σ - 1) * (L + α * ρ) / σ := by
    field_simp; ring
  rw [e]
  have : 0 < σ - 1 := by linarith
  positivity

/-- Feenstra, p. 352: with `N(t) = N₀e^{gt}` and fixed `X`, output `y = N^{1/(σ−1)}X` grows at
`ẏ = y·g/(σ − 1)`. -/
theorem varietyGrowth_output_growth {σ g N0 X t : ℝ} (hN0 : 0 < N0) :
    HasDerivAt (fun s => (N0 * Real.exp (g * s)) ^ (1 / (σ - 1)) * X)
      ((N0 * Real.exp (g * t)) ^ (1 / (σ - 1)) * X * (g / (σ - 1))) t := by
  have hfun : (fun s => (N0 * Real.exp (g * s)) ^ (1 / (σ - 1)) * X) =
      fun s => N0 ^ (1 / (σ - 1)) * X * Real.exp (g * s * (1 / (σ - 1))) := by
    funext s
    rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring
  rw [hfun]
  have h := (((hasDerivAt_id' t).const_mul g).mul_const (1 / (σ - 1))).exp.const_mul
    (N0 ^ (1 / (σ - 1)) * X)
  convert h using 1
  rw [Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
  ring

/-- Feenstra, p. 352: on the steady state, GDP grows at `ẏ/y = g_a/(σ − 1)
= [L/(α(σ − 1)) − ρ]/σ`; this is the form of the corrected §13.4 growth rate in the Acemoglu
formalisation (`L_R` there, `1/α = η`). -/
theorem varietyGrowth_output_rate {σ α L ρ y : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hy : y ≠ 0) :
    y * ((L / α - (σ - 1) * ρ) / σ / (σ - 1)) / y = (L / (α * (σ - 1)) - ρ) / σ := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  field_simp

/-- The value (10.23) of an exponentially declining profit stream `ce^{−gτ}` is
`ce^{−gt}/(ρ + g)` when `ρ + g > 0`. -/
theorem varietyGrowthValue_exp {ρ g c t : ℝ} (h : 0 < ρ + g) :
    varietyGrowthValue ρ (fun τ => c * Real.exp (-g * τ)) t =
      c * Real.exp (-g * t) / (ρ + g) := by
  rw [varietyGrowthValue_eq]
  have hint : (fun τ => Real.exp (-ρ * τ) * (c * Real.exp (-g * τ))) =
      fun τ => c * Real.exp (-(ρ + g) * τ) := by
    funext τ
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [hint, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have : Real.exp (ρ * t) * Real.exp (-(ρ + g) * t) = Real.exp (-g * t) := by
    rw [← Real.exp_add]; ring_nf
  have hne : ρ + g ≠ 0 := h.ne'
  field_simp
  rw [show -(t * (ρ + g)) = -(ρ + g) * t by ring, show -(t * g) = -g * t by ring, ← this]
  ring

/-- Feenstra, pp. 351–352 (non-vacuity of (10.25)): on the balanced growth path with `w = 1`,
`g = g_a`, `X = L − αg_a`, `N(t) = N₀e^{gt}` and `x = X/N`, the value of a firm equals the fixed
cost `αw/N` at every date. -/
theorem varietyGrowth_bgp_value {σ α L ρ N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hN0 : 0 < N0)
    (hρ : 0 < ρ) (hL : (σ - 1) * ρ < L / α) (t : ℝ) :
    let g := (L / α - (σ - 1) * ρ) / σ
    varietyGrowthValue ρ
        (fun τ => 1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1)) t =
      α * 1 / (N0 * Real.exp (g * t)) := by
  intro g
  have hg : 0 < g := (equation_10_28_pos hσ).mpr hL
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hfun : (fun τ => 1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1)) =
      fun τ => (L - α * g) / (N0 * (σ - 1)) * Real.exp (-g * τ) := by
    funext τ
    rw [neg_mul, Real.exp_neg]
    field_simp
  rw [hfun, varietyGrowthValue_exp (by linarith)]
  have hX : L - α * g = α * (σ - 1) * (ρ + g) := by
    simp only [g]; field_simp; ring
  rw [hX, neg_mul, Real.exp_neg]
  have : ρ + g ≠ 0 := by linarith
  field_simp

/-- Feenstra, (10.25)–(10.28), pp. 351–352 (non-vacuity): the balanced growth path satisfies all
hypotheses of `equation_10_25`, and there the no-arbitrage condition reads (10.27) with
`ẇ = 0` and `g = g_a`. -/
theorem varietyGrowth_bgp {σ α L ρ N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hN0 : 0 < N0)
    (hρ : 0 < ρ) (hL : (σ - 1) * ρ < L / α) (t : ℝ) :
    let g := (L / α - (σ - 1) * ρ) / σ
    1 / (σ - 1) * (N0 * Real.exp (g * t) * ((L - α * g) / (N0 * Real.exp (g * t))) / α) +
        (0 / 1 - N0 * Real.exp (g * t) * g / (N0 * Real.exp (g * t))) = ρ := by
  intro g
  have hg : 0 < g := (equation_10_28_pos hσ).mpr hL
  have hσ1 : 0 < σ - 1 := by linarith
  have hNt : ∀ s, N0 * Real.exp (g * s) ≠ 0 := fun s => (mul_pos hN0 (Real.exp_pos _)).ne'
  have hN : HasDerivAt (fun s => N0 * Real.exp (g * s)) (N0 * Real.exp (g * t) * g) t := by
    have h := (((hasDerivAt_id' t).const_mul g).exp).const_mul N0
    convert h using 1; ring
  have hfun : (fun τ => Real.exp (-ρ * τ) *
      (1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1))) =
      fun τ => (L - α * g) / (N0 * (σ - 1)) * Real.exp ((-(ρ + g)) * τ) := by
    funext τ
    rw [show -(ρ + g) * τ = -ρ * τ + -(g * τ) by ring, Real.exp_add, Real.exp_neg]
    field_simp
  have hint : IntegrableOn (fun τ => Real.exp (-ρ * τ) *
      (1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1))) (Ioi (t - 1)) := by
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (by linarith) _).const_mul _
  have hcont : Continuous fun τ => 1 * ((L - α * g) / (N0 * Real.exp (g * τ))) / (σ - 1) := by
    refine Continuous.div_const (continuous_const.mul (continuous_const.div (by fun_prop) hNt)) _
  exact equation_10_25 (w := fun _ => 1) (x := fun τ => (L - α * g) / (N0 * Real.exp (g * τ)))
    (N := fun s => N0 * Real.exp (g * s)) hσ hcont (by linarith : t - 1 < t) hint
    (varietyGrowth_bgp_value hσ hα hN0 hρ hL) (hasDerivAt_const t 1) hN hα.ne' one_ne_zero (hNt t)

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 10.1–10.2 (Feenstra, Ch. 10, pp. 367–368)

* Problem 10.1 (2×2 model at constant prices, Hicks-neutral progress `Â₁ > 0` in the
  labour-intensive good 1, Jones's algebra):
  (a) `ŵ > Â₁ > 0 > r̂` (`problem_10_1_a`, from Ch. 1's `equation_1_13` with effective price
  change `p̂₁ + Â₁ = Â₁`);
  (b) `ŷ₁ > Â₁ > 0 > ŷ₂` when some industry can substitute between factors
  (`problem_10_1_b`); with Leontief technologies (`σ₁ = σ₂ = 0`) one gets `ŷ₁ = Â₁` and `ŷ₂ = 0`,
  so the strict claim needs that hypothesis (`problem_10_1_b_needs_substitution`). The weak
  inequalities `ŷ₁ ≥ Â₁`, `ŷ₂ ≤ 0` hold in general (`problem_10_1_b_weak`). Part (c) (Lerner
  diagram) is graphical and not formalised.
* Problem 10.2 (translog GDP function, effective prices `Aᵢpᵢ`; the problem cites the GDP
  function as "(10.12)", it is (10.13)):
  (a) `∂ln yᵢ/∂ln pᵢ = γᵢᵢ/sᵢ + sᵢ − 1` (`problem_10_2_a`), positive iff `γᵢᵢ > sᵢ(1 − sᵢ)`
  (`problem_10_2_a_pos_iff`);
  (b) `∂ln yᵢ/∂ln Aᵢ = γᵢᵢ/sᵢ + sᵢ`, one more than (a), so greater than one under the restriction
  of (a) (`problem_10_2_b`, `problem_10_2_b_gt_one`); `ln yᵢ = ln sᵢ + ln G − ln pᵢ`
  (`problem_10_2_log_output`); an instance (`problem_10_2_instance`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Feenstra.TwoSectorModels Feenstra.IndexNumbers

/-- **Feenstra, Problem 10.1(a), p. 368**: with constant prices, the zero-profit conditions in
changes are `θ₁ₗŵ + θ₁ₖr̂ = Â₁` (unit cost `c₁(w, r)/A₁ = p₁`) and `θ₂ₗŵ + θ₂ₖr̂ = 0`; if good 1
is labour intensive (`θ₁ₗ > θ₂ₗ`) and `θ₁ₖ, θ₂ₗ > 0`, then `ŵ > Â₁ > 0 > r̂`. -/
theorem problem_10_1_a {θ1L θ1K θ2L θ2K Ah wh rh : ℝ} (h1 : θ1L + θ1K = 1)
    (h2 : θ2L + θ2K = 1) (hθ : θ2L < θ1L) (h1K : 0 < θ1K) (h2L : 0 < θ2L) (hA : 0 < Ah)
    (e1 : θ1L * wh + θ1K * rh = Ah) (e2 : θ2L * wh + θ2K * rh = 0) :
    Ah < wh ∧ 0 < Ah ∧ rh < 0 :=
  equation_1_13 h1 h2 hθ h1K h2L e1.symm e2.symm hA

/-- The two full-employment conditions of Problem 10.1(b) solved by Cramer's rule: with
`d = ŵ − r̂`, `D_L = (λ₁ₗθ₁ₖσ₁ + λ₂ₗθ₂ₖσ₂)d` and `D_K = (λ₁ₖθ₁ₗσ₁ + λ₂ₖθ₂ₗσ₂)d`,
`|λ|(ŷ₁ − Â₁) = λ₂ₖD_L + λ₂ₗD_K` and `|λ|ŷ₂ = −λ₁ₗD_K − λ₁ₖD_L`. -/
theorem problem_10_1_b_cramer {lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ}
    (eL : lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0)
    (eK : lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0) :
    (lam1L * lam2K - lam2L * lam1K) * (y1 - Ah) =
        lam2K * ((lam1L * θ1K * σ1 + lam2L * θ2K * σ2) * (wh - rh)) +
          lam2L * ((lam1K * θ1L * σ1 + lam2K * θ2L * σ2) * (wh - rh)) ∧
      (lam1L * lam2K - lam2L * lam1K) * y2 =
        -(lam1L * ((lam1K * θ1L * σ1 + lam2K * θ2L * σ2) * (wh - rh))) -
          lam1K * ((lam1L * θ1K * σ1 + lam2L * θ2K * σ2) * (wh - rh)) := by
  constructor
  · linear_combination lam2K * eL - lam2L * eK
  · linear_combination lam1L * eK - lam1K * eL

/-- Feenstra, Problem 10.1(b), p. 368 (weak form): full employment at fixed endowments,
`λ₁ⱼ(â₁ⱼ + ŷ₁) + λ₂ⱼ(â₂ⱼ + ŷ₂) = 0` for `j = L, K`, with Hicks-neutral progress
`â₁ₗ = −Â₁ − θ₁ₖσ₁(ŵ − r̂)`, `â₁ₖ = −Â₁ + θ₁ₗσ₁(ŵ − r̂)` and `â₂ₗ = −θ₂ₖσ₂(ŵ − r̂)`,
`â₂ₖ = θ₂ₗσ₂(ŵ − r̂)` (cost minimisation, elasticities of substitution `σᵢ ≥ 0`). If good 1 is
labour intensive (`λ₁ₗ > λ₁ₖ`) and `ŵ > r̂` (part (a)), then `ŷ₁ ≥ Â₁` and `ŷ₂ ≤ 0`. -/
theorem problem_10_1_b_weak
    {lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ}
    (hL : lam1L + lam2L = 1) (hK : lam1K + lam2K = 1) (hint : lam1K < lam1L)
    (h1L : 0 ≤ lam1L) (h2L : 0 ≤ lam2L) (h1K : 0 ≤ lam1K) (h2K : 0 ≤ lam2K)
    (hθ1L : 0 ≤ θ1L) (hθ1K : 0 ≤ θ1K) (hθ2L : 0 ≤ θ2L) (hθ2K : 0 ≤ θ2K) (hσ1 : 0 ≤ σ1)
    (hσ2 : 0 ≤ σ2) (hwr : rh < wh)
    (eL : lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0)
    (eK : lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0) :
    Ah ≤ y1 ∧ y2 ≤ 0 := by
  obtain ⟨c1, c2⟩ := problem_10_1_b_cramer eL eK
  have hdet : 0 < lam1L * lam2K - lam2L * lam1K := by
    have : lam1L * lam2K - lam2L * lam1K = lam1L - lam1K := by
      rw [show lam2K = 1 - lam1K by linarith, show lam2L = 1 - lam1L by linarith]; ring
    linarith
  have hd : 0 ≤ wh - rh := by linarith
  have hDL : 0 ≤ (lam1L * θ1K * σ1 + lam2L * θ2K * σ2) * (wh - rh) := by positivity
  have hDK : 0 ≤ (lam1K * θ1L * σ1 + lam2K * θ2L * σ2) * (wh - rh) := by positivity
  constructor
  · have : 0 ≤ (lam1L * lam2K - lam2L * lam1K) * (y1 - Ah) := by rw [c1]; positivity
    have := (mul_nonneg_iff_of_pos_left hdet).mp this
    linarith
  · have : (lam1L * lam2K - lam2L * lam1K) * y2 ≤ 0 := by
      rw [c2]; nlinarith [mul_nonneg h1L hDK, mul_nonneg h1K hDL]
    by_contra hy
    push Not at hy
    nlinarith

/-- **Feenstra, Problem 10.1(b), p. 368** (corrected: needs some substitution): in the setting of
`problem_10_1_b_weak`, with all cost and factor shares positive, `Â₁ > 0`, and at least one
industry with a positive elasticity of substitution, `ŷ₁ > Â₁ > 0 > ŷ₂`. -/
theorem problem_10_1_b
    {lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ}
    (hL : lam1L + lam2L = 1) (hK : lam1K + lam2K = 1) (hint : lam1K < lam1L)
    (h1L : 0 < lam1L) (h2L : 0 < lam2L) (h1K : 0 < lam1K) (h2K : 0 < lam2K)
    (hθ1L : 0 < θ1L) (hθ1K : 0 < θ1K) (hθ2L : 0 < θ2L) (hθ2K : 0 < θ2K) (hσ1 : 0 ≤ σ1)
    (hσ2 : 0 ≤ σ2) (hσ : 0 < σ1 ∨ 0 < σ2) (hA : 0 < Ah) (hwr : rh < wh)
    (eL : lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0)
    (eK : lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0) :
    Ah < y1 ∧ 0 < Ah ∧ y2 < 0 := by
  obtain ⟨c1, c2⟩ := problem_10_1_b_cramer eL eK
  have hdet : 0 < lam1L * lam2K - lam2L * lam1K := by
    have : lam1L * lam2K - lam2L * lam1K = lam1L - lam1K := by
      rw [show lam2K = 1 - lam1K by linarith, show lam2L = 1 - lam1L by linarith]; ring
    linarith
  have hd : 0 < wh - rh := by linarith
  have hsL : 0 < lam1L * θ1K * σ1 + lam2L * θ2K * σ2 := by
    rcases hσ with h | h
    · have := mul_pos (mul_pos h1L hθ1K) h
      have := mul_nonneg (mul_nonneg h2L.le hθ2K.le) hσ2
      linarith
    · have := mul_nonneg (mul_nonneg h1L.le hθ1K.le) hσ1
      have := mul_pos (mul_pos h2L hθ2K) h
      linarith
  have hsK : 0 < lam1K * θ1L * σ1 + lam2K * θ2L * σ2 := by
    rcases hσ with h | h
    · have := mul_pos (mul_pos h1K hθ1L) h
      have := mul_nonneg (mul_nonneg h2K.le hθ2L.le) hσ2
      linarith
    · have := mul_nonneg (mul_nonneg h1K.le hθ1L.le) hσ1
      have := mul_pos (mul_pos h2K hθ2L) h
      linarith
  have hDL := mul_pos hsL hd
  have hDK := mul_pos hsK hd
  refine ⟨?_, hA, ?_⟩
  · have hp : 0 < (lam1L * lam2K - lam2L * lam1K) * (y1 - Ah) := by
      rw [c1]; exact add_pos (mul_pos h2K hDL) (mul_pos h2L hDK)
    have := pos_of_mul_pos_right hp hdet.le
    linarith
  · have hn : (lam1L * lam2K - lam2L * lam1K) * y2 < 0 := by
      rw [c2]; nlinarith [mul_pos h1L hDK, mul_pos h1K hDL]
    by_contra hy
    push Not at hy
    nlinarith

/-- Feenstra, Problem 10.1(b), p. 368 (the strict claim needs substitution): with Leontief
technologies (`σ₁ = σ₂ = 0`) and `λ₁ₗ = 2/3`, `λ₁ₖ = 1/3`, `Â₁ = 1`, `ŵ − r̂ = 1`, the
full-employment conditions hold with `ŷ₁ = Â₁` and `ŷ₂ = 0`, so `ŷ₁ > Â₁` and `ŷ₂ < 0` fail. -/
theorem problem_10_1_b_needs_substitution :
    ∃ lam1L lam2L lam1K lam2K θ1L θ1K θ2L θ2K σ1 σ2 Ah wh rh y1 y2 : ℝ,
      lam1L + lam2L = 1 ∧ lam1K + lam2K = 1 ∧ lam1K < lam1L ∧ 0 < Ah ∧ rh < wh ∧
      lam1L * (y1 + (-Ah - θ1K * σ1 * (wh - rh))) + lam2L * (y2 - θ2K * σ2 * (wh - rh)) = 0 ∧
      lam1K * (y1 + (-Ah + θ1L * σ1 * (wh - rh))) + lam2K * (y2 + θ2L * σ2 * (wh - rh)) = 0 ∧
      ¬ (Ah < y1) ∧ ¬ (y2 < 0) := by
  refine ⟨2 / 3, 1 / 3, 1 / 3, 2 / 3, 1 / 2, 1 / 2, 1 / 4, 3 / 4, 0, 0, 1, 1, 0, 1, 0, ?_⟩
  norm_num

/-- The log-price path `t ↦ exp(ln qₖ + t·1[k = i])`, moving the `i`-th effective price. -/
noncomputable def translogOwnPath {N : ℕ} (q : Fin N → ℝ) (i : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun k => Real.exp (Real.log (q k) + t * if k = i then 1 else 0)

/-- Along `translogOwnPath`, the translog share `sᵢ` changes at rate `γᵢᵢ`. -/
theorem problem_10_2_share_hasDerivAt {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (q : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun t => translogShare θ (translogOwnPath q i t) v i) (θ.γ i i) 0 := by
  have hfun : (fun t => translogShare θ (translogOwnPath q i t) v i) =
      fun t => translogShare θ (fun k => Real.exp (Real.log (q k))) v i + θ.γ i i * t := by
    funext t
    simp only [translogShare, translogOwnPath, Real.log_exp, mul_add, Finset.sum_add_distrib]
    simp
    ring
  rw [hfun]
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (θ.γ i i)).const_add
    (translogShare θ (fun k => Real.exp (Real.log (q k))) v i)

/-- Along `translogOwnPath` (symmetric `γ`), `ln G` changes at rate `sᵢ` (Hotelling in logs,
Appendix A). -/
theorem problem_10_2_logG_hasDerivAt {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (hγ : ∀ i j, θ.γ i j = θ.γ j i) (q : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun t => translogLogCost θ (translogOwnPath q i t) v)
      (translogShare θ q v i) 0 := by
  have h := translogShare_hasDerivAt θ hγ q (fun k => if k = i then 1 else 0) v
  have hfun : (fun t => translogLogCost θ (translogOwnPath q i t) v) = fun t =>
      translogLogCost θ (fun k => Real.exp (Real.log (q k) + t * if k = i then 1 else 0)) v :=
    rfl
  rw [hfun]
  convert h using 1
  simp

/-- Feenstra, Problem 10.2, p. 368: with `yᵢ = sᵢG/pᵢ` (all positive),
`ln yᵢ = ln sᵢ + ln G − ln pᵢ`. -/
theorem problem_10_2_log_output {s lnG p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    Real.log (s * Real.exp lnG / p) = Real.log s + lnG - Real.log p := by
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul hs.ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- **Feenstra, Problem 10.2(a), p. 368**: for the translog GDP function in effective prices
`qⱼ = Aⱼpⱼ` (symmetric `γ`), raising `ln pᵢ` by `t` moves `ln yᵢ = ln sᵢ + ln G − ln pᵢ` at rate
`∂ln yᵢ/∂ln pᵢ = γᵢᵢ/sᵢ + sᵢ − 1` (when `sᵢ > 0`). -/
theorem problem_10_2_a {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (hγ : ∀ i j, θ.γ i j = θ.γ j i) (A p : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N)
    (hs : 0 < translogShare θ (fun k => A k * p k) v i) (hA : ∀ k, 0 < A k)
    (hp : ∀ k, 0 < p k) :
    HasDerivAt (fun t => Real.log (translogShare θ (translogOwnPath (fun k => A k * p k) i t) v i)
        + translogLogCost θ (translogOwnPath (fun k => A k * p k) i t) v - (Real.log (p i) + t))
      (θ.γ i i / translogShare θ (fun k => A k * p k) v i +
        translogShare θ (fun k => A k * p k) v i - 1) 0 := by
  have hq : (fun k => Real.exp (Real.log (A k * p k))) = fun k => A k * p k :=
    funext fun k => Real.exp_log (mul_pos (hA k) (hp k))
  have hs0 : translogShare θ (translogOwnPath (fun k => A k * p k) i 0) v i =
      translogShare θ (fun k => A k * p k) v i := by
    change translogShare θ (fun k => Real.exp (Real.log (A k * p k) +
      0 * if k = i then 1 else 0)) v i = _
    simp only [zero_mul, add_zero]
    rw [hq]
  have h1 := (problem_10_2_share_hasDerivAt θ (fun k => A k * p k) v i).log (by rw [hs0]; exact
    hs.ne')
  rw [hs0] at h1
  have h2 := problem_10_2_logG_hasDerivAt θ hγ (fun k => A k * p k) v i
  have h3 := (hasDerivAt_id' (0 : ℝ)).const_add (Real.log (p i))
  have h := (h1.add h2).sub h3
  convert h using 1

/-- Feenstra, Problem 10.2(a), p. 368: the own-price output elasticity `γᵢᵢ/sᵢ + sᵢ − 1` is
positive iff `γᵢᵢ > sᵢ(1 − sᵢ)` (`sᵢ > 0`). -/
theorem problem_10_2_a_pos_iff {γ s : ℝ} (hs : 0 < s) : 0 < γ / s + s - 1 ↔ s * (1 - s) < γ := by
  have e : γ / s + s - 1 = (γ - s * (1 - s)) / s := by field_simp; ring
  rw [e, div_pos_iff_of_pos_right hs, sub_pos]

/-- **Feenstra, Problem 10.2(b), p. 368**: raising `ln Aᵢ` by `t` moves the same effective price,
but not `pᵢ`, so the "Rybczynski-like" elasticity is `∂ln yᵢ/∂ln Aᵢ = γᵢᵢ/sᵢ + sᵢ`, one more than
the elasticity in (a). -/
theorem problem_10_2_b {N M : ℕ} (θ : TranslogParams (Fin N) (Fin M))
    (hγ : ∀ i j, θ.γ i j = θ.γ j i) (A p : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N)
    (hs : 0 < translogShare θ (fun k => A k * p k) v i) (hA : ∀ k, 0 < A k)
    (hp : ∀ k, 0 < p k) :
    HasDerivAt (fun t => Real.log (translogShare θ (translogOwnPath (fun k => A k * p k) i t) v i)
        + translogLogCost θ (translogOwnPath (fun k => A k * p k) i t) v - Real.log (p i))
      ((θ.γ i i / translogShare θ (fun k => A k * p k) v i +
        translogShare θ (fun k => A k * p k) v i - 1) + 1) 0 := by
  have h := (problem_10_2_a θ hγ A p v i hs hA hp).add (hasDerivAt_id' (0 : ℝ))
  convert h using 1
  funext t
  simp only [Pi.add_apply]
  ring

/-- Feenstra, Problem 10.2(b), p. 368: under the restriction of (a), the elasticity with respect
to `Aᵢ` exceeds one: output rises by more than productivity (the translog form of (10.15)). -/
theorem problem_10_2_b_gt_one {γ s : ℝ} (hs : 0 < s) (h : s * (1 - s) < γ) :
    1 < (γ / s + s - 1) + 1 := by
  have := (problem_10_2_a_pos_iff hs).mpr h
  linarith

/-- Non-vacuity of Problem 10.2: one good, one factor, `α₁ = 1` and all other parameters zero
give the share `s₁ = 1 > 0`, and with `γ₁₁ = 1 > s₁(1 − s₁) = 0` the elasticities are `1` and
`2`. -/
theorem problem_10_2_instance :
    let θ : TranslogParams (Fin 1) (Fin 1) :=
      { α₀ := 0, α := fun _ => 1, β := fun _ => 0, γ := fun _ _ => 1, δ := fun _ _ => 0,
        φ := fun _ _ => 0 }
    translogShare θ (fun _ => 1) (fun _ => 1) 0 = 1 ∧
      translogShare θ (fun _ => 1) (fun _ => 1) 0 *
        (1 - translogShare θ (fun _ => 1) (fun _ => 1) 0) < θ.γ 0 0 ∧
      θ.γ 0 0 / 1 + 1 - 1 = (1 : ℝ) := by
  norm_num [translogShare]

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trade with knowledge spillovers

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 352–354, (10.29)–(10.32).

* `spilloverUtility` is the instantaneous utility (10.29), the log of a CES aggregate of the two
  final goods with elasticity `η > 1`; `spilloverPriceIndex` is (10.31) and `spilloverDemand`
  the demands (10.30). `spilloverPriceIndex_eq_border` identifies (10.31) with the Chapter 5
  CES price index.
* `equation_10_30`: the demands (10.30) maximise (10.29) on the budget set and exhaust it
  (via `equation_5_24`); `equation_10_29_logRealExpenditure`: at those demands
  `U(y, y*) = ln(E/P)` (via `equation_5_25`).
* `spilloverGrowthRate σ α ρ L = [L/α − (σ−1)ρ]/σ` is the steady-state growth rate (10.28) of an
  economy with `L` workers. `spillover_steadyState_iff`: the steady-state conditions (full
  employment (10.26) and the arbitrage condition (10.27) with `ẇ = 0`) hold iff
  `g = spilloverGrowthRate σ α ρ L` and `X = L − αg`.
* `equation_10_32`: the "blown-up autarky" argument stated precisely. With free trade in
  intermediate inputs at a common wage (so a common input output `x`), and complete knowledge
  spillovers (innovation costs `α/(N + N*)` in both countries), the two national full-employment
  conditions and the common arbitrage condition imply that world variety `N + N*` grows at
  `g_w = [(L + L*)/α − (σ−1)ρ]/σ`, the autarky rate of an economy with `L + L*` workers.
* `spillover_scaleEffect`: `g_w − g_a = L*/(ασ) > 0` (and likewise for the foreign country):
  the scale effect; `spilloverGrowthRate_pos_iff`: growth is positive iff `L/α > (σ−1)ρ`.
* `semiEndogenous_growth_tendsto_zero`: the semi-endogenous remark (p. 354). With innovation
  costs `α/N^β`, `β < 1`, a fixed labour force and `N → ∞`, the growth rate of varieties tends
  to zero.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Finset Filter Topology

/-- Feenstra, (10.29), p. 353: `U(y, y*) = ln[(y^{(η−1)/η} + (y*)^{(η−1)/η})^{η/(η−1)}]`. -/
noncomputable def spilloverUtility (η y ys : ℝ) : ℝ :=
  Real.log ((y ^ ((η - 1) / η) + ys ^ ((η - 1) / η)) ^ (η / (η - 1)))

/-- Feenstra, (10.31), p. 353: `P(p_y, p_y*) = [p_y^{1−η} + (p_y*)^{1−η}]^{1/(1−η)}`. -/
noncomputable def spilloverPriceIndex (η py pys : ℝ) : ℝ :=
  (py ^ (1 - η) + pys ^ (1 - η)) ^ (1 / (1 - η))

/-- Feenstra, (10.30), p. 353: the demand `(p/P)^{−η}(E/P)` for a final good with price `p`. -/
noncomputable def spilloverDemand (η py pys E p : ℝ) : ℝ :=
  (p / spilloverPriceIndex η py pys) ^ (-η) * (E / spilloverPriceIndex η py pys)

/-- Feenstra, p. 352: the steady-state growth rate `[L/α − (σ−1)ρ]/σ` of varieties in an
economy (or integrated world) with `L` workers, (10.28) and (10.32). -/
noncomputable def spilloverGrowthRate (σ α ρ L : ℝ) : ℝ := (L / α - (σ - 1) * ρ) / σ

/-- The price index (10.31) is the Chapter 5 CES price index (5.25) over the two final goods
with unit weights. -/
lemma spilloverPriceIndex_eq_border (η py pys : ℝ) :
    spilloverPriceIndex η py pys =
      Feenstra.GravityIncreasingReturns.borderPriceIndex (fun _ => 1) ![py, pys] η := by
  simp [spilloverPriceIndex, Feenstra.GravityIncreasingReturns.borderPriceIndex,
    Fin.sum_univ_two]

/-- The demands (10.30) are the Chapter 5 CES demands (5.24). -/
lemma spilloverDemand_eq_border (η py pys E : ℝ) (i : Fin 2) :
    spilloverDemand η py pys E (![py, pys] i) =
      Feenstra.GravityIncreasingReturns.borderDemand (fun _ => 1) ![py, pys] η E i := by
  simp [spilloverDemand, Feenstra.GravityIncreasingReturns.borderDemand,
    spilloverPriceIndex_eq_border]

/-- The price index (10.31) is positive. -/
lemma spilloverPriceIndex_pos {η py pys : ℝ} (hpy : 0 < py) (hpys : 0 < pys) :
    0 < spilloverPriceIndex η py pys :=
  rpow_pos_of_pos (add_pos (rpow_pos_of_pos hpy _) (rpow_pos_of_pos hpys _)) _

/-- Feenstra, (10.30), p. 353: for `η > 1`, positive prices and expenditure `E > 0`, the demands
`y = (p_y/P)^{−η}(E/P)`, `y* = (p_y*/P)^{−η}(E/P)` exhaust the budget and maximise the utility
(10.29) over all nonnegative, nonzero bundles costing at most `E`. -/
theorem equation_10_30 {η py pys E : ℝ} (hη : 1 < η) (hpy : 0 < py) (hpys : 0 < pys)
    (hE : 0 < E) :
    py * spilloverDemand η py pys E py + pys * spilloverDemand η py pys E pys = E ∧
    ∀ y ys : ℝ, 0 ≤ y → 0 ≤ ys → 0 < y + ys → py * y + pys * ys ≤ E →
      spilloverUtility η y ys ≤
        spilloverUtility η (spilloverDemand η py pys E py) (spilloverDemand η py pys E pys) := by
  have hN : ∀ i : Fin 2, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hp : ∀ i : Fin 2, 0 < ![py, pys] i := by
    intro i; fin_cases i
    · exact hpy
    · exact hpys
  have hd0 := spilloverDemand_eq_border η py pys E 0
  have hd1 := spilloverDemand_eq_border η py pys E 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd0 hd1
  have hη0 : 0 < η := by linarith
  set ρ := (η - 1) / η with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hη0
  have hexp : 0 < η / (η - 1) := div_pos hη0 (by linarith)
  refine ⟨?_, fun y ys hy hys hpos hbud => ?_⟩
  · have := Feenstra.GravityIncreasingReturns.border_demand_budget E hN hp hη.ne'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at this
    rw [hd0, hd1]
    exact this
  · have h524 := Feenstra.GravityIncreasingReturns.equation_5_24 hN hp hη hE ![y, ys]
      (by intro i; fin_cases i
          · exact hy
          · exact hys)
      (by simpa [Fin.sum_univ_two] using hbud)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h524
    rw [← hd0, ← hd1] at h524
    have hin : 0 < y ^ ρ + ys ^ ρ := by
      rcases hy.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos h _) (rpow_nonneg hys _)
      · subst h
        have : 0 < ys := by linarith
        exact add_pos_of_nonneg_of_pos (rpow_nonneg le_rfl _) (rpow_pos_of_pos this _)
    unfold spilloverUtility
    exact Real.log_le_log (rpow_pos_of_pos hin _)
      (rpow_le_rpow hin.le h524 hexp.le)

/-- Feenstra, p. 353: at the demands (10.30), utility (10.29) equals `ln(E/P)`, the log of real
expenditure. -/
theorem equation_10_29_logRealExpenditure {η py pys E : ℝ} (hη : 1 < η) (hpy : 0 < py)
    (hpys : 0 < pys) (hE : 0 < E) :
    spilloverUtility η (spilloverDemand η py pys E py) (spilloverDemand η py pys E pys) =
      Real.log (E / spilloverPriceIndex η py pys) := by
  have hN : ∀ i : Fin 2, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hp : ∀ i : Fin 2, 0 < ![py, pys] i := by
    intro i; fin_cases i
    · exact hpy
    · exact hpys
  have hη0 : 0 < η := by linarith
  have h525 := Feenstra.GravityIncreasingReturns.equation_5_25 hN hp hη0.ne' hη.ne' hE
  simp only [Fin.sum_univ_two, one_mul] at h525
  have hd0 := spilloverDemand_eq_border η py pys E 0
  have hd1 := spilloverDemand_eq_border η py pys E 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd0 hd1
  rw [← hd0, ← hd1, ← spilloverPriceIndex_eq_border] at h525
  have hP := spilloverPriceIndex_pos (η := η) hpy hpys
  unfold spilloverUtility
  have hη1 : η - 1 ≠ 0 := by linarith
  rw [h525, ← rpow_mul (div_pos hE hP).le, show (η - 1) / η * (η / (η - 1)) = 1 by
    field_simp, rpow_one]

/-- Feenstra, (10.26)–(10.28), p. 352: in a steady state with `ẇ = 0`, full employment
`L = X + αg` and the arbitrage condition `(1/(σ−1))(X/α) − g = ρ` hold iff
`g = [L/α − (σ−1)ρ]/σ` and `X = L − αg`. -/
theorem spillover_steadyState_iff {σ α ρ L X g : ℝ} (hσ : 1 < σ) (hα : 0 < α) :
    (L = X + α * g ∧ (1 / (σ - 1)) * (X / α) - g = ρ) ↔
      (g = spilloverGrowthRate σ α ρ L ∧ X = L - α * g) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  unfold spilloverGrowthRate
  constructor
  · rintro ⟨h1, h2⟩
    have hX : X = L - α * g := by linarith
    refine ⟨?_, hX⟩
    rw [hX] at h2
    field_simp at h2 ⊢
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [h2, h1]
    field_simp
    ring

/-- Feenstra, (10.32), p. 353, the "blown-up autarky" argument. Suppose intermediate inputs are
freely traded at a common wage `w > 0` (so every input variety has the same output `x` and
profit `π = wx/(σ−1)`), knowledge spills over completely (a new variety costs `α/(N + N*)`
workers in either country, nominal cost `F = αw/(N + N*)`), and the wage is constant. If each
country's labour market clears, `L = Nx + (α/(N+N*))Ṅ` and `L* = N*x + (α/(N+N*))Ṅ*`, and
the arbitrage condition (10.25) holds for the world, `π/F − (Ṅ + Ṅ*)/(N + N*) = ρ`, then world
variety grows at `g_w = [(L + L*)/α − (σ−1)ρ]/σ`: the autarky rate (10.28) of one economy with
`L + L*` workers. -/
theorem equation_10_32 {σ α ρ L Ls N Ns x w Nd Nsd : ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (hN : 0 < N) (hNs : 0 < Ns) (hw : 0 < w)
    (hfe : L = N * x + α / (N + Ns) * Nd) (hfes : Ls = Ns * x + α / (N + Ns) * Nsd)
    (harb : (w * x / (σ - 1)) / (α * w / (N + Ns)) - (Nd + Nsd) / (N + Ns) = ρ) :
    (Nd + Nsd) / (N + Ns) = spilloverGrowthRate σ α ρ (L + Ls) ∧
      L + Ls = (N + Ns) * x + α * ((Nd + Nsd) / (N + Ns)) := by
  have hNw : 0 < N + Ns := add_pos hN hNs
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hworld : L + Ls = (N + Ns) * x + α * ((Nd + Nsd) / (N + Ns)) := by
    rw [hfe, hfes]; field_simp; ring
  have harb' : (1 / (σ - 1)) * ((N + Ns) * x / α) - (Nd + Nsd) / (N + Ns) = ρ := by
    rw [← harb]; field_simp
  exact ⟨((spillover_steadyState_iff hσ hα).1 ⟨hworld, harb'⟩).1, hworld⟩

/-- Feenstra, p. 353: the scale effect of integration with knowledge spillovers,
`g_w − g_a = L*/(ασ)`, positive when `L* > 0`, so world growth exceeds the home autarky rate
(and, symmetrically, the foreign one). -/
theorem spillover_scaleEffect {σ α ρ L Ls : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hLs : 0 < Ls) :
    spilloverGrowthRate σ α ρ (L + Ls) - spilloverGrowthRate σ α ρ L = Ls / (α * σ) ∧
      spilloverGrowthRate σ α ρ L < spilloverGrowthRate σ α ρ (L + Ls) := by
  have hσ0 : 0 < σ := by linarith
  have e : spilloverGrowthRate σ α ρ (L + Ls) - spilloverGrowthRate σ α ρ L = Ls / (α * σ) := by
    unfold spilloverGrowthRate; field_simp; ring
  exact ⟨e, by have := div_pos hLs (mul_pos hα hσ0); linarith⟩

/-- Feenstra, p. 352: the steady-state growth rate is positive iff `L/α > (σ−1)ρ`. -/
theorem spilloverGrowthRate_pos_iff {σ α ρ L : ℝ} (hσ : 0 < σ) :
    0 < spilloverGrowthRate σ α ρ L ↔ (σ - 1) * ρ < L / α := by
  unfold spilloverGrowthRate
  rw [div_pos_iff_of_pos_right hσ, sub_pos]

/-- Feenstra, p. 354, semi-endogenous growth (Jones 1995): with innovation costs `α/N^β`,
`β < 1`, full employment reads `L = X + α g N^{1−β}` (with `g = Ṅ/N`). With fixed `L`,
`X ≥ 0`, `g ≥ 0` and `N → ∞`, the growth rate of varieties tends to zero. -/
theorem semiEndogenous_growth_tendsto_zero {α β L : ℝ} {N X g : ℝ → ℝ} (hα : 0 < α)
    (hβ : β < 1) (hNtop : Tendsto N atTop atTop) (hfe : ∀ t, L = X t + α * g t * N t ^ (1 - β))
    (hX : ∀ t, 0 ≤ X t) (hg : ∀ t, 0 ≤ g t) : Tendsto g atTop (𝓝 0) := by
  have hpow : Tendsto (fun t => N t ^ (-(1 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hNtop
  have hup : Tendsto (fun t => L / α * N t ^ (-(1 - β))) atTop (𝓝 0) := by
    simpa using hpow.const_mul (L / α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall hg) ?_
  filter_upwards [hNtop.eventually_gt_atTop 0] with t ht
  have hNp : 0 < N t ^ (1 - β) := rpow_pos_of_pos ht _
  have hle : α * g t * N t ^ (1 - β) ≤ L := by linarith [hfe t, hX t]
  rw [rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ hNp, le_div_iff₀ hα]
  nlinarith

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trade without knowledge spillovers: Feenstra (1996)

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 354–358, (10.33)–(10.40), the
Feenstra (1996) theorem and footnote 18.

Growth rates are log-derivatives: `ŵ = ẇ/w`, `g = Ṅ/N`, `X̂ = Ẋ/X`, and `Ṙ` is the nominal
interest rate.

* `equation_10_35`: the arbitrage condition (10.33) with full employment `X = L − αg` gives
  `g = L/(ασ) − ((σ−1)/σ)(Ṙ − ŵ)`; `equation_10_36` is the home-minus-foreign difference.
* `noSpillover_hasDerivAt_rpow_mul`: the log-derivative of `c u^a v^b` is `a û + b v̂`. From it,
  `noSpillover_finalPrice_hasDerivAt` (`p_y = wσ/[(σ−1)N^{1/(σ−1)}]` grows at `ŵ − g/(σ−1)`)
  and `noSpillover_output_hasDerivAt` (`y = N^{1/(σ−1)}X` grows at `g/(σ−1) + X̂`).
  `equation_10_37` and `equation_10_38` are the resulting differences.
* `noSpillover_priceRatio_of_demand`: the CES demands (10.30) give `p_y/p_y* = (y/y*)^{−1/η}`;
  `noSpillover_priceRatio_logDeriv`: then `p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)`.
* `feenstra1996_no_steadyState`: constant wages in both countries are inconsistent with
  (10.36)–(10.38) when `L > L*` (p. 355).
* `feenstra1996Delta` is `Δ` of (10.40); `equation_10_40`: `Δ > 1` for `η > 1`, `σ > 1`.
* `equation_10_39`: (10.36)–(10.38) imply
  `g − g* = Δ(L − L*)/(ασ) − Δ((σ−1)/(ησ))(X̂ − X̂*)`.
* `feenstra1996`: **Feenstra (1996) theorem** (a)–(c), as a conditional limit theorem with the
  book's two unstated asymptotic hypotheses made explicit: `X̂ − X̂* → 0` (the book "presumes"
  it) and (a) `g → g_a` (deferred by the book to Problem 10.5; derived there in
  `feenstra1996_of_problem_10_5` from explicit hypotheses on `ṡ/s` and `ġ`). Then
  (b) `g* → g_a* − (Δ−1)(L−L*)/(ασ) < g_a*`, and (c) `ŵ − ŵ* → Δ(1 − 1/η)(L−L*)/[ασ(σ−1)] > 0`,
  `p̂_y − p̂_y* → −Δ(L−L*)/[ασ η(σ−1)] < 0`.
* `feenstra1996_instance`: constant paths satisfying every hypothesis (non-vacuity);
  `feenstra1996_without_hypothesis_false`: without `X̂ − X̂* → 0` conclusion (b) fails.
* `noSpillover_priceIndex_hasDerivAt`: the CES price index (10.31) grows at the
  expenditure-share-weighted average of `p̂_y` and `p̂_y*`;
  `feenstra1996_priceIndex_tendsto` and `feenstra1996_footnote18`: footnote 18 / p. 357 made
  precise at the level of asymptotic growth rates, with `w* = 1`. The foreign price index under
  trade eventually grows faster than in autarky iff `η > σ + 1`. This is the reverse of the
  printed direction (see the notes: correction 3).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Filter Topology

/-- Feenstra, (10.40), p. 356: `Δ = [1 − (η−1)/(ησ)]⁻¹`. -/
noncomputable def feenstra1996Delta (η σ : ℝ) : ℝ := (1 - (η - 1) / (η * σ))⁻¹

/-- Feenstra, p. 355: the price of the final good, `p_y = wσ/[(σ−1)N^{1/(σ−1)}]`, its marginal
cost when inputs sell at `wσ/(σ−1)`. -/
noncomputable def noSpilloverFinalPrice (σ w N : ℝ) : ℝ := w * σ / ((σ - 1) * N ^ (1 / (σ - 1)))

/-- Feenstra, (10.35), p. 355: the arbitrage condition (10.33),
`(1/(σ−1))(X/α) + ŵ − g = Ṙ`, with full employment `X = L − αg`, gives
`g = L/(ασ) − ((σ−1)/σ)(Ṙ − ŵ)`. -/
theorem equation_10_35 {σ α L X g Rd wh : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hfe : X = L - α * g)
    (harb : (1 / (σ - 1)) * (X / α) + wh - g = Rd) :
    g = L / (α * σ) - ((σ - 1) / σ) * (Rd - wh) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  rw [hfe] at harb
  field_simp at harb ⊢
  linarith

/-- Feenstra, (10.36), p. 355: the difference of the two growth rates (10.35),
`g − g* = (L − L*)/(ασ) + ((σ−1)/σ)(ŵ − ŵ*)`. -/
theorem equation_10_36 {σ α L Ls g gs Rd wh whs : ℝ}
    (hg : g = L / (α * σ) - ((σ - 1) / σ) * (Rd - wh))
    (hgs : gs = Ls / (α * σ) - ((σ - 1) / σ) * (Rd - whs)) :
    g - gs = (L - Ls) / (α * σ) + ((σ - 1) / σ) * (wh - whs) := by
  rw [hg, hgs]; ring

/-- The log-derivative of `c u^a v^b`: if `u, v > 0` are differentiable at `t`, then
`d/dt [c u^a v^b] = c u^a v^b (a u̇/u + b v̇/v)`. -/
theorem noSpillover_hasDerivAt_rpow_mul {u v : ℝ → ℝ} {u' v' c a b t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : 0 < u t) (hv0 : 0 < v t) :
    HasDerivAt (fun s => c * (u s ^ a * v s ^ b))
      (c * (u t ^ a * v t ^ b) * (a * (u' / u t) + b * (v' / v t))) t := by
  have h := ((hu.rpow_const (p := a) (Or.inl hu0.ne')).mul
    (hv.rpow_const (p := b) (Or.inl hv0.ne'))).const_mul c
  refine h.congr_deriv ?_
  rw [rpow_sub_one hu0.ne', rpow_sub_one hv0.ne']
  field_simp

/-- Feenstra, p. 355: along differentiable paths `w(t), N(t) > 0`, the final-good price
`p_y = wσ/[(σ−1)N^{1/(σ−1)}]` grows at `ŵ − g/(σ−1)`. -/
theorem noSpillover_finalPrice_hasDerivAt {σ : ℝ} {w N : ℝ → ℝ} {w' N' t : ℝ} (hσ : 1 < σ)
    (hw : HasDerivAt w w' t) (hN : HasDerivAt N N' t) (hw0 : 0 < w t) (hN0 : 0 < N t) :
    HasDerivAt (fun s => noSpilloverFinalPrice σ (w s) (N s))
      (noSpilloverFinalPrice σ (w t) (N t) * (w' / w t - (N' / N t) / (σ - 1))) t := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hform : ∀ s, 0 < N s → noSpilloverFinalPrice σ (w s) (N s) =
      σ / (σ - 1) * (w s ^ (1 : ℝ) * N s ^ (-(1 / (σ - 1)))) := by
    intro s hs
    rw [noSpilloverFinalPrice, rpow_one, rpow_neg hs.le]
    field_simp
  have h := noSpillover_hasDerivAt_rpow_mul (c := σ / (σ - 1)) (a := 1) (b := -(1 / (σ - 1)))
    hw hN hw0 hN0
  have hev : (fun s => noSpilloverFinalPrice σ (w s) (N s)) =ᶠ[𝓝 t]
      (fun s => σ / (σ - 1) * (w s ^ (1 : ℝ) * N s ^ (-(1 / (σ - 1))))) := by
    filter_upwards [hN.continuousAt.eventually (lt_mem_nhds hN0)] with s hs
    exact hform s hs
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← hform t hN0]
  ring

/-- Feenstra, p. 356: along differentiable paths `N(t), X(t) > 0`, final output
`y = N^{1/(σ−1)}X` grows at `g/(σ−1) + X̂`. -/
theorem noSpillover_output_hasDerivAt {σ : ℝ} {N X : ℝ → ℝ} {N' X' t : ℝ}
    (hN : HasDerivAt N N' t) (hX : HasDerivAt X X' t) (hN0 : 0 < N t) (hX0 : 0 < X t) :
    HasDerivAt (fun s => N s ^ (1 / (σ - 1)) * X s)
      (N t ^ (1 / (σ - 1)) * X t * ((N' / N t) / (σ - 1) + X' / X t)) t := by
  have h := noSpillover_hasDerivAt_rpow_mul (c := 1) (a := 1 / (σ - 1)) (b := 1) hN hX hN0 hX0
  simp only [one_mul, rpow_one] at h
  refine h.congr_deriv ?_
  ring

/-- Feenstra, (10.37), p. 355: with `p̂_y = ŵ − g/(σ−1)` at home and abroad,
`p̂_y − p̂_y* = (ŵ − ŵ*) − (g − g*)/(σ−1)`. -/
theorem equation_10_37 {σ g gs wh whs ph phs : ℝ} (hp : ph = wh - g / (σ - 1))
    (hps : phs = whs - gs / (σ - 1)) :
    ph - phs = (wh - whs) - (g - gs) / (σ - 1) := by
  rw [hp, hps]; ring

/-- Feenstra, p. 356: the CES demands (10.30) for the two final goods imply
`p_y/p_y* = (y/y*)^{−1/η}`. -/
theorem noSpillover_priceRatio_of_demand {η py pys E : ℝ} (hη : 0 < η) (hpy : 0 < py)
    (hpys : 0 < pys) :
    py / pys = (spilloverDemand η py pys E py / spilloverDemand η py pys E pys) ^ (-(1 / η)) ∨
      E = 0 := by
  rcases eq_or_ne E 0 with hE | hE
  · exact Or.inr hE
  left
  have hP := spilloverPriceIndex_pos (η := η) hpy hpys
  set P := spilloverPriceIndex η py pys
  have hratio : spilloverDemand η py pys E py / spilloverDemand η py pys E pys =
      (py / pys) ^ (-η) := by
    unfold spilloverDemand
    rw [mul_div_mul_right _ _ (div_ne_zero hE hP.ne'),
      ← div_rpow (div_pos hpy hP).le (div_pos hpys hP).le, div_div_div_cancel_right₀ hP.ne']
  rw [hratio, ← rpow_mul (div_pos hpy hpys).le, show -η * -(1 / η) = 1 by field_simp, rpow_one]

/-- Feenstra, p. 356: if `p_y/p_y* = (y/y*)^{−1/η}` along positive differentiable paths, then
`p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)`. -/
theorem noSpillover_priceRatio_logDeriv {η : ℝ} {py pys y ys : ℝ → ℝ} {py' pys' y' ys' t : ℝ}
    (hpy : HasDerivAt py py' t) (hpys : HasDerivAt pys pys' t) (hy : HasDerivAt y y' t)
    (hys : HasDerivAt ys ys' t) (hpy0 : ∀ s, 0 < py s) (hpys0 : ∀ s, 0 < pys s)
    (hy0 : ∀ s, 0 < y s) (hys0 : ∀ s, 0 < ys s)
    (hrel : ∀ s, py s / pys s = (y s / ys s) ^ (-(1 / η))) :
    py' / py t - pys' / pys t = -(1 / η) * (y' / y t - ys' / ys t) := by
  have hlog : (fun s => Real.log (py s) - Real.log (pys s)) =
      (fun s => -(1 / η) * (Real.log (y s) - Real.log (ys s))) := by
    funext s
    rw [← Real.log_div (hpy0 s).ne' (hpys0 s).ne', hrel s,
      Real.log_rpow (div_pos (hy0 s) (hys0 s)), Real.log_div (hy0 s).ne' (hys0 s).ne']
  have h1 : HasDerivAt (fun s => Real.log (py s) - Real.log (pys s))
      (py' / py t - pys' / pys t) t := (hpy.log (hpy0 t).ne').sub (hpys.log (hpys0 t).ne')
  have h2 : HasDerivAt (fun s => -(1 / η) * (Real.log (y s) - Real.log (ys s)))
      (-(1 / η) * (y' / y t - ys' / ys t)) t :=
    ((hy.log (hy0 t).ne').sub (hys.log (hys0 t).ne')).const_mul (-(1 / η))
  rw [hlog] at h1
  exact h1.unique h2

/-- Feenstra, (10.38), p. 356: combining `p̂_y − p̂_y* = −(1/η)(ŷ − ŷ*)` with
`ŷ = g/(σ−1) + X̂` (and the same abroad) gives
`p̂_y − p̂_y* = −(1/η)[(g − g*)/(σ−1) + X̂ − X̂*]`. -/
theorem equation_10_38 {σ η g gs ph phs yh yhs Xh Xhs : ℝ}
    (hrel : ph - phs = -(1 / η) * (yh - yhs)) (hy : yh = g / (σ - 1) + Xh)
    (hys : yhs = gs / (σ - 1) + Xhs) :
    ph - phs = -(1 / η) * ((g - gs) / (σ - 1) + (Xh - Xhs)) := by
  rw [hrel, hy, hys]; ring

/-- Feenstra, (10.40), p. 356: `1 − (η−1)/(ησ) ∈ (0, 1)` for `η > 1`, `σ > 1`. -/
lemma feenstra1996_denom_mem {η σ : ℝ} (hη : 1 < η) (hσ : 1 < σ) :
    0 < 1 - (η - 1) / (η * σ) ∧ 1 - (η - 1) / (η * σ) < 1 := by
  have hησ : 0 < η * σ := by positivity
  constructor
  · rw [sub_pos, div_lt_one hησ]; nlinarith
  · have : 0 < (η - 1) / (η * σ) := div_pos (by linarith) hησ
    linarith

/-- Feenstra, (10.40), p. 356: `Δ > 1` for `η > 1` and `σ > 1`. -/
theorem equation_10_40 {η σ : ℝ} (hη : 1 < η) (hσ : 1 < σ) : 1 < feenstra1996Delta η σ := by
  obtain ⟨h0, h1⟩ := feenstra1996_denom_mem hη hσ
  exact one_lt_inv_iff₀.2 ⟨h0, h1⟩

/-- Feenstra, (10.39), p. 356: (10.36)–(10.38) imply the fundamental relation
`g − g* = Δ(L − L*)/(ασ) − Δ((σ−1)/(ησ))(X̂ − X̂*)`. Here `d = g − g*`, `ω = ŵ − ŵ*`,
`pd = p̂_y − p̂_y*`, `ξ = X̂ − X̂*`. -/
theorem equation_10_39 {σ η α L Ls d ω pd ξ : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (h36 : d = (L - Ls) / (α * σ) + ((σ - 1) / σ) * ω) (h37 : pd = ω - d / (σ - 1))
    (h38 : pd = -(1 / η) * (d / (σ - 1) + ξ)) :
    d = feenstra1996Delta η σ * ((L - Ls) / (α * σ)) -
      feenstra1996Delta η σ * ((σ - 1) / (η * σ)) * ξ := by
  obtain ⟨h0, -⟩ := feenstra1996_denom_mem hη hσ
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := by linarith
  have hη0 : η ≠ 0 := by linarith
  have hω : ω = d / (σ - 1) - (1 / η) * (d / (σ - 1) + ξ) := by linarith
  have key : d * (1 - (η - 1) / (η * σ)) = (L - Ls) / (α * σ) - ((σ - 1) / (η * σ)) * ξ := by
    have e : ((σ - 1) / σ) * (d / (σ - 1) - (1 / η) * (d / (σ - 1) + ξ)) =
        d * ((η - 1) / (η * σ)) - ((σ - 1) / (η * σ)) * ξ := by
      field_simp; ring
    have h36' : d = (L - Ls) / (α * σ) + (d * ((η - 1) / (η * σ)) - ((σ - 1) / (η * σ)) * ξ) := by
      rw [← e, ← hω]; exact h36
    linear_combination h36'
  unfold feenstra1996Delta
  have e2 : (1 - (η - 1) / (η * σ))⁻¹ * ((L - Ls) / (α * σ)) -
      (1 - (η - 1) / (η * σ))⁻¹ * ((σ - 1) / (η * σ)) * ξ =
      (1 - (η - 1) / (η * σ))⁻¹ * ((L - Ls) / (α * σ) - ((σ - 1) / (η * σ)) * ξ) := by ring
  rw [e2, ← key, mul_comm d, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

/-- Feenstra, **Feenstra (1996) theorem**, pp. 356–357, with its asymptotic hypotheses made
explicit. Let the home country be larger, `L > L*`, with `η > 1`, `σ > 1`, `α > 0`, and let the
paths `g, g*` (variety growth), `ω = ŵ − ŵ*`, `pd = p̂_y − p̂_y*` and `ξ = X̂ − X̂*` satisfy
(10.36)–(10.38) at every date. Assume `ξ → 0` (the book: "we can safely presume") and
(a) `g → g_a = [L/α − (σ−1)ρ]/σ` (the book defers this to Problem 10.5; see
`feenstra1996_of_problem_10_5`). Then
(b) `g* → g_a* − (Δ−1)(L−L*)/(ασ)`, which is below `g_a* = [L*/α − (σ−1)ρ]/σ`;
(c) `ŵ − ŵ* → Δ(1 − 1/η)(L−L*)/[ασ(σ−1)] > 0` and `p̂_y − p̂_y* → −Δ(L−L*)/[ασ η(σ−1)] < 0`.
The gap `g − g*` tends to `Δ(L−L*)/(ασ)`, the autarky gap magnified by `Δ > 1`. -/
theorem feenstra1996 {σ η α ρ L Ls : ℝ} {g gs ω pd ξ : ℝ → ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hL : Ls < L)
    (h36 : ∀ t, g t - gs t = (L - Ls) / (α * σ) + ((σ - 1) / σ) * ω t)
    (h37 : ∀ t, pd t = ω t - (g t - gs t) / (σ - 1))
    (h38 : ∀ t, pd t = -(1 / η) * ((g t - gs t) / (σ - 1) + ξ t))
    (hξ : Tendsto ξ atTop (𝓝 0)) (ha : Tendsto g atTop (𝓝 (spilloverGrowthRate σ α ρ L))) :
    Tendsto (fun t => g t - gs t) atTop
        (𝓝 (feenstra1996Delta η σ * ((L - Ls) / (α * σ)))) ∧
      Tendsto gs atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
        (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)))) ∧
      spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)) <
        spilloverGrowthRate σ α ρ Ls ∧
      Tendsto ω atTop (𝓝 (feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) /
        (σ - 1))) ∧
      0 < feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) / (σ - 1) ∧
      Tendsto pd atTop (𝓝 (-(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)))) ∧
      -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)) < 0 := by
  set A := (L - Ls) / (α * σ) with hA
  set Δ := feenstra1996Delta η σ with hΔ
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hη0 : 0 < η := by linarith
  have hApos : 0 < A := div_pos (by linarith) (mul_pos hα hσ0)
  have hΔ1 : 1 < Δ := equation_10_40 hη hσ
  have h39 : ∀ t, g t - gs t = Δ * A - Δ * ((σ - 1) / (η * σ)) * ξ t := fun t =>
    equation_10_39 hσ hη (h36 t) (h37 t) (h38 t)
  have hd : Tendsto (fun t => g t - gs t) atTop (𝓝 (Δ * A)) := by
    have : Tendsto (fun t => Δ * A - Δ * ((σ - 1) / (η * σ)) * ξ t) atTop
        (𝓝 (Δ * A - Δ * ((σ - 1) / (η * σ)) * 0)) :=
      tendsto_const_nhds.sub (hξ.const_mul _)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun t => (h39 t).symm
  have hgap : spilloverGrowthRate σ α ρ L - spilloverGrowthRate σ α ρ Ls = A := by
    rw [hA]; unfold spilloverGrowthRate; field_simp; ring
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha.sub hd
    have e : spilloverGrowthRate σ α ρ L - Δ * A = spilloverGrowthRate σ α ρ Ls - (Δ - 1) * A := by
      linarith
    rw [e] at this
    exact this.congr fun t => by ring
  · nlinarith
  · -- `ω = pd + d/(σ−1)` with `pd = −(1/η)(d/(σ−1) + ξ)`
    have hpd : Tendsto pd atTop (𝓝 (-(1 / η) * (Δ * A / (σ - 1) + 0))) := by
      have := ((hd.div_const (σ - 1)).add hξ).const_mul (-(1 / η))
      exact this.congr fun t => (h38 t).symm
    have hω := hpd.add (hd.div_const (σ - 1))
    have e : -(1 / η) * (Δ * A / (σ - 1) + 0) + Δ * A / (σ - 1) =
        Δ * (1 - 1 / η) * A / (σ - 1) := by ring
    rw [e] at hω
    exact hω.congr fun t => by rw [h37 t]; ring
  · have : 0 < 1 - 1 / η := by
      rw [sub_pos, div_lt_one hη0]; exact hη
    positivity
  · have := ((hd.div_const (σ - 1)).add hξ).const_mul (-(1 / η))
    have e : -(1 / η) * (Δ * A / (σ - 1) + 0) = -(Δ * A) / (η * (σ - 1)) := by
      field_simp; ring
    rw [e] at this
    exact this.congr fun t => (h38 t).symm
  · have : 0 < Δ * A := mul_pos (by linarith) hApos
    have : 0 < η * (σ - 1) := mul_pos hη0 hσ1
    rw [neg_div]
    exact neg_neg_of_pos (by positivity)

/-- Feenstra, p. 355: no steady state with constant wages in both countries. If `ŵ = ŵ* = 0`
and `X̂ = X̂* = 0` at some date, (10.36)–(10.38) cannot all hold when `L > L*`: (10.36) gives
`g − g* = (L−L*)/(ασ)` while (10.39) gives `Δ` times that, and `Δ > 1`. -/
theorem feenstra1996_no_steadyState {σ η α L Ls d pd : ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hL : Ls < L) :
    ¬ (d = (L - Ls) / (α * σ) + ((σ - 1) / σ) * 0 ∧ pd = 0 - d / (σ - 1) ∧
        pd = -(1 / η) * (d / (σ - 1) + 0)) := by
  rintro ⟨h36, h37, h38⟩
  have h39 := equation_10_39 hσ hη h36 h37 h38
  have hΔ := equation_10_40 hη hσ
  have hA : 0 < (L - Ls) / (α * σ) := div_pos (by linarith) (mul_pos hα (by linarith))
  rw [mul_zero, add_zero] at h36
  rw [mul_zero, sub_zero, h36] at h39
  nlinarith

/-- `Δ = 4/3` at `η = σ = 2`. -/
lemma feenstra1996Delta_two_two : feenstra1996Delta 2 2 = 4 / 3 := by
  norm_num [feenstra1996Delta]

/-- Non-vacuity of `feenstra1996`: with `σ = η = 2`, `α = 1`, `ρ = 0`, `L = 2`, `L* = 1`
(so `g_a = 1`, `g_a* = 1/2`, `Δ = 4/3`), the constant paths `g = 1`, `g* = 1/3`,
`ŵ − ŵ* = 1/3`, `p̂_y − p̂_y* = −1/3`, `X̂ − X̂* = 0` satisfy every hypothesis. -/
theorem feenstra1996_instance :
    (∀ _t : ℝ, (1 : ℝ) - 1 / 3 = (2 - 1) / (1 * 2) + ((2 - 1) / 2) * (1 / 3)) ∧
    (∀ _t : ℝ, (-1 / 3 : ℝ) = 1 / 3 - (1 - 1 / 3) / (2 - 1)) ∧
    (∀ _t : ℝ, (-1 / 3 : ℝ) = -(1 / 2) * ((1 - 1 / 3) / (2 - 1) + 0)) ∧
    Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 (spilloverGrowthRate 2 1 0 2)) ∧
    spilloverGrowthRate 2 1 0 1 - (feenstra1996Delta 2 2 - 1) * ((2 - 1) / (1 * 2)) = 1 / 3 := by
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, tendsto_const_nhds,
    ?_, ?_⟩
  · have : spilloverGrowthRate 2 1 0 2 = 1 := by norm_num [spilloverGrowthRate]
    rw [this]; exact tendsto_const_nhds
  · rw [feenstra1996Delta_two_two]; norm_num [spilloverGrowthRate]

/-- The missing hypothesis of the Feenstra (1996) theorem matters: without `X̂ − X̂* → 0`,
conclusion (b) can fail. With `σ = η = 2`, `α = 1`, `ρ = 0`, `L = 2`, `L* = 1`, the constant
paths `g = 1`, `g* = 2/3`, `ŵ − ŵ* = −1/3`, `p̂_y − p̂_y* = −2/3`, `X̂ − X̂* = 1` satisfy
(10.36)–(10.38) and (a), but `g* → 2/3`, not the theorem's `1/3`. -/
theorem feenstra1996_without_hypothesis_false :
    ¬ ∀ g gs ω pd ξ : ℝ → ℝ,
      (∀ t, g t - gs t = (2 - 1) / (1 * 2) + ((2 - 1) / 2) * ω t) →
      (∀ t, pd t = ω t - (g t - gs t) / (2 - 1)) →
      (∀ t, pd t = -(1 / 2) * ((g t - gs t) / (2 - 1) + ξ t)) →
      Tendsto g atTop (𝓝 (spilloverGrowthRate 2 1 0 2)) →
      Tendsto gs atTop (𝓝 (spilloverGrowthRate 2 1 0 1 -
        (feenstra1996Delta 2 2 - 1) * ((2 - 1) / (1 * 2)))) := by
  intro h
  have hg : spilloverGrowthRate 2 1 0 2 = 1 := by norm_num [spilloverGrowthRate]
  have := h (fun _ => 1) (fun _ => 2 / 3) (fun _ => -1 / 3) (fun _ => -2 / 3) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (by rw [hg]; exact tendsto_const_nhds)
  have hlim := tendsto_nhds_unique tendsto_const_nhds this
  rw [feenstra1996Delta_two_two] at hlim
  norm_num [spilloverGrowthRate] at hlim

/-- Feenstra, (10.31), p. 353: along positive differentiable price paths the CES price index
grows at the share-weighted average `P̂ = s p̂_y + (1 − s) p̂_y*`, where
`s = p_y^{1−η}/(p_y^{1−η} + (p_y*)^{1−η})` is the expenditure share of the home good. -/
theorem noSpillover_priceIndex_hasDerivAt {η : ℝ} {py pys : ℝ → ℝ} {py' pys' t : ℝ}
    (hη : η ≠ 1) (hpy : HasDerivAt py py' t) (hpys : HasDerivAt pys pys' t) (hpy0 : 0 < py t)
    (hpys0 : 0 < pys t) :
    HasDerivAt (fun s => spilloverPriceIndex η (py s) (pys s))
      (spilloverPriceIndex η (py t) (pys t) *
        ((py t ^ (1 - η) / (py t ^ (1 - η) + pys t ^ (1 - η))) * (py' / py t) +
          (1 - py t ^ (1 - η) / (py t ^ (1 - η) + pys t ^ (1 - η))) * (pys' / pys t))) t := by
  have h1η : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have ha := hpy.rpow_const (p := 1 - η) (Or.inl hpy0.ne')
  have hb := hpys.rpow_const (p := 1 - η) (Or.inl hpys0.ne')
  have hS : 0 < py t ^ (1 - η) + pys t ^ (1 - η) :=
    add_pos (rpow_pos_of_pos hpy0 _) (rpow_pos_of_pos hpys0 _)
  have h := (ha.add hb).rpow_const (p := 1 / (1 - η)) (Or.inl hS.ne')
  simp only [Pi.add_apply] at h
  refine h.congr_deriv ?_
  unfold spilloverPriceIndex
  rw [rpow_sub_one hpy0.ne', rpow_sub_one hpys0.ne', rpow_sub_one hS.ne']
  have hA := (rpow_pos_of_pos hpy0 (1 - η)).ne'
  have hB := (rpow_pos_of_pos hpys0 (1 - η)).ne'
  field_simp
  ring

/-- Footnote 18 (p. 357) at the level of growth rates, with the foreign wage as numeraire
(`w* = 1`): if the foreign price index grows at `P̂ = s p̂_y + (1 − s) p̂_y*`, with
`p̂_y* = −g*/(σ−1)` and `p̂_y = p̂_y* + (p̂_y − p̂_y*)`, the home good's share `s → 1` (the home
good becomes ever cheaper, (c)), `g* → G` and `p̂_y − p̂_y* → Pl`, then
`P̂ → −G/(σ−1) + Pl`. -/
theorem feenstra1996_priceIndex_tendsto {σ G Pl : ℝ} {sh gs pd Ph : ℝ → ℝ}
    (hP : ∀ t, Ph t = sh t * (-gs t / (σ - 1) + pd t) + (1 - sh t) * (-gs t / (σ - 1)))
    (hs : Tendsto sh atTop (𝓝 1)) (hgs : Tendsto gs atTop (𝓝 G))
    (hpd : Tendsto pd atTop (𝓝 Pl)) : Tendsto Ph atTop (𝓝 (-G / (σ - 1) + Pl)) := by
  have h := (hs.mul ((hgs.neg.div_const (σ - 1)).add hpd)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul (hgs.neg.div_const (σ - 1)))
  rw [one_mul, sub_self, zero_mul, add_zero] at h
  exact h.congr fun t => by rw [hP t, neg_div]

/-- Feenstra, footnote 18 and p. 357, made precise at the level of asymptotic growth rates
(`w* = 1`). Under the limits of the Feenstra (1996) theorem, the foreign price index grows
asymptotically at `−[g_a* − (Δ−1)A]/(σ−1) − ΔA/[η(σ−1)]` under trade (with `A = (L−L*)/(ασ)`),
against `−g_a*/(σ−1)` in autarky. The difference is `A(Δ − 1 − Δ/η)/(σ−1)`, which is positive
(trade eventually raises the foreign price index relative to autarky) **iff `η > σ + 1`**.
The text states the reverse: a loss is possible when `η ≤ σ + 1` and the price index under trade
eventually exceeds autarky "when `η ≤ σ + 1`" (see the notes, correction 3). -/
theorem feenstra1996_footnote18 {σ η α ρ L Ls : ℝ} (hσ : 1 < σ) (hη : 1 < η) (hα : 0 < α)
    (hL : Ls < L) :
    (-(spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))) /
        (σ - 1) + -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1))) -
      (-spilloverGrowthRate σ α ρ Ls / (σ - 1)) =
      (L - Ls) / (α * σ) / (σ - 1) * (feenstra1996Delta η σ - 1 - feenstra1996Delta η σ / η) ∧
    (0 < (L - Ls) / (α * σ) / (σ - 1) * (feenstra1996Delta η σ - 1 - feenstra1996Delta η σ / η)
      ↔ σ + 1 < η) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hη0 : 0 < η := by linarith
  obtain ⟨hD, -⟩ := feenstra1996_denom_mem hη hσ
  have hApos : 0 < (L - Ls) / (α * σ) / (σ - 1) :=
    div_pos (div_pos (by linarith) (mul_pos hα hσ0)) hσ1
  refine ⟨by field_simp; ring, ?_⟩
  have key : feenstra1996Delta η σ - 1 - feenstra1996Delta η σ / η =
      (η - σ - 1) / (η * σ * (1 - (η - 1) / (η * σ))) := by
    have hne : 1 - η + η * σ ≠ 0 := by nlinarith
    have hDform : 1 - (η - 1) / (η * σ) = (1 - η + η * σ) / (η * σ) := by
      field_simp; ring
    unfold feenstra1996Delta
    rw [hDform, inv_div]
    field_simp
    ring
  rw [mul_pos_iff_of_pos_left hApos, key, div_pos_iff_of_pos_right (by positivity), sub_sub,
    sub_pos, add_comm]

/-- Non-vacuity of `feenstra1996_priceIndex_tendsto`: constant paths with `s = 1`. -/
theorem feenstra1996_priceIndex_instance :
    ∀ t : ℝ, (fun _ : ℝ => (-(1 / 3) / (2 - 1) + -(1 / 3) : ℝ)) t =
      (fun _ : ℝ => (1 : ℝ)) t * (-(fun _ : ℝ => (1 / 3 : ℝ)) t / (2 - 1) +
        (fun _ : ℝ => (-(1 / 3) : ℝ)) t) +
      (1 - (fun _ : ℝ => (1 : ℝ)) t) * (-(fun _ : ℝ => (1 / 3 : ℝ)) t / (2 - 1)) := by
  intro t; norm_num

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The nonsymmetric CES function and the Sato–Vartia index

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 363–364, (10.41)–(10.44).

* `varietyOutput` is the nonsymmetric CES production function (10.41),
  `y = (Σᵢ aᵢ xᵢ^{(σ−1)/σ})^{σ/(σ−1)}`, and `varietyUnitCost` its unit-cost function (10.42),
  `c(p, I) = (Σ_{i∈I} bᵢ pᵢ^{1−σ})^{1/(1−σ)}`, defined over any finite set `I` of inputs.
* `equation_10_42`: with `bᵢ = aᵢ^σ`, `c(p)` is the unit cost dual to (10.41): no bundle costing
  at most `Y` produces more than `Y/c(p)`, and the Shephard bundle `xᵢ = bᵢ(pᵢ/c)^{−σ}(Y/c)` costs
  exactly `Y` and produces exactly `Y/c(p)`. Proved by a change of variables from the CES
  utility-maximisation results of Chapter 5 (`equation_5_24`, `equation_5_25`).
* `varietyUnitCost_hasDerivAt`: Shephard's lemma for (10.42),
  `∂c/∂pᵢ = bᵢ (pᵢ/c)^{−σ}`, so the book's cost-minimising demands `xᵢ = y ∂c/∂pᵢ` are the
  bundles used below.
* `satoVartiaLogMean` is the logarithmic mean `L(a, b) = (a − b)/(ln a − ln b)`, with
  `L(a, a) = a`;
  `satoVartiaLogMean_mul_log_sub`: `L(a, b)(ln a − ln b) = a − b`; it is positive, symmetric and
  lies between `a` and `b` (`satoVartiaLogMean_mem_Icc`), as claimed on p. 364.
* `varietyShare_of_costMin`: at cost-minimising demands the expenditure shares are
  `bᵢ pᵢ^{1−σ} / Σⱼ bⱼ pⱼ^{1−σ}`, whatever the output level.
* `satoVartiaWeight_sum`: the weights (10.44) sum to one.
* `satoVartia`: **Sato (1976) / Vartia (1976) theorem** (10.43)–(10.44): with a fixed set of
  inputs and cost-minimising purchases in both periods, `c(pₜ, I)/c(pₜ₋₁, I) = P_SV`, the geometric
  mean of price ratios with logarithmic-mean weights (`satoVartia_of_scaled` is the form with
  demands proportional to `bᵢ pᵢ^{−σ}`, used again for the new-goods theorem).
* `satoVartia_instance`: a two-input instance with distinct shares (non-vacuity).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Finset

variable {ι : Type*}

/-- The logarithmic mean (Feenstra, p. 364): `L(a, b) = (a − b)/(ln a − ln b)` for `a ≠ b`, and
its limit `L(a, a) = a` on the diagonal. -/
noncomputable def satoVartiaLogMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- Feenstra, (10.41), p. 363: the nonsymmetric CES production function
`y = (Σᵢ aᵢ xᵢ^{(σ−1)/σ})^{σ/(σ−1)}` over a finite set of inputs. -/
noncomputable def varietyOutput [Fintype ι] (a : ι → ℝ) (σ : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, a i * x i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Feenstra, (10.42), p. 363: the CES unit-cost function over the input set `I`,
`c(p, I) = (Σ_{i∈I} bᵢ pᵢ^{1−σ})^{1/(1−σ)}`. -/
noncomputable def varietyUnitCost (b p : ι → ℝ) (σ : ℝ) (I : Finset ι) : ℝ :=
  (∑ i ∈ I, b i * p i ^ (1 - σ)) ^ (1 / (1 - σ))

/-- The expenditure share `sᵢ(I) = pᵢxᵢ / Σ_{j∈I} pⱼxⱼ` (Feenstra, p. 364). -/
noncomputable def varietyShare (p x : ι → ℝ) (I : Finset ι) (i : ι) : ℝ :=
  p i * x i / ∑ j ∈ I, p j * x j

/-- The Sato–Vartia weights (10.44), p. 364: normalised logarithmic means of the two periods'
expenditure shares. -/
noncomputable def satoVartiaWeight (p₀ p₁ x₀ x₁ : ι → ℝ) (I : Finset ι) (i : ι) : ℝ :=
  satoVartiaLogMean (varietyShare p₁ x₁ I i) (varietyShare p₀ x₀ I i) /
    ∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j)

/-- The Sato–Vartia price index `P_SV(pₜ₋₁, pₜ, xₜ₋₁, xₜ, I) = ∏_{i∈I} (pᵢₜ/pᵢₜ₋₁)^{wᵢ(I)}`
(10.43), p. 364. -/
noncomputable def satoVartiaIndex (p₀ p₁ x₀ x₁ : ι → ℝ) (I : Finset ι) : ℝ :=
  ∏ i ∈ I, (p₁ i / p₀ i) ^ satoVartiaWeight p₀ p₁ x₀ x₁ I i

/-- The logarithmic mean on the diagonal. -/
lemma satoVartiaLogMean_self (a : ℝ) : satoVartiaLogMean a a = a := by
  simp [satoVartiaLogMean]

/-- The logarithmic mean is symmetric. -/
lemma satoVartiaLogMean_comm (a b : ℝ) : satoVartiaLogMean a b = satoVartiaLogMean b a := by
  unfold satoVartiaLogMean
  by_cases h : a = b
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]
    rw [ ← neg_sub b a, ← neg_sub (Real.log b), neg_div_neg_eq]

/-- For distinct positive numbers the logarithms differ. -/
lemma satoVartia_log_sub_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    Real.log a - Real.log b ≠ 0 := by
  intro h0
  exact h (Real.log_injOn_pos (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb) (sub_eq_zero.1 h0))

/-- The key identity of the logarithmic mean: `L(a, b)(ln a − ln b) = a − b` for `a, b > 0`. -/
lemma satoVartiaLogMean_mul_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    satoVartiaLogMean a b * (Real.log a - Real.log b) = a - b := by
  unfold satoVartiaLogMean
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ite_false]
    rw [div_mul_cancel₀ _ (satoVartia_log_sub_ne ha hb h)]

/-- Feenstra, p. 364: the logarithmic mean lies between its two arguments. -/
theorem satoVartiaLogMean_mem_Icc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ satoVartiaLogMean a b ∧ satoVartiaLogMean a b ≤ max a b := by
  -- the case `b < a`; the other follows by symmetry
  have key : ∀ {u v : ℝ}, 0 < u → 0 < v → v < u →
      v ≤ satoVartiaLogMean u v ∧ satoVartiaLogMean u v ≤ u := by
    intro u v hu hv hvu
    have hne : u ≠ v := ne_of_gt hvu
    have hlog : 0 < Real.log u - Real.log v := sub_pos.2 (Real.log_lt_log hv hvu)
    have hq : 0 < u / v := div_pos hu hv
    have e : Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu.ne' hv.ne').symm
    unfold satoVartiaLogMean
    simp only [hne, ite_false]
    constructor
    · rw [le_div_iff₀ hlog, e]
      have h1 := Real.log_le_sub_one_of_pos hq
      have h2 : v * (u / v - 1) = u - v := by field_simp
      nlinarith [h1, h2]
    · rw [div_le_iff₀ hlog, e]
      have h1 := Real.one_sub_inv_le_log_of_pos hq
      have h2 : u * (1 - (u / v)⁻¹) = u - v := by field_simp
      nlinarith [h1, h2]
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨h1, h2⟩ := key hb ha h
    rw [satoVartiaLogMean_comm, min_eq_left h.le, max_eq_right h.le]
    exact ⟨h1, h2⟩
  · subst h; simp [satoVartiaLogMean_self]
  · obtain ⟨h1, h2⟩ := key ha hb h
    rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨h1, h2⟩

/-- The logarithmic mean of two positive numbers is positive. -/
lemma satoVartiaLogMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < satoVartiaLogMean a b :=
  lt_of_lt_of_le (lt_min ha hb) (satoVartiaLogMean_mem_Icc ha hb).1

/-- The unit cost (10.42) over all inputs is the Chapter 5 CES price index (5.25) with
weights `bᵢ`. -/
lemma varietyUnitCost_univ [Fintype ι] (b p : ι → ℝ) (σ : ℝ) :
    varietyUnitCost b p σ univ = Feenstra.GravityIncreasingReturns.borderPriceIndex b p σ := rfl

/-- `c(p, I)^{1−σ} = Σ_{i∈I} bᵢ pᵢ^{1−σ}` for a positive sum and `σ ≠ 1`. -/
lemma varietyUnitCost_rpow {b p : ι → ℝ} {σ : ℝ} {I : Finset ι}
    (hS : 0 < ∑ i ∈ I, b i * p i ^ (1 - σ)) (hσ : σ ≠ 1) :
    varietyUnitCost b p σ I ^ (1 - σ) = ∑ i ∈ I, b i * p i ^ (1 - σ) := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [varietyUnitCost, ← rpow_mul hS.le, one_div, inv_mul_cancel₀ h1, rpow_one]

/-- The CES cost sum is positive on a nonempty set with positive weights and prices. -/
lemma varietyCostSum_pos {b p : ι → ℝ} {σ : ℝ} {I : Finset ι} (hI : I.Nonempty)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) :
    0 < ∑ i ∈ I, b i * p i ^ (1 - σ) :=
  sum_pos (fun i hi => mul_pos (hb i hi) (rpow_pos_of_pos (hp i hi) _)) hI

/-- The unit cost (10.42) is positive. -/
lemma varietyUnitCost_pos {b p : ι → ℝ} {σ : ℝ} {I : Finset ι} (hI : I.Nonempty)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) : 0 < varietyUnitCost b p σ I :=
  rpow_pos_of_pos (varietyCostSum_pos hI hb hp) _

/-- Feenstra, p. 363: Shephard's lemma for the unit cost (10.42),
`∂c(p, I)/∂pᵢ = bᵢ (pᵢ/c(p, I))^{−σ}` for `i ∈ I`, positive prices and weights, `σ ≠ 1`. -/
theorem varietyUnitCost_hasDerivAt [DecidableEq ι] {b p : ι → ℝ} {σ : ℝ} {I : Finset ι}
    {i : ι} (hi : i ∈ I) (hb : ∀ j ∈ I, 0 < b j) (hp : ∀ j ∈ I, 0 < p j) (hσ : σ ≠ 1) :
    HasDerivAt (fun q => varietyUnitCost b (Function.update p i q) σ I)
      (b i * (p i / varietyUnitCost b p σ I) ^ (-σ)) (p i) := by
  have hpi := hp i hi
  have hS := varietyCostSum_pos (σ := σ) ⟨i, hi⟩ hb hp
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  -- derivative of the inner sum
  have hsum : HasDerivAt (fun q => ∑ j ∈ I, b j * Function.update p i q j ^ (1 - σ))
      (∑ j ∈ I, if j = i then b i * ((1 - σ) * p i ^ (1 - σ - 1)) else 0) (p i) := by
    apply HasDerivAt.fun_sum
    intro j _
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      simp only [Function.update_self]
      exact (hasDerivAt_id (p j)).rpow_const (Or.inl hpi.ne') |>.const_mul (b j) |>.congr_deriv
        (by simp)
    · simp only [hj, ite_false]
      simp only [Function.update_of_ne hj]
      exact hasDerivAt_const _ _
  simp only [sum_ite_eq' I i, hi, ite_true] at hsum
  have hval : ∑ j ∈ I, b j * Function.update p i (p i) j ^ (1 - σ) =
      ∑ j ∈ I, b j * p j ^ (1 - σ) := by rw [Function.update_eq_self]
  have hout := hsum.rpow_const (p := 1 / (1 - σ)) (Or.inl (by rw [hval]; exact hS.ne'))
  rw [hval] at hout
  refine hout.congr_deriv ?_
  -- algebra: `bᵢ(1−σ)pᵢ^{−σ} (1/(1−σ)) S^{1/(1−σ)−1} = bᵢ (pᵢ/c)^{−σ}`
  have hc : 0 < varietyUnitCost b p σ I := rpow_pos_of_pos hS _
  rw [div_rpow hpi.le hc.le, rpow_neg hc.le, varietyUnitCost, ← rpow_mul hS.le,
    show 1 - σ - 1 = -σ by ring]
  have e : 1 / (1 - σ) - 1 = σ * (1 / (1 - σ)) := by field_simp; ring
  rw [e, div_inv_eq_mul, mul_comm (1 / (1 - σ)) σ]
  field_simp

/-- `q · q^{−σ} = q^{1−σ}` for `q > 0`. -/
lemma satoVartia_mul_rpow_neg {q : ℝ} (hq : 0 < q) (σ : ℝ) : q * q ^ (-σ) = q ^ (1 - σ) := by
  rw [sub_eq_add_neg, rpow_add hq, rpow_one]

/-- At demands proportional to `bᵢ pᵢ^{−σ}` (cost-minimising demands at any output level), the
expenditure shares are `sᵢ(I) = bᵢ pᵢ^{1−σ} / Σ_{j∈I} bⱼ pⱼ^{1−σ}`. -/
lemma varietyShare_of_scaled {b p x : ι → ℝ} {σ k : ℝ} {I : Finset ι} (hk : 0 < k)
    (hp : ∀ i ∈ I, 0 < p i) (hx : ∀ i ∈ I, x i = k * b i * p i ^ (-σ)) {i : ι} (hi : i ∈ I) :
    varietyShare p x I i = b i * p i ^ (1 - σ) / ∑ j ∈ I, b j * p j ^ (1 - σ) := by
  have e : ∀ j ∈ I, p j * x j = k * (b j * p j ^ (1 - σ)) := by
    intro j hj
    rw [hx j hj, ← satoVartia_mul_rpow_neg (hp j hj)]
    ring
  rw [varietyShare, sum_congr rfl e, ← mul_sum, e i hi, mul_div_mul_left _ _ hk.ne']

/-- Feenstra, p. 363: cost-minimising demands `xᵢ = y ∂c/∂pᵢ = y bᵢ(pᵢ/c)^{−σ}` are proportional
to `bᵢ pᵢ^{−σ}`, with factor `y c^σ`. -/
lemma varietyDemand_scaled {b p : ι → ℝ} {σ y : ℝ} {I : Finset ι} (hI : I.Nonempty)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) {i : ι} (hi : i ∈ I) :
    y * (b i * (p i / varietyUnitCost b p σ I) ^ (-σ)) =
      (y * varietyUnitCost b p σ I ^ σ) * b i * p i ^ (-σ) := by
  have hc := varietyUnitCost_pos (σ := σ) hI hb hp
  rw [div_rpow (hp i hi).le hc.le, rpow_neg hc.le]
  field_simp

/-- Shares at cost-minimising demands are positive. -/
lemma varietyShare_pos_of_scaled {b p x : ι → ℝ} {σ k : ℝ} {I : Finset ι} (hk : 0 < k)
    (hb : ∀ i ∈ I, 0 < b i) (hp : ∀ i ∈ I, 0 < p i) (hx : ∀ i ∈ I, x i = k * b i * p i ^ (-σ))
    {i : ι} (hi : i ∈ I) : 0 < varietyShare p x I i := by
  rw [varietyShare_of_scaled hk hp hx hi]
  exact div_pos (mul_pos (hb i hi) (rpow_pos_of_pos (hp i hi) _))
    (varietyCostSum_pos ⟨i, hi⟩ hb hp)

/-- Expenditure shares over `I` sum to one when spending on `I` is nonzero. -/
lemma varietyShare_sum {p x : ι → ℝ} {I : Finset ι} (h : ∑ j ∈ I, p j * x j ≠ 0) :
    ∑ i ∈ I, varietyShare p x I i = 1 := by
  unfold varietyShare
  rw [← sum_div, div_self h]

/-- The sum of the logarithmic means of positive shares is positive. -/
lemma satoVartia_logMeanSum_pos {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι} (hI : I.Nonempty)
    (h₀ : ∀ i ∈ I, 0 < varietyShare p₀ x₀ I i) (h₁ : ∀ i ∈ I, 0 < varietyShare p₁ x₁ I i) :
    0 < ∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j) :=
  sum_pos (fun j hj => satoVartiaLogMean_pos (h₁ j hj) (h₀ j hj)) hI

/-- Feenstra, p. 364: the Sato–Vartia weights (10.44) sum to one. -/
theorem satoVartiaWeight_sum {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι} (hI : I.Nonempty)
    (h₀ : ∀ i ∈ I, 0 < varietyShare p₀ x₀ I i) (h₁ : ∀ i ∈ I, 0 < varietyShare p₁ x₁ I i) :
    ∑ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i = 1 := by
  unfold satoVartiaWeight
  rw [← sum_div, div_self (satoVartia_logMeanSum_pos hI h₀ h₁).ne']

/-- The log-mean-weighted sum of log share changes vanishes:
`Σᵢ wᵢ (ln sᵢₜ − ln sᵢₜ₋₁) = 0`, because `L(a, b)(ln a − ln b) = a − b` and shares sum to one. -/
lemma satoVartia_weighted_logShare {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι}
    (h₀ : ∀ i ∈ I, 0 < varietyShare p₀ x₀ I i) (h₁ : ∀ i ∈ I, 0 < varietyShare p₁ x₁ I i)
    (hE₀ : ∑ j ∈ I, p₀ j * x₀ j ≠ 0) (hE₁ : ∑ j ∈ I, p₁ j * x₁ j ≠ 0) :
    ∑ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i *
      (Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i)) = 0 := by
  unfold satoVartiaWeight
  have e : ∀ i ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I i) (varietyShare p₀ x₀ I i) /
      (∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j)) *
      (Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i)) =
      (varietyShare p₁ x₁ I i - varietyShare p₀ x₀ I i) /
        ∑ j ∈ I, satoVartiaLogMean (varietyShare p₁ x₁ I j) (varietyShare p₀ x₀ I j) := by
    intro i hi
    rw [div_mul_eq_mul_div, satoVartiaLogMean_mul_log_sub (h₁ i hi) (h₀ i hi)]
  rw [sum_congr rfl e, ← sum_div, sum_sub_distrib, varietyShare_sum hE₁, varietyShare_sum hE₀,
    sub_self, zero_div]

/-- Feenstra, **Sato (1976) / Vartia (1976) theorem**, (10.43)–(10.44), p. 364, in the form
with purchases proportional to `bᵢ pᵢ^{−σ}` in each period (cost-minimising demands at any
output levels `k₀, k₁`): `c(p₁, I)/c(p₀, I) = P_SV(p₀, p₁, x₀, x₁, I)`. -/
theorem satoVartia_of_scaled {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ k₀ k₁ : ℝ} {I : Finset ι}
    (hI : I.Nonempty) (hb : ∀ i ∈ I, 0 < b i) (hp₀ : ∀ i ∈ I, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I, 0 < p₁ i) (hσ : σ ≠ 1) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hx₀ : ∀ i ∈ I, x₀ i = k₀ * b i * p₀ i ^ (-σ))
    (hx₁ : ∀ i ∈ I, x₁ i = k₁ * b i * p₁ i ^ (-σ)) :
    varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I = satoVartiaIndex p₀ p₁ x₀ x₁ I := by
  have h1σ : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hS₀ := varietyCostSum_pos (σ := σ) hI hb hp₀
  have hS₁ := varietyCostSum_pos (σ := σ) hI hb hp₁
  have hs₀ := fun i (hi : i ∈ I) => varietyShare_pos_of_scaled hk₀ hb hp₀ hx₀ hi
  have hs₁ := fun i (hi : i ∈ I) => varietyShare_pos_of_scaled hk₁ hb hp₁ hx₁ hi
  have hE : ∀ {p x : ι → ℝ} {k : ℝ}, 0 < k → (∀ i ∈ I, 0 < p i) →
      (∀ i ∈ I, x i = k * b i * p i ^ (-σ)) → ∑ j ∈ I, p j * x j ≠ 0 := by
    intro p x k hk hp hx
    refine (sum_pos (fun j hj => ?_) hI).ne'
    rw [hx j hj]
    exact mul_pos (hp j hj) (mul_pos (mul_pos hk (hb j hj)) (rpow_pos_of_pos (hp j hj) _))
  have hc₀ := varietyUnitCost_pos (σ := σ) hI hb hp₀
  have hc₁ := varietyUnitCost_pos (σ := σ) hI hb hp₁
  have hlhs : 0 < varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I := div_pos hc₁ hc₀
  have hrhs : 0 < satoVartiaIndex p₀ p₁ x₀ x₁ I :=
    prod_pos fun i hi => rpow_pos_of_pos (div_pos (hp₁ i hi) (hp₀ i hi)) _
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hlhs) (Set.mem_Ioi.2 hrhs) ?_
  -- log of the unit-cost ratio
  have hL : Real.log (varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I) =
      (1 / (1 - σ)) * (Real.log (∑ i ∈ I, b i * p₁ i ^ (1 - σ)) -
        Real.log (∑ i ∈ I, b i * p₀ i ^ (1 - σ))) := by
    rw [Real.log_div hc₁.ne' hc₀.ne', varietyUnitCost, varietyUnitCost, Real.log_rpow hS₁,
      Real.log_rpow hS₀]
    ring
  -- log price ratios in terms of log share changes
  have hlogp : ∀ i ∈ I, Real.log (p₁ i / p₀ i) = (1 / (1 - σ)) *
      ((Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i)) +
        (Real.log (∑ i ∈ I, b i * p₁ i ^ (1 - σ)) -
          Real.log (∑ i ∈ I, b i * p₀ i ^ (1 - σ)))) := by
    intro i hi
    rw [varietyShare_of_scaled hk₁ hp₁ hx₁ hi, varietyShare_of_scaled hk₀ hp₀ hx₀ hi,
      Real.log_div (mul_pos (hb i hi) (rpow_pos_of_pos (hp₁ i hi) _)).ne' hS₁.ne',
      Real.log_div (mul_pos (hb i hi) (rpow_pos_of_pos (hp₀ i hi) _)).ne' hS₀.ne',
      Real.log_mul (hb i hi).ne' (rpow_pos_of_pos (hp₁ i hi) _).ne',
      Real.log_mul (hb i hi).ne' (rpow_pos_of_pos (hp₀ i hi) _).ne',
      Real.log_rpow (hp₁ i hi), Real.log_rpow (hp₀ i hi),
      Real.log_div (hp₁ i hi).ne' (hp₀ i hi).ne']
    field_simp
    ring
  have hR : Real.log (satoVartiaIndex p₀ p₁ x₀ x₁ I) =
      ∑ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i * Real.log (p₁ i / p₀ i) := by
    unfold satoVartiaIndex
    rw [Real.log_prod (fun i hi => (rpow_pos_of_pos (div_pos (hp₁ i hi) (hp₀ i hi)) _).ne')]
    exact sum_congr rfl fun i hi => Real.log_rpow (div_pos (hp₁ i hi) (hp₀ i hi)) _
  have hw := satoVartiaWeight_sum hI hs₀ hs₁
  have h0 := satoVartia_weighted_logShare hs₀ hs₁ (hE hk₀ hp₀ hx₀) (hE hk₁ hp₁ hx₁)
  have e : ∀ i ∈ I, satoVartiaWeight p₀ p₁ x₀ x₁ I i * Real.log (p₁ i / p₀ i) =
      (1 / (1 - σ)) * (satoVartiaWeight p₀ p₁ x₀ x₁ I i *
        (Real.log (varietyShare p₁ x₁ I i) - Real.log (varietyShare p₀ x₀ I i))) +
      (1 / (1 - σ)) * (Real.log (∑ i ∈ I, b i * p₁ i ^ (1 - σ)) -
          Real.log (∑ i ∈ I, b i * p₀ i ^ (1 - σ))) * satoVartiaWeight p₀ p₁ x₀ x₁ I i := by
    intro i hi; rw [hlogp i hi]; ring
  rw [hL, hR]
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, h0, hw]
  ring

/-- Feenstra, **Sato (1976) / Vartia (1976) theorem**, (10.43)–(10.44), p. 364: if the set of
inputs is fixed at `I` and purchases are cost minimising in both periods,
`xᵢₜ = yₜ ∂c(pₜ, I)/∂pᵢₜ = yₜ bᵢ (pᵢₜ/c(pₜ, I))^{−σ}` (Shephard's lemma,
`varietyUnitCost_hasDerivAt`), then the ratio of CES unit costs equals the Sato–Vartia index:
`c(pₜ, I)/c(pₜ₋₁, I) = Π_{i∈I} (pᵢₜ/pᵢₜ₋₁)^{wᵢ(I)}` with the log-mean weights (10.44). -/
theorem satoVartia {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I : Finset ι}
    (hI : I.Nonempty) (hb : ∀ i ∈ I, 0 < b i) (hp₀ : ∀ i ∈ I, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I, 0 < p₁ i) (hσ : σ ≠ 1) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I) ^ (-σ)))
    (hx₁ : ∀ i ∈ I, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I) ^ (-σ))) :
    varietyUnitCost b p₁ σ I / varietyUnitCost b p₀ σ I = satoVartiaIndex p₀ p₁ x₀ x₁ I :=
  satoVartia_of_scaled hI hb hp₀ hp₁ hσ
    (mul_pos hy₀ (rpow_pos_of_pos (varietyUnitCost_pos hI hb hp₀) _))
    (mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI hb hp₁) _))
    (fun i hi => (hx₀ i hi).trans (varietyDemand_scaled hI hb hp₀ hi))
    (fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI hb hp₁ hi))

/-- Feenstra, (10.42), p. 363: with `bᵢ = aᵢ^σ` and `σ > 1`, `c(p)` is the unit-cost function
dual to the nonsymmetric CES (10.41). Every nonnegative bundle costing at most `Y` produces at
most `Y/c(p)`, and the Shephard bundle `x̄ᵢ = bᵢ (pᵢ/c)^{−σ}(Y/c)` costs exactly `Y` and produces
exactly `Y/c(p)`. Proved from the Chapter 5 CES results by the substitution `xᵢ = bᵢ cᵢ`. -/
theorem equation_10_42 [Fintype ι] [Nonempty ι] {a p : ι → ℝ} {σ Y : ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hY : 0 < Y) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, p i * x i ≤ Y →
      varietyOutput a σ x ≤ Y / varietyUnitCost (fun i => a i ^ σ) p σ univ) ∧
    ∑ i, p i * (a i ^ σ * ((p i / varietyUnitCost (fun i => a i ^ σ) p σ univ) ^ (-σ) *
      (Y / varietyUnitCost (fun i => a i ^ σ) p σ univ))) = Y ∧
    varietyOutput a σ (fun i => a i ^ σ * ((p i / varietyUnitCost (fun i => a i ^ σ) p σ univ) ^
      (-σ) * (Y / varietyUnitCost (fun i => a i ^ σ) p σ univ))) =
      Y / varietyUnitCost (fun i => a i ^ σ) p σ univ := by
  set b : ι → ℝ := fun i => a i ^ σ with hbdef
  have hb : ∀ i, 0 < b i := fun i => rpow_pos_of_pos (ha i) _
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  set ρ := (σ - 1) / σ with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hσ0
  have hP : 0 < varietyUnitCost b p σ univ := varietyUnitCost_pos univ_nonempty
    (fun i _ => hb i) (fun i _ => hp i)
  have hexp : ρ * (σ / (σ - 1)) = 1 := by rw [hρ]; field_simp
  have hU := Feenstra.GravityIncreasingReturns.equation_5_25 hb hp hσ0.ne' hσ.ne' hY
  rw [← varietyUnitCost_univ] at hU
  -- `a · bᵢ^ρ = bᵢ`
  have hab : ∀ i, a i * b i ^ ρ = b i := by
    intro i
    rw [hbdef, ← rpow_mul (ha i).le, ← rpow_one_add' (ha i).le (by positivity)]
    congr 1
    rw [hρ]; field_simp; ring
  have hdem : ∀ i, Feenstra.GravityIncreasingReturns.borderDemand b p σ Y i =
      (p i / varietyUnitCost b p σ univ) ^ (-σ) * (Y / varietyUnitCost b p σ univ) := fun _ => rfl
  have hdem0 : ∀ i, 0 ≤ Feenstra.GravityIncreasingReturns.borderDemand b p σ Y i := fun i => by
    rw [hdem]; exact mul_nonneg (rpow_pos_of_pos (div_pos (hp i) hP) _).le (div_pos hY hP).le
  have hpow : ∀ z : ℝ, 0 ≤ z → (z ^ ρ) ^ (σ / (σ - 1)) = z := by
    intro z hz
    rw [← rpow_mul hz, hexp, rpow_one]
  refine ⟨fun x hx hbud => ?_, ?_, ?_⟩
  · -- the substitution `cᵢ = xᵢ/bᵢ`
    have hbud' : ∑ i, b i * p i * (x i / b i) ≤ Y := by
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hbud
      field_simp [(hb i).ne']
    have h524 := Feenstra.GravityIncreasingReturns.equation_5_24 hb hp hσ hY (fun i => x i / b i)
      (fun i => div_nonneg (hx i) (hb i).le) hbud'
    rw [hU] at h524
    have hsub : ∀ i, b i * (x i / b i) ^ ρ = a i * x i ^ ρ := by
      intro i
      rw [div_rpow (hx i) (hb i).le, mul_div_assoc', div_eq_iff (rpow_pos_of_pos (hb i) ρ).ne']
      linear_combination (-(x i ^ ρ)) * hab i
    simp only [← hρ, hsub] at h524
    unfold varietyOutput
    simp only [← hρ]
    rw [← hpow (Y / varietyUnitCost b p σ univ) (div_pos hY hP).le]
    exact rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (ha i).le (rpow_nonneg (hx i) _))
      h524 (div_nonneg hσ0.le (by linarith))
  · have := Feenstra.GravityIncreasingReturns.border_demand_budget Y hb hp hσ.ne'
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    rw [hdem]; ring
  · unfold varietyOutput
    have e : ∀ i, a i * (b i * ((p i / varietyUnitCost b p σ univ) ^ (-σ) *
        (Y / varietyUnitCost b p σ univ))) ^ ((σ - 1) / σ) =
        b i * Feenstra.GravityIncreasingReturns.borderDemand b p σ Y i ^ ((σ - 1) / σ) := by
      intro i
      rw [← hdem, mul_rpow (hb i).le (hdem0 i), ← mul_assoc, hab i]
    rw [sum_congr rfl fun i _ => e i, hU, hpow _ (div_pos hY hP).le]

/-- Non-vacuity of the Sato–Vartia theorem: two inputs with `b = (1, 1)`, `σ = 2`, prices
`(1, 1)` then `(1, 2)`, and cost-minimising purchases at unit output. The hypotheses hold, the
theorem applies, and the expenditure shares move (from `1/2` to `2/3` on input `0`), so the
logarithmic-mean weights are not trivial. -/
theorem satoVartia_instance :
    varietyUnitCost ![1, 1] ![1, 2] 2 univ / varietyUnitCost ![1, 1] ![1, 1] 2 univ =
      satoVartiaIndex ![1, 1] ![1, 2]
        (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 1] i /
          varietyUnitCost ![1, 1] ![1, 1] 2 univ) ^ (-(2 : ℝ))))
        (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 2] i /
          varietyUnitCost ![1, 1] ![1, 2] 2 univ) ^ (-(2 : ℝ)))) univ ∧
    varietyShare ![1, 1] (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 1] i /
          varietyUnitCost ![1, 1] ![1, 1] 2 univ) ^ (-(2 : ℝ)))) univ 0 = 1 / 2 ∧
    varietyShare ![1, 2] (fun i => 1 * (![(1 : ℝ), 1] i * (![(1 : ℝ), 2] i /
          varietyUnitCost ![1, 1] ![1, 2] 2 univ) ^ (-(2 : ℝ)))) univ 0 = 2 / 3 := by
  have hb : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) < ![1, 1] i := by
    intro i _; fin_cases i <;> norm_num
  have hp₀ : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) < ![1, 1] i := hb
  have hp₁ : ∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) < ![1, 2] i := by
    intro i _; fin_cases i <;> norm_num
  refine ⟨satoVartia univ_nonempty hb hp₀ hp₁ (by norm_num) one_pos one_pos
    (fun _ _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
  · rw [varietyShare_of_scaled (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos univ_nonempty hb hp₀) _)) hp₀
      (fun i hi => varietyDemand_scaled univ_nonempty hb hp₀ hi) (mem_univ 0)]
    simp [Fin.sum_univ_two]
    norm_num
  · rw [varietyShare_of_scaled (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos univ_nonempty hb hp₁) _))
      hp₁ (fun i hi => varietyDemand_scaled univ_nonempty hb hp₁ hi) (mem_univ 0)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_rpow, one_mul]
    rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
    norm_num

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# New goods: Feenstra (1994) and variety-driven productivity

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 364–365, (10.45)–(10.48).

* `varietyLambda` is `λ_τ(I) = Σ_{i∈I} pᵢ_τ xᵢ_τ / Σ_{i∈I_τ} pᵢ_τ xᵢ_τ` (10.46);
  `varietyLambda_eq_one_sub` is its second form, one minus the expenditure share of the goods
  outside `I`; `varietyLambda_pos`, `varietyLambda_le_one`: `0 < λ ≤ 1`.
* `varietyLambda_of_scaled`: at cost-minimising purchases
  `λ_τ(I) = Σ_I bᵢ pᵢ^{1−σ} / Σ_{I_τ} bᵢ pᵢ^{1−σ} = (c(p_τ, I)/c(p_τ, I_τ))^{1−σ}`, and
  `varietyUnitCost_eq_mul_lambda`: `c(p_τ, I_τ) = c(p_τ, I) λ_τ(I)^{1/(σ−1)}`.
* `feenstra1994`: **Feenstra (1994) theorem** (10.45): with `I = I_{t−1} ∩ I_t ≠ ∅` and
  cost-minimising purchases, `c(pₜ, Iₜ)/c(pₜ₋₁, Iₜ₋₁) = (λₜ(I)/λₜ₋₁(I))^{1/(σ−1)} P_SV`, the
  Sato–Vartia index over the common goods. `feenstra1994_fixed`: with no change in the set the
  correction is `1` (back to Sato–Vartia).
* `feenstra1994_correction_lowerSigma`: the correction is larger when `σ` is lower (p. 365).
* `varietyTFP` is the dual TFP (10.47); `equation_10_48`: `TFP = (σ−1)⁻¹ ln(λₜ₋₁(I)/λₜ(I))`;
  `varietyTFP_nonneg`: `TFP ≥ 0` when `λₜ(I) ≤ λₜ₋₁(I)` (growing variety), `σ > 1`.
* `feenstra1994_instance`: one good in period `t−1`, a second (equally priced) good appears in
  period `t`; `λₜ = 1/2`, `λₜ₋₁ = 1` and `TFP = ln 2/(σ−1) > 0` (here `σ = 2`).
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Finset

variable {ι : Type*}

/-- Feenstra, (10.46), p. 365: `λ_τ(I) = Σ_{i∈I} p_{iτ}x_{iτ} / Σ_{i∈I_τ} p_{iτ}x_{iτ}`, the
period-`τ` expenditure on the goods in `I` relative to total period-`τ` expenditure. -/
noncomputable def varietyLambda (p x : ι → ℝ) (I Iτ : Finset ι) : ℝ :=
  (∑ i ∈ I, p i * x i) / ∑ i ∈ Iτ, p i * x i

/-- Feenstra, (10.47), p. 365: "dual" total factor productivity, the log of the Sato–Vartia
input-price index over the common goods minus the log of the unit-cost ratio. -/
noncomputable def varietyTFP [DecidableEq ι] (b p₀ p₁ x₀ x₁ : ι → ℝ) (σ : ℝ)
    (I₀ I₁ : Finset ι) : ℝ :=
  Real.log (satoVartiaIndex p₀ p₁ x₀ x₁ (I₀ ∩ I₁)) -
    Real.log (varietyUnitCost b p₁ σ I₁ / varietyUnitCost b p₀ σ I₀)

/-- Feenstra, (10.46), p. 365, second form: for `I ⊆ I_τ`, `λ_τ(I)` is one minus the share of
period-`τ` expenditure on the goods outside `I` ("new" goods). -/
theorem varietyLambda_eq_one_sub [DecidableEq ι] {p x : ι → ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (h : ∑ i ∈ Iτ, p i * x i ≠ 0) :
    varietyLambda p x I Iτ = 1 - (∑ i ∈ Iτ \ I, p i * x i) / ∑ i ∈ Iτ, p i * x i := by
  unfold varietyLambda
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, sum_sdiff hI, div_self h]

/-- At purchases proportional to `bᵢ pᵢ^{−σ}` on `I_τ`, and `I ⊆ I_τ`,
`λ_τ(I) = Σ_I bᵢ pᵢ^{1−σ} / Σ_{I_τ} bᵢ pᵢ^{1−σ}`. -/
theorem varietyLambda_of_scaled {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (hk : 0 < k) (hp : ∀ i ∈ Iτ, 0 < p i) (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) :
    varietyLambda p x I Iτ = (∑ i ∈ I, b i * p i ^ (1 - σ)) / ∑ i ∈ Iτ, b i * p i ^ (1 - σ) := by
  have e : ∀ j ∈ Iτ, p j * x j = k * (b j * p j ^ (1 - σ)) := by
    intro j hj
    rw [hx j hj, ← satoVartia_mul_rpow_neg (hp j hj)]
    ring
  unfold varietyLambda
  rw [sum_congr rfl e, sum_congr rfl fun j hj => e j (hI hj), ← mul_sum, ← mul_sum,
    mul_div_mul_left _ _ hk.ne']

/-- `λ_τ(I) > 0` at cost-minimising purchases on a nonempty common set. -/
theorem varietyLambda_pos {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (hIne : I.Nonempty) (hk : 0 < k) (hb : ∀ i ∈ Iτ, 0 < b i) (hp : ∀ i ∈ Iτ, 0 < p i)
    (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) : 0 < varietyLambda p x I Iτ := by
  rw [varietyLambda_of_scaled hI hk hp hx]
  exact div_pos (varietyCostSum_pos hIne (fun i hi => hb i (hI hi)) (fun i hi => hp i (hI hi)))
    (varietyCostSum_pos (hIne.mono hI) hb hp)

/-- `λ_τ(I) ≤ 1` at cost-minimising purchases. -/
theorem varietyLambda_le_one {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι} (hI : I ⊆ Iτ)
    (hIne : I.Nonempty) (hk : 0 < k) (hb : ∀ i ∈ Iτ, 0 < b i) (hp : ∀ i ∈ Iτ, 0 < p i)
    (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) : varietyLambda p x I Iτ ≤ 1 := by
  rw [varietyLambda_of_scaled hI hk hp hx,
    div_le_one (varietyCostSum_pos (hIne.mono hI) hb hp)]
  exact sum_le_sum_of_subset_of_nonneg hI fun i hi _ =>
    (mul_pos (hb i hi) (rpow_pos_of_pos (hp i hi) _)).le

/-- Feenstra, p. 365: `c(p_τ, I_τ) = c(p_τ, I) λ_τ(I)^{1/(σ−1)}`, at cost-minimising purchases,
`I ⊆ I_τ` nonempty, `σ ≠ 1`. -/
theorem varietyUnitCost_eq_mul_lambda {b p x : ι → ℝ} {σ k : ℝ} {I Iτ : Finset ι}
    (hI : I ⊆ Iτ) (hIne : I.Nonempty) (hk : 0 < k) (hb : ∀ i ∈ Iτ, 0 < b i)
    (hp : ∀ i ∈ Iτ, 0 < p i) (hx : ∀ i ∈ Iτ, x i = k * b i * p i ^ (-σ)) (hσ : σ ≠ 1) :
    varietyUnitCost b p σ Iτ =
      varietyUnitCost b p σ I * varietyLambda p x I Iτ ^ (1 / (σ - 1)) := by
  have hSI := varietyCostSum_pos (σ := σ) hIne (fun i hi => hb i (hI hi))
    (fun i hi => hp i (hI hi))
  have hSτ := varietyCostSum_pos (σ := σ) (hIne.mono hI) hb hp
  have h1 : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ
  have h2 : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [varietyLambda_of_scaled hI hk hp hx, div_rpow hSI.le hSτ.le, varietyUnitCost,
    varietyUnitCost, mul_div_assoc', ← rpow_add hSI,
    show 1 / (1 - σ) + 1 / (σ - 1) = 0 by field_simp; ring, rpow_zero]
  rw [one_div ((∑ i ∈ Iτ, b i * p i ^ (1 - σ)) ^ (1 / (σ - 1))), ← rpow_neg hSτ.le]
  congr 1
  field_simp
  ring

/-- Feenstra, **Feenstra (1994) theorem**, (10.45)–(10.46), pp. 364–365: let
`I = I_{t−1} ∩ I_t` be nonempty and purchases be cost minimising in both periods,
`x_{iτ} = y_τ bᵢ (p_{iτ}/c(p_τ, I_τ))^{−σ}` for `i ∈ I_τ`. Then for `σ > 1`
`c(pₜ, Iₜ)/c(pₜ₋₁, Iₜ₋₁) = (λₜ(I)/λₜ₋₁(I))^{1/(σ−1)} Π_{i∈I} (pᵢₜ/pᵢₜ₋₁)^{wᵢ(I)}`. -/
theorem feenstra1994 [DecidableEq ι] {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I₀ I₁ : Finset ι}
    (hI : (I₀ ∩ I₁).Nonempty) (hb : ∀ i, 0 < b i) (hp₀ : ∀ i ∈ I₀, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I₁, 0 < p₁ i) (hσ : 1 < σ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I₀, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I₀) ^ (-σ)))
    (hx₁ : ∀ i ∈ I₁, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I₁) ^ (-σ))) :
    varietyUnitCost b p₁ σ I₁ / varietyUnitCost b p₀ σ I₀ =
      (varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁ / varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀) ^ (1 / (σ - 1)) *
        satoVartiaIndex p₀ p₁ x₀ x₁ (I₀ ∩ I₁) := by
  have hσ1 : σ ≠ 1 := hσ.ne'
  have hb₀ : ∀ i ∈ I₀, 0 < b i := fun i _ => hb i
  have hb₁ : ∀ i ∈ I₁, 0 < b i := fun i _ => hb i
  have hI₀ : I₀.Nonempty := hI.mono inter_subset_left
  have hI₁ : I₁.Nonempty := hI.mono inter_subset_right
  set k₀ := y₀ * varietyUnitCost b p₀ σ I₀ ^ σ with hk₀
  set k₁ := y₁ * varietyUnitCost b p₁ σ I₁ ^ σ with hk₁
  have hk₀pos : 0 < k₀ := mul_pos hy₀ (rpow_pos_of_pos (varietyUnitCost_pos hI₀ hb₀ hp₀) _)
  have hk₁pos : 0 < k₁ := mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI₁ hb₁ hp₁) _)
  have hx₀' : ∀ i ∈ I₀, x₀ i = k₀ * b i * p₀ i ^ (-σ) :=
    fun i hi => (hx₀ i hi).trans (varietyDemand_scaled hI₀ hb₀ hp₀ hi)
  have hx₁' : ∀ i ∈ I₁, x₁ i = k₁ * b i * p₁ i ^ (-σ) :=
    fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI₁ hb₁ hp₁ hi)
  have hl₀ := varietyLambda_pos inter_subset_left hI hk₀pos hb₀ hp₀ hx₀'
  have hl₁ := varietyLambda_pos inter_subset_right hI hk₁pos hb₁ hp₁ hx₁'
  have hsv := satoVartia_of_scaled hI (fun i _ => hb i)
    (fun i hi => hp₀ i (mem_of_mem_inter_left hi)) (fun i hi => hp₁ i (mem_of_mem_inter_right hi))
    hσ1 hk₀pos hk₁pos (fun i hi => hx₀' i (mem_of_mem_inter_left hi))
    (fun i hi => hx₁' i (mem_of_mem_inter_right hi))
  have hcI₀ := varietyUnitCost_pos (σ := σ) hI (fun i _ => hb i)
    (fun i hi => hp₀ i (mem_of_mem_inter_left hi))
  rw [varietyUnitCost_eq_mul_lambda inter_subset_left hI hk₀pos hb₀ hp₀ hx₀' hσ1,
    varietyUnitCost_eq_mul_lambda inter_subset_right hI hk₁pos hb₁ hp₁ hx₁' hσ1, ← hsv,
    div_rpow hl₁.le hl₀.le]
  have := (rpow_pos_of_pos hl₀ (1 / (σ - 1))).ne'
  field_simp

/-- Feenstra, p. 364: with an unchanged set of goods `I_{t−1} = I_t` the new-goods correction in
(10.45) is `1`, and (10.45) reduces to the Sato–Vartia theorem. -/
theorem feenstra1994_fixed [DecidableEq ι] {p₀ p₁ x₀ x₁ : ι → ℝ} {I : Finset ι}
    (h₀ : ∑ i ∈ I, p₀ i * x₀ i ≠ 0) (h₁ : ∑ i ∈ I, p₁ i * x₁ i ≠ 0) :
    varietyLambda p₀ x₀ (I ∩ I) I = 1 ∧ varietyLambda p₁ x₁ (I ∩ I) I = 1 := by
  simp only [inter_self, varietyLambda]
  exact ⟨div_self h₀, div_self h₁⟩

/-- Feenstra, (10.48), p. 365: under the hypotheses of the Feenstra (1994) theorem the dual TFP
(10.47) is `TFP = (σ−1)⁻¹ ln(λₜ₋₁(I)/λₜ(I))`. -/
theorem equation_10_48 [DecidableEq ι] {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I₀ I₁ : Finset ι}
    (hI : (I₀ ∩ I₁).Nonempty) (hb : ∀ i, 0 < b i) (hp₀ : ∀ i ∈ I₀, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I₁, 0 < p₁ i) (hσ : 1 < σ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I₀, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I₀) ^ (-σ)))
    (hx₁ : ∀ i ∈ I₁, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I₁) ^ (-σ))) :
    varietyTFP b p₀ p₁ x₀ x₁ σ I₀ I₁ = (1 / (σ - 1)) *
      Real.log (varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀ / varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁) := by
  have hb₀ : ∀ i ∈ I₀, 0 < b i := fun i _ => hb i
  have hb₁ : ∀ i ∈ I₁, 0 < b i := fun i _ => hb i
  have hI₀ : I₀.Nonempty := hI.mono inter_subset_left
  have hI₁ : I₁.Nonempty := hI.mono inter_subset_right
  have hk₀pos : 0 < y₀ * varietyUnitCost b p₀ σ I₀ ^ σ :=
    mul_pos hy₀ (rpow_pos_of_pos (varietyUnitCost_pos hI₀ hb₀ hp₀) _)
  have hk₁pos : 0 < y₁ * varietyUnitCost b p₁ σ I₁ ^ σ :=
    mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI₁ hb₁ hp₁) _)
  have hl₀ := varietyLambda_pos inter_subset_left hI hk₀pos hb₀ hp₀
    (fun i hi => (hx₀ i hi).trans (varietyDemand_scaled hI₀ hb₀ hp₀ hi))
  have hl₁ := varietyLambda_pos inter_subset_right hI hk₁pos hb₁ hp₁
    (fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI₁ hb₁ hp₁ hi))
  have hsv : 0 < satoVartiaIndex p₀ p₁ x₀ x₁ (I₀ ∩ I₁) :=
    prod_pos fun i hi => rpow_pos_of_pos
      (div_pos (hp₁ i (mem_of_mem_inter_right hi)) (hp₀ i (mem_of_mem_inter_left hi))) _
  have hq : 0 < (varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁ / varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀) ^
      (1 / (σ - 1)) := rpow_pos_of_pos (div_pos hl₁ hl₀) _
  unfold varietyTFP
  rw [feenstra1994 hI hb hp₀ hp₁ hσ hy₀ hy₁ hx₀ hx₁, Real.log_mul hq.ne' hsv.ne',
    Real.log_rpow (div_pos hl₁ hl₀), Real.log_div hl₁.ne' hl₀.ne',
    Real.log_div hl₀.ne' hl₁.ne']
  ring

/-- Feenstra, p. 365: growing variety, `λₜ(I) ≤ λₜ₋₁(I)`, gives nonnegative TFP (10.48) when
`σ > 1`. -/
theorem varietyTFP_nonneg [DecidableEq ι] {b p₀ p₁ x₀ x₁ : ι → ℝ} {σ y₀ y₁ : ℝ} {I₀ I₁ : Finset ι}
    (hI : (I₀ ∩ I₁).Nonempty) (hb : ∀ i, 0 < b i) (hp₀ : ∀ i ∈ I₀, 0 < p₀ i)
    (hp₁ : ∀ i ∈ I₁, 0 < p₁ i) (hσ : 1 < σ) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hx₀ : ∀ i ∈ I₀, x₀ i = y₀ * (b i * (p₀ i / varietyUnitCost b p₀ σ I₀) ^ (-σ)))
    (hx₁ : ∀ i ∈ I₁, x₁ i = y₁ * (b i * (p₁ i / varietyUnitCost b p₁ σ I₁) ^ (-σ)))
    (hgrow : varietyLambda p₁ x₁ (I₀ ∩ I₁) I₁ ≤ varietyLambda p₀ x₀ (I₀ ∩ I₁) I₀) :
    0 ≤ varietyTFP b p₀ p₁ x₀ x₁ σ I₀ I₁ := by
  have hb₁ : ∀ i ∈ I₁, 0 < b i := fun i _ => hb i
  have hI₁ : I₁.Nonempty := hI.mono inter_subset_right
  have hk₁pos : 0 < y₁ * varietyUnitCost b p₁ σ I₁ ^ σ :=
    mul_pos hy₁ (rpow_pos_of_pos (varietyUnitCost_pos hI₁ hb₁ hp₁) _)
  have hl₁ := varietyLambda_pos inter_subset_right hI hk₁pos hb₁ hp₁
    (fun i hi => (hx₁ i hi).trans (varietyDemand_scaled hI₁ hb₁ hp₁ hi))
  rw [equation_10_48 hI hb hp₀ hp₁ hσ hy₀ hy₁ hx₀ hx₁]
  refine mul_nonneg (div_nonneg zero_le_one (by linarith)) (Real.log_nonneg ?_)
  rw [le_div_iff₀ hl₁, one_mul]
  exact hgrow

/-- Feenstra, p. 365: with new goods, `λₜ(I)/λₜ₋₁(I) < 1`, the correction factor
`(λₜ/λₜ₋₁)^{1/(σ−1)}` in (10.45) is smaller (unit costs fall by more) when the elasticity of
substitution is lower: for `1 < σ₁ < σ₂`, `r^{1/(σ₁−1)} < r^{1/(σ₂−1)}` for `0 < r < 1`. -/
theorem feenstra1994_correction_lowerSigma {r σ₁ σ₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hσ₁ : 1 < σ₁) (hσ : σ₁ < σ₂) : r ^ (1 / (σ₁ - 1)) < r ^ (1 / (σ₂ - 1)) :=
  Real.rpow_lt_rpow_of_exponent_gt hr0 hr1
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- The unit vector of weights or prices on two inputs, used in `feenstra1994_instance`. -/
def newGoodsOnes : Fin 2 → ℝ := fun _ => 1

/-- Cost-minimising purchases at unit output, unit weights and unit prices, `σ = 2`, when the
available set is `I`. -/
noncomputable def newGoodsDemand (I : Finset (Fin 2)) : Fin 2 → ℝ :=
  fun i => 1 * (newGoodsOnes i * (newGoodsOnes i / varietyUnitCost newGoodsOnes newGoodsOnes 2 I) ^
    (-(2 : ℝ)))

/-- Non-vacuity of the Feenstra (1994) theorem and (10.48): one input in period `t−1`
(`Iₜ₋₁ = {0}`), a second equally priced input appears in period `t` (`Iₜ = {0, 1}`), with
`bᵢ = 1`, unit prices, `σ = 2` and cost-minimising purchases at unit output. Then
`λₜ₋₁ = 1`, `λₜ = 1/2`, and TFP `= ln 2 > 0`. -/
theorem feenstra1994_instance :
    varietyLambda newGoodsOnes (newGoodsDemand {0}) ({0} ∩ univ) {0} = 1 ∧
    varietyLambda newGoodsOnes (newGoodsDemand univ) ({0} ∩ univ) univ = 1 / 2 ∧
    varietyTFP newGoodsOnes newGoodsOnes newGoodsOnes (newGoodsDemand {0}) (newGoodsDemand univ)
      2 {0} univ = Real.log 2 ∧ 0 < Real.log 2 := by
  have hb : ∀ i, 0 < newGoodsOnes i := fun _ => one_pos
  have hp₀ : ∀ i ∈ ({0} : Finset (Fin 2)), 0 < newGoodsOnes i := fun _ _ => one_pos
  have hp₁ : ∀ i ∈ (univ : Finset (Fin 2)), 0 < newGoodsOnes i := fun _ _ => one_pos
  have hI : (({0} : Finset (Fin 2)) ∩ univ).Nonempty := by simp
  have hl₀ : varietyLambda newGoodsOnes (newGoodsDemand {0}) ({0} ∩ univ) {0} = 1 := by
    rw [varietyLambda_of_scaled (x := newGoodsDemand {0}) inter_subset_left (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos (singleton_nonempty 0) (fun i _ => hb i) hp₀) _))
      hp₀ (fun i hi => varietyDemand_scaled (singleton_nonempty 0) (fun i _ => hb i) hp₀ hi)]
    simp [newGoodsOnes]
  have hl₁ : varietyLambda newGoodsOnes (newGoodsDemand univ) ({0} ∩ univ) univ = 1 / 2 := by
    rw [varietyLambda_of_scaled (x := newGoodsDemand univ) inter_subset_right (mul_pos one_pos
      (rpow_pos_of_pos (varietyUnitCost_pos univ_nonempty (fun i _ => hb i) hp₁) _))
      hp₁ (fun i hi => varietyDemand_scaled univ_nonempty (fun i _ => hb i) hp₁ hi)]
    simp only [newGoodsOnes, inter_univ, sum_singleton, Fin.sum_univ_two, one_rpow, mul_one]
    norm_num
  refine ⟨hl₀, hl₁, ?_, Real.log_pos one_lt_two⟩
  rw [equation_10_48 (x₀ := newGoodsDemand {0}) (x₁ := newGoodsDemand univ) hI hb hp₀ hp₁
    one_lt_two one_pos one_pos (fun _ _ => rfl) (fun _ _ => rfl), hl₀, hl₁]
  norm_num

end Feenstra.TradeEndogenousGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chapter 10, Problems 10.3–10.5

Feenstra, *Advanced International Trade* (2004), Chapter 10, pp. 368–370.

* Problem 10.3 (the Euler equation (10.20)): `problem_10_3_pointwise` — for each `τ` the
  integrand of the Lagrangian, `e^{−ρτ} ln E − λe^{−R(τ)}E` (plus terms free of `E`), is
  maximised over `E > 0` exactly at `E = e^{R(τ)−ρτ}/λ`; `problem_10_3`: along that path
  `Ė/E = Ṙ − ρ`.
* Problem 10.4 (the planner): `problem104Welfare` is the planner's objective along a
  steady-state path; `problem_10_4_integral` computes it from the integral
  `∫₀^∞ e^{−ρs} ln y(s) ds`; `problem_10_4`: the optimum is `g^{opt} = L/α − (σ−1)ρ = σ g_a`
  (unique maximiser on `αg < L`), so `g^{opt} > g_a` iff `g_a > 0`; `problem_10_4_foc` is the
  first-order condition.
* Problem 10.5: `problem105Share` is the home share `s = wσ(L − αg)/[(E + E*)(σ−1)]` of world
  spending. `problem_10_5_share_hasDerivAt`: `ṡ/s = ŵ − αġ/(L − αg) − (Ṙ − ρ)`, given (10.20)
  in both countries. The printed identity drops the factor `α` (`problem_10_5_printed_false`).
  `problem_10_5_realRate`: `Ṙ − ŵ = ρ − ṡ/s − αġ/(L − αg)`.
  `problem_10_5_a`: if `ṡ/s → 0` and `αġ/(L − αg) → 0` (hypotheses the problem leaves
  unstated; `s → 1` alone does not give them), the home real interest rate tends to `ρ` and
  `g → g_a`. `problem_10_5_b`: given part (b) of the theorem, the foreign real rate tends to
  `ρ + (σ/(σ−1))(Δ−1)(L−L*)/(ασ) > ρ`, and `ṡ*/s* + αġ*/(L* − αg*)` to minus that excess, so the
  foreign share shrinks at a positive asymptotic rate.
* `feenstra1996_of_problem_10_5`: the Feenstra (1996) theorem with hypothesis (a) discharged by
  Problem 10.5(a). `problem_10_5_instance`: the hypotheses are satisfiable.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Filter Topology MeasureTheory Set

/-- Feenstra, Problem 10.3, p. 368: for each date, `c ln E − kE` with `c = e^{−ρτ} > 0` and
`k = λe^{−R(τ)} > 0` is maximised over `E > 0` exactly at `E = c/k`; with these `c, k`,
`c/k = e^{R(τ)−ρτ}/λ`. The remaining terms of the integrand do not involve `E`. -/
theorem problem_10_3_pointwise {ρ τ R lam : ℝ} (hlam : 0 < lam) :
    (∀ E : ℝ, 0 < E → Real.exp (-ρ * τ) * Real.log E - lam * Real.exp (-R) * E ≤
      Real.exp (-ρ * τ) * Real.log (Real.exp (R - ρ * τ) / lam) -
        lam * Real.exp (-R) * (Real.exp (R - ρ * τ) / lam)) ∧
    ∀ E : ℝ, 0 < E → (Real.exp (-ρ * τ) * Real.log E - lam * Real.exp (-R) * E =
      Real.exp (-ρ * τ) * Real.log (Real.exp (R - ρ * τ) / lam) -
        lam * Real.exp (-R) * (Real.exp (R - ρ * τ) / lam) ↔ E = Real.exp (R - ρ * τ) / lam) := by
  set c := Real.exp (-ρ * τ) with hc
  set k := lam * Real.exp (-R) with hk
  have hc0 : 0 < c := Real.exp_pos _
  have hk0 : 0 < k := mul_pos hlam (Real.exp_pos _)
  have hEstar : Real.exp (R - ρ * τ) / lam = c / k := by
    rw [hc, hk, div_mul_eq_div_div, eq_div_iff (Real.exp_pos _).ne', div_mul_eq_mul_div,
      ← Real.exp_add]
    ring_nf
  rw [hEstar]
  -- `c ln E − kE − (c ln(c/k) − c) = c (ln(Ek/c) − Ek/c + 1)`
  have hdiff : ∀ E : ℝ, 0 < E → c * Real.log E - k * E - (c * Real.log (c / k) - k * (c / k)) =
      c * (Real.log (E * k / c) - E * k / c + 1) := by
    intro E hE
    rw [Real.log_div (mul_pos hE hk0).ne' hc0.ne', Real.log_mul hE.ne' hk0.ne',
      Real.log_div hc0.ne' hk0.ne']
    field_simp
    ring
  refine ⟨fun E hE => ?_, fun E hE => ⟨fun heq => ?_, fun h => by rw [h]⟩⟩
  · have := hdiff E hE
    have hq : 0 < E * k / c := div_pos (mul_pos hE hk0) hc0
    have := Real.log_le_sub_one_of_pos hq
    nlinarith
  · have h0 := hdiff E hE
    rw [heq, sub_self] at h0
    have hq : 0 < E * k / c := div_pos (mul_pos hE hk0) hc0
    have h1 : Real.log (E * k / c) - E * k / c + 1 = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd h hc0.ne'
      · exact h
    -- `ln x = x − 1` forces `x = 1`
    have hx : E * k / c = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos hq hne
      linarith
    field_simp at hx
    field_simp
    linarith

/-- Feenstra, Problem 10.3, p. 368, giving (10.20), p. 350: if expenditure follows the
first-order condition `E(τ) = e^{R(τ)−ρτ}/λ` and `R` is differentiable, then
`Ė = E(Ṙ − ρ)`, i.e. `Ė/E = Ṙ − ρ`. -/
theorem problem_10_3 {ρ lam τ Rd : ℝ} {R E : ℝ → ℝ}
    (hE : ∀ s, E s = Real.exp (R s - ρ * s) / lam) (hR : HasDerivAt R Rd τ) :
    HasDerivAt E (E τ * (Rd - ρ)) τ := by
  have h : HasDerivAt (fun s => Real.exp (R s - ρ * s) / lam)
      (Real.exp (R τ - ρ * τ) * (Rd - ρ * 1) / lam) τ :=
    ((hR.sub ((hasDerivAt_id τ).const_mul ρ)).exp).div_const lam
  have hfun : E = fun s => Real.exp (R s - ρ * s) / lam := funext hE
  rw [hfun]
  refine h.congr_deriv ?_
  ring

/-- Feenstra, Problem 10.4, p. 369: the planner's objective on the steady-state path
`N(τ) = N(t)e^{g(τ−t)}`, `X = L − αg`:
`W(g) = ln N(t)/[(σ−1)ρ] + g/[(σ−1)ρ²] + ln(L − αg)/ρ`. -/
noncomputable def problem104Welfare (σ α ρ L N0 g : ℝ) : ℝ :=
  Real.log N0 / ((σ - 1) * ρ) + g / ((σ - 1) * ρ ^ 2) + Real.log (L - α * g) / ρ

/-- Feenstra, Problem 10.4, p. 369: on the steady-state path, with `s = τ − t`,
`y(s) = N(t)^{1/(σ−1)} e^{gs/(σ−1)} (L − αg)` and
`∫₀^∞ e^{−ρs} ln y(s) ds = W(g)` (`ρ > 0`, `N(t) > 0`, `L − αg > 0`). -/
theorem problem_10_4_integral {σ α ρ L N0 g : ℝ} (hρ : 0 < ρ) (hN0 : 0 < N0)
    (hX : 0 < L - α * g) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) *
        Real.log (N0 ^ (1 / (σ - 1)) * Real.exp (g * s / (σ - 1)) * (L - α * g)) =
      problem104Welfare σ α ρ L N0 g := by
  set K := Real.log N0 / (σ - 1) + Real.log (L - α * g) with hK
  have hlog : ∀ s : ℝ, Real.log (N0 ^ (1 / (σ - 1)) * Real.exp (g * s / (σ - 1)) * (L - α * g)) =
      K + g / (σ - 1) * s := by
    intro s
    rw [Real.log_mul (mul_pos (rpow_pos_of_pos hN0 _) (Real.exp_pos _)).ne' hX.ne',
      Real.log_mul (rpow_pos_of_pos hN0 _).ne' (Real.exp_pos _).ne', Real.log_rpow hN0,
      Real.log_exp, hK]
    ring
  have hI1 : ∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) = 1 / ρ := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hint1 : IntegrableOn (fun s : ℝ => Real.exp (-ρ * s)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have key := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hρ
  have hcongr : EqOn (fun s : ℝ => s ^ ((2 : ℝ) - 1) * Real.exp (-(ρ * s)))
      (fun s : ℝ => s * Real.exp (-ρ * s)) (Ioi 0) := by
    intro s _
    simp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, neg_mul]
  have hint2 : IntegrableOn (fun s : ℝ => s * Real.exp (-ρ * s)) (Ioi 0) := by
    have : IntegrableOn (fun s : ℝ => s ^ ((2 : ℝ) - 1) * Real.exp (-(ρ * s))) (Ioi 0) :=
      .of_integral_ne_zero (by rw [key]; positivity)
    exact this.congr_fun hcongr measurableSet_Ioi
  have hI2 : ∫ s in Ioi (0 : ℝ), s * Real.exp (-ρ * s) = 1 / ρ ^ 2 := by
    have hG : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, key, hG, mul_one, Real.rpow_two,
      div_pow, one_pow]
  have e : (fun s : ℝ => Real.exp (-ρ * s) *
      Real.log (N0 ^ (1 / (σ - 1)) * Real.exp (g * s / (σ - 1)) * (L - α * g))) =
      fun s => K * Real.exp (-ρ * s) + g / (σ - 1) * (s * Real.exp (-ρ * s)) := by
    funext s; rw [hlog]; ring
  rw [e, integral_add (hint1.const_mul K) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, hI1, hI2, problem104Welfare, hK]
  have hρ0 := hρ.ne'
  rcases eq_or_ne (σ - 1) 0 with h | h
  · simp [h, div_eq_mul_inv]
  · field_simp
    ring

/-- Feenstra, Problem 10.4, p. 369: the first-order condition
`dW/dg = 1/[(σ−1)ρ²] − α/[ρ(L − αg)]` vanishes at `g^{opt} = L/α − (σ−1)ρ`. -/
theorem problem_10_4_foc {σ α ρ L N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hρ : 0 < ρ) :
    HasDerivAt (problem104Welfare σ α ρ L N0)
      (1 / ((σ - 1) * ρ ^ 2) - α / (ρ * (L - α * (L / α - (σ - 1) * ρ))))
      (L / α - (σ - 1) * ρ) ∧
    1 / ((σ - 1) * ρ ^ 2) - α / (ρ * (L - α * (L / α - (σ - 1) * ρ))) = 0 := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hX : L - α * (L / α - (σ - 1) * ρ) = (σ - 1) * ρ * α := by field_simp; ring
  have hXpos : 0 < L - α * (L / α - (σ - 1) * ρ) := by
    rw [hX]; exact mul_pos (mul_pos (by linarith) hρ) hα
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun g : ℝ => L - α * g) (0 - α * 1) (L / α - (σ - 1) * ρ) :=
      (hasDerivAt_const _ L).sub ((hasDerivAt_id _).const_mul α)
    have h2 := (h1.log hXpos.ne').div_const ρ
    have h3 := ((hasDerivAt_id (L / α - (σ - 1) * ρ)).div_const ((σ - 1) * ρ ^ 2)).const_add
      (Real.log N0 / ((σ - 1) * ρ))
    have h := h3.add h2
    refine h.congr_deriv ?_
    field_simp
    ring
  · rw [hX]; field_simp; ring

/-- Feenstra, Problem 10.4, p. 369: the planner's growth rate `g^{opt} = L/α − (σ−1)ρ` is the
unique maximiser of `W` over growth rates with `αg < L`, and `g^{opt} = σ g_a`. Hence
`g^{opt} > g_a` exactly when `g_a > 0`, i.e. under the maintained condition `L/α > (σ−1)ρ`
(p. 352): the market grows too slowly. -/
theorem problem_10_4 {σ α ρ L N0 : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hρ : 0 < ρ) :
    (∀ g : ℝ, α * g < L →
      problem104Welfare σ α ρ L N0 g ≤ problem104Welfare σ α ρ L N0 (L / α - (σ - 1) * ρ)) ∧
    (∀ g : ℝ, α * g < L →
      problem104Welfare σ α ρ L N0 g = problem104Welfare σ α ρ L N0 (L / α - (σ - 1) * ρ) →
        g = L / α - (σ - 1) * ρ) ∧
    L / α - (σ - 1) * ρ = σ * spilloverGrowthRate σ α ρ L ∧
    (spilloverGrowthRate σ α ρ L < L / α - (σ - 1) * ρ ↔ 0 < spilloverGrowthRate σ α ρ L) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  set us := (σ - 1) * ρ * α with hus
  have huspos : 0 < us := mul_pos (mul_pos hσ1 hρ) hα
  have hX : L - α * (L / α - (σ - 1) * ρ) = us := by rw [hus]; field_simp; ring
  -- `W(g) − W(g^{opt}) = (1/ρ)[(1 − u/u*) + ln(u/u*)]` with `u = L − αg`
  have hdiff : ∀ g : ℝ, α * g < L →
      problem104Welfare σ α ρ L N0 g - problem104Welfare σ α ρ L N0 (L / α - (σ - 1) * ρ) =
        (1 / ρ) * ((1 - (L - α * g) / us) + Real.log ((L - α * g) / us)) := by
    intro g hg
    have hu : 0 < L - α * g := by linarith
    unfold problem104Welfare
    rw [hX, Real.log_div hu.ne' huspos.ne', hus]
    field_simp
    ring
  refine ⟨fun g hg => ?_, fun g hg heq => ?_, ?_, ?_⟩
  · have hq : 0 < (L - α * g) / us := div_pos (by linarith) huspos
    have h1 := Real.log_le_sub_one_of_pos hq
    have h2 := hdiff g hg
    have : (1 / ρ) * ((1 - (L - α * g) / us) + Real.log ((L - α * g) / us)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · have hq : 0 < (L - α * g) / us := div_pos (by linarith) huspos
    have h2 := hdiff g hg
    rw [heq, sub_self] at h2
    have h3 : (1 - (L - α * g) / us) + Real.log ((L - α * g) / us) = 0 := by
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact absurd h (by positivity)
      · exact h
    have hx : (L - α * g) / us = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos hq hne
      linarith
    rw [div_eq_one_iff_eq huspos.ne'] at hx
    rw [← hX] at hx
    have : α * g = α * (L / α - (σ - 1) * ρ) := by linarith
    exact mul_left_cancel₀ hα.ne' this
  · unfold spilloverGrowthRate; field_simp
  · have e : L / α - (σ - 1) * ρ = σ * spilloverGrowthRate σ α ρ L := by
      unfold spilloverGrowthRate; field_simp
    rw [e]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- Feenstra, Problem 10.5, p. 369: the home share of world spending on final goods,
`s = wσ(L − αg)/[(E + E*)(σ−1)]`. -/
noncomputable def problem105Share (σ α L w g E Es : ℝ) : ℝ :=
  w * σ * (L - α * g) / ((E + Es) * (σ - 1))

/-- Feenstra, Problem 10.5, p. 369: the bracket in the log-derivative of `s` is the
expenditure-weighted mean of `Ė/E` and `Ė*/E*`, which equals `Ṙ − ρ` when both countries
satisfy (10.20). -/
theorem problem_10_5_bracket {E Es Rd ρ : ℝ} (hE : 0 < E) (hEs : 0 < Es) :
    (E * (Rd - ρ) / E) * (E / (E + Es)) + (Es * (Rd - ρ) / Es) * (Es / (E + Es)) = Rd - ρ := by
  have : 0 < E + Es := add_pos hE hEs
  field_simp

/-- Feenstra, Problem 10.5, pp. 369–370, corrected: if `w, g, E, E*` are differentiable with
`Ė = E(Ṙ − ρ)` and `Ė* = E*(Ṙ − ρ)` (10.20), then the share `s` satisfies
`ṡ/s = ŵ − αġ/(L − αg) − (Ṙ − ρ)`. The book prints `ġ/(L − αg)`, without `α`. -/
theorem problem_10_5_share_hasDerivAt {σ α L ρ Rd t w' g' : ℝ} {w g E Es : ℝ → ℝ}
    (hσ : 1 < σ) (hw : HasDerivAt w w' t) (hg : HasDerivAt g g' t)
    (hE : HasDerivAt E (E t * (Rd - ρ)) t) (hEs : HasDerivAt Es (Es t * (Rd - ρ)) t)
    (hw0 : 0 < w t) (hX0 : 0 < L - α * g t) (hE0 : 0 < E t) (hEs0 : 0 < Es t) :
    HasDerivAt (fun s => problem105Share σ α L (w s) (g s) (E s) (Es s))
      (problem105Share σ α L (w t) (g t) (E t) (Es t) *
        (w' / w t - α * g' / (L - α * g t) - (Rd - ρ))) t := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hsum : 0 < E t + Es t := add_pos hE0 hEs0
  have hnum := (hw.mul_const σ).mul ((hasDerivAt_const t L).sub (hg.const_mul α))
  have hden := (hE.add hEs).mul_const (σ - 1)
  have h := hnum.div hden (mul_ne_zero hsum.ne' hσ1)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at h
  unfold problem105Share
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Feenstra, Problem 10.5, p. 370, corrected: the home real interest rate is
`Ṙ − ŵ = ρ − ṡ/s − αġ/(L − αg)` (the same form holds abroad). -/
theorem problem_10_5_realRate {ρ Rd wh sh q : ℝ} (h : sh = wh - q - (Rd - ρ)) :
    Rd - wh = ρ - sh - q := by linarith

/-- Feenstra, Problem 10.5, pp. 369–370: the printed log-derivative
`ṡ/s = ŵ − ġ/(L − αg) − (Ṙ − ρ)` is false. Take `σ = 2`, `α = 2`, `L = 8`, `ρ = Ṙ = 0`,
`w = E = E* = 1` (constant) and `g(t) = t` at `t = 1`: then `s(t) = 8 − 2t`, so
`ṡ/s = −1/3`, while the printed formula gives `−1/6`. -/
theorem problem_10_5_printed_false :
    ¬ ∀ (σ α L ρ Rd t w' g' sd : ℝ) (w g E Es : ℝ → ℝ),
      HasDerivAt w w' t → HasDerivAt g g' t → HasDerivAt E (E t * (Rd - ρ)) t →
      HasDerivAt Es (Es t * (Rd - ρ)) t →
      HasDerivAt (fun s => problem105Share σ α L (w s) (g s) (E s) (Es s)) sd t →
      sd / problem105Share σ α L (w t) (g t) (E t) (Es t) =
        w' / w t - g' / (L - α * g t) - (Rd - ρ) := by
  intro h
  have hw : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 1 := hasDerivAt_const _ _
  have hg : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id' 1
  have hE : HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ : ℝ => (1 : ℝ)) 1 * (0 - 0)) 1 := by
    simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  have hs := problem_10_5_share_hasDerivAt (σ := 2) (α := 2) (L := 8) one_lt_two hw hg hE hE
    one_pos (by norm_num) one_pos one_pos
  have := h 2 2 8 0 0 1 0 1 _ (fun _ => 1) (fun s => s) (fun _ => 1) (fun _ => 1) hw hg hE hE hs
  norm_num [problem105Share] at this

/-- Feenstra, Problem 10.5(a), p. 370, with the needed hypotheses explicit. Suppose at every date
the home growth rate obeys (10.35), `g = L/(ασ) − ((σ−1)/σ)r` with real rate `r = Ṙ − ŵ`, and
`r = ρ − ṡ/s − αġ/(L − αg)` (`problem_10_5_realRate`). If `ṡ/s → 0` and `αġ/(L − αg) → 0`,
then `r → ρ` and `g → g_a = [L/α − (σ−1)ρ]/σ`. (The problem argues from `s → 1`, which alone
does not make `ṡ/s` tend to zero.) -/
theorem problem_10_5_a {σ α ρ L : ℝ} {g r sr q : ℝ → ℝ} (hσ : 1 < σ) (hα : 0 < α)
    (h35 : ∀ t, g t = L / (α * σ) - ((σ - 1) / σ) * r t) (hr : ∀ t, r t = ρ - sr t - q t)
    (hsr : Tendsto sr atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 ρ) ∧ Tendsto g atTop (𝓝 (spilloverGrowthRate σ α ρ L)) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hrl : Tendsto r atTop (𝓝 ρ) := by
    have := (tendsto_const_nhds (x := ρ)).sub hsr |>.sub hq
    rw [sub_zero, sub_zero] at this
    exact this.congr fun t => (hr t).symm
  refine ⟨hrl, ?_⟩
  have := (tendsto_const_nhds (x := L / (α * σ))).sub (hrl.const_mul ((σ - 1) / σ))
  have e : L / (α * σ) - (σ - 1) / σ * ρ = spilloverGrowthRate σ α ρ L := by
    unfold spilloverGrowthRate; field_simp
  rw [e] at this
  exact this.congr fun t => (h35 t).symm

/-- Feenstra, Problem 10.5(b), p. 370. Suppose the foreign growth rate obeys (10.35),
`g* = L*/(ασ) − ((σ−1)/σ)r*`, with `r* = ρ − ṡ*/s* − αġ*/(L* − αg*)`, and part (b) of the
Feenstra (1996) theorem holds, `g* → g_a* − (Δ−1)A` with `A = (L − L*)/(ασ) > 0`. Then the
foreign real rate tends to `ρ + (σ/(σ−1))(Δ−1)A > ρ`, and
`ṡ*/s* + αġ*/(L* − αg*) → −(σ/(σ−1))(Δ−1)A < 0`. -/
theorem problem_10_5_b {σ η α ρ L Ls : ℝ} {gs rs srs qs : ℝ → ℝ} (hσ : 1 < σ) (hη : 1 < η)
    (hα : 0 < α) (hL : Ls < L) (h35 : ∀ t, gs t = Ls / (α * σ) - ((σ - 1) / σ) * rs t)
    (hr : ∀ t, rs t = ρ - srs t - qs t)
    (hb : Tendsto gs atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
      (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))))) :
    Tendsto rs atTop (𝓝 (ρ + σ / (σ - 1) * ((feenstra1996Delta η σ - 1) *
      ((L - Ls) / (α * σ))))) ∧
    ρ < ρ + σ / (σ - 1) * ((feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ))) ∧
    Tendsto (fun t => srs t + qs t) atTop (𝓝 (-(σ / (σ - 1) * ((feenstra1996Delta η σ - 1) *
      ((L - Ls) / (α * σ)))))) := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hσ1' : σ - 1 ≠ 0 := hσ1.ne'
  set A := (L - Ls) / (α * σ) with hA
  have hApos : 0 < A := div_pos (by linarith) (mul_pos hα hσ0)
  have hΔ := equation_10_40 hη hσ
  -- invert (10.35): `r* = (σ/(σ−1)) (L*/(ασ) − g*)`
  have hinv : ∀ t, rs t = σ / (σ - 1) * (Ls / (α * σ) - gs t) := by
    intro t; rw [h35 t]; field_simp; ring
  have hlim : Tendsto rs atTop (𝓝 (σ / (σ - 1) * (Ls / (α * σ) -
      (spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * A)))) :=
    ((tendsto_const_nhds.sub hb).const_mul _).congr fun t => (hinv t).symm
  have e : σ / (σ - 1) * (Ls / (α * σ) - (spilloverGrowthRate σ α ρ Ls -
      (feenstra1996Delta η σ - 1) * A)) = ρ + σ / (σ - 1) * ((feenstra1996Delta η σ - 1) * A) := by
    unfold spilloverGrowthRate; field_simp; ring
  rw [e] at hlim
  refine ⟨hlim, ?_, ?_⟩
  · have : 0 < σ / (σ - 1) * ((feenstra1996Delta η σ - 1) * A) :=
      mul_pos (div_pos hσ0 hσ1) (mul_pos (by linarith) hApos)
    linarith
  · have := (tendsto_const_nhds (x := ρ)).sub hlim
    rw [sub_add_cancel_left] at this
    exact this.congr fun t => by rw [hr t]; ring

/-- Feenstra, **Feenstra (1996) theorem** (a)–(c), with part (a) derived from Problem 10.5(a)
rather than assumed. Hypotheses: (10.35) at home with the real-rate identity of Problem 10.5,
`ṡ/s → 0`, `αġ/(L − αg) → 0`, the relations (10.36)–(10.38) and `X̂ − X̂* → 0`. -/
theorem feenstra1996_of_problem_10_5 {σ η α ρ L Ls : ℝ} {g gs ω pd ξ r sr q : ℝ → ℝ}
    (hσ : 1 < σ) (hη : 1 < η) (hα : 0 < α) (hL : Ls < L)
    (h35 : ∀ t, g t = L / (α * σ) - ((σ - 1) / σ) * r t) (hr : ∀ t, r t = ρ - sr t - q t)
    (hsr : Tendsto sr atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (h36 : ∀ t, g t - gs t = (L - Ls) / (α * σ) + ((σ - 1) / σ) * ω t)
    (h37 : ∀ t, pd t = ω t - (g t - gs t) / (σ - 1))
    (h38 : ∀ t, pd t = -(1 / η) * ((g t - gs t) / (σ - 1) + ξ t))
    (hξ : Tendsto ξ atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 (spilloverGrowthRate σ α ρ L)) ∧
      Tendsto gs atTop (𝓝 (spilloverGrowthRate σ α ρ Ls -
        (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)))) ∧
      spilloverGrowthRate σ α ρ Ls - (feenstra1996Delta η σ - 1) * ((L - Ls) / (α * σ)) <
        spilloverGrowthRate σ α ρ Ls ∧
      Tendsto ω atTop (𝓝 (feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) /
        (σ - 1))) ∧
      0 < feenstra1996Delta η σ * (1 - 1 / η) * ((L - Ls) / (α * σ)) / (σ - 1) ∧
      Tendsto pd atTop (𝓝 (-(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)))) ∧
      -(feenstra1996Delta η σ * ((L - Ls) / (α * σ))) / (η * (σ - 1)) < 0 := by
  have ha := (problem_10_5_a hσ hα h35 hr hsr hq).2
  obtain ⟨-, hb, hb', hc1, hc1', hc2, hc2'⟩ := feenstra1996 hσ hη hα hL h36 h37 h38 hξ ha
  exact ⟨ha, hb, hb', hc1, hc1', hc2, hc2'⟩

/-- Non-vacuity of `problem_10_5_a` and `feenstra1996_of_problem_10_5`: with `σ = 2`, `α = 1`,
`ρ = 0`, `L = 2`, the constant paths `g = 1`, `r = ṡ/s = αġ/(L − αg) = 0` satisfy (10.35) and the
real-rate identity. -/
theorem problem_10_5_instance :
    (∀ _t : ℝ, (1 : ℝ) = 2 / (1 * 2) - ((2 - 1) / 2) * 0) ∧ (∀ _t : ℝ, (0 : ℝ) = 0 - 0 - 0) ∧
      Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
  ⟨fun _ => by norm_num, fun _ => by norm_num, tendsto_const_nhds⟩

end Feenstra.TradeEndogenousGrowth

set_option linter.style.longLine false
#print axioms Feenstra.TradeEndogenousGrowth.productivity_clm_apply
#print axioms Feenstra.TradeEndogenousGrowth.productivity_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_1
#print axioms Feenstra.TradeEndogenousGrowth.productivity_competitive_shares
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_1_prime
#print axioms Feenstra.TradeEndogenousGrowth.productivity_euler
#print axioms Feenstra.TradeEndogenousGrowth.productivity_euler_instance
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_2
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_3
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_4
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_4_understates
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_5
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_5_footnote_5
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_6
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_6_footnote_7
#print axioms Feenstra.TradeEndogenousGrowth.productivity_harrison_arithmetic
#print axioms Feenstra.TradeEndogenousGrowth.immiserizing_envelope
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_7
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_8
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_9
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_10
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_11
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_12
#print axioms Feenstra.TradeEndogenousGrowth.bhagwati
#print axioms Feenstra.TradeEndogenousGrowth.bhagwati_lhs_gt_one_iff
#print axioms Feenstra.TradeEndogenousGrowth.bhagwati_inelastic_instance
#print axioms Feenstra.TradeEndogenousGrowth.bhagwati_elastic_instance
#print axioms Feenstra.TradeEndogenousGrowth.immiserizingWelfare
#print axioms Feenstra.TradeEndogenousGrowth.immiserizingPrice
#print axioms Feenstra.TradeEndogenousGrowth.immiserizing_example_discrete
#print axioms Feenstra.TradeEndogenousGrowth.immiserizing_example
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubertPPS
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubertGDP
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_13
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubertGDP_convexOn
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubert_hotelling
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_14
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubert_G11_nonneg
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_15
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubert_supply_elasticity
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubertExampleSet
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubert_example_gdp
#print axioms Feenstra.TradeEndogenousGrowth.findlayGrubert_instance
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowthCES
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_17
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowth_output_strictMonoOn
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_20
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_20_normalisation
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_21
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_21_monopoly
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_22
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowthValue
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowthValue_eq
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_24
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_24_fixed_cost
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_25
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_26
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_27
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_28
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_28_pos
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowth_production_labour_pos
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowth_output_growth
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowth_output_rate
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowthValue_exp
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowth_bgp_value
#print axioms Feenstra.TradeEndogenousGrowth.varietyGrowth_bgp
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_1_a
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_1_b_cramer
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_1_b_weak
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_1_b
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_1_b_needs_substitution
#print axioms Feenstra.TradeEndogenousGrowth.translogOwnPath
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_share_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_logG_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_log_output
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_a
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_a_pos_iff
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_b
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_b_gt_one
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_2_instance
#print axioms Feenstra.TradeEndogenousGrowth.spilloverUtility
#print axioms Feenstra.TradeEndogenousGrowth.spilloverPriceIndex
#print axioms Feenstra.TradeEndogenousGrowth.spilloverDemand
#print axioms Feenstra.TradeEndogenousGrowth.spilloverGrowthRate
#print axioms Feenstra.TradeEndogenousGrowth.spilloverPriceIndex_eq_border
#print axioms Feenstra.TradeEndogenousGrowth.spilloverDemand_eq_border
#print axioms Feenstra.TradeEndogenousGrowth.spilloverPriceIndex_pos
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_30
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_29_logRealExpenditure
#print axioms Feenstra.TradeEndogenousGrowth.spillover_steadyState_iff
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_32
#print axioms Feenstra.TradeEndogenousGrowth.spillover_scaleEffect
#print axioms Feenstra.TradeEndogenousGrowth.spilloverGrowthRate_pos_iff
#print axioms Feenstra.TradeEndogenousGrowth.semiEndogenous_growth_tendsto_zero
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996Delta
#print axioms Feenstra.TradeEndogenousGrowth.noSpilloverFinalPrice
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_35
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_36
#print axioms Feenstra.TradeEndogenousGrowth.noSpillover_hasDerivAt_rpow_mul
#print axioms Feenstra.TradeEndogenousGrowth.noSpillover_finalPrice_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.noSpillover_output_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_37
#print axioms Feenstra.TradeEndogenousGrowth.noSpillover_priceRatio_of_demand
#print axioms Feenstra.TradeEndogenousGrowth.noSpillover_priceRatio_logDeriv
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_38
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_denom_mem
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_40
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_39
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_no_steadyState
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996Delta_two_two
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_instance
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_without_hypothesis_false
#print axioms Feenstra.TradeEndogenousGrowth.noSpillover_priceIndex_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_priceIndex_tendsto
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_footnote18
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_priceIndex_instance
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaLogMean
#print axioms Feenstra.TradeEndogenousGrowth.varietyOutput
#print axioms Feenstra.TradeEndogenousGrowth.varietyUnitCost
#print axioms Feenstra.TradeEndogenousGrowth.varietyShare
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaWeight
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaIndex
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaLogMean_self
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaLogMean_comm
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia_log_sub_ne
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaLogMean_mul_log_sub
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaLogMean_mem_Icc
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaLogMean_pos
#print axioms Feenstra.TradeEndogenousGrowth.varietyUnitCost_univ
#print axioms Feenstra.TradeEndogenousGrowth.varietyUnitCost_rpow
#print axioms Feenstra.TradeEndogenousGrowth.varietyCostSum_pos
#print axioms Feenstra.TradeEndogenousGrowth.varietyUnitCost_pos
#print axioms Feenstra.TradeEndogenousGrowth.varietyUnitCost_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia_mul_rpow_neg
#print axioms Feenstra.TradeEndogenousGrowth.varietyShare_of_scaled
#print axioms Feenstra.TradeEndogenousGrowth.varietyDemand_scaled
#print axioms Feenstra.TradeEndogenousGrowth.varietyShare_pos_of_scaled
#print axioms Feenstra.TradeEndogenousGrowth.varietyShare_sum
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia_logMeanSum_pos
#print axioms Feenstra.TradeEndogenousGrowth.satoVartiaWeight_sum
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia_weighted_logShare
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia_of_scaled
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_42
#print axioms Feenstra.TradeEndogenousGrowth.satoVartia_instance
#print axioms Feenstra.TradeEndogenousGrowth.varietyLambda
#print axioms Feenstra.TradeEndogenousGrowth.varietyTFP
#print axioms Feenstra.TradeEndogenousGrowth.varietyLambda_eq_one_sub
#print axioms Feenstra.TradeEndogenousGrowth.varietyLambda_of_scaled
#print axioms Feenstra.TradeEndogenousGrowth.varietyLambda_pos
#print axioms Feenstra.TradeEndogenousGrowth.varietyLambda_le_one
#print axioms Feenstra.TradeEndogenousGrowth.varietyUnitCost_eq_mul_lambda
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1994
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1994_fixed
#print axioms Feenstra.TradeEndogenousGrowth.equation_10_48
#print axioms Feenstra.TradeEndogenousGrowth.varietyTFP_nonneg
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1994_correction_lowerSigma
#print axioms Feenstra.TradeEndogenousGrowth.newGoodsOnes
#print axioms Feenstra.TradeEndogenousGrowth.newGoodsDemand
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1994_instance
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_3_pointwise
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_3
#print axioms Feenstra.TradeEndogenousGrowth.problem104Welfare
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_4_integral
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_4_foc
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_4
#print axioms Feenstra.TradeEndogenousGrowth.problem105Share
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_bracket
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_share_hasDerivAt
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_realRate
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_printed_false
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_a
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_b
#print axioms Feenstra.TradeEndogenousGrowth.feenstra1996_of_problem_10_5
#print axioms Feenstra.TradeEndogenousGrowth.problem_10_5_instance
