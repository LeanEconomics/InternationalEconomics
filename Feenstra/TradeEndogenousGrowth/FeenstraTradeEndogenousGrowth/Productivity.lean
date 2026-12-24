/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib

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
