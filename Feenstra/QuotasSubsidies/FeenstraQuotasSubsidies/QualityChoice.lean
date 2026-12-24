/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib
import TIOMonopoly.Multiproduct

/-!
# Quality choice: the free-trade equilibrium (Feenstra, Ch. 8, pp. 263–267)

Varieties `i` have characteristics `zᵢ : Z`, scalar quality `f(zᵢ)`, consumption `cᵢ`, unit costs
`gᵢ(zᵢ)`. Effective demand is `dᵢ = f(zᵢ)cᵢ` and the quality-adjusted price is `qᵢ = pᵢ/f(zᵢ)`.
For the firm's problem, `ι` indexes the firm's own products and the demand `d(q)` takes the other
firms' prices and income as fixed.

* `qualityUtility` (8.1), `qualityCESUtility` (8.2), `qualityAdjustedPrice`, `qualityEffective`.
* `quality_expenditure_eq`, `equation_8_3` (the Lagrangian in `(d, q)` form), and
  `equation_8_3_argmax`: `c` solves the consumer problem iff `d = fc` solves the problem in
  quality-adjusted form.
* `qualityProfitP`, `qualityProfitQ`, `equation_8_4` (the two profit expressions agree) and
  `equation_8_4_argmax` (`(p, z)` is optimal iff `(p/f(z), z)` is).
* `quality_characteristics_min` (generic: whenever profit is `∑ (rᵢ(q) − κᵢ(zᵢ))dᵢ(q)` with
  `dᵢ > 0` and `z` chosen with `q`, each `zᵢ` minimises `κᵢ`), `equation_8_5_min` (the optimal
  characteristics minimise `gᵢ/f`), `equation_8_5` (the first-order condition
  `(1/f)∂f/∂z = (1/gᵢ)∂gᵢ/∂z` at an interior minimum of `gᵢ/f`).
* `equation_8_6` (multiproduct first-order condition, from Tirole's `eq_1_6_separable`),
  `equation_8_7` (with symmetric demand derivatives, in elasticity form),
  `quality_costPriceRatio` (`(gⱼ/f)/(pⱼ/f) = gⱼ/pⱼ`), `equation_8_8` (a common markup `μ`
  gives `(μ − 1)/μ = 1/(−∑ⱼ ∂ln dᵢ/∂ln qⱼ)`), `quality_lerner` (`(μ − 1)/μ = (p − g)/p`).
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι Z : Type*} [Fintype ι]

/-- Feenstra, (8.1), p. 263: aggregate utility `U[f(z₁)c₁, …, f(z_N)c_N]`. -/
def qualityUtility (U : (ι → ℝ) → ℝ) (f : Z → ℝ) (z : ι → Z) (c : ι → ℝ) : ℝ :=
  U fun i => f (z i) * c i

/-- Feenstra, (8.2), p. 264: CES aggregate utility `∑ᵢ [f(zᵢ)cᵢ]^((σ−1)/σ)`. -/
noncomputable def qualityCESUtility (σ : ℝ) (f : Z → ℝ) (z : ι → Z) (c : ι → ℝ) : ℝ :=
  ∑ i, (f (z i) * c i) ^ ((σ - 1) / σ)

/-- Feenstra, p. 264: quality-adjusted prices `qᵢ = pᵢ/f(zᵢ)`. -/
noncomputable def qualityAdjustedPrice (f : Z → ℝ) (z : ι → Z) (p : ι → ℝ) (i : ι) : ℝ :=
  p i / f (z i)

/-- Feenstra, p. 265: effective (quality-adjusted) demand `dᵢ = f(zᵢ)cᵢ`. -/
def qualityEffective (f : Z → ℝ) (z : ι → Z) (c : ι → ℝ) (i : ι) : ℝ := f (z i) * c i

/-- Feenstra, p. 265: with `f > 0`, expenditure is the same in both forms, `∑ pᵢcᵢ = ∑ qᵢdᵢ`. -/
theorem quality_expenditure_eq {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, f (z i) ≠ 0) (p c : ι → ℝ) :
    ∑ i, p i * c i = ∑ i, qualityAdjustedPrice f z p i * qualityEffective f z c i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qualityAdjustedPrice qualityEffective
  field_simp [hf i]

/-- Feenstra, (8.3), p. 265: the consumer's Lagrangian rewritten in effective demands and
quality-adjusted prices. -/
theorem equation_8_3 {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, f (z i) ≠ 0) (U : (ι → ℝ) → ℝ)
    (lam I : ℝ) (p c : ι → ℝ) :
    qualityUtility U f z c + lam * (I - ∑ i, p i * c i) =
      U (qualityEffective f z c) +
        lam * (I - ∑ i, qualityAdjustedPrice f z p i * qualityEffective f z c i) := by
  rw [quality_expenditure_eq hf]; rfl

/-- Feenstra, p. 265: the consumer problem in `c` (prices `p`) and in `d = f c` (prices `q`) are
the same problem: `c` is optimal in the budget set `{c ≥ 0, ∑ pc ≤ I}` iff `d = fc` is optimal in
`{d ≥ 0, ∑ qd ≤ I}`. -/
theorem equation_8_3_argmax {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, 0 < f (z i))
    (U : (ι → ℝ) → ℝ) (I : ℝ) (p cstar : ι → ℝ) :
    ((0 ≤ cstar ∧ ∑ i, p i * cstar i ≤ I) ∧
        ∀ c, 0 ≤ c → ∑ i, p i * c i ≤ I → qualityUtility U f z c ≤ qualityUtility U f z cstar) ↔
      ((0 ≤ qualityEffective f z cstar ∧
          ∑ i, qualityAdjustedPrice f z p i * qualityEffective f z cstar i ≤ I) ∧
        ∀ d, 0 ≤ d → ∑ i, qualityAdjustedPrice f z p i * d i ≤ I →
          U d ≤ U (qualityEffective f z cstar)) := by
  have hf0 : ∀ i, f (z i) ≠ 0 := fun i => (hf i).ne'
  have hnn : ∀ c : ι → ℝ, 0 ≤ c ↔ 0 ≤ qualityEffective f z c := fun c =>
    ⟨fun h i => mul_nonneg (hf i).le (h i), fun h i =>
      nonneg_of_mul_nonneg_right (by simpa [qualityEffective, mul_comm] using h i) (hf i)⟩
  have hback : ∀ d : ι → ℝ, qualityEffective f z (fun i => d i / f (z i)) = d := fun d => by
    funext i; unfold qualityEffective; field_simp [hf0 i]
  rw [← hnn, ← quality_expenditure_eq hf0]
  refine and_congr Iff.rfl ⟨fun h d hd hb => ?_, fun h c hc hb => ?_⟩
  · have hd' : 0 ≤ fun i => d i / f (z i) := by rw [hnn, hback]; exact hd
    have hb' : ∑ i, p i * (d i / f (z i)) ≤ I := by
      rw [quality_expenditure_eq hf0, hback]; exact hb
    have := h _ hd' hb'
    unfold qualityUtility at this
    rwa [show (fun i => f (z i) * (d i / f (z i))) = d from hback d] at this
  · have := h (qualityEffective f z c) ((hnn c).1 hc) (by rwa [← quality_expenditure_eq hf0])
    exact this

/-- Feenstra, (8.4), left side, p. 265: profit `∑ᵢ (pᵢ − gᵢ(zᵢ))cᵢ` with `cᵢ = dᵢ(q)/f(zᵢ)` and
`q = p/f(z)`. -/
noncomputable def qualityProfitP (d : (ι → ℝ) → ι → ℝ) (f : Z → ℝ) (g : ι → Z → ℝ)
    (p : ι → ℝ) (z : ι → Z) : ℝ :=
  ∑ i, (p i - g i (z i)) * (d (qualityAdjustedPrice f z p) i / f (z i))

/-- Feenstra, (8.4), right side, p. 265: profit `∑ᵢ (qᵢ − gᵢ(zᵢ)/f(zᵢ))dᵢ(q)`. -/
noncomputable def qualityProfitQ (d : (ι → ℝ) → ι → ℝ) (f : Z → ℝ) (g : ι → Z → ℝ)
    (q : ι → ℝ) (z : ι → Z) : ℝ :=
  ∑ i, (q i - g i (z i) / f (z i)) * d q i

/-- Feenstra, (8.4), p. 265: the two profit expressions agree under the change of variables
`qᵢ = pᵢ/f(zᵢ)`. -/
theorem equation_8_4 {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, f (z i) ≠ 0)
    (d : (ι → ℝ) → ι → ℝ) (g : ι → Z → ℝ) (p : ι → ℝ) :
    qualityProfitP d f g p z = qualityProfitQ d f g (qualityAdjustedPrice f z p) z := by
  unfold qualityProfitP qualityProfitQ
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qualityAdjustedPrice
  field_simp [hf i]

/-- Feenstra, (8.4), p. 265: since prices and characteristics are chosen together, `(p, z)`
maximises the profit in `p`-form iff `(p/f(z), z)` maximises it in `q`-form. -/
theorem equation_8_4_argmax {f : Z → ℝ} (hf : ∀ x, f x ≠ 0) (d : (ι → ℝ) → ι → ℝ)
    (g : ι → Z → ℝ) (p : ι → ℝ) (z : ι → Z) :
    (∀ p' z', qualityProfitP d f g p' z' ≤ qualityProfitP d f g p z) ↔
      ∀ q' z', qualityProfitQ d f g q' z' ≤
        qualityProfitQ d f g (qualityAdjustedPrice f z p) z := by
  rw [← equation_8_4 (fun i => hf (z i))]
  constructor
  · intro h q' z'
    have hq : qualityAdjustedPrice f z' (fun i => q' i * f (z' i)) = q' := by
      funext i; unfold qualityAdjustedPrice; field_simp [hf (z' i)]
    have := h (fun i => q' i * f (z' i)) z'
    rwa [equation_8_4 (fun i => hf (z' i)), hq] at this
  · intro h p' z'
    rw [equation_8_4 (fun i => hf (z' i))]
    exact h _ _

/-- Feenstra, p. 265 (generic form of the characteristics argument): if profit is
`∑ᵢ (rᵢ(q) − κᵢ(zᵢ))dᵢ(q)`, demands depend on `z` only through `q`, `dᵢ(q) > 0`, and `z` is
optimal given `q`, then each `zᵢ` minimises `κᵢ`. -/
theorem quality_characteristics_min {d : (ι → ℝ) → ι → ℝ} {r : ι → (ι → ℝ) → ℝ}
    {κ : ι → Z → ℝ} {q : ι → ℝ} {z : ι → Z}
    (hmax : ∀ z' : ι → Z,
      ∑ i, (r i q - κ i (z' i)) * d q i ≤ ∑ i, (r i q - κ i (z i)) * d q i)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) : κ i (z i) ≤ κ i w := by
  classical
  have h := hmax (Function.update z i w)
  have e1 : ∑ j, (r j q - κ j (Function.update z i w j)) * d q j =
      (r i q - κ i w) * d q i + ∑ j ∈ univ.erase i, (r j q - κ j (z j)) * d q j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [e1, ← Finset.add_sum_erase _ _ (mem_univ i)] at h
  have h2 : (r i q - κ i w) * d q i ≤ (r i q - κ i (z i)) * d q i := by linarith
  nlinarith [hd i]

/-- Feenstra, p. 265: at a joint optimum of (8.4) over `(q, z)` with positive demands, each
product's characteristics minimise unit cost per unit of quality `gᵢ/f`. -/
theorem equation_8_5_min {d : (ι → ℝ) → ι → ℝ} {f : Z → ℝ} {g : ι → Z → ℝ} {q : ι → ℝ}
    {z : ι → Z} (hmax : ∀ q' z', qualityProfitQ d f g q' z' ≤ qualityProfitQ d f g q z)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) : g i (z i) / f (z i) ≤ g i w / f w :=
  quality_characteristics_min (r := fun j q => q j) (κ := fun j x => g j x / f x)
    (fun z' => hmax q z') hd i w

/-- Feenstra, (8.5), p. 265: at an interior local minimum `z` of `g/f` (with `f, g > 0` and
derivatives `f'`, `g'`), relative marginal utility equals relative marginal cost:
`(1/f(z))·∂f/∂z = (1/g(z))·∂g/∂z`. -/
theorem equation_8_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {f' g' : StrongDual ℝ E} {z : E} (hmin : IsLocalMin (fun x => g x / f x) z)
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hfz : 0 < f z) (hgz : 0 < g z) :
    (1 / f z) • f' = (1 / g z) • g' := by
  set m := g z / f z with hm
  have hpos : ∀ᶠ x in nhds z, 0 < f x := hf.continuousAt.eventually (lt_mem_nhds hfz)
  have hloc : IsLocalMin (fun x => g x - m * f x) z := by
    filter_upwards [hmin, hpos] with x hx hfx
    have h1 : m ≤ g x / f x := hx
    rw [le_div_iff₀ hfx] at h1
    have h0 : g z - m * f z = 0 := by rw [hm]; field_simp; ring
    linarith
  have hd : HasFDerivAt (fun x => g x - m * f x) (g' - m • f') z := hg.sub (hf.const_mul m)
  have h0 := hloc.hasFDerivAt_eq_zero hd
  have hg' : g' = m • f' := sub_eq_zero.1 h0
  rw [hg', smul_smul, hm]
  congr 1
  field_simp

/-- Feenstra, (8.6), p. 266: the multiproduct first-order condition for `qᵢ`,
`dᵢ + ∑ⱼ (qⱼ − gⱼ/f)·∂dⱼ/∂qᵢ = 0`, with `κⱼ = gⱼ(zⱼ)/f(zⱼ)` and `ddⱼ = ∂dⱼ/∂qᵢ`. This is Tirole's
multiproduct monopoly condition (1.6) with constant marginal costs `κⱼ`. -/
theorem equation_8_6 [DecidableEq ι] {d : (ι → ℝ) → ι → ℝ} {κ q dd : ι → ℝ} {i : ι}
    (hopt : IsLocalMax
      (fun t => ∑ j, (Function.update q i t j - κ j) * d (Function.update q i t) j) (q i))
    (hd : ∀ j, HasDerivAt (fun t => d (Function.update q i t) j) (dd j) (q i)) :
    d q i + ∑ j, (q j - κ j) * dd j = 0 := by
  have hopt' : IsLocalMax (fun t => TIO.Monopoly.multiProfit (fun j p => d p j)
      (fun x => ∑ j, κ j * x j) (Function.update q i t)) (q i) := by
    refine hopt.congr (Filter.Eventually.of_forall fun t => ?_)
    unfold TIO.Monopoly.multiProfit
    simp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := TIO.Monopoly.eq_1_6_separable (Cs := fun j x => κ j * x) (MC := κ) hopt' hd
    (fun j => by simpa using (hasDerivAt_id (d q j)).const_mul (κ j))
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  linarith

/-- Feenstra, (8.7), p. 266: with symmetric demand derivatives `∂dⱼ/∂qᵢ = ∂dᵢ/∂qⱼ` (CES), the
first-order condition (8.6) divided by `dᵢ` reads `1 + ∑ⱼ (1 − κⱼ/qⱼ)·∂ln dᵢ/∂ln qⱼ = 0`. Here
`dd i j = ∂dᵢ/∂qⱼ` and the elasticity is `dd i j · qⱼ/dᵢ`; `κⱼ/qⱼ = gⱼ/pⱼ`
(`quality_costPriceRatio`). -/
theorem equation_8_7 {dv κ q : ι → ℝ} {dd : ι → ι → ℝ} {i : ι}
    (hfoc : dv i + ∑ j, (q j - κ j) * dd j i = 0) (hsym : ∀ j, dd j i = dd i j)
    (hq : ∀ j, q j ≠ 0) (hdi : dv i ≠ 0) :
    1 + ∑ j, (1 - κ j / q j) * (dd i j * q j / dv i) = 0 := by
  have e : ∑ j, (1 - κ j / q j) * (dd i j * q j / dv i) =
      (∑ j, (q j - κ j) * dd j i) / dv i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j]; field_simp [hq j]
  rw [e, show ∑ j, (q j - κ j) * dd j i = -dv i by linarith]
  field_simp; ring

/-- Feenstra, p. 266: the cost–price ratio is the same in nominal and quality-adjusted terms,
`(gⱼ/f)/(pⱼ/f) = gⱼ/pⱼ`. -/
theorem quality_costPriceRatio {g p fz : ℝ} (hf : fz ≠ 0) : (g / fz) / (p / fz) = g / p := by
  rcases eq_or_ne p 0 with hp | hp
  · simp [hp]
  · field_simp

/-- Feenstra, p. 266: the bracket in (8.7) with a markup `μ = p/g` is the Lerner index,
`(μ − 1)/μ = (p − g)/p`. -/
theorem quality_lerner {p g : ℝ} (hg : g ≠ 0) (hp : p ≠ 0) :
    (p / g - 1) / (p / g) = (p - g) / p := by
  field_simp

/-- Feenstra, (8.8), p. 266: if the price–cost ratio is a common `μ` (`κⱼ/qⱼ = 1/μ` for all
`j`), then (8.7) gives `(μ − 1)/μ = 1/(−∑ⱼ ∂ln dᵢ/∂ln qⱼ)`. Here `e j = ∂ln dᵢ/∂ln qⱼ`. -/
theorem equation_8_8 {κ q e : ι → ℝ} {μ : ℝ} (hμ : μ ≠ 0) (hcommon : ∀ j, κ j / q j = 1 / μ)
    (h87 : 1 + ∑ j, (1 - κ j / q j) * e j = 0) :
    (μ - 1) / μ = 1 / (-∑ j, e j) := by
  simp only [hcommon] at h87
  rw [← Finset.mul_sum] at h87
  have hs : ∑ j, e j ≠ 0 := by
    intro h; rw [h] at h87; simp at h87
  rw [eq_div_iff (neg_ne_zero.2 hs)]
  have : (1 - 1 / μ) = (μ - 1) / μ := by field_simp
  rw [this] at h87
  linarith

end Feenstra.QuotasSubsidies
