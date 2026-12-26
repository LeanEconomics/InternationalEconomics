import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin
import TIOProductDifferentiation.DixitStiglitz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Basic
import RealExchangeRate.CESIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanEconomics.FixedPoint.Brouwer
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Krugman (1979) monopolistic competition model

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 138–141, equations (5.1)–(5.9).

Consumers have additively separable "love of variety" utility `U = Σᵢ v(cᵢ)` (5.1). Firms use
labour `α + β y` (5.5). We prove:

* (5.2) the first-order condition `v'(cᵢ) = λ pᵢ` at an interior optimum (`equation_5_2`);
* (5.3)–(5.4) with the marginal utility of income `λ` held fixed (the book's large-`N`
  approximation, an explicit hypothesis here), `dcᵢ/dpᵢ = λ/v'' < 0` and the demand elasticity
  `η = −v'/(c v'') > 0` (`equation_5_3`, `equation_5_4`);
* the curvature criterion for `dη/dc < 0`: it holds iff `v'''` is below the value a
  constant-elasticity curve with the same level and slope would have, i.e. demand is "less convex"
  than constant elasticity (`krugmanElasticity_hasDerivAt`, `krugmanElasticity_deriv_neg_iff`);
  linear demand satisfies it (`krugman_linearDemand_elasticity_strictAnti`);
* (5.6) MR = MC and (5.7) P = AC in the forms `p/w = βη/(η−1)` and `p/w = α/(Lc) + β`
  (`equation_5_6`, `equation_5_7`); PP is increasing and ZZ decreasing
  (`krugmanPP_strictMonoOn`, `krugmanZZ_strictAntiOn`), so there is at most one equilibrium
  (`krugman_equilibrium_unique`), and one exists under an explicit sign change
  (`krugman_equilibrium_exists`);
* (5.8)–(5.9) full employment and `N = 1/(α/L + βc)` (`equation_5_8`, `equation_5_9`);
* trade as a rise in `L` (p. 141): consumption per variety and `p/w` fall, firm output rises,
  varieties produced in each country fall and world variety rises (`krugman_trade_effects`,
  `krugman_trade_doubling`), with a concrete linear-demand instance
  (`krugman_linear_example`, `krugman_linear_example_trade`).
-/

namespace Feenstra.GravityIncreasingReturns

open Set

/-- Feenstra, (5.1), p. 138: the utility `U = Σᵢ v(cᵢ)` over `N` varieties. -/
def krugmanUtility {N : ℕ} (v : ℝ → ℝ) (c : Fin N → ℝ) : ℝ := ∑ i, v (c i)

/-- The Lagrangian of the consumer's problem, (5.1) with the budget `w = Σᵢ pᵢcᵢ` (p. 138). -/
def krugmanLagrangian {N : ℕ} (v : ℝ → ℝ) (lam w : ℝ) (p c : Fin N → ℝ) : ℝ :=
  krugmanUtility v c - lam * (∑ i, p i * c i - w)

/-- Feenstra, (5.2), p. 138: if the Lagrangian has a local maximum in `cᵢ` (an interior
optimum, other consumptions held fixed) and `v` has derivative `v'(cᵢ)` there, then
`v'(cᵢ) = λ pᵢ`. -/
theorem equation_5_2 {N : ℕ} {v : ℝ → ℝ} {lam w dv : ℝ} {p c : Fin N → ℝ} (i : Fin N)
    (hv : HasDerivAt v dv (c i))
    (hmax : IsLocalMax (fun x => krugmanLagrangian v lam w p (Function.update c i x)) (c i)) :
    dv = lam * p i := by
  have hfun : (fun x => krugmanLagrangian v lam w p (Function.update c i x)) =
      fun x => (v x - lam * p i * x) +
        (∑ j ∈ Finset.univ.erase i, v (c j) -
          lam * (∑ j ∈ Finset.univ.erase i, p j * c j - w)) := by
    funext x
    simp only [krugmanLagrangian, krugmanUtility]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : ∑ j ∈ Finset.univ.erase i, v (Function.update c i x j) =
        ∑ j ∈ Finset.univ.erase i, v (c j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 : ∑ j ∈ Finset.univ.erase i, p j * Function.update c i x j =
        ∑ j ∈ Finset.univ.erase i, p j * c j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, Function.update_self]
    ring
  have hd : HasDerivAt (fun x => krugmanLagrangian v lam w p (Function.update c i x))
      (dv - lam * p i) (c i) := by
    rw [hfun]
    have := (hv.sub ((hasDerivAt_id (c i)).const_mul (lam * p i))).add_const
      (∑ j ∈ Finset.univ.erase i, v (c j) - lam * (∑ j ∈ Finset.univ.erase i, p j * c j - w))
    simpa using this
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra, (5.3), p. 138: with `λ` held fixed (the large-`N` approximation: one price has a
negligible effect on the marginal utility of income), demand `c(p)` satisfies `v'(c(p)) = λ p`;
differentiating, `v'' dc = λ dp`, so `dc/dp = λ/v''`, which is negative when `λ > 0 > v''`. -/
theorem equation_5_3 {v' c : ℝ → ℝ} {lam p v2 dc : ℝ} (hfoc : ∀ q, v' (c q) = lam * q)
    (hv' : HasDerivAt v' v2 (c p)) (hc : HasDerivAt c dc p) (hv2 : v2 < 0) (hlam : 0 < lam) :
    dc = lam / v2 ∧ dc < 0 := by
  have h1 : HasDerivAt (v' ∘ c) (v2 * dc) p := hv'.comp p hc
  have hfun : v' ∘ c = fun q => lam * q := funext fun q => hfoc q
  rw [hfun] at h1
  have h2 : HasDerivAt (fun q => lam * q) lam p := by
    simpa using (hasDerivAt_id p).const_mul lam
  have heq : v2 * dc = lam := h1.unique h2
  have hd : dc = lam / v2 := by rw [eq_div_iff hv2.ne]; linarith
  refine ⟨hd, ?_⟩
  rw [hd]
  exact div_neg_of_pos_of_neg hlam hv2

/-- The demand elasticity of (5.4) as a function of consumption: `η(c) = −v'(c)/(c v''(c))`. -/
noncomputable def krugmanElasticity (v' v'' : ℝ → ℝ) (c : ℝ) : ℝ := -v' c / (c * v'' c)

/-- Feenstra, (5.4), p. 138: under (5.2)–(5.3), the elasticity `−(dc/dp)(p/c)` equals
`−v'/(c v'')`, and it is positive when `v' > 0 > v''` and `c > 0`. -/
theorem equation_5_4 {v' c : ℝ → ℝ} {v'' : ℝ → ℝ} {lam p dc : ℝ} (hfoc : ∀ q, v' (c q) = lam * q)
    (hv' : HasDerivAt v' (v'' (c p)) (c p)) (hc : HasDerivAt c dc p) (hv2 : v'' (c p) < 0)
    (hlam : 0 < lam) (hcp : 0 < c p) (hv1 : 0 < v' (c p)) :
    -(dc * p / c p) = krugmanElasticity v' v'' (c p) ∧ 0 < krugmanElasticity v' v'' (c p) := by
  obtain ⟨hd, -⟩ := equation_5_3 hfoc hv' hc hv2 hlam
  have hf := hfoc p
  refine ⟨?_, ?_⟩
  · rw [krugmanElasticity, hd, hf]
    field_simp
  · rw [krugmanElasticity]
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hcp hv2)

/-- The value of `v'''` at `c` that a constant-elasticity demand curve with the same `v'` and
`v''` at `c` has (p. 139): `v''(c v'' − v')/(c v')`. -/
noncomputable def krugmanCurvatureThreshold (c v1 v2 : ℝ) : ℝ := v2 * (c * v2 - v1) / (c * v1)

/-- The derivative of the elasticity `η(c) = −v'/(c v'')` (p. 139): if `v'` has derivative
`v''(c)` and `v''` has derivative `v₃` at `c`, then
`η'(c) = −(v''·c v'' − v'(v'' + c v₃))/(c v'')²`. -/
theorem krugmanElasticity_hasDerivAt {v' v'' : ℝ → ℝ} {c v3 : ℝ}
    (h1 : HasDerivAt v' (v'' c) c) (h2 : HasDerivAt v'' v3 c) (hg : c * v'' c ≠ 0) :
    HasDerivAt (krugmanElasticity v' v'')
      (-((v'' c * (c * v'' c) - v' c * (v'' c + c * v3)) / (c * v'' c) ^ 2)) c := by
  have hg' : HasDerivAt (fun x => x * v'' x) (1 * v'' c + c * v3) c :=
    (hasDerivAt_id c).mul h2
  have := (h1.div hg' hg).neg
  convert this using 1
  · funext x; simp [krugmanElasticity, neg_div]
  · ring

/-- The "less convex than constant elasticity" criterion (p. 139): with `c > 0`, `v'(c) > 0` and
`v''(c) < 0`, the derivative of `η` at `c` is negative iff `v'''(c)` is below
`krugmanCurvatureThreshold`, the value it takes for a constant-elasticity curve through the same
point with the same slope. -/
theorem krugmanElasticity_deriv_neg_iff {c v1 v2 v3 : ℝ} (hc : 0 < c) (hv1 : 0 < v1)
    (hv2 : v2 < 0) :
    -((v2 * (c * v2) - v1 * (v2 + c * v3)) / (c * v2) ^ 2) < 0 ↔
      v3 < krugmanCurvatureThreshold c v1 v2 := by
  have hsq : 0 < (c * v2) ^ 2 := by have := mul_neg_of_pos_of_neg hc hv2; nlinarith
  have hcv1 : 0 < c * v1 := mul_pos hc hv1
  rw [neg_lt_zero, div_pos_iff_of_pos_right hsq, krugmanCurvatureThreshold,
    lt_div_iff₀ hcv1]
  constructor <;> intro h <;> nlinarith

/-- A constant-elasticity inverse demand `v'(c) = k c^{−e}`, written through its first three
derivatives at `c`, sits exactly at the threshold (p. 139): with `v' = k c^{-e}`,
`v'' = −e k c^{−e−1}`, `v''' = e(e+1) k c^{−e−2}`, the threshold equals `v'''`. Here the powers
are given as `m`, `m/c`, `m/c²` with `m = k c^{−e}`. -/
theorem krugman_constElasticity_at_threshold {c m e : ℝ} (hc : 0 < c) (hm : 0 < m) :
    krugmanCurvatureThreshold c m (-e * m / c) = e * (e + 1) * m / c ^ 2 := by
  rw [krugmanCurvatureThreshold]
  field_simp
  ring

/-- Feenstra, p. 139 ("the reader should verify"): linear demand, `v'(c) = a − b c` (`a, b > 0`),
has elasticity `η(c) = (a − bc)/(bc)` strictly decreasing in `c > 0`. -/
theorem krugman_linearDemand_elasticity_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (krugmanElasticity (fun x => a - b * x) (fun _ => -b)) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  simp only [krugmanElasticity]
  have e1 : -(a - b * x) / (x * -b) = a / (b * x) - 1 := by field_simp
  have e2 : -(a - b * y) / (y * -b) = a / (b * y) - 1 := by field_simp
  rw [e1, e2]
  have : a / (b * y) < a / (b * x) :=
    div_lt_div_of_pos_left ha (mul_pos hb hx) (mul_lt_mul_of_pos_left hxy hb)
  linarith

/-- Linear demand meets the curvature criterion (p. 139): with `v''' = 0`, `c > 0` and
`v' = a − bc > 0`, the threshold is positive, so `η' < 0`. -/
theorem krugman_linearDemand_below_threshold {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hv1 : 0 < a - b * c) : 0 < krugmanCurvatureThreshold c (a - b * c) (-b) := by
  rw [krugmanCurvatureThreshold]
  have ha : 0 < a := by nlinarith [mul_pos hb hc]
  have he : -b * (c * -b - (a - b * c)) = a * b := by ring
  rw [he]
  exact div_pos (mul_pos ha hb) (mul_pos hc hv1)

/-- The PP curve (5.6): `p/w = βη(c)/(η(c) − 1)`. -/
noncomputable def krugmanPP (β : ℝ) (η : ℝ → ℝ) (c : ℝ) : ℝ := β * η c / (η c - 1)

/-- The ZZ curve (5.7): `p/w = α/(Lc) + β`. -/
noncomputable def krugmanZZ (α β L c : ℝ) : ℝ := α / (L * c) + β

/-- Feenstra, (5.6), p. 139: MR = MC, `p(1 − 1/η) = wβ`, is equivalent to `p/w = βη/(η − 1)`
(for `η > 1`, `w > 0`). -/
theorem equation_5_6 {p w β η : ℝ} (hη : 1 < η) (hw : 0 < w) :
    p * (1 - 1 / η) = w * β ↔ p / w = β * η / (η - 1) := by
  have h1 : η - 1 ≠ 0 := by linarith
  have h0 : η ≠ 0 := by linarith
  rw [div_eq_div_iff hw.ne' h1]
  constructor <;> intro h
  · field_simp at h; linarith
  · field_simp; linarith

/-- Feenstra, (5.7), p. 140: P = AC with supply equal to demand `y = Lc`, `p = wα/(Lc) + wβ`,
is equivalent to `p/w = α/(Lc) + β` (for `w > 0`). -/
theorem equation_5_7 {p w α β L c : ℝ} (hw : 0 < w) :
    p = w * α / (L * c) + w * β ↔ p / w = krugmanZZ α β L c := by
  rw [krugmanZZ, div_eq_iff hw.ne']
  constructor <;> intro h <;> rw [h] <;> ring

/-- Feenstra, p. 140: if `η` is strictly decreasing and above `1` on `S` (and `β > 0`), the PP
curve `βη/(η − 1)` is strictly increasing on `S`. -/
theorem krugmanPP_strictMonoOn {β : ℝ} {η : ℝ → ℝ} {S : Set ℝ} (hβ : 0 < β)
    (hanti : StrictAntiOn η S) (h1 : ∀ c ∈ S, 1 < η c) : StrictMonoOn (krugmanPP β η) S := by
  intro x hx y hy hxy
  have hl := hanti hx hy hxy
  have hx1 := h1 x hx
  have hy1 := h1 y hy
  simp only [krugmanPP]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Feenstra, p. 140: the ZZ curve `α/(Lc) + β` is strictly decreasing in `c > 0` (`α, L > 0`). -/
theorem krugmanZZ_strictAntiOn {α β L : ℝ} (hα : 0 < α) (hL : 0 < L) :
    StrictAntiOn (krugmanZZ α β L) (Ioi 0) := by
  intro x hx y _ hxy
  simp only [krugmanZZ, mem_Ioi] at *
  have := div_lt_div_of_pos_left hα (mul_pos hL hx) (mul_lt_mul_of_pos_left hxy hL)
  linarith

/-- Feenstra, p. 141: a larger `L` shifts the ZZ curve down at every `c > 0`. -/
theorem krugmanZZ_shift_down {α β L L' c : ℝ} (hα : 0 < α) (hL : 0 < L) (hLL : L < L')
    (hc : 0 < c) : krugmanZZ α β L' c < krugmanZZ α β L c := by
  simp only [krugmanZZ]
  have := div_lt_div_of_pos_left hα (mul_pos hL hc) (mul_lt_mul_of_pos_right hLL hc)
  linarith

/-- Feenstra, p. 140, Figure 5.2: an increasing PP and decreasing ZZ cross at most once on
`S ⊆ (0, ∞)`. -/
theorem krugman_equilibrium_unique {α β L : ℝ} {η : ℝ → ℝ} {S : Set ℝ} (hα : 0 < α)
    (hL : 0 < L) (hβ : 0 < β) (hanti : StrictAntiOn η S) (h1 : ∀ c ∈ S, 1 < η c)
    (hS : S ⊆ Ioi 0) {c₀ c₁ : ℝ} (h₀ : c₀ ∈ S) (h₁ : c₁ ∈ S)
    (he₀ : krugmanPP β η c₀ = krugmanZZ α β L c₀) (he₁ : krugmanPP β η c₁ = krugmanZZ α β L c₁) :
    c₀ = c₁ := by
  have hPP := krugmanPP_strictMonoOn hβ hanti h1
  have hZZ := krugmanZZ_strictAntiOn (β := β) hα hL
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have a1 := hPP h₀ h₁ h
    have a2 := hZZ (hS h₀) (hS h₁) h
    linarith
  · have a1 := hPP h₁ h₀ h
    have a2 := hZZ (hS h₁) (hS h₀) h
    linarith

/-- Feenstra, p. 140: an equilibrium `c` (PP = ZZ) exists in `[a, b]` when PP and ZZ are
continuous there, PP lies below ZZ at `a` and above it at `b` (intermediate value theorem). -/
theorem krugman_equilibrium_exists {α β L a b : ℝ} {η : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun c => krugmanZZ α β L c - krugmanPP β η c) (Icc a b))
    (ha : krugmanPP β η a ≤ krugmanZZ α β L a) (hb : krugmanZZ α β L b ≤ krugmanPP β η b) :
    ∃ c ∈ Icc a b, krugmanPP β η c = krugmanZZ α β L c := by
  have h0 : (0 : ℝ) ∈ Icc (krugmanZZ α β L b - krugmanPP β η b)
      (krugmanZZ α β L a - krugmanPP β η a) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab hcont h0
  exact ⟨c, hc, by simp only at hc0; linarith⟩

/-- Feenstra, (5.8), p. 140: in a symmetric equilibrium, labour used by the `N` firms is
`Σᵢ (α + βyᵢ) = N(α + βLc)` when each `yᵢ = Lc`. -/
theorem equation_5_8 (N : ℕ) (α β L c : ℝ) :
    ∑ _i : Fin N, (α + β * (L * c)) = N * (α + β * (L * c)) := by
  simp; ring

/-- Feenstra, (5.9), p. 140: full employment `L = N(α + βLc)` holds iff `N = 1/(α/L + βc)`
(`L > 0`, `α + βLc > 0`). -/
theorem equation_5_9 {N α β L c : ℝ} (hL : 0 < L) (hpos : 0 < α + β * (L * c)) :
    L = N * (α + β * (L * c)) ↔ N = 1 / (α / L + β * c) := by
  have h2 : α / L + β * c = (α + β * (L * c)) / L := by field_simp
  rw [h2, one_div_div, eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 141: the effects of trade, modelled as a rise in the labour force from `L` to
`L'` (opening trade with identical countries is equivalent to a larger `L`). Let `c₀` solve
PP = ZZ at `L` and `c₁` at `L'`. Then consumption per variety falls (`c₁ < c₀`), `p/w` falls
(the real wage `w/p` rises), firm output `y = Lc` rises, the varieties produced in a country of
any size `Lₕ`, `Lₕ/(α + βy)`, fall, and the total variety `1/(α/L + βc)` rises. -/
theorem krugman_trade_effects {α β L L' : ℝ} {η : ℝ → ℝ} {S : Set ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (hLL : L < L') (hanti : StrictAntiOn η S) (h1 : ∀ c ∈ S, 1 < η c)
    (hS : S ⊆ Ioi 0) {c₀ c₁ : ℝ} (h₀ : c₀ ∈ S) (h₁ : c₁ ∈ S)
    (he₀ : krugmanPP β η c₀ = krugmanZZ α β L c₀)
    (he₁ : krugmanPP β η c₁ = krugmanZZ α β L' c₁) :
    c₁ < c₀ ∧ krugmanPP β η c₁ < krugmanPP β η c₀ ∧ L * c₀ < L' * c₁ ∧
      (∀ Lₕ : ℝ, 0 < Lₕ → Lₕ / (α + β * (L' * c₁)) < Lₕ / (α + β * (L * c₀))) ∧
      1 / (α / L + β * c₀) < 1 / (α / L' + β * c₁) := by
  have hPP := krugmanPP_strictMonoOn hβ hanti h1
  have hZZ := krugmanZZ_strictAntiOn (β := β) hα hL
  have hc₀ : 0 < c₀ := hS h₀
  have hc₁ : 0 < c₁ := hS h₁
  have hL' : 0 < L' := by linarith
  have hlt : c₁ < c₀ := by
    by_contra hge'
    have hge := not_lt.mp hge'
    have a1 := hPP.monotoneOn h₀ h₁ hge
    have a2 := hZZ.antitoneOn (hS h₀) (hS h₁) hge
    have a3 := krugmanZZ_shift_down (β := β) hα hL hLL hc₁
    linarith
  have hp : krugmanPP β η c₁ < krugmanPP β η c₀ := hPP h₁ h₀ hlt
  have hy : L * c₀ < L' * c₁ := by
    rw [he₀, he₁] at hp
    simp only [krugmanZZ] at hp
    have hq : α / (L' * c₁) < α / (L * c₀) := by linarith
    rwa [div_lt_div_iff_of_pos_left hα (mul_pos hL' hc₁) (mul_pos hL hc₀)] at hq
  refine ⟨hlt, hp, hy, fun Lₕ hLₕ => ?_, ?_⟩
  · apply div_lt_div_of_pos_left hLₕ (by positivity)
    nlinarith
  · apply one_div_lt_one_div_of_lt (by positivity)
    have : α / L' < α / L := div_lt_div_of_pos_left hα hL hLL
    nlinarith

/-- Feenstra, p. 141: two identical countries of size `L` opening trade is the integrated
economy `2L`. Each country then produces `L/(α + βy₁)` varieties, fewer than its autarky
`L/(α + βy₀)`; world variety `2L/(α + βy₁)` is twice that and exceeds autarky variety in
either country. -/
theorem krugman_trade_doubling {α β L : ℝ} {η : ℝ → ℝ} {S : Set ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (hanti : StrictAntiOn η S) (h1 : ∀ c ∈ S, 1 < η c)
    (hS : S ⊆ Ioi 0) {c₀ c₁ : ℝ} (h₀ : c₀ ∈ S) (h₁ : c₁ ∈ S)
    (he₀ : krugmanPP β η c₀ = krugmanZZ α β L c₀)
    (he₁ : krugmanPP β η c₁ = krugmanZZ α β (2 * L) c₁) :
    L / (α + β * (2 * L * c₁)) < L / (α + β * (L * c₀)) ∧
      2 * L / (α + β * (2 * L * c₁)) = 2 * (L / (α + β * (2 * L * c₁))) ∧
      L / (α + β * (L * c₀)) < 2 * L / (α + β * (2 * L * c₁)) := by
  obtain ⟨-, -, -, hN, hW⟩ :=
    krugman_trade_effects hα hβ hL (by linarith : L < 2 * L) hanti h1 hS h₀ h₁ he₀ he₁
  have hc₀ : 0 < c₀ := hS h₀
  have hc₁ : 0 < c₁ := hS h₁
  refine ⟨hN L hL, by ring, ?_⟩
  have e0 : L / (α + β * (L * c₀)) = 1 / (α / L + β * c₀) := by field_simp
  have e1 : 2 * L / (α + β * (2 * L * c₁)) = 1 / (α / (2 * L) + β * c₁) := by field_simp
  rw [e0, e1]
  exact hW

/-- A concrete instance of the Krugman model (non-vacuity of `krugman_trade_effects`): linear
demand `v'(c) = 1 − c`, `α = β = 1`. On `S = (0, 2/5)` the elasticity `(1 − c)/c` is strictly
decreasing and above `1`; the equilibria are `c = 1/3` at `L = 3` and `c = 1/5` at `L = 15`,
with `p/w = 2` and `p/w = 4/3`. -/
theorem krugman_linear_example :
    StrictAntiOn (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) (Ioo 0 (2 / 5)) ∧
      (∀ c ∈ Ioo (0 : ℝ) (2 / 5), 1 < krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1) c) ∧
      krugmanPP 1 (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) (1 / 3) =
        krugmanZZ 1 1 3 (1 / 3) ∧
      krugmanPP 1 (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) (1 / 5) =
        krugmanZZ 1 1 15 (1 / 5) ∧
      krugmanZZ 1 1 3 (1 / 3) = 2 ∧ krugmanZZ 1 1 15 (1 / 5) = 4 / 3 := by
  refine ⟨(krugman_linearDemand_elasticity_strictAnti one_pos one_pos).mono
    fun x hx => hx.1, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hc
    simp only [krugmanElasticity]
    rw [lt_div_iff_of_neg (by linarith)]
    linarith
  · simp only [krugmanPP, krugmanZZ, krugmanElasticity]; norm_num
  · simp only [krugmanPP, krugmanZZ, krugmanElasticity]; norm_num
  · simp only [krugmanZZ]; norm_num
  · simp only [krugmanZZ]; norm_num

/-- `krugman_trade_effects` applied to the linear-demand instance: going from `L = 3` to
`L = 15` lowers consumption per variety (`1/5 < 1/3`) and `p/w`, raises firm output
(`1 < 3`) and lowers the varieties a country of size `3` produces. -/
theorem krugman_linear_example_trade :
    (1 / 5 : ℝ) < 1 / 3 ∧
      krugmanPP 1 (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) (1 / 5) <
        krugmanPP 1 (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) (1 / 3) ∧
      (3 : ℝ) * (1 / 3) < 15 * (1 / 5) ∧
      (3 : ℝ) / (1 + 1 * (15 * (1 / 5))) < 3 / (1 + 1 * (3 * (1 / 3))) := by
  obtain ⟨hanti, h1, he₀, he₁, -, -⟩ := krugman_linear_example
  obtain ⟨a, b, c, d, -⟩ := krugman_trade_effects one_pos one_pos (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) < 15) hanti h1 (fun x hx => hx.1)
    (by norm_num : (1 / 3 : ℝ) ∈ Ioo 0 (2 / 5)) (by norm_num : (1 / 5 : ℝ) ∈ Ioo 0 (2 / 5))
    he₀ he₁
  exact ⟨a, b, c, d 3 (by norm_num)⟩

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Monopolistic competition with CES utility

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 143–144, equations (5.10)–(5.12).

With `v(c) = c^ρ`, `ρ = (σ − 1)/σ`, `σ > 1` (5.10):

* the elasticity `η = −v'/(c v'')` of (5.4) equals `σ` at every `c > 0`
  (`equation_5_10_elasticity`), so the PP curve is flat at `βσ/(σ − 1)`
  (`equation_5_10_markup_PP`);
* the profit-maximising price for demand `k p^{−σ}` and marginal cost `βw` is the unique
  `p = σβw/(σ − 1)` (`equation_5_10_markup`, from Tirole's `eq_7_19`);
* (5.11) profit is `w(βy/(σ − 1) − α)` (`equation_5_11`), and (5.12) zero profit holds iff
  `y = (σ − 1)α/β` (`equation_5_12`, from Tirole's `eq_7_20`);
* there is no scale and no selection effect: firm output and the number of varieties produced in
  each country, `N = L/(α + βy) = L/(σα)`, do not depend on the size of the trading world, while
  the varieties consumed rise with trade (`ces_no_scale_no_selection`);
* the CES utility is homothetic (`ces_homothetic`), but the claim on p. 144 that no other `v`
  gives homothetic preferences is false: `v = log` does (`ces_log_homothetic`), and `log` is not of
  the form `a c^ρ + b` (`ces_homotheticOnly_printed_false`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Set TIO.ProductDifferentiation TIO.Monopoly

/-- Feenstra, (5.10), p. 143: for `v(c) = c^ρ`, `v'(c) = ρ c^{ρ−1}` and `v''(c) = ρ(ρ−1)c^{ρ−2}`
at `c > 0`. -/
theorem equation_5_10_derivs {ρ c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ => x ^ ρ) (ρ * c ^ (ρ - 1)) c ∧
      HasDerivAt (fun x : ℝ => ρ * x ^ (ρ - 1)) (ρ * (ρ - 1) * c ^ (ρ - 2)) c := by
  refine ⟨hasDerivAt_rpow_const (Or.inl hc.ne'), ?_⟩
  have h := (hasDerivAt_rpow_const (p := ρ - 1) (Or.inl hc.ne')).const_mul ρ
  have e : ρ - 1 - 1 = ρ - 2 := by ring
  rw [e] at h
  convert h using 1
  ring

/-- Feenstra, (5.10), p. 143: with `v(c) = c^ρ`, `ρ = (σ − 1)/σ`, `σ > 1`, the elasticity of
demand (5.4), `−v'/(c v'')`, equals `σ` at every `c > 0`. -/
theorem equation_5_10_elasticity {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) :
    krugmanElasticity (fun x => (σ - 1) / σ * x ^ ((σ - 1) / σ - 1))
      (fun x => (σ - 1) / σ * ((σ - 1) / σ - 1) * x ^ ((σ - 1) / σ - 2)) c = σ := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hpow : c * c ^ ((σ - 1) / σ - 2) = c ^ ((σ - 1) / σ - 1) := by
    have : (σ - 1) / σ - 1 = ((σ - 1) / σ - 2) + 1 := by ring
    rw [this, rpow_add_one hc.ne', mul_comm]
  have hne : c ^ ((σ - 1) / σ - 1) ≠ 0 := (rpow_pos_of_pos hc _).ne'
  simp only [krugmanElasticity]
  have e : c * ((σ - 1) / σ * ((σ - 1) / σ - 1) * c ^ ((σ - 1) / σ - 2)) =
      (σ - 1) / σ * ((σ - 1) / σ - 1) * c ^ ((σ - 1) / σ - 1) := by
    rw [← hpow]; ring
  rw [e]
  field_simp
  ring

/-- Feenstra, p. 143: with a constant elasticity `η ≡ σ` the PP curve (5.6) is flat at the fixed
markup `p/w = βσ/(σ − 1)`, i.e. `p/(βw) = σ/(σ − 1)`. -/
theorem equation_5_10_markup_PP (β σ c : ℝ) :
    krugmanPP β (fun _ => σ) c = β * σ / (σ - 1) := rfl

/-- Feenstra, p. 143: for the CES demand `k p^{−σ}` (`k > 0`, `σ > 1`) and constant marginal
cost `βw > 0`, the price `σβw/(σ − 1)` maximises profit and is the only maximiser; the markup over
marginal cost is `σ/(σ − 1)`. From Tirole's `eq_7_19` with `ρ = (σ − 1)/σ`. -/
theorem equation_5_10_markup {k β w σ : ℝ} (hk : 0 < k) (hβw : 0 < β * w) (hσ : 1 < σ) :
    IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => β * w * q) (σ * (β * w) / (σ - 1)) ∧
      ∀ pm, IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => β * w * q) pm →
        pm = σ * (β * w) / (σ - 1) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hρ0 : 0 < (σ - 1) / σ := div_pos (by linarith) (by linarith)
  have hρ1 : (σ - 1) / σ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have he : -(1 / (1 - (σ - 1) / σ)) = -σ := by field_simp; ring
  have hp : β * w / ((σ - 1) / σ) = σ * (β * w) / (σ - 1) := by field_simp
  have h := eq_7_19 hk hβw hρ0 hρ1
  rw [he, hp] at h
  exact h

/-- Feenstra, (5.11), p. 144: at the price `p = σβw/(σ − 1)`, profit
`py − w(α + βy)` equals `w(βy/(σ − 1) − α)`. -/
theorem equation_5_11 {σ β w α y : ℝ} (hσ : 1 < σ) :
    σ * (β * w) / (σ - 1) * y - w * (α + β * y) = w * (β * y / (σ - 1) - α) := by
  have hσ1 : σ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Feenstra, (5.12), p. 144: zero profit at the CES markup price holds iff firm output is
`y = (σ − 1)α/β` (`β, w > 0`, `σ > 1`). From Tirole's `eq_7_20`. -/
theorem equation_5_12 {σ β w α y : ℝ} (hσ : 1 < σ) (hβ : 0 < β) (hw : 0 < w) :
    σ * (β * w) / (σ - 1) * y - w * (α + β * y) = 0 ↔ y = (σ - 1) * α / β := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hρ0 : 0 < (σ - 1) / σ := div_pos (by linarith) (by linarith)
  have hρ1 : (σ - 1) / σ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := eq_7_20 (f := w * α) (q := y) (mul_pos hβ hw) hρ0 hρ1
  have e1 : σ * (β * w) / (σ - 1) * y - w * (α + β * y) = 0 ↔
      (β * w / ((σ - 1) / σ) - β * w) * y = w * α := by
    have : β * w / ((σ - 1) / σ) = σ * (β * w) / (σ - 1) := by field_simp
    rw [this]
    constructor <;> intro h' <;> linarith
  have e2 : (σ - 1) / σ * (w * α) / (β * w * (1 - (σ - 1) / σ)) = (σ - 1) * α / β := by
    field_simp
    ring
  rw [e1, h, e2]

/-- Feenstra, p. 144: no scale and no selection effect with CES. Firm output
`y = (σ − 1)α/β` does not involve the labour force, and a country with labour `Lₕ` produces
`N = Lₕ/(α + βy) = Lₕ/(σα)` varieties whatever the size of the trading world; the varieties
consumed in a world of countries with labour `Lₖ`, `Σₖ Lₖ/(σα)`, are at least those produced at
home, strictly more when another country has positive labour. -/
theorem ces_no_scale_no_selection {σ α β Lₕ : ℝ} (hσ : 1 < σ) (hα : 0 < α) (hβ : 0 < β)
    {ι : Type*} (s : Finset ι) (L : ι → ℝ) (h : ι) (hh : h ∈ s) (hL : ∀ i ∈ s, 0 ≤ L i)
    (hLh : L h = Lₕ) :
    Lₕ / (α + β * ((σ - 1) * α / β)) = Lₕ / (σ * α) ∧
      Lₕ / (σ * α) ≤ ∑ i ∈ s, L i / (σ * α) ∧
      (∀ j ∈ s, j ≠ h → 0 < L j → Lₕ / (σ * α) < ∑ i ∈ s, L i / (σ * α)) := by
  classical
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  refine ⟨?_, ?_, fun j hj hjh hLj => ?_⟩
  · congr 1; field_simp; ring
  · rw [← hLh]
    exact Finset.single_le_sum (f := fun i => L i / (σ * α))
      (fun i hi => div_nonneg (hL i hi) hσα.le) hh
  · rw [← hLh, ← Finset.add_sum_erase _ _ hh]
    have hpos : 0 < ∑ i ∈ s.erase h, L i / (σ * α) := by
      apply lt_of_lt_of_le (div_pos hLj hσα)
      exact Finset.single_le_sum (f := fun i => L i / (σ * α))
        (fun i hi => div_nonneg (hL i (Finset.mem_of_mem_erase hi)) hσα.le)
        (Finset.mem_erase.mpr ⟨hjh, hj⟩)
    linarith

/-- Homothetic preferences over positive bundles of `n` goods: the ranking of two bundles is
unchanged by scaling both by `t > 0` (p. 144). -/
def cesIsHomothetic {n : ℕ} (U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ t : ℝ, 0 < t →
    (U x ≤ U y ↔ U (t • x) ≤ U (t • y))

/-- Feenstra, p. 144: the CES utility `Σᵢ cᵢ^ρ` (5.10) is homothetic. -/
theorem ces_homothetic {n : ℕ} (ρ : ℝ) :
    cesIsHomothetic (fun x : Fin n → ℝ => ∑ i, x i ^ ρ) := by
  intro x y hx hy t ht
  have hsc : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) → ∑ i, (t • z) i ^ ρ = t ^ ρ * ∑ i, z i ^ ρ := by
    intro z hz
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_rpow ht.le (hz i).le
  simp only
  rw [hsc x hx, hsc y hy]
  exact (mul_le_mul_iff_right₀ (rpow_pos_of_pos ht ρ)).symm

/-- Feenstra, p. 144 (correction): the additively separable utility `Σᵢ log cᵢ`, with `log`
increasing and strictly concave, is homothetic. -/
theorem ces_log_homothetic {n : ℕ} :
    StrictMonoOn log (Ioi 0) ∧ StrictConcaveOn ℝ (Ioi 0) log ∧
      cesIsHomothetic (fun x : Fin n → ℝ => ∑ i, log (x i)) := by
  refine ⟨strictMonoOn_log, strictConcaveOn_log_Ioi, ?_⟩
  intro x y hx hy t ht
  have hsc : ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      ∑ i, log ((t • z) i) = n * log t + ∑ i, log (z i) := by
    intro z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => log_mul ht.ne' (hz i).ne', Finset.sum_add_distrib]
    simp
  simp only
  rw [hsc x hx, hsc y hy]
  constructor <;> intro h <;> linarith

/-- `log` is not of the form `a c^ρ + b` on `c > 0` (evaluate at `1`, `e`, `e²`). -/
theorem ces_log_not_power : ¬ ∃ a ρ b : ℝ, ∀ c : ℝ, 0 < c → log c = a * c ^ ρ + b := by
  rintro ⟨a, ρ, b, h⟩
  have h1 := h 1 one_pos
  have h2 := h (exp 1) (exp_pos 1)
  have h3 := h (exp 2) (exp_pos 2)
  rw [log_one, one_rpow] at h1
  rw [log_exp, exp_one_rpow] at h2
  rw [log_exp, rpow_def_of_pos (exp_pos 2), log_exp,
    show 2 * ρ = ρ + ρ by ring, exp_add] at h3
  set u := exp ρ
  have hb : b = -a := by linarith
  rw [hb] at h2 h3
  have hu : u = 1 := by nlinarith
  rw [hu] at h2
  linarith

/-- Feenstra, p. 144, printed claim false: "homotheticity will not hold for any other choice of
`v`" than the CES power. The claim, read as "every increasing strictly concave `v` for which
`Σᵢ v(cᵢ)` is homothetic has the form `a c^ρ + b`", fails for `v = log` (two goods). -/
theorem ces_homotheticOnly_printed_false :
    ¬ (∀ v : ℝ → ℝ, StrictMonoOn v (Ioi 0) → StrictConcaveOn ℝ (Ioi 0) v →
      cesIsHomothetic (fun x : Fin 2 → ℝ => ∑ i, v (x i)) →
        ∃ a ρ b : ℝ, ∀ c : ℝ, 0 < c → v c = a * c ^ ρ + b) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := ces_log_homothetic (n := 2)
  exact ces_log_not_power (h log h1 h2 h3)

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The frictionless gravity equation

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 144–146, equations
(5.13)–(5.16).

Countries `i, j : ι` (finitely many) are completely specialised: each product is indexed by its
producer `i` and a label `k : κ`, with output value `yᵢₖ` (prices are equal everywhere and
normalised to one). GDP is `Yⁱ = Σₖ yᵢₖ` and world GDP `Yʷ = Σᵢ Yⁱ`. We prove:

* (5.13) under identical homothetic demand (each country spends the same share `bᵢₖ` of its
  expenditure on product `(i, k)`), balanced trade (expenditure = GDP) and market clearing,
  exports of product `k` from `i` to `j` are `Xₖⁱʲ = sʲ yᵢₖ` with `sʲ = Yʲ/Yʷ`
  (`equation_5_13`); such demands exist (`gravity_demand_exists`);
* (5.14) `Xⁱʲ = sʲYⁱ = YⁱYʲ/Yʷ = sʲsⁱYʷ = Xʲⁱ` (`equation_5_14`);
* (5.15) `Xⁱʲ + Xʲⁱ = (2/Yʷ)YⁱYʲ` (`equation_5_15`) and (5.16) `= 2sⁱsʲYʷ` (`equation_5_16`);
* the expenditure shares sum to one (`gravity_shares_sum`).
-/

namespace Feenstra.GravityIncreasingReturns

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- GDP of country `i`, `Yⁱ = Σₖ yᵢₖ` (p. 145). -/
def gravityGDP (y : ι → κ → ℝ) (i : ι) : ℝ := ∑ k, y i k

/-- World GDP, `Yʷ = Σᵢ Yⁱ` (p. 145). -/
def gravityWorldGDP (y : ι → κ → ℝ) : ℝ := ∑ i, gravityGDP y i

/-- Country `j`'s share of world GDP, `sʲ = Yʲ/Yʷ` (p. 145). -/
noncomputable def gravityShare (y : ι → κ → ℝ) (j : ι) : ℝ := gravityGDP y j / gravityWorldGDP y

/-- Total exports from `i` to `j`, `Xⁱʲ = Σₖ sʲ yᵢₖ`, the sum of (5.13) over products. -/
noncomputable def gravityExports (y : ι → κ → ℝ) (i j : ι) : ℝ := ∑ k, gravityShare y j * y i k

/-- The shares `sʲ` sum to one when world GDP is nonzero (p. 145). -/
theorem gravity_shares_sum (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) :
    ∑ j, gravityShare y j = 1 := by
  simp only [gravityShare]
  rw [← Finset.sum_div]
  exact div_self hw

/-- Feenstra, (5.13), p. 145. Let `D i j k` be country `j`'s purchases of product `k` of country
`i`. Under identical homothetic demand at common prices (`D i j k = bᵢₖ Eʲ`, the same budget share
`bᵢₖ` in every country), balanced trade (`Eʲ = Yʲ`) and market clearing (`Σⱼ D i j k = yᵢₖ`),
with `Yʷ ≠ 0`, exports are `Xₖⁱʲ = D i j k = sʲ yᵢₖ`. -/
theorem equation_5_13 (y : ι → κ → ℝ) (D : ι → ι → κ → ℝ) (b : ι → κ → ℝ) (E : ι → ℝ)
    (hdem : ∀ i j k, D i j k = b i k * E j) (hbal : ∀ j, E j = gravityGDP y j)
    (hclear : ∀ i k, ∑ j, D i j k = y i k) (hw : gravityWorldGDP y ≠ 0) :
    ∀ i j k, D i j k = gravityShare y j * y i k := by
  intro i j k
  have hb : b i k = y i k / gravityWorldGDP y := by
    rw [eq_div_iff hw, ← hclear i k, gravityWorldGDP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hdem, hbal]
  rw [hdem, hbal, hb, gravityShare]
  ring

/-- Non-vacuity of (5.13): for any outputs with `Yʷ ≠ 0`, the demands `D i j k = (yᵢₖ/Yʷ)Yʲ`
are identical-homothetic, satisfy balanced trade and clear every market. -/
theorem gravity_demand_exists (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) :
    ∃ (D : ι → ι → κ → ℝ) (b : ι → κ → ℝ) (E : ι → ℝ),
      (∀ i j k, D i j k = b i k * E j) ∧ (∀ j, E j = gravityGDP y j) ∧
        ∀ i k, ∑ j, D i j k = y i k := by
  refine ⟨fun i j k => y i k / gravityWorldGDP y * gravityGDP y j,
    fun i k => y i k / gravityWorldGDP y, gravityGDP y, fun _ _ _ => rfl, fun _ => rfl,
    fun i k => ?_⟩
  rw [← Finset.mul_sum]
  change y i k / gravityWorldGDP y * gravityWorldGDP y = y i k
  field_simp

/-- Feenstra, (5.14), p. 145: `Xⁱʲ = sʲYⁱ = YⁱYʲ/Yʷ = sʲsⁱYʷ = Xʲⁱ` (`Yʷ ≠ 0`). -/
theorem equation_5_14 (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) (i j : ι) :
    gravityExports y i j = gravityShare y j * gravityGDP y i ∧
      gravityShare y j * gravityGDP y i = gravityGDP y j * gravityGDP y i / gravityWorldGDP y ∧
      gravityGDP y j * gravityGDP y i / gravityWorldGDP y =
        gravityShare y j * gravityShare y i * gravityWorldGDP y ∧
      gravityShare y j * gravityShare y i * gravityWorldGDP y = gravityExports y j i := by
  have hX : ∀ a b : ι, gravityExports y a b = gravityShare y b * gravityGDP y a := by
    intro a b
    rw [gravityExports, gravityGDP, Finset.mul_sum]
  refine ⟨hX i j, by rw [gravityShare]; ring, by simp only [gravityShare]; field_simp, ?_⟩
  rw [hX j i, gravityShare, gravityShare]
  field_simp

/-- Feenstra, (5.15), p. 145: bilateral trade `Xⁱʲ + Xʲⁱ = (2/Yʷ)YⁱYʲ`. -/
theorem equation_5_15 (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) (i j : ι) :
    gravityExports y i j + gravityExports y j i =
      2 / gravityWorldGDP y * (gravityGDP y i * gravityGDP y j) := by
  obtain ⟨h1, h2, -, -⟩ := equation_5_14 y hw i j
  obtain ⟨h1', h2', -, -⟩ := equation_5_14 y hw j i
  rw [h1, h2, h1', h2']
  ring

/-- Feenstra, (5.16), p. 146: `Xⁱʲ + Xʲⁱ = 2sⁱsʲYʷ`. -/
theorem equation_5_16 (y : ι → κ → ℝ) (hw : gravityWorldGDP y ≠ 0) (i j : ι) :
    gravityExports y i j + gravityExports y j i =
      2 * gravityShare y i * gravityShare y j * gravityWorldGDP y := by
  rw [equation_5_15 y hw, gravityShare, gravityShare]
  field_simp

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Helpman's theorem and the size dispersion index

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 146–147, equations (5.16)–(5.18).

Trade flows satisfy the frictionless gravity equation `Xⁱʲ = YⁱYʲ/Yʷ` (5.14). For a region
`A` (a finite set of countries) with GDP `Yᴬ = Σ_{i∈A} Yⁱ`, regional shares `sⁱᴬ = Yⁱ/Yᴬ` and
world share `sᴬ = Yᴬ/Yʷ`, we prove:

* the two-country derivation in the text: `(Xⁱʲ + Xʲⁱ)/Yᴬ = 2sⁱᴬsʲᴬsᴬ` and
  `2sⁱᴬsʲᴬ = 1 − (sⁱᴬ)² − (sʲᴬ)²` (`helpman_two_country`);
* **Helpman's theorem (5.17)** for any finite region (the text proves only two countries):
  the volume of trade within `A`, `Σ_{i≠j∈A} Xⁱʲ`, over `Yᴬ` equals `sᴬ(1 − Σ_{i∈A}(sⁱᴬ)²)`
  (`helpman_equation_5_17`), and its form for the economy of `Gravity.lean`
  (`helpman_equation_5_17_gravity`);
* the dispersion index `1 − Σᵢ sᵢ²` with shares summing to one over `n` countries equals
  `1 − 1/n − Σᵢ(sᵢ − 1/n)²`, so it is at most `1 − 1/n`, with equality iff all shares are `1/n`
  (`helpmanDispersion_le`, `helpmanDispersion_eq_max_iff`); for nonnegative shares it lies in
  `[0, 1 − sₖ²]` and tends to `0` as one share tends to `1` (`helpmanDispersion_bounds`,
  `helpmanDispersion_tendsto_zero`);
* (5.18) the log form for a pair of countries (`helpman_equation_5_18`).
-/

namespace Feenstra.GravityIncreasingReturns

open Finset Filter Topology

/-- Feenstra, (5.16)–(5.17), p. 146, the two-country case as derived in the text: with
`Xⁱʲ = Xʲⁱ = YⁱYʲ/Yʷ`, `Yᴬ = Yⁱ + Yʲ ≠ 0` and `Yʷ ≠ 0`,
`(Xⁱʲ + Xʲⁱ)/Yᴬ = 2sⁱᴬsʲᴬsᴬ = sᴬ(1 − (sⁱᴬ)² − (sʲᴬ)²)`. (The text's `sⁱᴬ = Yʲ/Yᴬ` is a misprint for
`Yⁱ/Yᴬ`.) -/
theorem helpman_two_country {Yi Yj Yw : ℝ} (hA : Yi + Yj ≠ 0) (hw : Yw ≠ 0) :
    (Yi * Yj / Yw + Yj * Yi / Yw) / (Yi + Yj) =
        2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) * ((Yi + Yj) / Yw) ∧
      Yi / (Yi + Yj) + Yj / (Yi + Yj) = 1 ∧
      2 * (Yi / (Yi + Yj)) * (Yj / (Yi + Yj)) =
        1 - (Yi / (Yi + Yj)) ^ 2 - (Yj / (Yi + Yj)) ^ 2 := by
  refine ⟨by field_simp; ring, by field_simp, by field_simp; ring⟩

/-- The off-diagonal sum `Σ_{i∈A} Σ_{j∈A, j≠i} YⁱYʲ = (Yᴬ)² − Σ_{i∈A} (Yⁱ)²`. -/
theorem helpman_offDiagonal_sum {ι : Type*} [DecidableEq ι] (A : Finset ι) (Y : ι → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A.erase i, Y i * Y j = (∑ i ∈ A, Y i) ^ 2 - ∑ i ∈ A, Y i ^ 2 := by
  have h : ∀ i ∈ A, ∑ j ∈ A.erase i, Y i * Y j = Y i * (∑ j ∈ A, Y j) - Y i ^ 2 := by
    intro i hi
    rw [← mul_sum, sum_erase_eq_sub hi]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, ← sum_mul]
  ring

/-- **Helpman's theorem** (Helpman 1987), Feenstra (5.17), p. 146, for an arbitrary finite
region `A`: if `Xⁱʲ = YⁱYʲ/Yʷ` for all countries (complete specialisation, identical homothetic
tastes and free trade, via (5.14)), then
`(Σ_{i∈A} Σ_{j∈A, j≠i} Xⁱʲ)/Yᴬ = sᴬ(1 − Σ_{i∈A}(sⁱᴬ)²)`, with `Yᴬ = Σ_{i∈A}Yⁱ ≠ 0`,
`sⁱᴬ = Yⁱ/Yᴬ`, `sᴬ = Yᴬ/Yʷ`, `Yʷ ≠ 0`. -/
theorem helpman_equation_5_17 {ι : Type*} [DecidableEq ι] (A : Finset ι) (Y : ι → ℝ)
    (X : ι → ι → ℝ) (Yw : ℝ) (hX : ∀ i j, X i j = Y i * Y j / Yw) (hw : Yw ≠ 0)
    (hA : ∑ i ∈ A, Y i ≠ 0) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, X i j) / ∑ i ∈ A, Y i =
      (∑ i ∈ A, Y i) / Yw * (1 - ∑ i ∈ A, (Y i / ∑ l ∈ A, Y l) ^ 2) := by
  have h1 : ∑ i ∈ A, ∑ j ∈ A.erase i, X i j = ((∑ i ∈ A, Y i) ^ 2 - ∑ i ∈ A, Y i ^ 2) / Yw := by
    rw [← helpman_offDiagonal_sum, sum_div]
    exact sum_congr rfl fun i _ => by rw [sum_div]; exact sum_congr rfl fun j _ => hX i j
  have h2 : ∑ i ∈ A, (Y i / ∑ l ∈ A, Y l) ^ 2 = (∑ i ∈ A, Y i ^ 2) / (∑ l ∈ A, Y l) ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => div_pow _ _ _
  rw [h1, h2]
  field_simp

/-- Helpman's theorem (5.17), p. 146, for the specialised economy of (5.13)–(5.14): the volume
of trade within `A` over `Yᴬ` is `sᴬ` times the dispersion index of the regional shares. -/
theorem helpman_equation_5_17_gravity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (y : ι → κ → ℝ) (A : Finset ι) (hw : gravityWorldGDP y ≠ 0)
    (hA : ∑ i ∈ A, gravityGDP y i ≠ 0) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, gravityExports y i j) / ∑ i ∈ A, gravityGDP y i =
      (∑ i ∈ A, gravityGDP y i) / gravityWorldGDP y *
        (1 - ∑ i ∈ A, (gravityGDP y i / ∑ l ∈ A, gravityGDP y l) ^ 2) := by
  refine helpman_equation_5_17 A (gravityGDP y) (gravityExports y) _ (fun i j => ?_) hw hA
  obtain ⟨h1, h2, -, -⟩ := equation_5_14 y hw i j
  rw [h1, h2, mul_comm (gravityGDP y j)]

/-- The size dispersion index `1 − Σᵢ sᵢ²` (p. 146). -/
def helpmanDispersion {ι : Type*} [Fintype ι] (s : ι → ℝ) : ℝ := 1 - ∑ i, s i ^ 2

/-- With shares summing to one over `n ≥ 1` countries,
`1 − Σᵢ sᵢ² = 1 − 1/n − Σᵢ(sᵢ − 1/n)²`. -/
theorem helpmanDispersion_eq {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ)
    (hs : ∑ i, s i = 1) :
    helpmanDispersion s =
      1 - 1 / Fintype.card ι - ∑ i, (s i - 1 / Fintype.card ι) ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e : ∑ i, (s i - 1 / Fintype.card ι) ^ 2 =
      ∑ i, s i ^ 2 - 2 / Fintype.card ι * ∑ i, s i +
        Fintype.card ι * (1 / Fintype.card ι) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    congr 1
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [helpmanDispersion, e, hs]
  field_simp
  ring

/-- Feenstra, p. 147: with `n` countries and shares summing to one, the dispersion index is at
most `1 − 1/n`. -/
theorem helpmanDispersion_le {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ)
    (hs : ∑ i, s i = 1) : helpmanDispersion s ≤ 1 - 1 / Fintype.card ι := by
  rw [helpmanDispersion_eq s hs]
  have : 0 ≤ ∑ i, (s i - 1 / Fintype.card ι) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Feenstra, p. 147: the maximum `1 − 1/n` is attained exactly when every share is `1/n`. -/
theorem helpmanDispersion_eq_max_iff {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ)
    (hs : ∑ i, s i = 1) :
    helpmanDispersion s = 1 - 1 / Fintype.card ι ↔ ∀ i, s i = 1 / Fintype.card ι := by
  rw [helpmanDispersion_eq s hs]
  constructor
  · intro h i
    have h0 : ∑ i, (s i - 1 / Fintype.card ι) ^ 2 = 0 := by linarith
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (s i - 1 / Fintype.card ι)).mp h0 i
      (mem_univ i)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    simp [h]

/-- Feenstra, p. 147: for nonnegative shares summing to one, `0 ≤ 1 − Σᵢ sᵢ² ≤ 1 − sₖ²` for
every country `k`. -/
theorem helpmanDispersion_bounds {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∑ i, s i = 1)
    (h0 : ∀ i, 0 ≤ s i) (k : ι) :
    0 ≤ helpmanDispersion s ∧ helpmanDispersion s ≤ 1 - s k ^ 2 := by
  have hle : ∀ i, s i ≤ 1 := fun i => by
    rw [← hs]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  refine ⟨?_, ?_⟩
  · rw [helpmanDispersion, sub_nonneg, ← hs]
    exact sum_le_sum fun i _ => by nlinarith [h0 i, hle i]
  · rw [helpmanDispersion]
    have := single_le_sum (f := fun i => s i ^ 2) (fun j _ => sq_nonneg (s j)) (mem_univ k)
    linarith

/-- Feenstra, p. 147: as one country's share tends to one (shares nonnegative, summing to one),
the dispersion index tends to zero. -/
theorem helpmanDispersion_tendsto_zero {ι α : Type*} [Fintype ι] {l : Filter α}
    (s : α → ι → ℝ) (hs : ∀ t, ∑ i, s t i = 1) (h0 : ∀ t i, 0 ≤ s t i) (k : ι)
    (hk : Tendsto (fun t => s t k) l (𝓝 1)) :
    Tendsto (fun t => helpmanDispersion (s t)) l (𝓝 0) := by
  have hup : Tendsto (fun t => 1 - s t k ^ 2) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hk.pow 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun t => (helpmanDispersion_bounds (s t) (hs t) (h0 t) k).1)
    (fun t => (helpmanDispersion_bounds (s t) (hs t) (h0 t) k).2)

/-- Feenstra, (5.18), p. 147: for a pair of countries with `Yⁱ, Yʲ, Yʷ > 0` and
`Xⁱʲ = Xʲⁱ = YⁱYʲ/Yʷ`,
`ln((Xⁱʲ + Xʲⁱ)/(Yⁱ + Yʲ)) = ln(sⁱ + sʲ) + ln(1 − (Yⁱ/(Yⁱ+Yʲ))² − (Yʲ/(Yⁱ+Yʲ))²)`. -/
theorem helpman_equation_5_18 {Yi Yj Yw : ℝ} (hi : 0 < Yi) (hj : 0 < Yj) (hw : 0 < Yw) :
    Real.log ((Yi * Yj / Yw + Yj * Yi / Yw) / (Yi + Yj)) =
      Real.log (Yi / Yw + Yj / Yw) +
        Real.log (1 - (Yi / (Yi + Yj)) ^ 2 - (Yj / (Yi + Yj)) ^ 2) := by
  have hA : 0 < Yi + Yj := by linarith
  obtain ⟨h1, -, h3⟩ := helpman_two_country hA.ne' hw.ne'
  have hpos : 0 < 1 - (Yi / (Yi + Yj)) ^ 2 - (Yj / (Yi + Yj)) ^ 2 := by
    rw [← h3]; positivity
  rw [← Real.log_mul (by positivity) hpos.ne', h1, ← h3]
  congr 1
  field_simp

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Border effects in the gravity model

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 151–153: the Canada–U.S.
numerical example (p. 151) and the CES gravity model with iceberg costs, (5.21)–(5.26).

* The 10:1 example as exact rational arithmetic (`border_example_canada`, `border_example_us`).
  The figures used (Canada sells 10% at home, the U.S. exports 10%) are exactly those of a U.S.
  economy **nine** times Canada's, not ten: with frictionless gravity the home share is the
  country's world share, and balanced trade then forces the 9:1 ratio
  (`border_example_sizes`, `border_example_ten_printed_false`). The exact 10:1 figures give
  ratios `12` and `21/10` (`border_example_ten_exact`), so the conclusion stands.
* (5.21)–(5.22): with equal consumption of every product of a source country, utility is
  `Σᵢ Nⁱ (cⁱʲ)^{(σ−1)/σ}` (`border_equation_5_22`); iceberg prices `pⁱʲ = Tⁱʲpⁱ`
  (`border_iceberg`).
* (5.24)–(5.25), for any finite set of source countries (generalising the two-good
  `ObstfeldRogoff.RealExchangeRate.CESIndex`): the demands `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` with
  `Pʲ = (Σᵢ Nⁱ(pⁱʲ)^{1−σ})^{1/(1−σ)}` exhaust the budget (5.23) (`border_demand_budget`),
  maximise (5.22) subject to it (`equation_5_24`, by the tangent-line bound
  `ces_rpow_le_tangent`), and give utility `(Yʲ/Pʲ)^{(σ−1)/σ}` (`equation_5_25`).
* (5.26): `Xⁱʲ = Nⁱpⁱʲcⁱʲ = NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}` (`equation_5_26`); imports sum to expenditure
  (`border_imports_sum`); a higher iceberg cost lowers exports at given `Pʲ`
  (`border_exports_strictAnti_cost`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset ObstfeldRogoff.RealExchangeRate.CESIndex

/-! ### The Canada–U.S. example (p. 151) -/

/-- Feenstra, p. 151, Canada: internal sales rise from 10% to 55% of GDP (by `11/2`), exports to
the U.S. fall from 90% to 45% (by `1/2`), so internal trade rises 11 times relative to
cross-border trade. -/
theorem border_example_canada :
    (55 / 100 : ℚ) / (10 / 100) = 11 / 2 ∧ (45 / 100 : ℚ) / (90 / 100) = 1 / 2 ∧
      (55 / 100 : ℚ) / (10 / 100) / ((45 / 100) / (90 / 100)) = 11 := by
  norm_num

/-- Feenstra, p. 151, United States: internal sales rise from 90% to 95% of output, exports to
Canada fall from 10% to 5%, so cross-state trade rises `19/9` times relative to cross-border
trade, "slightly more than 2". -/
theorem border_example_us :
    (95 / 100 : ℚ) / (90 / 100) / ((5 / 100) / (10 / 100)) = 19 / 9 ∧
      (2 : ℚ) < 19 / 9 ∧ (19 / 9 : ℚ) < 11 / 5 := by
  norm_num

/-- Feenstra, p. 151: in a two-country frictionless gravity model (5.14) a country's sales at
home over its GDP equal its world share `Y/(Y + Y*)`. With the example's figures (Canada sells
`1/10` at home; the U.S. exports `1/10` of its output; Canadian exports `9/10·Y_CA` equal U.S.
exports `1/10·Y_US`, i.e. balanced trade) the U.S. economy is exactly nine times Canada's; the
same balance holds after the border with `45/100·Y_CA = 5/100·Y_US`. -/
theorem border_example_sizes {YC YU : ℝ} (hC : 0 < YC) (hU : 0 < YU) :
    ((YC * YC / (YC + YU)) / YC = 1 / 10 ↔ YU = 9 * YC) ∧
      (9 / 10 * YC = 1 / 10 * YU ↔ YU = 9 * YC) ∧
      (45 / 100 * YC = 5 / 100 * YU ↔ YU = 9 * YC) := by
  have hs : YC + YU ≠ 0 := by linarith
  refine ⟨?_, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩
  rw [show YC * YC / (YC + YU) / YC = YC / (YC + YU) by field_simp, div_eq_div_iff hs (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 151, printed figures inconsistent: "the United States is 10 times bigger" and
"Canada sells 10% internally" with frictionless trade cannot both hold: with `Y_US = 10 Y_CA`
frictionless gravity gives Canada a home share of `1/11`. -/
theorem border_example_ten_printed_false {YC : ℝ} (hC : 0 < YC) :
    (YC * YC / (YC + 10 * YC)) / YC = 1 / 11 ∧ (YC * YC / (YC + 10 * YC)) / YC ≠ 1 / 10 := by
  have e : (YC * YC / (YC + 10 * YC)) / YC = 1 / 11 := by field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  norm_num

/-- Feenstra, p. 151, the example redone with exact 10:1 sizes: Canada's home share goes from
`1/11` to `6/11` when its exports are halved from `10/11` to `5/11` (internal trade rises 12 times
relative to cross-border); the U.S. home share goes from `10/11` to `21/22` while exports halve
from `1/11` to `1/22` (a relative rise of `21/10`); trade stays balanced
(`5/11·Y = 1/22·10Y`). -/
theorem border_example_ten_exact :
    (6 / 11 : ℚ) / (1 / 11) / ((5 / 11) / (10 / 11)) = 12 ∧
      (21 / 22 : ℚ) / (10 / 11) / ((1 / 22) / (1 / 11)) = 21 / 10 ∧
      (5 / 11 : ℚ) = 1 / 22 * 10 := by
  norm_num

/-! ### The CES gravity model with iceberg costs (pp. 152–153) -/

/-- Feenstra, (5.21)–(5.22), p. 153: when country `j` consumes the same amount `cⁱʲ` of each of
the `Nⁱ` products of country `i`, the utility `Σᵢ Σₖ (cₖⁱʲ)^ρ` of (5.21) is `Σᵢ Nⁱ(cⁱʲ)^ρ`. -/
theorem border_equation_5_22 {C : ℕ} (N : Fin C → ℕ) (c : Fin C → ℝ) (ρ : ℝ) :
    ∑ i, ∑ _k : Fin (N i), c i ^ ρ = ∑ i, (N i : ℝ) * c i ^ ρ := by
  simp

/-- Feenstra, p. 152: iceberg costs `pⁱʲ = Tⁱʲpⁱ`. With `Tⁱⁱ = 1` the home price is the f.o.b.
price, and with `Tⁱʲ ≥ 1`, `pⁱ ≥ 0` the c.i.f. price is at least the f.o.b. price; shipping
`Tⁱʲ` units delivers one, `Tⁱʲ − 1` melting on the way. -/
theorem border_iceberg {ι : Type*} (T : ι → ι → ℝ) (p : ι → ℝ) (hT : ∀ i, T i i = 1)
    (hT1 : ∀ i j, 1 ≤ T i j) (hp : ∀ i, 0 ≤ p i) :
    (∀ i, T i i * p i = p i) ∧ (∀ i j, p i ≤ T i j * p i) ∧
      ∀ i j, T i j - (T i j - 1) = 1 := by
  refine ⟨fun i => by rw [hT, one_mul], fun i j => ?_, fun _ _ => by ring⟩
  nlinarith [hT1 i j, hp i]

variable {ι : Type*} [Fintype ι]

/-- The CES price index (5.25), p. 153: `P = (Σᵢ Nⁱ pᵢ^{1−σ})^{1/(1−σ)}`. -/
noncomputable def borderPriceIndex (N p : ι → ℝ) (σ : ℝ) : ℝ :=
  (∑ i, N i * p i ^ (1 - σ)) ^ (1 / (1 - σ))

/-- The CES demand (5.24), p. 153: `cᵢ = (pᵢ/P)^{−σ}(Y/P)`. -/
noncomputable def borderDemand (N p : ι → ℝ) (σ Y : ℝ) (i : ι) : ℝ :=
  (p i / borderPriceIndex N p σ) ^ (-σ) * (Y / borderPriceIndex N p σ)

/-- The price index (5.25) is positive when all `Nⁱ, pⁱ > 0`. -/
theorem borderPriceIndex_pos [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) : 0 < borderPriceIndex N p σ := by
  have : 0 < ∑ i, N i * p i ^ (1 - σ) :=
    sum_pos (fun i _ => mul_pos (hN i) (rpow_pos_of_pos (hp i) _)) univ_nonempty
  exact rpow_pos_of_pos this _

/-- `P^{1−σ} = Σᵢ Nⁱ pᵢ^{1−σ}` (5.25), for `σ ≠ 1`. -/
theorem borderPriceIndex_rpow [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    borderPriceIndex N p σ ^ (1 - σ) = ∑ i, N i * p i ^ (1 - σ) := by
  have hpos : 0 < ∑ i, N i * p i ^ (1 - σ) :=
    sum_pos (fun i _ => mul_pos (hN i) (rpow_pos_of_pos (hp i) _)) univ_nonempty
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [borderPriceIndex, ← rpow_mul hpos.le, one_div, inv_mul_cancel₀ h1, rpow_one]

/-- The weights `Σᵢ Nⁱ (pᵢ/P)^{1−σ}` sum to one. -/
theorem border_weights_sum [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    ∑ i, N i * (p i / borderPriceIndex N p σ) ^ (1 - σ) = 1 := by
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have hPσ : 0 < borderPriceIndex N p σ ^ (1 - σ) := rpow_pos_of_pos hP _
  have e : ∑ i, N i * (p i / borderPriceIndex N p σ) ^ (1 - σ) =
      (∑ i, N i * p i ^ (1 - σ)) / borderPriceIndex N p σ ^ (1 - σ) := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [div_rpow (hp i).le hP.le]; ring
  rw [e, ← borderPriceIndex_rpow hN hp hσ]
  exact div_self hPσ.ne'

/-- The value identity behind (5.26): `p (p/P)^{−σ}(Y/P) = Y (p/P)^{1−σ}`. -/
theorem border_value_identity {p P σ Y : ℝ} (hp : 0 < p) (hP : 0 < P) :
    p * ((p / P) ^ (-σ) * (Y / P)) = Y * (p / P) ^ (1 - σ) := by
  have hq : 0 < p / P := div_pos hp hP
  rw [sub_eq_add_neg, rpow_add hq, rpow_one]
  field_simp

/-- Feenstra, (5.23)–(5.24), p. 153: the CES demands exhaust the budget,
`Σᵢ Nⁱ pᵢ cᵢ = Y`. -/
theorem border_demand_budget [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (Y : ℝ) (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    ∑ i, N i * p i * borderDemand N p σ Y i = Y := by
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have e : ∀ i, N i * p i * borderDemand N p σ Y i =
      Y * (N i * (p i / borderPriceIndex N p σ) ^ (1 - σ)) := by
    intro i
    rw [mul_assoc, borderDemand, border_value_identity (hp i) hP]
    ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, border_weights_sum hN hp hσ, mul_one]

/-- Feenstra, (5.24), p. 153: for `σ > 1`, `Nⁱ > 0`, `pⁱʲ > 0`, `Y > 0`, the demands
`cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` maximise the utility (5.22), `Σᵢ Nⁱ cᵢ^{(σ−1)/σ}`, over all
nonnegative bundles satisfying the budget (5.23), `Σᵢ Nⁱpᵢcᵢ ≤ Y`. -/
theorem equation_5_24 [Nonempty ι] {N p : ι → ℝ} {σ Y : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hY : 0 < Y) (c' : ι → ℝ) (hc' : ∀ i, 0 ≤ c' i)
    (hbud : ∑ i, N i * p i * c' i ≤ Y) :
    ∑ i, N i * c' i ^ ((σ - 1) / σ) ≤
      ∑ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) := by
  have hσ0 : 0 < σ := by linarith
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  set P := borderPriceIndex N p σ with hPdef
  set ρ := (σ - 1) / σ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hσ0.le
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hσ0]; linarith
  set μ := (Y / P) ^ (-(1 / σ)) / P with hμ
  have hμpos : 0 < μ := div_pos (rpow_pos_of_pos (div_pos hY hP) _) hP
  have hc : ∀ i, 0 < borderDemand N p σ Y i := fun i =>
    mul_pos (rpow_pos_of_pos (div_pos (hp i) hP) _) (div_pos hY hP)
  -- marginal utility is proportional to price: `c^{ρ−1} = μ p`
  have hmu : ∀ i, borderDemand N p σ Y i ^ (ρ - 1) = μ * p i := by
    intro i
    have hq : 0 < p i / P := div_pos (hp i) hP
    have e1 : ρ - 1 = -(1 / σ) := by rw [hρ]; field_simp; ring
    rw [e1, borderDemand, ← hPdef, mul_rpow (rpow_pos_of_pos hq _).le (div_pos hY hP).le,
      ← rpow_mul hq.le, show -σ * -(1 / σ) = 1 by field_simp, rpow_one, hμ]
    field_simp
  have htan : ∀ i, N i * c' i ^ ρ ≤ N i * borderDemand N p σ Y i ^ ρ +
      ρ * μ * (N i * p i * c' i - N i * p i * borderDemand N p σ Y i) := by
    intro i
    have := ces_rpow_le_tangent hρ0 hρ1 (hc' i) (hc i)
    rw [hmu i] at this
    have h2 := mul_le_mul_of_nonneg_left this (hN i).le
    nlinarith [h2]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => htan i
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,
    border_demand_budget Y hN hp (by linarith)] at hsum
  have : ρ * μ * (∑ i, N i * p i * c' i - Y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ0 hμpos.le) (by linarith)
  linarith

/-- Feenstra, (5.25), p. 153: `Pʲ` is the price index of the CES utility: at the demands (5.24),
utility is `Σᵢ Nⁱ cᵢ^{(σ−1)/σ} = (Yʲ/Pʲ)^{(σ−1)/σ}` (any `σ ≠ 0, 1`), a function of real
income deflated by `Pʲ`. -/
theorem equation_5_25 [Nonempty ι] {N p : ι → ℝ} {σ Y : ℝ} (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ0 : σ ≠ 0) (hσ : σ ≠ 1) (hY : 0 < Y) :
    ∑ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) =
      (Y / borderPriceIndex N p σ) ^ ((σ - 1) / σ) := by
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have e : ∀ i, N i * borderDemand N p σ Y i ^ ((σ - 1) / σ) =
      (Y / borderPriceIndex N p σ) ^ ((σ - 1) / σ) *
        (N i * (p i / borderPriceIndex N p σ) ^ (1 - σ)) := by
    intro i
    have hq : 0 < p i / borderPriceIndex N p σ := div_pos (hp i) hP
    rw [borderDemand, mul_rpow (rpow_pos_of_pos hq _).le (div_pos hY hP).le, ← rpow_mul hq.le,
      show -σ * ((σ - 1) / σ) = 1 - σ by field_simp; ring]
    ring
  rw [sum_congr rfl fun i _ => e i, ← mul_sum, border_weights_sum hN hp hσ, mul_one]

/-- Feenstra, (5.26), p. 153: the value of exports from `i` to `j`,
`Xⁱʲ = Nⁱpⁱʲcⁱʲ`, equals `NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}`. -/
theorem equation_5_26 [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (Y : ℝ) (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (i : ι) :
    N i * p i * borderDemand N p σ Y i =
      N i * Y * (p i / borderPriceIndex N p σ) ^ (1 - σ) := by
  rw [mul_assoc, borderDemand, border_value_identity (hp i) (borderPriceIndex_pos hN hp)]
  ring

/-- Feenstra, p. 153: country `j`'s imports from all sources (its own sales included) add up to
its expenditure, `Σᵢ Xⁱʲ = Yʲ`. -/
theorem border_imports_sum [Nonempty ι] {N p : ι → ℝ} {σ : ℝ} (Y : ℝ) (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) :
    ∑ i, N i * Y * (p i / borderPriceIndex N p σ) ^ (1 - σ) = Y := by
  rw [← sum_congr rfl fun i _ => equation_5_26 (σ := σ) Y hN hp i]
  exact border_demand_budget Y hN hp hσ

/-- Feenstra, pp. 152–153: with iceberg pricing `pⁱʲ = Tⁱʲpⁱ` and `σ > 1`, exports
`NⁱYʲ(Tpⁱ/Pʲ)^{1−σ}` are strictly decreasing in the trade cost `T > 0` at a given price index. -/
theorem border_exports_strictAnti_cost {Ni Y pi P σ : ℝ} (hN : 0 < Ni) (hY : 0 < Y)
    (hpi : 0 < pi) (hP : 0 < P) (hσ : 1 < σ) :
    StrictAntiOn (fun T => Ni * Y * (T * pi / P) ^ (1 - σ)) (Set.Ioi 0) := by
  intro T hT T' _ hTT
  simp only [Set.mem_Ioi] at hT
  have h1 : 0 < T * pi / P := div_pos (mul_pos hT hpi) hP
  have h2 : T * pi / P < T' * pi / P :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hTT hpi) hP
  have := rpow_lt_rpow_of_neg h1 h2 (by linarith : 1 - σ < 0)
  exact mul_lt_mul_of_pos_left this (mul_pos hN hY)

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the gravity equation with price index data

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 153–155, (5.26′)–(5.27′).

* (5.26′): with fixed firm output `ȳ` (5.12), GDP is `Yⁱ = Nⁱpⁱȳ`; substituting
  `Nⁱ = Yⁱ/(pⁱȳ)` and iceberg prices `pⁱʲ = Tⁱʲpⁱ` into (5.26) gives
  `Xⁱʲ = (YⁱYʲ/(pⁱȳ))(pⁱʲ/Pʲ)^{1−σ} = (YⁱYʲ/((pⁱ)^σ ȳ))(Tⁱʲ/Pʲ)^{1−σ}`
  (`priceIndex_rpow_split`, `equation_5_26_prime`, and `equation_5_26_prime_demand` for the
  CES demand system of `BorderEffects`).
* (5.27): its log form and first differences between two periods with the same `ȳ`
  (`priceIndex_log_form`, `equation_5_27`).
* (5.27′): `YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ` with `sⁱ = Yⁱ/(Yⁱ + Yʲ)`, so
  `Δln(YⁱYʲ) = 2Δln(Yⁱ + Yʲ) + Δln(sⁱsʲ)` (`priceIndex_product_decomp`, `equation_5_27_prime`).
* p. 154: `sⁱ + sʲ = 1` gives `sⁱsʲ = [1 − (sⁱ)² − (sʲ)²]/2`, half of Helpman's dispersion
  index (5.17) of the pair (`priceIndex_shares_identity`, `priceIndex_shares_dispersion`).

The Baier–Bergstrand regression (5.28) and its decomposition of OECD trade growth are empirical.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset

/-- `(Tp/P)^{1−σ} = p^{1−σ}(T/P)^{1−σ}` and `p^{1−σ}/p = p^{−σ}`, the two rpow steps
behind (5.26′). -/
theorem priceIndex_rpow_split {T p P σ : ℝ} (hT : 0 < T) (hp : 0 < p) (hP : 0 < P) :
    (T * p / P) ^ (1 - σ) = p ^ (1 - σ) * (T / P) ^ (1 - σ) ∧
      p ^ (1 - σ) / p = 1 / p ^ σ := by
  refine ⟨?_, ?_⟩
  · rw [show T * p / P = p * (T / P) by ring, mul_rpow hp.le (div_pos hT hP).le]
  · rw [rpow_sub hp, rpow_one]
    field_simp

/-- Feenstra, (5.26′), p. 154: if `Nⁱ = Yⁱ/(pⁱȳ)` (GDP `Yⁱ = Nⁱpⁱȳ` with fixed firm output
`ȳ`) and `pⁱʲ = Tⁱʲpⁱ`, then `Xⁱʲ = NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}` equals
`(YⁱYʲ/(pⁱȳ))(pⁱʲ/Pʲ)^{1−σ}` and `(YⁱYʲ/((pⁱ)^σȳ))(Tⁱʲ/Pʲ)^{1−σ}`. (The text's
"GDP in country i is Yʲ = Nⁱpⁱȳ" is a misprint for `Yⁱ`.) -/
theorem equation_5_26_prime {Ni Yi Yj pi ybar T Pj σ : ℝ} (hp : 0 < pi) (hy : 0 < ybar)
    (hT : 0 < T) (hP : 0 < Pj) (hN : Ni = Yi / (pi * ybar)) :
    Ni * Yj * (T * pi / Pj) ^ (1 - σ) = Yi * Yj / (pi * ybar) * (T * pi / Pj) ^ (1 - σ) ∧
      Ni * Yj * (T * pi / Pj) ^ (1 - σ) = Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ) := by
  obtain ⟨h1, h2⟩ := priceIndex_rpow_split (σ := σ) hT hp hP
  have hps : 0 < pi ^ σ := rpow_pos_of_pos hp σ
  refine ⟨by rw [hN]; ring, ?_⟩
  rw [hN, h1]
  have e : Yi / (pi * ybar) * Yj * (pi ^ (1 - σ) * (T / Pj) ^ (1 - σ)) =
      Yi * Yj / ybar * (pi ^ (1 - σ) / pi) * (T / Pj) ^ (1 - σ) := by
    field_simp
  rw [e, h2]
  field_simp

/-- Feenstra, (5.26′), p. 154, for the CES demand system (5.24)–(5.25) of `BorderEffects`:
with `Nⁱ = Yⁱ/(pⁱȳ)` and c.i.f. prices `Tⁱʲpⁱ` in country `j`, the exports `Nⁱpⁱʲcⁱʲ` equal
`(YⁱYʲ/((pⁱ)^σȳ))(Tⁱʲ/Pʲ)^{1−σ}`. -/
theorem equation_5_26_prime_demand {ι : Type*} [Fintype ι] [Nonempty ι] {N p T Ysrc : ι → ℝ}
    {σ Yj ybar : ℝ} (hY : ∀ i, 0 < Ysrc i) (hp : ∀ i, 0 < p i) (hT : ∀ i, 0 < T i)
    (hy : 0 < ybar) (hN : ∀ i, N i = Ysrc i / (p i * ybar)) (i : ι) :
    N i * (T i * p i) * borderDemand N (fun k => T k * p k) σ Yj i =
      Ysrc i * Yj / (p i ^ σ * ybar) *
        (T i / borderPriceIndex N (fun k => T k * p k) σ) ^ (1 - σ) := by
  have hNpos : ∀ k, 0 < N k := fun k => by rw [hN k]; exact div_pos (hY k) (mul_pos (hp k) hy)
  have hcif : ∀ k, 0 < T k * p k := fun k => mul_pos (hT k) (hp k)
  rw [equation_5_26 Yj hNpos hcif i]
  exact (equation_5_26_prime (hp i) hy (hT i) (borderPriceIndex_pos hNpos hcif) (hN i)).2

/-- The log form of (5.26′): for positive data,
`ln Xⁱʲ = ln(YⁱYʲ) + (1−σ)ln Tⁱʲ − σ ln pⁱ + (σ−1)ln Pʲ − ln ȳ`. -/
theorem priceIndex_log_form {Yi Yj pi ybar T Pj σ : ℝ} (hYi : 0 < Yi) (hYj : 0 < Yj)
    (hp : 0 < pi) (hy : 0 < ybar) (hT : 0 < T) (hP : 0 < Pj) :
    log (Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ)) =
      log (Yi * Yj) + (1 - σ) * log T - σ * log pi + (σ - 1) * log Pj - log ybar := by
  have hps : 0 < pi ^ σ := rpow_pos_of_pos hp σ
  rw [log_mul (by positivity) (rpow_pos_of_pos (div_pos hT hP) _).ne',
    log_div (by positivity) (by positivity), log_mul hps.ne' hy.ne', log_rpow hp,
    log_rpow (div_pos hT hP), log_div hT.ne' hP.ne']
  ring

/-- Feenstra, (5.27), p. 154: taking logs and first differences of (5.26′) between two periods
(unprimed and primed) with the same firm output `ȳ`,
`Δln Xⁱʲ = Δln(YⁱYʲ) + (1−σ)Δln Tⁱʲ − σΔln pⁱ + (σ−1)Δln Pʲ`. -/
theorem equation_5_27 {Yi Yj pi T Pj Yi' Yj' pi' T' Pj' ybar σ : ℝ} (hYi : 0 < Yi)
    (hYj : 0 < Yj) (hp : 0 < pi) (hT : 0 < T) (hP : 0 < Pj) (hYi' : 0 < Yi') (hYj' : 0 < Yj')
    (hp' : 0 < pi') (hT' : 0 < T') (hP' : 0 < Pj') (hy : 0 < ybar) :
    log (Yi' * Yj' / (pi' ^ σ * ybar) * (T' / Pj') ^ (1 - σ)) -
        log (Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ)) =
      (log (Yi' * Yj') - log (Yi * Yj)) + (1 - σ) * (log T' - log T) -
        σ * (log pi' - log pi) + (σ - 1) * (log Pj' - log Pj) := by
  rw [priceIndex_log_form hYi' hYj' hp' hy hT' hP', priceIndex_log_form hYi hYj hp hy hT hP]
  ring

/-- Feenstra, p. 154: `YⁱYʲ = (Yⁱ + Yʲ)²sⁱsʲ` with `sⁱ = Yⁱ/(Yⁱ + Yʲ)`, `sʲ = Yʲ/(Yⁱ + Yʲ)`,
and so `ln(YⁱYʲ) = 2 ln(Yⁱ + Yʲ) + ln(sⁱsʲ)`. -/
theorem priceIndex_product_decomp {Yi Yj : ℝ} (hi : 0 < Yi) (hj : 0 < Yj) :
    Yi * Yj = (Yi + Yj) ^ 2 * (Yi / (Yi + Yj) * (Yj / (Yi + Yj))) ∧
      log (Yi * Yj) = 2 * log (Yi + Yj) + log (Yi / (Yi + Yj) * (Yj / (Yi + Yj))) := by
  have hA : 0 < Yi + Yj := by linarith
  have e : Yi * Yj = (Yi + Yj) ^ 2 * (Yi / (Yi + Yj) * (Yj / (Yi + Yj))) := by
    field_simp
  refine ⟨e, ?_⟩
  conv_lhs => rw [e]
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  ring

/-- Feenstra, (5.27′), p. 154: (5.27) with `Δln(YⁱYʲ)` replaced by
`2Δln(Yⁱ + Yʲ) + Δln(sⁱsʲ)`. -/
theorem equation_5_27_prime {Yi Yj pi T Pj Yi' Yj' pi' T' Pj' ybar σ : ℝ} (hYi : 0 < Yi)
    (hYj : 0 < Yj) (hp : 0 < pi) (hT : 0 < T) (hP : 0 < Pj) (hYi' : 0 < Yi') (hYj' : 0 < Yj')
    (hp' : 0 < pi') (hT' : 0 < T') (hP' : 0 < Pj') (hy : 0 < ybar) :
    log (Yi' * Yj' / (pi' ^ σ * ybar) * (T' / Pj') ^ (1 - σ)) -
        log (Yi * Yj / (pi ^ σ * ybar) * (T / Pj) ^ (1 - σ)) =
      2 * (log (Yi' + Yj') - log (Yi + Yj)) +
        (log (Yi' / (Yi' + Yj') * (Yj' / (Yi' + Yj'))) -
          log (Yi / (Yi + Yj) * (Yj / (Yi + Yj)))) +
        (1 - σ) * (log T' - log T) - σ * (log pi' - log pi) +
        (σ - 1) * (log Pj' - log Pj) := by
  rw [equation_5_27 hYi hYj hp hT hP hYi' hYj' hp' hT' hP' hy,
    (priceIndex_product_decomp hYi' hYj').2, (priceIndex_product_decomp hYi hYj).2]
  ring

/-- Feenstra, p. 154: if `sⁱ + sʲ = 1`, squaring gives `sⁱsʲ = [1 − (sⁱ)² − (sʲ)²]/2`. -/
theorem priceIndex_shares_identity {si sj : ℝ} (h : si + sj = 1) :
    si * sj = (1 - si ^ 2 - sj ^ 2) / 2 := by
  have : sj = 1 - si := by linarith
  subst this
  ring

/-- Feenstra, p. 154: for two countries with shares summing to one, `sⁱsʲ` is half of Helpman's
size dispersion index (5.17) of the pair, `1 − Σₖ (sᵏ)²`. -/
theorem priceIndex_shares_dispersion (s : Fin 2 → ℝ) (h : s 0 + s 1 = 1) :
    s 0 * s 1 = helpmanDispersion s / 2 := by
  rw [helpmanDispersion, Fin.sum_univ_two, priceIndex_shares_identity h]
  ring

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Anderson–van Wincoop theorem and estimated border effects

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 156–161, (5.29)–(5.39).

`C` countries (a finite type `ι`) have `Nⁱ` products each, f.o.b. prices `pⁱ`, symmetric
iceberg costs `Tⁱʲ` and the CES demand system (5.24)–(5.25) of `BorderEffects`. GDP shares are
`sⁱ = Yⁱ/Yʷ`.

* (5.29): `ln Tⁱʲ = τⁱʲ + ρ ln dⁱʲ + εⁱʲ` (`avwTradeCost`, `equation_5_29`).
* (5.30): the value of output `pⁱyⁱ`, with `yⁱ = Σⱼ cⁱʲTⁱʲ`, equals `Σⱼ pⁱʲcⁱʲ`
  (`equation_5_30`).
* (5.33): `Nⁱpⁱyⁱ = Nⁱ Σⱼ (pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ` (`equation_5_33`).
* **Anderson–van Wincoop theorem** (5.31)–(5.32), p. 157: if `T` is symmetric and `P̃` solves
  (5.32), the prices `p̃ⁱ = (sⁱ/Nⁱ)^{1/(1−σ)}/P̃ⁱ` give the price indexes `P̃ʲ` in (5.25)
  (`avw_priceIndex`) and clear the goods markets (5.30) (`andersonVanWincoop`). Along the way:
  (5.34) (`equation_5_34`) and the step from (5.34) to (5.32) (`avw_divide_step`).
* **Correction** (p. 157): the proof says the step is "summing over i"; it is dividing (5.34) by
  `sⁱ`. Summing gives a single equation, which does not imply the equation for each `i`
  (`avw_summing_step_printed_false`).
* (5.35): `Xⁱʲ = sⁱYʲ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = (YⁱYʲ/Yʷ)(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}` (`equation_5_35`).
* fn 11, p. 158: the weighted average `Σᵢ sⁱ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = 1` (`avw_footnote11_average`),
  and `T ≡ 1` with `Σ sⁱ = 1` is solved by `P̃ ≡ 1` (`avw_footnote11_one`).
* (5.36)–(5.38): the log-linear forms and the ratio of trade with and without the border
  (`equation_5_36`, `equation_5_37`, `equation_5_38`); (5.39), the fixed-effects form
  (`equation_5_39`).

Existence and uniqueness of the solution of (5.32) are in `MultilateralResistance`.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- Feenstra, (5.31), p. 157: the Anderson–van Wincoop prices
`p̃ⁱ = (sⁱ/Nⁱ)^{1/(1−σ)}/P̃ⁱ`. -/
noncomputable def avwPrice (s N Pt : ι → ℝ) (σ : ℝ) (i : ι) : ℝ :=
  (s i / N i) ^ (1 / (1 - σ)) / Pt i

/-- Feenstra, (5.32), p. 157: `P̃` solves the multilateral-resistance system
`(P̃ʲ)^{1−σ} = Σᵢ sⁱ(Tⁱʲ/P̃ⁱ)^{1−σ}` for every `j`. -/
def avwSystem (s : ι → ℝ) (T : ι → ι → ℝ) (σ : ℝ) (Pt : ι → ℝ) : Prop :=
  ∀ j, Pt j ^ (1 - σ) = ∑ i, s i * (T i j / Pt i) ^ (1 - σ)

/-- The rpow identity behind (5.31): `(Tp̃ⁱ)^{1−σ} = (sⁱ/Nⁱ)(T/P̃ⁱ)^{1−σ}`. -/
theorem avw_cif_rpow {κ : Type*} {s N Pt : κ → ℝ} {σ T : ℝ} (hs : ∀ i, 0 < s i)
    (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hσ : σ ≠ 1) (hT : 0 < T) (i : κ) :
    (T * avwPrice s N Pt σ i) ^ (1 - σ) = s i / N i * (T / Pt i) ^ (1 - σ) := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hq : 0 < s i / N i := div_pos (hs i) (hN i)
  rw [avwPrice, show T * ((s i / N i) ^ (1 / (1 - σ)) / Pt i) =
      (s i / N i) ^ (1 / (1 - σ)) * (T / Pt i) by ring,
    mul_rpow (rpow_pos_of_pos hq _).le (div_pos hT (hPt i)).le, ← rpow_mul hq.le,
    one_div, inv_mul_cancel₀ h1, rpow_one]

/-- `(x/(ab))^e = x^e · a^{−e} · b^{−e}` for positive reals. -/
theorem avw_rpow_div_mul {x a b e : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    (x / (a * b)) ^ e = x ^ e * a ^ (-e) * b ^ (-e) := by
  rw [div_rpow hx.le (mul_pos ha hb).le, mul_rpow ha.le hb.le, rpow_neg ha.le, rpow_neg hb.le]
  field_simp

/-- Positive reals with equal `(1−σ)`-th powers, `σ ≠ 1`, are equal. -/
theorem avw_rpow_inj {x y σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ : σ ≠ 1)
    (h : x ^ (1 - σ) = y ^ (1 - σ)) : x = y := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [← rpow_rpow_inv hx.le h1, h, rpow_rpow_inv hy.le h1]

/-- Feenstra, AvW proof, first step, p. 157: substituting `p̃ⁱʲ = Tⁱʲp̃ⁱ` from (5.31) into the
price index (5.25) gives `Pʲ = P̃ʲ` whenever `P̃` solves (5.32). No symmetry is needed here. -/
theorem avw_priceIndex [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hσ : σ ≠ 1) (hsol : avwSystem s T σ Pt) (j : ι) :
    borderPriceIndex N (fun i => T i j * avwPrice s N Pt σ i) σ = Pt j := by
  have hp : ∀ i, 0 < T i j * avwPrice s N Pt σ i := fun i =>
    mul_pos (hT i j) (div_pos (rpow_pos_of_pos (div_pos (hs i) (hN i)) _) (hPt i))
  refine avw_rpow_inj (borderPriceIndex_pos hN hp) (hPt j) hσ ?_
  rw [borderPriceIndex_rpow hN hp hσ, hsol j]
  refine sum_congr rfl fun i _ => ?_
  rw [avw_cif_rpow hs hN hPt hσ (hT i j) i]
  field_simp [(hN i).ne']

/-- Feenstra, (5.30), p. 156: if output is `yⁱ = Σⱼ cⁱʲTⁱʲ` (melting in transit), its value at
f.o.b. prices equals spending at c.i.f. prices `pⁱʲ = Tⁱʲpⁱ`: `pⁱyⁱ = Σⱼ pⁱʲcⁱʲ`. -/
theorem equation_5_30 (c T : ι → ℝ) (pi : ℝ) :
    pi * ∑ j, c j * T j = ∑ j, T j * pi * c j := by
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Feenstra, (5.33), p. 157: with the CES demands (5.24) at c.i.f. prices `Tᵏʲpᵏ`, the value
of country `i`'s output is `Nⁱpⁱ Σⱼ cⁱʲTⁱʲ = Nⁱ Σⱼ (pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ`. -/
theorem equation_5_33 [Nonempty ι] {N p : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (Y : ι → ℝ)
    (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hT : ∀ i j, 0 < T i j) (i : ι) :
    N i * p i * ∑ j, borderDemand N (fun k => T k j * p k) σ (Y j) i * T i j =
      N i * ∑ j, (p i * T i j / borderPriceIndex N (fun k => T k j * p k) σ) ^ (1 - σ) *
        Y j := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hcif : ∀ k, 0 < T k j * p k := fun k => mul_pos (hT k j) (hp k)
  have e := equation_5_26 (σ := σ) (Y j) hN hcif i
  rw [show p i * T i j = T i j * p i by ring]
  linear_combination e

/-- Feenstra, (5.34), p. 157: substituting (5.31) into (5.33), when `P̃` solves (5.32),
`Nⁱp̃ⁱyⁱ = sⁱ Σⱼ (Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ`. -/
theorem equation_5_34 [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (Y : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hσ : σ ≠ 1) (hsol : avwSystem s T σ Pt) (i : ι) :
    N i * avwPrice s N Pt σ i *
        ∑ j, borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (Y j) i * T i j =
      s i * ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * Y j := by
  have hp : ∀ i, 0 < avwPrice s N Pt σ i := fun i =>
    div_pos (rpow_pos_of_pos (div_pos (hs i) (hN i)) _) (hPt i)
  rw [equation_5_33 Y hN hp hT i, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [avw_priceIndex hs hN hPt hT hσ hsol j, mul_comm (avwPrice s N Pt σ i),
    div_rpow (mul_pos (hT i j) (hp i)).le (hPt j).le, avw_cif_rpow hs hN hPt hσ (hT i j) i,
    avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT i j).le (hPt i).le,
    rpow_neg (hPt j).le, rpow_neg (hPt i).le]
  field_simp [(hN i).ne']

/-- Feenstra, AvW proof, p. 157, the corrected step: with `Yʲ = sʲYʷ` and `sⁱ > 0`, (5.34),
`Yⁱ = sⁱ Σⱼ (Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ`, is equivalent (dividing by `sⁱ`) to
`Yʷ = Σⱼ (Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ`, and for `Yʷ > 0` and symmetric `T` that is (5.32) at `i`. -/
theorem avw_divide_step {s Pt : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ} (hs : ∀ i, 0 < s i)
    (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j) (hsym : ∀ i j, T i j = T j i) (hw : 0 < Yw)
    (i : ι) :
    (s i * Yw = s i * ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw) ↔
        Yw = ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw)) ∧
      (Yw = ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw) ↔
        Pt i ^ (1 - σ) = ∑ j, s j * (T j i / Pt j) ^ (1 - σ)) := by
  refine ⟨⟨fun h => mul_left_cancel₀ (hs i).ne' h, fun h => by rw [← h]⟩, ?_⟩
  have hP : 0 < Pt i ^ (1 - σ) := rpow_pos_of_pos (hPt i) _
  have e : ∑ j, (T i j / (Pt i * Pt j)) ^ (1 - σ) * (s j * Yw) =
      Yw / Pt i ^ (1 - σ) * ∑ j, s j * (T j i / Pt j) ^ (1 - σ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT j i).le (hPt j).le,
      rpow_neg (hPt i).le, rpow_neg (hPt j).le, hsym i j]
    field_simp
  rw [e]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [← h]
    field_simp

/-- **Anderson–van Wincoop theorem** (Feenstra, (5.31)–(5.32), p. 157). Let transport costs be
symmetric, `Tⁱʲ = Tʲⁱ > 0`, shares `sⁱ > 0`, `Yⁱ = sⁱYʷ` with `Yʷ > 0`, and let `P̃ > 0` solve
(5.32). Then with the prices `p̃ⁱ = (sⁱ/Nⁱ)^{1/(1−σ)}/P̃ⁱ` of (5.31) and the CES demands (5.24):
the price indexes (5.25) are `Pʲ = P̃ʲ`, and the market-clearing conditions (5.30) hold, i.e. the
value of output `Nⁱp̃ⁱyⁱ`, `yⁱ = Σⱼ cⁱʲTⁱʲ`, equals GDP `Yⁱ`. -/
theorem andersonVanWincoop [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hsym : ∀ i j, T i j = T j i) (hσ : σ ≠ 1) (hw : 0 < Yw) (hsol : avwSystem s T σ Pt) :
    (∀ j, borderPriceIndex N (fun i => T i j * avwPrice s N Pt σ i) σ = Pt j) ∧
      ∀ i, N i * avwPrice s N Pt σ i *
          ∑ j, borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (s j * Yw) i * T i j =
        s i * Yw := by
  refine ⟨avw_priceIndex hs hN hPt hT hσ hsol, fun i => ?_⟩
  rw [equation_5_34 (fun j => s j * Yw) hs hN hPt hT hσ hsol i]
  have h := ((avw_divide_step (σ := σ) hs hPt hT hsym hw i).2).2 (hsol i)
  rw [← h]

/-- Feenstra, p. 157, printed step false: "summing (5.34) over i" gives one equation,
`Σᵢ Yⁱ = Σᵢ sⁱ Σⱼ aⁱʲYʲ`, which does not give `Yʷ = Σⱼ aⁱʲYʲ` for each `i`. Here two
countries with `s = (1/2, 1/2)`, `Yʷ = 1` and positive `a = [[2, 1], [1/2, 1/2]]` (realised as
`(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}` with `σ = 2`, `P̃ ≡ 1`, `Tⁱʲ = 1/aⁱʲ`). -/
theorem avw_summing_step_printed_false :
    ¬ ∀ (s : Fin 2 → ℝ) (a : Fin 2 → Fin 2 → ℝ), (∀ i, 0 < s i) → (∀ i j, 0 < a i j) →
      ∑ i, s i = 1 → ∑ i, s i = ∑ i, s i * ∑ j, a i j * s j →
        ∀ i, (1 : ℝ) = ∑ j, a i j * s j := by
  intro h
  have := h ![1 / 2, 1 / 2] ![![2, 1], ![1 / 2, 1 / 2]]
    (fun i => by fin_cases i <;> norm_num) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) 0
  norm_num [Fin.sum_univ_two] at this

/-- Feenstra, (5.35), p. 157: substituting (5.31) into the gravity equation (5.26),
`Xⁱʲ = Nⁱp̃ⁱʲcⁱʲ = sⁱYʲ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = (YⁱYʲ/Yʷ)(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}`. -/
theorem equation_5_35 [Nonempty ι] {s N Pt : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hPt : ∀ i, 0 < Pt i) (hT : ∀ i j, 0 < T i j)
    (hσ : σ ≠ 1) (hw : 0 < Yw) (hsol : avwSystem s T σ Pt) (i j : ι) :
    N i * (T i j * avwPrice s N Pt σ i) *
        borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (s j * Yw) i =
      s i * (s j * Yw) * (T i j / (Pt i * Pt j)) ^ (1 - σ) ∧
    s i * (s j * Yw) * (T i j / (Pt i * Pt j)) ^ (1 - σ) =
      (s i * Yw) * (s j * Yw) / Yw * (T i j / (Pt i * Pt j)) ^ (1 - σ) := by
  have hp : ∀ i, 0 < avwPrice s N Pt σ i := fun i =>
    div_pos (rpow_pos_of_pos (div_pos (hs i) (hN i)) _) (hPt i)
  have hcif : ∀ k, 0 < T k j * avwPrice s N Pt σ k := fun k => mul_pos (hT k j) (hp k)
  refine ⟨?_, by field_simp⟩
  rw [equation_5_26 (s j * Yw) hN hcif i, avw_priceIndex hs hN hPt hT hσ hsol j,
    div_rpow (hcif i).le (hPt j).le, avw_cif_rpow hs hN hPt hσ (hT i j) i,
    avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT i j).le (hPt i).le,
    rpow_neg (hPt j).le, rpow_neg (hPt i).le]
  field_simp [(hN i).ne']

/-- Feenstra, fn 11, p. 158: (5.32) says that the weighted average
`Σᵢ sⁱ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}` is one. -/
theorem avw_footnote11_average {s Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (hPt : ∀ i, 0 < Pt i)
    (hT : ∀ i j, 0 < T i j) (hsol : avwSystem s T σ Pt) (j : ι) :
    ∑ i, s i * (T i j / (Pt i * Pt j)) ^ (1 - σ) = 1 := by
  have hP : 0 < Pt j ^ (1 - σ) := rpow_pos_of_pos (hPt j) _
  have e : ∑ i, s i * (T i j / (Pt i * Pt j)) ^ (1 - σ) =
      (∑ i, s i * (T i j / Pt i) ^ (1 - σ)) / Pt j ^ (1 - σ) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [avw_rpow_div_mul (hT i j) (hPt i) (hPt j), div_rpow (hT i j).le (hPt i).le,
      rpow_neg (hPt i).le, rpow_neg (hPt j).le]
    field_simp
  rw [e, ← hsol j, div_self hP.ne']

/-- Feenstra, fn 11, p. 158: with no trade costs, `Tⁱʲ = 1`, and shares summing to one,
`P̃ ≡ 1` solves (5.32). (Uniqueness, `multilateral_unique`, makes it *the* solution.) -/
theorem avw_footnote11_one {s : ι → ℝ} {σ : ℝ} (hs : ∑ i, s i = 1) :
    avwSystem s (fun _ _ => 1) σ (fun _ => 1) := by
  intro j
  simp [hs]

/-- Feenstra, (5.29), p. 156: the trade cost `Tⁱʲ = exp(τⁱʲ + ρ ln dⁱʲ + εⁱʲ)`. -/
noncomputable def avwTradeCost (τ ρ d ε : ℝ) : ℝ := exp (τ + ρ * log d + ε)

/-- Feenstra, (5.29), p. 156: `ln Tⁱʲ = τⁱʲ + ρ ln dⁱʲ + εⁱʲ`, and `Tⁱʲ > 0`. -/
theorem equation_5_29 (τ ρ d ε : ℝ) :
    log (avwTradeCost τ ρ d ε) = τ + ρ * log d + ε ∧ 0 < avwTradeCost τ ρ d ε :=
  ⟨log_exp _, exp_pos _⟩

/-- The log of the (5.35) flow: `ln((YⁱYʲ/Yʷ)(T/(P̃ⁱP̃ʲ))^{1−σ}) − ln(YⁱYʲ) =
−ln Yʷ + (1−σ)ln T + ln(P̃ⁱ)^{σ−1} + ln(P̃ʲ)^{σ−1}`. -/
theorem avw_log_flow {Yi Yj Yw T Pi Pj σ : ℝ} (hi : 0 < Yi) (hj : 0 < Yj) (hw : 0 < Yw)
    (hT : 0 < T) (hPi : 0 < Pi) (hPj : 0 < Pj) :
    log (Yi * Yj / Yw * (T / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj)) =
      -log Yw + (1 - σ) * log T + log (Pi ^ (σ - 1)) + log (Pj ^ (σ - 1)) := by
  have e : Yi * Yj / Yw * (T / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj) =
      T ^ (1 - σ) * Pi ^ (σ - 1) * Pj ^ (σ - 1) / Yw := by
    rw [avw_rpow_div_mul hT hPi hPj, neg_sub]
    field_simp
  rw [e, log_div (by positivity) hw.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hT]
  ring

/-- Feenstra, (5.36), p. 158: with `Tⁱʲ` from (5.29), the log of (5.35) relative to `YⁱYʲ` is
`−ln Yʷ + ρ(1−σ)ln dⁱʲ + (1−σ)τⁱʲ + ln(P̃ⁱ)^{σ−1} + ln(P̃ʲ)^{σ−1} + (1−σ)εⁱʲ` (the text drops
the constant `−ln Yʷ`). -/
theorem equation_5_36 {Yi Yj Yw Pi Pj σ τ ρ d ε : ℝ} (hi : 0 < Yi) (hj : 0 < Yj)
    (hw : 0 < Yw) (hPi : 0 < Pi) (hPj : 0 < Pj) :
    log (Yi * Yj / Yw * (avwTradeCost τ ρ d ε / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj)) =
      -log Yw + ρ * (1 - σ) * log d + (1 - σ) * τ + log (Pi ^ (σ - 1)) +
        log (Pj ^ (σ - 1)) + (1 - σ) * ε := by
  rw [avw_log_flow hi hj hw (equation_5_29 τ ρ d ε).2 hPi hPj, (equation_5_29 τ ρ d ε).1]
  ring

/-- Feenstra, (5.37), p. 159: replacing `(1−σ)τⁱʲ` by `γ(1 − δⁱʲ)` and `ρ(1−σ)` by `α`. -/
theorem equation_5_37 {Yi Yj Yw Pi Pj σ τ ρ d ε α γ δ : ℝ} (hi : 0 < Yi) (hj : 0 < Yj)
    (hw : 0 < Yw) (hPi : 0 < Pi) (hPj : 0 < Pj) (hτ : (1 - σ) * τ = γ * (1 - δ))
    (hα : α = ρ * (1 - σ)) :
    log (Yi * Yj / Yw * (avwTradeCost τ ρ d ε / (Pi * Pj)) ^ (1 - σ) / (Yi * Yj)) =
      -log Yw + α * log d + γ * (1 - δ) + log (Pi ^ (σ - 1)) + log (Pj ^ (σ - 1)) +
        (1 - σ) * ε := by
  rw [equation_5_36 hi hj hw hPi hPj, hτ, hα]

/-- Feenstra, (5.38), p. 160: trade with the border (costs `Tⁱʲ` with `(1−σ)τⁱʲ = γ(1−δⁱʲ)`,
indexes `P̃`) relative to trade without it (`τ = 0`, indexes `P̄`), for the same GDPs, distance
and error: `Xⁱʲ/X̄ⁱʲ = e^{γ(1−δⁱʲ)}(P̃ⁱ)^{σ−1}(P̃ʲ)^{σ−1}/((P̄ⁱ)^{σ−1}(P̄ʲ)^{σ−1})`. -/
theorem equation_5_38 {Yi Yj Yw Pi Pj Qi Qj σ τ ρ d ε γ δ : ℝ} (hi : 0 < Yi) (hj : 0 < Yj)
    (hw : 0 < Yw) (hPi : 0 < Pi) (hPj : 0 < Pj) (hQi : 0 < Qi) (hQj : 0 < Qj)
    (hτ : (1 - σ) * τ = γ * (1 - δ)) :
    Yi * Yj / Yw * (avwTradeCost τ ρ d ε / (Pi * Pj)) ^ (1 - σ) /
        (Yi * Yj / Yw * (avwTradeCost 0 ρ d ε / (Qi * Qj)) ^ (1 - σ)) =
      exp (γ * (1 - δ)) * (Pi ^ (σ - 1) * Pj ^ (σ - 1)) / (Qi ^ (σ - 1) * Qj ^ (σ - 1)) := by
  have hT := (equation_5_29 τ ρ d ε).2
  have hT0 := (equation_5_29 0 ρ d ε).2
  rw [avw_rpow_div_mul hT hPi hPj, avw_rpow_div_mul hT0 hQi hQj, neg_sub]
  have e : avwTradeCost τ ρ d ε ^ (1 - σ) =
      exp (γ * (1 - δ)) * avwTradeCost 0 ρ d ε ^ (1 - σ) := by
    rw [avwTradeCost, avwTradeCost, ← exp_mul, ← exp_mul, ← exp_add]
    congr 1
    linear_combination hτ
  rw [e]
  have h1 : 0 < avwTradeCost 0 ρ d ε ^ (1 - σ) := rpow_pos_of_pos hT0 _
  have h2 : 0 < Qi ^ (σ - 1) := rpow_pos_of_pos hQi _
  have h3 : 0 < Qj ^ (σ - 1) := rpow_pos_of_pos hQj _
  field_simp

/-- Feenstra, (5.39), p. 161: the multilateral-resistance terms of (5.37) are source and
destination fixed effects: with `β₁ᵏ = ln(P̃ᵏ)^{σ−1}`, `β₂ᵏ = ln(P̃ᵏ)^{σ−1}` and indicators
`δ₁ᵏ = [k = i]`, `δ₂ᵏ = [k = j]`, the right side of (5.37) equals
`α ln d + γ(1 − δ) + Σₖ β₁ᵏδ₁ᵏ + Σₖ β₂ᵏδ₂ᵏ + (1−σ)ε`. -/
theorem equation_5_39 [DecidableEq ι] (Pt : ι → ℝ) (i j : ι) (α d γ δ σ ε : ℝ) :
    α * log d + γ * (1 - δ) + log (Pt i ^ (σ - 1)) + log (Pt j ^ (σ - 1)) + (1 - σ) * ε =
      α * log d + γ * (1 - δ) + ∑ k, log (Pt k ^ (σ - 1)) * (if k = i then 1 else 0) +
        ∑ k, log (Pt k ^ (σ - 1)) * (if k = j then 1 else 0) + (1 - σ) * ε := by
  simp

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Existence and uniqueness of multilateral resistance

Feenstra, *Advanced International Trade* (2004), Chapter 5, p. 157, (5.32), and fn 11, p. 158.
The text assumes that (5.32) can be solved. Here it is proved (the programme's decision 6).

In the variables `xʲ = (P̃ʲ)^{1−σ} > 0` and `tⁱʲ = (Tⁱʲ)^{1−σ} > 0`, (5.32) is the fixed-point
problem `xʲ = Σᵢ sⁱtⁱʲ/xⁱ` (`multilateralMap`, `multilateral_system_iff`).

* **Existence** (`multilateral_exists_x`, `multilateral_exists`), by **Brouwer's theorem**
  (`LeanEconomics.FixedPoint.brouwer`): the normalised map `y ↦ F(y)/Σₖ F(y)ₖ` sends the compact
  convex set `K = {y : Σ y = 1, yʲ ≥ ε}`, `ε = t_min/(C·t_max)`, into itself, so it has a fixed
  point `y`; then `F(y) = S·y` and `x = √S·y` solves `F(x) = x` (`F` is homogeneous of degree
  `−1`).
* **Uniqueness** (`multilateral_unique_x`, `multilateral_unique`), by a monotonicity argument:
  with `m`, `M` the least and greatest ratios `x'ʲ/xʲ` of two solutions, antitonicity and
  homogeneity of `F` give `mM ≤ 1 ≤ mM`; strict positivity of `t` forces all ratios equal,
  and then `m² = 1`. Neither step uses symmetry of `T`.
* fn 11: with `T ≡ 1` the solution is `P̃ ≡ 1` (`avw_footnote11_unique`). The level of `P̃` is
  pinned down by (5.32): no rescaling `λP̃`, `λ ≠ 1`, of a solution is a solution
  (`multilateral_level_pinned`), so the footnote's "normalization on the absolute level of
  prices" cannot refer to (5.32) itself.
* The Anderson–van Wincoop theorem is therefore not vacuous: for any symmetric positive costs a
  solution exists and the theorem's conclusions hold (`andersonVanWincoop_exists`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Set

variable {ι : Type*} [Fintype ι]

/-- The map `F(x)ʲ = Σᵢ sⁱtⁱʲ/xⁱ` whose fixed points solve (5.32) in `xʲ = (P̃ʲ)^{1−σ}`. -/
noncomputable def multilateralMap (s : ι → ℝ) (t : ι → ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, s i * t i j / x i

/-- (5.32) in the variables `xʲ = (P̃ʲ)^{1−σ}`, `tⁱʲ = (Tⁱʲ)^{1−σ}`: for positive `P̃`, `P̃` solves
(5.32) iff `x` is a fixed point of `multilateralMap`. -/
theorem multilateral_system_iff {s Pt : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ} (hPt : ∀ i, 0 < Pt i)
    (hT : ∀ i j, 0 < T i j) :
    avwSystem s T σ Pt ↔ multilateralMap s (fun i j => T i j ^ (1 - σ))
      (fun j => Pt j ^ (1 - σ)) = fun j => Pt j ^ (1 - σ) := by
  have e : ∀ j, ∑ i, s i * (T i j / Pt i) ^ (1 - σ) =
      multilateralMap s (fun i j => T i j ^ (1 - σ)) (fun j => Pt j ^ (1 - σ)) j := by
    intro j
    refine sum_congr rfl fun i _ => ?_
    rw [div_rpow (hT i j).le (hPt i).le, mul_div_assoc]
  constructor
  · intro h
    funext j
    rw [← e j, ← h j]
  · intro h j
    rw [e j, h]

/-- Positive lower and upper bounds for a positive function on a nonempty finite type. -/
theorem multilateral_bounds {κ : Type*} [Finite κ] [Nonempty κ] {f : κ → ℝ}
    (hf : ∀ k, 0 < f k) : ∃ m M, 0 < m ∧ m ≤ M ∧ ∀ k, m ≤ f k ∧ f k ≤ M := by
  have := Fintype.ofFinite κ
  obtain ⟨k0, -, hk0⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨k1, -, hk1⟩ := exists_max_image univ f univ_nonempty
  exact ⟨f k0, f k1, hf k0, hk0 k1 (mem_univ _), fun k =>
    ⟨hk0 k (mem_univ _), hk1 k (mem_univ _)⟩⟩

/-- **Existence for (5.32)** in the variables `x`: if all `sⁱ > 0` and `tⁱʲ > 0`, then
`xʲ = Σᵢ sⁱtⁱʲ/xⁱ` has a positive solution. Proof by Brouwer's fixed-point theorem on a
compact convex set of normalised vectors. -/
theorem multilateral_exists_x [Nonempty ι] {s : ι → ℝ} {t : ι → ι → ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i j, 0 < t i j) : ∃ x : ι → ℝ, (∀ j, 0 < x j) ∧ multilateralMap s t x = x := by
  obtain ⟨m, M, hm, hmM, hb⟩ := multilateral_bounds (f := fun p : ι × ι => t p.1 p.2)
    (fun p => ht p.1 p.2)
  set C : ℝ := (Fintype.card ι : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have hMpos : 0 < M := lt_of_lt_of_le hm hmM
  set ε : ℝ := m / (C * M) with hε
  have hεpos : 0 < ε := div_pos hm (mul_pos hCpos hMpos)
  set K : Set (ι → ℝ) := {y | (∀ j, ε ≤ y j) ∧ ∑ j, y j = 1} with hK
  set G : (ι → ℝ) → ι → ℝ := fun y j =>
    multilateralMap s t y j / ∑ k, multilateralMap s t y k with hG
  -- facts on `K`
  have hpos : ∀ y ∈ K, ∀ i, 0 < y i := fun y hy i => lt_of_lt_of_le hεpos (hy.1 i)
  have hA : ∀ y ∈ K, 0 < ∑ i, s i / y i := fun y hy =>
    sum_pos (fun i _ => div_pos (hs i) (hpos y hy i)) univ_nonempty
  have hFlow : ∀ y ∈ K, ∀ j, m * ∑ i, s i / y i ≤ multilateralMap s t y j := by
    intro y hy j
    rw [multilateralMap, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : 0 < s i / y i := div_pos (hs i) (hpos y hy i)
    have h2 := (hb (i, j)).1
    rw [show s i * t i j / y i = t i j * (s i / y i) by ring]
    exact mul_le_mul_of_nonneg_right h2 h1.le
  have hFup : ∀ y ∈ K, ∀ j, multilateralMap s t y j ≤ M * ∑ i, s i / y i := by
    intro y hy j
    rw [multilateralMap, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : 0 < s i / y i := div_pos (hs i) (hpos y hy i)
    have h2 := (hb (i, j)).2
    rw [show s i * t i j / y i = t i j * (s i / y i) by ring]
    exact mul_le_mul_of_nonneg_right h2 h1.le
  have hFpos : ∀ y ∈ K, ∀ j, 0 < multilateralMap s t y j := fun y hy j =>
    lt_of_lt_of_le (mul_pos hm (hA y hy)) (hFlow y hy j)
  have hSpos : ∀ y ∈ K, 0 < ∑ k, multilateralMap s t y k := fun y hy =>
    sum_pos (fun k _ => hFpos y hy k) univ_nonempty
  have hSup : ∀ y ∈ K, ∑ k, multilateralMap s t y k ≤ C * (M * ∑ i, s i / y i) := by
    intro y hy
    calc ∑ k, multilateralMap s t y k ≤ ∑ _k : ι, M * ∑ i, s i / y i :=
          sum_le_sum fun k _ => hFup y hy k
      _ = C * (M * ∑ i, s i / y i) := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- Brouwer's hypotheses
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · have e : {y : ι → ℝ | ∀ j, ε ≤ y j} = ⋂ j, {y | ε ≤ y j} := by
          ext y
          simp [Set.mem_iInter]
        change IsClosed {y : ι → ℝ | ∀ j, ε ≤ y j}
        rw [e]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j)
          continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have h0 : ∀ k, 0 ≤ y k := fun k => (hpos y hy k).le
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 j), ← hy.2]
      exact single_le_sum (fun k _ => h0 k) (mem_univ j)
  have hKconv : Convex ℝ K := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hy.1 j, hz.1 j]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hy.2, hz.2]
      linarith
  have hKne : K.Nonempty := by
    refine ⟨fun _ => 1 / C, fun j => ?_, ?_⟩
    · rw [hε]
      rw [div_le_div_iff₀ (mul_pos hCpos hMpos) hCpos]
      nlinarith
    · rw [sum_const, card_univ, nsmul_eq_mul, ← hC]
      field_simp
  have hGc : ContinuousOn G K := by
    have hFc : ∀ j, ContinuousOn (fun y => multilateralMap s t y j) K := by
      intro j
      exact continuousOn_finsetSum _ fun i _ =>
        continuousOn_const.div (continuous_apply i).continuousOn fun y hy => (hpos y hy i).ne'
    refine continuousOn_pi.mpr fun j => ?_
    exact (hFc j).div (continuousOn_finsetSum _ fun k _ => hFc k) fun y hy => (hSpos y hy).ne'
  have hGm : MapsTo G K K := by
    intro y hy
    refine ⟨fun j => ?_, ?_⟩
    · change ε ≤ multilateralMap s t y j / ∑ k, multilateralMap s t y k
      rw [le_div_iff₀ (hSpos y hy), hε]
      have h1 := hSup y hy
      have h2 := hFlow y hy j
      have hA' := hA y hy
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hCpos hMpos)]
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hCpos hMpos).le
      have h4 := mul_le_mul_of_nonneg_left h1 hm.le
      nlinarith
    · change ∑ j, multilateralMap s t y j / ∑ k, multilateralMap s t y k = 1
      rw [← sum_div, div_self (hSpos y hy).ne']
  obtain ⟨y, hyK, hy⟩ := LeanEconomics.FixedPoint.brouwer hKc hKconv hKne hGc hGm
  -- rescale the normalised fixed point
  set S := ∑ k, multilateralMap s t y k with hS
  have hS0 : 0 < S := hSpos y hyK
  have hFy : ∀ j, multilateralMap s t y j = S * y j := by
    intro j
    have := congrFun hy j
    simp only [hG] at this
    have hS' : (∑ k, multilateralMap s t y k) = S := rfl
    rw [← this, hS']
    field_simp
  set lam := Real.sqrt S with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hS0
  have hlam2 : lam * lam = S := Real.mul_self_sqrt hS0.le
  refine ⟨fun j => lam * y j, fun j => mul_pos hlam0 (hpos y hyK j), ?_⟩
  funext j
  have e : multilateralMap s t (fun j => lam * y j) j = multilateralMap s t y j / lam := by
    simp only [multilateralMap]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := (hpos y hyK i).ne'
    field_simp
  rw [e, hFy j, ← hlam2]
  field_simp

/-- **Uniqueness for (5.32)** in the variables `x`: if all `sⁱ, tⁱʲ > 0`, the positive solution of
`xʲ = Σᵢ sⁱtⁱʲ/xⁱ` is unique. -/
theorem multilateral_unique_x [Nonempty ι] {s : ι → ℝ} {t : ι → ι → ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i j, 0 < t i j) {x x' : ι → ℝ} (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j)
    (hF : multilateralMap s t x = x) (hF' : multilateralMap s t x' = x') : x = x' := by
  set r : ι → ℝ := fun j => x' j / x j with hr
  obtain ⟨k, -, hk⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨l, -, hl⟩ := exists_max_image univ r univ_nonempty
  set m := r k with hm
  set M := r l with hM
  have hm0 : 0 < m := div_pos (hx' k) (hx k)
  have hM0 : 0 < M := div_pos (hx' l) (hx l)
  have hlow : ∀ i, m * x i ≤ x' i := fun i => by
    have := hk i (mem_univ _)
    rw [hr] at this
    simp only at this
    rwa [le_div_iff₀ (hx i)] at this
  have hup : ∀ i, x' i ≤ M * x i := fun i => by
    have := hl i (mem_univ _)
    rw [hr] at this
    simp only at this
    rwa [div_le_iff₀ (hx i)] at this
  have hxl : x' l = M * x l := by
    rw [hM, hr]
    simp only
    field_simp [(hx l).ne']
  have hxk : x' k = m * x k := by
    rw [hm, hr]
    simp only
    field_simp [(hx k).ne']
  -- the map evaluated at a scaled point
  have hscale : ∀ (c : ℝ), 0 < c → ∀ j, ∑ i, s i * t i j / (c * x i) = x j / c := by
    intro c hc j
    have := congrFun hF j
    simp only [multilateralMap] at this
    rw [← this, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have := (hx i).ne'
    field_simp
  have hterm : ∀ i j, 0 < s i * t i j := fun i j => mul_pos (hs i) (ht i j)
  -- `M m ≤ 1`
  have h1 : x' l ≤ x l / m := by
    have := congrFun hF' l
    simp only [multilateralMap] at this
    rw [← this, ← hscale m hm0 l]
    exact sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (hterm i l).le (mul_pos hm0 (hx i)) (hlow i)
  -- `M m ≥ 1`
  have h2 : x k / M ≤ x' k := by
    have := congrFun hF' k
    simp only [multilateralMap] at this
    rw [← this, ← hscale M hM0 k]
    exact sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (hterm i k).le (hx' i) (hup i)
  have hMm1 : M * m ≤ 1 := by
    rw [hxl, le_div_iff₀ hm0] at h1
    nlinarith [hx l]
  have hMm2 : 1 ≤ M * m := by
    rw [hxk, div_le_iff₀ hM0] at h2
    nlinarith [hx k]
  -- all ratios equal `m`
  have hall : ∀ i, x' i = m * x i := by
    by_contra hne
    obtain ⟨i0, hi0⟩ := not_forall.mp hne
    have hlt : m * x i0 < x' i0 := lt_of_le_of_ne (hlow i0) (Ne.symm hi0)
    have h3 : x' l < x l / m := by
      have := congrFun hF' l
      simp only [multilateralMap] at this
      rw [← this, ← hscale m hm0 l]
      exact sum_lt_sum (fun i _ =>
        div_le_div_of_nonneg_left (hterm i l).le (mul_pos hm0 (hx i)) (hlow i))
        ⟨i0, mem_univ _, div_lt_div_of_pos_left (hterm i0 l) (mul_pos hm0 (hx i0)) hlt⟩
    rw [hxl, lt_div_iff₀ hm0] at h3
    nlinarith [hx l]
  have hMm : M = m := by
    have := hall l
    rw [hxl] at this
    exact mul_right_cancel₀ (hx l).ne' this
  have hm1 : m = 1 := by
    rw [hMm] at hMm1 hMm2
    nlinarith
  funext i
  rw [hall i, hm1, one_mul]

/-- **Existence of multilateral resistance** (Feenstra, (5.32), p. 157; assumed in the text):
for shares `sⁱ > 0`, trade costs `Tⁱʲ > 0` and `σ ≠ 1`, (5.32) has a solution `P̃ > 0`.
Symmetry of `T` is not needed. -/
theorem multilateral_exists [Nonempty ι] {s : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hT : ∀ i j, 0 < T i j) (hσ : σ ≠ 1) :
    ∃ Pt : ι → ℝ, (∀ i, 0 < Pt i) ∧ avwSystem s T σ Pt := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  obtain ⟨x, hx, hFx⟩ := multilateral_exists_x (t := fun i j => T i j ^ (1 - σ)) hs
    (fun i j => rpow_pos_of_pos (hT i j) _)
  refine ⟨fun j => x j ^ (1 - σ)⁻¹, fun j => rpow_pos_of_pos (hx j) _, ?_⟩
  rw [multilateral_system_iff (fun j => rpow_pos_of_pos (hx j) _) hT]
  have e : (fun j => (x j ^ (1 - σ)⁻¹) ^ (1 - σ)) = x := by
    funext j
    exact rpow_inv_rpow (hx j).le h1
  simp only [e]
  exact hFx

/-- **Uniqueness of multilateral resistance** (Feenstra, (5.32), p. 157): for `sⁱ, Tⁱʲ > 0`
and `σ ≠ 1`, (5.32) has at most one positive solution. -/
theorem multilateral_unique [Nonempty ι] {s : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hT : ∀ i j, 0 < T i j) (hσ : σ ≠ 1) {Pt Pt' : ι → ℝ}
    (hPt : ∀ i, 0 < Pt i) (hPt' : ∀ i, 0 < Pt' i) (h : avwSystem s T σ Pt)
    (h' : avwSystem s T σ Pt') : Pt = Pt' := by
  have e := multilateral_unique_x (t := fun i j => T i j ^ (1 - σ)) hs
    (fun i j => rpow_pos_of_pos (hT i j) _) (fun j => rpow_pos_of_pos (hPt j) _)
    (fun j => rpow_pos_of_pos (hPt' j) _) ((multilateral_system_iff hPt hT).1 h)
    ((multilateral_system_iff hPt' hT).1 h')
  funext j
  exact avw_rpow_inj (hPt j) (hPt' j) hσ (congrFun e j)

/-- Feenstra, fn 11, p. 158: with `Tⁱʲ = 1` for all `i, j` and shares summing to one, the
solution of (5.32) is `P̃ⁱ = 1` for all `i`. -/
theorem avw_footnote11_unique [Nonempty ι] {s : ι → ℝ} {σ : ℝ} (hs : ∀ i, 0 < s i)
    (hsum : ∑ i, s i = 1) (hσ : σ ≠ 1) {Pt : ι → ℝ} (hPt : ∀ i, 0 < Pt i)
    (h : avwSystem s (fun _ _ => 1) σ Pt) : Pt = fun _ => 1 :=
  multilateral_unique hs (fun _ _ => one_pos) hσ hPt (fun _ => one_pos) h
    (avw_footnote11_one hsum)

/-- Feenstra, fn 11, p. 158: (5.32) pins down the level of `P̃`: if `P̃` solves it, no rescaling
`λP̃` with `λ > 0`, `λ ≠ 1` does. -/
theorem multilateral_level_pinned [Nonempty ι] {s : ι → ℝ} {T : ι → ι → ℝ} {σ : ℝ}
    (hs : ∀ i, 0 < s i) (hT : ∀ i j, 0 < T i j) (hσ : σ ≠ 1) {Pt : ι → ℝ}
    (hPt : ∀ i, 0 < Pt i) (h : avwSystem s T σ Pt) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) : ¬ avwSystem s T σ (fun i => lam * Pt i) := by
  intro h'
  have e := multilateral_unique hs hT hσ hPt (fun i => mul_pos hlam (hPt i)) h h'
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have := congrFun e i
  apply hlam1
  have hP := (hPt i).ne'
  field_simp at this
  linarith

/-- The Anderson–van Wincoop theorem is not vacuous: for symmetric `Tⁱʲ = Tʲⁱ > 0`, shares
`sⁱ > 0`, `Nⁱ > 0`, `Yʷ > 0` and `σ ≠ 1`, there is a (unique) `P̃ > 0` solving (5.32), and with
the prices (5.31) the price indexes equal `P̃` and the goods markets (5.30) clear. -/
theorem andersonVanWincoop_exists [Nonempty ι] {s N : ι → ℝ} {T : ι → ι → ℝ} {σ Yw : ℝ}
    (hs : ∀ i, 0 < s i) (hN : ∀ i, 0 < N i) (hT : ∀ i j, 0 < T i j)
    (hsym : ∀ i j, T i j = T j i) (hσ : σ ≠ 1) (hw : 0 < Yw) :
    ∃ Pt : ι → ℝ, (∀ i, 0 < Pt i) ∧ avwSystem s T σ Pt ∧
      (∀ Pt' : ι → ℝ, (∀ i, 0 < Pt' i) → avwSystem s T σ Pt' → Pt' = Pt) ∧
      (∀ j, borderPriceIndex N (fun i => T i j * avwPrice s N Pt σ i) σ = Pt j) ∧
      ∀ i, N i * avwPrice s N Pt σ i *
          ∑ j, borderDemand N (fun k => T k j * avwPrice s N Pt σ k) σ (s j * Yw) i * T i j =
        s i * Yw := by
  obtain ⟨Pt, hPt, hsol⟩ := multilateral_exists hs hT hσ
  exact ⟨Pt, hPt, hsol, fun Pt' hPt' h' => multilateral_unique hs hT hσ hPt' hPt h' hsol,
    andersonVanWincoop hs hN hPt hT hsym hσ hw hsol⟩

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The home market effect

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 163–165, (5.40)–(5.47), fn 16,
and the Krugman (1980) theorem. Wages are one; a share `φ` of income `Lʲ` is spent on the
differentiated good; prices `pⁱʲ` are fixed.

* fn 16: with `U = c₀^{1−φ}(Σᵢ Nⁱcᵢ^{(σ−1)/σ})^{φσ/(σ−1)}`, the consumer spends `(1−φ)L` on the
  homogeneous good and `φL` on the differentiated goods, demanding (5.40)
  `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}φLʲ/Pʲ` (`homeMarket_footnote16`, from `equation_5_24`, `equation_5_25`
  and the weighted AM–GM inequality).
* (5.42): if every `cⁱʲ` stays fixed, `(σ−1)P̂ʲ + L̂ʲ = 0`, where `ẑ = d ln z`
  (`equation_5_42`).
* (5.43): `P̂ʲ = (1/(1−σ)) Σᵢ N̂ⁱφⁱʲ`, `φⁱʲ = Nⁱ(pⁱʲ/Pʲ)^{1−σ}` (`equation_5_43`); hence (5.44)
  `L̂ʲ = Σᵢ N̂ⁱφⁱʲ` (`equation_5_44`).
* (5.45)–(5.47), two countries: `|Φ| = φ¹¹ − φ¹² = φ²² − φ²¹ > 0` (`equation_5_46`), the
  solution (`equation_5_45`) and `N̂¹ > L̂¹ > 0 > N̂²` when only country 1 grows (`equation_5_47`).
* Invertibility of `Φ` (p. 164, "for example if `φⁱⁱ > φⁱʲ`"): true for two and for three
  countries (`homeMarket_det_pos_two`, `homeMarket_det_pos_three`), **false for four or more**: an
  explicit positive, column-stochastic `4 × 4` matrix with each `φⁱⁱ` the strict maximum of its
  row and `det Φ = 0` (`homeMarket_invertible_printed_false`), extended to every `C = 4 + m`
  (`homeMarket_singular_of_four_le`).
* **Krugman (1980) theorem** (p. 165): starting from symmetry, when country 1 grows it produces
  more products than country 2 and becomes a net exporter of the differentiated good,
  `X¹² > X²¹` (`krugman1980`). The text's "`X²¹ > X¹²`" is the wrong way round
  (`krugman1980_netExporter_printed_false`); a concrete instance (`krugman1980_example`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Filter Topology Matrix

/-! ### fn 16 and (5.40) -/

/-- The weighted AM–GM step: for `0 < φ < 1`, `0 ≤ E ≤ L`,
`(L − E)^{1−φ}E^φ ≤ ((1−φ)L)^{1−φ}(φL)^φ`. -/
theorem homeMarket_amgm {φ L E : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hE : 0 ≤ E) (hEL : E ≤ L) :
    (L - E) ^ (1 - φ) * E ^ φ ≤ ((1 - φ) * L) ^ (1 - φ) * (φ * L) ^ φ := by
  have h1 : 0 < 1 - φ := by linarith
  have hL : 0 ≤ L := le_trans hE hEL
  have hLE : 0 ≤ L - E := sub_nonneg.2 hEL
  have key := geom_mean_le_arith_mean2_weighted (p₁ := (L - E) / (1 - φ)) (p₂ := E / φ) h1.le
    hφ0.le (div_nonneg hLE h1.le) (div_nonneg hE hφ0.le) (by ring : (1 - φ) + φ = 1)
  rw [div_rpow hLE h1.le, div_rpow hE hφ0.le] at key
  have e1 : (1 - φ) * ((L - E) / (1 - φ)) + φ * (E / φ) = L := by field_simp; ring
  rw [e1] at key
  have ha : 0 < (1 - φ) ^ (1 - φ) := rpow_pos_of_pos h1 _
  have hb : 0 < φ ^ φ := rpow_pos_of_pos hφ0 _
  have e2 : ((1 - φ) * L) ^ (1 - φ) * (φ * L) ^ φ = (1 - φ) ^ (1 - φ) * φ ^ φ * L := by
    rw [mul_rpow h1.le hL, mul_rpow hφ0.le hL]
    have : L ^ (1 - φ) * L ^ φ = L := by
      rcases hL.lt_or_eq with hL' | hL'
      · rw [← rpow_add hL']; simp
      · rw [← hL', zero_rpow h1.ne', zero_mul]
    calc (1 - φ) ^ (1 - φ) * L ^ (1 - φ) * (φ ^ φ * L ^ φ) =
        (1 - φ) ^ (1 - φ) * φ ^ φ * (L ^ (1 - φ) * L ^ φ) := by ring
      _ = _ := by rw [this]
  rw [e2]
  have key' := mul_le_mul_of_nonneg_left key (mul_pos ha hb).le
  calc (L - E) ^ (1 - φ) * E ^ φ =
      (1 - φ) ^ (1 - φ) * φ ^ φ *
        ((L - E) ^ (1 - φ) / (1 - φ) ^ (1 - φ) * (E ^ φ / φ ^ φ)) := by field_simp
    _ ≤ _ := key'

/-- Feenstra, fn 16 and (5.40), p. 163: with utility
`U = c₀^{1−φ}(Σᵢ Nⁱcᵢ^{(σ−1)/σ})^{φσ/(σ−1)}`, income `L` (wage one, the homogeneous good the
numeraire) and `0 < φ < 1`, `σ > 1`, the bundle `c₀ = (1−φ)L`, `cᵢ = (pᵢ/P)^{−σ}φL/P` (the CES
demands (5.24) at expenditure `φL`) maximises `U` over all nonnegative bundles with
`c₀ + Σᵢ Nⁱpᵢcᵢ ≤ L`; it spends exactly the share `φ` on the differentiated goods. -/
theorem homeMarket_footnote16 {ι : Type*} [Fintype ι] [Nonempty ι] {N p : ι → ℝ}
    {σ φ L : ℝ} (hN : ∀ i, 0 < N i) (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hL : 0 < L) (c₀ : ℝ) (c : ι → ℝ) (hc₀ : 0 ≤ c₀) (hc : ∀ i, 0 ≤ c i)
    (hbud : c₀ + ∑ i, N i * p i * c i ≤ L) :
    c₀ ^ (1 - φ) * (∑ i, N i * c i ^ ((σ - 1) / σ)) ^ (φ * σ / (σ - 1)) ≤
        ((1 - φ) * L) ^ (1 - φ) *
          (∑ i, N i * borderDemand N p σ (φ * L) i ^ ((σ - 1) / σ)) ^ (φ * σ / (σ - 1)) ∧
      (1 - φ) * L + ∑ i, N i * p i * borderDemand N p σ (φ * L) i = L ∧
      ∑ i, N i * p i * borderDemand N p σ (φ * L) i = φ * L := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ ≠ 1 := ne_of_gt hσ
  have h1φ : 0 < 1 - φ := by linarith
  set ρ := (σ - 1) / σ with hρ
  set e := φ * σ / (σ - 1) with he
  have hρ0 : 0 < ρ := div_pos (by linarith) hσ0
  have he0 : 0 < e := div_pos (mul_pos hφ0 hσ0) (by linarith)
  have hρe : ρ * e = φ := by rw [hρ, he]; field_simp
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  set P := borderPriceIndex N p σ with hPdef
  have hbudget := border_demand_budget (φ * L) hN hp hσ1
  refine ⟨?_, by rw [hbudget]; ring, hbudget⟩
  set E := ∑ i, N i * p i * c i with hE
  have hE0 : 0 ≤ E := sum_nonneg fun i _ => mul_nonneg (mul_pos (hN i) (hp i)).le (hc i)
  have hEL : E ≤ L := by linarith
  -- the CES subutility is at most `(E/P)^ρ`, so its `e`-th power is at most `(E/P)^φ`
  have hV0 : 0 ≤ ∑ i, N i * c i ^ ρ := sum_nonneg fun i _ =>
    mul_nonneg (hN i).le (rpow_nonneg (hc i) _)
  have hV : (∑ i, N i * c i ^ ρ) ^ e ≤ (E / P) ^ φ := by
    rcases hE0.lt_or_eq with hEpos | hEzero
    · have h24 := equation_5_24 hN hp hσ hEpos c hc le_rfl
      rw [equation_5_25 hN hp hσ0.ne' hσ1 hEpos] at h24
      calc (∑ i, N i * c i ^ ρ) ^ e ≤ ((E / P) ^ ρ) ^ e := rpow_le_rpow hV0 h24 he0.le
        _ = (E / P) ^ φ := by rw [← rpow_mul (div_pos hEpos hP).le, hρe]
    · have hci : ∀ i, c i = 0 := by
        intro i
        have hz := (sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (mul_pos (hN k) (hp k)).le (hc k)).1 hEzero.symm i (mem_univ i)
        rcases mul_eq_zero.1 hz with h | h
        · exact absurd h (mul_pos (hN i) (hp i)).ne'
        · exact h
      have : ∑ i, N i * c i ^ ρ = 0 := by simp [hci, zero_rpow hρ0.ne']
      rw [this, zero_rpow he0.ne']
      exact rpow_nonneg (div_nonneg hE0 hP.le) _
  have hc0' : c₀ ^ (1 - φ) ≤ (L - E) ^ (1 - φ) :=
    rpow_le_rpow hc₀ (by linarith) h1φ.le
  have hopt : (∑ i, N i * borderDemand N p σ (φ * L) i ^ ρ) ^ e = (φ * L / P) ^ φ := by
    rw [equation_5_25 hN hp hσ0.ne' hσ1 (mul_pos hφ0 hL), ← rpow_mul
      (div_pos (mul_pos hφ0 hL) hP).le, hρe]
  rw [hopt]
  have hPφ : 0 < P ^ φ := rpow_pos_of_pos hP _
  calc c₀ ^ (1 - φ) * (∑ i, N i * c i ^ ρ) ^ e ≤ (L - E) ^ (1 - φ) * (E / P) ^ φ :=
        mul_le_mul hc0' hV (rpow_nonneg hV0 _) (rpow_nonneg (by linarith) _)
    _ = (L - E) ^ (1 - φ) * E ^ φ / P ^ φ := by rw [div_rpow hE0 hP.le]; ring
    _ ≤ ((1 - φ) * L) ^ (1 - φ) * (φ * L) ^ φ / P ^ φ :=
        div_le_div_of_nonneg_right (homeMarket_amgm hφ0 hφ1 hE0 hEL) hPφ.le
    _ = ((1 - φ) * L) ^ (1 - φ) * (φ * L / P) ^ φ := by
        rw [div_rpow (mul_pos hφ0 hL).le hP.le]; ring

/-! ### (5.42)–(5.44): log-differentiation -/

/-- Feenstra, (5.42), p. 164: along a path `t ↦ (Lʲ(t), Pʲ(t))` of positive values, if the
demand (5.40) `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}φLʲ/Pʲ` stays fixed, then the log-derivatives `L̂ = (ln L)'`,
`P̂ = (ln P)'` satisfy `0 = (σ−1)P̂ʲ + L̂ʲ`, i.e. `P̂ʲ = −L̂ʲ/(σ−1)` for `σ ≠ 1`. -/
theorem equation_5_42 {L P : ℝ → ℝ} {p φ σ c t₀ Lhat Phat : ℝ} (hp : 0 < p) (hφ : 0 < φ)
    (hL : ∀ t, 0 < L t) (hP : ∀ t, 0 < P t) (hc : ∀ t, (p / P t) ^ (-σ) * (φ * L t / P t) = c)
    (hLd : HasDerivAt (fun t => log (L t)) Lhat t₀)
    (hPd : HasDerivAt (fun t => log (P t)) Phat t₀) (hσ : σ ≠ 1) :
    0 = (σ - 1) * Phat + Lhat ∧ Phat = -Lhat / (σ - 1) := by
  have e : ∀ t, log ((p / P t) ^ (-σ) * (φ * L t / P t)) =
      -σ * log p + log φ + log (L t) + (σ - 1) * log (P t) := by
    intro t
    have hq : 0 < p / P t := div_pos hp (hP t)
    rw [log_mul (rpow_pos_of_pos hq _).ne' (div_pos (mul_pos hφ (hL t)) (hP t)).ne',
      log_rpow hq, log_div hp.ne' (hP t).ne', log_div (mul_pos hφ (hL t)).ne' (hP t).ne',
      log_mul hφ.ne' (hL t).ne']
    ring
  have hd1 : HasDerivAt (fun t => -σ * log p + log φ + log (L t) + (σ - 1) * log (P t))
      (Lhat + (σ - 1) * Phat) t₀ := by
    have := ((hasDerivAt_const t₀ (-σ * log p + log φ)).add hLd).add (hPd.const_mul (σ - 1))
    convert this using 1
    ring
  have hd2 : HasDerivAt (fun t => -σ * log p + log φ + log (L t) + (σ - 1) * log (P t)) 0 t₀ := by
    have h : (fun t => -σ * log p + log φ + log (L t) + (σ - 1) * log (P t)) = fun _ => log c := by
      funext t
      rw [← e t, hc t]
    rw [h]
    exact hasDerivAt_const t₀ _
  have h0 := hd1.unique hd2
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ
  refine ⟨by linarith, ?_⟩
  field_simp
  linarith

/-- Feenstra, (5.43), p. 164: with prices `pⁱʲ > 0` fixed and the numbers of products `Nⁱ(t) > 0`
moving with derivatives `Ṅⁱ`, the log-derivative of the price index (5.25) is
`P̂ʲ = (1/(1−σ)) Σᵢ N̂ⁱφⁱʲ` with `N̂ⁱ = Ṅⁱ/Nⁱ` and shares `φⁱʲ = Nⁱ(pⁱʲ/Pʲ)^{1−σ}` (which sum to
one, `border_weights_sum`). (The text's `φⁱʲ = Nⁱʲ(⋯)` is a misprint for `Nⁱ`.) -/
theorem equation_5_43 {ι : Type*} [Fintype ι] [Nonempty ι] {N : ℝ → ι → ℝ} {N' p : ι → ℝ}
    {σ t₀ : ℝ} (hN : ∀ t i, 0 < N t i) (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1)
    (hNd : ∀ i, HasDerivAt (fun t => N t i) (N' i) t₀) :
    HasDerivAt (fun t => log (borderPriceIndex (N t) p σ))
      (1 / (1 - σ) * ∑ i, N' i / N t₀ i *
        (N t₀ i * (p i / borderPriceIndex (N t₀) p σ) ^ (1 - σ))) t₀ := by
  have hS : ∀ t, 0 < ∑ i, N t i * p i ^ (1 - σ) := fun t =>
    sum_pos (fun i _ => mul_pos (hN t i) (rpow_pos_of_pos (hp i) _)) univ_nonempty
  have e : (fun t => log (borderPriceIndex (N t) p σ)) =
      fun t => 1 / (1 - σ) * log (∑ i, N t i * p i ^ (1 - σ)) := by
    funext t
    rw [borderPriceIndex, log_rpow (hS t)]
  rw [e]
  have hsum : HasDerivAt (fun t => ∑ i, N t i * p i ^ (1 - σ)) (∑ i, N' i * p i ^ (1 - σ)) t₀ :=
    HasDerivAt.fun_sum fun i _ => (hNd i).mul_const _
  have hlog := (hsum.log (hS t₀).ne').const_mul (1 / (1 - σ))
  convert hlog using 2
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hP := borderPriceIndex_pos (σ := σ) (hN t₀) hp
  have hPr := borderPriceIndex_rpow (hN t₀) hp hσ
  rw [div_rpow (hp i).le hP.le, hPr]
  have := (hN t₀ i).ne'
  have := (hS t₀).ne'
  field_simp

/-- Feenstra, (5.44), p. 164: combining (5.42) and (5.43), `L̂ʲ = Σᵢ N̂ⁱφⁱʲ`. -/
theorem equation_5_44 {ι : Type*} [Fintype ι] {Nhat φ : ι → ℝ} {σ Lhat Phat : ℝ}
    (hσ : σ ≠ 1) (h42 : 0 = (σ - 1) * Phat + Lhat)
    (h43 : Phat = 1 / (1 - σ) * ∑ i, Nhat i * φ i) : Lhat = ∑ i, Nhat i * φ i := by
  have hs : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  rw [h43] at h42
  field_simp at h42
  have h0 : (1 - σ) * (Lhat - ∑ i, Nhat i * φ i) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hs
  · linarith

/-! ### (5.45)–(5.47): two countries -/

/-- Feenstra, (5.46), p. 165: if the columns of the `2 × 2` share matrix sum to one,
`|Φ| = φ¹¹φ²² − φ¹²φ²¹ = φ¹¹ − φ¹² = φ²² − φ²¹`. -/
theorem equation_5_46 {a b c d : ℝ} (h1 : a + c = 1) (h2 : b + d = 1) :
    a * d - b * c = a - b ∧ a * d - b * c = d - c := by
  constructor <;> [skip; skip] <;>
  · have hc : c = 1 - a := by linarith
    have hd : d = 1 - b := by linarith
    subst hc hd
    ring

/-- Feenstra, p. 165: for two countries with columns of `Φ` summing to one, the determinant is
positive under `φⁱⁱ > φⁱʲ` (either row condition suffices). -/
theorem homeMarket_det_pos_two (Φ : Matrix (Fin 2) (Fin 2) ℝ) (hcol : ∀ j, ∑ i, Φ i j = 1)
    (hrow : Φ 0 1 < Φ 0 0) : 0 < Φ.det := by
  have h0 := hcol 0
  have h1 := hcol 1
  simp only [Fin.sum_univ_two] at h0 h1
  rw [det_fin_two, (equation_5_46 h0 h1).1]
  linarith

/-- Feenstra, (5.45), p. 164: for two countries with `|Φ| ≠ 0`, `(N̂¹, N̂²)Φ = (L̂¹, L̂²)` iff
`(N̂¹, N̂²) = (L̂¹, L̂²) adj(Φ)/|Φ|`, i.e.
`N̂¹ = (L̂¹φ²² − L̂²φ²¹)/|Φ|`, `N̂² = (−L̂¹φ¹² + L̂²φ¹¹)/|Φ|`. -/
theorem equation_5_45 {a b c d N1 N2 L1 L2 : ℝ} (hD : a * d - b * c ≠ 0) :
    (N1 * a + N2 * c = L1 ∧ N1 * b + N2 * d = L2) ↔
      (N1 = (L1 * d - L2 * c) / (a * d - b * c) ∧
        N2 = (-(L1 * b) + L2 * a) / (a * d - b * c)) := by
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩ <;> rw [eq_div_iff hD]
    · linear_combination d * e1 - c * e2
    · linear_combination -b * e1 + a * e2
  · rintro ⟨e1, e2⟩
    rw [e1, e2]
    constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hD] <;> ring

/-- Feenstra, (5.47), p. 165: two countries, columns of `Φ` summing to one, positive shares and
`φ¹¹ > φ¹²`; if only country 1 grows (`L̂¹ > 0`, `L̂² = 0`) then
`N̂¹ = φ²²L̂¹/(φ²² − φ²¹) > L̂¹ > 0` and `N̂² = −φ¹²L̂¹/|Φ| < 0`. -/
theorem equation_5_47 {a b c d N1 N2 L1 : ℝ} (h1 : a + c = 1) (h2 : b + d = 1) (hb : 0 < b)
    (hc : 0 < c) (hab : b < a) (hL : 0 < L1)
    (h44 : N1 * a + N2 * c = L1 ∧ N1 * b + N2 * d = 0) :
    N1 = d * L1 / (d - c) ∧ L1 < N1 ∧ N2 = -b * L1 / (a * d - b * c) ∧ N2 < 0 := by
  obtain ⟨hD1, hD2⟩ := equation_5_46 h1 h2
  have hdet : 0 < a * d - b * c := by rw [hD1]; linarith
  obtain ⟨e1, e2⟩ := (equation_5_45 hdet.ne').1 h44
  have hdc : 0 < d - c := by rw [← hD2]; exact hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, hD2]; ring
  · rw [e1, hD2, lt_div_iff₀ hdc, zero_mul, sub_zero]
    nlinarith
  · rw [e2]; ring
  · rw [e2, zero_mul, add_zero]
    exact div_neg_of_neg_of_pos (by nlinarith) hdet

/-! ### Invertibility of `Φ` -/

/-- Feenstra, p. 164, true for three countries: if the columns of `Φ` sum to one and each `φⁱⁱ`
strictly exceeds the other entries of its row, `det Φ > 0`. (With the last row replaced by the
column sums, `det Φ = (φ¹¹ − φ¹³)(φ²² − φ²³) − (φ¹² − φ¹³)(φ²¹ − φ²³)`.) -/
theorem homeMarket_det_pos_three (Φ : Matrix (Fin 3) (Fin 3) ℝ) (hcol : ∀ j, ∑ i, Φ i j = 1)
    (hrow : ∀ i j, i ≠ j → Φ i j < Φ i i) : 0 < Φ.det := by
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  simp only [Fin.sum_univ_three] at c0 c1 c2
  have r01 := hrow 0 1 (by decide)
  have r02 := hrow 0 2 (by decide)
  have r10 := hrow 1 0 (by decide)
  have r12 := hrow 1 2 (by decide)
  have r20 := hrow 2 0 (by decide)
  have r21 := hrow 2 1 (by decide)
  rw [det_fin_three]
  set a := Φ 0 0
  set b := Φ 0 1
  set c := Φ 0 2
  set d := Φ 1 0
  set e := Φ 1 1
  set f := Φ 1 2
  have hg : Φ 2 0 = 1 - a - d := by linarith
  have hh : Φ 2 1 = 1 - b - e := by linarith
  have hk : Φ 2 2 = 1 - c - f := by linarith
  rw [hg, hh, hk] at *
  have key : a * e * (1 - c - f) - a * f * (1 - b - e) - b * d * (1 - c - f) +
      b * f * (1 - a - d) + c * d * (1 - b - e) - c * e * (1 - a - d) =
      (a - c) * (e - f) - (b - c) * (d - f) := by ring
  rw [key]
  have hA : 0 < a - c := by linarith
  have hB : 0 < e - f := by linarith
  rcases le_or_gt b c with hbc | hbc <;> rcases le_or_gt d f with hdf | hdf
  · -- `b ≤ c`, `d ≤ f`: use the third row
    have h1 : c - b < e - f := by linarith
    have h2 : f - d < a - c := by linarith
    nlinarith [mul_le_mul h1.le h2.le (by linarith : 0 ≤ f - d) hB.le]
  · nlinarith [mul_pos hA hB, mul_nonneg (by linarith : 0 ≤ c - b) (by linarith : 0 ≤ d - f)]
  · nlinarith [mul_pos hA hB, mul_nonneg (by linarith : 0 ≤ b - c) (by linarith : 0 ≤ f - d)]
  · -- `b > c`, `d > f`: use the first two rows
    have h1 : b - c < a - c := by linarith
    have h2 : d - f < e - f := by linarith
    nlinarith [mul_le_mul h1.le h2.le (by linarith : 0 ≤ d - f) hA.le]

/-- The explicit `4 × 4` share matrix of the counterexample (exact rationals): positive, columns
summing to one, each diagonal entry the strict maximum of its row, and singular. -/
noncomputable def homeMarketPhi4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3 / 5, 1 / 10, 1 / 4, 21 / 200;
     1 / 20, 3 / 10, 1 / 4, 29 / 100;
     1 / 10, 3 / 20, 3 / 10, 1 / 10;
     1 / 4, 9 / 20, 1 / 5, 101 / 200]

/-- The kernel vector `(1, 12, −3, −10)` of `homeMarketPhi4` (its entries sum to zero). -/
noncomputable def homeMarketKer4 : Fin 4 → ℝ := ![1, 12, -3, -10]

/-- The properties of `homeMarketPhi4`. -/
theorem homeMarketPhi4_spec :
    (∀ i j, 0 < homeMarketPhi4 i j) ∧ (∀ j, ∑ i, homeMarketPhi4 i j = 1) ∧
      (∀ i j, i ≠ j → homeMarketPhi4 i j < homeMarketPhi4 i i) ∧
      homeMarketPhi4 *ᵥ homeMarketKer4 = 0 ∧ ∑ i, homeMarketKer4 i = 0 ∧
      homeMarketKer4 ≠ 0 ∧ homeMarketPhi4.det = 0 := by
  have hker : homeMarketPhi4 *ᵥ homeMarketKer4 = 0 := by
    funext i
    fin_cases i <;>
      simp [homeMarketPhi4, homeMarketKer4, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hne : homeMarketKer4 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [homeMarketKer4] at this
  refine ⟨fun i j => ?_, fun j => ?_, fun i j hij => ?_, hker, ?_, hne,
    exists_mulVec_eq_zero_iff.1 ⟨_, hne, hker⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num [homeMarketPhi4]
  · fin_cases j <;> norm_num [homeMarketPhi4, Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [homeMarketPhi4]
  · norm_num [homeMarketKer4, Fin.sum_univ_four]

/-- Feenstra, p. 164, false as printed: "`Φ` is invertible, for example if `φⁱⁱ > φⁱʲ` for
`i ≠ j`". For four countries there is a positive share matrix with columns summing to one and
`φⁱⁱ > φⁱʲ` for all `i ≠ j` whose determinant is zero (`homeMarketPhi4`). -/
theorem homeMarket_invertible_printed_false :
    ¬ ∀ Φ : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 < Φ i j) → (∀ j, ∑ i, Φ i j = 1) →
      (∀ i j, i ≠ j → Φ i j < Φ i i) → Φ.det ≠ 0 := by
  intro h
  obtain ⟨hpos, hcol, hrow, -, -, -, hdet⟩ := homeMarketPhi4_spec
  exact h _ hpos hcol hrow hdet

/-- Feenstra, p. 164, false for every number of countries `C = 4 + m ≥ 4`: the matrix
`½·diag(Φ₄, I) + κJ` with `κ = 1/(2C)` (`J` all ones) is positive, has columns summing to one,
each `φⁱⁱ` the strict maximum of its row, and is singular (the kernel vector of `Φ₄`, padded with
zeros, sums to zero and so is killed by `J`). Then (5.44) cannot be solved uniquely for `N̂`. -/
theorem homeMarket_singular_of_four_le (m : ℕ) :
    ∃ Φ : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ, (∀ i j, 0 < Φ i j) ∧
      (∀ j, ∑ i, Φ i j = 1) ∧ (∀ i j, i ≠ j → Φ i j < Φ i i) ∧ Φ.det = 0 := by
  obtain ⟨hpos, hcol, hrow, hker, hsum, hne, -⟩ := homeMarketPhi4_spec
  set κ : ℝ := 1 / (2 * (4 + m)) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  set B : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ := fromBlocks homeMarketPhi4 0 0 1 with hB
  set Φ : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ := fun i j => (1 / 2) * B i j + κ with hΦ
  have hB0 : ∀ i j, 0 ≤ B i j := by
    rintro (a | a) (b | b)
    · exact (hpos a b).le
    · simp [hB]
    · simp [hB]
    · simp only [hB, fromBlocks_apply₂₂, one_apply]
      split_ifs <;> norm_num
  have hBcol : ∀ j, ∑ i, B i j = 1 := by
    rintro (b | b)
    · rw [Fintype.sum_sum_type]
      simp [hB, hcol b]
    · rw [Fintype.sum_sum_type]
      simp [hB, one_apply]
  have hBrow : ∀ i j, i ≠ j → B i j < B i i := by
    rintro (a | a) (b | b) hij
    · exact hrow a b fun h => hij (by rw [h])
    · simpa [hB] using hpos a a
    · simp [hB]
    · have : a ≠ b := fun h => hij (by rw [h])
      simp [hB, one_apply, this]
  refine ⟨Φ, fun i j => by rw [hΦ]; nlinarith [hB0 i j], fun j => ?_, fun i j hij => ?_, ?_⟩
  · simp only [hΦ]
    rw [sum_add_distrib, ← mul_sum, hBcol j, sum_const, card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, hκ]
    push_cast
    field_simp
    ring
  · simp only [hΦ]
    linarith [hBrow i j hij]
  · set w : Fin 4 ⊕ Fin m → ℝ := Sum.elim homeMarketKer4 0 with hw
    have hw0 : w ≠ 0 := by
      intro h
      apply hne
      funext a
      have := congrFun h (Sum.inl a)
      simpa [hw] using this
    have hwsum : ∑ k, w k = 0 := by
      rw [Fintype.sum_sum_type]
      simp [hw, hsum]
    have hBw : B *ᵥ w = 0 := by
      rw [hB, fromBlocks_mulVec]
      funext i
      rcases i with a | a
      · simp [hw, hker]
      · simp [hw]
    refine exists_mulVec_eq_zero_iff.1 ⟨w, hw0, ?_⟩
    funext i
    have h1 := congrFun hBw i
    simp only [mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
    simp only [hΦ, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h1]
    rw [hwsum]
    ring

/-! ### The Krugman (1980) theorem -/

/-- If `f(0) = g(0)` and `g'(0) < f'(0)`, then `g < f` just to the right of `0`. -/
theorem homeMarket_eventually_lt {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (h0 : f 0 = g 0) (hlt : g' < f') :
    ∀ᶠ t in 𝓝[>] 0, g t < f t := by
  have hd : HasDerivWithinAt (fun t => f t - g t) (f' - g') (Set.Ioi 0) 0 :=
    (hf.sub hg).hasDerivWithinAt
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hd
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope (fun t => f t - g t) 0 t :=
    ht.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with t hs htpos
  rw [slope_def_field, h0, sub_self, sub_zero, sub_zero] at hs
  have htp : (0 : ℝ) < t := htpos
  have := (div_pos_iff_of_pos_right htp).1 hs
  linarith

/-- **Krugman (1980) theorem** (Feenstra, p. 165). Two countries start identical: equal numbers of
products `N¹(0) = N²(0) > 0` and equal value per product shipped to the other country,
`p¹²c¹² = p²¹c²¹ = v > 0`, so `X¹² = X²¹` initially. Prices and consumption stay fixed, so
`Xⁱʲ(t) = Nⁱ(t)v`. Country 1 grows (`L̂¹ > 0`, `L̂² = 0`), the share matrix `Φ` has positive
entries, columns summing to one and `φ¹¹ > φ¹²`, and `N̂ⁱ = Ṅⁱ/Nⁱ` solve (5.44). Then
`N̂¹ > L̂¹ > 0 > N̂²`, and for all small `t > 0` the larger country produces more products,
`N²(t) < N¹(t)`, and is a net exporter of the differentiated good, `X²¹(t) < X¹²(t)`. -/
theorem krugman1980 {N1 N2 : ℝ → ℝ} {dN1 dN2 a b c d L1 v : ℝ} (hN0 : 0 < N1 0)
    (heq : N1 0 = N2 0) (hd1 : HasDerivAt N1 dN1 0) (hd2 : HasDerivAt N2 dN2 0)
    (h1 : a + c = 1) (h2 : b + d = 1) (hb : 0 < b) (hc : 0 < c) (hab : b < a)
    (hL : 0 < L1) (hv : 0 < v)
    (h44 : dN1 / N1 0 * a + dN2 / N2 0 * c = L1 ∧ dN1 / N1 0 * b + dN2 / N2 0 * d = 0) :
    L1 < dN1 / N1 0 ∧ dN2 / N2 0 < 0 ∧
      ∀ᶠ t in 𝓝[>] 0, N2 t < N1 t ∧ N2 t * v < N1 t * v := by
  obtain ⟨-, hgt, -, hneg⟩ := equation_5_47 h1 h2 hb hc hab hL h44
  have hN20 : 0 < N2 0 := heq ▸ hN0
  have hdN1 : 0 < dN1 := by
    have := lt_trans hL hgt
    exact (div_pos_iff_of_pos_right hN0).1 this
  have hdN2 : dN2 < 0 := by
    rcases (div_neg_iff.1 hneg) with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 hN20.le)
    · exact h
  refine ⟨hgt, hneg, ?_⟩
  filter_upwards [homeMarket_eventually_lt hd1 hd2 heq (by linarith)] with t ht
  exact ⟨ht, mul_lt_mul_of_pos_right ht hv⟩

/-- Feenstra, p. 165, misprint: the text concludes "country 1 will become a net exporter …,
`X²¹ > X¹²`". With `Xⁱʲ` the exports from `i` to `j` (as defined there), the printed inequality
fails for all small `t > 0` under the hypotheses of `krugman1980`: it is `X¹² > X²¹`. -/
theorem krugman1980_netExporter_printed_false {N1 N2 : ℝ → ℝ} {dN1 dN2 a b c d L1 v : ℝ}
    (hN0 : 0 < N1 0) (heq : N1 0 = N2 0) (hd1 : HasDerivAt N1 dN1 0)
    (hd2 : HasDerivAt N2 dN2 0) (h1 : a + c = 1) (h2 : b + d = 1) (hb : 0 < b) (hc : 0 < c)
    (hab : b < a) (hL : 0 < L1) (hv : 0 < v)
    (h44 : dN1 / N1 0 * a + dN2 / N2 0 * c = L1 ∧ dN1 / N1 0 * b + dN2 / N2 0 * d = 0) :
    ¬ ∀ᶠ t in 𝓝[>] 0, N1 t * v < N2 t * v := by
  intro h
  obtain ⟨-, -, hk⟩ := krugman1980 hN0 heq hd1 hd2 h1 h2 hb hc hab hL hv h44
  have := (h.and hk).exists
  obtain ⟨t, ht1, -, ht2⟩ := this
  linarith

/-- A concrete instance of `krugman1980` (non-vacuity): shares `Φ = [[3/4, 1/4], [1/4, 3/4]]`,
`L̂¹ = 1`, `N¹(t) = 1 + 3t/2`, `N²(t) = 1 − t/2` (so `N̂¹ = 3/2`, `N̂² = −1/2`). -/
theorem krugman1980_example :
    (3 / 2 : ℝ) * (3 / 4) + (-1 / 2) * (1 / 4) = 1 ∧
      (3 / 2 : ℝ) * (1 / 4) + (-1 / 2) * (3 / 4) = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 - t / 2 < 1 + 3 * t / 2 ∧ (1 - t / 2) * 1 < (1 + 3 * t / 2) * 1 := by
  have hd1 : HasDerivAt (fun t : ℝ => 1 + 3 * t / 2) (3 / 2) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul 3).div_const 2).const_add 1).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t / 2) (-1 / 2) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub 1).congr_deriv (by norm_num)
  have h := krugman1980 (N1 := fun t : ℝ => 1 + 3 * t / 2) (N2 := fun t : ℝ => 1 - t / 2)
    (a := 3 / 4) (b := 1 / 4) (c := 1 / 4) (d := 3 / 4) (L1 := 1) (v := 1) (by norm_num)
    (by norm_num) hd1 hd2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, h.2.2⟩

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix: the geometric mean of the border effects

Feenstra, *Advanced International Trade* (2004), Chapter 5, Appendix, pp. 169–171, (5.48)–(5.50′)
and the Lemma (geometric mean of the Canada and U.S. border effects `= e^{−γ̂}`).

Write `aⁱ = (P̃ⁱ)^{σ−1}/(P̄ⁱ)^{σ−1} > 0` for the `n_C` Canadian provinces and `bⁱ` likewise for the
`n_U` U.S. states. By (5.38), trade with the border relative to trade without it is `aⁱaʲ` within
Canada, `bⁱbʲ` within the U.S., and `e^{γ̂}bⁱaʲ` across the border.

* (5.48)/(5.48′): the geometric mean over the `n(n−1)` ordered pairs `i ≠ j` of `aⁱaʲ` is
  `(Πᵢ aⁱ)^{2/n}` (`borderLemma_intra_prod`, `equation_5_48_prime`); for `n = 10` this is the
  book's exponent `1/5`, for `n = 30` (5.49′) it is `1/15`.
* (5.50)/(5.50′): the geometric mean over the `n_U n_C` pairs of `e^{γ̂}bⁱaʲ` is
  `e^{γ̂}(Πbⁱ)^{1/n_U}(Πaʲ)^{1/n_C}` (`borderLemma_cross_prod`, `equation_5_50_prime`), exponents
  `1/30` and `1/10` in the book; Canada-to-U.S. flows give the same value
  (`borderLemma_cross_symm`).
* **Lemma** (p. 170): the geometric mean of the two country border effects, (5.48′)/(5.50′) and
  (5.49′)/(5.50′), is `e^{−γ̂}` (`borderLemma`).
* **Correction** (p. 171): the proof says to take the geometric mean of (5.48′) and (5.49′) and
  divide "by the square of (5.50′)"; the divisor is (5.50′) itself
  (`borderLemma_square_printed_false`).
* The book's counting: 90, 180, 18, 1/5; 870, 1740, 58, 1/15; 300, 1/30, 1/10
  (`borderLemma_counting`).
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset

/-- The product over ordered pairs `i ≠ j` of `aⁱaʲ` is `(Πa)^{n−1}(Πa)^{n−1}`. -/
theorem borderLemma_intra_prod {n : ℕ} (hn : n ≠ 0) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∏ i, ∏ j ∈ univ.erase i, a i * a j = (∏ i, a i) ^ (n - 1) * (∏ i, a i) ^ (n - 1) := by
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have h1 : ∏ i, ∏ j ∈ univ.erase i, a i = (∏ i, a i) ^ (n - 1) := by
    simp only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [prod_pow]
  have h2 : ∏ i, ∏ j ∈ univ.erase i, a j = (∏ i, a i) ^ (n - 1) := by
    have e : (∏ i, ∏ j ∈ univ.erase i, a j) * ∏ i, a i = (∏ i, a i) ^ n := by
      rw [← prod_mul_distrib]
      simp only [prod_erase_mul _ _ (mem_univ _), prod_const, card_univ, Fintype.card_fin]
    rw [← pow_sub_one_mul hn] at e
    exact mul_right_cancel₀ hP.ne' e
  rw [prod_congr rfl fun i _ => prod_mul_distrib, prod_mul_distrib, h1, h2]

/-- Feenstra, (5.48)–(5.48′), p. 170 (and (5.49)–(5.49′), p. 171): for `n ≥ 2` regions, the
geometric mean over the `n(n−1)` ordered pairs `i ≠ j` of `aⁱaʲ` is `(Πᵢ aⁱ)^{2/n}`. -/
theorem equation_5_48_prime {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ i, ∏ j ∈ univ.erase i, a i * a j) ^ (1 / ((n : ℝ) * (n - 1))) =
      (∏ i, a i) ^ (2 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  rw [borderLemma_intra_prod hn0 a ha, ← pow_add, ← rpow_natCast, ← rpow_mul hP.le]
  congr 1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hcast : ((n - 1 + (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The product over the `n_U n_C` cross-border pairs of `e^{γ}bⁱaʲ` is
`(e^γ)^{n_U n_C}(Πb)^{n_C}(Πa)^{n_U}`. -/
theorem borderLemma_cross_prod {nU nC : ℕ} (b : Fin nU → ℝ) (a : Fin nC → ℝ) (γ : ℝ) :
    ∏ i, ∏ j, exp γ * b i * a j =
      exp γ ^ (nU * nC) * (∏ i, b i) ^ nC * (∏ j, a j) ^ nU := by
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
  ring

/-- Feenstra, (5.50)–(5.50′), p. 171: for `n_U, n_C ≥ 1`, the geometric mean over the
`n_U n_C` pairs (state `i`, province `j`) of `e^{γ}bⁱaʲ` is `e^{γ}(Πbⁱ)^{1/n_U}(Πaʲ)^{1/n_C}`. -/
theorem equation_5_50_prime {nU nC : ℕ} (hU : nU ≠ 0) (hC : nC ≠ 0) (b : Fin nU → ℝ)
    (a : Fin nC → ℝ) (hb : ∀ i, 0 < b i) (ha : ∀ j, 0 < a j) (γ : ℝ) :
    (∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((nU : ℝ) * nC)) =
      exp γ * (∏ i, b i) ^ (1 / (nU : ℝ)) * (∏ j, a j) ^ (1 / (nC : ℝ)) := by
  have hB : 0 < ∏ i, b i := prod_pos fun i _ => hb i
  have hA : 0 < ∏ j, a j := prod_pos fun j _ => ha j
  have hU' : (nU : ℝ) ≠ 0 := by exact_mod_cast hU
  have hC' : (nC : ℝ) ≠ 0 := by exact_mod_cast hC
  rw [borderLemma_cross_prod, mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_natCast (∏ i, b i),
    ← rpow_natCast (∏ j, a j), ← rpow_mul (exp_pos γ).le, ← rpow_mul hB.le, ← rpow_mul hA.le]
  push_cast
  rw [show (nU : ℝ) * nC * (1 / (nU * nC)) = 1 by field_simp,
    show (nC : ℝ) * (1 / (nU * nC)) = 1 / nU by field_simp,
    show (nU : ℝ) * (1 / (nU * nC)) = 1 / nC by field_simp, rpow_one]

/-- Feenstra, p. 171: the Canada-to-U.S. flows give the same geometric mean as (5.50). -/
theorem borderLemma_cross_symm {nU nC : ℕ} (b : Fin nU → ℝ) (a : Fin nC → ℝ) (γ : ℝ) :
    ∏ j, ∏ i, exp γ * a j * b i = ∏ i, ∏ j, exp γ * b i * a j := by
  rw [prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring

/-- The square-root step: `√(A^{2/n}B^{2/m}) = A^{1/n}B^{1/m}`. -/
theorem borderLemma_sqrt {A B x y : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.sqrt (A ^ (2 * x) * B ^ (2 * y)) = A ^ x * B ^ y := by
  rw [show A ^ (2 * x) * B ^ (2 * y) = (A ^ x * B ^ y) ^ 2 by
      rw [mul_pow, mul_comm 2 x, mul_comm 2 y, rpow_mul hA.le, rpow_mul hB.le]
      norm_cast]
  exact Real.sqrt_sq (by positivity)

/-- **Lemma** (Feenstra, Appendix, p. 170). With `n_C, n_U ≥ 2` regions and positive ratios
`aⁱ, bⁱ` of multilateral-resistance terms with and without the border, let (5.48′), (5.49′) and
(5.50′) be the geometric means of the with/without trade ratios within Canada, within the U.S. and
across the border. The country border effects are (5.48′)/(5.50′) and (5.49′)/(5.50′), and their
geometric mean is `e^{−γ̂}`. -/
theorem borderLemma {nC nU : ℕ} (hC : 2 ≤ nC) (hU : 2 ≤ nU) (a : Fin nC → ℝ)
    (b : Fin nU → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (γ : ℝ) :
    Real.sqrt ((∏ i, ∏ j ∈ univ.erase i, a i * a j) ^ (1 / ((nC : ℝ) * (nC - 1))) /
        (∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((nU : ℝ) * nC)) *
      ((∏ i, ∏ j ∈ univ.erase i, b i * b j) ^ (1 / ((nU : ℝ) * (nU - 1))) /
        (∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((nU : ℝ) * nC)))) = exp (-γ) := by
  have hA : 0 < ∏ j, a j := prod_pos fun j _ => ha j
  have hB : 0 < ∏ i, b i := prod_pos fun i _ => hb i
  rw [equation_5_48_prime hC a ha, equation_5_48_prime hU b hb,
    equation_5_50_prime (by omega) (by omega) b a hb ha γ]
  set G := exp γ * (∏ i, b i) ^ (1 / (nU : ℝ)) * (∏ j, a j) ^ (1 / (nC : ℝ)) with hG
  have hG0 : 0 < G := by positivity
  have e : (∏ i, a i) ^ (2 / (nC : ℝ)) / G * ((∏ i, b i) ^ (2 / (nU : ℝ)) / G) =
      ((∏ i, a i) ^ (2 * (1 / (nC : ℝ))) * (∏ i, b i) ^ (2 * (1 / (nU : ℝ)))) / G ^ 2 := by
    rw [mul_one_div, mul_one_div]
    field_simp
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hG0.le, borderLemma_sqrt hA hB, hG,
    exp_neg]
  have h1 : 0 < (∏ i, b i) ^ (1 / (nU : ℝ)) := by positivity
  have h2 : 0 < (∏ j, a j) ^ (1 / (nC : ℝ)) := by positivity
  field_simp

/-- Feenstra, Appendix proof, p. 171, printed step false: "taking the geometric mean of (5.48′)
and (5.49′), and dividing by the square of (5.50′), we obtain `e^{−γ̂}`". With the book's
`n_C = 10`, `n_U = 30`, all ratios `aⁱ = bⁱ = 1` and `γ̂ = 1` this gives `e^{−2} ≠ e^{−1}`. -/
theorem borderLemma_square_printed_false :
    ¬ ∀ (a : Fin 10 → ℝ) (b : Fin 30 → ℝ) (γ : ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      Real.sqrt ((∏ i, ∏ j ∈ univ.erase i, a i * a j) ^ (1 / ((10 : ℝ) * (10 - 1))) *
        (∏ i, ∏ j ∈ univ.erase i, b i * b j) ^ (1 / ((30 : ℝ) * (30 - 1)))) /
        ((∏ i, ∏ j, exp γ * b i * a j) ^ (1 / ((30 : ℝ) * 10))) ^ 2 = exp (-γ) := by
  intro h
  have := h (fun _ => 1) (fun _ => 1) 1 (fun _ => one_pos) (fun _ => one_pos)
  have e := equation_5_50_prime (nU := 30) (nC := 10) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) 1
  have e' : (30 : ℝ) * 10 = ((30 : ℕ) : ℝ) * ((10 : ℕ) : ℝ) := by norm_num
  rw [e', e] at this
  simp only [mul_one, prod_const_one, one_rpow, Real.sqrt_one] at this
  rw [exp_neg, one_div] at this
  have h2 : exp 1 ^ 2 = exp 1 := inv_injective this
  have h3 := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  nlinarith

/-- Feenstra, Appendix, pp. 170–171, the counting: `10·9 = 90` flows, `180` indexes, each province
`18` times, `18/90 = 1/5`; `30·29 = 870`, `1740`, `58`, `58/870 = 1/15`; `30·10 = 300`,
`10/300 = 1/30`, `30/300 = 1/10`; in general `2(n−1)/(n(n−1)) = 2/n`. -/
theorem borderLemma_counting :
    10 * 9 = 90 ∧ 2 * 90 = 180 ∧ 180 / 10 = 18 ∧ (18 / 90 : ℚ) = 1 / 5 ∧
      30 * 29 = 870 ∧ 2 * 870 = 1740 ∧ 1740 / 30 = 58 ∧ (58 / 870 : ℚ) = 1 / 15 ∧
      30 * 10 = 300 ∧ (10 / 300 : ℚ) = 1 / 30 ∧ (30 / 300 : ℚ) = 1 / 10 ∧
      ∀ n : ℚ, 1 < n → 2 * (n - 1) / (n * (n - 1)) = 2 / n := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun n hn => ?_⟩
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n ≠ 0 := by linarith
  field_simp

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chapter 5 problems

Feenstra, *Advanced International Trade* (2004), Chapter 5, Problems 5.1–5.4, pp. 171–173.

* **5.1**: with `v(0) = 0`, `v` increasing and strictly concave, fixed income and equal prices,
  the best utility with `N` goods is the symmetric one (`problem_5_1_symmetric`, by Jensen), and it
  rises strictly with `N` (`problem_5_1`, by the strictly decreasing slope `v(c)/c`).
* **5.2**: two-good CES `c₁^θ + c₂^θ`, `θ = (σ−1)/σ`: the demands `cᵢ = pᵢ^{−σ}I/Σₖpₖ^{1−σ}`
  maximise utility (`problem_5_2_c`, from `equation_5_24`); relative demand `(p₁/p₂)^{−σ}`
  (`problem_5_2_a`); elasticity of substitution `σ = 1/(1−θ)` (`problem_5_2_b`); own-price
  elasticity `−σ + (σ−1)s₁`, which tends to `−σ` as the share `s₁ → 0` (`problem_5_2_d`).
* **5.3**: fixed costs `αc₁(w,r)` in the proportions of marginal cost: zero profit gives firm
  output `(σ−1)α` and price `p₁ = (σ/(σ−1))c₁(w,r)` (`problem_5_3_price`), so with unit-input
  coefficients Stolper–Samuelson (`problem_5_3_a`) and Rybczynski for the output index
  `N(α + y)` (`problem_5_3_b`) hold. With fixed costs in different proportions the price is still
  the markup over marginal cost, but firm output `(σ−1)FC/MC` varies with factor prices
  (`problem_5_3_c`, `problem_5_3_c_example`).
* **5.4**: the symmetric translog (5.51)–(5.52): homogeneity of degree one
  (`problem_5_4_a`), shares `sᵢ = 1/N + Σⱼbᵢⱼ ln pⱼ` as log-derivatives (`problem_5_4_b`), the
  demand elasticity `η = 1 − bᵢᵢ/sᵢ = 1 + γ(N−1)/(Nsᵢ)` at fixed income (`problem_5_4_c`), and the
  markup `η/(η−1) = 1 + Nsᵢ/(γ(N−1))`, increasing in rivals' prices (`problem_5_4_d`).

The empirical exercises (STATA gravity regressions on Table 5.2 data) are not formalised.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Set Filter Topology TIO.Monopoly

/-! ### Problem 5.1 -/

/-- Feenstra, Problem 5.1, p. 171, part one: with `v` concave and nondecreasing on `[0, ∞)`,
equal prices `p > 0` and income `I`, any affordable bundle of `N ≥ 1` goods gives utility (5.1) at
most `N v(I/(pN))`, the utility of the symmetric bundle. -/
theorem problem_5_1_symmetric {N : ℕ} (hN : 0 < N) {v : ℝ → ℝ} (hv : ConcaveOn ℝ (Ici 0) v)
    (hmono : MonotoneOn v (Ici 0)) {p I : ℝ} (hp : 0 < p) (hI : 0 ≤ I) (c : Fin N → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hbud : ∑ i, p * c i ≤ I) :
    krugmanUtility v c ≤ N * v (I / (p * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hJ := hv.le_map_sum (t := univ) (w := fun _ => 1 / (N : ℝ)) (p := c)
    (fun _ _ => by positivity) hw (fun i _ => hc i)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hsum : ∑ i, c i ≤ I / p := by
    rw [le_div_iff₀ hp, mul_comm, mul_sum]; exact hbud
  have hmem : 1 / (N : ℝ) * ∑ i, c i ∈ Ici (0 : ℝ) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => hc i)
  have hmem' : I / (p * N) ∈ Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ I / (p * N)
    positivity
  have hle : 1 / (N : ℝ) * ∑ i, c i ≤ I / (p * N) := by
    rw [show I / (p * N) = 1 / (N : ℝ) * (I / p) by field_simp]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have h2 := hmono hmem hmem' hle
  rw [krugmanUtility]
  have h3 : 1 / (N : ℝ) * ∑ i, v (c i) ≤ v (I / (p * N)) := le_trans hJ h2
  rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 1 / N)] at h3
  calc ∑ i, v (c i) ≤ v (I / (p * N)) / (1 / N) := h3
    _ = N * v (I / (p * N)) := by field_simp

/-- Feenstra, Problem 5.1, p. 171: with `v(0) = 0` and `v` strictly concave on `[0, ∞)`, and
real income `y = I/p > 0`, the symmetric utility `N v(y/N)` is strictly increasing in the number
of goods: `N v(y/N) < M v(y/M)` for `0 < N < M`. -/
theorem problem_5_1 {v : ℝ → ℝ} (hv : StrictConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0) {y N M : ℝ}
    (hy : 0 < y) (hN : 0 < N) (hNM : N < M) : N * v (y / N) < M * v (y / M) := by
  have hM : 0 < M := lt_trans hN hNM
  have hx : y / M < y / N := div_lt_div_of_pos_left hy hN hNM
  have hxpos : 0 < y / M := div_pos hy hM
  have key := hv.secant_strict_mono (a := 0) (x := y / M) (y := y / N) (mem_Ici.2 le_rfl)
    hxpos.le (div_pos hy hN).le hxpos.ne' (div_pos hy hN).ne' hx
  simp only [h0, sub_zero] at key
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_lt_div_iff_of_pos_right hy] at key
  linarith [key]

/-- Feenstra, Problem 5.1, p. 171, conclusion: under the hypotheses of both parts, with
`N ≥ 1` goods and income `I > 0`, every affordable bundle of `N` goods is strictly worse than the
symmetric bundle of `N + 1` goods. -/
theorem problem_5_1_better_off {N : ℕ} (hN : 0 < N) {v : ℝ → ℝ}
    (hv : StrictConcaveOn ℝ (Ici 0) v) (hmono : MonotoneOn v (Ici 0)) (h0 : v 0 = 0)
    {p I : ℝ} (hp : 0 < p) (hI : 0 < I) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbud : ∑ i, p * c i ≤ I) :
    krugmanUtility v c < krugmanUtility v (fun _ : Fin (N + 1) => I / (p * (N + 1 : ℕ))) := by
  have h1 := problem_5_1_symmetric hN hv.concaveOn hmono hp hI.le c hc hbud
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := problem_5_1 hv h0 (div_pos hI hp) hN' (by linarith : (N : ℝ) < N + 1)
  have e : krugmanUtility v (fun _ : Fin (N + 1) => I / (p * (N + 1 : ℕ))) =
      (N + 1 : ℝ) * v (I / p / (N + 1)) := by
    rw [krugmanUtility, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [div_div]
  rw [e]
  calc krugmanUtility v c ≤ N * v (I / (p * N)) := h1
    _ = N * v (I / p / N) := by rw [div_div]
    _ < _ := h2

/-! ### Problem 5.2 -/

/-- Feenstra, Problem 5.2(c), p. 172: with one product per good (`N ≡ 1`), the CES demands are
`cᵢ = pᵢ^{−σ}I/Σₖpₖ^{1−σ}`, and they maximise `Σ cᵢ^θ`, `θ = (σ−1)/σ`, subject to
`Σ pᵢcᵢ ≤ I` (`σ > 1`). Stated for any finite set of goods; Problem 5.2 is `Fin 2`. -/
theorem problem_5_2_c {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ} {σ I : ℝ}
    (hp : ∀ i, 0 < p i) (hσ : 1 < σ) (hI : 0 < I) :
    (∀ i, borderDemand (fun _ => 1) p σ I i = p i ^ (-σ) * I / ∑ k, p k ^ (1 - σ)) ∧
      ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∑ i, p i * c i ≤ I →
        ∑ i, c i ^ ((σ - 1) / σ) ≤ ∑ i, borderDemand (fun _ => 1) p σ I i ^ ((σ - 1) / σ) := by
  have hN : ∀ _i : ι, (0 : ℝ) < 1 := fun _ => one_pos
  have hP := borderPriceIndex_pos (σ := σ) hN hp
  have hPr := borderPriceIndex_rpow (σ := σ) hN hp (ne_of_gt hσ)
  simp only [one_mul] at hPr
  refine ⟨fun i => ?_, fun c hc hbud => ?_⟩
  · rw [borderDemand, div_rpow (hp i).le hP.le, ← hPr, rpow_neg hP.le, rpow_neg (hp i).le,
      rpow_sub hP, rpow_one]
    have := rpow_pos_of_pos hP σ
    have := rpow_pos_of_pos (hp i) σ
    field_simp
  · have h := equation_5_24 hN hp hσ hI c hc (by simpa using hbud)
    simpa using h

/-- Feenstra, Problem 5.2(a), p. 172: relative demand `c₁/c₂ = (p₁/p₂)^{−σ}`. -/
theorem problem_5_2_a {p : Fin 2 → ℝ} {σ I : ℝ} (hp : ∀ i, 0 < p i) (hI : 0 < I) :
    borderDemand (fun _ => 1) p σ I 0 / borderDemand (fun _ => 1) p σ I 1 =
      (p 0 / p 1) ^ (-σ) := by
  have hP := borderPriceIndex_pos (σ := σ) (fun _ => one_pos) hp
  rw [borderDemand, borderDemand, div_rpow (hp 0).le hP.le, div_rpow (hp 1).le hP.le,
    div_rpow (hp 0).le (hp 1).le]
  have := rpow_pos_of_pos (hp 0) (-σ)
  have := rpow_pos_of_pos (hp 1) (-σ)
  have := rpow_pos_of_pos hP (-σ)
  field_simp

/-- Feenstra, Problem 5.2(b), p. 172: the elasticity of substitution
`d ln(c₁/c₂)/d ln(p₂/p₁)` is `σ = 1/(1−θ)`: at prices `(p₁, p₂) = (1, eˣ)`, `ln(c₁/c₂) = σx`. -/
theorem problem_5_2_b {σ θ I x₀ : ℝ} (hθ : θ = (σ - 1) / σ) (hσ : 0 < σ) (hI : 0 < I) :
    σ = 1 / (1 - θ) ∧
      HasDerivAt (fun x => log (borderDemand (fun _ => 1) ![1, exp x] σ I 0 /
        borderDemand (fun _ => 1) ![1, exp x] σ I 1)) σ x₀ := by
  refine ⟨by rw [hθ]; field_simp; ring, ?_⟩
  have e : (fun x => log (borderDemand (fun _ => 1) ![1, exp x] σ I 0 /
      borderDemand (fun _ => 1) ![1, exp x] σ I 1)) = fun x => σ * x := by
    funext x
    have hp : ∀ i, 0 < (![1, exp x] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> simp [exp_pos]
    rw [problem_5_2_a hp hI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [log_rpow (div_pos one_pos (exp_pos x)), one_div, log_inv, log_exp]
    ring
  rw [e]
  simpa using (hasDerivAt_id x₀).const_mul σ

/-- Feenstra, Problem 5.2(d), p. 172: own-price elasticity of the demand
`c₁ = p₁^{−σ}I/(p₁^{1−σ} + q)` (`q = p₂^{1−σ} > 0`): with `x = ln p₁`,
`d ln c₁/dx = −σ + (σ−1)s₁`, `s₁ = p₁^{1−σ}/(p₁^{1−σ} + q)` the expenditure share; so the
elasticity lies between `−σ` and `−1` for `σ > 1` and tends to `−σ` as `s₁ → 0` (many goods). -/
theorem problem_5_2_d {σ I q x₀ : ℝ} (hI : 0 < I) (hq : 0 < q) :
    HasDerivAt (fun x => log (exp x ^ (-σ) * I / (exp x ^ (1 - σ) + q)))
      (-σ + (σ - 1) * (exp x₀ ^ (1 - σ) / (exp x₀ ^ (1 - σ) + q))) x₀ ∧
      Tendsto (fun s : ℝ => -σ + (σ - 1) * s) (𝓝 0) (𝓝 (-σ)) := by
  refine ⟨?_, ?_⟩
  · have e : (fun x => log (exp x ^ (-σ) * I / (exp x ^ (1 - σ) + q))) =
        fun x => -σ * x + log I - log (exp ((1 - σ) * x) + q) := by
      funext x
      rw [← exp_mul, ← exp_mul, log_div (by positivity) (by positivity),
        log_mul (exp_pos _).ne' hI.ne', log_exp]
      ring_nf
    rw [e]
    have h1 : HasDerivAt (fun x => exp ((1 - σ) * x) + q) (exp ((1 - σ) * x₀) * (1 - σ)) x₀ := by
      have := ((hasDerivAt_id x₀).const_mul (1 - σ)).exp
      simpa using this.add_const q
    have h2 := h1.log (by positivity)
    have h3 := (((hasDerivAt_id x₀).const_mul (-σ)).add_const (log I)).sub h2
    convert h3 using 1
    · funext x
      simp
    · rw [← exp_mul]
      have : 0 < exp ((1 - σ) * x₀) + q := by positivity
      field_simp
      ring
  · have : Tendsto (fun s : ℝ => -σ + (σ - 1) * s) (𝓝 0) (𝓝 (-σ + (σ - 1) * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    simpa using this

/-! ### Problem 5.3 -/

/-- Feenstra, Problem 5.3, p. 172: industry 1 with CES demand `k p^{−σ}` and marginal cost
`m = c₁(w,r) > 0` sets the price `p₁ = σm/(σ−1)` (from `equation_5_10_markup`); with fixed cost
`αm` (same factor proportions), zero profit `p₁y = m(α + y)` holds iff `y = (σ−1)α`, and then
`p₁` equals average cost `m(α + y)/y`, a fixed multiple `σ/(σ−1)` of the unit cost `c₁(w,r)`. -/
theorem problem_5_3_price {k m σ α y : ℝ} (hk : 0 < k) (hm : 0 < m) (hσ : 1 < σ)
    (hα : 0 < α) :
    IsMonopolyPrice (fun x => k * x ^ (-σ)) (fun q => m * 1 * q) (σ * (m * 1) / (σ - 1)) ∧
      (σ * m / (σ - 1) * y = m * (α + y) ↔ y = (σ - 1) * α) ∧
      (y = (σ - 1) * α → m * (α + y) / y = σ / (σ - 1) * m) := by
  have hs : σ - 1 ≠ 0 := by linarith
  refine ⟨(equation_5_10_markup (β := m) (w := 1) hk (by rw [mul_one]; exact hm) hσ).1,
    ⟨fun h => ?_, fun h => ?_⟩,
    fun h => ?_⟩
  · field_simp at h
    linear_combination h
  · rw [h]; field_simp; ring
  · have hy : y ≠ 0 := by rw [h]; exact mul_ne_zero hs hα.ne'
    rw [h]
    rw [h] at hy
    field_simp
    ring

/-- Feenstra, Problem 5.3(a), p. 172, Stolper–Samuelson with the monopolistically competitive
industry: unit costs `c₁ = a_{L1}w + a_{K1}r` (marginal, and fixed cost in the same proportions),
`c₂ = a_{L2}w + a_{K2}r`, prices `p₁ = κc₁` (`κ = σ/(σ−1)`) and `p₂ = c₂`. If industry 1 is labour
intensive (`a_{L1}a_{K2} > a_{K1}a_{L2}`), a rise in `p₁` with `p₂` fixed raises `w` more than in
proportion and lowers `r`. -/
theorem problem_5_3_a {aL1 aK1 aL2 aK2 κ w r w' r' p1 p1' p2 : ℝ} (hκ : 0 < κ)
    (hL1 : 0 < aL1) (hK1 : 0 < aK1) (hL2 : 0 < aL2) (hK2 : 0 < aK2)
    (hint : aK1 * aL2 < aL1 * aK2) (hw : 0 < w) (hr : 0 < r)
    (e1 : κ * (aL1 * w + aK1 * r) = p1) (e2 : aL2 * w + aK2 * r = p2)
    (e1' : κ * (aL1 * w' + aK1 * r') = p1') (e2' : aL2 * w' + aK2 * r' = p2) (hp : p1 < p1') :
    r' < r ∧ p1' / p1 < w' / w := by
  have hp1 : 0 < p1 := by rw [← e1]; positivity
  have hdr : aK2 * (r' - r) = -(aL2 * (w' - w)) := by linarith
  have hdw : 0 < w' - w := by
    by_contra hneg
    push Not at hneg
    have h1 : 0 ≤ r' - r := by nlinarith
    have : κ * (aL1 * (w' - w) + aK1 * (r' - r)) > 0 := by nlinarith
    -- `aK2 * (aL1 Δw + aK1 Δr) = (aL1 aK2 − aK1 aL2) Δw ≤ 0`
    have h2 : aK2 * (aL1 * (w' - w) + aK1 * (r' - r)) = (aL1 * aK2 - aK1 * aL2) * (w' - w) := by
      linear_combination aK1 * hdr
    have h3 : (aL1 * aK2 - aK1 * aL2) * (w' - w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    have h4 : 0 < aL1 * (w' - w) + aK1 * (r' - r) := by
      by_contra h5
      push Not at h5
      nlinarith
    nlinarith
  have hdr' : r' - r < 0 := by
    have : aK2 * (r' - r) < 0 := by rw [hdr]; nlinarith
    by_contra h6
    push Not at h6
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ hp1 hw, ← e1, ← e1']
  have key : w' * (κ * (aL1 * w + aK1 * r)) - κ * (aL1 * w' + aK1 * r') * w =
      κ * aK1 * (w' * r - w * r') := by ring
  have h7 : w * r' < w' * r := by nlinarith
  have h8 : 0 < κ * aK1 * (w' * r - w * r') := mul_pos (mul_pos hκ hK1) (by linarith)
  linarith

/-- Feenstra, Problem 5.3(b), p. 172, Rybczynski: with full employment
`a_{L1}Q₁ + a_{L2}Q₂ = L`, `a_{K1}Q₁ + a_{K2}Q₂ = K` for the output index `Q₁ = N(α + y)` of the
monopolistically competitive industry (inputs per unit of `α + y` are those of `c₁`) and fixed
factor prices, a rise in `L` with `K` fixed raises `Q₁` (hence `N` and industry output `Ny`, as
`y = (σ−1)α` is fixed) and lowers `Q₂` when industry 1 is labour intensive. -/
theorem problem_5_3_b {aL1 aK1 aL2 aK2 Q1 Q2 Q1' Q2' L L' K : ℝ} (hK1 : 0 < aK1)
    (hK2 : 0 < aK2) (hint : aK1 * aL2 < aL1 * aK2) (eL : aL1 * Q1 + aL2 * Q2 = L)
    (eK : aK1 * Q1 + aK2 * Q2 = K) (eL' : aL1 * Q1' + aL2 * Q2' = L')
    (eK' : aK1 * Q1' + aK2 * Q2' = K) (hL : L < L') : Q1 < Q1' ∧ Q2' < Q2 := by
  have hdQ : aK1 * (Q1' - Q1) = -(aK2 * (Q2' - Q2)) := by linarith
  have key : (aL1 * aK2 - aK1 * aL2) * (Q1' - Q1) = aK2 * (L' - L) := by
    linear_combination aK2 * (eL' - eL) - aL2 * (eK' - eK)
  have h1 : 0 < Q1' - Q1 := by
    have : 0 < aK2 * (L' - L) := mul_pos hK2 (by linarith)
    rw [← key] at this
    exact pos_of_mul_pos_right this (by linarith)
  refine ⟨by linarith, ?_⟩
  have : aK2 * (Q2' - Q2) < 0 := by nlinarith
  by_contra h
  push Not at h
  nlinarith

/-- Feenstra, Problem 5.3, p. 172, fixed costs in different proportions: with marginal cost
`MC > 0` and fixed cost `FC > 0`, the markup price `σMC/(σ−1)` and zero profit give firm output
`y = (σ−1)FC/MC` and price `p₁ = σMC/(σ−1)` (so the price–cost relation of part (a) is unchanged,
with factor intensities those of marginal cost), but `y` now depends on factor prices through
`FC/MC`. -/
theorem problem_5_3_c {MC FC σ y : ℝ} (hMC : 0 < MC) (hσ : 1 < σ) :
    σ * MC / (σ - 1) * y = MC * y + FC ↔ y = (σ - 1) * FC / MC := by
  have hs : σ - 1 ≠ 0 := by linarith
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Feenstra, Problem 5.3, p. 172: an example where firm output changes with factor prices when
the fixed cost uses only capital (`FC = r`) and the marginal cost only labour (`MC = w`), `σ = 2`:
`y = r/w` is `1` at `(w, r) = (1, 1)` and `2` at `(1, 2)`. Then the output index `N(α + y)` of
part (b) is not proportional to industry output across factor prices. -/
theorem problem_5_3_c_example :
    (2 - 1) * (1 : ℝ) / 1 = 1 ∧ (2 - 1) * (2 : ℝ) / 1 = 2 := by norm_num

/-! ### Problem 5.4 -/

/-- Feenstra, (5.51), p. 172: the translog expenditure function in log prices `xᵢ = ln pᵢ`,
`ln E = ln U + a₀ + Σᵢ aᵢxᵢ + ½ΣᵢΣⱼ bᵢⱼxᵢxⱼ`. -/
noncomputable def translogLogE {ι : Type*} [Fintype ι] (lnU a0 : ℝ) (a : ι → ℝ)
    (b : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  lnU + a0 + ∑ i, a i * x i + 1 / 2 * ∑ i, ∑ j, b i j * x i * x j

/-- The translog share `sᵢ = aᵢ + Σⱼ bᵢⱼxⱼ`. -/
def translogShare {ι : Type*} [Fintype ι] (a : ι → ℝ) (b : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    ℝ :=
  a i + ∑ j, b i j * x j

/-- Feenstra, (5.52), p. 172: `bᵢⱼ = γ/N − γ[i = j]`, i.e. `bᵢᵢ = −γ(N−1)/N`, `bᵢⱼ = γ/N`. -/
noncomputable def translogB {ι : Type*} [DecidableEq ι] (γ : ℝ) (N : ℕ) (i j : ι) : ℝ :=
  γ / N - if i = j then γ else 0

/-- Picking out a coordinate: `Σₖ fₖ·[k = i] = fᵢ`. -/
theorem translog_single_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    ∑ k, f k * (Pi.single i 1 : ι → ℝ) k = f i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- Expansion of (5.51) along a line: `ln E(x + th) = ln E(x) + tD + t²Q` with
`D = Σᵢ aᵢhᵢ + ½ΣΣ bᵢⱼ(xᵢhⱼ + hᵢxⱼ)` and `Q = ½ΣΣ bᵢⱼhᵢhⱼ`. -/
theorem translog_line {ι : Type*} [Fintype ι] (lnU a0 : ℝ) (a : ι → ℝ) (b : ι → ι → ℝ)
    (x h : ι → ℝ) (t : ℝ) :
    translogLogE lnU a0 a b (fun i => x i + t * h i) =
      translogLogE lnU a0 a b x + t * (∑ i, a i * h i +
        1 / 2 * ∑ i, ∑ j, b i j * (x i * h j + h i * x j)) +
        t ^ 2 * (1 / 2 * ∑ i, ∑ j, b i j * h i * h j) := by
  have e1 : ∀ i, a i * (x i + t * h i) = a i * x i + t * (a i * h i) := fun i => by ring
  have e2 : ∀ i j, b i j * (x i + t * h i) * (x j + t * h j) = b i j * x i * x j +
      t * (b i j * (x i * h j + h i * x j)) + t ^ 2 * (b i j * h i * h j) := fun i j => by ring
  simp only [translogLogE, e1, e2, sum_add_distrib, ← mul_sum]
  ring

/-- The restrictions (5.52) give `Σaᵢ = 1` and zero row and column sums of `b`, with
`bᵢᵢ = −γ(N−1)/N` and `bᵢⱼ = γ/N` for `i ≠ j`, and `b` symmetric. -/
theorem translogB_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ) :
    ∑ _i : ι, (1 / (Fintype.card ι : ℝ)) = 1 ∧
      (∀ i : ι, ∑ j : ι, translogB γ (Fintype.card ι) i j = 0) ∧
      (∀ j : ι, ∑ i : ι, translogB γ (Fintype.card ι) i j = 0) ∧
      (∀ i j : ι, translogB γ (Fintype.card ι) i j = translogB γ (Fintype.card ι) j i) ∧
      (∀ i : ι, translogB γ (Fintype.card ι) i i =
        -γ * ((Fintype.card ι : ℝ) - 1) / Fintype.card ι) ∧
      ∀ i j : ι, i ≠ j → translogB γ (Fintype.card ι) i j = γ / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, fun i => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  · simp only [translogB, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp
    ring
  · simp only [translogB, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  · simp only [translogB, eq_comm]
  · simp only [translogB, ite_true]
    field_simp
    ring
  · simp [translogB, hij]

/-- Feenstra, Problem 5.4(a), p. 172: under (5.52) the expenditure function is homogeneous of
degree one in prices: `ln E(x + t·1) = ln E(x) + t`, i.e. `E(λp) = λE(p)` with `t = ln λ`. -/
theorem problem_5_4_a {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (lnU a0 γ : ℝ)
    (x : ι → ℝ) (t : ℝ) :
    translogLogE lnU a0 (fun _ => 1 / (Fintype.card ι : ℝ)) (translogB γ (Fintype.card ι))
        (fun i => x i + t * 1) =
      translogLogE lnU a0 (fun _ => 1 / (Fintype.card ι : ℝ)) (translogB γ (Fintype.card ι)) x +
        t := by
  obtain ⟨ha, hrow, hcol, -, -, -⟩ := translogB_spec (ι := ι) γ
  rw [translog_line]
  set b := translogB (ι := ι) γ (Fintype.card ι)
  have h1 : ∑ i, ∑ j, b i j * (x i * 1 + 1 * x j) = 0 := by
    have e : ∀ i j, b i j * (x i * 1 + 1 * x j) = x i * b i j + b i j * x j := fun i j => by ring
    have h1a : ∑ i, ∑ j, x i * b i j = 0 := by simp [← mul_sum, hrow]
    have h1b : ∑ i, ∑ j, b i j * x j = 0 := by rw [sum_comm]; simp [← sum_mul, hcol]
    simp only [e, sum_add_distrib, h1a, h1b, add_zero]
  have h2 : ∑ i, ∑ j, b i j * 1 * 1 = 0 := by simp [hrow]
  simp only [mul_one] at h1 h2 ⊢
  rw [h1, h2, ha]
  ring

/-- Feenstra, Problem 5.4(b), p. 172: for symmetric `b`, the log-derivative of (5.51) with
respect to `ln pᵢ` is the share `sᵢ = aᵢ + Σⱼbᵢⱼ ln pⱼ`; under (5.52),
`sᵢ = 1/N + Σⱼ bᵢⱼ ln pⱼ`. -/
theorem problem_5_4_b {ι : Type*} [Fintype ι] [DecidableEq ι] (lnU a0 : ℝ) (a : ι → ℝ)
    (b : ι → ι → ℝ) (hsym : ∀ i j, b i j = b j i) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => translogLogE lnU a0 a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k))
      (translogShare a b x i) 0 := by
  set D := ∑ k, a k * (Pi.single i 1 : ι → ℝ) k + 1 / 2 * ∑ k, ∑ l, b k l *
    (x k * (Pi.single i 1 : ι → ℝ) l + (Pi.single i 1 : ι → ℝ) k * x l) with hD
  set Q := 1 / 2 * ∑ k, ∑ l, b k l * (Pi.single i 1 : ι → ℝ) k *
    (Pi.single i 1 : ι → ℝ) l with hQ
  have e : (fun t => translogLogE lnU a0 a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k)) =
      fun t => translogLogE lnU a0 a b x + t * D + t ^ 2 * Q := by
    funext t
    exact translog_line lnU a0 a b x _ t
  have hDv : D = translogShare a b x i := by
    rw [hD, translogShare, translog_single_sum]
    have e2 : ∀ k l, b k l * (x k * (Pi.single i 1 : ι → ℝ) l + (Pi.single i 1 : ι → ℝ) k * x l) =
        b k l * x k * (Pi.single i 1 : ι → ℝ) l + (b k l * x l) * (Pi.single i 1 : ι → ℝ) k :=
      fun k l => by ring
    simp only [e2, sum_add_distrib, ← sum_mul]
    rw [sum_congr rfl fun k _ => translog_single_sum (fun l => b k l * x k) i,
      translog_single_sum (fun k => ∑ l, b k l * x l) i]
    have : ∑ k, b k i * x k = ∑ k, b i k * x k := sum_congr rfl fun k _ => by rw [hsym]
    rw [this]
    ring
  rw [e, ← hDv]
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const D).const_add (translogLogE lnU a0 a b x)
  have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const Q)
  convert h.add h2 using 1
  · funext t; simp
  · simp

/-- Feenstra, Problem 5.4(c), p. 173: at fixed income `Y`, demand is `qᵢ = sᵢY/pᵢ`. Along
`ln pᵢ ↦ ln pᵢ + t` the share moves to `sᵢ + tbᵢᵢ`, so `d ln qᵢ/d ln pᵢ = bᵢᵢ/sᵢ − 1`: the
elasticity is `η = 1 − bᵢᵢ/sᵢ`, which under (5.52) is `1 + γ(N−1)/(Nsᵢ)`. -/
theorem problem_5_4_c {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (b : ι → ι → ℝ)
    (x : ι → ℝ) (i : ι) (Y : ℝ) (hY : 0 < Y) (hs : 0 < translogShare a b x i) :
    (∀ t, translogShare a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k) i =
      translogShare a b x i + t * b i i) ∧
    HasDerivAt (fun t => log ((translogShare a b x i + t * b i i) * Y / exp (x i + t)))
      (b i i / translogShare a b x i - 1) 0 := by
  have hsh : ∀ t, translogShare a b (fun k => x k + t * (Pi.single i 1 : ι → ℝ) k) i =
      translogShare a b x i + t * b i i := by
    intro t
    have e : ∀ k, b i k * (x k + t * (Pi.single i 1 : ι → ℝ) k) =
        b i k * x k + (t * b i k) * (Pi.single i 1 : ι → ℝ) k := fun k => by ring
    simp only [translogShare, e, sum_add_distrib]
    rw [translog_single_sum (fun k => t * b i k) i]
    ring
  refine ⟨hsh, ?_⟩
  set s := translogShare a b x i
  have hlin : HasDerivAt (fun t => (s + t * b i i) * Y) (b i i * Y) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (b i i)).const_add s).mul_const Y
    simpa using this
  have hexp : HasDerivAt (fun t => exp (x i + t)) (exp (x i)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add (x i)).exp
    simpa using this
  have hq := (hlin.div hexp (exp_pos _).ne').log
    (by simp only [Pi.div_apply, zero_mul, add_zero]; positivity)
  convert hq using 1
  have := exp_pos (x i)
  simp only [Pi.div_apply, zero_mul, add_zero]
  field_simp

/-- Feenstra, Problem 5.4(d), p. 173: with `η = 1 + γ(N−1)/(Nsᵢ)` (`γ > 0`, `N ≥ 2`, `sᵢ > 0`),
profit maximisation `p(1 − 1/η) = mc` gives `p/mc = η/(η − 1) = 1 + Nsᵢ/(γ(N−1))`; since
`∂sᵢ/∂ln pⱼ = bᵢⱼ = γ/N > 0` for `j ≠ i`, the markup rises with every rival's price. -/
theorem problem_5_4_d {γ N s s' : ℝ} (hγ : 0 < γ) (hN : 1 < N) (hs : 0 < s) (hss : s < s') :
    (1 + γ * (N - 1) / (N * s)) / (1 + γ * (N - 1) / (N * s) - 1) = 1 + N * s / (γ * (N - 1)) ∧
      1 + N * s / (γ * (N - 1)) < 1 + N * s' / (γ * (N - 1)) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp
    ring
  · have : N * s < N * s' := mul_lt_mul_of_pos_left hss hN0
    have := div_lt_div_of_pos_right this (mul_pos hγ hN1)
    linarith

/-- Feenstra, Problem 5.4(d), p. 173: a rival's log price `ln pⱼ`, `j ≠ i`, raises the share
`sᵢ` at rate `bᵢⱼ = γ/N`. -/
theorem problem_5_4_d_share {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ι → ℝ)
    (γ : ℝ) (x : ι → ℝ) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    translogShare a (translogB γ (Fintype.card ι))
        (fun k => x k + t * (Pi.single j 1 : ι → ℝ) k) i =
      translogShare a (translogB γ (Fintype.card ι)) x i + t * (γ / Fintype.card ι) := by
  have h := (translogB_spec (ι := ι) γ).2.2.2.2.2 i j hij
  have e : ∀ k, translogB γ (Fintype.card ι) i k * (x k + t * (Pi.single j 1 : ι → ℝ) k) =
      translogB γ (Fintype.card ι) i k * x k +
        (t * translogB γ (Fintype.card ι) i k) * (Pi.single j 1 : ι → ℝ) k := fun k => by ring
  simp only [translogShare, e, sum_add_distrib]
  rw [translog_single_sum (fun k => t * translogB γ (Fintype.card ι) i k) j, h]
  ring

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Krugman (1979) model: solution paths proved differentiable

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 138–141. `Krugman.lean` takes the
demand function `c(p)` of (5.3)–(5.4) as differentiable. Here its existence and differentiability
are proved from the defining equation, and so are those of the equilibrium path in the labour
force `L`. Only the primitives (`v`, `v'`, `v''`, `η`) are assumed differentiable; no continuity of
the solution is assumed.

* General lemmas, one unknown, `φ(x) = s` with `φ' < 0` on an open interval: `solvedPath_inverse`
  (the solution set is open and the solution is a differentiable function of `s`) and
  `solvedPath_hasDerivAt` (every solution path is differentiable). They are the strictly monotone
  case of the lemmas `separablePath_...` of `FeenstraTwoSectorModels.SolutionPaths`, proved
  directly here, with `φ` only differentiable (not `C¹`), to avoid a dependency.
* (5.2)–(5.4), `λ` fixed: the demand function exists, is the unique maximiser and is
  differentiable (`krugmanDemand_exists`); every solution path of the first-order condition has
  `dc/dp = λ/v'' < 0` (`equation_5_3_solved`) and elasticity `−v'/(c v'') > 0`
  (`equation_5_4_solved`); instance `krugmanDemand_linear_example`.
* (5.6)–(5.9), p. 141: PP = ZZ is `L = α(η(c) − 1)/(βc)` (`krugman_equilibrium_iff_labour`), so
  the equilibrium is a differentiable function of `L` (`krugman_equilibrium_path_exists`), with
  `dc/dL < 0`, `d(p/w)/dL < 0`, `dy/dL > 0`, `dN/dL > 0` and fewer varieties per country of given
  size (`krugman_equilibrium_solved`); the same from the curvature of `v`
  (`krugman_equilibrium_preferences_solved`); instance `krugman_equilibrium_linear_example`, where
  `c(L) = (√(1 + L) − 1)/L`.
-/

namespace Feenstra.GravityIncreasingReturns

open Set Filter Topology

/-! ### One equation with a strictly decreasing left-hand side -/

/-- If `φ' < 0` on an open interval `S`, then `φ` is strictly decreasing on `S`, the set of
attained values `φ(S)` is open, and `φ(x) = s` is solved on `φ(S)` by a differentiable function
`g`, with `g' = 1/φ'(g)`. Only pointwise differentiability of `φ` is used. -/
theorem solvedPath_inverse {φ φ' : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hφ : ∀ x ∈ S, HasDerivAt φ (φ' x) x) (hneg : ∀ x ∈ S, φ' x < 0) :
    StrictAntiOn φ S ∧ IsOpen (φ '' S) ∧
      ∃ g : ℝ → ℝ, ∀ s ∈ φ '' S, g s ∈ S ∧ φ (g s) = s ∧ HasDerivAt g (φ' (g s))⁻¹ s := by
  have hcont : ContinuousOn φ S := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn φ S := strictAntiOn_of_deriv_neg hSc hcont fun x hx => by
    have hx' := interior_subset hx
    rw [(hφ x hx').deriv]
    exact hneg x hx'
  -- small closed intervals around `x` have images that are neighbourhoods of `φ x`
  have key : ∀ x ∈ S, ∀ ε > 0, ∃ δ, 0 < δ ∧ δ < ε ∧ Icc (x - δ) (x + δ) ⊆ S ∧
      φ '' Icc (x - δ) (x + δ) ∈ 𝓝 (φ x) := by
    intro x hx ε hε
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS x hx
    have hm : 0 < min r ε := lt_min hr hε
    have hsub : Icc (x - min r ε / 2) (x + min r ε / 2) ⊆ S := fun y hy => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left r ε
      constructor <;> linarith [hy.1, hy.2])
    refine ⟨min r ε / 2, by linarith, by linarith [min_le_right r ε], hsub, ?_⟩
    have hab : x - min r ε / 2 ≤ x + min r ε / 2 := by linarith
    have ha := hsub (left_mem_Icc.2 hab)
    have hb := hsub (right_mem_Icc.2 hab)
    refine mem_of_superset (Icc_mem_nhds (hanti hx hb (by linarith)) (hanti ha hx (by linarith)))
      (intermediate_value_Icc' hab (hcont.mono hsub))
  refine ⟨hanti, isOpen_iff_mem_nhds.2 ?_, Function.invFunOn φ S, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨δ, -, -, hsub, hnhds⟩ := key x hx 1 one_pos
    exact mem_of_superset hnhds (image_mono hsub)
  rintro s hs
  have hgS := Function.invFunOn_mem hs
  have hgs := Function.invFunOn_eq hs
  refine ⟨hgS, hgs, ?_⟩
  set g := Function.invFunOn φ S with hg
  have hev : ∀ᶠ u in 𝓝 s, φ (g u) = u := by
    obtain ⟨δ, -, -, hsub, hnhds⟩ := key (g s) hgS 1 one_pos
    rw [hgs] at hnhds
    exact mem_of_superset hnhds fun u hu => Function.invFunOn_eq (image_mono hsub hu)
  have hgc : ContinuousAt g s := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨δ, -, hδε, hsub, hnhds⟩ := key (g s) hgS ε hε
    rw [hgs] at hnhds
    filter_upwards [hnhds] with u hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hu' : φ x ∈ φ '' S := ⟨x, hsub hx, rfl⟩
    have hxg : g (φ x) = x :=
      hanti.injOn (Function.invFunOn_mem hu') (hsub hx) (Function.invFunOn_eq hu')
    rw [hxg, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact HasDerivAt.of_local_left_inverse hgc (hφ _ hgS) (hneg _ hgS).ne hev

/-- Every solution path of `φ(x(t)) = s(t)` staying in an open interval on which `φ' < 0` is
differentiable where `s` is, with `x' = s'/φ'(x)`. Neither continuity nor differentiability of `x`
is assumed. -/
theorem solvedPath_hasDerivAt {φ φ' s x : ℝ → ℝ} {S : Set ℝ} {t₀ s' : ℝ} (hS : IsOpen S)
    (hSc : Convex ℝ S) (hφ : ∀ x ∈ S, HasDerivAt φ (φ' x) x) (hneg : ∀ x ∈ S, φ' x < 0)
    (hs : HasDerivAt s s' t₀) (hx : ∀ᶠ t in 𝓝 t₀, x t ∈ S ∧ φ (x t) = s t) :
    HasDerivAt x (s' / φ' (x t₀)) t₀ := by
  obtain ⟨hanti, -, g, hg⟩ := solvedPath_inverse hS hSc hφ hneg
  have hxg : ∀ t, x t ∈ S ∧ φ (x t) = s t → x t = g (s t) := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hg (s t) ⟨x t, ht.1, ht.2⟩
    exact hanti.injOn ht.1 h1 (ht.2.trans h2.symm)
  have h0 := hx.self_of_nhds
  obtain ⟨-, -, hd⟩ := hg (s t₀) ⟨x t₀, h0.1, h0.2⟩
  have h := (hd.comp t₀ hs).congr_of_eventuallyEq (hx.mono hxg)
  rw [← hxg t₀ h0] at h
  exact h.congr_deriv (by rw [div_eq_inv_mul])

/-! ### (5.2)–(5.4): the demand function -/

/-- Feenstra, (5.2)–(5.3), p. 138, the demand function constructed. Utility per variety `v` has
derivative `v'` and second derivative `v'' < 0` on `c > 0`, and the marginal utility of income
`λ > 0` is held fixed. The prices at which `v'(x) = λp` has a solution `x > 0` form an open set, and
there is a function `c(p)` such that at each of them `c(p) > 0` is the only solution, it is the
unique maximiser of `v(x) − λpx` over `x > 0`, and `c` is differentiable with
`dc/dp = λ/v''(c(p)) < 0`. -/
theorem krugmanDemand_exists {v v' v'' : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ x, 0 < x → HasDerivAt v (v' x) x) (hv' : ∀ x, 0 < x → HasDerivAt v' (v'' x) x)
    (hv2 : ∀ x, 0 < x → v'' x < 0) :
    IsOpen {p : ℝ | ∃ x, 0 < x ∧ v' x = lam * p} ∧
      ∃ c : ℝ → ℝ, ∀ p, (∃ x, 0 < x ∧ v' x = lam * p) →
        0 < c p ∧ v' (c p) = lam * p ∧ (∀ x, 0 < x → v' x = lam * p → x = c p) ∧
          (∀ x, 0 < x → x ≠ c p → v x - lam * p * x < v (c p) - lam * p * c p) ∧
          HasDerivAt c (lam / v'' (c p)) p ∧ lam / v'' (c p) < 0 := by
  obtain ⟨hanti, hopen, g, hg⟩ := solvedPath_inverse isOpen_Ioi (convex_Ioi (0 : ℝ)) hv' hv2
  have hmul : Continuous fun p : ℝ => lam * p := by fun_prop
  refine ⟨hopen.preimage hmul, fun p => g (lam * p), fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg (lam * p) hp
  have h1' : 0 < g (lam * p) := h1
  refine ⟨h1, h2, fun x hx hxp => hanti.injOn hx h1 (hxp.trans h2.symm), fun x hx hne => ?_, ?_,
    div_neg_of_pos_of_neg hlam (hv2 _ h1)⟩
  · set c := g (lam * p) with hc
    -- mean value theorem between `x` and `c`
    have hcontv : ∀ a b, 0 < a → ContinuousOn v (Icc a b) := fun a b ha y hy =>
      (hv y (ha.trans_le hy.1)).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨y, hy, hslope⟩ := exists_hasDerivAt_eq_slope v v' hlt (hcontv x c hx)
        fun y hy => hv y (hx.trans hy.1)
      have hy' : lam * p < v' y := h2 ▸ hanti (hx.trans hy.1) h1 hy.2
      rw [hslope, lt_div_iff₀ (by linarith)] at hy'
      linarith
    · obtain ⟨y, hy, hslope⟩ := exists_hasDerivAt_eq_slope v v' hlt (hcontv c x h1')
        fun y hy => hv y (h1'.trans hy.1)
      have hy' : v' y < lam * p := h2 ▸ hanti h1 (h1'.trans hy.1) hy.1
      rw [hslope, div_lt_iff₀ (by linarith)] at hy'
      linarith
  · have h := h3.comp p ((hasDerivAt_id p).const_mul lam)
    exact h.congr_deriv (by rw [mul_one, div_eq_inv_mul])

/-- Feenstra, (5.3), p. 138, with differentiability of demand proved: `v'' < 0` on `c > 0`, `λ > 0`
fixed, and `c(q) > 0` satisfies the first-order condition `v'(c(q)) = λq` for `q` near `p`. Then `c`
is differentiable at `p` and `dc/dp = λ/v''(c(p)) < 0`. Such a `c` exists by
`krugmanDemand_exists`. -/
theorem equation_5_3_solved {v' v'' c : ℝ → ℝ} {lam p : ℝ} (hlam : 0 < lam)
    (hv' : ∀ x, 0 < x → HasDerivAt v' (v'' x) x) (hv2 : ∀ x, 0 < x → v'' x < 0)
    (hfoc : ∀ᶠ q in 𝓝 p, 0 < c q ∧ v' (c q) = lam * q) :
    HasDerivAt c (lam / v'' (c p)) p ∧ lam / v'' (c p) < 0 := by
  have hs : HasDerivAt (fun q => lam * q) lam p := by
    simpa using (hasDerivAt_id p).const_mul lam
  exact ⟨solvedPath_hasDerivAt isOpen_Ioi (convex_Ioi (0 : ℝ)) hv' hv2 hs hfoc,
    div_neg_of_pos_of_neg hlam (hv2 _ hfoc.self_of_nhds.1)⟩

/-- Feenstra, (5.4), p. 138, with differentiability of demand proved: under the hypotheses of
`equation_5_3_solved` and `p > 0`, the elasticity `−(dc/dp)(p/c)` exists, equals `−v'/(c v'')` and
is positive. -/
theorem equation_5_4_solved {v' v'' c : ℝ → ℝ} {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hv' : ∀ x, 0 < x → HasDerivAt v' (v'' x) x) (hv2 : ∀ x, 0 < x → v'' x < 0)
    (hfoc : ∀ᶠ q in 𝓝 p, 0 < c q ∧ v' (c q) = lam * q) :
    ∃ dc, HasDerivAt c dc p ∧ -(dc * p / c p) = krugmanElasticity v' v'' (c p) ∧
      0 < krugmanElasticity v' v'' (c p) := by
  obtain ⟨hd, -⟩ := equation_5_3_solved hlam hv' hv2 hfoc
  obtain ⟨hc0, hf⟩ := hfoc.self_of_nhds
  have h2 := hv2 _ hc0
  refine ⟨_, hd, ?_, ?_⟩
  · rw [krugmanElasticity, hf]
    have := h2.ne
    field_simp
  · rw [krugmanElasticity, hf]
    exact div_pos_of_neg_of_neg (by nlinarith) (mul_neg_of_pos_of_neg hc0 h2)

/-- A concrete instance of `krugmanDemand_exists`, `equation_5_3_solved` and `equation_5_4_solved`
(non-vacuity): `v(x) = x − x²/2` (linear demand), `λ = 1`. The demand function is `c(p) = 1 − p` for
`p < 1`; at `p = 2/3` it has `c = 1/3`, `dc/dp = −1` and elasticity `2`. -/
theorem krugmanDemand_linear_example :
    (∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - 1 * x) x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 1 - 1 * x) (-1) x) ∧
      (∀ᶠ q in 𝓝 (2 / 3 : ℝ), 0 < 1 - q ∧ 1 - 1 * (1 - q) = 1 * q) ∧
      HasDerivAt (fun q : ℝ => 1 - q) (1 / -1) (2 / 3) ∧
      krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1) (1 - 2 / 3) = 2 ∧
      ∃ dc, HasDerivAt (fun q : ℝ => 1 - q) dc (2 / 3) ∧ -(dc * (2 / 3) / (1 - 2 / 3)) = 2 := by
  have h1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - 1 * x) x := fun x _ =>
    ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)
  have h2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 1 - 1 * x) (-1) x := fun x _ =>
    (((hasDerivAt_id x).const_mul 1).const_sub 1).congr_deriv (by norm_num)
  have hlt : ∀ᶠ q in 𝓝 (2 / 3 : ℝ), q < 1 := Iio_mem_nhds (by norm_num)
  have hfoc : ∀ᶠ q in 𝓝 (2 / 3 : ℝ), 0 < 1 - q ∧ 1 - 1 * (1 - q) = 1 * q :=
    hlt.mono fun q hq => ⟨by linarith, by ring⟩
  have he : krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1) (1 - 2 / 3) = 2 := by
    simp only [krugmanElasticity]; norm_num
  have h3 := equation_5_3_solved (v' := fun x => 1 - 1 * x) (v'' := fun _ => -1)
    (c := fun q => 1 - q) one_pos h2 (fun _ _ => by norm_num) hfoc
  obtain ⟨dc, hd, hdc, -⟩ := equation_5_4_solved (v' := fun x => 1 - 1 * x) (v'' := fun _ => -1)
    (c := fun q => 1 - q) one_pos (by norm_num) h2 (fun _ _ => by norm_num) hfoc
  exact ⟨h1, h2, hfoc, h3.1, he, dc, hd, hdc.trans he⟩

/-! ### (5.6)–(5.9): the equilibrium as a function of the labour force -/

/-- Feenstra, (5.6)–(5.7), pp. 139–140, solved for `L`: with `η(c) > 1`, `c, β, L > 0`, PP = ZZ
holds iff `α(η(c) − 1)/(βc) = L`, i.e. firm output is `Lc = α(η − 1)/β`. -/
theorem krugman_equilibrium_iff_labour {α β L c : ℝ} {η : ℝ → ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hc : 0 < c) (h1 : 1 < η c) :
    krugmanPP β η c = krugmanZZ α β L c ↔ α * (η c - 1) / (β * c) = L := by
  have h0 : η c - 1 ≠ 0 := by linarith
  have hLc : L * c ≠ 0 := (mul_pos hL hc).ne'
  have e : krugmanPP β η c = β / (η c - 1) + β := by
    rw [krugmanPP]; field_simp; ring
  rw [e, krugmanZZ, add_left_inj, div_eq_div_iff h0 hLc, div_eq_iff (mul_pos hβ hc).ne']
  constructor <;> intro h <;> linarith

/-- The derivative of the labour force `α(η(c) − 1)/(βc)` that supports consumption `c`, negative
when `η' < 0` and `η > 1`. -/
theorem krugman_labour_hasDerivAt {α β c dη : ℝ} {η : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 < c) (hη : HasDerivAt η dη c) (hdη : dη < 0) (h1 : 1 < η c) :
    HasDerivAt (fun x => α * (η x - 1) / (β * x)) (α * (c * dη - (η c - 1)) / (β * c ^ 2)) c ∧
      α * (c * dη - (η c - 1)) / (β * c ^ 2) < 0 := by
  have hcd : c * dη < 0 := mul_neg_of_pos_of_neg hc hdη
  constructor
  · have h := ((hη.sub_const 1).const_mul α).div ((hasDerivAt_id c).const_mul β)
      (mul_pos hβ hc).ne'
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith)) (by positivity)

/-- Feenstra, pp. 140–141, Figure 5.2: the equilibrium of (5.6)–(5.7) as a function of the labour
force, constructed. `η` is differentiable with `η' < 0` and `η > 1` on an open interval `S` of
positive consumptions, and `c₀ ∈ S` solves PP = ZZ at `L₀ > 0`. Then for `L` near `L₀` there is
exactly one equilibrium `c(L)` in `S`, `c(L₀) = c₀`, and `c` is differentiable at `L₀` with
`dc/dL = βc₀²/(α(c₀η' − (η − 1)))`. -/
theorem krugman_equilibrium_path_exists {α β L₀ c₀ : ℝ} {η η' : ℝ → ℝ} {S : Set ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hS : IsOpen S) (hSc : Convex ℝ S) (hS0 : S ⊆ Ioi 0)
    (hη : ∀ c ∈ S, HasDerivAt η (η' c) c) (hη' : ∀ c ∈ S, η' c < 0) (h1 : ∀ c ∈ S, 1 < η c)
    (hL₀ : 0 < L₀) (hc₀ : c₀ ∈ S) (he₀ : krugmanPP β η c₀ = krugmanZZ α β L₀ c₀) :
    ∃ c : ℝ → ℝ, c L₀ = c₀ ∧
      (∀ᶠ L in 𝓝 L₀, c L ∈ S ∧ krugmanPP β η (c L) = krugmanZZ α β L (c L) ∧
        ∀ x ∈ S, krugmanPP β η x = krugmanZZ α β L x → x = c L) ∧
      HasDerivAt c (β * c₀ ^ 2 / (α * (c₀ * η' c₀ - (η c₀ - 1)))) L₀ := by
  have hd := fun c (hc : c ∈ S) =>
    krugman_labour_hasDerivAt hα hβ (hS0 hc) (hη c hc) (hη' c hc) (h1 c hc)
  obtain ⟨hanti, hopen, g, hg⟩ := solvedPath_inverse hS hSc (fun c hc => (hd c hc).1)
    fun c hc => (hd c hc).2
  have hl₀ := (krugman_equilibrium_iff_labour (α := α) hβ hL₀ (hS0 hc₀) (h1 c₀ hc₀)).1 he₀
  have hmem : L₀ ∈ (fun x => α * (η x - 1) / (β * x)) '' S := ⟨c₀, hc₀, hl₀⟩
  obtain ⟨g1, g2, g3⟩ := hg L₀ hmem
  have hg0 : g L₀ = c₀ := hanti.injOn g1 hc₀ (g2.trans hl₀.symm)
  refine ⟨g, hg0, ?_, ?_⟩
  · filter_upwards [hopen.mem_nhds hmem, Ioi_mem_nhds hL₀] with L hL hLpos
    obtain ⟨k1, k2, -⟩ := hg L hL
    refine ⟨k1, (krugman_equilibrium_iff_labour hβ hLpos (hS0 k1) (h1 _ k1)).2 k2,
      fun x hx hxe => ?_⟩
    exact hanti.injOn hx k1
      (((krugman_equilibrium_iff_labour hβ hLpos (hS0 hx) (h1 x hx)).1 hxe).trans k2.symm)
  · rw [hg0] at g3
    exact g3.congr_deriv (inv_div _ _)

/-- Feenstra, p. 141, the effects of a larger labour force as derivatives, with differentiability
proved. `η` is differentiable with `η' < 0` and `η > 1` on an open interval `S` of positive
consumptions; `c(L) ∈ S` solves PP = ZZ, (5.6)–(5.7), for `L` near `L₀ > 0` (such a path exists by
`krugman_equilibrium_path_exists`). Then at `L₀`: `dc/dL = βc²/(α(cη' − (η − 1))) < 0`; `p/w` falls;
firm output `y = Lc` rises; the varieties `Lₕ/(α + βy)` produced in a country of given size `Lₕ`
fall; and total variety (5.9), `N = 1/(α/L + βc)`, rises. -/
theorem krugman_equilibrium_solved {α β L₀ : ℝ} {η η' c : ℝ → ℝ} {S : Set ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hS : IsOpen S) (hSc : Convex ℝ S) (hS0 : S ⊆ Ioi 0)
    (hη : ∀ c ∈ S, HasDerivAt η (η' c) c) (hη' : ∀ c ∈ S, η' c < 0) (h1 : ∀ c ∈ S, 1 < η c)
    (hL₀ : 0 < L₀)
    (he : ∀ᶠ L in 𝓝 L₀, c L ∈ S ∧ krugmanPP β η (c L) = krugmanZZ α β L (c L)) :
    (HasDerivAt c (β * c L₀ ^ 2 / (α * (c L₀ * η' (c L₀) - (η (c L₀) - 1)))) L₀ ∧
        β * c L₀ ^ 2 / (α * (c L₀ * η' (c L₀) - (η (c L₀) - 1))) < 0) ∧
      (∃ dP < 0, HasDerivAt (fun L => krugmanPP β η (c L)) dP L₀) ∧
      (∃ dy > 0, HasDerivAt (fun L => L * c L) dy L₀) ∧
      (∀ Lₕ : ℝ, 0 < Lₕ → ∃ dn < 0, HasDerivAt (fun L => Lₕ / (α + β * (L * c L))) dn L₀) ∧
      ∃ dN > 0, HasDerivAt (fun L => 1 / (α / L + β * c L)) dN L₀ := by
  have hd := fun c (hc : c ∈ S) =>
    krugman_labour_hasDerivAt hα hβ (hS0 hc) (hη c hc) (hη' c hc) (h1 c hc)
  have hpath : ∀ᶠ L in 𝓝 L₀, c L ∈ S ∧ α * (η (c L) - 1) / (β * c L) = L := by
    filter_upwards [he, Ioi_mem_nhds hL₀] with L hL hLpos
    exact ⟨hL.1, (krugman_equilibrium_iff_labour hβ hLpos (hS0 hL.1) (h1 _ hL.1)).1 hL.2⟩
  have hdc := solvedPath_hasDerivAt hS hSc (fun c hc => (hd c hc).1) (fun c hc => (hd c hc).2)
    (hasDerivAt_id L₀) hpath
  rw [one_div_div] at hdc
  obtain ⟨hcS, hl₀⟩ := hpath.self_of_nhds
  have hc0 : 0 < c L₀ := hS0 hcS
  have hη0 := hη _ hcS
  have hd0 := hη' _ hcS
  have h10 := h1 _ hcS
  have hcd : c L₀ * η' (c L₀) < 0 := mul_neg_of_pos_of_neg hc0 hd0
  have hden : c L₀ * η' (c L₀) - (η (c L₀) - 1) < 0 := by linarith
  have hneg : β * c L₀ ^ 2 / (α * (c L₀ * η' (c L₀) - (η (c L₀) - 1))) < 0 :=
    div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hα hden)
  -- firm output
  have hy := (hasDerivAt_id L₀).mul hdc
  have hypos : 0 < 1 * c L₀ +
      L₀ * (β * c L₀ ^ 2 / (α * (c L₀ * η' (c L₀) - (η (c L₀) - 1)))) := by
    have e : 1 * c L₀ + L₀ * (β * c L₀ ^ 2 / (α * (c L₀ * η' (c L₀) - (η (c L₀) - 1)))) =
        c L₀ * (c L₀ * η' (c L₀)) / (c L₀ * η' (c L₀) - (η (c L₀) - 1)) := by
      have hne := hden.ne
      have hL' : L₀ * (β * c L₀) = α * (η (c L₀) - 1) := by
        rw [eq_comm, ← div_eq_iff (mul_pos hβ hc0).ne']; exact hl₀
      field_simp
      linear_combination hL'
    rw [e]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc0 hcd) hden
  refine ⟨⟨hdc, hneg⟩, ?_, ⟨_, hypos, hy⟩, fun Lₕ hLₕ => ?_, ?_⟩
  · -- the PP curve
    have hηc := hη0.comp L₀ hdc
    have h := (hηc.const_mul β).div (hηc.sub_const 1) (by simp only [Function.comp]; linarith)
    refine ⟨_, ?_, h⟩
    simp only [Function.comp]
    refine div_neg_of_neg_of_pos ?_ (by nlinarith)
    have := mul_pos hβ (mul_pos_of_neg_of_neg hd0 hneg)
    nlinarith
  · have hpos : 0 < α + β * (L₀ * c L₀) := by positivity
    have h := (hasDerivAt_const L₀ Lₕ).div ((hy.const_mul β).const_add α) hpos.ne'
    refine ⟨_, ?_, h⟩
    refine div_neg_of_neg_of_pos ?_ (by simp only [Pi.mul_apply, id]; positivity)
    have := mul_pos hLₕ (mul_pos hβ hypos)
    simp only [zero_mul, zero_sub, neg_lt_zero, id]
    exact this
  · have hpos : 0 < α / L₀ + β * c L₀ := by positivity
    have h := (hasDerivAt_const L₀ (1 : ℝ)).div
      (((hasDerivAt_const L₀ α).div (hasDerivAt_id L₀) hL₀.ne').add (hdc.const_mul β)) hpos.ne'
    refine ⟨_, ?_, h⟩
    refine div_pos ?_ (pow_pos hpos 2)
    have e1 : (0 * id L₀ - α * 1) / id L₀ ^ 2 < 0 := by
      simp only [id, zero_mul, zero_sub, mul_one]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have e2 := mul_neg_of_pos_of_neg hβ hneg
    linarith

/-- Feenstra, pp. 138–141, from preferences: on an open interval `S` of positive consumptions
`v' > 0 > v''`, demand is "less convex" than constant elasticity (`v''' <`
`krugmanCurvatureThreshold`, which is `dη/dc < 0`) and `η = −v'/(c v'') > 1`. If `c₀ ∈ S` solves
PP = ZZ at `L₀ > 0`, the equilibrium `c(L)` exists, is unique in `S` for `L` near `L₀`, and at `L₀`
it is differentiable with `c` and `p/w` falling, firm output rising, varieties per country of given
size falling and total variety rising in `L`. -/
theorem krugman_equilibrium_preferences_solved {α β L₀ c₀ : ℝ} {v1 v2 v3 : ℝ → ℝ} {S : Set ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : IsOpen S) (hSc : Convex ℝ S) (hS0 : S ⊆ Ioi 0)
    (hv1 : ∀ c ∈ S, HasDerivAt v1 (v2 c) c) (hv2 : ∀ c ∈ S, HasDerivAt v2 (v3 c) c)
    (h1pos : ∀ c ∈ S, 0 < v1 c) (h2neg : ∀ c ∈ S, v2 c < 0)
    (h3 : ∀ c ∈ S, v3 c < krugmanCurvatureThreshold c (v1 c) (v2 c))
    (h1 : ∀ c ∈ S, 1 < krugmanElasticity v1 v2 c) (hL₀ : 0 < L₀) (hc₀ : c₀ ∈ S)
    (he₀ : krugmanPP β (krugmanElasticity v1 v2) c₀ = krugmanZZ α β L₀ c₀) :
    ∃ c : ℝ → ℝ, c L₀ = c₀ ∧
      (∀ᶠ L in 𝓝 L₀, c L ∈ S ∧
        krugmanPP β (krugmanElasticity v1 v2) (c L) = krugmanZZ α β L (c L) ∧
        ∀ x ∈ S, krugmanPP β (krugmanElasticity v1 v2) x = krugmanZZ α β L x → x = c L) ∧
      (∃ dc < 0, HasDerivAt c dc L₀) ∧
      (∃ dP < 0, HasDerivAt (fun L => krugmanPP β (krugmanElasticity v1 v2) (c L)) dP L₀) ∧
      (∃ dy > 0, HasDerivAt (fun L => L * c L) dy L₀) ∧
      (∀ Lₕ : ℝ, 0 < Lₕ → ∃ dn < 0, HasDerivAt (fun L => Lₕ / (α + β * (L * c L))) dn L₀) ∧
      ∃ dN > 0, HasDerivAt (fun L => 1 / (α / L + β * c L)) dN L₀ := by
  have hη := fun c (hc : c ∈ S) => krugmanElasticity_hasDerivAt (hv1 c hc) (hv2 c hc)
    (mul_neg_of_pos_of_neg (hS0 hc) (h2neg c hc)).ne
  have hη' := fun c (hc : c ∈ S) =>
    (krugmanElasticity_deriv_neg_iff (hS0 hc) (h1pos c hc) (h2neg c hc)).2 (h3 c hc)
  obtain ⟨c, hc0, hc, -⟩ := krugman_equilibrium_path_exists
    (η' := fun c => -((v2 c * (c * v2 c) - v1 c * (v2 c + c * v3 c)) / (c * v2 c) ^ 2))
    hα hβ hS hSc hS0 hη hη' h1 hL₀ hc₀ he₀
  obtain ⟨⟨a1, a2⟩, b⟩ := krugman_equilibrium_solved
    (η' := fun c => -((v2 c * (c * v2 c) - v1 c * (v2 c + c * v3 c)) / (c * v2 c) ^ 2))
    hα hβ hS hSc hS0 hη hη' h1 hL₀ (hc.mono fun L hL => ⟨hL.1, hL.2.1⟩)
  exact ⟨c, hc0, hc, ⟨_, a2, a1⟩, b⟩

/-- A concrete instance of the equilibrium path (non-vacuity of `krugman_equilibrium_path_exists`
and `krugman_equilibrium_solved`): linear demand `v'(c) = 1 − c`, `α = β = 1`, `S = (0, 2/5)`. For
`L` near `3` the equilibrium is `c(L) = (√(1 + L) − 1)/L`; at `L = 3` it is `1/3`, with
`dc/dL = −1/36`, firm output rising and total variety rising. -/
theorem krugman_equilibrium_linear_example :
    (√(1 + 3) - 1) / 3 = (1 / 3 : ℝ) ∧
      (∀ᶠ L in 𝓝 (3 : ℝ), (√(1 + L) - 1) / L ∈ Ioo (0 : ℝ) (2 / 5) ∧
        krugmanPP 1 (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) ((√(1 + L) - 1) / L) =
          krugmanZZ 1 1 L ((√(1 + L) - 1) / L)) ∧
      HasDerivAt (fun L : ℝ => (√(1 + L) - 1) / L) (-1 / 36) 3 ∧
      (∃ dy > 0, HasDerivAt (fun L : ℝ => L * ((√(1 + L) - 1) / L)) dy 3) ∧
      ∃ dN > 0, HasDerivAt (fun L : ℝ => 1 / (1 / L + 1 * ((√(1 + L) - 1) / L))) dN 3 := by
  have h4 : √(1 + 3) = (2 : ℝ) := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hc3 : (√(1 + 3) - 1) / 3 = (1 / 3 : ℝ) := by rw [h4]; norm_num
  obtain ⟨-, h1, -⟩ := krugman_linear_example
  have hη : ∀ c ∈ Ioo (0 : ℝ) (2 / 5),
      HasDerivAt (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) (-1 / c ^ 2) c := by
    intro c hc
    have hc0 := hc.1
    have h := krugmanElasticity_hasDerivAt (v' := fun x : ℝ => 1 - 1 * x) (v'' := fun _ => -1)
      (v3 := 0) (c := c) (((hasDerivAt_id c).const_mul 1).const_sub 1 |>.congr_deriv (by norm_num))
      (hasDerivAt_const c _) (by simp only [mul_neg, mul_one]; linarith)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hcont : ContinuousAt (fun L : ℝ => (√(1 + L) - 1) / L) 3 :=
    ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).sub
      continuous_const).continuousAt.div continuousAt_id (by norm_num)
  have he : ∀ᶠ L in 𝓝 (3 : ℝ), (√(1 + L) - 1) / L ∈ Ioo (0 : ℝ) (2 / 5) ∧
      krugmanPP 1 (krugmanElasticity (fun x => 1 - 1 * x) (fun _ => -1)) ((√(1 + L) - 1) / L) =
        krugmanZZ 1 1 L ((√(1 + L) - 1) / L) := by
    filter_upwards [hcont.eventually (Ioo_mem_nhds (a := 0) (b := 2 / 5)
      (by simp only [hc3]; norm_num) (by simp only [hc3]; norm_num)),
      Ioi_mem_nhds (by norm_num : (0 : ℝ) < 3)] with L hL hL0
    have hL0' : (0 : ℝ) < L := hL0
    refine ⟨hL, (krugman_equilibrium_iff_labour one_pos hL0' hL.1 (h1 _ hL)).2 ?_⟩
    have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + L)
    have hc := hL.1
    set c := (√(1 + L) - 1) / L with hcdef
    have hLc : L * c + 1 = √(1 + L) := by rw [hcdef]; field_simp; ring
    rw [← hLc] at hs
    have hq : L * c ^ 2 + 2 * c = 1 := by
      have : L * (L * c ^ 2 + 2 * c - 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 this with h | h <;> linarith
    simp only [krugmanElasticity]
    field_simp
    linarith
  obtain ⟨⟨a, -⟩, -, b, -, d⟩ := krugman_equilibrium_solved
    (η' := fun c => -1 / c ^ 2) one_pos one_pos isOpen_Ioo (convex_Ioo (0 : ℝ) (2 / 5))
    (fun x hx => hx.1) hη (fun c hc => div_neg_of_neg_of_pos (by norm_num) (pow_pos hc.1 2)) h1
    (by norm_num) he
  refine ⟨hc3, he, a.congr_deriv ?_, b, d⟩
  simp only [hc3, krugmanElasticity]
  norm_num

end Feenstra.GravityIncreasingReturns

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The home market effect from primitives

Feenstra, *Advanced International Trade* (2004), Chapter 5, pp. 163–165, (5.40)–(5.47) and the
Krugman (1980) theorem. `HomeMarket.lean` takes the paths of the price indexes and of the numbers
of products as differentiable, and (5.44) as a hypothesis of the theorem. Here they are derived from
the level equations: demand (5.40), the price index (5.25) and market clearing (5.41), with wages
one, f.o.b. prices `pⁱ`, iceberg costs `Tⁱʲ` (`pⁱʲ = Tⁱʲpⁱ`) and firm output `ȳ` fixed
(`homeMarketEquilibrium`). Only the labour forces `Lʲ(t)` are assumed differentiable.

* (5.42) for one country: the price index is differentiable because it is an explicit function of
  `Lʲ` (`equation_5_42_solved`).
* Any finite number of countries, with the matrix `(Tⁱʲ)^{1−σ}` nonsingular
  (`homeMarketCostMatrix`; equivalently the text's `Φ` invertible,
  `homeMarket_share_det_ne_zero_iff`): (5.41) determines every consumption `cⁱʲ` whatever the
  labour forces, so the text's guess that `cⁱʲ` stays fixed is a theorem
  (`homeMarket_consumption_fixed`); equilibrium is then the system `Σᵢ Nⁱ(pⁱʲ)^{1−σ} = kʲLʲ`,
  linear in `N` (`homeMarket_equilibrium_iff`), solved by the inverse matrix
  (`homeMarket_linear_iff`). So the path `N(t)` exists, is locally unique and is differentiable
  (`homeMarket_path_exists`), and every equilibrium path satisfies (5.42), (5.43) and (5.44)
  (`equation_5_43_solved`, `equation_5_44_solved`).
* Two countries with `Tⁱⁱ = 1`, `T¹²T²¹ > 1`, `σ > 1`: the assumption `φ¹¹ > φ¹²` is derived
  (`homeMarket_share_lt`), and (5.47) follows (`equation_5_47_solved`).
* **Krugman (1980)**, technology `α + βy`, `σ > 1`, common iceberg cost `τ > 1`, `θ = τ^{1−σ}`:
  equilibrium in closed form, `N¹ = φ(L¹ − θL²)/(σα(1 − θ))` (`krugman1980_equilibrium_iff`), which
  exists iff `θ < L¹/L² < 1/θ` (`krugman1980_exists_iff`); exports `Nⁱσαθ/(1 + θ)`
  (`krugman1980_exports`). The larger country produces more than proportionally more products and is
  the net exporter, for any size difference (`krugman1980_global_solved`) and locally from symmetry
  as in the text (`krugman1980_path_exists`, `krugman1980_solved`,
  `krugman1980_netExporter_printed_false_solved`); instance `krugman1980_solved_example`.
-/

namespace Feenstra.GravityIncreasingReturns

open Real Finset Filter Topology Matrix

/-! ### (5.42): the price index is explicit -/

/-- Feenstra, (5.42), p. 164, with differentiability of the price index proved: if near `t₀` the
demand (5.40) `(p/P)^{−σ}φL/P` stays equal to a constant `c` (`p, φ, L, P > 0`, `σ ≠ 1`) and `ln L`
has derivative `L̂` at `t₀`, then `ln P` is differentiable at `t₀` with `P̂ = −L̂/(σ − 1)`, i.e.
`0 = (σ − 1)P̂ + L̂`. -/
theorem equation_5_42_solved {L P : ℝ → ℝ} {p φ σ c t₀ Lhat : ℝ} (hp : 0 < p) (hφ : 0 < φ)
    (hσ : σ ≠ 1) (hLP : ∀ᶠ t in 𝓝 t₀, 0 < L t ∧ 0 < P t)
    (hc : ∀ᶠ t in 𝓝 t₀, (p / P t) ^ (-σ) * (φ * L t / P t) = c)
    (hLd : HasDerivAt (fun t => log (L t)) Lhat t₀) :
    HasDerivAt (fun t => log (P t)) (-Lhat / (σ - 1)) t₀ ∧
      0 = (σ - 1) * (-Lhat / (σ - 1)) + Lhat := by
  have hs : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ
  refine ⟨?_, by field_simp; ring⟩
  have h : (fun t => log (P t)) =ᶠ[𝓝 t₀]
      fun t => (log c + σ * log p - log φ - log (L t)) / (σ - 1) := by
    filter_upwards [hLP, hc] with t ht hct
    obtain ⟨hL, hP⟩ := ht
    have hq : 0 < p / P t := div_pos hp hP
    rw [← hct, log_mul (rpow_pos_of_pos hq _).ne' (div_pos (mul_pos hφ hL) hP).ne', log_rpow hq,
      log_div hp.ne' hP.ne', log_div (mul_pos hφ hL).ne' hP.ne', log_mul hφ.ne' hL.ne',
      eq_div_iff hs]
    ring
  exact ((hLd.const_sub (log c + σ * log p - log φ)).div_const (σ - 1)).congr_of_eventuallyEq h

/-! ### The level system for any number of countries -/

/-- Positive differentiable labour forces stay positive near `t₀`. -/
theorem homeMarket_labour_eventually_pos {κ : Type*} [Finite κ] {L : ℝ → κ → ℝ} {dL : κ → ℝ}
    {t₀ : ℝ} (hL₀ : ∀ j, 0 < L t₀ j) (hLd : ∀ j, HasDerivAt (fun t => L t j) (dL j) t₀) :
    ∀ᶠ t in 𝓝 t₀, ∀ j, 0 < L t j :=
  eventually_all.2 fun j => (hLd j).continuousAt.eventually (Ioi_mem_nhds (hL₀ j))

variable {ι : Type*} [Fintype ι]

/-- The matrix `(Tⁱʲ)^{1−σ}` of iceberg costs that governs (5.41) and (5.25). -/
noncomputable def homeMarketCostMatrix (T : ι → ι → ℝ) (σ : ℝ) : Matrix ι ι ℝ :=
  fun i j => T i j ^ (1 - σ)

/-- The sum `Σᵢ Nⁱ(pⁱʲ)^{1−σ}` inside the price index (5.25) of country `j`, `pⁱʲ = Tⁱʲpⁱ`; it is
`(Pʲ)^{1−σ}` and is linear in `N`. -/
noncomputable def homeMarketIndexSum (T : ι → ι → ℝ) (p : ι → ℝ) (σ : ℝ) (N : ι → ℝ) (j : ι) : ℝ :=
  ∑ i, N i * (T i j * p i) ^ (1 - σ)

/-- Consumption `cⁱʲ`, (5.40), p. 163, of a product from country `i` in country `j`: the CES demand
at prices `pᵏʲ = Tᵏʲpᵏ` and expenditure `φLʲ`. -/
noncomputable def homeMarketConsumption (T : ι → ι → ℝ) (p : ι → ℝ) (σ φ : ℝ) (L N : ι → ℝ)
    (i j : ι) : ℝ :=
  borderDemand N (fun k => T k j * p k) σ (φ * L j) i

/-- The share `φⁱʲ = Nⁱ(pⁱʲ/Pʲ)^{1−σ}` of (5.43), p. 164. -/
noncomputable def homeMarketShare (T : ι → ι → ℝ) (p : ι → ℝ) (σ : ℝ) (N : ι → ℝ) (i j : ι) : ℝ :=
  N i * (T i j * p i / borderPriceIndex N (fun k => T k j * p k) σ) ^ (1 - σ)

/-- Exports `Xⁱʲ = Nⁱpⁱʲcⁱʲ` of the differentiated good from `i` to `j` (p. 165). -/
noncomputable def homeMarketExports (T : ι → ι → ℝ) (p : ι → ℝ) (σ φ : ℝ) (L N : ι → ℝ)
    (i j : ι) : ℝ :=
  N i * (T i j * p i) * homeMarketConsumption T p σ φ L N i j

/-- Equilibrium of the home market model, p. 163, given f.o.b. prices `pⁱ`, iceberg costs `Tⁱʲ`,
zero-profit firm output `y` and labour forces `L` (wages one): every country produces a positive
number of products and every product market clears, (5.41) `y = Σⱼ cⁱʲTⁱʲ`, with `cⁱʲ` the demand
(5.40) at the price index (5.25). -/
def homeMarketEquilibrium (T : ι → ι → ℝ) (p : ι → ℝ) (σ φ y : ℝ) (L N : ι → ℝ) : Prop :=
  (∀ i, 0 < N i) ∧ ∀ i, ∑ j, T i j * homeMarketConsumption T p σ φ L N i j = y

variable {T : ι → ι → ℝ} {p : ι → ℝ} {σ φ y : ℝ}

/-- The sum in the price index is positive. -/
theorem homeMarketIndexSum_pos [Nonempty ι] {N : ι → ℝ} (hT : ∀ i j, 0 < T i j)
    (hp : ∀ i, 0 < p i) (hN : ∀ i, 0 < N i) (j : ι) : 0 < homeMarketIndexSum T p σ N j :=
  sum_pos (fun i _ => mul_pos (hN i) (rpow_pos_of_pos (mul_pos (hT i j) (hp i)) _)) univ_nonempty

/-- The shares `φⁱʲ` as `Nⁱ(pⁱʲ)^{1−σ}` over their sum. -/
theorem homeMarketShare_eq [Nonempty ι] {N : ι → ℝ} (hT : ∀ i j, 0 < T i j) (hp : ∀ i, 0 < p i)
    (hσ : σ ≠ 1) (hN : ∀ i, 0 < N i) (i j : ι) :
    homeMarketShare T p σ N i j =
      N i * (T i j * p i) ^ (1 - σ) / homeMarketIndexSum T p σ N j := by
  have hq : ∀ k, 0 < T k j * p k := fun k => mul_pos (hT k j) (hp k)
  rw [homeMarketShare, div_rpow (hq i).le (borderPriceIndex_pos hN hq).le,
    borderPriceIndex_rpow hN hq hσ, homeMarketIndexSum, mul_div_assoc]

/-- Shipments of one product: `Tⁱʲcⁱʲ = (Tⁱʲ)^{1−σ}(pⁱ)^{−σ}·φLʲ/Σₖ Nᵏ(pᵏʲ)^{1−σ}`. -/
theorem homeMarket_shipment_eq [Nonempty ι] {L N : ι → ℝ} (hT : ∀ i j, 0 < T i j)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hN : ∀ i, 0 < N i) (i j : ι) :
    T i j * homeMarketConsumption T p σ φ L N i j =
      T i j ^ (1 - σ) * p i ^ (-σ) * (φ * L j / homeMarketIndexSum T p σ N j) := by
  have hq : ∀ k, 0 < T k j * p k := fun k => mul_pos (hT k j) (hp k)
  have hP := borderPriceIndex_pos (σ := σ) hN hq
  have h := border_value_identity (σ := σ) (Y := φ * L j) (hq i) hP
  rw [div_rpow (hq i).le hP.le (1 - σ), borderPriceIndex_rpow hN hq hσ,
    mul_rpow (hT i j).le (hp i).le, show p i ^ (1 - σ) = p i * p i ^ (-σ) by
      rw [sub_eq_add_neg, rpow_add (hp i), rpow_one]] at h
  have hne := (hp i).ne'
  refine mul_left_cancel₀ hne ?_
  rw [homeMarketConsumption, borderDemand, homeMarketIndexSum]
  linear_combination h

variable [DecidableEq ι]

/-- The condition used below, `(Tⁱʲ)^{1−σ}` nonsingular, is the text's condition (p. 164) that the
matrix of expenditure shares `Φ = [φⁱʲ]` is invertible: `Φ` is `(Tⁱʲ)^{1−σ}` with rows and columns
scaled by positive numbers. -/
theorem homeMarket_share_det_ne_zero_iff [Nonempty ι] {N : ι → ℝ} (hT : ∀ i j, 0 < T i j)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hN : ∀ i, 0 < N i) :
    (Matrix.of (homeMarketShare T p σ N)).det ≠ 0 ↔ (homeMarketCostMatrix T σ).det ≠ 0 := by
  have e : Matrix.of (homeMarketShare T p σ N) = diagonal (fun i => N i * p i ^ (1 - σ)) *
      homeMarketCostMatrix T σ * diagonal (fun j => (homeMarketIndexSum T p σ N j)⁻¹) := by
    ext i j
    rw [mul_diagonal, diagonal_mul, of_apply, homeMarketShare_eq hT hp hσ hN,
      mul_rpow (hT i j).le (hp i).le, homeMarketCostMatrix, div_eq_mul_inv]
    ring
  have h1 : ∏ i, N i * p i ^ (1 - σ) ≠ 0 :=
    (prod_pos fun i _ => mul_pos (hN i) (rpow_pos_of_pos (hp i) _)).ne'
  have h2 : ∏ j, (homeMarketIndexSum T p σ N j)⁻¹ ≠ 0 :=
    (prod_pos fun j _ => inv_pos.2 (homeMarketIndexSum_pos hT hp hN j)).ne'
  rw [e, det_mul, det_mul, det_diagonal, det_diagonal]
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero, zero_mul])
  · exact fun h => mul_ne_zero (mul_ne_zero h1 h) h2

/-- Market clearing (5.41) fixes the terms `φLʲ/(Pʲ)^{1−σ}`: with the matrix `(Tⁱʲ)^{1−σ}`
nonsingular they are the same in any two equilibria, whatever the labour forces. -/
theorem homeMarket_scale_fixed [Nonempty ι] {L N L' N' : ι → ℝ} (hT : ∀ i j, 0 < T i j)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hdet : (homeMarketCostMatrix T σ).det ≠ 0)
    (he : homeMarketEquilibrium T p σ φ y L N) (he' : homeMarketEquilibrium T p σ φ y L' N')
    (j : ι) :
    φ * L j / homeMarketIndexSum T p σ N j = φ * L' j / homeMarketIndexSum T p σ N' j := by
  have hz : (homeMarketCostMatrix T σ) *ᵥ (fun j => φ * L j / homeMarketIndexSum T p σ N j -
      φ * L' j / homeMarketIndexSum T p σ N' j) = 0 := by
    funext i
    have h1 := he.2 i
    have h2 := he'.2 i
    simp only [homeMarket_shipment_eq hT hp hσ he.1] at h1
    simp only [homeMarket_shipment_eq hT hp hσ he'.1] at h2
    have hpi := (rpow_pos_of_pos (hp i) (-σ)).ne'
    refine mul_left_cancel₀ hpi ?_
    simp only [mulVec, dotProduct, homeMarketCostMatrix, Pi.zero_apply, mul_zero]
    rw [mul_sum, ← sub_eq_zero.2 (h1.trans h2.symm), ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have := congrFun (eq_zero_of_mulVec_eq_zero hdet hz) j
  simp only [Pi.zero_apply] at this
  linarith

/-- Feenstra, p. 164, the text's guess proved: "suppose that consumption of every variety in each
country is fixed". If the matrix `(Tⁱʲ)^{1−σ}` is nonsingular, then for given prices and firm output
`cⁱʲ` is the same in any two equilibria, whatever the labour forces. -/
theorem homeMarket_consumption_fixed [Nonempty ι] {L N L' N' : ι → ℝ} (hT : ∀ i j, 0 < T i j)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hdet : (homeMarketCostMatrix T σ).det ≠ 0)
    (he : homeMarketEquilibrium T p σ φ y L N) (he' : homeMarketEquilibrium T p σ φ y L' N')
    (i j : ι) :
    homeMarketConsumption T p σ φ L N i j = homeMarketConsumption T p σ φ L' N' i j := by
  refine mul_left_cancel₀ (hT i j).ne' ?_
  rw [homeMarket_shipment_eq hT hp hσ he.1, homeMarket_shipment_eq hT hp hσ he'.1,
    homeMarket_scale_fixed hT hp hσ hdet he he' j]

/-- The level form of (5.42), p. 164. Let `(L₀, N₀)` be an equilibrium and the matrix `(Tⁱʲ)^{1−σ}`
nonsingular. For labour forces `L > 0` and numbers of products `N > 0`, `(L, N)` is an equilibrium
iff `(Pʲ)^{1−σ} = Σᵢ Nⁱ(pⁱʲ)^{1−σ}` is proportional to `Lʲ` in every country, with the factor of
proportionality of the initial equilibrium. This system is linear in `N`. -/
theorem homeMarket_equilibrium_iff [Nonempty ι] {L N L₀ N₀ : ι → ℝ} (hT : ∀ i j, 0 < T i j)
    (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hφ : 0 < φ) (hdet : (homeMarketCostMatrix T σ).det ≠ 0)
    (hL₀ : ∀ j, 0 < L₀ j) (he₀ : homeMarketEquilibrium T p σ φ y L₀ N₀) (hL : ∀ j, 0 < L j)
    (hN : ∀ i, 0 < N i) :
    homeMarketEquilibrium T p σ φ y L N ↔
      ∀ j, homeMarketIndexSum T p σ N j = L j / L₀ j * homeMarketIndexSum T p σ N₀ j := by
  have hS := homeMarketIndexSum_pos (σ := σ) hT hp hN
  have hS₀ := homeMarketIndexSum_pos (σ := σ) hT hp he₀.1
  constructor
  · intro he j
    have h := homeMarket_scale_fixed hT hp hσ hdet he he₀ j
    have a1 := (hS j).ne'
    have a2 := (hS₀ j).ne'
    have a3 := (hL₀ j).ne'
    have a4 := hφ.ne'
    field_simp at h ⊢
    linarith
  · intro h
    refine ⟨hN, fun i => ?_⟩
    rw [← he₀.2 i]
    refine sum_congr rfl fun j _ => ?_
    rw [homeMarket_shipment_eq hT hp hσ hN, homeMarket_shipment_eq hT hp hσ he₀.1, h j]
    have a2 := (hS₀ j).ne'
    have a3 := (hL₀ j).ne'
    have a4 := (hL j).ne'
    field_simp

/-- The system `Σᵢ Nⁱ(Tⁱʲpⁱ)^{1−σ} = rʲ` has exactly one solution `N`, obtained with the inverse of
the matrix `(Tⁱʲ)^{1−σ}` (for two countries, Cramer's rule). -/
theorem homeMarket_linear_iff {N r : ι → ℝ} (hT : ∀ i j, 0 < T i j) (hp : ∀ i, 0 < p i)
    (hdet : (homeMarketCostMatrix T σ).det ≠ 0) :
    (∀ j, homeMarketIndexSum T p σ N j = r j) ↔
      ∀ i, N i = (r ᵥ* (homeMarketCostMatrix T σ)⁻¹) i / p i ^ (1 - σ) := by
  have hu : IsUnit (homeMarketCostMatrix T σ).det := isUnit_iff_ne_zero.2 hdet
  have hq : ∀ i, p i ^ (1 - σ) ≠ 0 := fun i => (rpow_pos_of_pos (hp i) _).ne'
  have hsum : homeMarketIndexSum T p σ N =
      (fun i => N i * p i ^ (1 - σ)) ᵥ* homeMarketCostMatrix T σ := by
    funext j
    simp only [homeMarketIndexSum, vecMul, dotProduct, homeMarketCostMatrix]
    exact sum_congr rfl fun i _ => by rw [mul_rpow (hT i j).le (hp i).le]; ring
  rw [← funext_iff, hsum]
  constructor
  · intro h i
    rw [← h, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one, mul_div_cancel_right₀ _ (hq i)]
  · intro h
    have : (fun i => N i * p i ^ (1 - σ)) = r ᵥ* (homeMarketCostMatrix T σ)⁻¹ := by
      funext i
      rw [h i, div_mul_cancel₀ _ (hq i)]
    rw [this, vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]

/-- Feenstra, p. 164, "provided that there is a change in the number of products consistent with
`P̂ʲ`": the path `N(t)` exists. Let `N₀` be an equilibrium at `L(t₀) > 0`, let the matrix
`(Tⁱʲ)^{1−σ}` be nonsingular and every `Lʲ` differentiable at `t₀`. Then there is `N(t)` with
`N(t₀) = N₀` which for `t` near `t₀` is the only equilibrium at `L(t)`, and it is differentiable at
`t₀`. -/
theorem homeMarket_path_exists [Nonempty ι] {L : ℝ → ι → ℝ} {N₀ dL : ι → ℝ} {t₀ : ℝ}
    (hT : ∀ i j, 0 < T i j) (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hφ : 0 < φ)
    (hdet : (homeMarketCostMatrix T σ).det ≠ 0) (hL₀ : ∀ j, 0 < L t₀ j)
    (hLd : ∀ j, HasDerivAt (fun t => L t j) (dL j) t₀)
    (he₀ : homeMarketEquilibrium T p σ φ y (L t₀) N₀) :
    ∃ N : ℝ → ι → ℝ, N t₀ = N₀ ∧
      (∀ᶠ t in 𝓝 t₀, homeMarketEquilibrium T p σ φ y (L t) (N t) ∧
        ∀ N', homeMarketEquilibrium T p σ φ y (L t) N' → N' = N t) ∧
      ∃ dN : ι → ℝ, ∀ i, HasDerivAt (fun t => N t i) (dN i) t₀ := by
  set r : ℝ → ι → ℝ := fun t j => L t j / L t₀ j * homeMarketIndexSum T p σ N₀ j with hr
  set N : ℝ → ι → ℝ := fun t i => (r t ᵥ* (homeMarketCostMatrix T σ)⁻¹) i / p i ^ (1 - σ) with hN
  have hlin : ∀ t, ∀ j, homeMarketIndexSum T p σ (N t) j = r t j := fun t =>
    (homeMarket_linear_iff hT hp hdet).2 fun i => rfl
  have hr0 : r t₀ = homeMarketIndexSum T p σ N₀ := by
    funext j
    simp only [hr, div_self (hL₀ j).ne', one_mul]
  have hN0 : N t₀ = N₀ := by
    funext i
    simp only [hN, hr0]
    exact ((homeMarket_linear_iff hT hp hdet).1 (fun j => rfl) i).symm
  have hNd : ∀ i, HasDerivAt (fun t => N t i)
      ((∑ j, dL j / L t₀ j * homeMarketIndexSum T p σ N₀ j *
        (homeMarketCostMatrix T σ)⁻¹ j i) / p i ^ (1 - σ)) t₀ := fun i =>
    (HasDerivAt.fun_sum fun j _ =>
      (((hLd j).div_const (L t₀ j)).mul_const _).mul_const _).div_const _
  have hNpos : ∀ᶠ t in 𝓝 t₀, ∀ i, 0 < N t i := eventually_all.2 fun i =>
    (hNd i).continuousAt.eventually (Ioi_mem_nhds (by
      change 0 < N t₀ i; rw [hN0]; exact he₀.1 i))
  refine ⟨N, hN0, ?_, _, hNd⟩
  filter_upwards [hNpos, homeMarket_labour_eventually_pos hL₀ hLd] with t ht hLt
  refine ⟨(homeMarket_equilibrium_iff hT hp hσ hφ hdet hL₀ he₀ hLt ht).2 (hlin t),
    fun N' he' => ?_⟩
  have h := (homeMarket_equilibrium_iff hT hp hσ hφ hdet hL₀ he₀ hLt he'.1).1 he'
  funext i
  exact (homeMarket_linear_iff (r := r t) hT hp hdet).1 h i

/-- Feenstra, (5.44), p. 164, derived from the level equations. Let `N(t)` be an equilibrium of
(5.25), (5.40), (5.41) at labour forces `L(t)` for `t` near `t₀`, with `L(t₀) > 0`, every `Lʲ`
differentiable at `t₀` with derivative `dLʲ`, and the matrix `(Tⁱʲ)^{1−σ}` nonsingular. Then every
`Nⁱ` is differentiable at `t₀`, and `L̂ʲ = Σᵢ N̂ⁱφⁱʲ` with `L̂ʲ = dLʲ/Lʲ`, `N̂ⁱ = dNⁱ/Nⁱ`. -/
theorem equation_5_44_solved [Nonempty ι] {L N : ℝ → ι → ℝ} {dL : ι → ℝ} {t₀ : ℝ}
    (hT : ∀ i j, 0 < T i j) (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hφ : 0 < φ)
    (hdet : (homeMarketCostMatrix T σ).det ≠ 0) (hL₀ : ∀ j, 0 < L t₀ j)
    (hLd : ∀ j, HasDerivAt (fun t => L t j) (dL j) t₀)
    (he : ∀ᶠ t in 𝓝 t₀, homeMarketEquilibrium T p σ φ y (L t) (N t)) :
    ∃ dN : ι → ℝ, (∀ i, HasDerivAt (fun t => N t i) (dN i) t₀) ∧
      ∀ j, dL j / L t₀ j = ∑ i, dN i / N t₀ i * homeMarketShare T p σ (N t₀) i j := by
  have he₀ := he.self_of_nhds
  obtain ⟨M, hM0, hM, dN, hMd⟩ := homeMarket_path_exists hT hp hσ hφ hdet hL₀ hLd he₀
  have hNM : N =ᶠ[𝓝 t₀] M := by
    filter_upwards [he, hM] with t h1 h2
    exact h2.2 _ h1
  have hNd : ∀ i, HasDerivAt (fun t => N t i) (dN i) t₀ := fun i =>
    (hMd i).congr_of_eventuallyEq (hNM.mono fun t ht => congrFun ht i)
  refine ⟨dN, hNd, fun j => ?_⟩
  have hS₀ := homeMarketIndexSum_pos (σ := σ) hT hp he₀.1 j
  have h1 : HasDerivAt (fun t => homeMarketIndexSum T p σ (N t) j)
      (∑ i, dN i * (T i j * p i) ^ (1 - σ)) t₀ :=
    HasDerivAt.fun_sum fun i _ => (hNd i).mul_const _
  have h2 : HasDerivAt (fun t => homeMarketIndexSum T p σ (N t) j)
      (dL j / L t₀ j * homeMarketIndexSum T p σ (N t₀) j) t₀ := by
    refine (((hLd j).div_const (L t₀ j)).mul_const _).congr_of_eventuallyEq ?_
    filter_upwards [he, homeMarket_labour_eventually_pos hL₀ hLd] with t ht hLt
    exact (homeMarket_equilibrium_iff hT hp hσ hφ hdet hL₀ he₀ hLt ht.1).1 ht j
  rw [← mul_div_cancel_right₀ (dL j / L t₀ j) hS₀.ne', ← h1.unique h2, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [homeMarketShare_eq hT hp hσ he₀.1]
  have := (he₀.1 i).ne'
  field_simp

/-- Feenstra, (5.42)–(5.43), p. 164, derived from the level equations: under the hypotheses of
`equation_5_44_solved` the numbers of products and the price indexes (5.25) are differentiable at
`t₀`, with `P̂ʲ = (1/(1−σ)) Σᵢ N̂ⁱφⁱʲ` (5.43) and `P̂ʲ = −L̂ʲ/(σ−1)` (5.42), the shares of (5.43)
sum to one, and every `cⁱʲ` is constant near `t₀`. -/
theorem equation_5_43_solved [Nonempty ι] {L N : ℝ → ι → ℝ} {dL : ι → ℝ} {t₀ : ℝ}
    (hT : ∀ i j, 0 < T i j) (hp : ∀ i, 0 < p i) (hσ : σ ≠ 1) (hφ : 0 < φ)
    (hdet : (homeMarketCostMatrix T σ).det ≠ 0) (hL₀ : ∀ j, 0 < L t₀ j)
    (hLd : ∀ j, HasDerivAt (fun t => L t j) (dL j) t₀)
    (he : ∀ᶠ t in 𝓝 t₀, homeMarketEquilibrium T p σ φ y (L t) (N t)) :
    ∃ dN : ι → ℝ, (∀ i, HasDerivAt (fun t => N t i) (dN i) t₀) ∧ ∀ j,
      HasDerivAt (fun t => log (borderPriceIndex (N t) (fun k => T k j * p k) σ))
        (1 / (1 - σ) * ∑ i, dN i / N t₀ i * homeMarketShare T p σ (N t₀) i j) t₀ ∧
      1 / (1 - σ) * ∑ i, dN i / N t₀ i * homeMarketShare T p σ (N t₀) i j =
        -(dL j / L t₀ j) / (σ - 1) ∧
      ∑ i, homeMarketShare T p σ (N t₀) i j = 1 ∧
      ∀ i, ∀ᶠ t in 𝓝 t₀, homeMarketConsumption T p σ φ (L t) (N t) i j =
        homeMarketConsumption T p σ φ (L t₀) (N t₀) i j := by
  have he₀ := he.self_of_nhds
  obtain ⟨dN, hNd, h44⟩ := equation_5_44_solved hT hp hσ hφ hdet hL₀ hLd he
  have hs : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ)
  have hs' : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ
  refine ⟨dN, hNd, fun j => ⟨?_, ?_, border_weights_sum he₀.1
    (fun k => mul_pos (hT k j) (hp k)) hσ, fun i => ?_⟩⟩
  · rw [← h44 j]
    have hS₀ := homeMarketIndexSum_pos (σ := σ) hT hp he₀.1 j
    have h := ((hLd j).log (hL₀ j).ne').add_const
      (log (homeMarketIndexSum T p σ (N t₀) j) - log (L t₀ j)) |>.const_mul (1 / (1 - σ))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [he, homeMarket_labour_eventually_pos hL₀ hLd] with t ht hLt
    have hS := homeMarketIndexSum_pos (σ := σ) hT hp ht.1 j
    have h' := (homeMarket_equilibrium_iff hT hp hσ hφ hdet hL₀ he₀ hLt ht.1).1 ht j
    change log (homeMarketIndexSum T p σ (N t) j ^ (1 / (1 - σ))) = _
    rw [log_rpow hS, h', log_mul (div_pos (hLt j) (hL₀ j)).ne' hS₀.ne',
      log_div (hLt j).ne' (hL₀ j).ne']
    ring
  · rw [← h44 j]
    field_simp
    ring
  · filter_upwards [he] with t ht
    exact homeMarket_consumption_fixed hT hp hσ hdet ht he₀ i j

/-! ### Two countries -/

/-- Two countries, `Tⁱⁱ = 1`, `T¹²T²¹ > 1` and `σ > 1`: the matrix `(Tⁱʲ)^{1−σ}` has positive
determinant. -/
theorem homeMarket_cost_det_pos {T : Fin 2 → Fin 2 → ℝ} (hT : ∀ i j, 0 < T i j)
    (hT1 : ∀ i, T i i = 1) (hT12 : 1 < T 0 1 * T 1 0) (hσ : 1 < σ) :
    0 < (homeMarketCostMatrix T σ).det := by
  rw [det_fin_two]
  simp only [homeMarketCostMatrix, hT1, one_rpow, mul_one]
  rw [← mul_rpow (hT 0 1).le (hT 1 0).le]
  linarith [rpow_lt_one_of_one_lt_of_neg hT12 (by linarith : 1 - σ < 0)]

/-- Feenstra, p. 164, the assumption `φ¹¹ > φ¹²` (and `φ²² > φ²¹`) derived for two countries: it
follows from positive trade costs, `Tⁱⁱ = 1`, `T¹²T²¹ > 1`, and `σ > 1`. -/
theorem homeMarket_share_lt {T : Fin 2 → Fin 2 → ℝ} {p N : Fin 2 → ℝ} (hT : ∀ i j, 0 < T i j)
    (hT1 : ∀ i, T i i = 1) (hT12 : 1 < T 0 1 * T 1 0) (hσ : 1 < σ) (hp : ∀ i, 0 < p i)
    (hN : ∀ i, 0 < N i) :
    homeMarketShare T p σ N 0 1 < homeMarketShare T p σ N 0 0 ∧
      homeMarketShare T p σ N 1 0 < homeMarketShare T p σ N 1 1 := by
  have hdet := homeMarket_cost_det_pos hT hT1 hT12 hσ
  rw [det_fin_two] at hdet
  simp only [homeMarketCostMatrix] at hdet
  have hS := homeMarketIndexSum_pos (σ := σ) hT hp hN
  have hS0 := hS 0
  have hS1 := hS 1
  simp only [homeMarketShare_eq hT hp hσ.ne' hN]
  have hNq : ∀ i, 0 < N i * p i ^ (1 - σ) := fun i => mul_pos (hN i) (rpow_pos_of_pos (hp i) _)
  have key := mul_pos (mul_pos (hNq 0) (hNq 1)) hdet
  constructor
  · rw [div_lt_div_iff₀ hS1 hS0]
    simp only [homeMarketIndexSum, Fin.sum_univ_two, mul_rpow (hT _ _).le (hp _).le]
    linarith
  · rw [div_lt_div_iff₀ hS0 hS1]
    simp only [homeMarketIndexSum, Fin.sum_univ_two, mul_rpow (hT _ _).le (hp _).le]
    linarith

/-- Feenstra, (5.47), p. 165, from the level equations: two countries, `Tⁱⁱ = 1`, `T¹²T²¹ > 1`,
`σ > 1`; `N(t)` is an equilibrium at `L(t)` for `t` near `t₀`; country 1 grows (`dL¹ > 0`) and
country 2 does not (`dL² = 0`). Then `N¹, N²` are differentiable at `t₀` and
`N̂¹ = φ²²L̂¹/(φ²² − φ²¹) > L̂¹ > 0`, `N̂² = −φ¹²L̂¹/|Φ| < 0`. The two countries need not start
identical. -/
theorem equation_5_47_solved {T : Fin 2 → Fin 2 → ℝ} {p : Fin 2 → ℝ} {L N : ℝ → Fin 2 → ℝ}
    {dL₁ t₀ : ℝ} (hT : ∀ i j, 0 < T i j) (hT1 : ∀ i, T i i = 1) (hT12 : 1 < T 0 1 * T 1 0)
    (hσ : 1 < σ) (hp : ∀ i, 0 < p i) (hφ : 0 < φ) (hL₀ : ∀ j, 0 < L t₀ j) (hdL : 0 < dL₁)
    (hLd1 : HasDerivAt (fun t => L t 0) dL₁ t₀) (hLd2 : HasDerivAt (fun t => L t 1) 0 t₀)
    (he : ∀ᶠ t in 𝓝 t₀, homeMarketEquilibrium T p σ φ y (L t) (N t)) :
    ∃ dN₁ dN₂ : ℝ, HasDerivAt (fun t => N t 0) dN₁ t₀ ∧ HasDerivAt (fun t => N t 1) dN₂ t₀ ∧
      dN₁ / N t₀ 0 = homeMarketShare T p σ (N t₀) 1 1 * (dL₁ / L t₀ 0) /
        (homeMarketShare T p σ (N t₀) 1 1 - homeMarketShare T p σ (N t₀) 1 0) ∧
      0 < dL₁ / L t₀ 0 ∧ dL₁ / L t₀ 0 < dN₁ / N t₀ 0 ∧
      dN₂ / N t₀ 1 = -homeMarketShare T p σ (N t₀) 0 1 * (dL₁ / L t₀ 0) /
        (homeMarketShare T p σ (N t₀) 0 0 * homeMarketShare T p σ (N t₀) 1 1 -
          homeMarketShare T p σ (N t₀) 0 1 * homeMarketShare T p σ (N t₀) 1 0) ∧
      dN₂ / N t₀ 1 < 0 := by
  have he₀ := he.self_of_nhds
  have hdet := homeMarket_cost_det_pos hT hT1 hT12 hσ
  obtain ⟨dN, hNd, h44⟩ := equation_5_44_solved (dL := ![dL₁, 0]) hT hp hσ.ne' hφ hdet.ne' hL₀
    (fun j => by fin_cases j <;> [exact hLd1; exact hLd2]) he
  have hpos : ∀ i j, 0 < homeMarketShare T p σ (N t₀) i j := fun i j => by
    rw [homeMarketShare_eq hT hp hσ.ne' he₀.1]
    exact div_pos (mul_pos (he₀.1 i) (rpow_pos_of_pos (mul_pos (hT i j) (hp i)) _))
      (homeMarketIndexSum_pos hT hp he₀.1 j)
  have hcol : ∀ j, homeMarketShare T p σ (N t₀) 0 j + homeMarketShare T p σ (N t₀) 1 j = 1 :=
    fun j => by
      rw [← Fin.sum_univ_two (fun i => homeMarketShare T p σ (N t₀) i j)]
      exact border_weights_sum he₀.1 (fun k => mul_pos (hT k j) (hp k)) hσ.ne'
  have h0 := h44 0
  have h1 := h44 1
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, zero_div] at h0 h1
  have hLhat : 0 < dL₁ / L t₀ 0 := div_pos hdL (hL₀ 0)
  obtain ⟨a, b, c, d⟩ := equation_5_47 (hcol 0) (hcol 1) (hpos 0 1) (hpos 1 0)
    (homeMarket_share_lt hT hT1 hT12 hσ hp he₀.1).1 hLhat ⟨h0.symm, h1.symm⟩
  exact ⟨dN 0, dN 1, hNd 0, hNd 1, a, hLhat, b, c, d⟩

/-! ### Krugman (1980) -/

/-- The iceberg costs of p. 165: free trade at home, a common cost `τ` between the countries. -/
def krugman1980Cost (τ : ℝ) : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else τ

/-- Equilibrium of the two-country model of p. 165 with technology `Lᵢ = α + βyᵢ` and wages one:
the f.o.b. price is the CES markup price `σβ/(σ − 1)` (`equation_5_10_markup`) and firm output is
the zero-profit output `(σ − 1)α/β` of (5.12) (`equation_5_12`). -/
def krugman1980Equilibrium (α β σ φ τ : ℝ) (L N : Fin 2 → ℝ) : Prop :=
  homeMarketEquilibrium (krugman1980Cost τ) (fun _ => σ * β / (σ - 1)) σ φ ((σ - 1) * α / β) L N

/-- Exports `Xⁱʲ = Nⁱpⁱʲcⁱʲ` in the two-country model of p. 165. -/
noncomputable def krugman1980Exports (β σ φ τ : ℝ) (L N : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  homeMarketExports (krugman1980Cost τ) (fun _ => σ * β / (σ - 1)) σ φ L N i j

/-- The trade costs of p. 165 satisfy the hypotheses used for two countries. -/
theorem krugman1980Cost_spec {τ : ℝ} (hτ : 1 < τ) :
    (∀ i j, 0 < krugman1980Cost τ i j) ∧ (∀ i, krugman1980Cost τ i i = 1) ∧
      1 < krugman1980Cost τ 0 1 * krugman1980Cost τ 1 0 := by
  have hτ0 : 0 < τ := by linarith
  refine ⟨fun i j => ?_, fun i => by simp [krugman1980Cost], ?_⟩
  · simp only [krugman1980Cost]; split_ifs <;> linarith
  · simp only [krugman1980Cost, zero_ne_one, one_ne_zero, ite_false]; nlinarith

/-- `θ = τ^{1−σ}` lies strictly between zero and one when `τ, σ > 1`. -/
theorem krugman1980_theta_mem {τ : ℝ} (hτ : 1 < τ) (hσ : 1 < σ) :
    0 < τ ^ (1 - σ) ∧ τ ^ (1 - σ) < 1 :=
  ⟨rpow_pos_of_pos (by linarith) _, rpow_lt_one_of_one_lt_of_neg hτ (by linarith)⟩

/-- In the two-country model of p. 165, market clearing is the pair of linear equations
`N¹ + θN² = φ(1 + θ)L¹/(σα)`, `θN¹ + N² = φ(1 + θ)L²/(σα)`, `θ = τ^{1−σ}`; and in equilibrium
`φLʲ = (Pʲ)^{1−σ}·σα/((1 + θ)p^{1−σ})`. -/
theorem krugman1980_linear {α β τ : ℝ} {L N : Fin 2 → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) (hφ : 0 < φ) (hτ : 1 < τ) (hN : ∀ i, 0 < N i) :
    krugman1980Equilibrium α β σ φ τ L N ↔
      σ * α * (N 0 + τ ^ (1 - σ) * N 1) = φ * (1 + τ ^ (1 - σ)) * L 0 ∧
        σ * α * (τ ^ (1 - σ) * N 0 + N 1) = φ * (1 + τ ^ (1 - σ)) * L 1 := by
  obtain ⟨hT, -, -⟩ := krugman1980Cost_spec hτ
  obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
  have hσ1 : 0 < σ - 1 := by linarith
  have hp : 0 < σ * β / (σ - 1) := by positivity
  set p := σ * β / (σ - 1) with hpdef
  have hS := homeMarketIndexSum_pos (σ := σ) (p := fun _ : Fin 2 => p) hT (fun _ => hp) hN
  have hpy : (σ - 1) * α / β * p = σ * α := by rw [hpdef]; field_simp
  have hS0 : homeMarketIndexSum (krugman1980Cost τ) (fun _ => p) σ N 0 =
      p ^ (1 - σ) * (N 0 + τ ^ (1 - σ) * N 1) := by
    simp only [homeMarketIndexSum, Fin.sum_univ_two, mul_rpow (hT _ _).le hp.le]
    simp [krugman1980Cost]; ring
  have hS1 : homeMarketIndexSum (krugman1980Cost τ) (fun _ => p) σ N 1 =
      p ^ (1 - σ) * (τ ^ (1 - σ) * N 0 + N 1) := by
    simp only [homeMarketIndexSum, Fin.sum_univ_two, mul_rpow (hT _ _).le hp.le]
    simp [krugman1980Cost]; ring
  have hA : 0 < p ^ (-σ) := rpow_pos_of_pos hp _
  have hB : p ^ (1 - σ) = p * p ^ (-σ) := by rw [sub_eq_add_neg, rpow_add hp, rpow_one]
  have hU : 0 < N 0 + τ ^ (1 - σ) * N 1 := by
    have := hN 0; have := hN 1; positivity
  have hV : 0 < τ ^ (1 - σ) * N 0 + N 1 := by
    have := hN 0; have := hN 1; positivity
  change homeMarketEquilibrium (krugman1980Cost τ) (fun _ => p) σ φ ((σ - 1) * α / β) L N ↔ _
  rw [homeMarketEquilibrium]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two,
    homeMarket_shipment_eq (p := fun _ : Fin 2 => p) hT (fun _ => hp) hσ.ne' hN, hS0, hS1]
  simp only [krugman1980Cost, ite_true, zero_ne_one, one_ne_zero, ite_false, one_rpow, one_mul]
  have hN0 := hN 0
  have hN1 := hN 1
  set θ := τ ^ (1 - σ)
  set A := p ^ (-σ)
  set U := N 0 + θ * N 1
  set V := θ * N 0 + N 1
  set Y := (σ - 1) * α / β
  rw [hB, ← hpy]
  have e : ∀ l u : ℝ, 0 < u → A * (φ * l / (p * A * u)) = φ * l / (p * u) := fun l u hu => by
    field_simp
  have e1 : A * (φ * L 0 / (p * A * U)) + θ * A * (φ * L 1 / (p * A * V)) =
      φ * L 0 / (p * U) + θ * (φ * L 1 / (p * V)) := by rw [mul_assoc θ, e _ _ hU, e _ _ hV]
  have e2 : θ * A * (φ * L 0 / (p * A * U)) + A * (φ * L 1 / (p * A * V)) =
      θ * (φ * L 0 / (p * U)) + φ * L 1 / (p * V) := by rw [mul_assoc θ, e _ _ hU, e _ _ hV]
  rw [e1, e2]
  have hpU : 0 < p * U := mul_pos hp hU
  have hpV : 0 < p * V := mul_pos hp hV
  constructor
  · rintro ⟨-, h1, h2⟩
    set a := φ * L 0 / (p * U) with ha
    set b := φ * L 1 / (p * V) with hb
    have h1θ : (1 - θ) ≠ 0 := by linarith
    have hab : a = b := by
      have : (1 - θ) * (a - b) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h1θ
      · linarith
    have ha' : a * (p * U) = φ * L 0 := div_mul_cancel₀ _ hpU.ne'
    have hb' : b * (p * V) = φ * L 1 := div_mul_cancel₀ _ hpV.ne'
    refine ⟨?_, ?_⟩
    · linear_combination (1 + θ) * ha' - p * U * h1 - p * U * θ * hab
    · linear_combination (1 + θ) * hb' - p * V * h2 + p * V * θ * hab
  · rintro ⟨h1, h2⟩
    have h1θ : (1 + θ) ≠ 0 := by linarith
    have ha : φ * L 0 / (p * U) = Y / (1 + θ) := by
      rw [div_eq_div_iff hpU.ne' h1θ]; linear_combination -h1
    have hb : φ * L 1 / (p * V) = Y / (1 + θ) := by
      rw [div_eq_div_iff hpV.ne' h1θ]; linear_combination -h2
    rw [ha, hb]
    have hY : Y / (1 + θ) + θ * (Y / (1 + θ)) = Y := by field_simp
    exact ⟨⟨hN0, hN1⟩, hY, by linarith⟩

/-- Krugman (1980), p. 165, equilibrium in closed form: with `θ = τ^{1−σ}`, `(L, N)` is an
equilibrium iff `N¹, N² > 0` and `N¹ = φ(L¹ − θL²)/(σα(1 − θ))`,
`N² = φ(L² − θL¹)/(σα(1 − θ))`. In particular the equilibrium is unique. -/
theorem krugman1980_equilibrium_iff {α β τ : ℝ} {L N : Fin 2 → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) (hφ : 0 < φ) (hτ : 1 < τ) :
    krugman1980Equilibrium α β σ φ τ L N ↔ (∀ i, 0 < N i) ∧
      N 0 = φ * (L 0 - τ ^ (1 - σ) * L 1) / (σ * α * (1 - τ ^ (1 - σ))) ∧
        N 1 = φ * (L 1 - τ ^ (1 - σ) * L 0) / (σ * α * (1 - τ ^ (1 - σ))) := by
  obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  have hD : 0 < σ * α * (1 - τ ^ (1 - σ)) := mul_pos hσα (by linarith)
  have hlin : ∀ hN : ∀ i, 0 < N i, _ := fun hN => krugman1980_linear (L := L) hα hβ hσ hφ hτ hN
  set θ := τ ^ (1 - σ)
  have h1θ : (1 + θ) ≠ 0 := by linarith
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := (hlin he.1).1 he
    refine ⟨he.1, ?_, ?_⟩ <;> rw [eq_div_iff hD.ne'] <;> refine mul_left_cancel₀ h1θ ?_
    · linear_combination h1 - θ * h2
    · linear_combination h2 - θ * h1
  · rintro ⟨hN, h1, h2⟩
    rw [eq_div_iff hD.ne'] at h1 h2
    have h1θ' : (1 - θ) ≠ 0 := by linarith
    refine (hlin hN).2 ⟨mul_left_cancel₀ h1θ' ?_, mul_left_cancel₀ h1θ' ?_⟩
    · linear_combination h1 + θ * h2
    · linear_combination θ * h1 + h2

/-- Krugman (1980), p. 165: an equilibrium with both countries producing the differentiated good
exists iff the two labour forces are not too different, `θL² < L¹` and `θL¹ < L²`, `θ = τ^{1−σ}`. -/
theorem krugman1980_exists_iff {α β τ : ℝ} {L : Fin 2 → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) (hφ : 0 < φ) (hτ : 1 < τ) :
    (∃ N, krugman1980Equilibrium α β σ φ τ L N) ↔
      τ ^ (1 - σ) * L 1 < L 0 ∧ τ ^ (1 - σ) * L 0 < L 1 := by
  obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  have hD : 0 < σ * α * (1 - τ ^ (1 - σ)) := mul_pos hσα (by linarith)
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨hpos, h1, h2⟩ := (krugman1980_equilibrium_iff hα hβ hσ hφ hτ).1 hN
    have a := hpos 0
    have b := hpos 1
    rw [h1, div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left hφ] at a
    rw [h2, div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left hφ] at b
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![_, _], (krugman1980_equilibrium_iff hα hβ hσ hφ hτ).2 ⟨?_, rfl, rfl⟩⟩
    rw [Fin.forall_fin_two]
    exact ⟨div_pos (mul_pos hφ (by linarith)) hD, div_pos (mul_pos hφ (by linarith)) hD⟩

/-- Krugman (1980), p. 165: in equilibrium exports of the differentiated good are
`Xⁱʲ = Nⁱσαθ/(1 + θ)`, `θ = τ^{1−σ}`, for `i ≠ j`: proportional to the number of products, with the
same factor for the two countries. -/
theorem krugman1980_exports {α β τ : ℝ} {L N : Fin 2 → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) (hφ : 0 < φ) (hτ : 1 < τ) (he : krugman1980Equilibrium α β σ φ τ L N) :
    krugman1980Exports β σ φ τ L N 0 1 =
        N 0 * (σ * α * τ ^ (1 - σ) / (1 + τ ^ (1 - σ))) ∧
      krugman1980Exports β σ φ τ L N 1 0 =
        N 1 * (σ * α * τ ^ (1 - σ) / (1 + τ ^ (1 - σ))) := by
  obtain ⟨hT, -, -⟩ := krugman1980Cost_spec hτ
  obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
  have hN := he.1
  obtain ⟨h1, h2⟩ := (krugman1980_linear hα hβ hσ hφ hτ hN).1 he
  have hσ1 : 0 < σ - 1 := by linarith
  have hp : 0 < σ * β / (σ - 1) := by positivity
  have key : ∀ i j, krugman1980Exports β σ φ τ L N i j = N i * (σ * β / (σ - 1) *
      (krugman1980Cost τ i j ^ (1 - σ) * (σ * β / (σ - 1)) ^ (-σ) * (φ * L j /
        homeMarketIndexSum (krugman1980Cost τ) (fun _ => σ * β / (σ - 1)) σ N j))) := by
    intro i j
    rw [← homeMarket_shipment_eq (p := fun _ : Fin 2 => σ * β / (σ - 1)) hT (fun _ => hp) hσ.ne' hN,
      krugman1980Exports, homeMarketExports]
    ring
  rw [key, key]
  set p := σ * β / (σ - 1) with hpdef
  have hA : 0 < p ^ (-σ) := rpow_pos_of_pos hp _
  have hB : p ^ (1 - σ) = p * p ^ (-σ) := by rw [sub_eq_add_neg, rpow_add hp, rpow_one]
  simp only [homeMarketIndexSum, Fin.sum_univ_two, mul_rpow (hT _ _).le hp.le]
  simp only [krugman1980Cost, ite_true, zero_ne_one, one_ne_zero, ite_false, one_rpow, one_mul, hB]
  have hN0 := hN 0
  have hN1 := hN 1
  set θ := τ ^ (1 - σ)
  set A := p ^ (-σ)
  clear_value p A
  have hθ : (1 + θ) ≠ 0 := by linarith
  constructor
  · have hne : N 0 * (θ * (p * A)) + N 1 * (p * A) ≠ 0 := by positivity
    congr 1
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hne hθ]
    linear_combination -(θ * p * A) * h2
  · have hne : N 0 * (p * A) + N 1 * (θ * (p * A)) ≠ 0 := by positivity
    congr 1
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hne hθ]
    linear_combination -(θ * p * A) * h1

/-- **Krugman (1980) theorem** (Feenstra, p. 165), global version from primitives: `α, β, φ > 0`,
`σ > 1`, common iceberg cost `τ > 1`, wages one. In any equilibrium with `L¹ > L² > 0`, country 1
produces more products, and more than in proportion to its size, `N¹/N² > L¹/L²`, and it is a net
exporter of the differentiated good, `X¹² > X²¹`. No smallness of `L¹ − L²` is needed. -/
theorem krugman1980_global_solved {α β τ : ℝ} {L N : Fin 2 → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) (hφ : 0 < φ) (hτ : 1 < τ) (hL : 0 < L 1) (hLL : L 1 < L 0)
    (he : krugman1980Equilibrium α β σ φ τ L N) :
    N 1 < N 0 ∧ L 0 / L 1 < N 0 / N 1 ∧
      krugman1980Exports β σ φ τ L N 1 0 < krugman1980Exports β σ φ τ L N 0 1 := by
  obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  have hD : 0 < σ * α * (1 - τ ^ (1 - σ)) := mul_pos hσα (by linarith)
  obtain ⟨hX1, hX2⟩ := krugman1980_exports hα hβ hσ hφ hτ he
  obtain ⟨hN, h1, h2⟩ := (krugman1980_equilibrium_iff hα hβ hσ hφ hτ).1 he
  set θ := τ ^ (1 - σ)
  have hlt : N 1 < N 0 := by
    rw [h1, h2]
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hφ) hD
    nlinarith
  refine ⟨hlt, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hL (hN 1), h1, h2, ← sub_pos]
    have e : φ * (L 0 - θ * L 1) / (σ * α * (1 - θ)) * L 1 -
        L 0 * (φ * (L 1 - θ * L 0) / (σ * α * (1 - θ))) =
        φ * θ * ((L 0 - L 1) * (L 0 + L 1)) / (σ * α * (1 - θ)) := by ring
    rw [e]
    exact div_pos (mul_pos (mul_pos hφ hθ0) (mul_pos (by linarith) (by linarith))) hD
  · rw [hX1, hX2]
    exact mul_lt_mul_of_pos_right hlt (div_pos (mul_pos hσα hθ0) (by linarith))

/-- Krugman (1980), p. 165: the path of the numbers of products exists. The countries start with
equal labour forces `ℓ > 0` at `t = 0` and `L¹, L²` are differentiable there. Then there is `N(t)`,
differentiable at `0`, which for `t` near `0` is the unique equilibrium at `L(t)`, with
`N¹(0) = N²(0) = φℓ/(σα)`. -/
theorem krugman1980_path_exists {α β τ ℓ : ℝ} {L : ℝ → Fin 2 → ℝ} {dL : Fin 2 → ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hσ : 1 < σ) (hφ : 0 < φ) (hτ : 1 < τ) (hℓ : 0 < ℓ) (hL₀ : ∀ j, L 0 j = ℓ)
    (hLd : ∀ j, HasDerivAt (fun t => L t j) (dL j) 0) :
    ∃ N : ℝ → Fin 2 → ℝ, (∀ i, N 0 i = φ * ℓ / (σ * α)) ∧
      (∀ᶠ t in 𝓝 0, krugman1980Equilibrium α β σ φ τ (L t) (N t) ∧
        ∀ N', krugman1980Equilibrium α β σ φ τ (L t) N' → N' = N t) ∧
      ∃ dN : Fin 2 → ℝ, ∀ i, HasDerivAt (fun t => N t i) (dN i) 0 := by
  obtain ⟨hT, hT1, hT12⟩ := krugman1980Cost_spec hτ
  obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  have hp : 0 < σ * β / (σ - 1) := div_pos (mul_pos (by linarith) hβ) (by linarith)
  have h1θ : 1 - τ ^ (1 - σ) ≠ 0 := by linarith
  have he₀ : krugman1980Equilibrium α β σ φ τ (L 0) (fun _ => φ * ℓ / (σ * α)) := by
    refine (krugman1980_equilibrium_iff hα hβ hσ hφ hτ).2
      ⟨fun _ => div_pos (mul_pos hφ hℓ) hσα, ?_, ?_⟩ <;>
    · rw [hL₀, hL₀]; field_simp
  obtain ⟨N, h0, h1, h2⟩ := homeMarket_path_exists hT (fun _ => hp) hσ.ne' hφ
    (homeMarket_cost_det_pos hT hT1 hT12 hσ).ne' (fun j => by rw [hL₀]; exact hℓ) hLd he₀
  exact ⟨N, fun i => by rw [h0], h1, h2⟩

/-- **Krugman (1980) theorem** (Feenstra, p. 165), the text's local version from primitives. Two
countries with technology `α + βy`, CES demand with `σ > 1`, expenditure share `0 < φ < 1`, a common
iceberg cost `τ > 1` and wages one start with equal labour forces `ℓ` at `t = 0`; country 1 grows
(`dL¹ > 0`) and country 2 does not (`dL² = 0`). Let `N(t)` be an equilibrium of (5.25), (5.40),
(5.41) at `L(t)` for `t` near `0` (it exists by `krugman1980_path_exists`). Then `N¹, N²` are
differentiable at `0`, `N̂¹ > L̂¹ > 0 > N̂²`, and for all small `t > 0` the larger country produces
more products, `N²(t) < N¹(t)`, and is a net exporter of the differentiated good,
`X²¹(t) < X¹²(t)`. Near `0` both countries keep labour `Lⁱ − Nⁱ(α + βȳ) > 0` for the homogeneous
good, as the wage of one requires. -/
theorem krugman1980_solved {α β τ ℓ dL₁ : ℝ} {L N : ℝ → Fin 2 → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) (hφ : 0 < φ) (hφ1 : φ < 1) (hτ : 1 < τ) (hℓ : 0 < ℓ) (hL₀ : ∀ j, L 0 j = ℓ)
    (hLd1 : HasDerivAt (fun t => L t 0) dL₁ 0) (hLd2 : HasDerivAt (fun t => L t 1) 0 0)
    (hdL : 0 < dL₁) (he : ∀ᶠ t in 𝓝 0, krugman1980Equilibrium α β σ φ τ (L t) (N t)) :
    (∃ dN₁ dN₂ : ℝ, HasDerivAt (fun t => N t 0) dN₁ 0 ∧ HasDerivAt (fun t => N t 1) dN₂ 0 ∧
        0 < dL₁ / L 0 0 ∧ dL₁ / L 0 0 < dN₁ / N 0 0 ∧ dN₂ / N 0 1 < 0) ∧
      (∀ᶠ t in 𝓝[>] 0, N t 1 < N t 0 ∧
        krugman1980Exports β σ φ τ (L t) (N t) 1 0 < krugman1980Exports β σ φ τ (L t) (N t) 0 1) ∧
      ∀ᶠ t in 𝓝 0, ∀ i, N t i * (α + β * ((σ - 1) * α / β)) < L t i := by
  obtain ⟨hT, hT1, hT12⟩ := krugman1980Cost_spec hτ
  have hσα : 0 < σ * α := mul_pos (by linarith) hα
  have hp : 0 < σ * β / (σ - 1) := div_pos (mul_pos (by linarith) hβ) (by linarith)
  have hLpos : ∀ j, 0 < L 0 j := fun j => by rw [hL₀]; exact hℓ
  obtain ⟨dN₁, dN₂, hd1, hd2, -, a, b, -, c⟩ := equation_5_47_solved hT hT1 hT12 hσ (fun _ => hp)
    hφ hLpos hdL hLd1 hLd2 he
  have hLd : ∀ j, HasDerivAt (fun t => L t j) ((![dL₁, 0] : Fin 2 → ℝ) j) 0 := fun j => by
    fin_cases j <;> [exact hLd1; exact hLd2]
  have hNd : ∀ j, HasDerivAt (fun t => N t j) ((![dN₁, dN₂] : Fin 2 → ℝ) j) 0 := fun j => by
    fin_cases j <;> [exact hd1; exact hd2]
  refine ⟨⟨dN₁, dN₂, hd1, hd2, a, b, c⟩, ?_, ?_⟩
  · have hlt := homeMarket_eventually_lt hLd1 hLd2 (by rw [hL₀, hL₀]) hdL
    filter_upwards [hlt, he.filter_mono nhdsWithin_le_nhds,
      (homeMarket_labour_eventually_pos hLpos hLd).filter_mono nhdsWithin_le_nhds] with t h1 h2 h3
    obtain ⟨k1, -, k2⟩ := krugman1980_global_solved hα hβ hσ hφ hτ (h3 1) h1 h2
    exact ⟨k1, k2⟩
  · have e : α + β * ((σ - 1) * α / β) = σ * α := by field_simp; ring
    rw [e]
    obtain ⟨hθ0, hθ1⟩ := krugman1980_theta_mem hτ hσ
    have h1θ : 1 - τ ^ (1 - σ) ≠ 0 := by linarith
    obtain ⟨-, n1, n2⟩ := (krugman1980_equilibrium_iff hα hβ hσ hφ hτ).1 he.self_of_nhds
    have hN₀ : ∀ i, N 0 i * (σ * α) = φ * ℓ := by
      rw [hL₀, hL₀] at n1 n2
      rw [Fin.forall_fin_two, n1, n2]
      constructor <;> field_simp
    refine eventually_all.2 fun i => ?_
    refine ((hNd i).continuousAt.mul continuousAt_const).eventually_lt (hLd i).continuousAt ?_
    change N 0 i * (σ * α) < L 0 i
    rw [hN₀ i, hL₀ i]
    nlinarith

/-- Feenstra, p. 165, misprint, from primitives: under the hypotheses of `krugman1980_solved` the
printed conclusion `X²¹ > X¹²` fails; it does not hold for all small `t > 0`. -/
theorem krugman1980_netExporter_printed_false_solved {α β τ ℓ dL₁ : ℝ} {L N : ℝ → Fin 2 → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 1 < σ) (hφ : 0 < φ) (hφ1 : φ < 1) (hτ : 1 < τ) (hℓ : 0 < ℓ)
    (hL₀ : ∀ j, L 0 j = ℓ) (hLd1 : HasDerivAt (fun t => L t 0) dL₁ 0)
    (hLd2 : HasDerivAt (fun t => L t 1) 0 0) (hdL : 0 < dL₁)
    (he : ∀ᶠ t in 𝓝 0, krugman1980Equilibrium α β σ φ τ (L t) (N t)) :
    ¬ ∀ᶠ t in 𝓝[>] 0, krugman1980Exports β σ φ τ (L t) (N t) 0 1 <
      krugman1980Exports β σ φ τ (L t) (N t) 1 0 := by
  intro h
  obtain ⟨-, hk, -⟩ := krugman1980_solved hα hβ hσ hφ hφ1 hτ hℓ hL₀ hLd1 hLd2 hdL he
  obtain ⟨t, ht1, -, ht2⟩ := (h.and hk).exists
  exact lt_asymm ht1 ht2

/-- A concrete instance of `krugman1980_solved` (non-vacuity): `α = β = 1`, `σ = 2`, `φ = 1/2`,
`τ = 2` (so `θ = 1/2`, `p = 2`, `ȳ = 1`), `L¹(t) = 4 + 4t`, `L² = 4`. The equilibrium is
`N¹(t) = 1 + 2t`, `N²(t) = 1 − t` near `t = 0`, so `N̂¹ = 2 > L̂¹ = 1 > 0 > N̂² = −1`, and country 1
is a net exporter for small `t > 0`. -/
theorem krugman1980_solved_example :
    (∀ᶠ t in 𝓝 (0 : ℝ), krugman1980Equilibrium 1 1 2 (1 / 2) 2 ![4 + 4 * t, 4]
        ![1 + 2 * t, 1 - t]) ∧
      HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 0 ∧ HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 - t < 1 + 2 * t ∧
        krugman1980Exports 1 2 (1 / 2) 2 ![4 + 4 * t, 4] ![1 + 2 * t, 1 - t] 1 0 <
          krugman1980Exports 1 2 (1 / 2) 2 ![4 + 4 * t, 4] ![1 + 2 * t, 1 - t] 0 1 := by
  have hθ : (2 : ℝ) ^ ((1 : ℝ) - 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]; norm_num
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), krugman1980Equilibrium 1 1 2 (1 / 2) 2 ![4 + 4 * t, 4]
      ![1 + 2 * t, 1 - t] := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with t ht
    refine (krugman1980_equilibrium_iff one_pos one_pos one_lt_two (by norm_num) one_lt_two).2
      ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      simp only [cons_val_zero, cons_val_one]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hθ]; simp only [cons_val_zero, cons_val_one]; ring
    · rw [hθ]; simp only [cons_val_zero, cons_val_one]; ring
  have hd1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1).congr_deriv (by norm_num)
  have hL1 : HasDerivAt (fun t : ℝ => 4 + 4 * t) 4 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 4).const_add 4).congr_deriv (by norm_num)
  obtain ⟨-, hk, -⟩ := krugman1980_solved (ℓ := 4) (dL₁ := 4) (L := fun t => ![4 + 4 * t, 4])
    (N := fun t => ![1 + 2 * t, 1 - t]) one_pos one_pos one_lt_two (by norm_num) (by norm_num)
    one_lt_two (by norm_num) (by rw [Fin.forall_fin_two]; simp) hL1 (hasDerivAt_const _ _)
    (by norm_num) he
  exact ⟨he, hd1, (hasDerivAt_id (0 : ℝ)).const_sub 1, hk⟩

end Feenstra.GravityIncreasingReturns

set_option linter.style.longLine false
#print axioms Feenstra.GravityIncreasingReturns.krugmanUtility
#print axioms Feenstra.GravityIncreasingReturns.krugmanLagrangian
#print axioms Feenstra.GravityIncreasingReturns.equation_5_2
#print axioms Feenstra.GravityIncreasingReturns.equation_5_3
#print axioms Feenstra.GravityIncreasingReturns.krugmanElasticity
#print axioms Feenstra.GravityIncreasingReturns.equation_5_4
#print axioms Feenstra.GravityIncreasingReturns.krugmanCurvatureThreshold
#print axioms Feenstra.GravityIncreasingReturns.krugmanElasticity_hasDerivAt
#print axioms Feenstra.GravityIncreasingReturns.krugmanElasticity_deriv_neg_iff
#print axioms Feenstra.GravityIncreasingReturns.krugman_constElasticity_at_threshold
#print axioms Feenstra.GravityIncreasingReturns.krugman_linearDemand_elasticity_strictAnti
#print axioms Feenstra.GravityIncreasingReturns.krugman_linearDemand_below_threshold
#print axioms Feenstra.GravityIncreasingReturns.krugmanPP
#print axioms Feenstra.GravityIncreasingReturns.krugmanZZ
#print axioms Feenstra.GravityIncreasingReturns.equation_5_6
#print axioms Feenstra.GravityIncreasingReturns.equation_5_7
#print axioms Feenstra.GravityIncreasingReturns.krugmanPP_strictMonoOn
#print axioms Feenstra.GravityIncreasingReturns.krugmanZZ_strictAntiOn
#print axioms Feenstra.GravityIncreasingReturns.krugmanZZ_shift_down
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_unique
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_exists
#print axioms Feenstra.GravityIncreasingReturns.equation_5_8
#print axioms Feenstra.GravityIncreasingReturns.equation_5_9
#print axioms Feenstra.GravityIncreasingReturns.krugman_trade_effects
#print axioms Feenstra.GravityIncreasingReturns.krugman_trade_doubling
#print axioms Feenstra.GravityIncreasingReturns.krugman_linear_example
#print axioms Feenstra.GravityIncreasingReturns.krugman_linear_example_trade
#print axioms Feenstra.GravityIncreasingReturns.equation_5_10_derivs
#print axioms Feenstra.GravityIncreasingReturns.equation_5_10_elasticity
#print axioms Feenstra.GravityIncreasingReturns.equation_5_10_markup_PP
#print axioms Feenstra.GravityIncreasingReturns.equation_5_10_markup
#print axioms Feenstra.GravityIncreasingReturns.equation_5_11
#print axioms Feenstra.GravityIncreasingReturns.equation_5_12
#print axioms Feenstra.GravityIncreasingReturns.ces_no_scale_no_selection
#print axioms Feenstra.GravityIncreasingReturns.cesIsHomothetic
#print axioms Feenstra.GravityIncreasingReturns.ces_homothetic
#print axioms Feenstra.GravityIncreasingReturns.ces_log_homothetic
#print axioms Feenstra.GravityIncreasingReturns.ces_log_not_power
#print axioms Feenstra.GravityIncreasingReturns.ces_homotheticOnly_printed_false
#print axioms Feenstra.GravityIncreasingReturns.gravityGDP
#print axioms Feenstra.GravityIncreasingReturns.gravityWorldGDP
#print axioms Feenstra.GravityIncreasingReturns.gravityShare
#print axioms Feenstra.GravityIncreasingReturns.gravityExports
#print axioms Feenstra.GravityIncreasingReturns.gravity_shares_sum
#print axioms Feenstra.GravityIncreasingReturns.equation_5_13
#print axioms Feenstra.GravityIncreasingReturns.gravity_demand_exists
#print axioms Feenstra.GravityIncreasingReturns.equation_5_14
#print axioms Feenstra.GravityIncreasingReturns.equation_5_15
#print axioms Feenstra.GravityIncreasingReturns.equation_5_16
#print axioms Feenstra.GravityIncreasingReturns.helpman_two_country
#print axioms Feenstra.GravityIncreasingReturns.helpman_offDiagonal_sum
#print axioms Feenstra.GravityIncreasingReturns.helpman_equation_5_17
#print axioms Feenstra.GravityIncreasingReturns.helpman_equation_5_17_gravity
#print axioms Feenstra.GravityIncreasingReturns.helpmanDispersion
#print axioms Feenstra.GravityIncreasingReturns.helpmanDispersion_eq
#print axioms Feenstra.GravityIncreasingReturns.helpmanDispersion_le
#print axioms Feenstra.GravityIncreasingReturns.helpmanDispersion_eq_max_iff
#print axioms Feenstra.GravityIncreasingReturns.helpmanDispersion_bounds
#print axioms Feenstra.GravityIncreasingReturns.helpmanDispersion_tendsto_zero
#print axioms Feenstra.GravityIncreasingReturns.helpman_equation_5_18
#print axioms Feenstra.GravityIncreasingReturns.border_example_canada
#print axioms Feenstra.GravityIncreasingReturns.border_example_us
#print axioms Feenstra.GravityIncreasingReturns.border_example_sizes
#print axioms Feenstra.GravityIncreasingReturns.border_example_ten_printed_false
#print axioms Feenstra.GravityIncreasingReturns.border_example_ten_exact
#print axioms Feenstra.GravityIncreasingReturns.border_equation_5_22
#print axioms Feenstra.GravityIncreasingReturns.border_iceberg
#print axioms Feenstra.GravityIncreasingReturns.borderPriceIndex
#print axioms Feenstra.GravityIncreasingReturns.borderDemand
#print axioms Feenstra.GravityIncreasingReturns.borderPriceIndex_pos
#print axioms Feenstra.GravityIncreasingReturns.borderPriceIndex_rpow
#print axioms Feenstra.GravityIncreasingReturns.border_weights_sum
#print axioms Feenstra.GravityIncreasingReturns.border_value_identity
#print axioms Feenstra.GravityIncreasingReturns.border_demand_budget
#print axioms Feenstra.GravityIncreasingReturns.equation_5_24
#print axioms Feenstra.GravityIncreasingReturns.equation_5_25
#print axioms Feenstra.GravityIncreasingReturns.equation_5_26
#print axioms Feenstra.GravityIncreasingReturns.border_imports_sum
#print axioms Feenstra.GravityIncreasingReturns.border_exports_strictAnti_cost
#print axioms Feenstra.GravityIncreasingReturns.priceIndex_rpow_split
#print axioms Feenstra.GravityIncreasingReturns.equation_5_26_prime
#print axioms Feenstra.GravityIncreasingReturns.equation_5_26_prime_demand
#print axioms Feenstra.GravityIncreasingReturns.priceIndex_log_form
#print axioms Feenstra.GravityIncreasingReturns.equation_5_27
#print axioms Feenstra.GravityIncreasingReturns.priceIndex_product_decomp
#print axioms Feenstra.GravityIncreasingReturns.equation_5_27_prime
#print axioms Feenstra.GravityIncreasingReturns.priceIndex_shares_identity
#print axioms Feenstra.GravityIncreasingReturns.priceIndex_shares_dispersion
#print axioms Feenstra.GravityIncreasingReturns.avwPrice
#print axioms Feenstra.GravityIncreasingReturns.avwSystem
#print axioms Feenstra.GravityIncreasingReturns.avw_cif_rpow
#print axioms Feenstra.GravityIncreasingReturns.avw_rpow_div_mul
#print axioms Feenstra.GravityIncreasingReturns.avw_rpow_inj
#print axioms Feenstra.GravityIncreasingReturns.avw_priceIndex
#print axioms Feenstra.GravityIncreasingReturns.equation_5_30
#print axioms Feenstra.GravityIncreasingReturns.equation_5_33
#print axioms Feenstra.GravityIncreasingReturns.equation_5_34
#print axioms Feenstra.GravityIncreasingReturns.avw_divide_step
#print axioms Feenstra.GravityIncreasingReturns.andersonVanWincoop
#print axioms Feenstra.GravityIncreasingReturns.avw_summing_step_printed_false
#print axioms Feenstra.GravityIncreasingReturns.equation_5_35
#print axioms Feenstra.GravityIncreasingReturns.avw_footnote11_average
#print axioms Feenstra.GravityIncreasingReturns.avw_footnote11_one
#print axioms Feenstra.GravityIncreasingReturns.avwTradeCost
#print axioms Feenstra.GravityIncreasingReturns.equation_5_29
#print axioms Feenstra.GravityIncreasingReturns.avw_log_flow
#print axioms Feenstra.GravityIncreasingReturns.equation_5_36
#print axioms Feenstra.GravityIncreasingReturns.equation_5_37
#print axioms Feenstra.GravityIncreasingReturns.equation_5_38
#print axioms Feenstra.GravityIncreasingReturns.equation_5_39
#print axioms Feenstra.GravityIncreasingReturns.multilateralMap
#print axioms Feenstra.GravityIncreasingReturns.multilateral_system_iff
#print axioms Feenstra.GravityIncreasingReturns.multilateral_bounds
#print axioms Feenstra.GravityIncreasingReturns.multilateral_exists_x
#print axioms Feenstra.GravityIncreasingReturns.multilateral_unique_x
#print axioms Feenstra.GravityIncreasingReturns.multilateral_exists
#print axioms Feenstra.GravityIncreasingReturns.multilateral_unique
#print axioms Feenstra.GravityIncreasingReturns.avw_footnote11_unique
#print axioms Feenstra.GravityIncreasingReturns.multilateral_level_pinned
#print axioms Feenstra.GravityIncreasingReturns.andersonVanWincoop_exists
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_amgm
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_footnote16
#print axioms Feenstra.GravityIncreasingReturns.equation_5_42
#print axioms Feenstra.GravityIncreasingReturns.equation_5_43
#print axioms Feenstra.GravityIncreasingReturns.equation_5_44
#print axioms Feenstra.GravityIncreasingReturns.equation_5_46
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_det_pos_two
#print axioms Feenstra.GravityIncreasingReturns.equation_5_45
#print axioms Feenstra.GravityIncreasingReturns.equation_5_47
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_det_pos_three
#print axioms Feenstra.GravityIncreasingReturns.homeMarketPhi4
#print axioms Feenstra.GravityIncreasingReturns.homeMarketKer4
#print axioms Feenstra.GravityIncreasingReturns.homeMarketPhi4_spec
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_invertible_printed_false
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_singular_of_four_le
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_eventually_lt
#print axioms Feenstra.GravityIncreasingReturns.krugman1980
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_netExporter_printed_false
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_example
#print axioms Feenstra.GravityIncreasingReturns.borderLemma_intra_prod
#print axioms Feenstra.GravityIncreasingReturns.equation_5_48_prime
#print axioms Feenstra.GravityIncreasingReturns.borderLemma_cross_prod
#print axioms Feenstra.GravityIncreasingReturns.equation_5_50_prime
#print axioms Feenstra.GravityIncreasingReturns.borderLemma_cross_symm
#print axioms Feenstra.GravityIncreasingReturns.borderLemma_sqrt
#print axioms Feenstra.GravityIncreasingReturns.borderLemma
#print axioms Feenstra.GravityIncreasingReturns.borderLemma_square_printed_false
#print axioms Feenstra.GravityIncreasingReturns.borderLemma_counting
#print axioms Feenstra.GravityIncreasingReturns.problem_5_1_symmetric
#print axioms Feenstra.GravityIncreasingReturns.problem_5_1
#print axioms Feenstra.GravityIncreasingReturns.problem_5_1_better_off
#print axioms Feenstra.GravityIncreasingReturns.problem_5_2_c
#print axioms Feenstra.GravityIncreasingReturns.problem_5_2_a
#print axioms Feenstra.GravityIncreasingReturns.problem_5_2_b
#print axioms Feenstra.GravityIncreasingReturns.problem_5_2_d
#print axioms Feenstra.GravityIncreasingReturns.problem_5_3_price
#print axioms Feenstra.GravityIncreasingReturns.problem_5_3_a
#print axioms Feenstra.GravityIncreasingReturns.problem_5_3_b
#print axioms Feenstra.GravityIncreasingReturns.problem_5_3_c
#print axioms Feenstra.GravityIncreasingReturns.problem_5_3_c_example
#print axioms Feenstra.GravityIncreasingReturns.translogLogE
#print axioms Feenstra.GravityIncreasingReturns.translogShare
#print axioms Feenstra.GravityIncreasingReturns.translogB
#print axioms Feenstra.GravityIncreasingReturns.translog_single_sum
#print axioms Feenstra.GravityIncreasingReturns.translog_line
#print axioms Feenstra.GravityIncreasingReturns.translogB_spec
#print axioms Feenstra.GravityIncreasingReturns.problem_5_4_a
#print axioms Feenstra.GravityIncreasingReturns.problem_5_4_b
#print axioms Feenstra.GravityIncreasingReturns.problem_5_4_c
#print axioms Feenstra.GravityIncreasingReturns.problem_5_4_d
#print axioms Feenstra.GravityIncreasingReturns.problem_5_4_d_share
#print axioms Feenstra.GravityIncreasingReturns.solvedPath_inverse
#print axioms Feenstra.GravityIncreasingReturns.solvedPath_hasDerivAt
#print axioms Feenstra.GravityIncreasingReturns.krugmanDemand_exists
#print axioms Feenstra.GravityIncreasingReturns.equation_5_3_solved
#print axioms Feenstra.GravityIncreasingReturns.equation_5_4_solved
#print axioms Feenstra.GravityIncreasingReturns.krugmanDemand_linear_example
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_iff_labour
#print axioms Feenstra.GravityIncreasingReturns.krugman_labour_hasDerivAt
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_path_exists
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_solved
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_preferences_solved
#print axioms Feenstra.GravityIncreasingReturns.krugman_equilibrium_linear_example
#print axioms Feenstra.GravityIncreasingReturns.equation_5_42_solved
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_labour_eventually_pos
#print axioms Feenstra.GravityIncreasingReturns.homeMarketCostMatrix
#print axioms Feenstra.GravityIncreasingReturns.homeMarketIndexSum
#print axioms Feenstra.GravityIncreasingReturns.homeMarketConsumption
#print axioms Feenstra.GravityIncreasingReturns.homeMarketShare
#print axioms Feenstra.GravityIncreasingReturns.homeMarketExports
#print axioms Feenstra.GravityIncreasingReturns.homeMarketEquilibrium
#print axioms Feenstra.GravityIncreasingReturns.homeMarketIndexSum_pos
#print axioms Feenstra.GravityIncreasingReturns.homeMarketShare_eq
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_shipment_eq
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_share_det_ne_zero_iff
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_scale_fixed
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_consumption_fixed
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_equilibrium_iff
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_linear_iff
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_path_exists
#print axioms Feenstra.GravityIncreasingReturns.equation_5_44_solved
#print axioms Feenstra.GravityIncreasingReturns.equation_5_43_solved
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_cost_det_pos
#print axioms Feenstra.GravityIncreasingReturns.homeMarket_share_lt
#print axioms Feenstra.GravityIncreasingReturns.equation_5_47_solved
#print axioms Feenstra.GravityIncreasingReturns.krugman1980Cost
#print axioms Feenstra.GravityIncreasingReturns.krugman1980Equilibrium
#print axioms Feenstra.GravityIncreasingReturns.krugman1980Exports
#print axioms Feenstra.GravityIncreasingReturns.krugman1980Cost_spec
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_theta_mem
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_linear
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_equilibrium_iff
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_exists_iff
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_exports
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_global_solved
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_path_exists
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_solved
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_netExporter_printed_false_solved
#print axioms Feenstra.GravityIncreasingReturns.krugman1980_solved_example
