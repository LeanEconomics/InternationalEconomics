/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin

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
