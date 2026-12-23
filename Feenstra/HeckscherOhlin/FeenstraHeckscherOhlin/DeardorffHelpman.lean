/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MWGGeneralEquilibriumExamples.FactorMarkets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deardorff (1984b) and Helpman (1984a) (Feenstra, Chapter 2, pp. 56–60)

**Deardorff's law of comparative advantage.**
* (2.14), p. 57: profit maximisation at autarky prices, autarky consumption equal to autarky
  production, and revealed preference (from the gains from trade, Chapter 6, taken as a stated
  hypothesis as in the book) give `p^a·D ≥ p^a·D^a = p^a·Y^a ≥ p^a·Y` (`equation_2_14`).
* (2.15), p. 57: with balanced trade `p·T = 0`, `(p^a - p)·T ≤ 0` (`deardorff_equation_2_15`);
  from a production set and a utility function with strict gains from trade the inequality is
  strict (`deardorff_equation_2_15_model`), with an instance where all hypotheses hold
  (`deardorff_instance`). With two goods: a country exporting good 1 has a lower autarky relative
  price of good 1 (`deardorff_two_goods`).

**Helpman's bilateral factor-content inequalities (no FPE).** Identical constant-returns
technologies `f k` (concave on `ℝ^L₊`), common goods prices `p ≥ 0`, and each country in a factor
market equilibrium (MWG `IsFactorEqm`) at its own factor prices `w`. Country `i` exports the share
`λ k` of its output of good `k` to `j`, `X i j = (λ k f k (z i k))ₖ`, with factor content
`F i j = ∑ₖ λ k z i k` measured with the exporter's technology.
* (2.16), p. 58: `p·(Y j + X i j) ≤ G(p, V j + F i j) ≤ p·Y j + w j·F i j`
  (`equation_2_16`), using superadditivity of concave constant-returns functions
  (`helpman_superadditive`) and the supergradient property of GDP (MWG
  `factorEqm_supergradient`); also in the book's GDP-function form, with `G` concave and
  differentiable with gradient `w j` (`equation_2_16_gdp`).
* p. 59: with constant returns the value of output equals factor payments, `p·X i j = w i·F i j`
  (`helpman_zero_profit`, `helpman_value_exports`).
* (2.17)–(2.19), p. 59: `(w j - w i)·F i j ≥ 0`, `(w j - w i)·F j i ≤ 0`, and
  **Helpman (1984a)** `(w j - w i)·(F i j - F j i) ≥ 0` (`equation_2_17`, `equation_2_18`,
  `helpman1984a_equation_2_19`, and `equation_2_17_gdp`); an instance with factor prices not
  equalised in which all hypotheses hold (`helpman_instance`).
-/

namespace Feenstra.HeckscherOhlin

open Matrix Finset MWG.GeneralEquilibriumExamples MWG.ConsumerChoice

/-- Feenstra, (2.14), p. 57: if autarky production `Y^a` maximises the value of output at
autarky prices (so `p^a·Y ≤ p^a·Y^a` for the feasible free-trade production `Y`), autarky
consumption equals autarky production, and the free-trade consumption `D` was not affordable at
autarky prices (`p^a·D^a ≤ p^a·D`, revealed preference from the gains from trade), then
`p^a·Y ≤ p^a·D`, i.e. `p^a·(Y - D) ≤ 0`. -/
theorem equation_2_14 {γ : Type*} [Fintype γ] (pa Ya Da Y D : γ → ℝ)
    (hprofit : pa ⬝ᵥ Y ≤ pa ⬝ᵥ Ya) (hautarky : Da = Ya) (hRP : pa ⬝ᵥ Da ≤ pa ⬝ᵥ D) :
    pa ⬝ᵥ (Y - D) ≤ 0 := by
  rw [dotProduct_sub]
  rw [hautarky] at hRP
  linarith

/-- Feenstra, **(2.15), Deardorff (1984b)**, p. 57: under the hypotheses of (2.14) and balanced
trade at free-trade prices, `p·T = 0`, the net exports `T = Y - D` satisfy `(p^a - p)·T ≤ 0`:
on average countries export goods whose autarky prices are below free-trade prices. -/
theorem deardorff_equation_2_15 {γ : Type*} [Fintype γ] (pa p Ya Da Y D : γ → ℝ)
    (hprofit : pa ⬝ᵥ Y ≤ pa ⬝ᵥ Ya) (hautarky : Da = Ya) (hRP : pa ⬝ᵥ Da ≤ pa ⬝ᵥ D)
    (hbal : p ⬝ᵥ (Y - D) = 0) :
    (pa - p) ⬝ᵥ (Y - D) ≤ 0 := by
  rw [sub_dotProduct, hbal, sub_zero]
  exact equation_2_14 pa Ya Da Y D hprofit hautarky hRP

/-- Feenstra, (2.14)–(2.15), p. 57, from primitives: production set `P`, autarky production
`Y^a ∈ P` maximising `p^a·y` on `P`, free-trade production `Y ∈ P`, autarky consumption `Y^a`
maximising utility `u` on the autarky budget set, and strict gains from trade `u Y^a < u D`
(Chapter 6, a hypothesis here). With balanced trade, `(p^a - p)·(Y - D) < 0`. -/
theorem deardorff_equation_2_15_model {γ : Type*} [Fintype γ] (P : Set (γ → ℝ))
    (u : (γ → ℝ) → ℝ) (pa p Ya Y D : γ → ℝ) (hYa : ∀ y ∈ P, pa ⬝ᵥ y ≤ pa ⬝ᵥ Ya) (hY : Y ∈ P)
    (hDa : ∀ d, pa ⬝ᵥ d ≤ pa ⬝ᵥ Ya → u d ≤ u Ya) (hgains : u Ya < u D)
    (hbal : p ⬝ᵥ (Y - D) = 0) :
    (pa - p) ⬝ᵥ (Y - D) < 0 := by
  have hRP : pa ⬝ᵥ Ya < pa ⬝ᵥ D := by
    by_contra h
    exact absurd (hDa D (not_lt.1 h)) (not_le.2 hgains)
  have := hYa Y hY
  rw [sub_dotProduct, hbal, sub_zero, dotProduct_sub]
  linarith

/-- Feenstra, p. 57: the hypotheses of `deardorff_equation_2_15_model` can all hold. Two goods,
`P = {y : y₀ + y₁ ≤ 2}`, autarky prices `(1, 1)` and production `(1, 1)`, Leontief utility
`min d₀ d₁`, free-trade prices `(2, 1)`, production `(2, 0)` and consumption `(4/3, 4/3)`. -/
theorem deardorff_instance :
    let P : Set (Fin 2 → ℝ) := {y | y 0 + y 1 ≤ 2}
    let u : (Fin 2 → ℝ) → ℝ := fun d => min (d 0) (d 1)
    let pa : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![2, 1]
    let Ya : Fin 2 → ℝ := ![1, 1]
    let Y : Fin 2 → ℝ := ![2, 0]
    let D : Fin 2 → ℝ := ![4 / 3, 4 / 3]
    (∀ y ∈ P, pa ⬝ᵥ y ≤ pa ⬝ᵥ Ya) ∧ Y ∈ P ∧ (∀ d, pa ⬝ᵥ d ≤ pa ⬝ᵥ Ya → u d ≤ u Ya) ∧
      u Ya < u D ∧ p ⬝ᵥ (Y - D) = 0 := by
  intro P u pa p Ya Y D
  refine ⟨fun y hy => ?_, ?_, fun d hd => ?_, ?_, ?_⟩
  · change y 0 + y 1 ≤ 2 at hy
    simp [pa, Ya, dotProduct, Fin.sum_univ_succ]
    linarith
  · simp [P, Y]
  · simp [pa, Ya, dotProduct, Fin.sum_univ_succ] at hd
    simp only [u, Ya, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
    have h0 := min_le_left (d 0) (d 1)
    have h1 := min_le_right (d 0) (d 1)
    linarith
  · simp only [u, Ya, D, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
    norm_num
  · simp [p, Y, D, dotProduct, Fin.sum_univ_succ]
    norm_num

/-- Feenstra, p. 57: with two goods, positive free-trade and autarky prices, balanced trade and
Deardorff's inequality, a country exporting good 1 (`T₀ > 0`) has a weakly lower autarky
relative price of good 1: `p^a₀ / p^a₁ ≤ p₀ / p₁`. -/
theorem deardorff_two_goods (pa p T : Fin 2 → ℝ) (hp1 : 0 < p 1) (hpa1 : 0 < pa 1)
    (hD : (pa - p) ⬝ᵥ T ≤ 0) (hbal : p ⬝ᵥ T = 0) (hT : 0 < T 0) :
    pa 0 / pa 1 ≤ p 0 / p 1 := by
  rw [sub_dotProduct, hbal, sub_zero] at hD
  simp only [dotProduct, Fin.sum_univ_two] at hD hbal
  rw [div_le_div_iff₀ hpa1 hp1]
  have hT1 : T 1 = -(p 0 * T 0) / p 1 := by
    field_simp
    linarith
  rw [hT1] at hD
  have key : (pa 0 * p 1 - p 0 * pa 1) * T 0 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hD hp1.le
    rw [mul_add, mul_zero] at h
    have : p 1 * (pa 1 * (-(p 0 * T 0) / p 1)) = -(pa 1 * p 0 * T 0) := by
      field_simp
    linarith
  nlinarith

/-- Feenstra, p. 58: a concave function on `ℝ^L₊` that is homogeneous of degree one
(constant returns to scale) is superadditive, `g x + g y ≤ g (x + y)`. -/
theorem helpman_superadditive {L : ℕ} {g : (Fin L → ℝ) → ℝ}
    (hconc : ConcaveOn ℝ (nonnegOrthant L) g)
    (hcrs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, g (t • x) = t * g x)
    {x y : Fin L → ℝ} (hx : x ∈ nonnegOrthant L) (hy : y ∈ nonnegOrthant L) :
    g x + g y ≤ g (x + y) := by
  have h := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hxy : x + y ∈ nonnegOrthant L := fun l => add_nonneg (hx l) (hy l)
  rw [← smul_add (1 / 2 : ℝ) x y, hcrs (1 / 2) (by norm_num) _ hxy, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- Feenstra, p. 59: with constant returns to scale, profit maximisation implies zero profit:
the value of output equals the payments to the factors used, `p k f k (z) = w·z`. -/
theorem helpman_zero_profit {κ : Type*} {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {w : Fin L → ℝ} {k : κ} {z : Fin L → ℝ}
    (hcrs : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hopt : IsOptimalInput f p w k z) :
    p k * f k z = w ⬝ᵥ z := by
  have hz := hopt.1
  have h2z : (2 : ℝ) • z ∈ nonnegOrthant L := fun l => by
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hz l)
  have h0z : (0 : ℝ) • z ∈ nonnegOrthant L := fun l => by simp
  have h2 := hopt.2 _ h2z
  have h0 := hopt.2 _ h0z
  rw [hcrs 2 (by norm_num) z hz, dotProduct_smul, smul_eq_mul] at h2
  rw [hcrs 0 le_rfl z hz, dotProduct_smul, smul_eq_mul] at h0
  linarith

/-- Feenstra, p. 58: the gross exports from `i` to `j` when `i` ships the share `λ k` of its
output of good `k`: `X i j k = λ k f k (z i k)`. -/
def helpmanExports {κ : Type*} {L : ℕ} (f : κ → (Fin L → ℝ) → ℝ) (zi : κ → Fin L → ℝ)
    (lam : κ → ℝ) : κ → ℝ :=
  fun k => lam k * f k (zi k)

/-- Feenstra, p. 58: the factor content of these exports measured with the exporter's
technology, `F i j = ∑ₖ λ k z i k`. -/
def helpmanFactorContent {κ : Type*} [Fintype κ] {L : ℕ} (zi : κ → Fin L → ℝ) (lam : κ → ℝ) :
    Fin L → ℝ :=
  ∑ k, lam k • zi k

/-- Feenstra, p. 59: with constant returns, the value of country `i`'s exports equals the value
of the factors embodied in them at `i`'s factor prices, `p·X i j = w i·F i j`. -/
theorem helpman_value_exports {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ}
    {p : κ → ℝ} {Vi wi : Fin L → ℝ} {zi : κ → Fin L → ℝ}
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hi : IsFactorEqm f p Vi wi zi) (lam : κ → ℝ) :
    p ⬝ᵥ helpmanExports f zi lam = wi ⬝ᵥ helpmanFactorContent zi lam := by
  rw [helpmanFactorContent, dotProduct_sum, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  change p k * (lam k * f k (zi k)) = wi ⬝ᵥ (lam k • zi k)
  rw [dotProduct_smul, smul_eq_mul, ← helpman_zero_profit (hcrs k) (hi.2.1 k)]
  ring

/-- Feenstra, **(2.16)**, p. 58. With identical concave constant-returns technologies and
nonnegative goods prices, if country `j` imported the factors `F i j` embodied in `i`'s exports
instead of the goods `X i j`, it could produce `Y j + X i j`; so
`p·(Y j + X i j) ≤ G(p, V j + F i j) ≤ p·Y j + w j·F i j`, the second step by the supergradient
property of GDP at `j`'s equilibrium (MWG `factorEqm_supergradient`). -/
theorem equation_2_16 {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (lam : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    p ⬝ᵥ (fun k => f k (zj k) + helpmanExports f zi lam k) ≤
      p ⬝ᵥ (fun k => f k (zj k)) + wj ⬝ᵥ helpmanFactorContent zi lam := by
  set z' : κ → Fin L → ℝ := fun k => zj k + lam k • zi k with hz'
  have hzi : ∀ k, lam k • zi k ∈ nonnegOrthant L := fun k l => by
    simpa using mul_nonneg (hlam k) ((hi.2.1 k).1 l)
  have hz'm : ∀ k, z' k ∈ nonnegOrthant L := fun k l =>
    add_nonneg ((hj.2.1 k).1 l) (hzi k l)
  have hfeas : p ⬝ᵥ (fun k => f k (zj k) + helpmanExports f zi lam k) ≤
      ∑ k, p k * f k (z' k) := by
    rw [dotProduct]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
    have h := helpman_superadditive (hconc k) (hcrs k) ((hj.2.1 k).1) (hzi k)
    rw [hcrs k (lam k) (hlam k) _ ((hi.2.1 k).1)] at h
    exact h
  have hsup := factorEqm_supergradient hj hz'm
  have hsum : ∑ k, z' k = Vj + helpmanFactorContent zi lam := by
    rw [hz', Finset.sum_add_distrib, hj.2.2, helpmanFactorContent]
  rw [hsum, dotProduct_add] at hsup
  have hY : p ⬝ᵥ (fun k => f k (zj k)) = ∑ k, p k * f k (zj k) := rfl
  rw [hY]
  linarith

/-- Feenstra, **(2.17)**, p. 59: combining (2.16) with `p·X i j = w i·F i j`, the factors
embodied in `i`'s exports to `j` are worth more at `j`'s factor prices:
`(w j - w i)·F i j ≥ 0`. -/
theorem equation_2_17 {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (lam : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    0 ≤ (wj - wi) ⬝ᵥ helpmanFactorContent zi lam := by
  have h16 := equation_2_16 hconc hcrs hp hi hj lam hlam
  have hval := helpman_value_exports hcrs hi lam
  have hsplit : p ⬝ᵥ (fun k => f k (zj k) + helpmanExports f zi lam k) =
      p ⬝ᵥ (fun k => f k (zj k)) + p ⬝ᵥ helpmanExports f zi lam := by
    rw [← dotProduct_add]
    rfl
  rw [hsplit, hval] at h16
  rw [sub_dotProduct]
  linarith

/-- Feenstra, **(2.18)**, p. 59: by the same argument for `j`'s exports to `i` (share `μ`),
`(w j - w i)·F j i ≤ 0`. -/
theorem equation_2_18 {κ : Type*} [Fintype κ] {L : ℕ} {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ}
    {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) :
    (wj - wi) ⬝ᵥ helpmanFactorContent zj mu ≤ 0 := by
  have h := equation_2_17 hconc hcrs hp hj hi mu hmu
  rw [sub_dotProduct] at h ⊢
  linarith

/-- Feenstra, **(2.19), Helpman (1984a)**, p. 59: without factor price equalisation, the net
bilateral factor flows go towards the country with higher factor prices:
`(w j - w i)·(F i j - F j i) ≥ 0`. -/
theorem helpman1984a_equation_2_19 {κ : Type*} [Fintype κ] {L : ℕ}
    {f : κ → (Fin L → ℝ) → ℝ} {p : κ → ℝ} {Vi Vj wi wj : Fin L → ℝ} {zi zj : κ → Fin L → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (nonnegOrthant L) (f k))
    (hcrs : ∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant L, f k (t • x) = t * f k x)
    (hp : ∀ k, 0 ≤ p k) (hi : IsFactorEqm f p Vi wi zi) (hj : IsFactorEqm f p Vj wj zj)
    (lam mu : κ → ℝ) (hlam : ∀ k, 0 ≤ lam k) (hmu : ∀ k, 0 ≤ mu k) :
    0 ≤ (wj - wi) ⬝ᵥ (helpmanFactorContent zi lam - helpmanFactorContent zj mu) := by
  have h1 := equation_2_17 hconc hcrs hp hi hj lam hlam
  have h2 := equation_2_18 hconc hcrs hp hi hj mu hmu
  rw [dotProduct_sub]
  linarith

/-- Feenstra, (2.16), p. 58, in the book's GDP-function form: if `G(p, ·)` is concave on
`ℝ^L₊` and differentiable at `V j` with gradient `w j` (`∂G/∂V = w j`), then
`G(p, V j + F) ≤ G(p, V j) + w j·F` for any `F` with `V j + F ≥ 0`. -/
theorem equation_2_16_gdp {L : ℕ} {G : (Fin L → ℝ) → ℝ} {G' : (Fin L → ℝ) →L[ℝ] ℝ}
    {Vj wj F : Fin L → ℝ} (hconc : ConcaveOn ℝ (nonnegOrthant L) G)
    (hVj : Vj ∈ nonnegOrthant L) (hVF : Vj + F ∈ nonnegOrthant L) (hG : HasFDerivAt G G' Vj)
    (hgrad : ∀ v, G' v = wj ⬝ᵥ v) :
    G (Vj + F) ≤ G Vj + wj ⬝ᵥ F := by
  have h := concave_le_fderiv hconc hVj hVF hG
  rwa [add_sub_cancel_left, hgrad] at h

/-- Feenstra, (2.16)–(2.17), p. 58–59, in the book's GDP-function form: if
`p·(Y j + X) ≤ G(p, V j + F)` (feasibility), `G(p, V j) = p·Y j`, `G` is concave and
differentiable at `V j` with gradient `w j`, and `p·X = w i·F` (constant returns in `i`), then
`(w j - w i)·F ≥ 0`. -/
theorem equation_2_17_gdp {γ : Type*} [Fintype γ] {L : ℕ} {G : (Fin L → ℝ) → ℝ}
    {G' : (Fin L → ℝ) →L[ℝ] ℝ} (p Yj X : γ → ℝ) {Vj wi wj F : Fin L → ℝ}
    (hconc : ConcaveOn ℝ (nonnegOrthant L) G) (hVj : Vj ∈ nonnegOrthant L)
    (hVF : Vj + F ∈ nonnegOrthant L) (hG : HasFDerivAt G G' Vj) (hgrad : ∀ v, G' v = wj ⬝ᵥ v)
    (hfeas : p ⬝ᵥ (Yj + X) ≤ G (Vj + F)) (hGDP : G Vj = p ⬝ᵥ Yj) (hval : p ⬝ᵥ X = wi ⬝ᵥ F) :
    0 ≤ (wj - wi) ⬝ᵥ F := by
  have h := equation_2_16_gdp hconc hVj hVF hG hgrad
  rw [dotProduct_add] at hfeas
  rw [sub_dotProduct]
  linarith

/-- The linear technologies of the Helpman instance: good 0 is `2 z₀ + z₁`, good 1 is
`z₀ + 2 z₁`. -/
def helpmanExampleTech : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun z => 2 * z 0 + z 1, fun z => z 0 + 2 * z 1]

/-- Feenstra, pp. 58–59: the hypotheses of Helpman's inequalities can hold **without factor
price equalisation**. Linear (hence concave, constant-returns) technologies
`f₀ = 2z₀ + z₁`, `f₁ = z₀ + 2z₁`, prices `(1, 1)`; country `i` owns `(1, 0)`, produces good 0,
factor prices `(2, 3)`; country `j` owns `(0, 1)`, produces good 1, factor prices `(3, 2)`.
With export shares `λ = (1/2, 0)` and `μ = (0, 1/2)`, (2.19) holds strictly:
`(w j - w i)·(F i j - F j i) = 1`. -/
theorem helpman_instance :
    let p : Fin 2 → ℝ := ![1, 1]
    let wi : Fin 2 → ℝ := ![2, 3]
    let wj : Fin 2 → ℝ := ![3, 2]
    let zi : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    let zj : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 1]]
    let lam : Fin 2 → ℝ := ![1 / 2, 0]
    let mu : Fin 2 → ℝ := ![0, 1 / 2]
    (∀ k, ConcaveOn ℝ (nonnegOrthant 2) (helpmanExampleTech k)) ∧
      (∀ k, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ nonnegOrthant 2,
        helpmanExampleTech k (t • x) = t * helpmanExampleTech k x) ∧
      IsFactorEqm helpmanExampleTech p ![1, 0] wi zi ∧
      IsFactorEqm helpmanExampleTech p ![0, 1] wj zj ∧ wi ≠ wj ∧
      (wj - wi) ⬝ᵥ (helpmanFactorContent zi lam - helpmanFactorContent zj mu) = 1 := by
  intro p wi wj zi zj lam mu
  refine ⟨fun k => ?_, fun k t _ x _ => ?_, ⟨fun l => ?_, fun k => ⟨fun l => ?_, fun z' hz' => ?_⟩,
    ?_⟩, ⟨fun l => ?_, fun k => ⟨fun l => ?_, fun z' hz' => ?_⟩, ?_⟩, fun h => ?_, ?_⟩
  · refine ⟨convex_nonnegOrthant 2, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    fin_cases k <;> simp [helpmanExampleTech] <;> ring
  · fin_cases k <;> simp [helpmanExampleTech] <;> ring
  · fin_cases l <;> simp [wi]
  · fin_cases k <;> fin_cases l <;> simp [zi]
  · have h0 := hz' 0
    have h1 := hz' 1
    fin_cases k <;> simp [helpmanExampleTech, p, wi, zi, dotProduct, Fin.sum_univ_succ] <;>
      linarith
  · ext l
    fin_cases l <;> simp [zi, Fin.sum_univ_succ]
  · fin_cases l <;> simp [wj]
  · fin_cases k <;> fin_cases l <;> simp [zj]
  · have h0 := hz' 0
    have h1 := hz' 1
    fin_cases k <;> simp [helpmanExampleTech, p, wj, zj, dotProduct, Fin.sum_univ_succ] <;>
      linarith
  · ext l
    fin_cases l <;> simp [zj, Fin.sum_univ_succ]
  · have := congrFun h 0
    simp [wi, wj] at this
  · simp [helpmanFactorContent, wi, wj, zi, zj, lam, mu, dotProduct, Fin.sum_univ_succ]
    norm_num

end Feenstra.HeckscherOhlin
