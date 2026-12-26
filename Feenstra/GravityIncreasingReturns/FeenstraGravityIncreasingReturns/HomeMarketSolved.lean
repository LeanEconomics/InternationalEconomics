/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.HomeMarket
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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
