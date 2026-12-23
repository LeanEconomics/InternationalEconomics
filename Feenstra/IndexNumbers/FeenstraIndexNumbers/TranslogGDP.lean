/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.GDPPriceIndex
import FeenstraIndexNumbers.TranslogCCD

/-!
# The translog GDP function and Theorem 4 (Caves–Christensen–Diewert 1982)

Feenstra, Appendix A, (A.27)–(A.30), pp. 423–424. The translog GDP function (A.27) has the same
form as the translog cost function (A.14), with the endowments `v` in place of the outputs `y`,
so it reuses `TranslogParams` and `translogCost`.

* `translogGDP` (A.27); `equation_A_28`: under (A.28) (`TranslogRestrictions`) it is linearly
  homogeneous in prices; `TranslogGDPEndowmentRestrictions` (A.29), `translogGDPSwap`,
  `translogLogCost_swap`, `equation_A_29`: under (A.29) it is linearly homogeneous in endowments.
* `translogGDP_hotelling`: if `q` is revenue maximising, `p'·q ≤ G(p', v)` for all positive `p'`
  with equality at `p` (A.24), the observed net-output shares `pᵢqᵢ/p·q` are the translog shares
  `∂ln G/∂ln pᵢ` (Hotelling's lemma); `translogGDP_revenue_le_of_gdpFunction`: the first
  hypothesis holds when the translog is the GDP function (A.22) of a technology containing `q`.
* `theorem_4_log`, `theorem_4`: **Theorem 4 (CCD 1982)**, (A.30),
  `[P⁰(p⁰, p¹, v⁰) P¹(p⁰, p¹, v¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)`, for net outputs of any sign.
* `translogGDPImportParams`, `translogGDPImport_eq`, `theorem_4_instance`: the GDP function
  `G(p, v) = v p₁²/p₂` (good 1 produced, good 2 an imported input with `q₂ < 0`) satisfies every
  hypothesis (non-vacuity), including (A.28) and (A.29).
-/

namespace Feenstra.IndexNumbers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Feenstra, translog GDP function (A.27), p. 423: `ln G(p, v) = α₀ + ∑ αᵢ ln pᵢ + ∑ βₖ ln vₖ +
½ ∑∑ γᵢⱼ ln pᵢ ln pⱼ + ½ ∑∑ δₖₗ ln vₖ ln vₗ + ∑∑ φᵢₖ ln pᵢ ln vₖ`; the form of (A.14) with the
endowments in place of the outputs. -/
noncomputable def translogGDP (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) : ℝ :=
  translogCost θ p v

/-- Feenstra (A.28), p. 423: under `γᵢⱼ = γⱼᵢ`, `∑ αᵢ = 1`, `∑ᵢ γᵢⱼ = ∑ᵢ φᵢₖ = 0`
(`TranslogRestrictions`), the translog GDP function is linearly homogeneous in prices. -/
theorem equation_A_28 (θ : TranslogParams ι κ) (hθ : TranslogRestrictions θ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (v : κ → ℝ) {c : ℝ} (hc : 0 < c) :
    translogGDP θ (fun i => c * p i) v = c * translogGDP θ p v :=
  equation_A_15 θ hθ hp v hc

/-- Feenstra (A.29), p. 423: `δₖₗ = δₗₖ`, `∑ βₖ = 1`, `∑ₖ δₖₗ = 0` and `∑ₖ φᵢₖ = 0`. -/
def TranslogGDPEndowmentRestrictions (θ : TranslogParams ι κ) : Prop :=
  (∀ k l, θ.δ k l = θ.δ l k) ∧ ∑ k, θ.β k = 1 ∧ (∀ l, ∑ k, θ.δ k l = 0) ∧
    (∀ i, ∑ k, θ.φ i k = 0)

/-- The translog parameters with the roles of prices and endowments exchanged. -/
def translogGDPSwap (θ : TranslogParams ι κ) : TranslogParams κ ι where
  α₀ := θ.α₀
  α := θ.β
  β := θ.α
  γ := θ.δ
  δ := θ.γ
  φ := fun k i => θ.φ i k

/-- The translog is symmetric in its two arguments once the parameters are swapped. -/
lemma translogLogCost_swap (θ : TranslogParams ι κ) (p : ι → ℝ) (v : κ → ℝ) :
    translogLogCost θ p v = translogLogCost (translogGDPSwap θ) v p := by
  unfold translogLogCost translogGDPSwap
  simp only
  rw [Finset.sum_comm (f := fun k i => θ.φ i k * Real.log (v k) * Real.log (p i))]
  have h : ∑ i, ∑ k, θ.φ i k * Real.log (v k) * Real.log (p i) =
      ∑ i, ∑ k, θ.φ i k * Real.log (p i) * Real.log (v k) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

/-- Feenstra (A.29), p. 423: under (A.29) the translog GDP function is linearly homogeneous in
the endowments (positive endowments), `G(p, cv) = c G(p, v)`. -/
theorem equation_A_29 (θ : TranslogParams ι κ) (hθ : TranslogGDPEndowmentRestrictions θ)
    (p : ι → ℝ) {v : κ → ℝ} (hv : ∀ k, 0 < v k) {c : ℝ} (hc : 0 < c) :
    translogGDP θ p (fun k => c * v k) = c * translogGDP θ p v := by
  obtain ⟨hδ, hβ, hδ0, hφ⟩ := hθ
  have hθ' : TranslogRestrictions (translogGDPSwap θ) := ⟨hδ, hβ, hδ0, hφ⟩
  have h := equation_A_15 (translogGDPSwap θ) hθ' hv p hc
  unfold translogGDP translogCost
  unfold translogCost at h
  rw [translogLogCost_swap, translogLogCost_swap θ p v, h]

/-- Revenue maximisation with the translog as GDP function: if the translog equals the GDP
function (A.22) of a technology `S` at all positive prices, and `q` is feasible with `v` with
bounded revenues, then `p'·q ≤ G(p', v)` at all positive `p'`. -/
theorem translogGDP_revenue_le_of_gdpFunction {θ : TranslogParams ι κ}
    {S : Set ((ι → ℝ) × (κ → ℝ))} {q : ι → ℝ} {v : κ → ℝ}
    (hG : ∀ p : ι → ℝ, (∀ i, 0 < p i) → gdpFunction S p v = translogGDP θ p v)
    (hbdd : ∀ p : ι → ℝ, BddAbove ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈ S}))
    (hq : (q, v) ∈ S) (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    ∑ i, q i * p i ≤ translogGDP θ p v := by
  rw [← hG p hp]
  exact gdpFunction_ge (hbdd p) hq

/-- Hotelling's lemma for the translog GDP function, Feenstra p. 424: if `q` earns at most
`G(p', v)` at every positive `p'` and exactly `G(p, v)` at `p` (revenue maximisation, (A.24)),
the observed net-output shares `pᵢqᵢ / p·q` equal the translog shares `∂ln G/∂ln pᵢ`. The
`qᵢ` may have any sign. -/
theorem translogGDP_hotelling (θ : TranslogParams ι κ) (hγ : ∀ i j, θ.γ i j = θ.γ j i)
    {p q : ι → ℝ} {v : κ → ℝ} (hp : ∀ i, 0 < p i)
    (hmax : ∀ p' : ι → ℝ, (∀ i, 0 < p' i) → ∑ i, q i * p' i ≤ translogGDP θ p' v)
    (hA24 : translogGDP θ p v = ∑ i, q i * p i) (i : ι) :
    expenditureShare p q i = translogShare θ p v i := by
  classical
  set e : ι → ℝ := fun k => if k = i then 1 else 0 with he
  have hp0 : (fun k => Real.exp (Real.log (p k) + 0 * e k)) = p := funext fun k => by
    rw [zero_mul, add_zero, Real.exp_log (hp k)]
  have hG : HasDerivAt
      (fun t : ℝ => translogGDP θ (fun k => Real.exp (Real.log (p k) + t * e k)) v)
      (translogGDP θ p v * translogShare θ p v i) 0 := by
    have h := (translogShare_hasDerivAt θ hγ p e v).exp
    unfold translogGDP translogCost
    convert h using 1
    rw [hp0]
    congr 1
    simp [he]
  have hH : HasDerivAt (fun t : ℝ => ∑ k, q k * Real.exp (Real.log (p k) + t * e k))
      (q i * p i) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℝ))
      (A := fun k t => q k * Real.exp (Real.log (p k) + t * e k))
      (A' := fun k => q k * (Real.exp (Real.log (p k) + 0 * e k) * e k))
      fun k _ => (((hasDerivAt_mul_const (e k)).const_add (Real.log (p k))).exp).const_mul (q k)
    convert h using 1
    simp [he, Real.exp_log (hp i)]
  have hmin : IsLocalMin (fun t : ℝ => translogGDP θ (fun k => Real.exp (Real.log (p k) +
      t * e k)) v - ∑ k, q k * Real.exp (Real.log (p k) + t * e k)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : translogGDP θ (fun k => Real.exp (Real.log (p k) + 0 * e k)) v -
        ∑ k, q k * Real.exp (Real.log (p k) + 0 * e k) = 0 := by
      rw [hp0, hA24]
      simp only [zero_mul, add_zero, Real.exp_log (hp _), sub_self]
    have ht := hmax (fun k => Real.exp (Real.log (p k) + t * e k)) fun k => Real.exp_pos _
    simp only at h0 ⊢
    rw [h0]
    linarith
  have hd := hmin.hasDerivAt_eq_zero (hG.sub hH)
  have hGpos : 0 < translogGDP θ p v := Real.exp_pos _
  unfold expenditureShare
  have hsum : ∑ j, p j * q j = translogGDP θ p v := by
    rw [hA24]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hsum, div_eq_iff hGpos.ne']
  linarith

/-- **Theorem 4 (Caves–Christensen–Diewert 1982)** in logs, Feenstra (A.30), p. 424: with a
common symmetric `γ` and revenue-maximising net outputs in both periods,
`½ [ln P⁰(p⁰, p¹, v⁰) + ln P¹(p⁰, p¹, v¹)] = ln P_T(p⁰, p¹, q⁰, q¹)`. -/
theorem theorem_4_log {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hmax₀ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) :
    (1 / 2) * ((translogLogCost θ₀ p₁ v₀ - translogLogCost θ₀ p₀ v₀) +
      (translogLogCost θ₁ p₁ v₁ - translogLogCost θ₁ p₀ v₁)) =
        Real.log (tornqvist p₀ p₁ q₀ q₁) := by
  have hγ₁ : ∀ i j, θ₁.γ i j = θ₁.γ j i := by rw [hcommon]; exact hγ
  exact theorem_3_log hγ hcommon hp₀ hp₁ (translogGDP_hotelling θ₀ hγ hp₀ hmax₀ hA24₀)
    (translogGDP_hotelling θ₁ hγ₁ hp₁ hmax₁ hA24₁)

/-- **Theorem 4 (Caves–Christensen–Diewert 1982)**, Feenstra (A.30), p. 424: with a common
symmetric `γ` and revenue-maximising net outputs `qᵗ` at `pᵗ` (any signs: outputs positive,
inputs negative), `[P⁰(p⁰, p¹, v⁰) P¹(p⁰, p¹, v¹)]^{1/2} = P_T(p⁰, p¹, q⁰, q¹)`. Homogeneity in
`v` (A.29) is not needed. -/
theorem theorem_4 {θ₀ θ₁ : TranslogParams ι κ} (hγ : ∀ i j, θ₀.γ i j = θ₀.γ j i)
    (hcommon : θ₁.γ = θ₀.γ) {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ v₁ : κ → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i)
    (hmax₀ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₀ i * p i ≤ translogGDP θ₀ p v₀)
    (hA24₀ : translogGDP θ₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hmax₁ : ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, q₁ i * p i ≤ translogGDP θ₁ p v₁)
    (hA24₁ : translogGDP θ₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) :
    Real.sqrt (translogGDP θ₀ p₁ v₀ / translogGDP θ₀ p₀ v₀ *
      (translogGDP θ₁ p₁ v₁ / translogGDP θ₁ p₀ v₁)) = tornqvist p₀ p₁ q₀ q₁ := by
  have hγ₁ : ∀ i j, θ₁.γ i j = θ₁.γ j i := by rw [hcommon]; exact hγ
  exact theorem_3 hγ hcommon hp₀ hp₁ (translogGDP_hotelling θ₀ hγ hp₀ hmax₀ hA24₀)
    (translogGDP_hotelling θ₁ hγ₁ hp₁ hmax₁ hA24₁)

/-- Translog GDP parameters for `G(p, v) = e^{a} v p₁²/p₂`: `α = (2, −1)`, `β = 1`, all
second-order terms zero, `α₀ = a`. -/
noncomputable def translogGDPImportParams (a : ℝ) : TranslogParams (Fin 2) (Fin 1) where
  α₀ := a
  α := ![2, -1]
  β := fun _ => 1
  γ := 0
  δ := 0
  φ := 0

/-- The translog with `translogGDPImportParams a` is `G(p, v) = e^{a} v p₁²/p₂`. -/
lemma translogGDPImport_eq (a : ℝ) {p : Fin 2 → ℝ} {v : Fin 1 → ℝ} (hp : ∀ i, 0 < p i)
    (hv : 0 < v 0) :
    translogGDP (translogGDPImportParams a) p v = Real.exp a * (v 0 * p 0 ^ 2 / p 1) := by
  have hlog : translogLogCost (translogGDPImportParams a) p v =
      a + Real.log (v 0 * p 0 ^ 2 / p 1) := by
    rw [Real.log_div (by have := hp 0; positivity) (hp 1).ne',
      Real.log_mul hv.ne' (by have := hp 0; positivity), Real.log_pow]
    simp [translogLogCost, translogGDPImportParams, Fin.sum_univ_two]
    ring
  unfold translogGDP translogCost
  rw [hlog, Real.exp_add, Real.exp_log (by have := hp 0; have := hp 1; positivity)]

/-- The revenue-maximising net outputs of `G(p, v) = e^{a} v p₁²/p₂`:
`q = e^{a} v (2p₁/p₂, −p₁²/p₂²)`; good 2 is an input. -/
noncomputable def translogGDPImportQuantity (a : ℝ) (p : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    Fin 2 → ℝ :=
  ![Real.exp a * v 0 * (2 * p 0 / p 1), -(Real.exp a * v 0 * (p 0 ^ 2 / p 1 ^ 2))]

/-- The net outputs `translogGDPImportQuantity` are revenue maximising: they earn at most
`G(p', v)` at every positive `p'`, with equality at `p`. -/
lemma translogGDPImport_max (a : ℝ) {p : Fin 2 → ℝ} {v : Fin 1 → ℝ} (hp : ∀ i, 0 < p i)
    (hv : 0 < v 0) :
    (∀ p' : Fin 2 → ℝ, (∀ i, 0 < p' i) →
      ∑ i, translogGDPImportQuantity a p v i * p' i ≤ translogGDP (translogGDPImportParams a) p' v)
      ∧ translogGDP (translogGDPImportParams a) p v =
        ∑ i, translogGDPImportQuantity a p v i * p i := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hE := Real.exp_pos a
  refine ⟨fun p' hp' => ?_, ?_⟩
  · have h0 := hp' 0
    have h1 := hp' 1
    rw [translogGDPImport_eq a hp' hv]
    simp only [translogGDPImportQuantity, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have key : Real.exp a * v 0 * (2 * p 0 / p 1) * p' 0 +
        -(Real.exp a * v 0 * (p 0 ^ 2 / p 1 ^ 2)) * p' 1 ≤
        Real.exp a * (v 0 * p' 0 ^ 2 / p' 1) := by
      rw [← sub_nonneg]
      have e : Real.exp a * (v 0 * p' 0 ^ 2 / p' 1) -
          (Real.exp a * v 0 * (2 * p 0 / p 1) * p' 0 +
            -(Real.exp a * v 0 * (p 0 ^ 2 / p 1 ^ 2)) * p' 1) =
          Real.exp a * v 0 * (p' 0 * p 1 - p 0 * p' 1) ^ 2 / (p' 1 * p 1 ^ 2) := by
        field_simp
        ring
      rw [e]
      positivity
    exact key
  · rw [translogGDPImport_eq a hp hv]
    simp only [translogGDPImportQuantity, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    ring

/-- Non-vacuity of `theorem_4`: with `G⁰ = translogGDPImportParams a₀` and
`G¹ = translogGDPImportParams a₁` (technical change `a₁ − a₀`, common `γ = 0`), the parameters
satisfy (A.28) and (A.29), the net outputs `translogGDPImportQuantity` (with an imported input,
`q₂ < 0`) are revenue maximising, and the conclusion (A.30) holds. -/
theorem theorem_4_instance (a₀ a₁ : ℝ) {p₀ p₁ : Fin 2 → ℝ} {v₀ v₁ : Fin 1 → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) (hp₁ : ∀ i, 0 < p₁ i) (hv₀ : 0 < v₀ 0) (hv₁ : 0 < v₁ 0) :
    TranslogRestrictions (translogGDPImportParams a₀) ∧
      TranslogGDPEndowmentRestrictions (translogGDPImportParams a₀) ∧
      translogGDPImportQuantity a₀ p₀ v₀ 1 < 0 ∧
      Real.sqrt (translogGDP (translogGDPImportParams a₀) p₁ v₀ /
        translogGDP (translogGDPImportParams a₀) p₀ v₀ *
        (translogGDP (translogGDPImportParams a₁) p₁ v₁ /
          translogGDP (translogGDPImportParams a₁) p₀ v₁)) =
        tornqvist p₀ p₁ (translogGDPImportQuantity a₀ p₀ v₀)
          (translogGDPImportQuantity a₁ p₁ v₁) := by
  obtain ⟨hm₀, hA₀⟩ := translogGDPImport_max a₀ hp₀ hv₀
  obtain ⟨hm₁, hA₁⟩ := translogGDPImport_max a₁ hp₁ hv₁
  refine ⟨⟨fun i j => rfl, ?_, fun j => by simp [translogGDPImportParams],
      fun k => by simp [translogGDPImportParams]⟩,
    ⟨fun k l => rfl, by simp [translogGDPImportParams], fun l => by
      simp [translogGDPImportParams], fun i => by simp [translogGDPImportParams]⟩, ?_,
    theorem_4 (θ₀ := translogGDPImportParams a₀) (θ₁ := translogGDPImportParams a₁)
      (fun i j => rfl) rfl hp₀ hp₁ hm₀ hA₀ hm₁ hA₁⟩
  · simp [translogGDPImportParams, Fin.sum_univ_two]
    norm_num
  · have := hp₀ 0
    have := hp₀ 1
    have := Real.exp_pos a₀
    simp only [translogGDPImportQuantity, Matrix.cons_val_one, Matrix.cons_val_zero,
      neg_lt_zero]
    positivity

end Feenstra.IndexNumbers
