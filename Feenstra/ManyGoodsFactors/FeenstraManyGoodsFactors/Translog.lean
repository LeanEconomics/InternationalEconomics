/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The translog GDP function (Feenstra, Ch. 3, pp. 76–78)

Work in log coordinates: `x i = ln pᵢ` (log prices of the `N` goods) and `v k = ln V_k` (log
endowments of the `M` factors). The parameters of (3.15) are bundled in `TranslogParams N M`.

Definitions:

* `translogLnG T x v`: the translog `ln G` of (3.15), p. 76; `translogGDP T p V` its level `G`;
* `translogPriceRestrictions T`: (3.16), p. 76; `translogEndowmentRestrictions T`: (3.17), p. 76;
* `translogOutputShare T x v i`: the right side `sᵢ` of (3.18), p. 77;
  `translogFactorShare T x v k`: the right side `s_k` of (3.19), p. 77;
* `translogOutput T x v i = sᵢ G / pᵢ` and `translogFactorPrice T x v k = s_k G / V_k`, p. 77–78;
* `translogSwap T`: the same function with the roles of goods and factors exchanged.

Results:

* `translogLnG_line`: `ln G` restricted to any line is the quadratic
  `ln G + t (Σ dᵢ sᵢ + Σ e_k s_k) + t² Q / 2` (γ, δ symmetric);
* `problem_3_2_a`, `problem_3_2_b` (Problem 3.2): with symmetry, `G` is homogeneous of degree one
  in prices iff (3.16), in endowments iff (3.17) (log form); level forms `equation_3_16`,
  `equation_3_17`;
* `equation_3_18`, `equation_3_19`: the shares are exact log-derivatives of `ln G`;
  `equation_3_18_level`, `equation_3_19_level`: `∂G/∂pᵢ = sᵢ G / pᵢ`, `∂G/∂V_k = s_k G / V_k`;
* `translogOutputShare_sum`, `translogFactorShare_sum`: the shares sum to one (p. 77);
* `equation_3_20` (Rybczynski elasticity `φ_ik / sᵢ + s_k`), `equation_3_21` (Stolper–Samuelson
  elasticity `φ_ik / s_k + sᵢ`), `equation_3_22`, `equation_3_22_ne` (factor-price elasticities),
  and the supply elasticity `translog_supply_elasticity` (`γ_ij / sᵢ + s_j − [i = j]`);
* `translog_fpi_local_iff` (p. 78: (3.22) vanishes iff `δ_kk = s_k(1 − s_k)`, `δ_kl = −s_k s_l`)
  and `translog_fpi_not_global` (p. 78: it cannot vanish at every endowment when `M ≥ 2`);
* `equation_3_24` (Hicks-neutral productivity enters the GDP function only through `Aᵢ pᵢ`) and
  `equation_3_25` (the share equations in `ln(Aⱼ pⱼ)`), p. 81.
-/

namespace Feenstra.ManyGoodsFactors

open Real Finset

/-- Feenstra, translog GDP function (3.15), p. 76: the parameters `α₀`, `αᵢ`, `β_k`, `γ_ij`,
`δ_kl`, `φ_ik` for `N` goods and `M` factors. -/
structure TranslogParams (N M : ℕ) where
  α₀ : ℝ
  α : Fin N → ℝ
  β : Fin M → ℝ
  γ : Matrix (Fin N) (Fin N) ℝ
  δ : Matrix (Fin M) (Fin M) ℝ
  φ : Matrix (Fin N) (Fin M) ℝ

variable {N M : ℕ}

/-- Feenstra, (3.15), p. 76: `ln G` as a function of log prices `x i = ln pᵢ` and log endowments
`v k = ln V_k`. -/
noncomputable def translogLnG (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) : ℝ :=
  T.α₀ + ∑ i, T.α i * x i + ∑ k, T.β k * v k + (1 / 2) * ∑ i, ∑ j, T.γ i j * x i * x j +
    (1 / 2) * ∑ k, ∑ l, T.δ k l * v k * v l + ∑ i, ∑ k, T.φ i k * x i * v k

/-- Feenstra, (3.15), p. 76: the translog GDP function `G(p, V)` in levels (for `p, V ≫ 0`). -/
noncomputable def translogGDP (T : TranslogParams N M) (p : Fin N → ℝ) (V : Fin M → ℝ) : ℝ :=
  exp (translogLnG T (fun i => log (p i)) (fun k => log (V k)))

/-- Feenstra, (3.16), p. 76: `Σᵢ αᵢ = 1` and `Σᵢ γ_ij = Σᵢ φ_ik = 0`. -/
def translogPriceRestrictions (T : TranslogParams N M) : Prop :=
  ∑ i, T.α i = 1 ∧ (∀ j, ∑ i, T.γ i j = 0) ∧ ∀ k, ∑ i, T.φ i k = 0

/-- Feenstra, (3.17), p. 76: `Σ_k β_k = 1` and `Σ_k δ_kl = Σ_k φ_ik = 0`. -/
def translogEndowmentRestrictions (T : TranslogParams N M) : Prop :=
  ∑ k, T.β k = 1 ∧ (∀ l, ∑ k, T.δ k l = 0) ∧ ∀ i, ∑ k, T.φ i k = 0

/-- Feenstra, (3.18), p. 77: the output share `sᵢ = αᵢ + Σⱼ γ_ij ln pⱼ + Σ_k φ_ik ln V_k`. -/
def translogOutputShare (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    ℝ :=
  T.α i + ∑ j, T.γ i j * x j + ∑ k, T.φ i k * v k

/-- Feenstra, (3.19), p. 77: the factor share `s_k = β_k + Σ_l δ_kl ln V_l + Σᵢ φ_ik ln pᵢ`. -/
def translogFactorShare (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) (k : Fin M) :
    ℝ :=
  T.β k + ∑ l, T.δ k l * v l + ∑ i, T.φ i k * x i

/-- Feenstra, p. 77: the output `yᵢ = sᵢ G / pᵢ` implied by the share `sᵢ = pᵢ yᵢ / G`. -/
noncomputable def translogOutput (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (i : Fin N) : ℝ :=
  translogOutputShare T x v i * exp (translogLnG T x v) / exp (x i)

/-- Feenstra, p. 78: the factor price `w_k = s_k G / V_k` implied by `s_k = w_k V_k / G`. -/
noncomputable def translogFactorPrice (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k : Fin M) : ℝ :=
  translogFactorShare T x v k * exp (translogLnG T x v) / exp (v k)

/-- The translog with the roles of goods and factors exchanged (`α ↔ β`, `γ ↔ δ`, `φ ↦ φᵀ`). -/
def translogSwap (T : TranslogParams N M) : TranslogParams M N :=
  ⟨T.α₀, T.β, T.α, T.δ, T.γ, T.φ.transpose⟩

lemma translogLnG_swap (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) :
    translogLnG (translogSwap T) v x = translogLnG T x v := by
  unfold translogLnG translogSwap
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun k i => T.φ i k * v k * x i)]
  have h : ∑ i, ∑ k, T.φ i k * v k * x i = ∑ i, ∑ k, T.φ i k * x i * v k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]; ring

lemma translogFactorShare_eq_swap (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k : Fin M) :
    translogFactorShare T x v k = translogOutputShare (translogSwap T) v x k := rfl

lemma translogFactorPrice_eq_swap (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k : Fin M) :
    translogFactorPrice T x v k = translogOutput (translogSwap T) v x k := by
  unfold translogFactorPrice translogOutput
  rw [translogLnG_swap, translogFactorShare_eq_swap]

lemma translogPriceRestrictions_swap (T : TranslogParams N M) :
    translogPriceRestrictions (translogSwap T) ↔ translogEndowmentRestrictions T := Iff.rfl

lemma translogEndowmentRestrictions_swap (T : TranslogParams N M) :
    translogEndowmentRestrictions (translogSwap T) ↔ translogPriceRestrictions T := Iff.rfl

/-- The quadratic coefficient of `ln G` along the direction `(d, e)`. -/
def translogQuad (T : TranslogParams N M) (d : Fin N → ℝ) (e : Fin M → ℝ) : ℝ :=
  ∑ i, ∑ j, T.γ i j * d i * d j + ∑ k, ∑ l, T.δ k l * e k * e l +
    2 * ∑ i, ∑ k, T.φ i k * d i * e k

/-- Feenstra, (3.15)–(3.19), pp. 76–77: along any line `(x + t d, v + t e)` the translog `ln G` is
the quadratic `ln G(x, v) + t (Σᵢ dᵢ sᵢ + Σ_k e_k s_k) + t² Q / 2`, when `γ` and `δ` are
symmetric. -/
theorem translogLnG_line (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x d : Fin N → ℝ) (v e : Fin M → ℝ) (t : ℝ) :
    translogLnG T (x + t • d) (v + t • e) = translogLnG T x v +
      t * (∑ i, d i * translogOutputShare T x v i + ∑ k, e k * translogFactorShare T x v k) +
      t ^ 2 / 2 * translogQuad T d e := by
  have hγ' : ∀ i j, T.γ j i = T.γ i j := fun i j => by
    rw [← Matrix.transpose_apply T.γ i j, hγ]
  have hδ' : ∀ k l, T.δ l k = T.δ k l := fun k l => by
    rw [← Matrix.transpose_apply T.δ k l, hδ]
  have sγ : ∑ i, ∑ j, T.γ i j * x i * d j = ∑ i, ∑ j, T.γ i j * d i * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hγ' i j]; ring
  have sδ : ∑ k, ∑ l, T.δ k l * v k * e l = ∑ k, ∑ l, T.δ k l * e k * v l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hδ' k l]; ring
  have sφ : ∑ i, ∑ k, T.φ i k * x i * e k = ∑ k, ∑ i, e k * (T.φ i k * x i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hA : ∑ i, T.α i * (x + t • d) i = ∑ i, T.α i * x i + t * ∑ i, T.α i * d i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ k, T.β k * (v + t • e) k = ∑ k, T.β k * v k + t * ∑ k, T.β k * e k := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hG : ∑ i, ∑ j, T.γ i j * (x + t • d) i * (x + t • d) j = ∑ i, ∑ j, T.γ i j * x i * x j +
      t * (∑ i, ∑ j, T.γ i j * x i * d j + ∑ i, ∑ j, T.γ i j * d i * x j) +
      t ^ 2 * ∑ i, ∑ j, T.γ i j * d i * d j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hD : ∑ k, ∑ l, T.δ k l * (v + t • e) k * (v + t • e) l = ∑ k, ∑ l, T.δ k l * v k * v l +
      t * (∑ k, ∑ l, T.δ k l * v k * e l + ∑ k, ∑ l, T.δ k l * e k * v l) +
      t ^ 2 * ∑ k, ∑ l, T.δ k l * e k * e l := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hF : ∑ i, ∑ k, T.φ i k * (x + t • d) i * (v + t • e) k = ∑ i, ∑ k, T.φ i k * x i * v k +
      t * (∑ i, ∑ k, T.φ i k * d i * v k + ∑ i, ∑ k, T.φ i k * x i * e k) +
      t ^ 2 * ∑ i, ∑ k, T.φ i k * d i * e k := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hS : ∑ i, d i * translogOutputShare T x v i = ∑ i, T.α i * d i +
      ∑ i, ∑ j, T.γ i j * d i * x j + ∑ i, ∑ k, T.φ i k * d i * v k := by
    unfold translogOutputShare
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hS' : ∑ k, e k * translogFactorShare T x v k = ∑ k, T.β k * e k +
      ∑ k, ∑ l, T.δ k l * e k * v l + ∑ k, ∑ i, e k * (T.φ i k * x i) := by
    unfold translogFactorShare
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  unfold translogLnG translogQuad
  rw [hA, hB, hG, hD, hF, hS, hS', sγ, sδ, sφ]
  ring

lemma translog_update_eq (x : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    Function.update x i s = x + (s - x i) • Pi.single i (1 : ℝ) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

lemma translog_sum_single_mul (i : Fin N) (f : Fin N → ℝ) :
    ∑ j, (Pi.single i (1 : ℝ) : Fin N → ℝ) j * f j = f i := by
  simp [Pi.single_apply]

/-- The shares move linearly along a line:
`sᵢ(x + c d, v + c e) = sᵢ + c (Σⱼ γ_ij dⱼ + Σ_k φ_ik e_k)`. -/
lemma translogOutputShare_line (T : TranslogParams N M) (x d : Fin N → ℝ) (v e : Fin M → ℝ)
    (c : ℝ) (i : Fin N) :
    translogOutputShare T (x + c • d) (v + c • e) i = translogOutputShare T x v i +
      c * (∑ j, T.γ i j * d j + ∑ k, T.φ i k * e k) := by
  unfold translogOutputShare
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have h1 : ∑ j, T.γ i j * (c * d j) = ∑ j, c * (T.γ i j * d j) :=
    Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ k, T.φ i k * (c * e k) = ∑ k, c * (T.φ i k * e k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]; ring

/-- A quadratic `c + (s − a) D + (s − a)² Q / 2` has derivative `D` at `a`. -/
lemma translog_hasDerivAt_quadratic (c D Q a : ℝ) :
    HasDerivAt (fun s => c + (s - a) * D + (s - a) ^ 2 / 2 * Q) D a := by
  have h1 : HasDerivAt (fun s : ℝ => s - a) 1 a := (hasDerivAt_id a).sub_const a
  have h := ((h1.mul_const D).const_add c).add (((h1.pow 2).div_const 2).mul_const Q)
  convert h using 1
  simp

/-- The translog `ln G` along a line has derivative `Σᵢ dᵢ sᵢ + Σ_k e_k s_k`. -/
theorem translog_hasDerivAt_line (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x d : Fin N → ℝ) (v e : Fin M → ℝ) (a : ℝ) :
    HasDerivAt (fun s => translogLnG T (x + (s - a) • d) (v + (s - a) • e))
      (∑ i, d i * translogOutputShare T x v i + ∑ k, e k * translogFactorShare T x v k) a := by
  have h := translog_hasDerivAt_quadratic (translogLnG T x v)
    (∑ i, d i * translogOutputShare T x v i + ∑ k, e k * translogFactorShare T x v k)
    (translogQuad T d e) a
  convert h using 1
  funext s
  rw [translogLnG_line T hγ hδ]

/-- Feenstra, output share equation (3.18), p. 77: `∂ ln G / ∂ ln pᵢ = sᵢ`, with
`sᵢ = αᵢ + Σⱼ γ_ij ln pⱼ + Σ_k φ_ik ln V_k` (γ, δ symmetric). -/
theorem equation_3_18 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun s => translogLnG T (Function.update x i s) v)
      (translogOutputShare T x v i) (x i) := by
  have h := translog_hasDerivAt_line T hγ hδ x (Pi.single i 1) v 0 (x i)
  simp only [smul_zero, add_zero, Finset.sum_const_zero, Pi.zero_apply, zero_mul,
    translog_sum_single_mul] at h
  convert h using 1
  funext s
  rw [translog_update_eq]

/-- Feenstra, factor share equation (3.19), p. 77: `∂ ln G / ∂ ln V_k = s_k`, with
`s_k = β_k + Σ_l δ_kl ln V_l + Σᵢ φ_ik ln pᵢ` (γ, δ symmetric). -/
theorem equation_3_19 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (k : Fin M) :
    HasDerivAt (fun s => translogLnG T x (Function.update v k s))
      (translogFactorShare T x v k) (v k) := by
  have h := equation_3_18 (translogSwap T) hδ hγ v x k
  simp only [translogLnG_swap] at h
  exact h

lemma translog_log_update (p : Fin N → ℝ) (i : Fin N) (q : ℝ) :
    (fun j => log (Function.update p i q j)) = Function.update (fun j => log (p j)) i (log q) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- Feenstra, (3.18) in levels, p. 77: `yᵢ = ∂G/∂pᵢ = sᵢ G / pᵢ`, i.e. `sᵢ = pᵢ yᵢ / G` is the
share of good `i` in GDP. -/
theorem equation_3_18_level (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (p : Fin N → ℝ) (V : Fin M → ℝ) (i : Fin N) (hp : p i ≠ 0) :
    HasDerivAt (fun q => translogGDP T (Function.update p i q) V)
      (translogGDP T p V *
        translogOutputShare T (fun j => log (p j)) (fun k => log (V k)) i / p i) (p i) := by
  have h := ((equation_3_18 T hγ hδ (fun j => log (p j)) (fun k => log (V k)) i).comp (p i)
    (hasDerivAt_log hp)).exp
  unfold translogGDP
  simp only [translog_log_update]
  convert h using 1
  · funext q
    simp
  · simp only [Function.comp_apply, Function.update_eq_self]
    field_simp

/-- Feenstra, (3.19) in levels, p. 77: `w_k = ∂G/∂V_k = s_k G / V_k`, i.e. `s_k = w_k V_k / G` is
the share of factor `k` in GDP. -/
theorem equation_3_19_level (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (p : Fin N → ℝ) (V : Fin M → ℝ) (k : Fin M) (hV : V k ≠ 0) :
    HasDerivAt (fun q => translogGDP T p (Function.update V k q))
      (translogGDP T p V *
        translogFactorShare T (fun j => log (p j)) (fun l => log (V l)) k / V k) (V k) := by
  have h := equation_3_18_level (translogSwap T) hδ hγ V p k hV
  unfold translogGDP at h ⊢
  simp only [translogLnG_swap] at h
  exact h

/-- The output shares sum to `Σᵢ αᵢ + Σⱼ (Σᵢ γ_ij) ln pⱼ + Σ_k (Σᵢ φ_ik) ln V_k`. -/
lemma translogOutputShare_sum_eq (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ) :
    ∑ i, translogOutputShare T x v i =
      ∑ i, T.α i + ∑ j, (∑ i, T.γ i j) * x j + ∑ k, (∑ i, T.φ i k) * v k := by
  unfold translogOutputShare
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => T.γ i j * x j),
    Finset.sum_comm (f := fun i k => T.φ i k * v k)]

/-- Feenstra, p. 77: under (3.16) the output shares (3.18) sum to one. -/
theorem translogOutputShare_sum (T : TranslogParams N M) (h : translogPriceRestrictions T)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : ∑ i, translogOutputShare T x v i = 1 := by
  obtain ⟨hα, hγ, hφ⟩ := h
  rw [translogOutputShare_sum_eq]
  simp [hα, hγ, hφ]

/-- Feenstra, p. 77: under (3.17) the factor shares (3.19) sum to one. -/
theorem translogFactorShare_sum (T : TranslogParams N M) (h : translogEndowmentRestrictions T)
    (x : Fin N → ℝ) (v : Fin M → ℝ) : ∑ k, translogFactorShare T x v k = 1 :=
  translogOutputShare_sum (translogSwap T) h v x

/-- Feenstra, Problem 3.2(a), p. 98 (and fn 9, p. 76): with `γ` (and `δ`) symmetric, the translog
GDP function is homogeneous of degree one in prices, `ln G(x + t·1, v) = ln G(x, v) + t` for all
`x, v, t`, if and only if the restrictions (3.16) hold. -/
theorem problem_3_2_a (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) :
    (∀ x v t, translogLnG T (x + t • fun _ => 1) v = translogLnG T x v + t) ↔
      translogPriceRestrictions T := by
  have hline : ∀ x v t, translogLnG T (x + t • fun _ => 1) v = translogLnG T x v +
      t * ∑ i, translogOutputShare T x v i + t ^ 2 / 2 * ∑ i, ∑ j, T.γ i j := by
    intro x v t
    have h := translogLnG_line T hγ hδ x (fun _ => 1) v 0 t
    simp only [smul_zero, add_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, one_mul,
      translogQuad, mul_zero, mul_one] at h
    rw [h]
  constructor
  · intro hH
    have hS : ∀ x v, ∑ i, translogOutputShare T x v i = 1 := by
      intro x v
      have h1 := hH x v 1
      have h2 := hH x v (-1)
      rw [hline] at h1 h2
      linarith
    have h0 := hS 0 0
    rw [translogOutputShare_sum_eq] at h0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    refine ⟨h0, fun j => ?_, fun k => ?_⟩
    · have hj := hS (Pi.single j 1) 0
      rw [translogOutputShare_sum_eq] at hj
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h0] at hj
      simpa [Pi.single_apply] using hj
    · have hk := hS 0 (Pi.single k 1)
      rw [translogOutputShare_sum_eq] at hk
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h0] at hk
      simpa [Pi.single_apply] using hk
  · intro hR x v t
    have hc : ∑ i, ∑ j, T.γ i j = ∑ j, ∑ i, T.γ i j := Finset.sum_comm
    rw [hline, translogOutputShare_sum T hR, hc]
    simp [hR.2.1]

/-- Feenstra, Problem 3.2(b), p. 98: with `γ`, `δ` symmetric, the translog GDP function is
homogeneous of degree one in endowments iff the restrictions (3.17) hold (log form). -/
theorem problem_3_2_b (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) :
    (∀ x v t, translogLnG T x (v + t • fun _ => 1) = translogLnG T x v + t) ↔
      translogEndowmentRestrictions T := by
  have h := problem_3_2_a (translogSwap T) hδ hγ
  simp only [translogLnG_swap] at h
  exact ⟨fun hH => h.1 fun v x t => hH x v t, fun hR x v t => h.2 hR v x t⟩

/-- Feenstra, (3.16), p. 76: the restrictions (3.16) and symmetry make the translog GDP function
homogeneous of degree one in prices: `G(λ p, V) = λ G(p, V)` for `λ > 0`, `p ≫ 0`. -/
theorem equation_3_16 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (hR : translogPriceRestrictions T) (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) (V : Fin M → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    translogGDP T (lam • p) V = lam * translogGDP T p V := by
  have hH := (problem_3_2_a T hγ hδ).2 hR (fun i => log (p i)) (fun k => log (V k)) (log lam)
  have hx : (fun i => log ((lam • p) i)) = (fun i => log (p i)) + log lam • fun _ => 1 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_one]
    rw [log_mul hlam.ne' (hp i).ne']
    ring
  unfold translogGDP
  rw [hx, hH, exp_add, exp_log hlam]
  ring

/-- Feenstra, (3.17), p. 76: the restrictions (3.17) and symmetry make the translog GDP function
homogeneous of degree one in endowments: `G(p, λ V) = λ G(p, V)` for `λ > 0`, `V ≫ 0`. -/
theorem equation_3_17 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (hR : translogEndowmentRestrictions T) (p : Fin N → ℝ)
    (V : Fin M → ℝ) (hV : ∀ k, 0 < V k) (lam : ℝ) (hlam : 0 < lam) :
    translogGDP T p (lam • V) = lam * translogGDP T p V := by
  have h := equation_3_16 (translogSwap T) hδ hγ hR V hV p lam hlam
  unfold translogGDP at h ⊢
  simp only [translogLnG_swap] at h
  exact h

/-- The derivative of `ln(S e^L / e^U)` is `S'/S + L' − U'`. -/
lemma translog_hasDerivAt_logLevel {S L U : ℝ → ℝ} {S' L' U' a : ℝ} (hS : HasDerivAt S S' a)
    (hL : HasDerivAt L L' a) (hU : HasDerivAt U U' a) (h0 : S a ≠ 0) :
    HasDerivAt (fun t => log (S t * exp (L t) / exp (U t))) (S' / S a + L' - U') a := by
  have h := ((hS.mul hL.exp).div hU.exp (exp_ne_zero _)).log
    (div_ne_zero (mul_ne_zero h0 (exp_ne_zero _)) (exp_ne_zero _))
  convert h using 1
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp

/-- The output share along a line has derivative `Σⱼ γ_ij dⱼ + Σ_k φ_ik e_k`. -/
lemma translogOutputShare_hasDerivAt_line (T : TranslogParams N M) (x d : Fin N → ℝ)
    (v e : Fin M → ℝ) (a : ℝ) (i : Fin N) :
    HasDerivAt (fun s => translogOutputShare T (x + (s - a) • d) (v + (s - a) • e) i)
      (∑ j, T.γ i j * d j + ∑ k, T.φ i k * e k) a := by
  have h := translog_hasDerivAt_quadratic (translogOutputShare T x v i)
    (∑ j, T.γ i j * d j + ∑ k, T.φ i k * e k) 0 a
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext s
  rw [translogOutputShare_line]

lemma translog_sum_mul_single (i : Fin N) (f : Fin N → ℝ) :
    ∑ j, f j * (Pi.single i (1 : ℝ) : Fin N → ℝ) j = f i := by
  simp [Pi.single_apply]

/-- Feenstra, Rybczynski elasticity (3.20), p. 77: `∂ ln yᵢ / ∂ ln V_k = φ_ik / sᵢ + s_k`, where
`yᵢ = sᵢ G / pᵢ` (γ, δ symmetric, `sᵢ ≠ 0`). -/
theorem equation_3_20 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) (k : Fin M)
    (hs : translogOutputShare T x v i ≠ 0) :
    HasDerivAt (fun t => log (translogOutput T x (Function.update v k t) i))
      (T.φ i k / translogOutputShare T x v i + translogFactorShare T x v k) (v k) := by
  have hS : HasDerivAt (fun t => translogOutputShare T x (Function.update v k t) i)
      (T.φ i k) (v k) := by
    have h := translogOutputShare_hasDerivAt_line T x 0 v (Pi.single k 1) (v k) i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, smul_zero, add_zero,
      translog_sum_mul_single] at h
    convert h using 1
    funext t
    rw [translog_update_eq]
  have h := translog_hasDerivAt_logLevel hS (equation_3_19 T hγ hδ x v k)
    (hasDerivAt_const (v k) (x i)) (by simpa using hs)
  simp only [Function.update_eq_self, sub_zero] at h
  exact h

/-- Feenstra, p. 77 (the price analogue of (3.20)): the translog supply elasticity
`∂ ln yᵢ / ∂ ln pⱼ = γ_ij / sᵢ + sⱼ − [i = j]` (γ, δ symmetric, `sᵢ ≠ 0`). -/
theorem translog_supply_elasticity (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i j : Fin N)
    (hs : translogOutputShare T x v i ≠ 0) :
    HasDerivAt (fun t => log (translogOutput T (Function.update x j t) v i))
      (T.γ i j / translogOutputShare T x v i + translogOutputShare T x v j -
        (Pi.single j (1 : ℝ) : Fin N → ℝ) i) (x j) := by
  have hS : HasDerivAt (fun t => translogOutputShare T (Function.update x j t) v i)
      (T.γ i j) (x j) := by
    have h := translogOutputShare_hasDerivAt_line T x (Pi.single j 1) v 0 (x j) i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, smul_zero,
      translog_sum_mul_single] at h
    convert h using 1
    funext t
    rw [translog_update_eq]
  have hU : HasDerivAt (fun t => Function.update x j t i)
      ((Pi.single j (1 : ℝ) : Fin N → ℝ) i) (x j) := by
    have h := translog_hasDerivAt_quadratic (x i) ((Pi.single j (1 : ℝ) : Fin N → ℝ) i) 0 (x j)
    simp only [mul_zero, add_zero] at h
    convert h using 1
    funext t
    rw [translog_update_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := translog_hasDerivAt_logLevel hS (equation_3_18 T hγ hδ x v j) hU (by simpa using hs)
  simp only [Function.update_eq_self] at h
  exact h

/-- Feenstra, Stolper–Samuelson elasticity (3.21), p. 78: `∂ ln w_k / ∂ ln pᵢ = φ_ik / s_k + sᵢ`,
where `w_k = s_k G / V_k` (γ, δ symmetric, `s_k ≠ 0`). -/
theorem equation_3_21 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) (k : Fin M)
    (hs : translogFactorShare T x v k ≠ 0) :
    HasDerivAt (fun t => log (translogFactorPrice T (Function.update x i t) v k))
      (T.φ i k / translogFactorShare T x v k + translogOutputShare T x v i) (x i) := by
  simp only [translogFactorPrice_eq_swap]
  exact equation_3_20 (translogSwap T) hδ hγ v x k i hs

/-- Feenstra, (3.22), p. 78, case `k = ℓ`: `∂ ln w_k / ∂ ln V_k = δ_kk / s_k + s_k − 1`. -/
theorem equation_3_22 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (k : Fin M)
    (hs : translogFactorShare T x v k ≠ 0) :
    HasDerivAt (fun t => log (translogFactorPrice T x (Function.update v k t) k))
      (T.δ k k / translogFactorShare T x v k + translogFactorShare T x v k - 1) (v k) := by
  simp only [translogFactorPrice_eq_swap]
  have h := translog_supply_elasticity (translogSwap T) hδ hγ v x k k hs
  simp only [Pi.single_eq_same] at h
  exact h

/-- Feenstra, (3.22), p. 78, case `k ≠ ℓ`: `∂ ln w_k / ∂ ln V_ℓ = δ_kℓ / s_k + s_ℓ`. -/
theorem equation_3_22_ne (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (x : Fin N → ℝ) (v : Fin M → ℝ) (k l : Fin M) (hkl : k ≠ l)
    (hs : translogFactorShare T x v k ≠ 0) :
    HasDerivAt (fun t => log (translogFactorPrice T x (Function.update v l t) k))
      (T.δ k l / translogFactorShare T x v k + translogFactorShare T x v l) (v l) := by
  simp only [translogFactorPrice_eq_swap]
  have h := translog_supply_elasticity (translogSwap T) hδ hγ v x k l hs
  simp only [Pi.single_eq_of_ne hkl, sub_zero] at h
  exact h

/-- Feenstra, p. 78: the elasticities (3.22) vanish ("factor price insensitivity" holds locally)
iff `δ_kk = s_k (1 − s_k)` and `δ_kℓ = −s_k s_ℓ` (`k ≠ ℓ`), for `s_k ≠ 0`. -/
theorem translog_fpi_local_iff (T : TranslogParams N M) (x : Fin N → ℝ) (v : Fin M → ℝ)
    (k l : Fin M) (hs : translogFactorShare T x v k ≠ 0) :
    (T.δ k k / translogFactorShare T x v k + translogFactorShare T x v k - 1 = 0 ↔
      T.δ k k = translogFactorShare T x v k * (1 - translogFactorShare T x v k)) ∧
    (T.δ k l / translogFactorShare T x v k + translogFactorShare T x v l = 0 ↔
      T.δ k l = -(translogFactorShare T x v k * translogFactorShare T x v l)) := by
  constructor
  · constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]
      field_simp
      ring

/-- Feenstra, p. 78: factor price insensitivity "cannot be imposed globally" on the translog GDP
function. With `M ≥ 2` factors and (3.17), the own elasticities (3.22) `δ_kk / s_k + s_k − 1`
cannot vanish at every endowment vector (with all factor shares nonzero) at given prices. -/
theorem translog_fpi_not_global (T : TranslogParams N M) (hM : 2 ≤ M)
    (hR : translogEndowmentRestrictions T) (x : Fin N → ℝ)
    (hzero : ∀ v k, translogFactorShare T x v k ≠ 0 ∧
      T.δ k k / translogFactorShare T x v k + translogFactorShare T x v k - 1 = 0) :
    False := by
  have hone : ∀ k, translogFactorShare T x 0 k = 1 := by
    intro k
    have hq : ∀ t : ℝ, T.δ k k = (translogFactorShare T x 0 k + t * T.δ k k) *
        (1 - (translogFactorShare T x 0 k + t * T.δ k k)) := by
      intro t
      have hline : translogFactorShare T x (0 + t • Pi.single k 1) k =
          translogFactorShare T x 0 k + t * T.δ k k := by
        rw [translogFactorShare_eq_swap, translogFactorShare_eq_swap]
        have h := translogOutputShare_line (translogSwap T) 0 (Pi.single k 1) x 0 t k
        simp only [smul_zero, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          translog_sum_mul_single] at h
        exact h
      obtain ⟨hne, hz⟩ := hzero (0 + t • Pi.single k 1) k
      rw [hline] at hne hz
      have e : T.δ k k / (translogFactorShare T x 0 k + t * T.δ k k) =
          1 - (translogFactorShare T x 0 k + t * T.δ k k) := by linarith
      rw [div_eq_iff hne] at e
      linear_combination e
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq (-1)
    have hd : T.δ k k = 0 := by nlinarith
    rw [hd] at h0
    have hne := (hzero 0 k).1
    have : translogFactorShare T x 0 k * (1 - translogFactorShare T x 0 k) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  have hsum := translogFactorShare_sum T hR x 0
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- Feenstra, (3.24), p. 81: the GDP function of an economy with production functions `fᵢ` and
endowments `V`, `max {Σᵢ pᵢ fᵢ(vᵢ) : vᵢ ≥ 0, Σᵢ vᵢ ≤ V}` (as a supremum). -/
noncomputable def translogTechGDP (f : Fin N → (Fin M → ℝ) → ℝ) (p : Fin N → ℝ)
    (V : Fin M → ℝ) : ℝ :=
  sSup {g | ∃ v : Fin N → Fin M → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ V ∧
    g = ∑ i, p i * f i (v i)}

/-- Feenstra, (3.24), p. 81: with Hicks-neutral productivity differences `yᵢ = Aᵢ fᵢ(vᵢ)`, the GDP
function depends on prices only through the products `Aᵢ pᵢ`:
`G_A(p, V) = G(A₁p₁, …, A_Np_N, V)`. -/
theorem equation_3_24 (f : Fin N → (Fin M → ℝ) → ℝ) (A p : Fin N → ℝ) (V : Fin M → ℝ) :
    translogTechGDP (fun i z => A i * f i z) p V = translogTechGDP f (fun i => A i * p i) V := by
  unfold translogTechGDP
  congr 1
  ext g
  constructor
  · rintro ⟨v, hv, hV, rfl⟩
    exact ⟨v, hv, hV, Finset.sum_congr rfl fun i _ => by ring⟩
  · rintro ⟨v, hv, hV, rfl⟩
    exact ⟨v, hv, hV, Finset.sum_congr rfl fun i _ => by ring⟩

/-- Feenstra, (3.25), p. 81: when the translog GDP function is evaluated at the
productivity-adjusted prices `Aᵢ pᵢ`, the output share of good `i`, `∂ ln G / ∂ ln pᵢ`, is
`αᵢ + Σⱼ γ_ij ln(Aⱼ pⱼ) + Σ_k φ_ik ln V_k` (γ, δ symmetric, `A, p ≫ 0`). -/
theorem equation_3_25 (T : TranslogParams N M) (hγ : T.γ.transpose = T.γ)
    (hδ : T.δ.transpose = T.δ) (A p : Fin N → ℝ) (hA : ∀ j, 0 < A j) (hp : ∀ j, 0 < p j)
    (v : Fin M → ℝ) (i : Fin N) :
    HasDerivAt (fun s => translogLnG T
        (fun j => log (A j) + Function.update (fun j => log (p j)) i s j) v)
      (T.α i + ∑ j, T.γ i j * log (A j * p j) + ∑ k, T.φ i k * v k) (log (p i)) := by
  set y : Fin N → ℝ := fun j => log (A j * p j) with hy
  have hfun : (fun s => translogLnG T
      (fun j => log (A j) + Function.update (fun j => log (p j)) i s j) v) =
      (fun s => translogLnG T (Function.update y i s) v) ∘ (fun s => log (A i) + s) := by
    funext s
    simp only [Function.comp_apply]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, hy, log_mul (hA j).ne' (hp j).ne']
  have hpt : log (A i) + log (p i) = y i := by
    simp [hy, log_mul (hA i).ne' (hp i).ne']
  have h18 := equation_3_18 T hγ hδ y v i
  rw [← hpt] at h18
  have h := h18.comp (log (p i)) ((hasDerivAt_id (log (p i))).const_add (log (A i)))
  rw [hfun]
  convert h using 1
  · rw [mul_one]
    rfl

end Feenstra.ManyGoodsFactors
