/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.MedianVoter
import FeenstraPoliticalEconomy.TruthfulContributions
import Mathlib.Analysis.Convex.Deriv

/-!
# Protection for sale (Feenstra, Chapter 9, pp. 305–310)

Grossman and Helpman's (1994) model: `N` goods `i ∈ ι` with additively separable quasi-linear
utility, specific capital in each industry owned by `H_i` people, labour paid a wage of one,
population `L`, world prices `p*`, and tariff revenue returned per head. A
`ProtectionForSaleEconomy` collects the primitives.

* (9.7′) consumer surplus `S(p)` with `∂S/∂p_j = −d_j` (`equation_9_7_prime`, Roy's identity
  `medianVoter_roy`);
* (9.8) the return to the specific factor and Hotelling's lemma `π_i′ = y_i` (`equation_9_8`),
  with the first-order condition a maximum when `f` is concave (`equation_9_8_max`);
* (9.9a,b) the welfare of owners and of workers, (9.10) total welfare (`equation_9_10`);
* (9.11) and (9.12): the objective and truthful schedules from `TruthfulContributions`; with
  `W_j ≥ B_j` the objective is (9.11′) (`equation_9_11_prime`), whose closed form is
  `grossmanHelpman_objective_closedForm`;
* (9.13a–c) the partial derivatives of the welfare levels (`equation_9_13a`, `equation_9_13b`,
  `equation_9_13c`, from `protectionForSale_owners_hasDerivAt`), and (9.14) for organised and
  unorganised industries (`equation_9_14`, `equation_9_14_unorganized`) simplified to (9.14′)
  (`equation_9_14_prime`);
* (9.15) the equilibrium tariff formula (`equation_9_15`), derived from the Bernheim–Whinston
  hypothesis (`grossmanHelpman_equation_9_15`), with a worked one-industry instance
  (`grossmanHelpman_instance`);
* the sign corollaries for `0 < λ_o < 1` (`grossmanHelpman_tariff_sign`); the free-trade claim for
  `λ_o ∈ {0, 1}` holds when every industry has owners (`grossmanHelpman_freeTrade`) and fails as
  printed otherwise (`grossmanHelpman_freeTrade_printed_false`);
* (9.16) the Goldberg–Maggi reparametrisation and its inversion (`equation_9_16`,
  `grossmanHelpman_beta_inversion`, `grossmanHelpman_beta_signs`), and the recovered values of
  `α` and `λ_o` from both reported estimates (`goldbergMaggi_recovery`,
  `gawandeBandyopadhyay_recovery`).
-/

namespace Feenstra.PoliticalEconomy

open Finset Filter Topology Set

/-- Feenstra, pp. 305–306: the primitives of the protection-for-sale economy: utilities `u i`,
per-capita demands `d i`, outputs `y i`, returns to specific factors `profit i`, owners `H i`,
population `L` and world prices `pstar i`. -/
structure ProtectionForSaleEconomy (ι : Type*) where
  u : ι → ℝ → ℝ
  d : ι → ℝ → ℝ
  y : ι → ℝ → ℝ
  profit : ι → ℝ → ℝ
  H : ι → ℝ
  L : ℝ
  pstar : ι → ℝ

variable {ι : Type*} [Fintype ι] (E : ProtectionForSaleEconomy ι)

/-- Feenstra, (9.7′), p. 305: per-capita consumer surplus `S(p) = Σ u_i(d_i(p_i)) − p·d(p)`. -/
noncomputable def protectionForSaleSurplus (p : ι → ℝ) : ℝ :=
  ∑ i, (E.u i (E.d i (p i)) - p i * E.d i (p i))

/-- Feenstra, p. 306: imports `m_i(p_i) = d_i(p_i) L − y_i(p_i)` (negative for exports). -/
noncomputable def protectionForSaleImports (i : ι) (x : ℝ) : ℝ := E.d i x * E.L - E.y i x

/-- Feenstra, p. 306: tariff revenue `T(p) = Σ (p_i − p_i*) m_i(p_i)`. -/
noncomputable def protectionForSaleRevenue (p : ι → ℝ) : ℝ :=
  ∑ i, (p i - E.pstar i) * protectionForSaleImports E i (p i)

/-- Feenstra, (9.9a), p. 306: the welfare of the owners of the specific factor in industry `i`,
`W_i = π_i(p_i) + H_i [1 + S(p)] + (H_i/L) T(p)`. -/
noncomputable def protectionForSaleOwners (i : ι) (p : ι → ℝ) : ℝ :=
  E.profit i (p i) + E.H i * (1 + protectionForSaleSurplus E p) +
    E.H i / E.L * protectionForSaleRevenue E p

/-- Feenstra, (9.9b), p. 306: the welfare of the `L − H` people owning only labour,
`W_0 = (L − H)[1 + S(p)] + [(L − H)/L] T(p)`. -/
noncomputable def protectionForSaleWorkers (p : ι → ℝ) : ℝ :=
  (E.L - ∑ i, E.H i) * (1 + protectionForSaleSurplus E p) +
    (E.L - ∑ i, E.H i) / E.L * protectionForSaleRevenue E p

/-- Feenstra, (9.10), p. 306: total welfare `W = Σ_i W_i + W_0`. -/
noncomputable def protectionForSaleWelfare (p : ι → ℝ) : ℝ :=
  ∑ i, protectionForSaleOwners E i p + protectionForSaleWorkers E p

/-- Feenstra, p. 308: `λ_o = Σ_{j ∈ J_o} H_j/L`, the share of the population owning a specific
factor in an organised industry. -/
noncomputable def grossmanHelpmanLambda (Jo : Finset ι) : ℝ := ∑ j ∈ Jo, E.H j / E.L

/-- Feenstra, p. 308: the indicator `δ_j` of an organised industry. -/
def grossmanHelpmanDelta [DecidableEq ι] (Jo : Finset ι) (j : ι) : ℝ := if j ∈ Jo then 1 else 0

/-- Feenstra, (9.11′), p. 307: the government objective after substituting truthful schedules,
`Σ_{J_o} [(1 + α) W_j − B_j] + Σ_{j ∉ J_o} α W_j + α W_0`. -/
noncomputable def grossmanHelpmanObjectivePrime [DecidableEq ι]
    (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j ∈ Jo, ((1 + α) * protectionForSaleOwners E j p - B j) +
    ∑ j ∈ Joᶜ, α * protectionForSaleOwners E j p + α * protectionForSaleWorkers E p

/-- Feenstra, (9.10), p. 306: total welfare is `W = Σ π_i(p_i) + L[1 + S(p)] + T(p)`. -/
theorem equation_9_10 (hL : E.L ≠ 0) (p : ι → ℝ) :
    protectionForSaleWelfare E p = ∑ i, E.profit i (p i) +
      E.L * (1 + protectionForSaleSurplus E p) + protectionForSaleRevenue E p := by
  simp only [protectionForSaleWelfare, protectionForSaleOwners, protectionForSaleWorkers,
    sum_add_distrib, ← sum_mul, ← sum_div]
  field_simp
  ring

/-- Feenstra, (9.11′), p. 307: where every organised lobby has `W_j(p) ≥ B_j`, the objective (9.11)
with truthful schedules (9.12) equals (9.11′). -/
theorem equation_9_11_prime [DecidableEq ι] (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) {p : ι → ℝ}
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p) :
    grossmanHelpmanObjective Jo (protectionForSaleWelfare E) α
        (grossmanHelpmanTruthful (protectionForSaleOwners E) B) p =
      grossmanHelpmanObjectivePrime E Jo α B p := by
  rw [grossmanHelpman_objective_truthful_eq Jo _ _ α B hB]
  simp only [grossmanHelpmanObjectivePrime, protectionForSaleWelfare]
  rw [← sum_add_sum_compl Jo, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

/-- The sum form of (9.11′): `Σ_{J_o} (W_j − B_j) + α W = (9.11′)`. -/
theorem grossmanHelpman_objectivePrime_eq [DecidableEq ι]
    (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) (p : ι → ℝ) :
    ∑ j ∈ Jo, (protectionForSaleOwners E j p - B j) + α * protectionForSaleWelfare E p =
      grossmanHelpmanObjectivePrime E Jo α B p := by
  simp only [grossmanHelpmanObjectivePrime, protectionForSaleWelfare]
  rw [← sum_add_sum_compl Jo, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

/-- Closed form of (9.11′): with `H_o = Σ_{J_o} H_j`, it is
`(1 + α) Σ_{J_o} π_j + α Σ_{j ∉ J_o} π_j + (H_o + αL)[1 + S] + ((H_o + αL)/L) T − Σ_{J_o} B_j`. -/
theorem grossmanHelpman_objective_closedForm [DecidableEq ι] (Jo : Finset ι) (α : ℝ) (B : ι → ℝ)
    (p : ι → ℝ) :
    grossmanHelpmanObjectivePrime E Jo α B p =
      (1 + α) * ∑ j ∈ Jo, E.profit j (p j) + α * ∑ j ∈ Joᶜ, E.profit j (p j) +
        (∑ j ∈ Jo, E.H j + α * E.L) * (1 + protectionForSaleSurplus E p) +
        (∑ j ∈ Jo, E.H j + α * E.L) / E.L * protectionForSaleRevenue E p - ∑ j ∈ Jo, B j := by
  have hsplit := sum_add_sum_compl Jo E.H
  simp only [grossmanHelpmanObjectivePrime, protectionForSaleOwners, protectionForSaleWorkers,
    mul_add, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_div]
  rw [← hsplit]
  ring

omit [Fintype ι] in
/-- A sum over `s` of `g_i` evaluated at `p` with coordinate `j` moved to `x` has derivative `g′`
in `x` if `j ∈ s` (and `0` otherwise) when `g_j` has derivative `g′` at `p_j`. -/
theorem protectionForSale_hasDerivAt_sum_update [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ → ℝ) (p : ι → ℝ)
    (j : ι) {g' : ℝ} (hg : HasDerivAt (g j) g' (p j)) :
    HasDerivAt (fun x => ∑ i ∈ s, g i (Function.update p j x i)) (if j ∈ s then g' else 0)
      (p j) := by
  split_ifs with hj
  · have e : (fun x => ∑ i ∈ s, g i (Function.update p j x i)) =
        fun x => g j x + ∑ i ∈ s.erase j, g i (p i) := by
      funext x
      rw [← add_sum_erase s _ hj, Function.update_self]
      congr 1
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [e]
    exact hg.add_const _
  · have e : (fun x => ∑ i ∈ s, g i (Function.update p j x i)) = fun _ => ∑ i ∈ s, g i (p i) := by
      funext x
      exact sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    rw [e]
    exact hasDerivAt_const _ _

/-- Feenstra, (9.7′), p. 305: by Roy's identity, `∂S/∂p_j = −d_j(p_j)`, when demand satisfies
`u_j′(d_j(p_j)) = p_j`. -/
theorem equation_9_7_prime [DecidableEq ι]
    (p : ι → ℝ) (j : ι) {d' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) :
    HasDerivAt (fun x => protectionForSaleSurplus E (Function.update p j x)) (-E.d j (p j))
      (p j) := by
  have h := protectionForSale_hasDerivAt_sum_update univ
    (fun i x => E.u i (E.d i x) - x * E.d i x) p j (medianVoter_roy hd hu)
  simpa [protectionForSaleSurplus] using h

/-- Feenstra, p. 306: `∂T/∂p_j = m_j + (p_j − p_j*) m_j′`, with `m_j′ = d_j′ L − y_j′`. -/
theorem protectionForSale_revenue_hasDerivAt [DecidableEq ι] (p : ι → ℝ) (j : ι) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p j)) (hy : HasDerivAt (E.y j) y' (p j)) :
    HasDerivAt (fun x => protectionForSaleRevenue E (Function.update p j x))
      (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')) (p j) := by
  have hm : HasDerivAt (protectionForSaleImports E j) (d' * E.L - y') (p j) :=
    (hd.mul_const E.L).sub hy
  have hg : HasDerivAt (fun x => (x - E.pstar j) * protectionForSaleImports E j x)
      (1 * protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')) (p j) :=
    ((hasDerivAt_id' (p j)).sub_const (E.pstar j)).fun_mul hm
  have h := protectionForSale_hasDerivAt_sum_update univ
    (fun i x => (x - E.pstar i) * protectionForSaleImports E i x) p j hg
  simpa [protectionForSaleRevenue] using h

/-- Feenstra, (9.13), p. 307: the derivative of the welfare (9.9a) of the owners in industry `i`
with respect to `p_j`: `[i = j] y_j − H_i d_j + (H_i/L)[m_j + (p_j − p_j*) m_j′]`, using
Hotelling's lemma `π_j′ = y_j`. -/
theorem protectionForSale_owners_hasDerivAt [DecidableEq ι] (p : ι → ℝ) (i j : ι) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p j)) (hu : HasDerivAt (E.u j) (p j) (E.d j (p j)))
    (hy : HasDerivAt (E.y j) y' (p j)) (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => protectionForSaleOwners E i (Function.update p j x))
      ((if i = j then E.y j (p j) else 0) - E.H i * E.d j (p j) +
        E.H i / E.L * (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')))
      (p j) := by
  have hS := equation_9_7_prime E p j hd hu
  have hT := protectionForSale_revenue_hasDerivAt E p j hd hy
  have hP : HasDerivAt (fun x => E.profit i (Function.update p j x i))
      (if i = j then E.y j (p j) else 0) (p j) := by
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, ↓reduceIte]
      exact hπ
    · simp only [hij, ↓reduceIte, Function.update_of_ne hij]
      exact hasDerivAt_const _ _
  have h := (hP.fun_add ((hS.const_add 1).const_mul (E.H i))).fun_add
    (hT.const_mul (E.H i / E.L))
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.13a), p. 307: `∂W_j/∂p_j = y_j − H_j d_j + (H_j/L)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_13a [DecidableEq ι]
    (p : ι → ℝ) (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => protectionForSaleOwners E j (Function.update p j x))
      (E.y j (p j) - E.H j * E.d j (p j) +
        E.H j / E.L * (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')))
      (p j) := by
  simpa using protectionForSale_owners_hasDerivAt E p j j hd hu hy hπ

/-- Feenstra, (9.13b), p. 307: for an industry `i ≠ j` (organised or not),
`∂W_i/∂p_j = −H_i d_j + (H_i/L)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_13b [DecidableEq ι] (p : ι → ℝ) {i j : ι} (hij : i ≠ j) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p j)) (hu : HasDerivAt (E.u j) (p j) (E.d j (p j)))
    (hy : HasDerivAt (E.y j) y' (p j)) (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => protectionForSaleOwners E i (Function.update p j x))
      (-E.H i * E.d j (p j) +
        E.H i / E.L * (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y')))
      (p j) := by
  have h := protectionForSale_owners_hasDerivAt E p i j hd hu hy hπ
  simp only [hij, ↓reduceIte] at h
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.13c), p. 308: `∂W_0/∂p_j = −(L − H) d_j + ((L − H)/L)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_13c [DecidableEq ι]
    (p : ι → ℝ) (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j)) :
    HasDerivAt (fun x => protectionForSaleWorkers E (Function.update p j x))
      (-(E.L - ∑ i, E.H i) * E.d j (p j) + (E.L - ∑ i, E.H i) / E.L *
        (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have hS := equation_9_7_prime E p j hd hu
  have hT := protectionForSale_revenue_hasDerivAt E p j hd hy
  have h := ((hS.const_add 1).const_mul (E.L - ∑ i, E.H i)).fun_add
    (hT.const_mul ((E.L - ∑ i, E.H i) / E.L))
  exact h.congr_deriv (by ring)

/-- The derivative of the closed form of (9.11′) with respect to `p_j`. -/
theorem grossmanHelpman_objectivePrime_hasDerivAt [DecidableEq ι]
    (Jo : Finset ι) (α : ℝ) (B : ι → ℝ)
    (p : ι → ℝ) (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      ((1 + α) * (if j ∈ Jo then E.y j (p j) else 0) +
        α * (if j ∈ Joᶜ then E.y j (p j) else 0) +
        (∑ i ∈ Jo, E.H i + α * E.L) * -E.d j (p j) +
        (∑ i ∈ Jo, E.H i + α * E.L) / E.L *
          (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have hS := equation_9_7_prime E p j hd hu
  have hT := protectionForSale_revenue_hasDerivAt E p j hd hy
  have hPo := protectionForSale_hasDerivAt_sum_update Jo E.profit p j hπ
  have hPu := protectionForSale_hasDerivAt_sum_update Joᶜ E.profit p j hπ
  have h := (((((hPo.const_mul (1 + α)).fun_add (hPu.const_mul α)).fun_add
    ((hS.const_add 1).const_mul (∑ i ∈ Jo, E.H i + α * E.L))).fun_add
    (hT.const_mul ((∑ i ∈ Jo, E.H i + α * E.L) / E.L))).sub_const (∑ i ∈ Jo, B i))
  have e : (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x)) =
      fun x => (1 + α) * ∑ i ∈ Jo, E.profit i (Function.update p j x i) +
        α * ∑ i ∈ Joᶜ, E.profit i (Function.update p j x i) +
        (∑ i ∈ Jo, E.H i + α * E.L) * (1 + protectionForSaleSurplus E (Function.update p j x)) +
        (∑ i ∈ Jo, E.H i + α * E.L) / E.L * protectionForSaleRevenue E (Function.update p j x) -
        ∑ i ∈ Jo, B i :=
    funext fun x => grossmanHelpman_objective_closedForm E Jo α B _
  rw [e]
  exact h.congr_deriv (by ring)

/-- Feenstra, (9.14), p. 308, for an organised industry `j ∈ J_o`:
`∂G/∂p_j = (1 + α) y_j − (Σ_{J_o} H_i) d_j − α L d_j + (λ_o + α)[m_j + (p_j − p_j*) m_j′]`. -/
theorem equation_9_14 [DecidableEq ι]
    (hL : E.L ≠ 0) {Jo : Finset ι} (α : ℝ) (B : ι → ℝ) (p : ι → ℝ) {j : ι}
    (hj : j ∈ Jo) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      ((1 + α) * E.y j (p j) - (∑ i ∈ Jo, E.H i) * E.d j (p j) - α * E.L * E.d j (p j) +
        (grossmanHelpmanLambda E Jo + α) *
          (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have h := grossmanHelpman_objectivePrime_hasDerivAt E Jo α B p j hd hu hy hπ
  have hjc : j ∉ Joᶜ := by simpa using hj
  simp only [hj, hjc, ↓reduceIte] at h
  convert h using 1
  simp only [grossmanHelpmanLambda, ← sum_div]
  field_simp
  ring

/-- Feenstra, p. 308, (9.14) for an unorganised industry `j ∉ J_o`: the term `(1 + α) y_j` is
replaced by `α y_j`. -/
theorem equation_9_14_unorganized [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} (α : ℝ) (B : ι → ℝ)
    (p : ι → ℝ) {j : ι} (hj : j ∉ Jo) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      (α * E.y j (p j) - (∑ i ∈ Jo, E.H i) * E.d j (p j) - α * E.L * E.d j (p j) +
        (grossmanHelpmanLambda E Jo + α) *
          (protectionForSaleImports E j (p j) + (p j - E.pstar j) * (d' * E.L - y'))) (p j) := by
  have h := grossmanHelpman_objectivePrime_hasDerivAt E Jo α B p j hd hu hy hπ
  have hjc : j ∈ Joᶜ := by simpa using hj
  simp only [hj, hjc, ↓reduceIte] at h
  convert h using 1
  simp only [grossmanHelpmanLambda, ← sum_div]
  field_simp
  ring

/-- Feenstra, (9.14′), p. 308: using `m_j = d_j L − y_j`,
`dG/dp_j = y_j (δ_j − λ_o) + (α + λ_o)(p_j − p_j*) m_j′`: `y_j (1 − λ_o)` for organised and
`−y_j λ_o` for unorganised industries. -/
theorem equation_9_14_prime [DecidableEq ι]
    (hL : E.L ≠ 0) (Jo : Finset ι) (α : ℝ) (B : ι → ℝ) (p : ι → ℝ)
    (j : ι) {d' y' : ℝ} (hd : HasDerivAt (E.d j) d' (p j))
    (hu : HasDerivAt (E.u j) (p j) (E.d j (p j))) (hy : HasDerivAt (E.y j) y' (p j))
    (hπ : HasDerivAt (E.profit j) (E.y j (p j)) (p j)) :
    HasDerivAt (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p j x))
      (E.y j (p j) * (grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) +
        (α + grossmanHelpmanLambda E Jo) * (p j - E.pstar j) * (d' * E.L - y')) (p j) := by
  have hlam : (∑ i ∈ Jo, E.H i) = grossmanHelpmanLambda E Jo * E.L := by
    simp only [grossmanHelpmanLambda, ← sum_div]
    field_simp
  by_cases hj : j ∈ Jo
  · have h := equation_9_14 E hL α B p hj hd hu hy hπ
    convert h using 1
    simp only [grossmanHelpmanDelta, hj, ↓reduceIte, protectionForSaleImports, hlam]
    ring
  · have h := equation_9_14_unorganized E hL α B p hj hd hu hy hπ
    convert h using 1
    simp only [grossmanHelpmanDelta, hj, ↓reduceIte, protectionForSaleImports, hlam]
    ring

/-- Feenstra, (9.15), p. 308: setting (9.14′) to zero, the equilibrium trade policy is
`t_j/p_j = −((δ_j − λ_o)/(α + λ_o)) (y_j/m_j) (m_j′ p_j/m_j)⁻¹`. -/
theorem equation_9_15 {y m m' p t δ lam α : ℝ} (hα : α + lam ≠ 0) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hp : p ≠ 0) :
    y * (δ - lam) + (α + lam) * t * m' = 0 ↔
      t / p = -((δ - lam) / (α + lam)) * (y / m) * (m' * p / m)⁻¹ := by
  rw [inv_div]
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    field_simp at h
    linear_combination h

/-- The tariff solving (9.14′) = 0: `t_j = −(δ_j − λ_o) y_j/((α + λ_o) m_j′)`. -/
theorem grossmanHelpman_tariff_eq {y m' t δ lam α : ℝ} (hα : α + lam ≠ 0) (hm' : m' ≠ 0) :
    y * (δ - lam) + (α + lam) * t * m' = 0 ↔ t = -(δ - lam) * y / ((α + lam) * m') := by
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

/-- Feenstra, pp. 308–309: for `0 < λ_o < 1`, `α + λ_o > 0`, output `y_j > 0` and `m_j′ < 0`, the
trade policy solving (9.14′) = 0 is positive (import tariff or export subsidy) in an organised
industry and negative (import subsidy or export tax) in an unorganised one. -/
theorem grossmanHelpman_tariff_sign {y m' lam α : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hα : 0 < α + lam) (hy : 0 < y) (hm' : m' < 0) :
    0 < -(1 - lam) * y / ((α + lam) * m') ∧ -(0 - lam) * y / ((α + lam) * m') < 0 := by
  have hden : (α + lam) * m' < 0 := mul_neg_of_pos_of_neg hα hm'
  constructor
  · exact div_pos_of_neg_of_neg (by nlinarith) hden
  · exact div_neg_of_pos_of_neg (by nlinarith) hden

/-- Feenstra, p. 309, corrected: if every industry has owners (`H_i > 0`), `Σ H_i ≤ L` and
`λ_o ∈ {0, 1}`, then `δ_j = λ_o` in every industry (no industry or every industry is organised),
so the policy solving (9.14′) = 0 is free trade, `t_j = 0`. -/
theorem grossmanHelpman_freeTrade [DecidableEq ι]
    {Jo : Finset ι} (hL : 0 < E.L) (hH : ∀ i, 0 < E.H i)
    (hHL : ∑ i, E.H i ≤ E.L)
    (hlam : grossmanHelpmanLambda E Jo = 0 ∨ grossmanHelpmanLambda E Jo = 1) (j : ι) {α : ℝ} :
    grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo = 0 ∧
      ∀ y m', -(grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) * y /
        ((α + grossmanHelpmanLambda E Jo) * m') = 0 := by
  have hdelta : grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo = 0 := by
    have hlamL : grossmanHelpmanLambda E Jo * E.L = ∑ i ∈ Jo, E.H i := by
      simp only [grossmanHelpmanLambda, ← sum_div]
      field_simp
    rcases hlam with h0 | h1
    · have hsum : ∑ i ∈ Jo, E.H i = 0 := by rw [← hlamL, h0, zero_mul]
      have hJo : Jo = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
        have := sum_pos (fun i _ => hH i) ⟨i, hi⟩
        linarith
      rw [h0]
      simp [grossmanHelpmanDelta, hJo]
    · have hsum : ∑ i ∈ Jo, E.H i = E.L := by rw [← hlamL, h1, one_mul]
      have hc : Joᶜ = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
        have hpos := sum_pos (fun i _ => hH i) ⟨i, hi⟩
        have := sum_add_sum_compl Jo E.H
        linarith
      have hj : j ∈ Jo := by
        by_contra hj
        have : j ∈ Joᶜ := by simpa using hj
        rw [hc] at this
        simp at this
      rw [h1]
      simp [grossmanHelpmanDelta, hj]
  exact ⟨hdelta, fun y m' => by rw [hdelta]; simp⟩

/-- Feenstra, p. 309: the free-trade claim for `λ_o = 1` is false as printed (without owners in
every industry): with two industries, all `L = 1` people owning capital in the organised industry
`0` (`H = (1, 0)`, so `λ_o = 1`), the unorganised industry `1` with `y_1 = 1`, `m_1′ = −1` and
`α = 1` gets the import subsidy `t_1 = −1/2 ≠ 0` from (9.14′) = 0. -/
theorem grossmanHelpman_freeTrade_printed_false :
    ¬ ∀ (H : Fin 2 → ℝ) (L : ℝ) (Jo : Finset (Fin 2)) (y m' α : ℝ), 0 < L → (∀ i, 0 ≤ H i) →
      ∑ i, H i ≤ L → 0 < α → m' < 0 → ∑ i ∈ Jo, H i / L = 1 →
        ∀ j, -((if j ∈ Jo then 1 else 0) - ∑ i ∈ Jo, H i / L) * y /
          ((α + ∑ i ∈ Jo, H i / L) * m') = 0 := by
  intro h
  have := h ![1, 0] 1 {0} 1 (-1) 1 one_pos (fun i => by fin_cases i <;> norm_num) (by simp)
    one_pos (by norm_num) (by simp) 1
  norm_num at this

/-- Feenstra, (9.16), p. 309: multiplying (9.15) by the (positive) import elasticity
`e_j = −m_j′ p_j/m_j` gives `e_j t_j/p_j = β₁ (y_j/m_j) + β₂ δ_j (y_j/m_j)` with
`β₁ = −λ_o/(α + λ_o)` and `β₂ = 1/(α + λ_o)` (Goldberg–Maggi's equation, with `β₀ = 0` and no
error term). -/
theorem equation_9_16 {y m m' p t δ lam α : ℝ} (hα : α + lam ≠ 0) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hp : p ≠ 0) (h : t / p = -((δ - lam) / (α + lam)) * (y / m) * (m' * p / m)⁻¹) :
    -(m' * p / m) * (t / p) = -lam / (α + lam) * (y / m) + 1 / (α + lam) * δ * (y / m) := by
  rw [h, inv_div]
  field_simp
  ring

/-- Feenstra, pp. 309–310: inverting the Goldberg–Maggi coefficients: from `β₁ = −λ_o/(α + λ_o)`
and `β₂ = 1/(α + λ_o)` one recovers `λ_o = −β₁/β₂` and `α = 1/β₂ + β₁/β₂`. -/
theorem grossmanHelpman_beta_inversion {lam α : ℝ} (hα : α + lam ≠ 0) :
    lam = -(-lam / (α + lam)) / (1 / (α + lam)) ∧
      α = 1 / (1 / (α + lam)) + (-lam / (α + lam)) / (1 / (α + lam)) := by
  constructor
  · field_simp
  · field_simp
    ring

/-- Feenstra, p. 309: for `0 < λ_o < 1` and `α + λ_o > 0`, `β₁ < 0 < β₂` and
`β₁ + β₂ = (1 − λ_o)/(α + λ_o) > 0`. -/
theorem grossmanHelpman_beta_signs {lam α : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hα : 0 < α + lam) :
    -lam / (α + lam) < 0 ∧ 0 < 1 / (α + lam) ∧
      -lam / (α + lam) + 1 / (α + lam) = (1 - lam) / (α + lam) ∧
      0 < -lam / (α + lam) + 1 / (α + lam) := by
  refine ⟨div_neg_of_neg_of_pos (by linarith) hα, by positivity, by ring, ?_⟩
  rw [← add_div]
  exact div_pos (by linarith) hα

/-- Feenstra, p. 310: Goldberg and Maggi's estimates `β₁ = −0.0093`, `β₂ = 0.0106` give
`λ_o = −β₁/β₂ ≈ 0.877` and `α = 1/β₂ + β₁/β₂ ≈ 93.5`, as the book's `α ≈ 93`, `λ_o ≈ 0.88`. -/
theorem goldbergMaggi_recovery :
    (0.87 : ℝ) < -(-0.0093) / 0.0106 ∧ -(-0.0093) / 0.0106 < (0.88 : ℝ) ∧
      (93 : ℝ) < 1 / 0.0106 + (-0.0093) / 0.0106 ∧ 1 / 0.0106 + (-0.0093) / 0.0106 < (94 : ℝ) := by
  norm_num

/-- Feenstra, p. 310: Gawande and Bandyopadhyay's estimates `β₁ = −0.000309`, `β₂ = 0.000315`
give `λ_o ≈ 0.981` and `α ≈ 3173.6`; the book's `λ_o ≈ 0.98` agrees, while its `α = 3,175` is a
rounding slip (the value lies strictly between 3173 and 3174). -/
theorem gawandeBandyopadhyay_recovery :
    (0.98 : ℝ) < -(-0.000309) / 0.000315 ∧ -(-0.000309) / 0.000315 < (0.99 : ℝ) ∧
      (3173 : ℝ) < 1 / 0.000315 + (-0.000309) / 0.000315 ∧
      1 / 0.000315 + (-0.000309) / 0.000315 < (3174 : ℝ) := by
  norm_num

/-- Feenstra, (9.8), p. 305 (Hotelling's lemma, the envelope argument): let `L(p)` be labour demand
in a specific-factor industry, differentiable, with the first-order condition `p f′(L(p)) = 1`.
Then the return to the specific factor `π(p) = p f(L(p)) − L(p)` has `π′(p) = y(p) = f(L(p))`. -/
theorem equation_9_8 {f Lsel : ℝ → ℝ} {f' L' p : ℝ} (hf : HasDerivAt f f' (Lsel p))
    (hL : HasDerivAt Lsel L' p) (hfoc : p * f' = 1) :
    HasDerivAt (fun q => q * f (Lsel q) - Lsel q) (f (Lsel p)) p := by
  have h := ((hasDerivAt_id' p).fun_mul (hf.comp p hL)).fun_sub hL
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  linear_combination L' * hfoc

/-- Feenstra, (9.8), p. 305: with `f` concave and `p ≥ 0`, labour `ℓ₀` satisfying the first-order
condition `p f′(ℓ₀) = 1` maximises `p f(ℓ) − ℓ`, so `π(p)` in (9.8) is attained at `ℓ₀`. -/
theorem equation_9_8_max {f : ℝ → ℝ} {f' p ℓ₀ : ℝ} (hconc : ConcaveOn ℝ univ f) (hp : 0 ≤ p)
    (hf : HasDerivAt f f' ℓ₀) (hfoc : p * f' = 1) (ℓ : ℝ) :
    p * f ℓ - ℓ ≤ p * f ℓ₀ - ℓ₀ := by
  have hg : ConcaveOn ℝ univ (fun x => p * f x - x) := by
    have h := (hconc.smul hp).sub (convexOn_id convex_univ)
    convert h using 1
    funext x
    simp [smul_eq_mul]
  have hd : HasDerivAt (fun x => p * f x - x) 0 ℓ₀ :=
    ((hf.const_mul p).sub (hasDerivAt_id' ℓ₀)).congr_deriv (by linarith)
  rcases lt_trichotomy ℓ ℓ₀ with h | h | h
  · have hs := hg.le_slope_of_hasDerivAt (mem_univ ℓ) (mem_univ ℓ₀) h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    linarith
  · rw [h]
  · have hs := hg.slope_le_of_hasDerivAt (mem_univ ℓ₀) (mem_univ ℓ) h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
    linarith

/-- Feenstra, (9.15), p. 308, derived from the Bernheim–Whinston hypothesis: in a truthful
equilibrium `p₀` with `W_j(p₀) ≥ B_j` for the organised lobbies, `p₀` maximises (9.11′), so the
first-order condition (9.14′) holds in every industry `j` and the trade policy satisfies
`t_j/p_j = −((δ_j − λ_o)/(α + λ_o)) (y_j/m_j) (m_j′ p_j/m_j)⁻¹`. -/
theorem grossmanHelpman_equation_9_15 [DecidableEq ι] (hL : E.L ≠ 0) {Jo : Finset ι} {α : ℝ}
    {B : ι → ℝ} {p₀ : ι → ℝ}
    (heq : grossmanHelpmanEquilibrium Jo (protectionForSaleOwners E) (protectionForSaleWelfare E)
      α (grossmanHelpmanTruthful (protectionForSaleOwners E) B) p₀)
    (hB : ∀ j ∈ Jo, B j ≤ protectionForSaleOwners E j p₀) (j : ι) {d' y' : ℝ}
    (hd : HasDerivAt (E.d j) d' (p₀ j)) (hu : HasDerivAt (E.u j) (p₀ j) (E.d j (p₀ j)))
    (hy : HasDerivAt (E.y j) y' (p₀ j)) (hπ : HasDerivAt (E.profit j) (E.y j (p₀ j)) (p₀ j))
    (hα : α + grossmanHelpmanLambda E Jo ≠ 0) (hm : protectionForSaleImports E j (p₀ j) ≠ 0)
    (hm' : d' * E.L - y' ≠ 0) (hp : p₀ j ≠ 0) :
    (p₀ j - E.pstar j) / p₀ j =
      -((grossmanHelpmanDelta Jo j - grossmanHelpmanLambda E Jo) /
        (α + grossmanHelpmanLambda E Jo)) *
        (E.y j (p₀ j) / protectionForSaleImports E j (p₀ j)) *
        ((d' * E.L - y') * p₀ j / protectionForSaleImports E j (p₀ j))⁻¹ := by
  have hmax : ∀ q, grossmanHelpmanObjectivePrime E Jo α B q ≤
      grossmanHelpmanObjectivePrime E Jo α B p₀ := fun q => by
    rw [← grossmanHelpman_objectivePrime_eq, ← grossmanHelpman_objectivePrime_eq]
    exact grossmanHelpman_truthful_maximizes heq hB q
  have hloc : IsLocalMax (fun x => grossmanHelpmanObjectivePrime E Jo α B (Function.update p₀ j x))
      (p₀ j) := Eventually.of_forall fun x => by
    simpa [Function.update_eq_self] using hmax (Function.update p₀ j x)
  have h0 := hloc.hasDerivAt_eq_zero (equation_9_14_prime E hL Jo α B p₀ j hd hu hy hπ)
  exact (equation_9_15 hα hm hm' hp).1 (by linear_combination h0)

/-- A one-industry protection-for-sale economy: `u(c) = 4c − c²/2` (so `d(p) = 4 − p`),
`π(p) = p²/2` (so `y(p) = p`), half of the population `L = 1` owns the specific factor, and the
world price is `p* = 1`. -/
noncomputable def grossmanHelpmanExampleEconomy : ProtectionForSaleEconomy (Fin 1) where
  u := fun _ c => 4 * c - c ^ 2 / 2
  d := fun _ x => 4 - x
  y := fun _ x => x
  profit := fun _ x => x ^ 2 / 2
  H := fun _ => 1 / 2
  L := 1
  pstar := fun _ => 1

/-- Total welfare in the example economy: `W(p) = p²/2 + 1 + (4 − p)²/2 + (p − 1)(4 − 2p)`. -/
theorem grossmanHelpmanExample_welfare (q : Fin 1 → ℝ) :
    protectionForSaleWelfare grossmanHelpmanExampleEconomy q =
      q 0 ^ 2 / 2 + 1 + (4 - q 0) ^ 2 / 2 + (q 0 - 1) * (4 - 2 * q 0) := by
  simp only [protectionForSaleWelfare, protectionForSaleOwners, protectionForSaleWorkers,
    protectionForSaleSurplus, protectionForSaleRevenue, protectionForSaleImports,
    grossmanHelpmanExampleEconomy, Fin.sum_univ_one]
  ring

/-- The organised owners' welfare in the example economy. -/
theorem grossmanHelpmanExample_owners (q : Fin 1 → ℝ) :
    protectionForSaleOwners grossmanHelpmanExampleEconomy 0 q =
      q 0 ^ 2 / 2 + 1 / 2 * (1 + (4 - q 0) ^ 2 / 2) + 1 / 2 * ((q 0 - 1) * (4 - 2 * q 0)) := by
  simp only [protectionForSaleOwners, protectionForSaleSurplus, protectionForSaleRevenue,
    protectionForSaleImports, grossmanHelpmanExampleEconomy, Fin.sum_univ_one]
  ring

/-- Non-vacuity of the chain from the Bernheim–Whinston hypothesis to (9.15): in the example
economy with the industry organised and `α = 1`, the truthful schedule and the price `p₀ = 6/5`
form an equilibrium (by `bernheimWhinston_singleLobby`: `p₀` maximises `W_0 + W` and free trade
`p = 1` maximises `W`), and `grossmanHelpman_equation_9_15` applies: with `λ_o = 1/2`, `y = 6/5`,
`m = 8/5` and `m′ = −2`, the tariff is `t/p = 1/6`. -/
theorem grossmanHelpman_instance :
    ∃ B : Fin 1 → ℝ,
      grossmanHelpmanEquilibrium {0} (protectionForSaleOwners grossmanHelpmanExampleEconomy)
        (protectionForSaleWelfare grossmanHelpmanExampleEconomy) 1
        (grossmanHelpmanTruthful (protectionForSaleOwners grossmanHelpmanExampleEconomy) B)
        (fun _ => 6 / 5) ∧
      (6 / 5 - grossmanHelpmanExampleEconomy.pstar 0) / (6 / 5) =
        -((grossmanHelpmanDelta {0} 0 - grossmanHelpmanLambda grossmanHelpmanExampleEconomy {0}) /
          (1 + grossmanHelpmanLambda grossmanHelpmanExampleEconomy {0})) *
          (grossmanHelpmanExampleEconomy.y 0 (6 / 5) /
            protectionForSaleImports grossmanHelpmanExampleEconomy 0 (6 / 5)) *
          ((-1 * grossmanHelpmanExampleEconomy.L - 1) * (6 / 5) /
            protectionForSaleImports grossmanHelpmanExampleEconomy 0 (6 / 5))⁻¹ ∧
      (6 / 5 - grossmanHelpmanExampleEconomy.pstar 0) / (6 / 5) = (1 / 6 : ℝ) := by
  obtain ⟨heq, hB⟩ := bernheimWhinston_singleLobby (P := Fin 1 → ℝ) (0 : Fin 1)
    (Wl := protectionForSaleOwners grossmanHelpmanExampleEconomy)
    (W := protectionForSaleWelfare grossmanHelpmanExampleEconomy) zero_le_one
    (p₀ := fun _ => 6 / 5) (pf := fun _ => 1)
    (fun q => by
      rw [grossmanHelpmanExample_owners, grossmanHelpmanExample_owners,
        grossmanHelpmanExample_welfare, grossmanHelpmanExample_welfare]
      nlinarith [sq_nonneg (q 0 - 6 / 5)])
    (fun q => by
      rw [grossmanHelpmanExample_welfare, grossmanHelpmanExample_welfare]
      nlinarith [sq_nonneg (q 0 - 1)])
  have hE : grossmanHelpmanExampleEconomy.L ≠ 0 := by
    simp [grossmanHelpmanExampleEconomy]
  have hlam : grossmanHelpmanLambda grossmanHelpmanExampleEconomy {0} = 1 / 2 := by
    simp [grossmanHelpmanLambda, grossmanHelpmanExampleEconomy]
  refine ⟨_, heq, grossmanHelpman_equation_9_15 grossmanHelpmanExampleEconomy hE heq hB 0
    (d' := -1) (y' := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · simpa [grossmanHelpmanExampleEconomy] using (hasDerivAt_id' (6 / 5 : ℝ)).const_sub 4
  · have h := ((hasDerivAt_id' (4 - 6 / 5 : ℝ)).const_mul 4).sub
      ((hasDerivAt_pow 2 (4 - 6 / 5 : ℝ)).div_const 2)
    simp only [grossmanHelpmanExampleEconomy]
    exact h.congr_deriv (by norm_num)
  · simpa [grossmanHelpmanExampleEconomy] using hasDerivAt_id' (6 / 5 : ℝ)
  · have h := (hasDerivAt_pow 2 (6 / 5 : ℝ)).div_const 2
    simp only [grossmanHelpmanExampleEconomy]
    exact h.congr_deriv (by norm_num)
  · rw [hlam]; norm_num
  · simp [protectionForSaleImports, grossmanHelpmanExampleEconomy]; norm_num
  · simp [grossmanHelpmanExampleEconomy]; norm_num
  · norm_num
  · simp [grossmanHelpmanExampleEconomy]; norm_num

end Feenstra.PoliticalEconomy
