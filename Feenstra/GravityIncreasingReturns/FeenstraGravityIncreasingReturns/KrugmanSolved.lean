/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGravityIncreasingReturns.Krugman
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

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
