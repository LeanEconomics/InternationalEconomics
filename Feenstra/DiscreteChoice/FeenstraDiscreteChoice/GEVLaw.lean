/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.GEV
import Mathlib.MeasureTheory.Integral.Marginal

/-! # The generalised extreme value law exists (Theorem 1, general generator)

Feenstra, Appendix B, Theorem 1 (McFadden 1978, 1981), pp. 430–431: conditions (i)–(iii) on `H`
make `F(ε) = exp(-H(e^{-ε}))` of (B.4) the CDF of a probability law on `ι → ℝ`.

* `gevMixedSigns H D`: condition (iii) in full. `D S` is the mixed partial derivative of `H` in the
  variables `S` (each at most once); for nonempty `S` it is continuous on the positive orthant,
  nonnegative for `|S|` odd and nonpositive for `|S|` even. `gevConditions`: (i), (ii) and (iii).
* `gevConditions_monotone`, `gevConditions_nonneg`, `gevConditions_continuousOn`,
  `gevConditions_pos`: monotonicity, sign, continuity and strict positivity of `H` are
  consequences, not extra assumptions.
* `gevMixedClass`: functions of `ε` with nonnegative continuous mixed partials; closed under sums
  and products (`gevMixedClass_add`, `gevMixedClass_mul`, the Leibniz rule over subsets).
* `gevCornerSum`: the alternating sum of a function over the corners of a box.
  `gev_box_integral`: the iterated fundamental theorem of calculus, giving a continuous
  nonnegative density whose integral over every box is the corner sum of `F`.
* `gevLaw H μ`: `μ` is a probability measure with CDF (B.4).
  `gevLaw_exists_density`: under (i)–(iii) such a law exists, with a continuous density;
  `gevLaw_unique`; `mcfadden_gevLaw_existsUnique`: there is exactly one.
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology Function

variable {ι : Type*}

/-- Condition (iii) of Theorem 1, Feenstra p. 430, for all orders: `D S` is the mixed partial
derivative of `H` with respect to the distinct variables in `S` on the positive orthant; for
nonempty `S` it is continuous, nonnegative if `|S|` is odd and nonpositive if `|S|` is even. -/
def gevMixedSigns [DecidableEq ι] (H : (ι → ℝ) → ℝ) (D : Finset ι → (ι → ℝ) → ℝ) : Prop :=
  D ∅ = H ∧
  (∀ S : Finset ι, ∀ j ∉ S, ∀ x : ι → ℝ, (∀ k, 0 < x k) →
    HasDerivAt (fun t => D S (update x j t)) (D (insert j S) x) (x j)) ∧
  (∀ S : Finset ι, S.Nonempty → ContinuousOn (D S) {x | ∀ k, 0 < x k}) ∧
  ∀ S : Finset ι, S.Nonempty → ∀ x : ι → ℝ, (∀ k, 0 < x k) → 0 ≤ (-1) ^ (S.card + 1) * D S x

/-- Conditions (i)–(iii) of Theorem 1, Feenstra p. 430. (The book's nonnegativity of `H` follows:
`gevConditions_nonneg`.) -/
def gevConditions [DecidableEq ι] (H : (ι → ℝ) → ℝ) : Prop :=
  gevHomogeneous H ∧ gevUnbounded H ∧ ∃ D, gevMixedSigns H D

/-- `μ` is the generalised extreme value law with generator `H`: a probability measure on `ι → ℝ`
whose joint CDF is `F(ε) = exp(-H(e^{-ε}))`, Feenstra (B.4). -/
def gevLaw (H : (ι → ℝ) → ℝ) (μ : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ ε : ι → ℝ, μ (Set.pi univ fun k => Iic (ε k)) = ENNReal.ofReal (gevCDF H ε)

/-- The order-one part of (iii): `H` has nonnegative first partials `D {j}`. -/
theorem gevMixedSigns_firstOrderSign [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    {D : Finset ι → (ι → ℝ) → ℝ} (hD : gevMixedSigns H D) :
    gevFirstOrderSign H fun j => D {j} := by
  intro x hx j
  refine ⟨?_, ?_⟩
  · have h := hD.2.1 ∅ j (Finset.notMem_empty j) x hx
    rw [hD.1] at h
    simpa using h
  · simpa using hD.2.2.2 {j} (Finset.singleton_nonempty j) x hx

theorem gevFirstOrder_le_update [DecidableEq ι] {H : (ι → ℝ) → ℝ} {Hj : ι → (ι → ℝ) → ℝ}
    (h1 : gevFirstOrderSign H Hj) {x : ι → ℝ} (hx : ∀ k, 0 < x k) (j : ι) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : H (update x j s) ≤ H (update x j t) := by
  have hd : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t => H (update x j t)) (Hj j (update x j r)) r := by
    intro r hr
    have h := (h1 (update x j r) (gev_update_pos hx j hr) j).1
    simpa using h
  have hmono : MonotoneOn (fun t => H (update x j t)) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro r hr
      rw [(hd r hr).deriv]
      exact (h1 (update x j r) (gev_update_pos hx j hr) j).2
  exact hmono hs (hs.trans_le hst) hst

/-- A generator with nonnegative first partials is increasing on the positive orthant. -/
theorem gevFirstOrder_monotone [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    {Hj : ι → (ι → ℝ) → ℝ} (h1 : gevFirstOrderSign H Hj) {x y : ι → ℝ} (hx : ∀ k, 0 < x k)
    (hxy : ∀ k, x k ≤ y k) : H x ≤ H y := by
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, H x ≤ H fun k => if k ∈ S then y k else x k := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert j S hj ih =>
      refine ih.trans ?_
      set z : ι → ℝ := fun k => if k ∈ S then y k else x k with hz
      have hzpos : ∀ k, 0 < z k := by
        intro k
        simp only [hz]
        split_ifs
        · exact (hx k).trans_le (hxy k)
        · exact hx k
      have hzj : z j = x j := by simp [hz, hj]
      have h := gevFirstOrder_le_update h1 hzpos j (hx j) (hxy j)
      rw [← hzj, update_eq_self] at h
      refine h.trans (le_of_eq (congrArg H ?_))
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hz, hk]
  simpa using key Finset.univ

theorem gevConditions_monotone [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {x y : ι → ℝ} (hx : ∀ k, 0 < x k) (hxy : ∀ k, x k ≤ y k) :
    H x ≤ H y := by
  have := Fintype.ofFinite ι
  obtain ⟨-, -, D, hD⟩ := hH
  exact gevFirstOrder_monotone (gevMixedSigns_firstOrderSign hD) hx hxy

/-- Under (i) and (iii) the generator is nonnegative on the positive orthant (the book assumes
this; it is implied). -/
theorem gevConditions_nonneg [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {x : ι → ℝ} (hx : ∀ k, 0 < x k) : 0 ≤ H x := by
  have := Fintype.ofFinite ι
  have h := gevConditions_monotone hH hx (y := (2 : ℝ) • x) fun k => by
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hx k]
  rw [hH.1 x hx 2 two_pos] at h
  linarith

/-- Under (i) and (iii) the generator is continuous on the positive orthant. -/
theorem gevConditions_continuousOn [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) : ContinuousOn H {x | ∀ k, 0 < x k} := by
  have := Fintype.ofFinite ι
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have h0 := gevConditions_nonneg hH hx
  rw [Metric.continuousAt_iff']
  intro e he
  obtain ⟨d, hd0, hd1, hde⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d * H x < e := by
    refine ⟨min (1 / 2) (e / (2 * (H x + 1))), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc min (1 / 2) (e / (2 * (H x + 1))) * H x ≤ e / (2 * (H x + 1)) * H x :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h0
      _ < e := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hnear : ∀ᶠ y in 𝓝 x, ∀ k, (1 - d) * x k < y k ∧ y k < (1 + d) * x k := by
    refine eventually_all.2 fun k => ?_
    have hc : Tendsto (fun y : ι → ℝ => y k) (𝓝 x) (𝓝 (x k)) := (continuous_apply k).tendsto x
    have hxk : 0 < x k := hx k
    exact (hc.eventually (lt_mem_nhds (by nlinarith))).and
      (hc.eventually (gt_mem_nhds (by nlinarith)))
  filter_upwards [hnear] with y hy
  have hlo : ∀ k, 0 < ((1 - d) • x) k := fun k => mul_pos (by linarith) (hx k)
  have h1 := gevConditions_monotone hH hlo (y := y) fun k => (hy k).1.le
  have h2 := gevConditions_monotone hH (fun k => (hlo k).trans (hy k).1) (y := (1 + d) • x)
    fun k => (hy k).2.le
  rw [hH.1 x hx _ (by linarith)] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-- Under (i)–(iii) the generator is strictly positive on the positive orthant. -/
theorem gevConditions_pos [Finite ι] [DecidableEq ι] [Nonempty ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {x : ι → ℝ} (hx : ∀ k, 0 < x k) : 0 < H x := by
  have := Fintype.ofFinite ι
  rcases (gevConditions_nonneg hH hx).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨t, ht, ht1⟩ := (((hH.2.1 x hx j).eventually (eventually_gt_atTop 0)).and
    (eventually_ge_atTop (x j))).exists
  have hc : 1 ≤ t / x j := (one_le_div (hx j)).2 ht1
  have hle := gevConditions_monotone hH (gev_update_pos hx j ((hx j).trans_le ht1))
    (y := (t / x j) • x) fun k => by
      by_cases hk : k = j
      · subst hk
        simp [div_mul_cancel₀ t (hx k).ne']
      · simp only [update_of_ne hk, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx k]
  rw [hH.1 x hx _ (by linarith), ← h, mul_zero] at hle
  linarith

/-- Functions of `ε` whose mixed partial derivatives over subsets of `U` (each variable at most
once) exist everywhere and are continuous and nonnegative. -/
def gevMixedClass [DecidableEq ι] (U : Finset ι) (g : (ι → ℝ) → ℝ) : Prop :=
  ∃ G : Finset ι → (ι → ℝ) → ℝ, G ∅ = g ∧ (∀ S ⊆ U, Continuous (G S) ∧ ∀ x, 0 ≤ G S x) ∧
    ∀ S ⊆ U, ∀ j ∈ U, j ∉ S → ∀ x : ι → ℝ,
      HasDerivAt (fun t => G S (update x j t)) (G (insert j S) x) (x j)

theorem gevMixedClass_mono [DecidableEq ι] {U V : Finset ι} (hUV : U ⊆ V) {g : (ι → ℝ) → ℝ}
    (h : gevMixedClass V g) : gevMixedClass U g := by
  obtain ⟨G, h0, h1, h2⟩ := h
  exact ⟨G, h0, fun S hS => h1 S (hS.trans hUV), fun S hS j hj => h2 S (hS.trans hUV) j (hUV hj)⟩

theorem gevMixedClass_add [DecidableEq ι] {U : Finset ι} {f g : (ι → ℝ) → ℝ}
    (hf : gevMixedClass U f) (hg : gevMixedClass U g) :
    gevMixedClass U fun x => f x + g x := by
  obtain ⟨A, a0, a1, a2⟩ := hf
  obtain ⟨B, b0, b1, b2⟩ := hg
  refine ⟨fun S x => A S x + B S x, by simp [a0, b0], fun S hS =>
    ⟨(a1 S hS).1.add (b1 S hS).1, fun x => add_nonneg ((a1 S hS).2 x) ((b1 S hS).2 x)⟩,
    fun S hS j hj hjS x => (a2 S hS j hj hjS x).add (b2 S hS j hj hjS x)⟩

/-- The Leibniz rule for mixed partials over sets of distinct variables: the class is closed under
products, with `(fg)_S = Σ_{A ⊆ S} f_A g_{S \ A}`. -/
theorem gevMixedClass_mul [DecidableEq ι] {U : Finset ι} {f g : (ι → ℝ) → ℝ}
    (hf : gevMixedClass U f) (hg : gevMixedClass U g) :
    gevMixedClass U fun x => f x * g x := by
  obtain ⟨A, a0, a1, a2⟩ := hf
  obtain ⟨B, b0, b1, b2⟩ := hg
  refine ⟨fun S x => ∑ T ∈ S.powerset, A T x * B (S \ T) x, by simp [a0, b0], fun S hS => ⟨?_, ?_⟩,
    ?_⟩
  · exact continuous_finsetSum _ fun T hT =>
      (a1 T ((Finset.mem_powerset.1 hT).trans hS)).1.mul (b1 _ (Finset.sdiff_subset.trans hS)).1
  · exact fun x => Finset.sum_nonneg fun T hT =>
      mul_nonneg ((a1 T ((Finset.mem_powerset.1 hT).trans hS)).2 x)
        ((b1 _ (Finset.sdiff_subset.trans hS)).2 x)
  · intro S hS j hj hjS x
    have hterm : ∀ T ∈ S.powerset,
        HasDerivAt (fun t => A T (update x j t) * B (S \ T) (update x j t))
          (A (insert j T) x * B (S \ T) x + A T x * B (insert j (S \ T)) x) (x j) := by
      intro T hT
      have hT' := Finset.mem_powerset.1 hT
      have h := (a2 T (hT'.trans hS) j hj (fun h => hjS (hT' h)) x).fun_mul
        (b2 (S \ T) (Finset.sdiff_subset.trans hS) j hj
          (fun h => hjS (Finset.sdiff_subset h)) x)
      simpa using h
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    change ∑ T ∈ (insert j S).powerset, A T x * B (insert j S \ T) x = _
    rw [Finset.sum_powerset_insert hjS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := Finset.mem_powerset.1 hT
    have hjT : j ∉ T := fun h => hjS (hT' h)
    rw [Finset.insert_sdiff_of_notMem _ hjT, Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hjS, add_comm]

/-- The alternating sum of `G` over the corners of the box `∏_{k ∈ S} [a_k, b_k]`, the coordinates
outside `S` being held at `x`. -/
def gevCornerSum [DecidableEq ι] (S : Finset ι) (a b : ι → ℝ) (G : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ A ∈ S.powerset,
    (-1) ^ A.card * G fun k => if k ∈ A then a k else if k ∈ S then b k else x k

theorem gevCornerSum_insert [DecidableEq ι] {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ι → ℝ)
    (G : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    gevCornerSum (insert j S) a b G x =
      gevCornerSum S a b G (update x j (b j)) - gevCornerSum S a b G (update x j (a j)) := by
  unfold gevCornerSum
  rw [Finset.sum_powerset_insert hj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.1 hA h)
    congr 2
    funext k
    by_cases hk : k = j
    · subst hk
      simp [hj, hjA]
    · simp [hk]
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.1 hA h)
    rw [Finset.card_insert_of_notMem hjA, pow_succ, mul_neg_one, neg_mul]
    congr 3
    funext k
    by_cases hk : k = j
    · subst hk
      simp [hj, hjA]
    · simp [hk]

theorem gevCornerSum_hasDerivAt [DecidableEq ι] {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ι → ℝ)
    {G G' : (ι → ℝ) → ℝ}
    (hG : ∀ x : ι → ℝ, HasDerivAt (fun t => G (update x j t)) (G' x) (x j)) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t => gevCornerSum S a b G (update x j t))
      (gevCornerSum S a b G' (update x j t)) t := by
  unfold gevCornerSum
  refine HasDerivAt.fun_sum fun A hA => ?_
  have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.1 hA h)
  have hpt : ∀ s, (fun k => if k ∈ A then a k else if k ∈ S then b k else update x j s k) =
      update (fun k => if k ∈ A then a k else if k ∈ S then b k else x k) j s := by
    intro s
    funext k
    by_cases hk : k = j
    · subst hk
      simp [hj, hjA]
    · simp [hk]
  simp_rw [hpt]
  have h := hG (update (fun k => if k ∈ A then a k else if k ∈ S then b k else x k) j t)
  simp only [update_idem, update_self] at h
  exact h.const_mul _

theorem gevCornerSum_continuous [DecidableEq ι] (S : Finset ι) (a b : ι → ℝ) {G : (ι → ℝ) → ℝ}
    (hG : Continuous G) : Continuous (gevCornerSum S a b G) := by
  unfold gevCornerSum
  refine continuous_finsetSum _ fun A _ => continuous_const.mul (hG.comp ?_)
  refine continuous_pi fun k => ?_
  split_ifs <;> fun_prop

/-- One-dimensional fundamental theorem of calculus for a nonnegative continuous derivative, as a
Lebesgue integral. -/
theorem gev_lintegral_Ioc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g') (h0 : ∀ t, 0 ≤ g' t) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (g' t) = ENNReal.ofReal (g b - g a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall h0), ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable a b)]

/-- The iterated fundamental theorem of calculus. Let the mixed partials `𝒦 S` (`S` nonempty) of
`𝒦 ∅` be continuous and nonnegative and let `Q` be in the mixed class over `S`. Then there is a
continuous nonnegative `f` (the mixed partial over `S` of `Q e^{𝒦 ∅}`) whose integral over any box
in the coordinates `S` is the corner sum of `Q e^{𝒦 ∅}`. -/
theorem gev_box_integral [Finite ι] [DecidableEq ι] {𝒦 : Finset ι → (ι → ℝ) → ℝ}
    (hc : ∀ S, Continuous (𝒦 S)) (h0 : ∀ S, S.Nonempty → ∀ x, 0 ≤ 𝒦 S x)
    (hd : ∀ S, ∀ j ∉ S, ∀ x : ι → ℝ,
      HasDerivAt (fun t => 𝒦 S (update x j t)) (𝒦 (insert j S) x) (x j)) (S : Finset ι) :
    ∀ Q : (ι → ℝ) → ℝ, gevMixedClass S Q → ∃ f : (ι → ℝ) → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ a b : ι → ℝ, (∀ k, a k ≤ b k) → ∀ x,
        0 ≤ gevCornerSum S a b (fun y => Q y * exp (𝒦 ∅ y)) x ∧
        lmarginal (fun k => volume.restrict (Ioc (a k) (b k))) S
          (fun y => ENNReal.ofReal (f y)) x =
            ENNReal.ofReal (gevCornerSum S a b (fun y => Q y * exp (𝒦 ∅ y)) x) := by
  have := Fintype.ofFinite ι
  induction S using Finset.induction with
  | empty =>
    rintro Q ⟨G, hG0, hG1, -⟩
    have hQ := hG1 ∅ le_rfl
    rw [hG0] at hQ
    refine ⟨fun y => Q y * exp (𝒦 ∅ y), hQ.1.mul (continuous_exp.comp (hc ∅)),
      fun x => mul_nonneg (hQ.2 x) (exp_pos _).le, fun a b _ x => ?_⟩
    have : gevCornerSum ∅ a b (fun y => Q y * exp (𝒦 ∅ y)) x = Q x * exp (𝒦 ∅ x) := by
      simp [gevCornerSum]
    rw [this, lmarginal_empty]
    exact ⟨mul_nonneg (hQ.2 x) (exp_pos _).le, rfl⟩
  | insert j S hj ih =>
    intro Q hQ
    obtain ⟨G, hG0, hG1, hG2⟩ := id hQ
    have hjU : ({j} : Finset ι) ⊆ insert j S := by simp
    have hdQ : gevMixedClass S (G {j}) := by
      refine ⟨fun T => G (insert j T), by simp,
        fun T hT => hG1 _ (Finset.insert_subset_insert j hT), fun T hT i hi hiT x => ?_⟩
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have h := hG2 (insert j T) (Finset.insert_subset_insert j hT) i
        (Finset.mem_insert_of_mem hi) (by simp [hij, hiT]) x
      rwa [Finset.insert_comm] at h
    have hdK : gevMixedClass S (𝒦 {j}) := by
      refine ⟨fun T => 𝒦 (insert j T), by simp,
        fun T _ => ⟨hc _, h0 _ (Finset.insert_nonempty j T)⟩, fun T _ i hi hiT x => ?_⟩
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have h := hd (insert j T) i (by simp [hij, hiT]) x
      rwa [Finset.insert_comm] at h
    have hQ' : gevMixedClass S fun x => G {j} x + Q x * 𝒦 {j} x :=
      gevMixedClass_add hdQ (gevMixedClass_mul (gevMixedClass_mono (Finset.subset_insert j S) hQ)
        hdK)
    obtain ⟨f, hfc, hf0, hf⟩ := ih _ hQ'
    refine ⟨f, hfc, hf0, fun a b hab x => ?_⟩
    have hcQ : Continuous Q := by
      rw [← hG0]
      exact (hG1 ∅ (Finset.empty_subset _)).1
    have hder : ∀ x : ι → ℝ, HasDerivAt
        (fun t => (fun y => Q y * exp (𝒦 ∅ y)) (update x j t))
        ((fun y => (G {j} y + Q y * 𝒦 {j} y) * exp (𝒦 ∅ y)) x) (x j) := by
      intro x
      have e1 := hG2 ∅ (Finset.empty_subset _) j (Finset.mem_insert_self j S)
        (Finset.notMem_empty j) x
      have e2 := (hd ∅ j (Finset.notMem_empty j) x).exp
      rw [hG0] at e1
      have e3 := e1.mul e2
      simp only [insert_empty_eq, update_eq_self] at e3
      convert e3 using 1
      ring
    have hcont : Continuous fun t =>
        gevCornerSum S a b (fun y => (G {j} y + Q y * 𝒦 {j} y) * exp (𝒦 ∅ y)) (update x j t) := by
      refine (gevCornerSum_continuous S a b ?_).comp (continuous_const.update j continuous_id)
      exact (((hG1 {j} hjU).1.add (hcQ.mul (hc _))).mul (continuous_exp.comp (hc ∅)))
    have hdt := gevCornerSum_hasDerivAt hj a b (G := fun y => Q y * exp (𝒦 ∅ y))
      (G' := fun y => (G {j} y + Q y * 𝒦 {j} y) * exp (𝒦 ∅ y)) hder x
    have hnn := fun t => (hf a b hab (update x j t)).1
    rw [gevCornerSum_insert hj]
    constructor
    · exact sub_nonneg.2 (monotone_of_hasDerivAt_nonneg hdt hnn (hab j))
    · rw [lmarginal_insert _ hfc.measurable.ennreal_ofReal hj]
      simp_rw [fun t => (hf a b hab (update x j t)).2]
      exact gev_lintegral_Ioc_of_hasDerivAt (hab j) hdt hcont hnn

/-- The mixed partials of `-H(e^{-ε})` in `ε`: `(-1)^{|S|+1} H_S(e^{-ε}) ∏_{k ∈ S} e^{-ε_k}`. They
are nonnegative for nonempty `S` exactly by condition (iii). -/
noncomputable def gevExponent (D : Finset ι → (ι → ℝ) → ℝ) (S : Finset ι) (ε : ι → ℝ) : ℝ :=
  (-1) ^ (S.card + 1) * D S (fun k => exp (-ε k)) * ∏ k ∈ S, exp (-ε k)

theorem gevExponent_empty [DecidableEq ι] {H : (ι → ℝ) → ℝ} {D : Finset ι → (ι → ℝ) → ℝ}
    (hD : gevMixedSigns H D) (ε : ι → ℝ) : exp (gevExponent D ∅ ε) = gevCDF H ε := by
  simp [gevExponent, gevCDF, hD.1]

theorem gevExponent_nonneg [DecidableEq ι] {H : (ι → ℝ) → ℝ} {D : Finset ι → (ι → ℝ) → ℝ}
    (hD : gevMixedSigns H D) {S : Finset ι} (hS : S.Nonempty) (ε : ι → ℝ) :
    0 ≤ gevExponent D S ε :=
  mul_nonneg (hD.2.2.2 S hS _ fun _ => exp_pos _) (Finset.prod_nonneg fun _ _ => (exp_pos _).le)

theorem gevExponent_continuous [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    {D : Finset ι → (ι → ℝ) → ℝ} (hH : gevConditions H) (hD : gevMixedSigns H D) (S : Finset ι) :
    Continuous (gevExponent D S) := by
  have := Fintype.ofFinite ι
  have hDS : ContinuousOn (D S) {x | ∀ k, 0 < x k} := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [hD.1]
      exact gevConditions_continuousOn hH
    · exact hD.2.2.1 S hS
  have h1 : Continuous fun ε : ι → ℝ => D S fun k => exp (-ε k) :=
    hDS.comp_continuous (by fun_prop) fun ε k => exp_pos _
  unfold gevExponent
  exact (continuous_const.mul h1).mul (by fun_prop)

theorem gevExponent_hasDerivAt [DecidableEq ι] {H : (ι → ℝ) → ℝ} {D : Finset ι → (ι → ℝ) → ℝ}
    (hD : gevMixedSigns H D) (S : Finset ι) (j : ι) (hj : j ∉ S) (ε : ι → ℝ) :
    HasDerivAt (fun t => gevExponent D S (update ε j t)) (gevExponent D (insert j S) ε) (ε j) := by
  have h1 := hD.2.1 S j hj (fun k => exp (-ε k)) fun _ => exp_pos _
  have h2 := (h1.comp (ε j) (hasDerivAt_neg (ε j)).exp).const_mul ((-1 : ℝ) ^ (S.card + 1))
  have h3 := h2.mul_const (∏ k ∈ S, exp (-ε k))
  have hfun : (fun t => gevExponent D S (update ε j t)) = fun t =>
      (-1) ^ (S.card + 1) * ((fun t => D S (update (fun k => exp (-ε k)) j t)) ∘
        fun t => exp (-t)) t * ∏ k ∈ S, exp (-ε k) := by
    funext t
    unfold gevExponent
    have hp : ∏ k ∈ S, exp (-update ε j t k) = ∏ k ∈ S, exp (-ε k) :=
      Finset.prod_congr rfl fun k hk => by
        rw [update_of_ne (ne_of_mem_of_not_mem hk hj)]
    have hx : (fun k => exp (-update ε j t k)) = update (fun k => exp (-ε k)) j (exp (-t)) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    rw [hp, hx]
    rfl
  rw [hfun]
  convert h3 using 1
  unfold gevExponent
  rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj]
  ring

/-- The corner sums of `F` over boxes `∏ (min(b_k, -n), b_k]` tend to `F(b)`: every other corner has
a coordinate tending to `-∞`, where `F → 0` by condition (ii). -/
theorem gevCornerSum_tendsto [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ} (hH : gevConditions H)
    (b x : ι → ℝ) :
    Tendsto (fun n : ℕ => gevCornerSum Finset.univ (fun k => min (b k) (-(n : ℝ))) b (gevCDF H) x)
      atTop (𝓝 (gevCDF H b)) := by
  have hterm : ∀ A ∈ (Finset.univ : Finset ι).powerset, Tendsto (fun n : ℕ => (-1 : ℝ) ^ A.card *
      gevCDF H fun k => if k ∈ A then min (b k) (-(n : ℝ)) else
        if k ∈ (Finset.univ : Finset ι) then b k else x k) atTop
      (𝓝 (if A = ∅ then gevCDF H b else 0)) := by
    intro A _
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    obtain ⟨j, hj⟩ := hA
    rw [ite_eq_right (Finset.ne_empty_of_mem hj), ← mul_zero ((-1 : ℝ) ^ A.card)]
    refine Tendsto.const_mul _ ?_
    unfold gevCDF
    refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have hbpos : ∀ k, 0 < (fun k => exp (-b k)) k := fun k => exp_pos _
    have h1 : Tendsto (fun n : ℕ => H (update (fun k => exp (-b k)) j (exp n))) atTop atTop :=
      (hH.2.1 _ hbpos j).comp (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono (fun n => ?_) h1
    refine gevConditions_monotone hH (gev_update_pos hbpos j (exp_pos _)) fun k => ?_
    by_cases hk : k = j
    · subst hk
      simp only [update_self, hj, ↓reduceIte]
      exact exp_le_exp.2 (by linarith [min_le_right (b k) (-(n : ℝ))])
    · simp only [update_of_ne hk, Finset.mem_univ, ↓reduceIte]
      refine exp_le_exp.2 (neg_le_neg ?_)
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
  have hsum := tendsto_finsetSum _ hterm
  simpa [gevCornerSum] using hsum

theorem gevBoxes_iUnion_Iic [Finite ι] (b : ι → ℝ) :
    ⋃ n : ℕ, Set.pi univ (fun k => Ioc (min (b k) (-(n : ℝ))) (b k)) =
      Set.pi univ fun k => Iic (b k) := by
  have := Fintype.ofFinite ι
  ext ε
  simp only [mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies, mem_Ioc, mem_Iic]
  constructor
  · rintro ⟨n, hn⟩ k
    exact (hn k).2
  · intro h
    have hev : ∀ᶠ n : ℕ in atTop, ∀ k, -ε k < n := eventually_all.2 fun k =>
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (-ε k)
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨n, fun k => ⟨(min_le_right _ _).trans_lt (by linarith [hn k]), h k⟩⟩

/-- A measure whose boxes have the corner sums of `F` as masses has CDF `F`. -/
theorem gev_measure_Iic_of_boxes [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)}
    (hμ : ∀ a b : ι → ℝ, (∀ k, a k ≤ b k) → μ (Set.pi univ fun k => Ioc (a k) (b k)) =
      ENNReal.ofReal (gevCornerSum Finset.univ a b (gevCDF H) 0)) (b : ι → ℝ) :
    μ (Set.pi univ fun k => Iic (b k)) = ENNReal.ofReal (gevCDF H b) := by
  have hmono : Monotone fun n : ℕ =>
      Set.pi univ (fun k => Ioc (min (b k) (-(n : ℝ))) (b k)) := by
    intro m n hmn
    refine Set.pi_mono fun k _ => Ioc_subset_Ioc_left ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact min_le_min_left _ (by linarith)
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [gevBoxes_iUnion_Iic] at h1
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (gevCornerSum_tendsto hH b 0)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (hμ _ b fun k => min_le_left _ _).symm

/-- `F → 1` as all coordinates tend to `+∞` (by homogeneity), so a measure with CDF `F` has total
mass one. -/
theorem gev_measure_univ_of_Iic [Finite ι] {H : (ι → ℝ) → ℝ} (hhom : gevHomogeneous H)
    {μ : Measure (ι → ℝ)}
    (hμ : ∀ b : ι → ℝ, μ (Set.pi univ fun k => Iic (b k)) = ENNReal.ofReal (gevCDF H b)) :
    μ univ = 1 := by
  have hmono : Monotone fun n : ℕ => Set.pi univ (fun _ : ι => Iic (n : ℝ)) := by
    intro m n hmn
    exact Set.pi_mono fun k _ => Iic_subset_Iic.2 (by exact_mod_cast hmn)
  have hU : ⋃ n : ℕ, Set.pi univ (fun _ : ι => Iic (n : ℝ)) = univ := by
    refine eq_univ_of_forall fun ε => mem_iUnion.2 ?_
    have hev : ∀ᶠ n : ℕ in atTop, ∀ k, ε k ≤ n := eventually_all.2 fun k =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (ε k)
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨n, fun k _ => hn k⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at h1
  have hF : ∀ n : ℕ, gevCDF H (fun _ => (n : ℝ)) = exp (-(exp (-(n : ℝ)) * H fun _ => 1)) := by
    intro n
    unfold gevCDF
    rw [← hhom (fun _ => 1) (fun _ => one_pos) _ (exp_pos _)]
    congr 3
    funext k
    simp
  have h2 : Tendsto (fun n : ℕ => gevCDF H fun _ => (n : ℝ)) atTop (𝓝 1) := by
    simp_rw [hF]
    have h3 : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h4 := (continuous_exp.tendsto _).comp (h3.mul_const (H fun _ => 1)).neg
    simpa [comp_def] using h4
  have h5 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  rw [ENNReal.ofReal_one] at h5
  refine tendsto_nhds_unique h1 (h5.congr fun n => ?_)
  exact (hμ fun _ => (n : ℝ)).symm

/-- **Theorem 1 (McFadden 1978, 1981)**, the CDF claim, Feenstra (B.4), pp. 430–431: under
conditions (i)–(iii) there is a probability law on `ι → ℝ` with CDF `F(ε) = exp(-H(e^{-ε}))`, and
it has a continuous nonnegative density. -/
theorem gevLaw_exists_density [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) :
    ∃ f : (ι → ℝ) → ℝ, Continuous f ∧ (∀ ε, 0 ≤ f ε) ∧
      gevLaw H (volume.withDensity fun ε => ENNReal.ofReal (f ε)) := by
  obtain ⟨D, hD⟩ := hH.2.2
  have hone : gevMixedClass (Finset.univ : Finset ι) fun _ => 1 := by
    refine ⟨fun S _ => if S = ∅ then 1 else 0, by simp, fun S _ => ⟨continuous_const, fun x => ?_⟩,
      fun S _ j _ _ x => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · simpa using hasDerivAt_const (x j) (if S = ∅ then (1 : ℝ) else 0)
  obtain ⟨f, hfc, hf0, hf⟩ := gev_box_integral (gevExponent_continuous hH hD)
    (fun S hS => gevExponent_nonneg hD hS) (gevExponent_hasDerivAt hD) Finset.univ _ hone
  refine ⟨f, hfc, hf0, ?_⟩
  have hF : (fun y : ι → ℝ => 1 * exp (gevExponent D ∅ y)) = gevCDF H := by
    funext y
    rw [one_mul, gevExponent_empty hD]
  have hbox : ∀ a b : ι → ℝ, (∀ k, a k ≤ b k) →
      (volume.withDensity fun ε => ENNReal.ofReal (f ε)) (Set.pi univ fun k => Ioc (a k) (b k)) =
        ENNReal.ofReal (gevCornerSum Finset.univ a b (gevCDF H) 0) := by
    intro a b hab
    have h := (hf a b hab 0).2
    rw [hF, lmarginal_univ] at h
    rw [withDensity_apply _ (MeasurableSet.univ_pi fun k => measurableSet_Ioc), ← h, volume_pi,
      Measure.restrict_pi_pi]
  have hI := gev_measure_Iic_of_boxes hH hbox
  exact ⟨⟨gev_measure_univ_of_Iic hH.1 hI⟩, hI⟩

/-- A law on `ι → ℝ` is determined by its joint CDF, so the generalised extreme value law with
generator `H` is unique. -/
theorem gevLaw_unique [Finite ι] {H : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)} (hμ : gevLaw H μ)
    (hν : gevLaw H ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  have := Fintype.ofFinite ι
  have hspan : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
    ⟨fun n : ℕ => Iic (n : ℝ), fun n => mem_range_self _, by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hn⟩⟩
  have hgen := generateFrom_eq_pi (ι := ι) (C := fun _ => range (Iic : ℝ → Set ℝ))
    (fun _ => by rw [← borel_eq_generateFrom_Iic]; exact (BorelSpace.measurable_eq (α := ℝ)).symm)
    fun _ => hspan
  refine ext_of_generate_finite _ hgen.symm (IsPiSystem.pi fun _ => isPiSystem_Iic) ?_ (by simp)
  rintro _ ⟨s, hs, rfl⟩
  choose ε hε using fun k => hs k (mem_univ k)
  have hs' : s = fun k => Iic (ε k) := funext fun k => (hε k).symm
  rw [hs', hμ.2, hν.2]

/-- **Theorem 1**, law part: for every generator satisfying (i)–(iii) there is exactly one
probability law on `ι → ℝ` with the CDF (B.4). -/
theorem mcfadden_gevLaw_existsUnique [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) : ∃! μ : Measure (ι → ℝ), gevLaw H μ := by
  have := Fintype.ofFinite ι
  obtain ⟨f, -, -, hf⟩ := gevLaw_exists_density hH
  exact ⟨_, hf, fun ν hν => gevLaw_unique hν hf⟩

/-- Every generalised extreme value law is absolutely continuous. -/
theorem gevLaw_absolutelyContinuous [Fintype ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) : μ ≪ volume := by
  obtain ⟨f, -, -, hf⟩ := gevLaw_exists_density hH
  rw [gevLaw_unique hμ hf]
  exact withDensity_absolutelyContinuous _ _

end Feenstra.DiscreteChoice
