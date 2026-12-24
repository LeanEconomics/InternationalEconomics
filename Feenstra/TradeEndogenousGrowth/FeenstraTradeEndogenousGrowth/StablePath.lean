/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTradeEndogenousGrowth.GrowthPathsSolved
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A path converging to a rest point (tool for Feenstra, Ch. 10, pp. 354–357)

An existence lemma for three-dimensional systems with two unstable directions `x`, `y` and one
decaying, predetermined direction `u`:
`ẋ = λx + f(x, y, u)`, `ẏ = μy + g(x, y, u)`, `u̇ = −u h(x, y, u)`, `u(a) = 1`.
If `f`, `g` vanish at the origin and have Lipschitz constants at most `λ/2`, `μ/2` on the box
`|x|, |y| ≤ 1`, `0 ≤ u ≤ 1`, and `h ≥ m > 0` there with Lipschitz constant at most `m/2`, then there
is a solution on `t > a` that stays in the box and tends to the origin (`stablePath_exists`).

The proof is the Lyapunov–Perron argument: `x` and `y` must be the present values
`−∫_t^∞ e^{−λ(τ−t)} f dτ`, `−∫_t^∞ e^{−μ(τ−t)} g dτ` (`growthPathsValue`), `u` is
`exp(−∫ₐᵗ h)`, and this map is a contraction on the bounded continuous paths dominated by
`e^{−m(t−a)}`.
-/

namespace Feenstra.TradeEndogenousGrowth

open Real Set Filter Topology MeasureTheory BoundedContinuousFunction

/-- Discounted bounded continuous streams are integrable. -/
theorem stablePath_integrable {p : ℝ → ℝ} {lam C : ℝ} (hlam : 0 < lam) (hp : Continuous p)
    (hC : ∀ t, |p t| ≤ C) (a : ℝ) :
    IntegrableOn (fun τ => Real.exp (-(lam * τ)) * p τ) (Ioi a) := by
  have h1 : IntegrableOn (fun τ => Real.exp (-lam * τ) * C) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (by linarith) a).mul_const C
  refine Integrable.mono' h1 (by fun_prop) (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
  exact mul_le_mul_of_nonneg_left (hC τ) (Real.exp_pos _).le

/-- A stream bounded by `C` from `t` on has present value at most `C/λ` at `t`. -/
theorem stablePath_value_le {p : ℝ → ℝ} {lam C t : ℝ} (hlam : 0 < lam)
    (hC : ∀ τ, t < τ → |p τ| ≤ C) :
    |growthPathsValue (fun τ => lam * τ) p t| ≤ C / lam := by
  have h1 : IntegrableOn (fun τ => Real.exp (-lam * τ) * (Real.exp (lam * t) * C)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (by linarith) t).mul_const _
  have h2 : ∫ τ in Ioi t, Real.exp (-lam * τ) * (Real.exp (lam * t) * C) = C / lam := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith)]
    have : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    rw [show -(lam * t) = -lam * t by ring]
    linear_combination C * this
  rw [← h2, ← Real.norm_eq_abs]
  unfold growthPathsValue
  refine norm_integral_le_of_norm_le h1 ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show -(lam * τ - lam * t) = -lam * τ + lam * t by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC τ hτ) (Real.exp_pos _).le)
    (Real.exp_pos _).le

/-- Present values of bounded continuous streams satisfy `V̇ = λV − p` at every date. -/
theorem stablePath_value_hasDerivAt {p : ℝ → ℝ} {lam C : ℝ} (hlam : 0 < lam) (hp : Continuous p)
    (hC : ∀ t, |p t| ≤ C) (t : ℝ) :
    HasDerivAt (growthPathsValue (fun τ => lam * τ) p)
      (lam * growthPathsValue (fun τ => lam * τ) p t - p t) t :=
  growthPathsValue_hasDerivAt (sub_one_lt t) (stablePath_integrable hlam hp hC _)
    (by simpa using (hasDerivAt_id' t).const_mul lam) hp.continuousAt

/-- Two streams that differ by at most `C` have present values that differ by at most `C/λ`. -/
theorem stablePath_value_sub_le {p q : ℝ → ℝ} {lam C Cp Cq : ℝ} (hlam : 0 < lam)
    (hp : Continuous p) (hq : Continuous q) (hCp : ∀ t, |p t| ≤ Cp) (hCq : ∀ t, |q t| ≤ Cq)
    (hC : ∀ τ, |p τ - q τ| ≤ C) (t : ℝ) :
    |growthPathsValue (fun τ => lam * τ) p t - growthPathsValue (fun τ => lam * τ) q t| ≤
      C / lam := by
  have e : growthPathsValue (fun τ => lam * τ) p t - growthPathsValue (fun τ => lam * τ) q t =
      growthPathsValue (fun τ => lam * τ) (fun τ => p τ - q τ) t := by
    have hi : ∀ r : ℝ → ℝ, IntegrableOn (fun τ => Real.exp (-(lam * τ)) * r τ) (Ioi t) →
        IntegrableOn (fun τ => Real.exp (-(lam * τ - lam * t)) * r τ) (Ioi t) := by
      intro r hr
      refine (hr.const_mul (Real.exp (lam * t))).congr (Eventually.of_forall fun τ => ?_)
      simp only
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    unfold growthPathsValue
    rw [← integral_sub (hi p (stablePath_integrable hlam hp hCp t))
      (hi q (stablePath_integrable hlam hq hCq t))]
    congr 1
    funext τ
    ring
  rw [e]
  exact stablePath_value_le hlam fun τ _ => hC τ

/-- `|e^{−A} − e^{−B}| ≤ d/2` when `A, B ≥ mT` and `|A − B| ≤ (m/2)Td`. -/
theorem stablePath_exp_sub_le {A B m T d : ℝ} (hA : m * T ≤ A) (hB : m * T ≤ B) (hd : 0 ≤ d)
    (hAB : |A - B| ≤ m / 2 * d * T) : |Real.exp (-A) - Real.exp (-B)| ≤ d / 2 := by
  wlog h : A ≤ B generalizing A B
  · rw [abs_sub_comm]
    exact this hB hA (by rwa [abs_sub_comm]) (le_of_not_ge h)
  have h1 : Real.exp (-B) ≤ Real.exp (-A) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith)]
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hAB
  have h2 : Real.exp (-A) - Real.exp (-B) ≤ Real.exp (-A) * (B - A) := by
    have h3 : Real.exp (-B) = Real.exp (-A) * Real.exp (-(B - A)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 := Real.add_one_le_exp (-(B - A))
    rw [h3]
    nlinarith [Real.exp_pos (-A)]
  have h5 : Real.exp (-A) ≤ Real.exp (-(m * T)) := Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (-(m * T)) * (m * T) ≤ 1 := by
    have h7 := Real.add_one_le_exp (m * T)
    have h8 : Real.exp (-(m * T)) * Real.exp (m * T) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(m * T))]
  calc Real.exp (-A) - Real.exp (-B) ≤ Real.exp (-A) * (B - A) := h2
    _ ≤ Real.exp (-(m * T)) * (m / 2 * d * T) :=
        mul_le_mul h5 hAB (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-(m * T)) * (m * T) * (d / 2) := by ring
    _ ≤ 1 * (d / 2) := mul_le_mul_of_nonneg_right h6 (by linarith)
    _ = d / 2 := one_mul _

/-- The Lyapunov–Perron map: present values in the two unstable directions, the solution of
`u̇ = −uh`, `u(a) = 1`, in the decaying one (constant before `a`). -/
noncomputable def stablePathMap (lam mu a : ℝ) (f g h : ℝ × ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  (-growthPathsValue (fun τ => lam * τ) (fun τ => f (z τ)) t,
    -growthPathsValue (fun τ => mu * τ) (fun τ => g (z τ)) t,
    Real.exp (-∫ τ in a..max t a, h (z τ)))

/-- **Existence of a converging path.** The system `ẋ = λx + f`, `ẏ = μy + g`, `u̇ = −uh` with
`f`, `g` zero at the origin and small Lipschitz constants on the box `‖z‖ ≤ 1`, `u ≥ 0`, and
`h ≥ m > 0` there, has a solution on `t > a` that stays in the box and tends to the origin. -/
theorem stablePath_exists {lam mu m : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hm : 0 < m) (a : ℝ)
    {f g h : ℝ × ℝ × ℝ → ℝ} (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : ∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
      |f z - f z'| ≤ lam / 2 * ‖z - z'‖)
    (hg : ∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
      |g z - g z'| ≤ mu / 2 * ‖z - z'‖)
    (hh : ∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
      |h z - h z'| ≤ m / 2 * ‖z - z'‖)
    (hhm : ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → m ≤ h z) :
    ∃ x y u : ℝ → ℝ, Continuous x ∧ Continuous y ∧ Continuous u ∧
      (∀ t, |x t| ≤ 1) ∧ (∀ t, |y t| ≤ 1) ∧ (∀ t, 0 < u t) ∧ (∀ t, u t ≤ 1) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ t, HasDerivAt x (lam * x t + f (x t, y t, u t)) t) ∧
      (∀ t, HasDerivAt y (mu * y t + g (x t, y t, u t)) t) ∧
      ∀ t, a < t → HasDerivAt u (-(u t * h (x t, y t, u t))) t := by
  set φ : ℝ → ℝ := fun t => Real.exp (-(m * (max t a - a))) with hφ
  have hφ1 : ∀ t, φ t ≤ 1 := fun t => by
    have : a ≤ max t a := le_max_right _ _
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hm.le (by linarith)))
  have hφa : ∀ s t, s ≤ t → φ t ≤ φ s := fun s t hst => by
    have : max s a ≤ max t a := max_le_max_right a hst
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hm.le))
  set S : Set (ℝ →ᵇ ℝ × ℝ × ℝ) := {z | ∀ t, ‖z t‖ ≤ φ t ∧ 0 ≤ (z t).2.2} with hS
  have hSclosed : IsClosed S := by
    have : S = ⋂ t, {z : ℝ →ᵇ ℝ × ℝ × ℝ | ‖z t‖ ≤ φ t ∧ 0 ≤ (z t).2.2} := by
      ext z; simp [hS]
    rw [this]
    refine isClosed_iInter fun t => ?_
    have hc : Continuous fun z : ℝ →ᵇ ℝ × ℝ × ℝ => z t := continuous_eval_const t
    exact (isClosed_le hc.norm continuous_const).inter
      (isClosed_le continuous_const hc.snd.snd)
  -- bounds on the box
  have hbd : ∀ (k : ℝ × ℝ × ℝ → ℝ) (c : ℝ), 0 < c → k 0 = 0 →
      (∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
        |k z - k z'| ≤ c / 2 * ‖z - z'‖) → ∀ z ∈ S, ∀ t, |k (z t)| ≤ c / 2 * φ t := by
    intro k c hc hk0 hk z hz t
    have h1 := hk (z t) 0 ((hz t).1.trans (hφ1 t)) (hz t).2 (by simp) (by simp)
    rw [hk0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hz t).1 (by positivity))
  have hbd1 : ∀ (k : ℝ × ℝ × ℝ → ℝ) (c : ℝ), 0 < c → k 0 = 0 →
      (∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
        |k z - k z'| ≤ c / 2 * ‖z - z'‖) → ∀ z ∈ S, ∀ t, |k (z t)| ≤ c / 2 := by
    intro k c hc hk0 hk z hz t
    refine (hbd k c hc hk0 hk z hz t).trans ?_
    have := mul_le_mul_of_nonneg_left (hφ1 t) (by positivity : 0 ≤ c / 2)
    linarith
  -- the discounted components
  have hV : ∀ (k : ℝ × ℝ × ℝ → ℝ) (c : ℝ), 0 < c → k 0 = 0 →
      (∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
        |k z - k z'| ≤ c / 2 * ‖z - z'‖) → ∀ z ∈ S, ∀ t,
      |growthPathsValue (fun τ => c * τ) (fun τ => k (z τ)) t| ≤ φ t := by
    intro k c hc hk0 hk z hz t
    have h1 : |growthPathsValue (fun τ => c * τ) (fun τ => k (z τ)) t| ≤ (c / 2 * φ t) / c :=
      stablePath_value_le hc fun τ hτ => (hbd k c hc hk0 hk z hz τ).trans
        (mul_le_mul_of_nonneg_left (hφa t τ hτ.le) (by positivity))
    have h2 : (c / 2 * φ t) / c = φ t / 2 := by field_simp
    have h3 : 0 < φ t := Real.exp_pos _
    linarith
  -- the cumulated decay rate
  have hzh : ∀ z ∈ S, Continuous fun τ => h (z τ) := fun z _ => hhc.comp z.continuous
  have hI : ∀ z ∈ S, ∀ t, m * (max t a - a) ≤ ∫ τ in a..max t a, h (z τ) := by
    intro z hz t
    have h1 := intervalIntegral.integral_mono_on (le_max_right t a)
      (continuous_const.intervalIntegrable (μ := volume) a (max t a))
      ((hzh z hz).intervalIntegrable a (max t a))
      (fun τ _ => hhm (z τ) ((hz τ).1.trans (hφ1 τ)) (hz τ).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hcont : ∀ z ∈ S, Continuous (stablePathMap lam mu a f g h z) := by
    intro z hz
    have c1 : Continuous (growthPathsValue (fun τ => lam * τ) (fun τ => f (z τ))) :=
      continuous_iff_continuousAt.2 fun t => (stablePath_value_hasDerivAt hlam
        (hfc.comp z.continuous) (hbd1 f lam hlam hf0 hf z hz) t).continuousAt
    have c2 : Continuous (growthPathsValue (fun τ => mu * τ) (fun τ => g (z τ))) :=
      continuous_iff_continuousAt.2 fun t => (stablePath_value_hasDerivAt hmu
        (hgc.comp z.continuous) (hbd1 g mu hmu hg0 hg z hz) t).continuousAt
    have c3 : Continuous fun t => ∫ τ in a..max t a, h (z τ) :=
      (intervalIntegral.continuous_primitive
        (fun b c => (hzh z hz).intervalIntegrable b c) a).comp (continuous_id.max continuous_const)
    exact c1.neg.prodMk (c2.neg.prodMk c3.neg.rexp)
  have hnorm : ∀ z ∈ S, ∀ t, ‖stablePathMap lam mu a f g h z t‖ ≤ φ t := by
    intro z hz t
    unfold stablePathMap
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · rw [norm_neg]; exact hV f lam hlam hf0 hf z hz t
    · rw [norm_neg]; exact hV g mu hmu hg0 hg z hz t
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (neg_le_neg (hI z hz t))
  let T : S → S := fun z => ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (stablePathMap lam mu a f g h z) (hcont z z.2) 1 fun t => (hnorm z z.2 t).trans (hφ1 t),
    fun t => ⟨hnorm z z.2 t, (Real.exp_pos _).le⟩⟩
  have hTv : ∀ (z : S) t, (T z).1 t = stablePathMap lam mu a f g h z.1 t := fun _ _ => rfl
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    have hd0 : 0 ≤ dist z z' := dist_nonneg
    have hzz : ∀ t, ‖z.1 t - z'.1 t‖ ≤ dist z z' := fun t => by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist t
    have hk : ∀ (k : ℝ × ℝ × ℝ → ℝ) (c : ℝ), 0 < c →
        (∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
          |k z - k z'| ≤ c / 2 * ‖z - z'‖) →
        ∀ t, |k (z.1 t) - k (z'.1 t)| ≤ c / 2 * dist z z' := fun k c hc hk t =>
      (hk _ _ ((z.2 t).1.trans (hφ1 t)) (z.2 t).2 ((z'.2 t).1.trans (hφ1 t)) (z'.2 t).2).trans
        (mul_le_mul_of_nonneg_left (hzz t) (by positivity))
    have hk2 : ∀ (k : ℝ × ℝ × ℝ → ℝ) (c : ℝ), 0 < c → Continuous k → k 0 = 0 →
        (∀ z z' : ℝ × ℝ × ℝ, ‖z‖ ≤ 1 → 0 ≤ z.2.2 → ‖z'‖ ≤ 1 → 0 ≤ z'.2.2 →
          |k z - k z'| ≤ c / 2 * ‖z - z'‖) →
        ∀ t, |growthPathsValue (fun τ => c * τ) (fun τ => k (z.1 τ)) t -
          growthPathsValue (fun τ => c * τ) (fun τ => k (z'.1 τ)) t| ≤ dist z z' / 2 := by
      intro k c hc hkc hk0 hkl t
      have h1 := stablePath_value_sub_le hc (hkc.comp z.1.continuous) (hkc.comp z'.1.continuous)
        (hbd1 k c hc hk0 hkl z.1 z.2) (hbd1 k c hc hk0 hkl z'.1 z'.2) (hk k c hc hkl) t
      have h2 : c / 2 * dist z z' / c = dist z z' / 2 := by field_simp
      rw [← h2]
      exact h1
    have hgoal : dist (T z).1 (T z').1 ≤ dist z z' / 2 := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
      rw [hTv, hTv, dist_eq_norm]
      unfold stablePathMap
      refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
      · have := hk2 f lam hlam hfc hf0 hf t
        rw [abs_sub_comm] at this
        simpa [Real.norm_eq_abs, neg_add_eq_sub] using this
      · have := hk2 g mu hmu hgc hg0 hg t
        rw [abs_sub_comm] at this
        simpa [Real.norm_eq_abs, neg_add_eq_sub] using this
      · refine stablePath_exp_sub_le (m := m) (T := max t a - a) (hI z.1 z.2 t) (hI z'.1 z'.2 t)
          hd0 ?_
        rw [← intervalIntegral.integral_sub ((hzh z.1 z.2).intervalIntegrable _ _)
          ((hzh z'.1 z'.2).intervalIntegrable _ _)]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := max t a)
          (f := fun τ => h (z.1 τ) - h (z'.1 τ)) (C := m / 2 * dist z z')
          (fun τ _ => hk h m hm hh τ)
        rwa [abs_of_nonneg (sub_nonneg.2 (le_max_right t a))] at h1
    calc dist (T z) (T z') = dist (T z).1 (T z').1 := rfl
      _ ≤ dist z z' / 2 := hgoal
      _ = ((1 / 2 : NNReal) : ℝ) * dist z z' := by push_cast; ring
  have : CompleteSpace S := hSclosed.completeSpace_coe
  have : Nonempty S := ⟨⟨0, fun t => ⟨by simpa using (Real.exp_pos _).le, by simp⟩⟩⟩
  set z : S := ContractingWith.fixedPoint T hT with hz
  have hfix : ∀ t, z.1 t = stablePathMap lam mu a f g h z.1 t := fun t => by
    rw [← hTv, show T z = z from hT.fixedPoint_isFixedPt]
  have e1 : ∀ t, (z.1 t).1 = -growthPathsValue (fun τ => lam * τ) (fun τ => f (z.1 τ)) t :=
    fun t => congrArg Prod.fst (hfix t)
  have e2 : ∀ t, (z.1 t).2.1 = -growthPathsValue (fun τ => mu * τ) (fun τ => g (z.1 τ)) t :=
    fun t => congrArg (fun p => p.2.1) (hfix t)
  have e3 : ∀ t, (z.1 t).2.2 = Real.exp (-∫ τ in a..max t a, h (z.1 τ)) :=
    fun t => congrArg (fun p => p.2.2) (hfix t)
  have hn : ∀ t, |(z.1 t).1| ≤ φ t ∧ |(z.1 t).2.1| ≤ φ t ∧ |(z.1 t).2.2| ≤ φ t := fun t => by
    have h1 := norm_prod_le_iff.1 (z.2 t).1
    exact ⟨h1.1, norm_prod_le_iff.1 h1.2⟩
  have hφ0 : Tendsto φ atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    refine Tendsto.const_mul_atTop hm ?_
    exact tendsto_atTop_add_const_right _ (-a) (tendsto_atTop_mono (fun t => le_max_left t a)
      tendsto_id)
  refine ⟨fun t => (z.1 t).1, fun t => (z.1 t).2.1, fun t => (z.1 t).2.2,
    z.1.continuous.fst, z.1.continuous.snd.fst, z.1.continuous.snd.snd,
    fun t => (hn t).1.trans (hφ1 t), fun t => (hn t).2.1.trans (hφ1 t),
    fun t => by simp only [e3 t]; exact Real.exp_pos _,
    fun t => (le_abs_self _).trans ((hn t).2.2.trans (hφ1 t)),
    squeeze_zero_norm (fun t => (hn t).1) hφ0, squeeze_zero_norm (fun t => (hn t).2.1) hφ0,
    squeeze_zero_norm (fun t => (hn t).2.2) hφ0, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · have hd := (stablePath_value_hasDerivAt hlam (hfc.comp z.1.continuous)
      (hbd1 f lam hlam hf0 hf z.1 z.2) t).neg
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall e1)).congr_deriv ?_
    change -(lam * growthPathsValue (fun τ => lam * τ) (fun τ => f (z.1 τ)) t - f (z.1 t)) =
      lam * (z.1 t).1 + f (z.1 t)
    rw [e1 t]
    ring
  · have hd := (stablePath_value_hasDerivAt hmu (hgc.comp z.1.continuous)
      (hbd1 g mu hmu hg0 hg z.1 z.2) t).neg
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall e2)).congr_deriv ?_
    change -(mu * growthPathsValue (fun τ => mu * τ) (fun τ => g (z.1 τ)) t - g (z.1 t)) =
      mu * (z.1 t).2.1 + g (z.1 t)
    rw [e2 t]
    ring
  · have hc := hzh z.1 z.2
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg.exp
    have hev : (fun t => (z.1 t).2.2) =ᶠ[𝓝 t] fun t => Real.exp (-∫ τ in a..t, h (z.1 τ)) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [e3 s, max_eq_left hs.le]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    change Real.exp (-∫ τ in a..t, h (z.1 τ)) * -h (z.1 t) = -((z.1 t).2.2 * h (z.1 t))
    rw [e3 t, max_eq_left ht.le]
    ring

end Feenstra.TradeEndogenousGrowth
