/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraPoliticalEconomy.ProblemsP1
import FeenstraTariffsDumping.MonotonePaths

/-!
# Problems 9.1–9.3 with the solution paths solved (Feenstra, Chapter 9, pp. 335–336)

`problem_9_1` takes labour demand as differentiable, and `problem_9_2`, `problem_9_3` take the
tariffs `t_o(λ)`, `t_u(λ)` of organised and unorganised industries as differentiable. Here this is
proved from the equations that define them.

* Problem 9.1: `problem_9_1_solved` (no hypothesis on `L(p)` beyond `p f′(L(p)) = 1`),
  `problem_9_1_exists` (labour demand constructed), instance `problem_9_1_exists_instance`.
* `lobbyTariffOrganised_differentiableAt`: `t_o(λ)` is differentiable under the government's
  second-order condition `(1 − λ) y′ + (α + λ) m′ < 0` on an open interval of tariffs;
  `lobbyTariffUnorganised_differentiableAt`: `t_u(λ)` is differentiable with no such condition.
* Problems 9.2 and 9.3: `problem_9_2_solved`, `problem_9_3_solved`, `problems_9_2_9_3_exists` (from
  one pair of tariffs), instance `problems_9_2_9_3_exists_instance`.
-/

namespace Feenstra.PoliticalEconomy

open Filter Topology Set

/-- Feenstra, Problem 9.1, p. 336, labour demand solved: if `p f′(L(p)) = 1` on an open convex set
of positive prices and `f″ < 0`, then labour demand is differentiable, `L′(p) = −f′(L)/(p f″(L)) >
0`, output has `y′(p) = −f′(L)²/(p f″(L)) > 0`, and the return `π(p)` is convex. No regularity of
`L` is assumed. -/
theorem problem_9_1_solved {f f' f'' Lsel : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hDpos : ∀ p ∈ D, 0 < p) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hneg : ∀ x, f'' x < 0)
    (hfoc : ∀ p ∈ D, p * f' (Lsel p) = 1) :
    (∀ p ∈ D, HasDerivAt Lsel (-f' (Lsel p) / (p * f'' (Lsel p))) p ∧
      0 < -f' (Lsel p) / (p * f'' (Lsel p))) ∧
    (∀ p ∈ D, HasDerivAt (fun q => f (Lsel q)) (-f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) p ∧
      0 < -f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) ∧
      ConvexOn ℝ D (fun q => q * f (Lsel q) - Lsel q) := by
  have hanti : StrictAntiOn f' univ :=
    TariffsDumping.strictAntiOn_of_hasDerivAt_neg convex_univ (fun x _ => hf' x) fun x _ => hneg x
  have hval : ∀ p ∈ D, f' (Lsel p) = p⁻¹ := fun p hp =>
    eq_inv_of_mul_eq_one_right (hfoc p hp)
  have hL : ∀ p ∈ D, HasDerivAt Lsel (-f' (Lsel p) / (p * f'' (Lsel p))) p := by
    intro p hp
    have hp0 := (hDpos p hp).ne'
    have hn := (hneg (Lsel p)).ne
    have h := TwoSectorModels.separablePath_hasDerivAt_of_strictAntiOn (x := Lsel)
      (s := fun q => q⁻¹) univ_mem hanti (Eventually.of_forall fun _ => mem_univ _)
      ((hDo.eventually_mem hp).mono hval) (hf' (Lsel p)) (hasDerivAt_inv hp0) hn
    refine h.congr_deriv ?_
    rw [hval p hp]
    field_simp
  refine ⟨fun p hp => ⟨hL p hp, ?_⟩, problem_9_1 hD hDo hDpos hf hf' hneg
    (fun p hp => (hL p hp).differentiableAt) hfoc⟩
  rw [hval p hp]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.2 (hDpos p hp)))
    (mul_neg_of_pos_of_neg (hDpos p hp) (hneg _))

/-- Feenstra, Problem 9.1, p. 336, existence form: if at each price in `D` some labour input
satisfies `p f′(L) = 1`, there is exactly one labour demand function on `D`, and it has all the
properties of `problem_9_1_solved`. -/
theorem problem_9_1_exists {f f' f'' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hDo : IsOpen D)
    (hDpos : ∀ p ∈ D, 0 < p) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hneg : ∀ x, f'' x < 0)
    (hex : ∀ p ∈ D, ∃ x, p * f' x = 1) :
    ∃ Lsel : ℝ → ℝ, (∀ p ∈ D, ∀ x, p * f' x = 1 ↔ x = Lsel p) ∧
      (∀ p ∈ D, DifferentiableAt ℝ Lsel p) ∧
      (∀ p ∈ D, HasDerivAt (fun q => f (Lsel q)) (-f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) p ∧
        0 < -f' (Lsel p) ^ 2 / (p * f'' (Lsel p))) ∧
      ConvexOn ℝ D (fun q => q * f (Lsel q) - Lsel q) := by
  choose! Lsel hLsel using hex
  have hanti : StrictAntiOn f' univ :=
    TariffsDumping.strictAntiOn_of_hasDerivAt_neg convex_univ (fun x _ => hf' x) fun x _ => hneg x
  obtain ⟨h1, h2, h3⟩ := problem_9_1_solved hD hDo hDpos hf hf' hneg hLsel
  refine ⟨Lsel, fun p hp x => ⟨fun hx => ?_, fun hx => hx ▸ hLsel p hp⟩,
    fun p hp => (h1 p hp).1.differentiableAt, h2, h3⟩
  exact hanti.injOn (mem_univ _) (mem_univ _)
    (mul_left_cancel₀ (hDpos p hp).ne' (hx.trans (hLsel p hp).symm))

/-- Non-vacuity of `problem_9_1_exists`: `f(L) = L − L²/2` on prices `p > 1`. -/
theorem problem_9_1_exists_instance :
    ∃ Lsel : ℝ → ℝ, (∀ p ∈ Ioi (1 : ℝ), ∀ x, p * (1 - x) = 1 ↔ x = Lsel p) ∧
      (∀ p ∈ Ioi (1 : ℝ), DifferentiableAt ℝ Lsel p) ∧
      ConvexOn ℝ (Ioi 1) (fun q => q * (Lsel q - Lsel q ^ 2 / 2) - Lsel q) := by
  obtain ⟨Lsel, h1, h2, -, h3⟩ := problem_9_1_exists (f := fun x => x - x ^ 2 / 2)
    (f' := fun x => 1 - x) (f'' := fun _ => -1) (convex_Ioi 1) isOpen_Ioi
    (fun p hp => lt_trans one_pos hp)
    (fun x => ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num))
    (fun x => (hasDerivAt_id' x).const_sub 1) (fun _ => by norm_num)
    (fun p hp => ⟨1 - p⁻¹, by
      have hp0 : p ≠ 0 := (lt_trans one_pos hp).ne'
      field_simp
      ring⟩)
  exact ⟨Lsel, h1, h2, h3⟩

/-- The tariff equation `t = −((δ − λ)/(α + λ)) y(1 + t)/m′` of Problem 9.2, cleared of
denominators: `(α + λ) m′ t + (δ − λ) y(1 + t) = 0`. -/
theorem lobbyTariff_iff {δ α μ m₁ t Y : ℝ} (hA : α + μ ≠ 0) (hm : m₁ ≠ 0) :
    t = -((δ - μ) / (α + μ)) * Y / m₁ ↔ (α + μ) * m₁ * t + (δ - μ) * Y = 0 := by
  rw [eq_div_iff hm, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hA]
  constructor <;> intro h <;> linarith

/-- The derivative of the cleared tariff equation in the tariff. -/
theorem lobbyTariff_partial {y : ℝ → ℝ} {y' δ α μ m₁ t : ℝ} (hy : HasDerivAt y y' (1 + t)) :
    HasDerivAt (fun q => (α + μ) * m₁ * q + (δ - μ) * y (1 + q))
      ((α + μ) * m₁ + (δ - μ) * y') t :=
  (((hasDerivAt_id' t).const_mul ((α + μ) * m₁)).fun_add
    ((hy.comp_const_add 1 t).const_mul (δ - μ))).congr_deriv (by ring)

/-- A path of tariffs solving the equation of Problem 9.2 is differentiable where the cleared
equation is strictly decreasing in the tariff on a neighbourhood `T`. -/
theorem lobbyTariff_differentiableAt {y tP : ℝ → ℝ} {T : Set ℝ} {δ α m₁ lam₀ y' : ℝ}
    (hA : 0 < α + lam₀) (hm : m₁ < 0) (hT : T ∈ 𝓝 (tP lam₀)) (hmem : ∀ᶠ μ in 𝓝 lam₀, tP μ ∈ T)
    (hanti : ∀ᶠ μ in 𝓝 lam₀, StrictAntiOn (fun q => (α + μ) * m₁ * q + (δ - μ) * y (1 + q)) T)
    (hy : HasDerivAt y y' (1 + tP lam₀)) (hD : (α + lam₀) * m₁ + (δ - lam₀) * y' ≠ 0)
    (hsol : ∀ᶠ μ in 𝓝 lam₀, tP μ = -((δ - μ) / (α + μ)) * y (1 + tP μ) / m₁) :
    DifferentiableAt ℝ tP lam₀ := by
  have hpos : ∀ᶠ μ in 𝓝 lam₀, 0 < α + μ :=
    (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hA)
  have hy2 : DifferentiableAt ℝ (fun v : ℝ × ℝ => y (1 + v.2)) (lam₀, tP lam₀) :=
    DifferentiableAt.comp (g := y) (f := fun v : ℝ × ℝ => 1 + v.2) (lam₀, tP lam₀)
      hy.differentiableAt (differentiableAt_snd.const_add 1)
  have hF : DifferentiableAt ℝ
      (fun v : ℝ × ℝ => (α + v.1) * m₁ * v.2 + (δ - v.1) * y (1 + v.2)) (lam₀, tP lam₀) :=
    (((differentiableAt_fst.const_add α).mul_const m₁).fun_mul differentiableAt_snd).fun_add
      ((differentiableAt_fst.const_sub δ).fun_mul hy2)
  have ha : HasDerivAt (fun μ => (α + μ) * m₁ * tP lam₀ + (δ - μ) * y (1 + tP lam₀))
      (m₁ * tP lam₀ - y (1 + tP lam₀)) lam₀ :=
    (((((hasDerivAt_id' lam₀).const_add α).mul_const m₁).mul_const (tP lam₀)).fun_add
      (((hasDerivAt_id' lam₀).const_sub δ).mul_const (y (1 + tP lam₀)))).congr_deriv (by ring)
  refine (TwoSectorModels.scalarPath_hasDerivAt_of_strictAntiOn
    (F := fun v : ℝ × ℝ => (α + v.1) * m₁ * v.2 + (δ - v.1) * y (1 + v.2)) hT hanti
    (fun q _ => ?_) hmem ?_ hF ha (lobbyTariff_partial hy) hD).differentiableAt
  · exact (((continuousAt_const.add continuousAt_id).mul continuousAt_const).mul
      continuousAt_const).add ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
  · filter_upwards [hsol, hpos] with μ h1 h2
    exact (lobbyTariff_iff h2.ne' hm.ne).1 h1

/-- Feenstra, Problem 9.2, p. 336: the tariff `t_o(λ)` of organised industries, solving
`t = −((1 − λ)/(α + λ)) y(1 + t)/m′`, is differentiable if the government's second-order condition
`(1 − λ) y′(1 + t) + (α + λ) m′ < 0` holds for tariffs in an open interval `T` that contains the
path and for `λ` near `λ₀`. -/
theorem lobbyTariffOrganised_differentiableAt {y yd tO : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ : ℝ}
    (hm : m₁ < 0) (hA : 0 < α + lam₀) (hTo : IsOpen T) (hTc : Convex ℝ T)
    (hyd : ∀ t ∈ T, HasDerivAt y (yd (1 + t)) (1 + t))
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁) :
    DifferentiableAt ℝ tO lam₀ := by
  have hT0 := hO.self_of_nhds.1
  refine lobbyTariff_differentiableAt hA hm (hTo.mem_nhds hT0) (hO.mono fun _ h => h.1) ?_
    (hyd _ hT0) (by linarith [hsoc.self_of_nhds _ hT0]) (hO.mono fun _ h => h.2)
  filter_upwards [hsoc] with μ hμ
  exact TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
    (fun t ht => lobbyTariff_partial (hyd t ht)) fun t ht => by linarith [hμ t ht]

/-- The cleared tariff equation of an unorganised industry is strictly decreasing in the tariff
whenever output is nondecreasing in the price. -/
theorem lobbyTariffUnorganised_strictAnti {y : ℝ → ℝ} {m₁ α μ : ℝ} (hm : m₁ < 0)
    (hA : 0 < α + μ) (hμ : 0 < μ) (hy : Monotone y) :
    StrictAntiOn (fun q => (α + μ) * m₁ * q + (0 - μ) * y (1 + q)) univ := by
  intro a _ b _ hab
  have h1 : y (1 + a) ≤ y (1 + b) := hy (by linarith)
  have h2 : (α + μ) * m₁ * b < (α + μ) * m₁ * a :=
    mul_lt_mul_of_neg_left hab (mul_neg_of_pos_of_neg hA hm)
  have h3 := mul_le_mul_of_nonneg_left h1 hμ.le
  simp only
  linarith

/-- Feenstra, Problem 9.2, p. 336: the tariff `t_u(λ)` of unorganised industries, solving
`t = −((0 − λ)/(α + λ)) y(1 + t)/m′`, is differentiable; monotone output makes the second-order
condition automatic. -/
theorem lobbyTariffUnorganised_differentiableAt {y tU : ℝ → ℝ} {m₁ α lam₀ yu' : ℝ} (hm : m₁ < 0)
    (hA : 0 < α + lam₀) (hl0 : 0 < lam₀) (hy : Monotone y)
    (hyu : HasDerivAt y yu' (1 + tU lam₀))
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁) :
    DifferentiableAt ℝ tU lam₀ := by
  have hyu' : 0 ≤ yu' := hyu.deriv ▸ hy.deriv_nonneg
  refine lobbyTariff_differentiableAt hA hm univ_mem (Eventually.of_forall fun _ => mem_univ _) ?_
    hyu ?_ hU
  · filter_upwards [Ioi_mem_nhds hl0,
      (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hA)] with μ h1 h2
    exact lobbyTariffUnorganised_strictAnti hm h2 h1 hy
  · have h1 := mul_neg_of_pos_of_neg hA hm
    have h2 := mul_nonneg hl0.le hyu'
    exact (by linarith : (α + lam₀) * m₁ + (0 - lam₀) * yu' < 0).ne

/-- Feenstra, Problem 9.2, p. 336, tariffs solved: with `m′ = m₁ < 0` fixed, output nondecreasing
in the price and positive, `α ≥ 0`, `0 < λ₀ < 1`, and the second-order condition of the organised
industry on an open interval of tariffs, any solutions `t_o(λ)`, `t_u(λ)` of the tariff equations
are differentiable, with the closed forms of `problem_9_2` and `dt_o/dλ < dt_u/dλ`, `dt_o/dλ < 0`.
-/
theorem problem_9_2_solved {y yd tO tU : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ yu' : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y) (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hyd : ∀ t ∈ T, HasDerivAt y (yd (1 + t)) (1 + t))
    (hyu : HasDerivAt y yu' (1 + tU lam₀)) (hpo : 0 < y (1 + tO lam₀))
    (hpu : 0 < y (1 + tU lam₀))
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁) :
    ∃ to' tu' : ℝ, HasDerivAt tO to' lam₀ ∧ HasDerivAt tU tu' lam₀ ∧
      to' = (α + 1) * y (1 + tO lam₀) /
        ((α + lam₀) * ((α + lam₀) * m₁ + (1 - lam₀) * yd (1 + tO lam₀))) ∧
      tu' = α * y (1 + tU lam₀) / ((α + lam₀) * ((α + lam₀) * m₁ - lam₀ * yu')) ∧
      to' < tu' ∧ to' < 0 ∧ y (1 + tU lam₀) ≤ y (1 + tO lam₀) := by
  have hA : 0 < α + lam₀ := by linarith
  have hT0 := hO.self_of_nhds.1
  have hto := (lobbyTariffOrganised_differentiableAt hm hA hTo hTc hyd hsoc hO).hasDerivAt
  have htu := (lobbyTariffUnorganised_differentiableAt hm hA hl0 hy hyu hU).hasDerivAt
  exact ⟨_, _, hto, htu, problem_9_2 hm hα hl0 hl1 hy (hyd _ hT0) hyu
    ((hyd _ hT0).deriv ▸ hy.deriv_nonneg) (hyu.deriv ▸ hy.deriv_nonneg) hpo hpu hto htu
    (hO.mono fun _ h => h.2) hU (hsoc.self_of_nhds _ hT0)⟩

/-- Feenstra, Problem 9.3, p. 336, tariffs solved: under the hypotheses of `problem_9_2_solved` and
Hotelling's lemma `π′ = y` at the two prices, the gross benefit of organising
`ΔW(λ) = π(1 + t_o(λ)) − π(1 + t_u(λ))` is differentiable and strictly falls in `λ`. -/
theorem problem_9_3_solved {y yd tO tU π : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ yu' : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y) (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hyd : ∀ t ∈ T, HasDerivAt y (yd (1 + t)) (1 + t))
    (hyu : HasDerivAt y yu' (1 + tU lam₀)) (hpo : 0 < y (1 + tO lam₀))
    (hpu : 0 < y (1 + tU lam₀))
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁)
    (hU : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁)
    (hπo : HasDerivAt π (y (1 + tO lam₀)) (1 + tO lam₀))
    (hπu : HasDerivAt π (y (1 + tU lam₀)) (1 + tU lam₀)) :
    ∃ to' tu' : ℝ, HasDerivAt tO to' lam₀ ∧ HasDerivAt tU tu' lam₀ ∧
      HasDerivAt (lobbyGrossBenefit π tO tU)
        (y (1 + tO lam₀) * to' - y (1 + tU lam₀) * tu') lam₀ ∧
      y (1 + tO lam₀) * to' - y (1 + tU lam₀) * tu' < 0 := by
  obtain ⟨to', tu', hto, htu, -, -, -⟩ :=
    problem_9_2_solved hm hα hl0 hl1 hy hTo hTc hyd hyu hpo hpu hsoc hO hU
  have hT0 := hO.self_of_nhds.1
  exact ⟨to', tu', hto, htu, problem_9_3 hm hα hl0 hl1 hy (hyd _ hT0) hyu
    ((hyd _ hT0).deriv ▸ hy.deriv_nonneg) (hyu.deriv ▸ hy.deriv_nonneg) hpo hpu hto htu
    (hO.mono fun _ h => h.2) hU (hsoc.self_of_nhds _ hT0) hπo hπu⟩

/-- Feenstra, Problems 9.2 and 9.3, p. 336, existence form: let `τ_o`, `τ_u` solve the two tariff
equations at `λ₀`, with output differentiable, nondecreasing and positive at the two prices, and the
second-order condition of the organised industry on an open interval `T` containing `τ_o`. Then
tariff functions `t_o(λ)`, `t_u(λ)` solving the equations exist near `λ₀`, are differentiable with
`dt_o/dλ < dt_u/dλ` and `dt_o/dλ < 0`, and the gross benefit of organising falls in `λ`. -/
theorem problems_9_2_9_3_exists {y yd π : ℝ → ℝ} {T : Set ℝ} {m₁ α lam₀ τo τu : ℝ} (hm : m₁ < 0)
    (hα : 0 ≤ α) (hl0 : 0 < lam₀) (hl1 : lam₀ < 1) (hy : Monotone y) (hTo : IsOpen T)
    (hTc : Convex ℝ T) (hyd : ∀ q, HasDerivAt y (yd q) q) (hpo : 0 < y (1 + τo))
    (hpu : 0 < y (1 + τu)) (hTm : τo ∈ T)
    (hsoc : ∀ᶠ μ in 𝓝 lam₀, ∀ t ∈ T, (1 - μ) * yd (1 + t) + (α + μ) * m₁ < 0)
    (hO : τo = -((1 - lam₀) / (α + lam₀)) * y (1 + τo) / m₁)
    (hU : τu = -((0 - lam₀) / (α + lam₀)) * y (1 + τu) / m₁)
    (hπ : ∀ q, HasDerivAt π (y q) q) :
    ∃ (tO tU : ℝ → ℝ) (to' tu' W' : ℝ), tO lam₀ = τo ∧ tU lam₀ = τu ∧
      (∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁) ∧
      (∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁) ∧
      HasDerivAt tO to' lam₀ ∧ HasDerivAt tU tu' lam₀ ∧ to' < tu' ∧ to' < 0 ∧
      HasDerivAt (lobbyGrossBenefit π tO tU) W' lam₀ ∧ W' < 0 := by
  have hA : 0 < α + lam₀ := by linarith
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun q => (hyd q).continuousAt
  have hpos : ∀ᶠ μ in 𝓝 lam₀, 0 < α + μ :=
    (continuousAt_const.add continuousAt_id).eventually (Ioi_mem_nhds hA)
  obtain ⟨tO, hO0, hO1, -, -⟩ := TariffsDumping.antitonePath_exists
    (F := fun μ q => (α + μ) * m₁ * q + (1 - μ) * y (1 + q)) (D := fun _ => T) (t₀ := lam₀)
    (p₀ := τo)
    (hsoc.mono fun μ hμ => TariffsDumping.strictAntiOn_of_hasDerivAt_neg hTc
      (fun t _ => lobbyTariff_partial (hyd (1 + t))) fun t ht => by linarith [hμ t ht])
    (continuousAt_snd.eventually (hTo.mem_nhds hTm))
    (Eventually.of_forall fun μ => by fun_prop) (Eventually.of_forall fun q => by fun_prop)
    ((lobbyTariff_iff hA.ne' hm.ne).1 hO)
  obtain ⟨tU, hU0, hU1, -, -⟩ := TariffsDumping.antitonePath_exists
    (F := fun μ q => (α + μ) * m₁ * q + (0 - μ) * y (1 + q)) (D := fun _ => univ) (t₀ := lam₀)
    (p₀ := τu)
    (by
      filter_upwards [Ioi_mem_nhds hl0, hpos] with μ h1 h2
      exact lobbyTariffUnorganised_strictAnti hm h2 h1 hy)
    (Eventually.of_forall fun _ => mem_univ _)
    (Eventually.of_forall fun μ => by fun_prop) (Eventually.of_forall fun q => by fun_prop)
    ((lobbyTariff_iff hA.ne' hm.ne).1 hU)
  have hO2 : ∀ᶠ μ in 𝓝 lam₀, tO μ ∈ T ∧ tO μ = -((1 - μ) / (α + μ)) * y (1 + tO μ) / m₁ := by
    filter_upwards [hO1, hpos] with μ h1 h2
    exact ⟨h1.1, (lobbyTariff_iff h2.ne' hm.ne).2 h1.2⟩
  have hU2 : ∀ᶠ μ in 𝓝 lam₀, tU μ = -((0 - μ) / (α + μ)) * y (1 + tU μ) / m₁ := by
    filter_upwards [hU1, hpos] with μ h1 h2
    exact (lobbyTariff_iff h2.ne' hm.ne).2 h1.2
  obtain ⟨to', tu', h1, h2, -, -, h3, h4, -⟩ := problem_9_2_solved hm hα hl0 hl1 hy hTo hTc
    (fun t _ => hyd (1 + t)) (hyd (1 + tU lam₀)) (by rwa [hO0]) (by rwa [hU0]) hsoc hO2 hU2
  obtain ⟨a, b, -, -, h5, h6⟩ := problem_9_3_solved hm hα hl0 hl1 hy hTo hTc
    (fun t _ => hyd (1 + t)) (hyd (1 + tU lam₀)) (by rwa [hO0]) (by rwa [hU0]) hsoc hO2 hU2
    (hπ _) (hπ _)
  exact ⟨tO, tU, to', tu', _, hO0, hU0, hO2, hU2, h1, h2, h3, h4, h5, h6⟩

/-- Non-vacuity of `problems_9_2_9_3_exists`: `y(p) = p`, `π(p) = p²/2`, `m′ = −2`, `α = 1`,
`λ₀ = 1/2`, where `t_o = 1/5` and `t_u = −1/7`; the second-order condition holds at every tariff. -/
theorem problems_9_2_9_3_exists_instance :
    ∃ (tO tU : ℝ → ℝ) (to' tu' W' : ℝ), tO (1 / 2) = 1 / 5 ∧ tU (1 / 2) = -1 / 7 ∧
      HasDerivAt tO to' (1 / 2) ∧ HasDerivAt tU tu' (1 / 2) ∧ to' < tu' ∧ to' < 0 ∧
      HasDerivAt (lobbyGrossBenefit (fun p => p ^ 2 / 2) tO tU) W' (1 / 2) ∧ W' < 0 := by
  obtain ⟨tO, tU, a, b, c, h1, h2, -, -, h⟩ := problems_9_2_9_3_exists (y := fun p => p)
    (yd := fun _ => 1) (π := fun p => p ^ 2 / 2) (T := univ) (m₁ := -2) (α := 1) (lam₀ := 1 / 2)
    (τo := 1 / 5) (τu := -1 / 7) (by norm_num) zero_le_one (by norm_num) (by norm_num) monotone_id
    isOpen_univ convex_univ (fun q => hasDerivAt_id' q) (by norm_num) (by norm_num) (mem_univ _)
    (by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with μ hμ t _
      have hμ : (0 : ℝ) < μ := hμ
      linarith)
    (by norm_num) (by norm_num)
    (fun q => ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by norm_num))
  exact ⟨tO, tU, a, b, c, h1, h2, h⟩

end Feenstra.PoliticalEconomy
