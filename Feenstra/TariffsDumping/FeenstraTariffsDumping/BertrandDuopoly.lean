/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraTariffsDumping.BertrandElasticities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TIOShortRunPriceCompetition.StrategicInteraction

/-!
# Tariffs under Bertrand duopoly (Feenstra, Ch. 7, pp. 228–233; Problems 7.6–7.8)

The import price (tariff inclusive) is `p = (1 + τ) p*`, the domestic price is `q`, and the
elasticities are functions of relative prices, `η*(p/q)` and `η(q/p)` (Problem 7.5). Marginal
costs `c*`, `c` are constant. Comparative statics are exact derivatives along differentiable
paths of solutions of the first-order conditions (7.28), solved by hand.

Throughout, `A* = 1 - 1/η*`, `B* = (p/q) η*'/η*²`, `A = 1 - 1/η`, `B = (q/p) η'/η²`;
`η*' > 0`, `η' > 0` make `B*, B > 0`.

* `bertrandForeignProfit`, `bertrandHomeProfit` (7.27a,b); `equation_7_28a`, `equation_7_28b`:
  the first-order conditions in elasticity form.
* `bertrand_stability_iff`: stability `π_qq π*_pp - π_qp π*_pq > 0` ⇔ the product of the
  reaction-curve slopes is below one; `bertrand_stability_printed_false`: the printed condition
  `π_qq π*_pp - π_qp π*_pp > 0` does not give this.
* `bertrand_reaction_slope_sign`: a reaction curve slopes up iff `π*_pq > 0` (from Tirole's
  `claim_introII_e`).
* `bertrand_foc_hasDerivAt`: derivative of `a (1 - 1/η(a/b))` along paths.
* `problem_7_6_a_foreign`, `problem_7_6_a_home`: the reaction curves slope up with elasticities
  `B*/(A* + B*)`, `B/(A + B)` in `(0, 1)`; `problem_7_6_b`: the elasticity of `r*` with respect
  to `1 + τ` is `A*/(A* + B*) ∈ (0, 1)`.
* `problem_7_6_c`: along the equilibrium path, `(dp/dτ)(1 + τ)/p = A*(A + B)/Δ` and
  `(dq/dτ)(1 + τ)/q = A* B/Δ`, `Δ = A*A + A*B + B*A`.
* `bertrand_footnote_8`; `bertrand_tariff_termsOfTrade`: pass-through below one, both prices
  rise, `p/q` rises (Figure 7.7) and `dp*/dτ < 0`; `bertrand_tariff_example`: an explicit
  equilibrium path (`η*(u) = 1 + u`, `η(v) = 1 + v`) satisfying all hypotheses.
* `equation_7_29`, `equation_7_30`; `bertrand_constElasticity_noTermsOfTrade`.
* `bertrandWelfare`, `equation_7_31`, `bertrand_small_tariff_gain`.
* `bertrand_footnote_9`, `problem_7_7_b`: home output rises along the home reaction curve iff
  its elasticity is below `(η - 1)/η`, iff `(q/p) η'/η < (η - 1)²`.
* `problem_7_8`: foreign profits fall with the tariff.
-/

namespace Feenstra.TariffsDumping

open Filter Topology Set

/-- Feenstra, foreign profits (7.27a), p. 229: with import demand `d*(p, q)` (expenditure held
fixed and suppressed), `π* = p d*(p, q)/(1 + τ) - C*[d*(p, q)]`. -/
noncomputable def bertrandForeignProfit (Xs : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ) (τ p q : ℝ) : ℝ :=
  p * Xs p q / (1 + τ) - Cs (Xs p q)

/-- Feenstra, home profits (7.27b), p. 229: `π = q d(p, q) - C[d(p, q)]`. -/
def bertrandHomeProfit (Y : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (p q : ℝ) : ℝ := q * Y p q - C (Y p q)

/-- Feenstra, (7.28a), p. 229: `π*_p = (d* + p d*_p)/(1 + τ) - C*' d*_p`, and (with `d* ≠ 0`,
`d*_p ≠ 0`, `p ≠ 0`, `1 + τ ≠ 0`) `π*_p = 0` iff `p(1 - 1/η*) = (1 + τ) C*'`, where
`η* = -d*_p p/d*`. -/
theorem equation_7_28a {Xs : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {τ p q xp c' : ℝ}
    (hX : HasDerivAt (fun p => Xs p q) xp p) (hC : HasDerivAt Cs c' (Xs p q)) :
    HasDerivAt (fun p => bertrandForeignProfit Xs Cs τ p q)
        ((Xs p q + p * xp) / (1 + τ) - c' * xp) p ∧
      (p ≠ 0 → Xs p q ≠ 0 → xp ≠ 0 → 1 + τ ≠ 0 →
        ((Xs p q + p * xp) / (1 + τ) - c' * xp = 0 ↔
          p * (1 - 1 / (-(xp * p) / Xs p q)) = (1 + τ) * c')) := by
  refine ⟨?_, fun hp0 hx hxp hτ => ?_⟩
  · have h := (((hasDerivAt_id' p).fun_mul hX).div_const (1 + τ)).fun_sub (hC.comp p hX)
    unfold bertrandForeignProfit
    convert h using 1
    · rfl
    · ring
  · have hp : p * (1 - 1 / (-(xp * p) / Xs p q)) = p + Xs p q / xp := by
      field_simp
      ring
    rw [hp, sub_eq_zero, div_eq_iff hτ]
    constructor <;> intro h
    · field_simp
      linear_combination h
    · field_simp at h
      linear_combination h

/-- Feenstra, (7.28b), p. 229: `π_q = d + q d_q - C' d_q`, and (with `d ≠ 0`, `d_q ≠ 0`, `q ≠ 0`)
`π_q = 0` iff `q(1 - 1/η) = C'`, where `η = -d_q q/d`. -/
theorem equation_7_28b {Y : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {p q yq c' : ℝ}
    (hY : HasDerivAt (fun q => Y p q) yq q) (hC : HasDerivAt C c' (Y p q)) :
    HasDerivAt (fun q => bertrandHomeProfit Y C p q) (Y p q + q * yq - c' * yq) q ∧
      (q ≠ 0 → Y p q ≠ 0 → yq ≠ 0 →
        (Y p q + q * yq - c' * yq = 0 ↔ q * (1 - 1 / (-(yq * q) / Y p q)) = c')) := by
  refine ⟨?_, fun hq0 hy hyq => ?_⟩
  · have h := ((hasDerivAt_id' q).fun_mul hY).fun_sub (hC.comp q hY)
    unfold bertrandHomeProfit
    convert h using 1
    · rfl
    · ring
  · have hq : q * (1 - 1 / (-(yq * q) / Y p q)) = q + Y p q / yq := by
      field_simp
      ring
    rw [hq]
    constructor <;> intro h
    · field_simp
      linear_combination h
    · field_simp at h
      linear_combination h

/-- Feenstra, stability condition, p. 229 (corrected): with the second-order conditions
`π*_pp < 0`, `π_qq < 0` and reaction-curve slopes `r*' = -π*_pq/π*_pp`, `r' = -π_qp/π_qq`,
`π_qq π*_pp - π_qp π*_pq > 0` if and only if `r*' r' < 1`. -/
theorem bertrand_stability_iff {spp spq sqq sqp rs' rh' : ℝ} (hspp : spp < 0) (hsqq : sqq < 0)
    (hrs : rs' = -spq / spp) (hrh : rh' = -sqp / sqq) :
    0 < sqq * spp - sqp * spq ↔ rs' * rh' < 1 := by
  have hpos : 0 < sqq * spp := mul_pos_of_neg_of_neg hsqq hspp
  have hprod : rs' * rh' = (sqp * spq) / (sqq * spp) := by
    rw [hrs, hrh]
    field_simp
  rw [hprod, div_lt_one hpos]
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 229: the stability condition as printed, `π_qq π*_pp - π_qp π*_pp > 0` (with
`π*_pp` where the cross partial `π*_pq` belongs), does not imply stability: with
`π*_pp = π_qq = -1`, `π_qp = 1/2`, `π*_pq = 3`, the printed expression is `3/2 > 0` but
`π_qq π*_pp - π_qp π*_pq = -1/2` and the slopes multiply to `3/2 > 1`. -/
theorem bertrand_stability_printed_false :
    ¬ ∀ spp spq sqq sqp : ℝ, spp < 0 → sqq < 0 → 0 < sqq * spp - sqp * spp →
      0 < sqq * spp - sqp * spq := by
  intro h
  have := h (-1) 3 (-1) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Feenstra, p. 230 (Figure 7.6), in general form from Tirole's sign rule for reaction
functions (`TIO.ShortRunPriceCompetition.claim_introII_e`): if the foreign marginal profit
`π*_p(p, q)` vanishes along the reaction curve `p = r*(q)` and `π*_pp < 0`, the reaction curve
slopes up if and only if `π*_pq > 0` (prices are strategic complements). -/
theorem bertrand_reaction_slope_sign {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' q : ℝ}
    (hfoc : ∀ q, D (R q) q = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R q) q • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R q) q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R q, q))
    (hR : HasDerivAt R R' q) (hsoc : D₁₁ (R q) q < 0) : 0 < R' ↔ 0 < D₁₂ (R q) q :=
  (TIO.ShortRunPriceCompetition.claim_introII_e hfoc hD hR hsoc).2.1

/-- Feenstra, fn 8, p. 230: with `p = (1 + τ) p*(τ)`, `dp/dτ = p* + (1 + τ) dp*/dτ`, so
`(dp/dτ)(1 + τ)/p = 1 + (dp*/dτ)(1 + τ)/p*`; hence a pass-through below one gives
`dp*/dτ < 0`. -/
theorem bertrand_footnote_8 {ps : ℝ → ℝ} {τ ps' : ℝ} (hps : HasDerivAt ps ps' τ)
    (hps0 : 0 < ps τ) (hτ : 0 < 1 + τ) :
    HasDerivAt (fun s => (1 + s) * ps s) (ps τ + (1 + τ) * ps') τ ∧
      (ps τ + (1 + τ) * ps') * (1 + τ) / ((1 + τ) * ps τ) = 1 + ps' * (1 + τ) / ps τ ∧
      ((ps τ + (1 + τ) * ps') * (1 + τ) / ((1 + τ) * ps τ) < 1 → ps' < 0) := by
  have hid : (ps τ + (1 + τ) * ps') * (1 + τ) / ((1 + τ) * ps τ) = 1 + ps' * (1 + τ) / ps τ := by
    field_simp
  refine ⟨?_, hid, fun h => ?_⟩
  · have := ((hasDerivAt_id' τ).const_add 1).fun_mul hps
    convert this using 1
    ring
  · rw [hid] at h
    have : ps' * (1 + τ) / ps τ < 0 := by linarith
    rw [div_neg_iff] at this
    rcases this with ⟨-, h2⟩ | ⟨h1, -⟩
    · linarith
    · nlinarith

/-- The derivative of `a (1 - 1/η(a/b))` (the left side of (7.28a,b)) along differentiable
paths `a(s)`, `b(s)`, with `u = a/b`:
`a'(1 - 1/η(u)) + a (η'/η²) (a'b - ab')/b²`. -/
theorem bertrand_foc_hasDerivAt {η a b : ℝ → ℝ} {s₀ a' b' e' : ℝ} (ha : HasDerivAt a a' s₀)
    (hb : HasDerivAt b b' s₀) (hη : HasDerivAt η e' (a s₀ / b s₀)) (hb0 : b s₀ ≠ 0)
    (hη0 : η (a s₀ / b s₀) ≠ 0) :
    HasDerivAt (fun s => a s * (1 - 1 / η (a s / b s)))
      (a' * (1 - 1 / η (a s₀ / b s₀)) +
        a s₀ * (e' / η (a s₀ / b s₀) ^ 2) * ((a' * b s₀ - a s₀ * b') / b s₀ ^ 2)) s₀ := by
  have hu : HasDerivAt (fun s => a s / b s) ((a' * b s₀ - a s₀ * b') / b s₀ ^ 2) s₀ :=
    ha.div hb hb0
  have hinv := (hη.comp s₀ hu).inv hη0
  have h := ha.fun_mul ((hasDerivAt_const s₀ (1 : ℝ)).fun_sub hinv)
  convert h using 1
  · funext s
    simp [one_div]
  · simp only [Function.comp_apply, Pi.inv_apply, one_div]
    ring

/-- Feenstra, Problem 7.6(a), p. 252 (foreign reaction curve, Figure 7.6): along a
differentiable reaction curve `p = r*(q)` solving (7.28a) with constant marginal cost
(`p(1 - 1/η*(p/q)) = k`, `k = (1 + τ)c*` fixed), its elasticity is
`(dp/dq)(q/p) = B*/(A* + B*)`, which lies in `(0, 1)` when `η* > 1` and `η*' > 0`: the curve
slopes up, with a dampened response. -/
theorem problem_7_6_a_foreign {ηs r : ℝ → ℝ} {q₀ r' es' k : ℝ}
    (hfoc : ∀ᶠ q in 𝓝 q₀, r q * (1 - 1 / ηs (r q / q)) = k)
    (hr : HasDerivAt r r' q₀) (hηs : HasDerivAt ηs es' (r q₀ / q₀))
    (hr0 : 0 < r q₀) (hq0 : 0 < q₀) (hs1 : 1 < ηs (r q₀ / q₀)) (hes : 0 < es') :
    r' * q₀ / r q₀ = (r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) /
        ((1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) ∧
      0 < r' * q₀ / r q₀ ∧ r' * q₀ / r q₀ < 1 := by
  have hη0 : ηs (r q₀ / q₀) ≠ 0 := by linarith
  have hD := bertrand_foc_hasDerivAt (b := fun q => q) hr (hasDerivAt_id' q₀) hηs hq0.ne' hη0
  have h := hD.unique ((hasDerivAt_const q₀ k).congr_of_eventuallyEq hfoc)
  have hA : 0 < 1 - 1 / ηs (r q₀ / q₀) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hs1
  have hB : 0 < r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2 := by positivity
  have he : r' * q₀ / r q₀ * ((1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2) =
      r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2 := by
    field_simp
    field_simp at h
    linear_combination h
  have hsum : 0 < (1 - 1 / ηs (r q₀ / q₀)) + r q₀ / q₀ * es' / ηs (r q₀ / q₀) ^ 2 := by linarith
  have hval := (eq_div_iff hsum.ne').2 he
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    positivity
  · rw [hval, div_lt_one hsum]
    linarith

/-- Feenstra, Problem 7.6(a), p. 252 (home reaction curve, Figure 7.6): along a differentiable
reaction curve `q = r(p)` solving (7.28b) with constant marginal cost
(`q(1 - 1/η(q/p)) = c`), its elasticity is `(dq/dp)(p/q) = B/(A + B) ∈ (0, 1)` when `η > 1`
and `η' > 0`. -/
theorem problem_7_6_a_home {ηh r : ℝ → ℝ} {p₀ r' eh' c : ℝ}
    (hfoc : ∀ᶠ p in 𝓝 p₀, r p * (1 - 1 / ηh (r p / p)) = c)
    (hr : HasDerivAt r r' p₀) (hηh : HasDerivAt ηh eh' (r p₀ / p₀))
    (hr0 : 0 < r p₀) (hp0 : 0 < p₀) (hh1 : 1 < ηh (r p₀ / p₀)) (heh : 0 < eh') :
    r' * p₀ / r p₀ = (r p₀ / p₀ * eh' / ηh (r p₀ / p₀) ^ 2) /
        ((1 - 1 / ηh (r p₀ / p₀)) + r p₀ / p₀ * eh' / ηh (r p₀ / p₀) ^ 2) ∧
      0 < r' * p₀ / r p₀ ∧ r' * p₀ / r p₀ < 1 :=
  problem_7_6_a_foreign hfoc hr hηh hr0 hp0 hh1 heh

/-- Feenstra, Problem 7.6(b), p. 252 (and p. 230): holding `q` fixed, along a differentiable
path `p = r*(q, τ)` solving (7.28a) with constant marginal cost `c* > 0`, the elasticity of
the foreign reaction curve with respect to `1 + τ` is
`(dp/dτ)(1 + τ)/p = A*/(A* + B*) ∈ (0, 1)`: the tariff shifts the foreign reaction curve
rightward, by less than the tariff. -/
theorem problem_7_6_b {ηs r : ℝ → ℝ} {q τ₀ r' es' cs : ℝ}
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, r τ * (1 - 1 / ηs (r τ / q)) = (1 + τ) * cs)
    (hr : HasDerivAt r r' τ₀) (hηs : HasDerivAt ηs es' (r τ₀ / q))
    (hr0 : 0 < r τ₀) (hq0 : 0 < q) (hs1 : 1 < ηs (r τ₀ / q)) (hes : 0 < es') :
    r' * (1 + τ₀) / r τ₀ = (1 - 1 / ηs (r τ₀ / q)) /
        ((1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2) ∧
      0 < r' * (1 + τ₀) / r τ₀ ∧ r' * (1 + τ₀) / r τ₀ < 1 := by
  have hη0 : ηs (r τ₀ / q) ≠ 0 := by linarith
  have hD := bertrand_foc_hasDerivAt (b := fun _ => q) hr (hasDerivAt_const τ₀ q) hηs hq0.ne' hη0
  have hR : HasDerivAt (fun τ => (1 + τ) * cs) cs τ₀ := by
    simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const cs
  have h := hD.unique (hR.congr_of_eventuallyEq hfoc)
  have h0 := hfoc.self_of_nhds
  have hA : 0 < 1 - 1 / ηs (r τ₀ / q) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hs1
  have hB : 0 < r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2 := by positivity
  have hτ : 1 + τ₀ ≠ 0 := by
    intro hτ
    rw [hτ, zero_mul] at h0
    have : 0 < r τ₀ * (1 - 1 / ηs (r τ₀ / q)) := mul_pos hr0 hA
    linarith
  have hcs : cs = r τ₀ * (1 - 1 / ηs (r τ₀ / q)) / (1 + τ₀) := by
    rw [h0]
    field_simp
  have he : r' * (1 + τ₀) / r τ₀ * ((1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2) =
      1 - 1 / ηs (r τ₀ / q) := by
    rw [hcs] at h
    field_simp
    field_simp at h
    apply mul_left_cancel₀ hq0.ne'
    linear_combination h
  have hsum : 0 < (1 - 1 / ηs (r τ₀ / q)) + r τ₀ / q * es' / ηs (r τ₀ / q) ^ 2 := by linarith
  have hval := (eq_div_iff hsum.ne').2 he
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    positivity
  · rw [hval, div_lt_one hsum]
    linarith

/-- The linear system behind Problem 7.6(c), in proportional changes `P = (dp/dτ)(1 + τ)/p`,
`Q = (dq/dτ)(1 + τ)/q`: `A* P + B*(P - Q) = A*` and `A Q + B(Q - P) = 0` give
`P = A*(A + B)/Δ` and `Q = A* B/Δ`, `Δ = A*A + A*B + B*A`. -/
theorem bertrand_hat_solution {As Bs Ah Bh P Q : ℝ} (hF : As * P + Bs * (P - Q) = As)
    (hH : Ah * Q + Bh * (Q - P) = 0) (hΔ : As * Ah + As * Bh + Bs * Ah ≠ 0) :
    P = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) ∧
      Q = As * Bh / (As * Ah + As * Bh + Bs * Ah) := by
  constructor
  · rw [eq_div_iff hΔ]
    linear_combination (Ah + Bh) * hF + Bs * hH
  · rw [eq_div_iff hΔ]
    linear_combination Bh * hF + (As + Bs) * hH

/-- Feenstra, Problem 7.6(c), p. 252 (and pp. 230–232, Figure 7.7): along a differentiable
Bertrand equilibrium path `(p(τ), q(τ))` solving (7.28a,b) with constant marginal costs
`c* > 0`, `c`, and elasticities `η*(p/q) > 1`, `η(q/p) > 1` with `η*' > 0`, `η' > 0`:
`(dp/dτ)(1 + τ)/p = A*(A + B)/Δ` and `(dq/dτ)(1 + τ)/q = A* B/Δ`, `Δ = A*A + A*B + B*A`. -/
theorem problem_7_6_c {ηs ηh pp qp : ℝ → ℝ} {τ₀ p' q' es' eh' cs c As Bs Ah Bh : ℝ}
    (hfa : ∀ᶠ τ in 𝓝 τ₀, pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs)
    (hfb : ∀ᶠ τ in 𝓝 τ₀, qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hp : HasDerivAt pp p' τ₀) (hq : HasDerivAt qp q' τ₀)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hp0 : 0 < pp τ₀) (hq0 : 0 < qp τ₀) (hs1 : 1 < ηs (pp τ₀ / qp τ₀))
    (hh1 : 1 < ηh (qp τ₀ / pp τ₀)) (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hAs : As = 1 - 1 / ηs (pp τ₀ / qp τ₀))
    (hBs : Bs = pp τ₀ / qp τ₀ * es' / ηs (pp τ₀ / qp τ₀) ^ 2)
    (hAh : Ah = 1 - 1 / ηh (qp τ₀ / pp τ₀))
    (hBh : Bh = qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2) :
    p' * (1 + τ₀) / pp τ₀ = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) ∧
      q' * (1 + τ₀) / qp τ₀ = As * Bh / (As * Ah + As * Bh + Bs * Ah) ∧
      0 < As ∧ 0 < Bs ∧ 0 < Ah ∧ 0 < Bh ∧ 0 < 1 + τ₀ := by
  have hs0 : ηs (pp τ₀ / qp τ₀) ≠ 0 := by linarith
  have hh0 : ηh (qp τ₀ / pp τ₀) ≠ 0 := by linarith
  have hDa := bertrand_foc_hasDerivAt hp hq hηs hq0.ne' hs0
  have hDb := bertrand_foc_hasDerivAt hq hp hηh hp0.ne' hh0
  have hR : HasDerivAt (fun τ => (1 + τ) * cs) cs τ₀ := by
    simpa using ((hasDerivAt_id' τ₀).const_add 1).mul_const cs
  have hF := hDa.unique (hR.congr_of_eventuallyEq hfa)
  have hH := hDb.unique ((hasDerivAt_const τ₀ c).congr_of_eventuallyEq hfb)
  have hfoc := hfa.self_of_nhds
  have hAs0 : 0 < As := by
    rw [hAs, sub_pos, div_lt_one (by linarith)]
    exact hs1
  have hAh0 : 0 < Ah := by
    rw [hAh, sub_pos, div_lt_one (by linarith)]
    exact hh1
  have hBs0 : 0 < Bs := by rw [hBs]; positivity
  have hBh0 : 0 < Bh := by rw [hBh]; positivity
  have hτ : 0 < 1 + τ₀ := by
    have : 0 < pp τ₀ * (1 - 1 / ηs (pp τ₀ / qp τ₀)) := mul_pos hp0 (hAs ▸ hAs0)
    rw [hfoc] at this
    exact pos_of_mul_pos_left this hcs.le
  have hcsv : cs = pp τ₀ * (1 - 1 / ηs (pp τ₀ / qp τ₀)) / (1 + τ₀) := by
    rw [hfoc]
    field_simp
  have hF' : As * (p' * (1 + τ₀) / pp τ₀) +
      Bs * (p' * (1 + τ₀) / pp τ₀ - q' * (1 + τ₀) / qp τ₀) = As := by
    rw [hcsv] at hF
    subst hAs hBs
    field_simp
    field_simp at hF
    linear_combination hF
  have hH' : Ah * (q' * (1 + τ₀) / qp τ₀) +
      Bh * (q' * (1 + τ₀) / qp τ₀ - p' * (1 + τ₀) / pp τ₀) = 0 := by
    subst hAh hBh
    field_simp
    field_simp at hH
    linear_combination (1 + τ₀) * hH
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  obtain ⟨h1, h2⟩ := bertrand_hat_solution hF' hH' hΔ.ne'
  exact ⟨h1, h2, hAs0, hBs0, hAh0, hBh0, hτ⟩

/-- Feenstra, pp. 230–232 (Figure 7.7, with fn 8): under the hypotheses of `problem_7_6_c`, the
pass-through of the ad valorem tariff is below one, `0 < (dp/dτ)(1 + τ)/p < 1`; both prices
rise; the relative price `p/q` of the importable rises (point D lies below the ray through B);
and the net-of-tariff foreign price `p* = p/(1 + τ)` falls (a terms-of-trade gain). -/
theorem bertrand_tariff_termsOfTrade {ηs ηh pp qp : ℝ → ℝ} {τ₀ p' q' es' eh' cs c : ℝ}
    (hfa : ∀ᶠ τ in 𝓝 τ₀, pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs)
    (hfb : ∀ᶠ τ in 𝓝 τ₀, qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hp : HasDerivAt pp p' τ₀) (hq : HasDerivAt qp q' τ₀)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hp0 : 0 < pp τ₀) (hq0 : 0 < qp τ₀) (hs1 : 1 < ηs (pp τ₀ / qp τ₀))
    (hh1 : 1 < ηh (qp τ₀ / pp τ₀)) (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs) :
    (0 < p' * (1 + τ₀) / pp τ₀ ∧ p' * (1 + τ₀) / pp τ₀ < 1) ∧ 0 < p' ∧ 0 < q' ∧
      HasDerivAt (fun τ => pp τ / qp τ) ((p' * qp τ₀ - pp τ₀ * q') / qp τ₀ ^ 2) τ₀ ∧
      0 < (p' * qp τ₀ - pp τ₀ * q') / qp τ₀ ^ 2 ∧
      HasDerivAt (fun τ => pp τ / (1 + τ)) ((p' * (1 + τ₀) - pp τ₀ * 1) / (1 + τ₀) ^ 2) τ₀ ∧
      (p' * (1 + τ₀) - pp τ₀ * 1) / (1 + τ₀) ^ 2 < 0 := by
  obtain ⟨hP, hQ, hAs, hBs, hAh, hBh, hτ⟩ := problem_7_6_c hfa hfb hp hq hηs hηh hp0 hq0 hs1 hh1
    hes heh hcs rfl rfl rfl rfl
  set As := 1 - 1 / ηs (pp τ₀ / qp τ₀)
  set Bs := pp τ₀ / qp τ₀ * es' / ηs (pp τ₀ / qp τ₀) ^ 2
  set Ah := 1 - 1 / ηh (qp τ₀ / pp τ₀)
  set Bh := qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  have hP0 : 0 < p' * (1 + τ₀) / pp τ₀ := by rw [hP]; positivity
  have hP1 : p' * (1 + τ₀) / pp τ₀ < 1 := by
    rw [hP, div_lt_one hΔ]
    nlinarith [mul_pos hBs hAh]
  have hQ0 : 0 < q' * (1 + τ₀) / qp τ₀ := by rw [hQ]; positivity
  have hPQ : q' * (1 + τ₀) / qp τ₀ < p' * (1 + τ₀) / pp τ₀ := by
    rw [hP, hQ, div_lt_div_iff_of_pos_right hΔ]
    nlinarith [mul_pos hAs hAh]
  have hp' : 0 < p' := by
    have := mul_pos hP0 hp0
    rw [div_mul_cancel₀ _ hp0.ne'] at this
    exact pos_of_mul_pos_left this hτ.le
  have hq' : 0 < q' := by
    have := mul_pos hQ0 hq0
    rw [div_mul_cancel₀ _ hq0.ne'] at this
    exact pos_of_mul_pos_left this hτ.le
  have hrel : 0 < (p' * qp τ₀ - pp τ₀ * q') / qp τ₀ ^ 2 := by
    apply div_pos _ (by positivity)
    rw [div_lt_div_iff₀ hq0 hp0] at hPQ
    nlinarith
  have hps : (p' * (1 + τ₀) - pp τ₀ * 1) / (1 + τ₀) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    rw [div_lt_one hp0] at hP1
    linarith
  refine ⟨⟨hP0, hP1⟩, hp', hq', hp.div hq hq0.ne', hrel, ?_, hps⟩
  exact hp.div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne'

/-- Feenstra, (7.29), p. 231: dividing (7.28a) by `1 + τ`, the net-of-tariff price
`p* = p/(1 + τ)` satisfies `p*(1 - 1/η*) = C*'`. -/
theorem equation_7_29 {p τ η cs : ℝ} (hτ : 1 + τ ≠ 0) (h : p * (1 - 1 / η) = (1 + τ) * cs) :
    p / (1 + τ) * (1 - 1 / η) = cs := by
  rw [div_mul_eq_mul_div, h]
  field_simp

/-- Feenstra, (7.30), p. 231: totally differentiating (7.29) with constant marginal cost along
differentiable paths `p*(τ)` and `u(τ) = p/q`:
`(dp*/dτ)(1 - 1/η*) + p*(η*'/η*²) du/dτ = 0`, so
`dp*/dτ = -[p* η*'/(η*(η* - 1))] du/dτ`, negative when `η*' > 0` and `p/q` rises. -/
theorem equation_7_30 {ηs ps u : ℝ → ℝ} {τ₀ ps' u' es' cs : ℝ}
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, ps τ * (1 - 1 / ηs (u τ)) = cs)
    (hps : HasDerivAt ps ps' τ₀) (hu : HasDerivAt u u' τ₀) (hηs : HasDerivAt ηs es' (u τ₀))
    (hs1 : 1 < ηs (u τ₀)) :
    ps' * (1 - 1 / ηs (u τ₀)) + ps τ₀ * (es' / ηs (u τ₀) ^ 2) * u' = 0 ∧
      ps' = -(ps τ₀ * es' / (ηs (u τ₀) * (ηs (u τ₀) - 1))) * u' ∧
      (0 < ps τ₀ → 0 < es' → 0 < u' → ps' < 0) := by
  have hη0 : ηs (u τ₀) ≠ 0 := by linarith
  have hη1 : ηs (u τ₀) - 1 ≠ 0 := by linarith
  have hinv := (hηs.comp τ₀ hu).inv hη0
  have hD := hps.fun_mul ((hasDerivAt_const τ₀ (1 : ℝ)).fun_sub hinv)
  have h := hD.unique ((hasDerivAt_const τ₀ cs).congr_of_eventuallyEq
    (by filter_upwards [hfoc] with τ h; simpa [one_div] using h))
  simp only [Function.comp_apply, Pi.inv_apply, zero_sub, neg_div, neg_neg] at h
  have h1 : ps' * (1 - 1 / ηs (u τ₀)) + ps τ₀ * (es' / ηs (u τ₀) ^ 2) * u' = 0 := by
    rw [← h, one_div]
    ring
  have h2 : ps' = -(ps τ₀ * es' / (ηs (u τ₀) * (ηs (u τ₀) - 1))) * u' := by
    field_simp
    field_simp at h1
    linear_combination h1
  refine ⟨h1, h2, fun hp he hu' => ?_⟩
  rw [h2]
  have : 0 < ps τ₀ * es' / (ηs (u τ₀) * (ηs (u τ₀) - 1)) := by
    apply div_pos (mul_pos hp he)
    apply mul_pos <;> linarith
  nlinarith

/-- Feenstra, p. 233: with a constant elasticity of import demand (`η*' = 0`), (7.30) gives
`dp*/dτ = 0`: no terms-of-trade gain. -/
theorem bertrand_constElasticity_noTermsOfTrade {ηs ps u : ℝ → ℝ} {τ₀ ps' u' cs : ℝ}
    (hfoc : ∀ᶠ τ in 𝓝 τ₀, ps τ * (1 - 1 / ηs (u τ)) = cs)
    (hps : HasDerivAt ps ps' τ₀) (hu : HasDerivAt u u' τ₀) (hηs : HasDerivAt ηs 0 (u τ₀))
    (hs1 : 1 < ηs (u τ₀)) : ps' = 0 := by
  have := (equation_7_30 hfoc hps hu hηs hs1).2.1
  simpa using this

/-- Feenstra, welfare under Bertrand duopoly, p. 232: `W[p, q, L + τ p* x + q y - C(y)]` with
quasi-linear form `V(p, q) + L + τ p* x + q y - C(y)` (`V` is consumer surplus), import price
`p = (1 + τ) p*(τ)`, domestic price `q(τ)`, imports `x(τ)` and home output `y(τ)`. -/
def bertrandWelfare (V : ℝ → ℝ → ℝ) (C ps qp xp yp : ℝ → ℝ) (L τ : ℝ) : ℝ :=
  V ((1 + τ) * ps τ) (qp τ) + (L + τ * ps τ * xp τ + (qp τ * yp τ - C (yp τ)))

/-- Feenstra, (7.31), p. 232: with `∂V/∂p = -x`, `∂V/∂q = -y`,
`dW/dτ = τ p* dx/dτ - x dp*/dτ + [q - C'(y)] dy/dτ`. -/
theorem equation_7_31 {V : ℝ → ℝ → ℝ} {C ps qp xp yp : ℝ → ℝ} {L τ ps' q' x' y' c' : ℝ}
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-xp τ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-yp τ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 + τ) * ps τ, qp τ))
    (hps : HasDerivAt ps ps' τ) (hq : HasDerivAt qp q' τ) (hx : HasDerivAt xp x' τ)
    (hy : HasDerivAt yp y' τ) (hC : HasDerivAt C c' (yp τ)) :
    HasDerivAt (bertrandWelfare V C ps qp xp yp L)
      (τ * ps τ * x' - xp τ * ps' + (qp τ - c') * y') τ := by
  have hpp : HasDerivAt (fun s => (1 + s) * ps s) (1 * ps τ + (1 + τ) * ps') τ :=
    ((hasDerivAt_id' τ).const_add 1).fun_mul hps
  have hg := hV.comp_hasDerivAt (x := τ) (f := fun s => ((1 + s) * ps s, qp s)) (hpp.prodMk hq)
  have h := hg.fun_add ((((hasDerivAt_const τ L).fun_add
    (((hasDerivAt_id' τ).fun_mul hps).fun_mul hx)).fun_add
    ((hq.fun_mul hy).fun_sub (hC.comp τ hy))))
  unfold bertrandWelfare
  refine h.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Feenstra, p. 232: at free trade the first term of (7.31) vanishes; with positive imports, a
terms-of-trade gain (`dp*/dτ < 0`, `bertrand_tariff_termsOfTrade`), a price–cost margin
`q ≥ C'(y)` and non-falling home output, a small tariff raises welfare. -/
theorem bertrand_small_tariff_gain {V : ℝ → ℝ → ℝ} {C ps qp xp yp : ℝ → ℝ}
    {L ps' q' x' y' c' : ℝ}
    (hV : HasFDerivAt (fun w : ℝ × ℝ => V w.1 w.2)
      ((-xp 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-yp 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 + 0) * ps 0, qp 0))
    (hps : HasDerivAt ps ps' 0) (hq : HasDerivAt qp q' 0) (hx : HasDerivAt xp x' 0)
    (hy : HasDerivAt yp y' 0) (hC : HasDerivAt C c' (yp 0)) (hx0 : 0 < xp 0) (hps' : ps' < 0)
    (hmargin : c' ≤ qp 0) (hy' : 0 ≤ y') :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
      bertrandWelfare V C ps qp xp yp L 0 < bertrandWelfare V C ps qp xp yp L τ := by
  refine tariff_small_gain_of_deriv_pos (equation_7_31 hV hps hq hx hy hC) ?_
  have h1 : 0 < -(xp 0 * ps') := by nlinarith
  have h2 : 0 ≤ (qp 0 - c') * y' := mul_nonneg (by linarith) hy'
  nlinarith

/-- Feenstra, pp. 229–232, an instance of `bertrand_tariff_termsOfTrade`: with elasticities
`η*(u) = 1 + u` and `η(v) = 1 + v` (generated, for example, by the unit-income demands
`d* = I e^{-p/q}/p`, `d = I e^{-q/p}/q`) and marginal costs `c* = c = 1`, the Bertrand
equilibrium path is `q(τ) = 1 + √(1 + τ)`, `p(τ) = √(1 + τ)(1 + √(1 + τ))`; at free trade the
pass-through is `3/4 < 1` and `dp*/dτ = -1/2 < 0`. -/
theorem bertrand_tariff_example :
    (∀ᶠ τ in 𝓝 (0 : ℝ), √(1 + τ) * (1 + √(1 + τ)) *
        (1 - 1 / (1 + √(1 + τ) * (1 + √(1 + τ)) / (1 + √(1 + τ)))) = (1 + τ) * 1) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), (1 + √(1 + τ)) *
        (1 - 1 / (1 + (1 + √(1 + τ)) / (√(1 + τ) * (1 + √(1 + τ))))) = 1) ∧
      HasDerivAt (fun τ => √(1 + τ) * (1 + √(1 + τ))) (3 / 2) 0 ∧
      HasDerivAt (fun τ => 1 + √(1 + τ)) (1 / 2) 0 ∧
      (3 / 2 : ℝ) * (1 + 0) / (√(1 + 0) * (1 + √(1 + 0))) < 1 ∧
      HasDerivAt (fun τ => √(1 + τ) * (1 + √(1 + τ)) / (1 + τ))
        ((3 / 2 * (1 + 0) - √(1 + 0) * (1 + √(1 + 0)) * 1) / (1 + 0) ^ 2) 0 ∧
      (3 / 2 * (1 + 0) - √(1 + 0) * (1 + √(1 + 0)) * 1) / (1 + 0) ^ 2 < (0 : ℝ) := by
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), -1 < τ := lt_mem_nhds (by norm_num)
  have hfa : ∀ᶠ τ in 𝓝 (0 : ℝ), √(1 + τ) * (1 + √(1 + τ)) *
      (1 - 1 / (1 + √(1 + τ) * (1 + √(1 + τ)) / (1 + √(1 + τ)))) = (1 + τ) * 1 := by
    filter_upwards [hev] with τ hτ
    have hs : 0 < √(1 + τ) := Real.sqrt_pos.2 (by linarith)
    have hsq : √(1 + τ) ^ 2 = 1 + τ := Real.sq_sqrt (by linarith)
    field_simp
    linear_combination hsq
  have hfb : ∀ᶠ τ in 𝓝 (0 : ℝ), (1 + √(1 + τ)) *
      (1 - 1 / (1 + (1 + √(1 + τ)) / (√(1 + τ) * (1 + √(1 + τ))))) = 1 := by
    filter_upwards [hev] with τ hτ
    have hs : 0 < √(1 + τ) := Real.sqrt_pos.2 (by linarith)
    field_simp
    ring
  have hs : HasDerivAt (fun τ : ℝ => √(1 + τ)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_sqrt (show (1 + 0 : ℝ) ≠ 0 by norm_num)).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add 1)
    exact h.congr_deriv (by simp)
  have hq : HasDerivAt (fun τ : ℝ => 1 + √(1 + τ)) (1 / 2) 0 := hs.const_add 1
  have hp : HasDerivAt (fun τ : ℝ => √(1 + τ) * (1 + √(1 + τ))) (3 / 2) 0 := by
    exact (hs.fun_mul hq).congr_deriv (by norm_num)
  have h1 : (1 : ℝ) < 1 + √(1 + 0) * (1 + √(1 + 0)) / (1 + √(1 + 0)) := by simp
  have h2 : (1 : ℝ) < 1 + (1 + √(1 + 0)) / (√(1 + 0) * (1 + √(1 + 0))) := by simp
  obtain ⟨⟨-, hpt⟩, -, -, -, -, hps, hps'⟩ := bertrand_tariff_termsOfTrade (ηs := fun u => 1 + u)
    (ηh := fun v => 1 + v) (cs := 1) hfa hfb hp hq
    ((hasDerivAt_id' _).const_add 1) ((hasDerivAt_id' _).const_add 1) (by simp) (by simp) h1 h2
    one_pos one_pos one_pos
  exact ⟨hfa, hfb, hp, hq, hpt, hps, hps'⟩

/-- Feenstra, fn 9 and p. 232 (Problem 7.7(b)): with `d_q q/d = -η` and `d_p p/d = η - 1`
(Problem 7.7(a)), along the home reaction curve `q = r(p)` home output `y = d(r(p), p)` rises
with `p` iff the reaction-curve elasticity `e = r' p/q` is below `(η - 1)/η`. -/
theorem bertrand_footnote_9 {yq yp r' p q y η : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : 0 < y)
    (hη0 : 0 < η) (hyq : yq * q / y = -η) (hyp : yp * p / y = η - 1) :
    0 < yq * r' + yp ↔ r' * p / q < (η - 1) / η := by
  have hyq' : yq = -η * y / q := by
    field_simp
    field_simp at hyq
    linarith
  have hyp' : yp = (η - 1) * y / p := by
    field_simp at hyp ⊢
    linarith
  rw [hyq', hyp', lt_div_iff₀ hη0]
  have hkey : -η * y / q * r' + (η - 1) * y / p = y / p * ((η - 1) - r' * p / q * η) := by
    field_simp
    ring
  rw [hkey]
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 (by positivity)
    nlinarith [div_pos hy hp]
  · intro h
    apply mul_pos (by positivity)
    linarith

/-- Feenstra, Problem 7.7(b), p. 252: along a differentiable home reaction curve `q = r(p)`
solving (7.28b) with constant marginal cost, with `η(q/p) > 1`, `η' > 0`, demand
`y = d(q, p)` with partial derivatives `d_q`, `d_p`, `η = -d_q q/d` and `d_p p/d = η - 1`
(Problem 7.7(a)): `dy/dp = d_q r' + d_p`, positive iff `e < (η - 1)/η` (fn 9), iff
`(q/p) η'/η < (η - 1)²`. -/
theorem problem_7_7_b {ηh r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {p₀ r' eh' c yq yp : ℝ}
    (hfoc : ∀ᶠ p in 𝓝 p₀, r p * (1 - 1 / ηh (r p / p)) = c)
    (hr : HasDerivAt r r' p₀) (hηh : HasDerivAt ηh eh' (r p₀ / p₀))
    (hr0 : 0 < r p₀) (hp0 : 0 < p₀) (hh1 : 1 < ηh (r p₀ / p₀)) (heh : 0 < eh')
    (hY : HasFDerivAt (fun w : ℝ × ℝ => Y w.1 w.2)
      (yq • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ) (r p₀, p₀))
    (hY0 : 0 < Y (r p₀) p₀) (hη : -(yq * r p₀) / Y (r p₀) p₀ = ηh (r p₀ / p₀))
    (hinc : yp * p₀ / Y (r p₀) p₀ = ηh (r p₀ / p₀) - 1) :
    HasDerivAt (fun p => Y (r p) p) (yq * r' + yp) p₀ ∧
      (0 < yq * r' + yp ↔ r' * p₀ / r p₀ < (ηh (r p₀ / p₀) - 1) / ηh (r p₀ / p₀)) ∧
      (0 < yq * r' + yp ↔ r p₀ / p₀ * eh' / ηh (r p₀ / p₀) < (ηh (r p₀ / p₀) - 1) ^ 2) := by
  have hd : HasDerivAt (fun p => Y (r p) p) (yq * r' + yp) p₀ := by
    have h := hY.comp_hasDerivAt (x := p₀) (f := fun p => (r p, p)) (hr.prodMk (hasDerivAt_id' p₀))
    exact h.congr_deriv (by simp)
  have hη0 : 0 < ηh (r p₀ / p₀) := by linarith
  have hyq : yq * r p₀ / Y (r p₀) p₀ = -ηh (r p₀ / p₀) := by
    rw [← hη, neg_div, neg_neg]
  have h9 := bertrand_footnote_9 (r' := r') hp0 hr0 hY0 hη0 hyq hinc
  refine ⟨hd, h9, ?_⟩
  rw [h9, (problem_7_6_a_home hfoc hr hηh hr0 hp0 hh1 heh).1]
  set η := ηh (r p₀ / p₀)
  set X := r p₀ / p₀ * eh'
  have hX : 0 < X := by positivity
  have hη1 : 0 < η - 1 := by linarith
  have he : X / η ^ 2 / ((1 - 1 / η) + X / η ^ 2) = X / (η * (η - 1) + X) := by
    field_simp
  have hden : 0 < η * (η - 1) + X := by positivity
  rw [he, div_lt_div_iff₀ hden hη0, div_lt_iff₀ hη0]
  constructor <;> intro h <;> nlinarith

/-- Feenstra, Problem 7.8, p. 252: under the hypotheses of `problem_7_6_c`, with import demand
`d*(p, q)` (expenditure fixed) homogeneous of degree `-1` in prices (unit income elasticity),
`η* = -d*_p p/d*` and constant marginal cost `c*`, foreign profits
`π* = p d*/(1 + τ) - c* d*` fall along the equilibrium path: by the envelope theorem
`dπ*/dτ = [p d*/(1 + τ)²] (A* (dq/dτ)(1 + τ)/q - 1) < 0`. -/
theorem problem_7_8 {ηs ηh pp qp : ℝ → ℝ} {Xs : ℝ → ℝ → ℝ} {τ₀ p' q' es' eh' cs c xp xq : ℝ}
    (hfa : ∀ᶠ τ in 𝓝 τ₀, pp τ * (1 - 1 / ηs (pp τ / qp τ)) = (1 + τ) * cs)
    (hfb : ∀ᶠ τ in 𝓝 τ₀, qp τ * (1 - 1 / ηh (qp τ / pp τ)) = c)
    (hp : HasDerivAt pp p' τ₀) (hq : HasDerivAt qp q' τ₀)
    (hηs : HasDerivAt ηs es' (pp τ₀ / qp τ₀)) (hηh : HasDerivAt ηh eh' (qp τ₀ / pp τ₀))
    (hp0 : 0 < pp τ₀) (hq0 : 0 < qp τ₀) (hs1 : 1 < ηs (pp τ₀ / qp τ₀))
    (hh1 : 1 < ηh (qp τ₀ / pp τ₀)) (hes : 0 < es') (heh : 0 < eh') (hcs : 0 < cs)
    (hX : HasFDerivAt (fun w : ℝ × ℝ => Xs w.1 w.2)
      (xp • ContinuousLinearMap.fst ℝ ℝ ℝ + xq • ContinuousLinearMap.snd ℝ ℝ ℝ) (pp τ₀, qp τ₀))
    (hXhom : ∀ μ : ℝ, 0 < μ → ∀ a b, Xs (μ * a) (μ * b) = μ⁻¹ * Xs a b)
    (hX0 : 0 < Xs (pp τ₀) (qp τ₀))
    (hη : ηs (pp τ₀ / qp τ₀) = -(xp * pp τ₀) / Xs (pp τ₀) (qp τ₀)) :
    ∃ d, HasDerivAt (fun τ => bertrandForeignProfit Xs (fun x => cs * x) τ (pp τ) (qp τ)) d τ₀ ∧
      d < 0 := by
  obtain ⟨hP, hQ, hAs, hBs, hAh, hBh, hτ⟩ := problem_7_6_c hfa hfb hp hq hηs hηh hp0 hq0 hs1 hh1
    hes heh hcs rfl rfl rfl rfl
  set η := ηs (pp τ₀ / qp τ₀)
  set As := 1 - 1 / η with hAsdef
  set Bs := pp τ₀ / qp τ₀ * es' / η ^ 2
  set Ah := 1 - 1 / ηh (qp τ₀ / pp τ₀)
  set Bh := qp τ₀ / pp τ₀ * eh' / ηh (qp τ₀ / pp τ₀) ^ 2
  set X := Xs (pp τ₀) (qp τ₀)
  -- the derivative of imports along the path
  have hXp : HasDerivAt (fun τ => Xs (pp τ) (qp τ)) (xp * p' + xq * q') τ₀ := by
    have h := hX.comp_hasDerivAt (x := τ₀) (f := fun τ => (pp τ, qp τ)) (hp.prodMk hq)
    exact h.congr_deriv (by simp)
  have hD := ((hp.fun_mul hXp).div ((hasDerivAt_id' τ₀).const_add 1) hτ.ne').fun_sub
    (hXp.const_mul cs)
  refine ⟨_, hD, ?_⟩
  -- Euler's relation for `d*` (degree `-1`) and the elasticity
  have hhom : ∀ μ : ℝ, 0 < μ → ∀ w : ℝ × ℝ,
      (fun w : ℝ × ℝ => Xs w.1 w.2) (μ • w) = μ ^ (-1 : ℝ) * (fun w : ℝ × ℝ => Xs w.1 w.2) w := by
    intro μ hμ w
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.rpow_neg_one]
    exact hXhom μ hμ w.1 w.2
  have he := bertrand_euler hhom hX
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at he
  have hη0 : 0 < η := by linarith
  have hxp : xp = -(η * X) / pp τ₀ := by
    rw [hη]
    field_simp
  have hxq : xq = (η - 1) * X / qp τ₀ := by
    rw [hxp] at he
    field_simp
    field_simp at he
    linear_combination he
  have hcsv : cs = pp τ₀ * As / (1 + τ₀) := by
    rw [hfa.self_of_nhds]
    field_simp
  have hp' : p' = As * (Ah + Bh) / (As * Ah + As * Bh + Bs * Ah) * pp τ₀ / (1 + τ₀) := by
    rw [← hP]
    field_simp
  have hq' : q' = As * Bh / (As * Ah + As * Bh + Bs * Ah) * qp τ₀ / (1 + τ₀) := by
    rw [← hQ]
    field_simp
  have hΔ : 0 < As * Ah + As * Bh + Bs * Ah := by positivity
  have hkey : ((p' * X + pp τ₀ * (xp * p' + xq * q')) * (1 + τ₀) - pp τ₀ * X * 1) /
        (1 + τ₀) ^ 2 - cs * (xp * p' + xq * q') =
      pp τ₀ * X / (1 + τ₀) ^ 2 * (As * (As * Bh / (As * Ah + As * Bh + Bs * Ah)) - 1) := by
    rw [hcsv, hxp, hxq, hp', hq', hAsdef]
    field_simp
    ring
  rw [hkey]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hAs1 : As < 1 := by
    rw [hAsdef, sub_lt_self_iff]
    positivity
  rw [sub_neg, ← mul_div_assoc, div_lt_one hΔ]
  nlinarith [mul_pos hAs hAh, mul_pos hBs hAh, mul_pos (mul_pos hAs hBh) (sub_pos.2 hAs1)]

end Feenstra.TariffsDumping
