/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib
import FeenstraTwoSectorModels.Ricardo

/-!
# Problems 11.1–11.3, 11.5 and 11.6 (Feenstra, Chapter 11, pp. 407–409)

(Problem 11.4 is in `FeenstraMultinationals.MatchingJointVenture`.)

* Problem 11.1 (Brecher and Díaz-Alejandro 1977): at fixed world prices with a tariff `t > 0`
  on the capital-intensive import, national income `I = wL + rK + t[d − y(K + K*)]` falls with
  the capital inflow, `dI/dK* = −t ∂y/∂K < 0`, by the Rybczynski effect of ch. 1
  (`problem_11_1`; the Rybczynski derivative is re-derived locally, as in ch. 1's
  `equation_1_14`, whose module cannot be imported in this build); utility `V(p, I)` with
  `∂V/∂I = 1` falls one for one;
* Problem 11.2: once the country is in autarky, with welfare `ψ(p) + w(p)L + r(p)K`
  (`ψ′ = −d`, Roy), the GDP identity `w′L + r′(K + K*) = y` and autarky `d = y`, welfare has
  derivative `−r′ K* p′`; with `p′ < 0` and `r′ > 0` (Stolper–Samuelson) the rental falls and
  welfare rises (`problem_11_2`, with the instance `problem_11_2_instance`);
* Problem 11.3: welfare decreasing then increasing in the inflow (`problem_11_3`), and at the end
  point the national income at unchanged factor prices equals the original GDP
  (`problem_11_3_endpoint`);
* Problem 11.5: with `F(K, L) = L φ(K/L)` the marginal products are `φ′(k)` and `φ(k) − kφ′(k)`
  (`problem_11_5_marginalProducts`); equal rentals give equal capital–labour ratios
  (`problem_11_5_a`) and equal wages (`problem_11_5_b`); an instance (`problem_11_5_instance`);
* Problem 11.6 (a): one sector, fixed capital: immigration lowers the wage, raises capital income,
  and raises natives' income (the triangle gain) (`problem_11_6_a`); (b) a Ricardian illustration
  (Davis and Weinstein 2002): with complete specialisation and equal Cobb–Douglas spending shares,
  migration to the home country lowers its terms of trade and the welfare of native home workers
  (`problem_11_6_b`, `problem_11_6_b_relSupply`, `problem_11_6_b_marketClearing`,
  `problem_11_6_b_instance`).
-/

namespace Feenstra.Multinationals

open Real Set Filter Topology

/-! ### Problems 11.1–11.3 (Brecher and Díaz-Alejandro 1977) -/

/-- Problem 11.1, p. 408: national income at fixed prices,
`I = wL + rK + t[d − y(K + K*)]`, with `y` the output of the import good as a function of the
capital inflow `K*`. -/
noncomputable def brecherDiazIncome (w r t L K d : ℝ) (y : ℝ → ℝ) (Ks : ℝ) : ℝ :=
  w * L + r * K + t * (d - y Ks)

/-- Problem 11.1, p. 408: at fixed prices (so fixed unit requirements), good 1 labour intensive
and good 2 the capital-intensive import, full employment with labour `L` and capital `K + K*`
near `K*`, the national income `I(K*)` has derivative `−t a1L/|A| < 0`: the capital inflow
raises output of the protected import good (Rybczynski), shrinks imports and tariff revenue, and
lowers welfare (`∂V/∂I = 1`). -/
theorem problem_11_1 {a1L a1K a2L a2K L K w r t d Ks : ℝ} {y1 y2 : ℝ → ℝ}
    (hdet : 0 < a1L * a2K - a2L * a1K) (h1L : 0 < a1L) (ht : 0 < t)
    (hfe : ∀ᶠ s in 𝓝 Ks, a1L * y1 s + a2L * y2 s = L ∧ a1K * y1 s + a2K * y2 s = K + s) :
    HasDerivAt (brecherDiazIncome w r t L K d y2) (-(t * (a1L / (a1L * a2K - a2L * a1K)))) Ks ∧
      -(t * (a1L / (a1L * a2K - a2L * a1K))) < 0 := by
  -- Rybczynski: by Cramer's rule `y2 = (a1L (K + K*) − a1K L)/|A|` near `K*`
  have hy2 : HasDerivAt y2 (a1L / (a1L * a2K - a2L * a1K)) Ks := by
    have h := ((((hasDerivAt_id Ks).const_add K).const_mul a1L).sub_const (a1K * L)).div_const
      (a1L * a2K - a2L * a1K)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    refine hfe.mono fun s hs => ?_
    simp only [id]
    rw [eq_div_iff hdet.ne', ← hs.2, ← hs.1]
    ring
  refine ⟨?_, by
    have : 0 < t * (a1L / (a1L * a2K - a2L * a1K)) := mul_pos ht (div_pos h1L hdet)
    linarith⟩
  have h := ((hasDerivAt_const Ks d).sub hy2).const_mul t |>.const_add (w * L + r * K)
  unfold brecherDiazIncome
  convert h using 1
  ring

/-- Problem 11.2, p. 409: in autarky the relative price `p(K*)` of the capital-intensive good is
endogenous. With welfare `ψ(p) + w(p)L + r(p)K` (quasi-linear, Roy's identity `ψ′ = −d`), the
GDP identity `w′L + r′(K + K*) = y` and autarky `d = y`, welfare has derivative `−r′ K* p′`.
If the inflow lowers `p` (`p′ < 0`) and `r′ > 0` (Stolper–Samuelson), the rental falls (a) and
welfare rises (b). -/
theorem problem_11_2 {p r w ψ d : ℝ → ℝ} {L K Ks p' r' w' y : ℝ}
    (hp : HasDerivAt p p' Ks) (hr : HasDerivAt r r' (p Ks)) (hw : HasDerivAt w w' (p Ks))
    (hψ : HasDerivAt ψ (-d (p Ks)) (p Ks)) (hGDP : w' * L + r' * (K + Ks) = y)
    (haut : d (p Ks) = y) (hp' : p' < 0) (hr' : 0 < r') (hKs : 0 < Ks) :
    HasDerivAt (fun s => r (p s)) (r' * p') Ks ∧ r' * p' < 0 ∧
      HasDerivAt (fun s => ψ (p s) + (w (p s) * L + r (p s) * K)) (-(r' * Ks * p')) Ks ∧
      0 < -(r' * Ks * p') := by
  refine ⟨hr.comp Ks hp, mul_neg_of_pos_of_neg hr' hp', ?_, ?_⟩
  · have h := (hψ.comp Ks hp).add (((hw.comp Ks hp).mul_const L).add
      ((hr.comp Ks hp).mul_const K))
    have : -(r' * Ks * p') = p' * (-y + (w' * L + r' * K)) := by
      rw [← hGDP]; ring
    exact h.congr_deriv (by rw [this, haut]; ring)
  · have : 0 < r' * Ks * (-p') := mul_pos (mul_pos hr' hKs) (by linarith)
    linarith

/-- Problem 11.2, non-vacuity: the hypotheses of `problem_11_2` hold for `p(s) = −s`,
`r(p) = p`, `w = 0`, `ψ(p) = −2p`, `d = 2`, `L = K = K* = 1`. -/
theorem problem_11_2_instance :
    HasDerivAt (fun s : ℝ => -s) (-1) 1 ∧ HasDerivAt (fun q : ℝ => q) 1 ((fun s : ℝ => -s) 1) ∧
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 ((fun s : ℝ => -s) 1) ∧
      HasDerivAt (fun q : ℝ => -2 * q) (-(fun _ : ℝ => (2 : ℝ)) ((fun s : ℝ => -s) 1))
        ((fun s : ℝ => -s) 1) ∧
      (0 : ℝ) * 1 + 1 * (1 + 1) = 2 ∧ (fun _ : ℝ => (2 : ℝ)) ((fun s : ℝ => -s) 1) = 2 ∧
      (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := by
  refine ⟨(hasDerivAt_id 1).neg, hasDerivAt_id _, hasDerivAt_const _ _, ?_, by norm_num,
    rfl, by norm_num, one_pos, one_pos⟩
  have := (hasDerivAt_id ((fun s : ℝ => -s) 1)).const_mul (-2 : ℝ)
  simpa using this

/-- Problem 11.3, p. 409: if welfare is continuous on `[a, c]`, decreasing on `(a, e)` (problem
11.1, inflow at fixed prices) and increasing on `(e, c)` (problem 11.2, autarky), it is
U-shaped with its minimum at the autarky point `e`. -/
theorem problem_11_3 {V : ℝ → ℝ} {a e c : ℝ} (hae : a < e) (hec : e < c)
    (hcont : ContinuousOn V (Icc a c)) (h1 : ∀ s ∈ Ioo a e, deriv V s < 0)
    (h2 : ∀ s ∈ Ioo e c, 0 < deriv V s) :
    StrictAntiOn V (Icc a e) ∧ StrictMonoOn V (Icc e c) ∧ V e < V a ∧ V e < V c := by
  have hA : StrictAntiOn V (Icc a e) :=
    strictAntiOn_of_deriv_neg (convex_Icc a e) (hcont.mono (Icc_subset_Icc le_rfl hec.le))
      (by rw [interior_Icc]; exact h1)
  have hM : StrictMonoOn V (Icc e c) :=
    strictMonoOn_of_deriv_pos (convex_Icc e c) (hcont.mono (Icc_subset_Icc hae.le le_rfl))
      (by rw [interior_Icc]; exact h2)
  exact ⟨hA, hM, hA ⟨le_rfl, hae.le⟩ ⟨hae.le, le_rfl⟩ hae,
    hM ⟨le_rfl, hec.le⟩ ⟨hec.le, le_rfl⟩ hec⟩

/-- Problem 11.3, p. 409, end point: when the full capital flow restores the free-trade factor
prices `(w, r)` (Mundell), national income after paying `r K*` to foreign capital equals the
original free-trade GDP `wL + rK`, so welfare at the end point equals free-trade welfare. -/
theorem problem_11_3_endpoint (w r L K Ks : ℝ) :
    w * L + r * (K + Ks) - r * Ks = w * L + r * K := by ring

/-! ### Problem 11.5 -/

/-- Problem 11.5, p. 409: for `F(K, L) = L φ(K/L)` (CRS) with `L > 0`, the rental is
`∂F/∂K = φ′(K/L)` and the wage is `∂F/∂L = φ(K/L) − (K/L) φ′(K/L)`. -/
theorem problem_11_5_marginalProducts {φ : ℝ → ℝ} {φ' K L : ℝ} (hL : 0 < L)
    (hφ : HasDerivAt φ φ' (K / L)) :
    HasDerivAt (fun K' => L * φ (K' / L)) φ' K ∧
      HasDerivAt (fun L' => L' * φ (K / L')) (φ (K / L) - K / L * φ') L := by
  constructor
  · have h := (hφ.comp K ((hasDerivAt_id K).div_const L)).const_mul L
    exact h.congr_deriv (by field_simp)
  · have hq := (hasDerivAt_const L K).div (hasDerivAt_id L) hL.ne'
    have h := (hasDerivAt_id L).mul (hφ.comp L hq)
    exact h.congr_deriv (by simp only [id, Function.comp_apply]; field_simp; ring)

/-- Problem 11.5 (a), p. 409: with identical technologies whose marginal product of capital
`φ′` is strictly decreasing in `k = K/L`, equal rentals imply equal capital–labour (so equal
labour–capital) ratios. -/
theorem problem_11_5_a {φ' : ℝ → ℝ} (hφ' : StrictAntiOn φ' (Ioi 0)) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hr : φ' k₁ = φ' k₂) : k₁ = k₂ :=
  hφ'.injOn hk₁ hk₂ hr

/-- Problem 11.5 (b), p. 409: therefore wages `φ(k) − kφ′(k)` are equal across countries. -/
theorem problem_11_5_b {φ φ' : ℝ → ℝ} (hφ' : StrictAntiOn φ' (Ioi 0)) {k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hr : φ' k₁ = φ' k₂) :
    φ k₁ - k₁ * φ' k₁ = φ k₂ - k₂ * φ' k₂ := by
  rw [problem_11_5_a hφ' hk₁ hk₂ hr]

/-- Problem 11.5, instance: Cobb–Douglas `φ(k) = k^a`, `0 < a < 1`, has strictly decreasing
marginal product `a k^{a−1}`. -/
theorem problem_11_5_instance {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (fun k : ℝ => a * k ^ (a - 1)) (Ioi 0) ∧
      ∀ k > 0, HasDerivAt (fun k : ℝ => k ^ a) (a * k ^ (a - 1)) k := by
  refine ⟨fun x hx y _ hxy => ?_, fun k hk => Real.hasDerivAt_rpow_const (Or.inl hk.ne')⟩
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) ha

/-! ### Problem 11.6 -/

/-- Problem 11.6 (a), p. 409: one sector, fixed capital, output price one, output `f(N)` with
strictly decreasing marginal product `f′`. Immigration of `M > 0` workers into a labour force
`L > 0` lowers the wage `f′`, raises capital income `f(N) − N f′(N)`, and raises natives' income
(GDP net of the migrants' wages) by the triangle `f(L+M) − f(L) − f′(L+M) M > 0`. -/
theorem problem_11_6_a {f f' : ℝ → ℝ} (hd : ∀ N > 0, HasDerivAt f (f' N) N)
    (hanti : StrictAntiOn f' (Ioi 0)) {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    f' (L + M) < f' L ∧ f L - L * f' L < f (L + M) - (L + M) * f' (L + M) ∧
      f L < f (L + M) - f' (L + M) * M := by
  have hLM : L < L + M := by linarith
  have hw : f' (L + M) < f' L := hanti hL (show (0 : ℝ) < L + M by linarith) hLM
  have hcont : ContinuousOn f (Icc L (L + M)) := fun x hx =>
    (hd x (lt_of_lt_of_le hL hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' hLM hcont
    (fun x hx => hd x (lt_trans hL hx.1))
  have hc' : f' (L + M) < f' c := hanti (lt_trans hL hc.1) (show (0 : ℝ) < L + M by linarith) hc.2
  rw [show L + M - L = M by ring, eq_div_iff hM.ne'] at hfc
  have htri : f L < f (L + M) - f' (L + M) * M := by nlinarith
  refine ⟨hw, ?_, htri⟩
  nlinarith

/-- Problem 11.6 (b): the relative price `p = p₁/p₂` of the home good when home (labour
`L + M`) specialises in good 1 and foreign (labour `L* − M`) in good 2, with equal Cobb–Douglas
spending shares (`p₁Y₁ = p₂Y₂`). -/
noncomputable def problemF2MigrationRelPrice (a₁ a₂' L Ls M : ℝ) : ℝ :=
  ((Ls - M) / a₂') / ((L + M) / a₁)

/-- Problem 11.6 (b): welfare of a native home worker with wage `w` (good 2 the numeraire) and
equal Cobb–Douglas shares, `w/(2√p)`, at the Ricardian wage `max(p/a₁, 1/a₂)` of ch. 1. -/
noncomputable def problemF2NativeWelfare (a₁ a₂ p : ℝ) : ℝ :=
  Feenstra.TwoSectorModels.ricardoWage a₁ a₂ p / (2 * Real.sqrt p)

/-- Problem 11.6 (b): with equal Cobb–Douglas spending shares, demand for good 1 equals supply,
`(p₁Y₁ + p₂Y₂)/(2p₁) = Y₁`, exactly when `p₁Y₁ = p₂Y₂`. -/
theorem problem_11_6_b_marketClearing {p₁ p₂ Y₁ Y₂ : ℝ} (hp₁ : 0 < p₁) :
    (p₁ * Y₁ + p₂ * Y₂) / (2 * p₁) = Y₁ ↔ p₁ * Y₁ = p₂ * Y₂ := by
  rw [div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- Problem 11.6 (b): between the autarky prices, the ch. 1 world relative supply at the price
`p(M)` is the single value `((L+M)/a₁)/((L*−M)/a₂*) = 1/p(M)`, equal to the Cobb–Douglas
relative demand `p₂/p₁`. -/
theorem problem_11_6_b_relSupply {a₁ a₂ a₁' a₂' L Ls M : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₂' : 0 < a₂') (hLM : 0 < L + M) (hLsM : 0 < Ls - M)
    (hp : a₁ / a₂ < problemF2MigrationRelPrice a₁ a₂' L Ls M)
    (hp' : problemF2MigrationRelPrice a₁ a₂' L Ls M < a₁' / a₂') :
    Feenstra.TwoSectorModels.ricardoWorldRelSupply a₁ a₂ (L + M) a₁' a₂' (Ls - M)
        (problemF2MigrationRelPrice a₁ a₂' L Ls M) =
      {1 / problemF2MigrationRelPrice a₁ a₂' L Ls M} := by
  rw [Feenstra.TwoSectorModels.ricardo_relSupply_between ha₁ ha₂ hLM ha₂' hLsM hp hp']
  unfold problemF2MigrationRelPrice
  rw [one_div_div]

/-- Problem 11.6 (b), p. 409 (Davis and Weinstein 2002): while home stays specialised in good 1
(`p(M) ≥ a₁/a₂`) for migrations `M ∈ [0, M̄]`, `M̄ < L*`, labour flowing from foreign to home
lowers the home terms of trade `p(M)` and strictly lowers the welfare of native home workers. -/
theorem problem_11_6_b {a₁ a₂ a₂' L Ls Mbar : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₂' : 0 < a₂')
    (hL : 0 < L)
    (hMbar : Mbar < Ls)
    (hspec : ∀ M ∈ Icc 0 Mbar, a₁ / a₂ ≤ problemF2MigrationRelPrice a₁ a₂' L Ls M) :
    StrictAntiOn (problemF2MigrationRelPrice a₁ a₂' L Ls) (Icc 0 Mbar) ∧
      StrictAntiOn
        (fun M => problemF2NativeWelfare a₁ a₂ (problemF2MigrationRelPrice a₁ a₂' L Ls M))
        (Icc 0 Mbar) := by
  have hpos : ∀ M ∈ Icc 0 Mbar, 0 < problemF2MigrationRelPrice a₁ a₂' L Ls M := fun M hM => by
    unfold problemF2MigrationRelPrice
    have : 0 < Ls - M := by linarith [hM.2]
    have : 0 < L + M := by linarith [hM.1]
    positivity
  have hanti : StrictAntiOn (problemF2MigrationRelPrice a₁ a₂' L Ls) (Icc 0 Mbar) := by
    intro x hx y hy hxy
    unfold problemF2MigrationRelPrice
    have h1 : 0 < Ls - y := by linarith [hy.2]
    have h2 : 0 < L + x := by linarith [hx.1]
    have h3 : 0 < L + y := by linarith [hy.1]
    have h4 : 0 < Ls - x := by linarith [hx.2]
    rw [div_lt_div_iff₀ (div_pos h3 ha₁) (div_pos h2 ha₁)]
    have : (Ls - y) / a₂' * ((L + x) / a₁) < (Ls - x) / a₂' * ((L + y) / a₁) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith
    exact this
  refine ⟨hanti, fun x hx y hy hxy => ?_⟩
  have hW : ∀ M ∈ Icc 0 Mbar,
      problemF2NativeWelfare a₁ a₂ (problemF2MigrationRelPrice a₁ a₂' L Ls M) =
        Real.sqrt (problemF2MigrationRelPrice a₁ a₂' L Ls M) / (2 * a₁) := by
    intro M hM
    have hp := hpos M hM
    unfold problemF2NativeWelfare Feenstra.TwoSectorModels.ricardoWage
    have hle : 1 / a₂ ≤ problemF2MigrationRelPrice a₁ a₂' L Ls M / a₁ :=
      calc 1 / a₂ = (a₁ / a₂) / a₁ := by field_simp
        _ ≤ problemF2MigrationRelPrice a₁ a₂' L Ls M / a₁ :=
          div_le_div_of_nonneg_right (hspec M hM) ha₁.le
    rw [max_eq_left hle]
    have hs : 0 < Real.sqrt (problemF2MigrationRelPrice a₁ a₂' L Ls M) := Real.sqrt_pos.2 hp
    have hsq := Real.mul_self_sqrt hp.le
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(2 * a₁)) * hsq
  dsimp only
  rw [hW x hx, hW y hy]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (hpos y hy).le (hanti hx hy hxy))
    (by positivity)

/-- Problem 11.6 (b), non-vacuity: with `a₁ = a₂ = a₂* = 1`, `L = 1`, `L* = 3`, home stays
specialised in good 1 for migrations `M ∈ [0, 1]` (`p(M) = (3 − M)/(1 + M) ≥ 1`). -/
theorem problem_11_6_b_instance :
    ∀ M ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 1 ≤ problemF2MigrationRelPrice 1 1 1 3 M := by
  intro M hM
  unfold problemF2MigrationRelPrice
  rw [div_one, div_one, div_one, le_div_iff₀ (by linarith [hM.1])]
  linarith [hM.2]

end Feenstra.Multinationals
