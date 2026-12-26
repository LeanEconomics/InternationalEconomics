/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraDiscreteChoice.ContinuousQuantities
import FeenstraDiscreteChoice.GEVLaw

/-! # McFadden's Theorem 1 and Theorem 2 for a general generator

Feenstra, Appendix B, Theorem 1 (pp. 430–431) and Theorem 2 (p. 438), with the probabilities and
expectations taken under the actual generalised extreme value law of `GEVLaw`.

* `gevMax u ε = max_k (u_k + ε_k)`; `gevMax_law`: under the law with generator `H` it is Gumbel
  with location `ln H(e^u)`; `gev_expectedMaximum`: `E max_k (u_k + ε_k) = G(u) + γ`, (B.5).
* `gevChoiceEvent u j` (B.2) and `gevStrictChoiceEvent u j` (no ties).
  `gev_choiceProbability_hasDerivAt`: raising `u_j` by `h` raises the maximum by at least
  `h 1{j chosen}`, so the choice probability is a subgradient of `E max`, hence `P_j = ∂G/∂u_j`
  (B.6). The proof covers weak and strict choice alike, so ties have probability zero:
  `gevChoice_ties_null`, `gevChoice_ae_existsUnique`.
* `gev_choiceProbability`: `P_j = e^{u_j} H_j(e^u) / H(e^u)`;
  `gev_choiceProbability_eq_diagonal_integral`: the hypothesis `hP` of
  `mcfadden_choiceProbability` holds for every such law; `gev_choiceProbability_sum_one`.
* **Theorem 1** `mcfadden_theorem1`: law, (B.5) and (B.6) from conditions (i)–(iii) alone.
* **Theorem 2** `continuousChoiceTheorem2_a_gev`, `continuousChoiceTheorem2_b_gev` and
  `continuousChoice_theorem2`: parts (a) and (b) from conditions (i)–(iii) alone.
-/

namespace Feenstra.DiscreteChoice

open MeasureTheory Real Set Filter Topology Function

variable {ι : Type*}

/-- The highest utility `max_k (u_k + ε_k)` over a finite set of alternatives. -/
noncomputable def gevMax [Fintype ι] [Nonempty ι] (u ε : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => u k + ε k

/-- The choice event of (B.2), Feenstra p. 430: `j` gives the (weakly) highest utility. -/
def gevChoiceEvent (u : ι → ℝ) (j : ι) : Set (ι → ℝ) :=
  {ε | ∀ k, u k + ε k ≤ u j + ε j}

/-- The event that `j` gives strictly higher utility than every other alternative. -/
def gevStrictChoiceEvent (u : ι → ℝ) (j : ι) : Set (ι → ℝ) :=
  {ε | ∀ k, k ≠ j → u k + ε k < u j + ε j}

theorem gevStrictChoiceEvent_subset (u : ι → ℝ) (j : ι) :
    gevStrictChoiceEvent u j ⊆ gevChoiceEvent u j := by
  intro ε h k
  by_cases hk : k = j
  · rw [hk]
  · exact (h k hk).le

theorem gevChoiceEvent_measurableSet [Finite ι] (u : ι → ℝ) (j : ι) :
    MeasurableSet (gevChoiceEvent u j) := by
  unfold gevChoiceEvent
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le
    (measurable_const.add (measurable_pi_apply k)) (measurable_const.add (measurable_pi_apply j))

theorem gevStrictChoiceEvent_measurableSet [Finite ι] (u : ι → ℝ) (j : ι) :
    MeasurableSet (gevStrictChoiceEvent u j) := by
  unfold gevStrictChoiceEvent
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_lt
    (measurable_const.add (measurable_pi_apply k)) (measurable_const.add (measurable_pi_apply j))

theorem gevMax_ge [Fintype ι] [Nonempty ι] (u ε : ι → ℝ) (k : ι) : u k + ε k ≤ gevMax u ε :=
  Finset.le_sup' (fun k => u k + ε k) (Finset.mem_univ k)

theorem gevMax_le [Fintype ι] [Nonempty ι] {u ε : ι → ℝ} {c : ℝ} (h : ∀ k, u k + ε k ≤ c) :
    gevMax u ε ≤ c :=
  Finset.sup'_le _ _ fun k _ => h k

theorem gevMax_measurable [Fintype ι] [Nonempty ι] (u : ι → ℝ) : Measurable (gevMax u) := by
  have h := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (f := fun k (ε : ι → ℝ) => u k + ε k)
    (fun k _ => measurable_const.add (measurable_pi_apply k))
  convert h using 1
  funext ε
  simp [gevMax, Finset.sup'_apply]

theorem gevMax_preimage_Iic [Fintype ι] [Nonempty ι] (u : ι → ℝ) (t : ℝ) :
    gevMax u ⁻¹' Iic t = Set.pi univ fun k => Iic (t - u k) := by
  ext ε
  simp only [mem_preimage, mem_Iic, gevMax, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
    Set.mem_pi, Set.mem_univ]
  exact forall_congr' fun k => by constructor <;> intro h <;> linarith

/-- Under the law with generator `H`, the maximum utility is Gumbel with location `ln H(e^u)`. -/
theorem gevMax_law [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) :
    μ.map (gevMax u) = gumbelMeasure.map fun x => x + gevG H u := by
  have := hμ.1
  have hup : ∀ k, 0 < (fun k => exp (u k)) k := fun k => exp_pos _
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (gevMax_measurable u) measurableSet_Iic, gevMax_preimage_Iic, hμ.2,
    gumbelMeasure_map_add_Iic]
  have hx : (fun k => exp (-(t - u k))) = exp (-t) • fun k => exp (u k) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, ← exp_add]
    congr 1
    ring
  unfold gevCDF gevG
  rw [hx, hH.1 _ hup _ (exp_pos _), show -(t - log (H fun k => exp (u k))) =
    -t + log (H fun k => exp (u k)) by ring, exp_add, exp_log (gevConditions_pos hH hup)]

theorem gevMax_integrable [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) :
    Integrable (gevMax u) μ := by
  have := gumbelMeasure_isProbabilityMeasure
  have h1 : Integrable (fun x : ℝ => x) (gumbelMeasure.map fun x => x + gevG H u) := by
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_add_const _).aemeasurable).2
        (gumbelMeasure_integrable_id.add (integrable_const _))
  rw [← gevMax_law hH hμ u] at h1
  exact (integrable_map_measure aestronglyMeasurable_id (gevMax_measurable u).aemeasurable).1 h1

/-- Feenstra (B.5), p. 431, for every generator satisfying (i)–(iii): expected maximum utility is
`G(u) = ln H(e^u)` up to a constant, and the constant is Euler's `γ`. -/
theorem gev_expectedMaximum [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) :
    ∫ ε, gevMax u ε ∂μ = gevG H u + eulerMascheroniConstant := by
  have := gumbelMeasure_isProbabilityMeasure
  rw [show (∫ ε, gevMax u ε ∂μ) = ∫ x, x ∂(μ.map (gevMax u)) from
      (integral_map (gevMax_measurable u).aemeasurable aestronglyMeasurable_id).symm,
    gevMax_law hH hμ, integral_map (measurable_add_const _).aemeasurable
      (aestronglyMeasurable_id (α := ℝ)) (f := fun x : ℝ => x),
    integral_add gumbelMeasure_integrable_id (integrable_const _), gumbelMean]
  simp [add_comm]

/-- The envelope inequality behind (B.6): changing `u_j` by `h` changes the maximum utility by at
least `h` when `j` is chosen and by at least `0` otherwise. `E` is any event between strict and
weak choice of `j`. -/
theorem gevMax_update_ge [Fintype ι] [DecidableEq ι] [Nonempty ι] (u ε : ι → ℝ) (j : ι) (t : ℝ)
    {E : Set (ι → ℝ)} (h1 : gevStrictChoiceEvent u j ⊆ E) (h2 : E ⊆ gevChoiceEvent u j) :
    gevMax u ε + E.indicator (fun _ => t - u j) ε ≤ gevMax (update u j t) ε := by
  by_cases hε : ε ∈ E
  · rw [indicator_of_mem hε]
    have h3 : gevMax u ε ≤ u j + ε j := gevMax_le (h2 hε)
    have h4 := gevMax_ge (update u j t) ε j
    rw [update_self] at h4
    linarith
  · rw [indicator_of_notMem hε, add_zero]
    have hns : ε ∉ gevStrictChoiceEvent u j := fun h => hε (h1 h)
    simp only [gevStrictChoiceEvent, mem_ofPred_eq, not_forall, not_lt] at hns
    obtain ⟨i, hij, hi⟩ := hns
    refine gevMax_le fun k => ?_
    by_cases hk : k = j
    · have h4 := gevMax_ge (update u j t) ε i
      rw [update_of_ne hij] at h4
      rw [hk]
      exact hi.trans h4
    · have h4 := gevMax_ge (update u j t) ε k
      rwa [update_of_ne hk] at h4

/-- The probability of any event between strict and weak choice of `j` is `∂G/∂u_j`: it is a
subgradient of the differentiable function `t ↦ E max = G(u_1, …, t, …, u_N) + γ`. -/
theorem gev_choiceProbability_between [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) (j : ι)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) (h1 : gevStrictChoiceEvent u j ⊆ E)
    (h2 : E ⊆ gevChoiceEvent u j) {Hj : ℝ}
    (hHj : HasDerivAt (fun t => H (update (fun k => exp (u k)) j t)) Hj (exp (u j))) :
    μ.real E = exp (u j) * Hj / H fun k => exp (u k) := by
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨j⟩
  have := hμ.1
  have hd := gevG_hasDerivAt (Hj := fun _ => Hj) u hHj (gevConditions_pos hH fun k => exp_pos (u k))
  have hge : ∀ t, gevG H u + μ.real E * (t - u j) ≤ gevG H (update u j t) := by
    intro t
    have hi : Integrable (E.indicator fun _ => t - u j) μ := (integrable_const _).indicator hE
    have h3 := integral_mono ((gevMax_integrable hH hμ u).add hi)
      (gevMax_integrable hH hμ (update u j t)) fun ε => gevMax_update_ge u ε j t h1 h2
    simp only [Pi.add_apply] at h3
    rw [integral_add (gevMax_integrable hH hμ u) hi, gev_expectedMaximum hH hμ,
      gev_expectedMaximum hH hμ, integral_indicator_const _ hE, smul_eq_mul] at h3
    linarith
  have hd2 := hd.sub (((hasDerivAt_id (u j)).sub_const (u j)).const_mul (μ.real E))
  have hmin : IsLocalMin ((fun t => gevG H (update u j t)) -
      fun t => μ.real E * (id t - u j)) (u j) := by
    refine Eventually.of_forall fun t => ?_
    have := hge t
    simp only [Pi.sub_apply, id_eq, update_eq_self, sub_self, mul_zero, sub_zero]
    linarith
  have h0 := hmin.hasDerivAt_eq_zero hd2
  linarith

/-- Feenstra (B.6), p. 431, computed: the probability (B.2) that `j` is chosen is
`P_j = e^{u_j} H_j(e^u) / H(e^u)`. -/
theorem gev_choiceProbability [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) (j : ι) {Hj : ℝ}
    (hHj : HasDerivAt (fun t => H (update (fun k => exp (u k)) j t)) Hj (exp (u j))) :
    μ.real (gevChoiceEvent u j) = exp (u j) * Hj / H fun k => exp (u k) := by
  have := Fintype.ofFinite ι
  exact gev_choiceProbability_between hH hμ u j (gevChoiceEvent_measurableSet u j)
    (gevStrictChoiceEvent_subset u j) le_rfl hHj

/-- Feenstra (B.6), p. 431, for every generator satisfying (i)–(iii): the choice probability is
`P_j = ∂G/∂u_j`. No formula for the probability is assumed. -/
theorem gev_choiceProbability_hasDerivAt [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => gevG H (update u j t)) (μ.real (gevChoiceEvent u j)) (u j) := by
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨j⟩
  obtain ⟨D, hD⟩ := hH.2.2
  have hup : ∀ k, 0 < (fun k => exp (u k)) k := fun k => exp_pos _
  have h := (gevMixedSigns_firstOrderSign hD _ hup j).1
  rw [gev_choiceProbability hH hμ u j h]
  exact gevG_hasDerivAt u h (gevConditions_pos hH hup)

/-- The hypothesis `hP` of `mcfadden_choiceProbability` (the diagonal-integral formula for the
choice probability) holds for the law of every generator satisfying (i)–(iii). -/
theorem gev_choiceProbability_eq_diagonal_integral [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) {j : ι}
    {Hj : (ι → ℝ) → ℝ}
    (hder : ∀ x : ι → ℝ, (∀ k, 0 < x k) → HasDerivAt (fun t => H (update x j t)) (Hj x) (x j)) :
    μ.real (gevChoiceEvent u j) = ∫ t, gevDensityJ H Hj j (fun k => t + u j - u k) := by
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨j⟩
  rw [gev_diagonal_integral hH.1 hder u (gevConditions_pos hH fun k => exp_pos (u k))]
  exact gev_choiceProbability hH hμ u j (hder _ fun k => exp_pos _)

/-- Ties are null: weak and strict choice of `j` differ by an event of probability zero. -/
theorem gevChoice_ties_null [Finite ι] {H : (ι → ℝ) → ℝ} [DecidableEq ι]
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) (j : ι) :
    μ (gevChoiceEvent u j \ gevStrictChoiceEvent u j) = 0 := by
  have := Fintype.ofFinite ι
  have := hμ.1
  obtain ⟨D, hD⟩ := hH.2.2
  have h := (gevMixedSigns_firstOrderSign hD (fun k => exp (u k)) (fun k => exp_pos _) j).1
  have h1 := gev_choiceProbability hH hμ u j h
  have h2 := gev_choiceProbability_between hH hμ u j (gevStrictChoiceEvent_measurableSet u j)
    le_rfl (gevStrictChoiceEvent_subset u j) h
  rw [← measureReal_eq_zero_iff, measureReal_sdiff (gevStrictChoiceEvent_subset u j)
    (gevStrictChoiceEvent_measurableSet u j), h1, h2, sub_self]

/-- With probability one exactly one alternative maximises utility. -/
theorem gevChoice_ae_existsUnique [Finite ι] [DecidableEq ι] [Nonempty ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) (u : ι → ℝ) :
    ∀ᵐ ε ∂μ, ∃! j, ε ∈ gevChoiceEvent u j := by
  have := Fintype.ofFinite ι
  have h : ∀ᵐ ε ∂μ, ∀ j, ε ∉ gevChoiceEvent u j \ gevStrictChoiceEvent u j :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (gevChoice_ties_null hH hμ u j)
  filter_upwards [h] with ε hε
  obtain ⟨j, hj⟩ := Finite.exists_max fun k => u k + ε k
  refine ⟨j, hj, fun i hi => ?_⟩
  by_contra hij
  have hs : ε ∈ gevStrictChoiceEvent u j := by
    by_contra hns
    exact hε j ⟨hj, hns⟩
  exact absurd (hi j) (not_le.2 (hs i hij))

/-- The choice probabilities of a generalised extreme value law sum to one. -/
theorem gev_choiceProbability_sum_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : (ι → ℝ) → ℝ} (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ)
    (u : ι → ℝ) : ∑ j, μ.real (gevChoiceEvent u j) = 1 := by
  have := hμ.1
  have h1 : ∀ j, μ.real (gevChoiceEvent u j) =
      ∫ ε, (gevChoiceEvent u j).indicator (fun _ => (1 : ℝ)) ε ∂μ := fun j => by
    rw [integral_indicator_const _ (gevChoiceEvent_measurableSet u j)]
    simp
  simp_rw [h1]
  rw [← integral_finsetSum _ fun j _ =>
    (integrable_const (1 : ℝ)).indicator (gevChoiceEvent_measurableSet u j)]
  have h2 : ∀ᵐ ε ∂μ, ∑ j, (gevChoiceEvent u j).indicator (fun _ => (1 : ℝ)) ε = 1 := by
    filter_upwards [gevChoice_ae_existsUnique hH hμ u] with ε hε
    obtain ⟨j, hj, huniq⟩ := hε
    rw [Finset.sum_eq_single j]
    · exact indicator_of_mem hj _
    · exact fun i _ hij => indicator_of_notMem (fun h => hij (huniq i h)) _
    · simp
  rw [integral_congr_ae h2]
  simp

/-- **Theorem 1 (McFadden 1978, 1981)**, Feenstra pp. 430–431, in full. Let `H` satisfy (i)–(iii).
Then there is exactly one probability law with CDF `F(ε) = exp(-H(e^{-ε}))` (B.4), and under it,
for all utilities `u`: expected maximum utility is `G(u) = ln H(e^u)` plus Euler's constant (B.5),
and the probability (B.2) of choosing `j` is `∂G/∂u_j` (B.6). -/
theorem mcfadden_theorem1 [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) :
    (∃! μ : Measure (ι → ℝ), gevLaw H μ) ∧
      ∀ μ : Measure (ι → ℝ), gevLaw H μ → ∀ u : ι → ℝ,
        Integrable (gevMax u) μ ∧
        ∫ ε, gevMax u ε ∂μ = gevG H u + eulerMascheroniConstant ∧
        ∀ j, HasDerivAt (fun t => gevG H (update u j t)) (μ.real (gevChoiceEvent u j)) (u j) :=
  ⟨mcfadden_gevLaw_existsUnique hH, fun _ hμ u => ⟨gevMax_integrable hH hμ u,
    gev_expectedMaximum hH hμ u, fun j => gev_choiceProbability_hasDerivAt hH hμ u j⟩⟩

theorem gevHomogeneous_continuousChoice {H : (ι → ℝ) → ℝ} (hH : gevHomogeneous H) :
    continuousChoiceHomogeneous H :=
  fun t ht x hx => hH x hx t ht

/-- **Theorem 2 (a)**, Feenstra p. 438, with the probability (B.22) taken under the law of `H`: for
`H` satisfying (i)–(iii), the expected demand `c_j P_j` of (B.24), with `c_j` from Roy's identity
(B.23), is `-(∂G/∂p_j)/(∂G/∂y)` for `G` of (B.25), whose derivatives exist. -/
theorem continuousChoiceTheorem2_a_gev [Finite ι] [DecidableEq ι] {H : (ι → ℝ) → ℝ}
    (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ) {φ : ι → ℝ → ℝ} {p : ι → ℝ}
    {y φ' e Vp Vy : ℝ} (j : ι) (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k))
    (hφ' : HasDerivAt (φ j) φ' (p j))
    (hVp : HasDerivAt (fun t => log y - log (φ j t) + e) Vp (p j))
    (hVy : HasDerivAt (fun t => log t - log (φ j (p j)) + e) Vy y) :
    ∃ Gp Gy : ℝ,
      HasDerivAt (fun t => continuousChoiceAggregate H φ (update p j t) y) Gp (p j) ∧
      HasDerivAt (fun t => continuousChoiceAggregate H φ p t) Gy y ∧
      continuousChoiceExpectedDemand (-(Vp / Vy))
        (μ.real (gevChoiceEvent (continuousChoiceUtility φ p y) j)) = -(Gp / Gy) := by
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨j⟩
  obtain ⟨D, hD⟩ := hH.2.2
  have hinv : ∀ k, 0 < (fun k => (φ k (p k))⁻¹) k := fun k => inv_pos.2 (hφ k)
  have hHj := (gevMixedSigns_firstOrderSign hD _ hinv j).1
  have hpos := gevConditions_pos hH hinv
  have hGp := continuousChoiceAggregate_hasDerivAt_price (y := y) j (hφ j) hpos hHj hφ'
  have hGy := continuousChoiceAggregate_hasDerivAt_income (H := H) (φ := φ) (p := p) hy
  exact ⟨_, _, hGp, hGy, continuousChoiceTheorem2_a (gevHomogeneous_continuousChoice hH.1) j hy hφ
    hpos hHj hφ' (gev_choiceProbability_hasDerivAt hH hμ _ j) hVp hVy hGp hGy⟩

/-- **Theorem 2 (b)**, Feenstra p. 438, with the expectation taken under the law of `H`: for `H`
satisfying (i)–(iii), the expected value of the highest utility (B.21) is `G` of (B.25) plus
Euler's constant. -/
theorem continuousChoiceTheorem2_b_gev [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : (ι → ℝ) → ℝ} (hH : gevConditions H) {μ : Measure (ι → ℝ)} (hμ : gevLaw H μ)
    {φ : ι → ℝ → ℝ} {p : ι → ℝ} {y : ℝ} (hy : 0 < y) (hφ : ∀ k, 0 < φ k (p k)) :
    ∫ ε, gevMax (continuousChoiceUtility φ p y) ε ∂μ =
      continuousChoiceAggregate H φ p y + eulerMascheroniConstant :=
  continuousChoiceTheorem2_b (Emax := fun u => ∫ ε, gevMax u ε ∂μ)
    (gevHomogeneous_continuousChoice hH.1) (fun u => gev_expectedMaximum hH hμ u) hy hφ
    (gevConditions_pos hH fun k => inv_pos.2 (hφ k))

/-- **Theorem 2**, Feenstra p. 438, in full, from conditions (i)–(iii) alone: there is a law with
CDF (B.4) under which (a) for every product `j` the demand `y (∂ ln φ_j/∂p_j) P_j` of
(B.23)–(B.24) is `-(∂G/∂p_j)/(∂G/∂y)`, and (b) expected utility is `G` plus Euler's constant. -/
theorem continuousChoice_theorem2 [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : (ι → ℝ) → ℝ} (hH : gevConditions H) :
    ∃ μ : Measure (ι → ℝ), gevLaw H μ ∧ ∀ (φ : ι → ℝ → ℝ) (φ' p : ι → ℝ) (y : ℝ), 0 < y →
      (∀ k, 0 < φ k (p k)) → (∀ k, HasDerivAt (φ k) (φ' k) (p k)) →
      (∀ j, ∃ Gp Gy : ℝ,
        HasDerivAt (fun t => continuousChoiceAggregate H φ (update p j t) y) Gp (p j) ∧
        HasDerivAt (fun t => continuousChoiceAggregate H φ p t) Gy y ∧
        continuousChoiceExpectedDemand (y * (φ' j / φ j (p j)))
          (μ.real (gevChoiceEvent (continuousChoiceUtility φ p y) j)) = -(Gp / Gy)) ∧
      ∫ ε, gevMax (continuousChoiceUtility φ p y) ε ∂μ =
        continuousChoiceAggregate H φ p y + eulerMascheroniConstant := by
  obtain ⟨μ, hμ, -⟩ := mcfadden_gevLaw_existsUnique hH
  refine ⟨μ, hμ, fun φ φ' p y hy hφ hφ' =>
    ⟨fun j => ?_, continuousChoiceTheorem2_b_gev hH hμ hy hφ⟩⟩
  have hVp := continuousChoiceUtility_hasDerivAt_price (y := y) (ε := 0) (hφ j) (hφ' j)
  have hVy := continuousChoiceUtility_hasDerivAt_income (φ := φ j) (p := p j) (ε := 0) hy
  rw [← equation_B_23 hy (hφ j) (hφ' j) hVp hVy]
  exact continuousChoiceTheorem2_a_gev hH hμ j hy hφ (hφ' j) hVp hVy

end Feenstra.DiscreteChoice
