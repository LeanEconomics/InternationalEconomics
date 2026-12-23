/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraIndexNumbers.ChangingTechnology
import FeenstraTwoSectorModels.GDPFunction

/-!
# The GDP price index and its Laspeyres/Paasche bounds

Feenstra, Appendix A, "GDP Price Index", (A.22)–(A.26) and footnote 6, pp. 418–420. A technology
is any set `S` of pairs `(q, v)` of net outputs `q` (positive for outputs, negative for inputs
such as imported intermediates) and endowments `v`; the GDP function (A.22) is the supremum of
`p·q` over the net outputs feasible with `v`.

* `gdpFunction` (A.22), `gdpPriceIndex` (A.23); `gdpFunction_twoSector`: with no endowment
  argument this is the Chapter 1 GDP function `twoSectorGDP` (1.2).
* `gdpFunction_ge`, `equation_A_24`: a feasible net output earns at most GDP; a
  revenue-maximising choice earns exactly GDP.
* `laspeyres_le_gdpPriceIndex`: `P⁰(p⁰, p¹, v⁰) ≥ P_L`; `gdpPriceIndex_le_paasche`:
  `P¹(p⁰, p¹, v¹) ≤ P_P` (Fisher–Shell, Archibald), p. 419: the reverse of the input-index bounds.
* `gdpPriceIndex_constantTechnology`, `laspeyres_le_paasche_of_constantGDP`: with a constant
  technology and endowment, `P_L ≤ G(p¹, v)/G(p⁰, v) ≤ P_P`, so `P_L ≤ P_P` (p. 420).
* `gdpIndexTriangle_figure_A_1`: a two-good instance (the triangle of Chapter 1) with
  `P_L = 1/2 < G(p¹)/G(p⁰) = 1 < P_P = 2` (Figure A.1: no Gerschenkron effect).
* `gdpMixtureFunction` (A.25), `gdpMixturePriceIndex` (A.26), `theorem_2_gdp`: Theorem 2 for the
  GDP index, with the continuity hypothesis the book omits; `theorem_2_gdp_instance`.
* `quantityLaspeyres`, `quantityPaasche`, `footnote_6`: `Q_L P_P = Q_P P_L = p¹q¹/p⁰q⁰`;
  `footnote_6_quantity_lt`: then `P_P < P_L` implies `Q_P < Q_L`.
-/

namespace Feenstra.IndexNumbers

open Set

variable {ι V : Type*} [Fintype ι]

/-- Feenstra, GDP function (A.22), p. 418: `G(p, v) = max_q {p·q : (q, v) ∈ S}` (as a
supremum). -/
noncomputable def gdpFunction (S : Set ((ι → ℝ) × V)) (p : ι → ℝ) (v : V) : ℝ :=
  sSup ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈ S})

/-- Feenstra, theoretical GDP price index (A.23), p. 419: `P(p⁰, p¹, v) = G(p¹, v)/G(p⁰, v)`. -/
noncomputable def gdpPriceIndex (S : Set ((ι → ℝ) × V)) (p₀ p₁ : ι → ℝ) (v : V) : ℝ :=
  gdpFunction S p₁ v / gdpFunction S p₀ v

/-- The GDP function (A.22) with a fixed endowment is the Chapter 1 GDP function (1.2),
`twoSectorGDP`, of the set of feasible outputs. -/
theorem gdpFunction_twoSector (S : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) (v : V) :
    gdpFunction {x : (Fin 2 → ℝ) × V | x.1 ∈ S ∧ x.2 = v} p v =
      Feenstra.TwoSectorModels.twoSectorGDP S p := by
  unfold gdpFunction Feenstra.TwoSectorModels.twoSectorGDP
  have hset : {q : Fin 2 → ℝ | (q, v) ∈ {x : (Fin 2 → ℝ) × V | x.1 ∈ S ∧ x.2 = v}} = S := by
    ext q
    simp
  rw [hset]
  congr 1
  refine Set.image_congr fun q _ => ?_
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A feasible net output vector earns at most GDP (when the revenues are bounded above). -/
lemma gdpFunction_ge {S : Set ((ι → ℝ) × V)} {p q : ι → ℝ} {v : V}
    (hbdd : BddAbove ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈ S})) (hq : (q, v) ∈ S) :
    ∑ i, q i * p i ≤ gdpFunction S p v :=
  le_csSup hbdd ⟨q, hq, rfl⟩

/-- Feenstra (A.24), p. 419: if `q` is feasible with `v` and maximises revenue `p·q` among the
feasible net outputs, GDP equals the observed value `p·q`. -/
theorem equation_A_24 {S : Set ((ι → ℝ) × V)} {p q : ι → ℝ} {v : V} (hq : (q, v) ∈ S)
    (hmax : ∀ q', (q', v) ∈ S → ∑ i, q' i * p i ≤ ∑ i, q i * p i) :
    gdpFunction S p v = ∑ i, q i * p i := by
  refine IsGreatest.csSup_eq ⟨⟨q, hq, rfl⟩, ?_⟩
  rintro _ ⟨q', hq', rfl⟩
  exact hmax q' hq'

/-- Feenstra, p. 419 (Fisher–Shell 1972, Archibald 1977): the Laspeyres index is a lower bound for
the period-0 theoretical GDP index, `P_L(p⁰, p¹, q⁰, q¹) ≤ P⁰(p⁰, p¹, v⁰)`, when `q⁰` is revenue
maximising (A.24) with positive GDP and revenues at `p¹` are bounded. -/
theorem laspeyres_le_gdpPriceIndex {S₀ : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ} {v₀ : V}
    (hbdd : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v₀) ∈ S₀})) (hq₀ : (q₀, v₀) ∈ S₀)
    (hA24 : gdpFunction S₀ p₀ v₀ = ∑ i, q₀ i * p₀ i) (hpos : 0 < ∑ i, q₀ i * p₀ i) :
    laspeyres p₀ p₁ q₀ q₁ ≤ gdpPriceIndex S₀ p₀ p₁ v₀ := by
  unfold gdpPriceIndex laspeyres
  rw [hA24]
  exact div_le_div_of_nonneg_right (gdpFunction_ge hbdd hq₀) hpos.le

/-- Feenstra, p. 419: the Paasche index is an upper bound for the period-1 theoretical GDP
index, `P¹(p⁰, p¹, v¹) ≤ P_P(p⁰, p¹, q⁰, q¹)`, when `q¹` is revenue maximising (A.24), GDP is
nonnegative and `p⁰·q¹ > 0`. The inequalities are the reverse of the input-index ones because
revenue is maximised. -/
theorem gdpPriceIndex_le_paasche {S₁ : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ} {v₁ : V}
    (hbdd : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v₁) ∈ S₁})) (hq₁ : (q₁, v₁) ∈ S₁)
    (hA24 : gdpFunction S₁ p₁ v₁ = ∑ i, q₁ i * p₁ i) (hnn : 0 ≤ ∑ i, q₁ i * p₁ i)
    (hpos : 0 < ∑ i, q₁ i * p₀ i) :
    gdpPriceIndex S₁ p₀ p₁ v₁ ≤ paasche p₀ p₁ q₀ q₁ := by
  unfold gdpPriceIndex paasche
  rw [hA24]
  exact div_le_div_of_nonneg_left hnn hpos (gdpFunction_ge hbdd hq₁)

/-- Feenstra, p. 420: with a constant technology `S` and endowment `v`, revenue-maximising data
give `P_L ≤ G(p¹, v)/G(p⁰, v)` and `G(p¹, v)/G(p⁰, v) ≤ P_P`. -/
theorem gdpPriceIndex_constantTechnology {S : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ} {v : V}
    (hbdd₀ : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v) ∈ S}))
    (hbdd₁ : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v) ∈ S}))
    (hq₀ : (q₀, v) ∈ S) (hq₁ : (q₁, v) ∈ S)
    (hA24₀ : gdpFunction S p₀ v = ∑ i, q₀ i * p₀ i)
    (hA24₁ : gdpFunction S p₁ v = ∑ i, q₁ i * p₁ i) (hpos₀ : 0 < ∑ i, q₀ i * p₀ i)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) (hpos₁ : 0 < ∑ i, q₁ i * p₀ i) :
    laspeyres p₀ p₁ q₀ q₁ ≤ gdpPriceIndex S p₀ p₁ v ∧
      gdpPriceIndex S p₀ p₁ v ≤ paasche p₀ p₁ q₀ q₁ :=
  ⟨laspeyres_le_gdpPriceIndex hbdd₁ hq₀ hA24₀ hpos₀,
    gdpPriceIndex_le_paasche hbdd₀ hq₁ hA24₁ hnn₁ hpos₁⟩

/-- Feenstra, p. 420: with a constant technology and endowment, revenue maximisation makes the
Paasche GDP price index at least the Laspeyres one (producers shift towards the goods whose
prices rise most). -/
theorem laspeyres_le_paasche_of_constantGDP {S : Set ((ι → ℝ) × V)} {p₀ p₁ q₀ q₁ : ι → ℝ}
    {v : V} (hbdd₀ : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v) ∈ S}))
    (hbdd₁ : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v) ∈ S}))
    (hq₀ : (q₀, v) ∈ S) (hq₁ : (q₁, v) ∈ S)
    (hA24₀ : gdpFunction S p₀ v = ∑ i, q₀ i * p₀ i)
    (hA24₁ : gdpFunction S p₁ v = ∑ i, q₁ i * p₁ i) (hpos₀ : 0 < ∑ i, q₀ i * p₀ i)
    (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i) (hpos₁ : 0 < ∑ i, q₁ i * p₀ i) :
    laspeyres p₀ p₁ q₀ q₁ ≤ paasche p₀ p₁ q₀ q₁ := by
  obtain ⟨h1, h2⟩ := gdpPriceIndex_constantTechnology hbdd₀ hbdd₁ hq₀ hq₁ hA24₀ hA24₁ hpos₀
    hnn₁ hpos₁
  exact h1.trans h2

/-- The technology of the Chapter 1 triangle `{q ≥ 0 : q₁ + q₂ ≤ 1}` with a trivial endowment. -/
def gdpIndexTriangleTech : Set ((Fin 2 → ℝ) × Unit) :=
  {x | x.1 ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle}

/-- On the triangle, revenue at prices `p ≥ 0` is at most `max p₁ p₂`. -/
lemma gdpIndexTriangle_revenue_le {p q : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : q ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle) :
    ∑ i, q i * p i ≤ max (p 0) (p 1) := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [Fin.sum_univ_two]
  have a := le_max_left (p 0) (p 1)
  have b := le_max_right (p 0) (p 1)
  nlinarith [hp 0, hp 1]

/-- Feenstra, Figure A.1, p. 421, as a two-good instance of `gdpPriceIndex_constantTechnology`
(technology the Chapter 1 triangle): prices `p⁰ = (1, 2)`, `p¹ = (2, 1)`, revenue-maximising
outputs `q⁰ = (0, 1)`, `q¹ = (1, 0)` give `P_L = 1/2`, `G(p¹)/G(p⁰) = 1` and `P_P = 2`, so the
Paasche index exceeds the Laspeyres index (no Gerschenkron effect with constant technology). -/
theorem gdpIndexTriangle_figure_A_1 :
    laspeyres ![1, 2] ![2, 1] ![0, 1] ![1, 0] = 1 / 2 ∧
      gdpPriceIndex gdpIndexTriangleTech ![1, 2] ![2, 1] () = 1 ∧
      paasche ![1, 2] ![2, 1] ![0, 1] ![1, 0] = 2 := by
  have hmax : ∀ (p q : Fin 2 → ℝ), (∀ i, 0 ≤ p i) →
      q ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle →
      ∑ i, q i * p i = max (p 0) (p 1) → gdpFunction gdpIndexTriangleTech p () =
        max (p 0) (p 1) := by
    intro p q hp hq hval
    rw [← hval]
    exact equation_A_24 (S := gdpIndexTriangleTech) hq fun q' hq' => by
      rw [hval]; exact gdpIndexTriangle_revenue_le hp hq'
  have hp₀ : ∀ i, (0 : ℝ) ≤ ![1, 2] i := by intro i; fin_cases i <;> norm_num
  have hp₁ : ∀ i, (0 : ℝ) ≤ ![2, 1] i := by intro i; fin_cases i <;> norm_num
  have hT : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      ![a, b] ∈ Feenstra.TwoSectorModels.twoSectorExampleTriangle := by
    intro a b ha hb hab
    exact ⟨ha, hb, hab⟩
  have G₀ := hmax ![1, 2] ![0, 1] hp₀ (hT 0 1 le_rfl zero_le_one (by norm_num))
    (by norm_num [Fin.sum_univ_two])
  have G₁ := hmax ![2, 1] ![1, 0] hp₁ (hT 1 0 zero_le_one le_rfl (by norm_num))
    (by norm_num [Fin.sum_univ_two])
  refine ⟨by norm_num [laspeyres, Fin.sum_univ_two], ?_,
    by norm_num [paasche, Fin.sum_univ_two]⟩
  unfold gdpPriceIndex
  rw [G₀, G₁]
  norm_num

/-- Feenstra (A.25), p. 420: the GDP function of the α-mixture technology `(1 − α)S⁰ + αS¹`
with the mixed endowment `(1 − α)v⁰ + αv¹`. -/
noncomputable def gdpMixtureFunction {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ)))
    (v₀ v₁ : κ → ℝ) (p : ι → ℝ) (α : ℝ) : ℝ :=
  gdpFunction (mixtureTech S₀ S₁ α) p ((1 - α) • v₀ + α • v₁)

/-- Feenstra (A.26), p. 420: `P(p⁰, p¹, α) = G(p¹, α)/G(p⁰, α)`. -/
noncomputable def gdpMixturePriceIndex {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ)))
    (v₀ v₁ : κ → ℝ) (p₀ p₁ : ι → ℝ) (α : ℝ) : ℝ :=
  gdpMixtureFunction S₀ S₁ v₀ v₁ p₁ α / gdpMixtureFunction S₀ S₁ v₀ v₁ p₀ α

/-- At `α = 0` the mixture GDP function is `G⁰(p, v⁰)` (when `S¹` is nonempty). -/
lemma gdpMixtureFunction_zero {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₁ : S₁.Nonempty)
    (v₀ v₁ : κ → ℝ) (p : ι → ℝ) : gdpMixtureFunction S₀ S₁ v₀ v₁ p 0 = gdpFunction S₀ p v₀ := by
  unfold gdpMixtureFunction
  rw [mixtureTech_zero S₀ S₁ h₁, sub_zero, one_smul, zero_smul, add_zero]

/-- At `α = 1` the mixture GDP function is `G¹(p, v¹)` (when `S⁰` is nonempty). -/
lemma gdpMixtureFunction_one {κ : Type*} (S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))) (h₀ : S₀.Nonempty)
    (v₀ v₁ : κ → ℝ) (p : ι → ℝ) : gdpMixtureFunction S₀ S₁ v₀ v₁ p 1 = gdpFunction S₁ p v₁ := by
  unfold gdpMixtureFunction
  rw [mixtureTech_one S₀ S₁ h₀, sub_self, one_smul, zero_smul, zero_add]

/-- **Theorem 2 for the GDP index** (Diewert 1983), Feenstra p. 420: with revenue-maximising
data (A.24) in both periods there is `α ∈ [0, 1]` with `P(p⁰, p¹, α)` of (A.26) between `P_L` and
`P_P`. As for the input index, the book omits the hypothesis that `α ↦ G(p, α)` is continuous on
`[0, 1]`; it is assumed here, with `G(p⁰, α) ≠ 0`. The proof is the intermediate-value step
`theorem_2_abstract` applied to `−P`, since the endpoint bounds are reversed. -/
theorem theorem_2_gdp {κ : Type*} {S₀ S₁ : Set ((ι → ℝ) × (κ → ℝ))} {p₀ p₁ q₀ q₁ : ι → ℝ}
    {v₀ v₁ : κ → ℝ}
    (hbdd₀ : BddAbove ((fun q => ∑ i, q i * p₁ i) '' {q | (q, v₀) ∈ S₀}))
    (hbdd₁ : BddAbove ((fun q => ∑ i, q i * p₀ i) '' {q | (q, v₁) ∈ S₁}))
    (hq₀ : (q₀, v₀) ∈ S₀) (hq₁ : (q₁, v₁) ∈ S₁)
    (hA24₀ : gdpFunction S₀ p₀ v₀ = ∑ i, q₀ i * p₀ i)
    (hA24₁ : gdpFunction S₁ p₁ v₁ = ∑ i, q₁ i * p₁ i)
    (hpos₀ : 0 < ∑ i, q₀ i * p₀ i) (hnn₁ : 0 ≤ ∑ i, q₁ i * p₁ i)
    (hpos₁ : 0 < ∑ i, q₁ i * p₀ i)
    (hcont₀ : ContinuousOn (gdpMixtureFunction S₀ S₁ v₀ v₁ p₀) (Icc 0 1))
    (hcont₁ : ContinuousOn (gdpMixtureFunction S₀ S₁ v₀ v₁ p₁) (Icc 0 1))
    (hne : ∀ α ∈ Icc (0 : ℝ) 1, gdpMixtureFunction S₀ S₁ v₀ v₁ p₀ α ≠ 0) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ q₀ q₁ ≤ gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ≤ paasche p₀ p₁ q₀ q₁) ∨
        (paasche p₀ p₁ q₀ q₁ ≤ gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α ≤ laspeyres p₀ p₁ q₀ q₁) := by
  have hn₀ : S₀.Nonempty := ⟨_, hq₀⟩
  have hn₁ : S₁.Nonempty := ⟨_, hq₁⟩
  have h0 : laspeyres p₀ p₁ q₀ q₁ ≤ gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ 0 := by
    unfold gdpMixturePriceIndex
    rw [gdpMixtureFunction_zero S₀ S₁ hn₁, gdpMixtureFunction_zero S₀ S₁ hn₁]
    exact laspeyres_le_gdpPriceIndex hbdd₀ hq₀ hA24₀ hpos₀
  have h1 : gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ 1 ≤ paasche p₀ p₁ q₀ q₁ := by
    unfold gdpMixturePriceIndex
    rw [gdpMixtureFunction_one S₀ S₁ hn₀, gdpMixtureFunction_one S₀ S₁ hn₀]
    exact gdpPriceIndex_le_paasche hbdd₁ hq₁ hA24₁ hnn₁ hpos₁
  obtain ⟨α, hα, h⟩ := theorem_2_abstract (P := fun α => -gdpMixturePriceIndex S₀ S₁ v₀ v₁ p₀ p₁ α)
    (PL := -laspeyres p₀ p₁ q₀ q₁) (PP := -paasche p₀ p₁ q₀ q₁)
    (hcont₁.div hcont₀ hne).neg (neg_le_neg h0) (neg_le_neg h1)
  refine ⟨α, hα, ?_⟩
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨neg_le_neg_iff.mp b, neg_le_neg_iff.mp a⟩
  · exact Or.inl ⟨neg_le_neg_iff.mp b, neg_le_neg_iff.mp a⟩

/-- The mixture GDP function of single-point technologies `Sᵗ = {(bᵗ, vᵗ)}`: the mixture
produces `(1 − α)b⁰ + αb¹`, so `G(p, α) = ∑ ((1 − α)bᵢ⁰ + αbᵢ¹) pᵢ`. -/
lemma gdpMixtureFunction_singleton {κ : Type*} (b₀ b₁ p : ι → ℝ) (v₀ v₁ : κ → ℝ) (α : ℝ) :
    gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p α =
      ∑ i, ((1 - α) * b₀ i + α * b₁ i) * p i := by
  unfold gdpMixtureFunction mixtureTech gdpFunction
  rw [Set.smul_set_singleton, Set.smul_set_singleton, Set.singleton_add_singleton]
  have hset : {q | (q, (1 - α) • v₀ + α • v₁) ∈
      ({(1 - α) • (b₀, v₀) + α • (b₁, v₁)} : Set ((ι → ℝ) × (κ → ℝ)))} =
      {(1 - α) • b₀ + α • b₁} := by
    ext q
    simp [Prod.ext_iff]
  rw [hset, Set.image_singleton, csSup_singleton]
  simp

/-- Non-vacuity of `theorem_2_gdp`: single-point technologies `Sᵗ = {(bᵗ, vᵗ)}` (net outputs of
any sign) with `p⁰·b⁰ > 0`, `p⁰·b¹ > 0` and `p¹·b¹ ≥ 0` satisfy every hypothesis. -/
theorem theorem_2_gdp_instance {κ : Type*} (b₀ b₁ p₀ p₁ : ι → ℝ) (v₀ v₁ : κ → ℝ)
    (hc₀ : 0 < ∑ i, b₀ i * p₀ i) (hc₁ : 0 < ∑ i, b₁ i * p₀ i) (hn₁ : 0 ≤ ∑ i, b₁ i * p₁ i) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (laspeyres p₀ p₁ b₀ b₁ ≤ gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ≤ paasche p₀ p₁ b₀ b₁) ∨
        (paasche p₀ p₁ b₀ b₁ ≤ gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ∧
          gdpMixturePriceIndex {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ p₁ α ≤ laspeyres p₀ p₁ b₀ b₁) := by
  have hG : ∀ (b p : ι → ℝ) (v : κ → ℝ),
      gdpFunction ({(b, v)} : Set ((ι → ℝ) × (κ → ℝ))) p v = ∑ i, b i * p i := fun b p v =>
    equation_A_24 rfl fun q' hq' => by
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hq'
      rw [hq'.1]
  have hbdd : ∀ (b p : ι → ℝ) (v : κ → ℝ),
      BddAbove ((fun q => ∑ i, q i * p i) '' {q | (q, v) ∈
        ({(b, v)} : Set ((ι → ℝ) × (κ → ℝ)))}) := by
    intro b p v
    refine ⟨∑ i, b i * p i, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    rw [hq.1]
  have hcont : ∀ p : ι → ℝ,
      ContinuousOn (gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p) (Icc 0 1) := by
    intro p
    have : gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p =
        fun α => ∑ i, ((1 - α) * b₀ i + α * b₁ i) * p i :=
      funext fun α => gdpMixtureFunction_singleton b₀ b₁ p v₀ v₁ α
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  have hne : ∀ α ∈ Icc (0 : ℝ) 1, gdpMixtureFunction {(b₀, v₀)} {(b₁, v₁)} v₀ v₁ p₀ α ≠ 0 := by
    rintro α ⟨h0, h1⟩
    rw [gdpMixtureFunction_singleton]
    have hsplit : ∑ i, ((1 - α) * b₀ i + α * b₁ i) * p₀ i =
        (1 - α) * ∑ i, b₀ i * p₀ i + α * ∑ i, b₁ i * p₀ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have : 0 ≤ (1 - α) * ∑ i, b₀ i * p₀ i := mul_nonneg (by linarith) hc₀.le
    rcases eq_or_lt_of_le h0 with h0 | h0
    · subst h0; norm_num; exact hc₀.ne'
    · have : 0 < α * ∑ i, b₁ i * p₀ i := mul_pos h0 hc₁
      linarith
  exact theorem_2_gdp (hbdd b₀ p₁ v₀) (hbdd b₁ p₀ v₁) rfl rfl (hG _ _ _) (hG _ _ _) hc₀ hn₁ hc₁
    (hcont p₀) (hcont p₁) hne

/-- Feenstra, footnote 6, p. 420: the Laspeyres quantity index `Q_L = P_L(q⁰, q¹, p⁰, p¹)`
(prices and quantities swap roles), `p⁰·q¹ / p⁰·q⁰`. -/
noncomputable def quantityLaspeyres (p₀ p₁ q₀ q₁ : ι → ℝ) : ℝ := laspeyres q₀ q₁ p₀ p₁

/-- Feenstra, footnote 6, p. 420: the Paasche quantity index `Q_P = P_P(q⁰, q¹, p⁰, p¹)`,
`p¹·q¹ / p¹·q⁰`. -/
noncomputable def quantityPaasche (p₀ p₁ q₀ q₁ : ι → ℝ) : ℝ := paasche q₀ q₁ p₀ p₁

/-- Feenstra, footnote 6, p. 420: `Q_L P_P = Q_P P_L = p¹·q¹ / p⁰·q⁰`, the ratio of total
spending (when `p⁰·q¹ ≠ 0` and `p¹·q⁰ ≠ 0`). -/
theorem footnote_6 (p₀ p₁ q₀ q₁ : ι → ℝ) (h₀₁ : ∑ i, q₁ i * p₀ i ≠ 0)
    (h₁₀ : ∑ i, q₀ i * p₁ i ≠ 0) :
    quantityLaspeyres p₀ p₁ q₀ q₁ * paasche p₀ p₁ q₀ q₁ =
        (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i ∧
      quantityPaasche p₀ p₁ q₀ q₁ * laspeyres p₀ p₁ q₀ q₁ =
        (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i := by
  unfold quantityLaspeyres quantityPaasche laspeyres paasche
  have e : ∀ a b : ι → ℝ, ∑ i, a i * b i = ∑ i, b i * a i := fun a b =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e p₀ q₁, e p₀ q₀, e p₁ q₁, e p₁ q₀]
  constructor
  · rw [div_mul_div_comm, mul_comm (∑ i, q₁ i * p₀ i), mul_div_mul_right _ _ h₀₁]
  · rw [div_mul_div_comm, mul_comm (∑ i, q₀ i * p₁ i) (∑ i, q₀ i * p₀ i),
      mul_div_mul_right _ _ h₁₀]

/-- Feenstra, footnote 6, p. 420: with positive spending ratio, `P_P < P_L` implies
`Q_P < Q_L` (the Gerschenkron effect for prices carries over to quantities). -/
theorem footnote_6_quantity_lt (p₀ p₁ q₀ q₁ : ι → ℝ) (h₀₁ : ∑ i, q₁ i * p₀ i ≠ 0)
    (h₁₀ : ∑ i, q₀ i * p₁ i ≠ 0) (hP : 0 < paasche p₀ p₁ q₀ q₁)
    (hX : 0 < (∑ i, q₁ i * p₁ i) / ∑ i, q₀ i * p₀ i)
    (hlt : paasche p₀ p₁ q₀ q₁ < laspeyres p₀ p₁ q₀ q₁) :
    quantityPaasche p₀ p₁ q₀ q₁ < quantityLaspeyres p₀ p₁ q₀ q₁ := by
  obtain ⟨h1, h2⟩ := footnote_6 p₀ p₁ q₀ q₁ h₀₁ h₁₀
  have hL : 0 < laspeyres p₀ p₁ q₀ q₁ := hP.trans hlt
  have hQL : quantityLaspeyres p₀ p₁ q₀ q₁ = _ / paasche p₀ p₁ q₀ q₁ :=
    eq_div_of_mul_eq hP.ne' h1
  have hQP : quantityPaasche p₀ p₁ q₀ q₁ = _ / laspeyres p₀ p₁ q₀ q₁ :=
    eq_div_of_mul_eq hL.ne' h2
  rw [hQL, hQP]
  exact div_lt_div_of_pos_left hX hP hlt

end Feenstra.IndexNumbers
