/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Ricardian model (Feenstra, Ch. 1, pp. 1–4)

One factor (labour), two goods, two countries. At home good `i` needs `aᵢ` units of labour per unit
and the labour force is `L`; abroad the data are `aᵢ*` and `L*` (written `a₁'`, `a₂'`, `L'`). Good 2
is the numeraire and `p = p₁/p₂`. Outputs are pairs `(y₁, y₂) : ℝ × ℝ`.

* `ricardoPPS`, `ricardoSupply`: the (linear) production possibility set and the competitive
  (GDP-maximising) outputs at relative price `p`; `ricardoWage`: the wage `max (p/a₁) (1/a₂)`.
* Specialisation (p. 2): `ricardo_supply_of_lt` (`p < a₁/a₂`: only good 2),
  `ricardo_supply_of_gt` (`p > a₁/a₂`: only good 1), `ricardo_supply_of_eq`, and
  `ricardo_bothProduced_iff` (both goods are produced iff `p = a₁/a₂`), with the wage form
  `ricardo_wageEqual_iff` (`p₁/a₁ = p₂/a₂`).
* The "stair-step" world relative supply (p. 3, Figure 1.2), `ricardoWorldRelSupply`:
  `ricardo_relSupply_of_lt_autarky` (`{0}`), `ricardo_relSupply_at_autarky`
  (`[0, (L/a₁)/(L*/a₂*)]`),
  `ricardo_relSupply_between` (`{(L/a₁)/(L*/a₂*)}`), `ricardo_relSupply_at_autarky_foreign`
  (`[(L/a₁)/(L*/a₂*), ∞)`), `ricardo_relSupply_of_gt_autarky` (empty: no good 2 is supplied).
* Trade (pp. 3–4): `ricardo_tradeEqm_price_mem` (a free-trade price lies between the autarky
  prices), `ricardo_tradePattern` (trade follows comparative advantage), the instance
  `ricardo_tradeEqm_instance` with home absolutely less productive in both goods, and footnote 2
  (`footnote_2`: home's wage is lower when `a₁ > a₁*`).
* Gains from trade (p. 4): `ricardo_pps_subset_tradeBudget`, `ricardo_gainsFromTrade` (a
  consumption point above the PPF when `p ≠ pᵃ`); footnote 1: `footnote_1` (a large home country
  trades at its autarky price) and `footnote_1_noGain` (at `p = pᵃ` the trade budget set is the
  PPS).
-/

namespace Feenstra.TwoSectorModels

/-- Feenstra, p. 2: the Ricardian production possibility set `{y ≥ 0 : a₁y₁ + a₂y₂ ≤ L}`. -/
def ricardoPPS (a₁ a₂ L : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ a₁ * y.1 + a₂ * y.2 ≤ L}

/-- Feenstra, p. 2: competitive outputs at the relative price `p` of good 1 (good 2 the
numeraire): points of the PPS maximising the value of output `p y₁ + y₂`. -/
def ricardoSupply (a₁ a₂ L p : ℝ) : Set (ℝ × ℝ) :=
  {y | y ∈ ricardoPPS a₁ a₂ L ∧ ∀ y' ∈ ricardoPPS a₁ a₂ L, p * y'.1 + y'.2 ≤ p * y.1 + y.2}

/-- Feenstra, p. 2 and footnote 2: the competitive wage, the larger of the values of the marginal
product of labour in the two industries, `p/a₁` and `1/a₂`. -/
noncomputable def ricardoWage (a₁ a₂ p : ℝ) : ℝ := max (p / a₁) (1 / a₂)

/-- Feenstra, p. 2: if `p < a₁/a₂` the economy specialises in good 2, producing `(0, L/a₂)`. -/
theorem ricardo_supply_of_lt {a₁ a₂ L p : ℝ} (ha₂ : 0 < a₂) (hL : 0 ≤ L)
    (hp : p < a₁ / a₂) : ricardoSupply a₁ a₂ L p = {(0, L / a₂)} := by
  rw [lt_div_iff₀ ha₂] at hp
  have hc : a₂ * (L / a₂) = L := mul_div_cancel₀ L ha₂.ne'
  ext ⟨y₁, y₂⟩
  simp only [ricardoSupply, ricardoPPS, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
    Prod.forall]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hopt⟩
    have h4 := hopt 0 (L / a₂) ⟨le_rfl, div_nonneg hL ha₂.le, by rw [hc]; linarith⟩
    have h5 : L ≤ a₂ * (p * y₁ + y₂) := by
      have := mul_le_mul_of_nonneg_left h4 ha₂.le
      linarith
    have hy₁ : y₁ = 0 := by nlinarith
    refine ⟨hy₁, ?_⟩
    rw [eq_div_iff ha₂.ne']
    subst hy₁
    nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨le_rfl, div_nonneg hL ha₂.le, by rw [hc]; linarith⟩, fun z₁ z₂ hz => ?_⟩
    obtain ⟨hz1, hz2, hz3⟩ := hz
    rw [mul_zero, zero_add, le_div_iff₀ ha₂]
    nlinarith

/-- Feenstra, p. 2: if `p > a₁/a₂` the economy specialises in good 1, producing `(L/a₁, 0)`. -/
theorem ricardo_supply_of_gt {a₁ a₂ L p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 ≤ L)
    (hp : a₁ / a₂ < p) : ricardoSupply a₁ a₂ L p = {(L / a₁, 0)} := by
  rw [div_lt_iff₀ ha₂] at hp
  have hp0 : 0 < p := by nlinarith
  have hc : a₁ * (L / a₁) = L := mul_div_cancel₀ L ha₁.ne'
  ext ⟨y₁, y₂⟩
  simp only [ricardoSupply, ricardoPPS, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
    Prod.forall]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hopt⟩
    have h4 := hopt (L / a₁) 0 ⟨div_nonneg hL ha₁.le, le_rfl, by rw [hc]; linarith⟩
    have h5 : p * L ≤ a₁ * (p * y₁ + y₂) := by
      have := mul_le_mul_of_nonneg_left h4 ha₁.le
      have e : a₁ * (p * (L / a₁) + 0) = p * L := by rw [add_zero, mul_left_comm, hc]
      linarith
    have h6 : p * (a₁ * y₁ + a₂ * y₂) ≤ p * L := mul_le_mul_of_nonneg_left h3 hp0.le
    have hy₂ : y₂ = 0 := by nlinarith
    refine ⟨?_, hy₂⟩
    rw [eq_div_iff ha₁.ne']
    subst hy₂
    nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨div_nonneg hL ha₁.le, le_rfl, by rw [hc]; linarith⟩, fun z₁ z₂ hz => ?_⟩
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have e : p * (L / a₁) + 0 = p * L / a₁ := by ring
    rw [e, le_div_iff₀ ha₁]
    have h6 : p * (a₁ * z₁ + a₂ * z₂) ≤ p * L := mul_le_mul_of_nonneg_left hz3 hp0.le
    nlinarith

/-- Feenstra, p. 2: at `p = a₁/a₂` the competitive outputs are all the points on the PPF. -/
theorem ricardo_supply_of_eq {a₁ a₂ L p : ℝ} (ha₂ : 0 < a₂) (hL : 0 ≤ L) (hp : p = a₁ / a₂) :
    ricardoSupply a₁ a₂ L p = {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ a₁ * y.1 + a₂ * y.2 = L} := by
  have hpa : a₂ * p = a₁ := by rw [hp]; field_simp
  have hc : a₂ * (L / a₂) = L := mul_div_cancel₀ L ha₂.ne'
  ext ⟨y₁, y₂⟩
  simp only [ricardoSupply, ricardoPPS, Set.mem_ofPred_eq, Prod.forall]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hopt⟩
    have h4 := hopt 0 (L / a₂) ⟨le_rfl, div_nonneg hL ha₂.le, by rw [hc]; linarith⟩
    have h5 := mul_le_mul_of_nonneg_left h4 ha₂.le
    refine ⟨h1, h2, le_antisymm h3 ?_⟩
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, h3.le⟩, fun z₁ z₂ hz => ?_⟩
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have : a₂ * (p * z₁ + z₂) ≤ a₂ * (p * y₁ + y₂) := by nlinarith
    exact le_of_mul_le_mul_left this ha₂

/-- Feenstra, p. 2: both goods are produced at home (by a competitive economy) if and only if the
relative price equals the relative labour requirement, `p = a₁/a₂`. -/
theorem ricardo_bothProduced_iff {a₁ a₂ L p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 < L) :
    (∃ y ∈ ricardoSupply a₁ a₂ L p, 0 < y.1 ∧ 0 < y.2) ↔ p = a₁ / a₂ := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    rcases lt_trichotomy p (a₁ / a₂) with h | h | h
    · rw [ricardo_supply_of_lt ha₂ hL.le h] at hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy] at h1
      exact absurd h1 (lt_irrefl 0)
    · exact h
    · rw [ricardo_supply_of_gt ha₁ ha₂ hL.le h] at hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy] at h2
      exact absurd h2 (lt_irrefl 0)
  · intro hp
    refine ⟨(L / (2 * a₁), L / (2 * a₂)), ?_, by positivity, by positivity⟩
    rw [ricardo_supply_of_eq ha₂ hL.le hp]
    refine ⟨by positivity, by positivity, ?_⟩
    simp only
    field_simp
    ring

/-- Feenstra, p. 2: the wages `p₁/a₁` and `p₂/a₂` paid in the two industries are equal if and only
if `p = p₁/p₂ = a₁/a₂`. -/
theorem ricardo_wageEqual_iff {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hp₂ : 0 < p₂) :
    p₁ / a₁ = p₂ / a₂ ↔ p₁ / p₂ = a₁ / a₂ := by
  rw [div_eq_div_iff ha₁.ne' ha₂.ne', div_eq_div_iff hp₂.ne' ha₂.ne']
  constructor <;> intro h <;> linarith

/-- Feenstra, p. 3, Figure 1.2: the world relative supply `(y₁ + y₁*)/(y₂ + y₂*)` at the relative
price `p`, over all competitive outputs of the two countries with some good 2 produced. -/
def ricardoWorldRelSupply (a₁ a₂ L a₁' a₂' L' p : ℝ) : Set ℝ :=
  {s | ∃ y ∈ ricardoSupply a₁ a₂ L p, ∃ y' ∈ ricardoSupply a₁' a₂' L' p,
    0 < y.2 + y'.2 ∧ s = (y.1 + y'.1) / (y.2 + y'.2)}

/-- Feenstra, p. 3: below both autarky prices both countries specialise in good 2 and world
relative supply is `0`. -/
theorem ricardo_relSupply_of_lt_autarky {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : p < a₁ / a₂)
    (hp' : p < a₁' / a₂') : ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = {0} := by
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_lt ha₂ hL.le hp,
    ricardo_supply_of_lt ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, rfl⟩
    simp
  · rintro rfl
    exact ⟨by positivity, by simp⟩

/-- Feenstra, p. 3: between the autarky prices `pᵃ < p < pᵃ*` home specialises in good 1 and
foreign in good 2, so world relative supply is `(L/a₁)/(L*/a₂*)`. -/
theorem ricardo_relSupply_between {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : a₁ / a₂ < p)
    (hp' : p < a₁' / a₂') :
    ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = {(L / a₁) / (L' / a₂')} := by
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_gt ha₁ ha₂ hL.le hp,
    ricardo_supply_of_lt ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, rfl⟩
    simp
  · rintro rfl
    exact ⟨by positivity, by simp⟩

/-- Feenstra, p. 3: above both autarky prices both countries specialise in good 1; no good 2 is
supplied, so there is no (finite) world relative supply. -/
theorem ricardo_relSupply_of_gt_autarky {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : a₁ / a₂ < p)
    (hp' : a₁' / a₂' < p) : ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = ∅ := by
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_gt ha₁ ha₂ hL.le hp,
    ricardo_supply_of_gt ha₁' ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  simp at h

/-- Feenstra, p. 3, the first flat segment of Figure 1.2: at home's autarky price `p = pᵃ < pᵃ*`,
world relative supply takes every value in `[0, (L/a₁)/(L*/a₂*)]`. -/
theorem ricardo_relSupply_at_autarky {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₂' : 0 < a₂') (hL' : 0 < L') (hp : p = a₁ / a₂)
    (hp' : p < a₁' / a₂') :
    ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = Set.Icc 0 ((L / a₁) / (L' / a₂')) := by
  have hC : 0 < L' / a₂' := by positivity
  have hA : 0 < L / a₁ := by positivity
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_eq ha₂ hL.le hp,
    ricardo_supply_of_lt ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, hpos, rfl⟩
    simp only [add_zero] at hpos ⊢
    refine ⟨div_nonneg h1 hpos.le, ?_⟩
    rw [div_le_div_iff₀ hpos hC]
    have hy1 : y.1 ≤ L / a₁ := by rw [le_div_iff₀ ha₁]; nlinarith
    nlinarith
  · rintro ⟨hs0, hs1⟩
    set A := L / a₁ with hAdef
    set C := L' / a₂' with hCdef
    set B := L / a₂ with hBdef
    have hB : 0 < B := by positivity
    have hsC : s * C ≤ A := by rwa [le_div_iff₀ hC] at hs1
    -- `t ∈ [0, 1]` with `t A / ((1 - t) B + C) = s`
    set t := s * (B + C) / (A + s * B) with ht
    have hden : 0 < A + s * B := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; nlinarith
    refine ⟨(t * A, (1 - t) * B), ⟨by positivity, by nlinarith, ?_⟩, ?_, ?_⟩
    · simp only [hAdef, hBdef]
      field_simp
      ring
    · simp only
      nlinarith
    · simp only [add_zero]
      have hpos : 0 < (1 - t) * B + C := by nlinarith
      rw [eq_div_iff hpos.ne', ht]
      field_simp
      ring

/-- Feenstra, p. 3, the second flat segment of Figure 1.2: at foreign's autarky price
`p = pᵃ* > pᵃ`, world relative supply takes every value in `[(L/a₁)/(L*/a₂*), ∞)`. -/
theorem ricardo_relSupply_at_autarky_foreign {a₁ a₂ L a₁' a₂' L' p : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L')
    (hp : a₁ / a₂ < p) (hp' : p = a₁' / a₂') :
    ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p = Set.Ici ((L / a₁) / (L' / a₂')) := by
  have hC : 0 < L' / a₂' := by positivity
  have hA : 0 < L / a₁ := by positivity
  ext s
  simp only [ricardoWorldRelSupply, ricardo_supply_of_gt ha₁ ha₂ hL.le hp,
    ricardo_supply_of_eq ha₂' hL'.le hp', Set.mem_singleton_iff, exists_eq_left,
    Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, hpos, rfl⟩
    simp only [zero_add] at hpos ⊢
    rw [div_le_div_iff₀ hC hpos]
    have hy2 : y.2 ≤ L' / a₂' := by rw [le_div_iff₀ ha₂']; nlinarith
    nlinarith
  · intro hs
    set A := L / a₁ with hAdef
    set C := L' / a₂' with hCdef
    have hsC : A ≤ s * C := by rwa [div_le_iff₀ hC] at hs
    have hs0 : 0 < s := lt_of_lt_of_le (div_pos hA hC) hs
    -- foreign output of good 2 `u` with `(A + (L' - a₂' u)/a₁')/u = s`
    set u := (A + L' / a₁') / (s + a₂' / a₁') with hu
    have hden : 0 < s + a₂' / a₁' := by positivity
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ C := by
      rw [hu, div_le_iff₀ hden, hCdef]
      have e : L' / a₂' * (s + a₂' / a₁') = s * (L' / a₂') + L' / a₁' := by
        field_simp
      rw [e]
      linarith
    have hv : 0 ≤ (L' - a₂' * u) / a₁' := by
      apply div_nonneg _ ha₁'.le
      have := mul_le_mul_of_nonneg_left hu1 ha₂'.le
      rw [hCdef, mul_div_cancel₀ L' ha₂'.ne'] at this
      linarith
    refine ⟨((L' - a₂' * u) / a₁', u), ⟨hv, hu0.le, ?_⟩, ?_, ?_⟩
    · simp only
      field_simp
      ring
    · simpa using hu0
    · simp only [zero_add]
      rw [eq_div_iff hu0.ne']
      have e : s * u = A + L' / a₁' - a₂' / a₁' * u := by
        rw [hu]
        field_simp
        ring
      rw [e]
      field_simp
      ring

/-- Feenstra, pp. 3–4: a free-trade equilibrium of the two-country Ricardian economy at the
relative price `p`: home outputs `y` and foreign outputs `y'` are competitive, consumption `d`,
`d'` is nonnegative and satisfies each country's budget constraint (balanced trade), and world
markets for both goods clear. -/
def ricardoIsTradeEqm (a₁ a₂ L a₁' a₂' L' p : ℝ) (y d y' d' : ℝ × ℝ) : Prop :=
  y ∈ ricardoSupply a₁ a₂ L p ∧ y' ∈ ricardoSupply a₁' a₂' L' p ∧
    0 ≤ d.1 ∧ 0 ≤ d.2 ∧ 0 ≤ d'.1 ∧ 0 ≤ d'.2 ∧
    p * d.1 + d.2 = p * y.1 + y.2 ∧ p * d'.1 + d'.2 = p * y'.1 + y'.2 ∧
    d.1 + d'.1 = y.1 + y'.1 ∧ d.2 + d'.2 = y.2 + y'.2

/-- Feenstra, p. 3: if the world consumes some of each good, a free-trade price lies between the
two autarky prices, `pᵃ ≤ p ≤ pᵃ*` (home has the comparative advantage in good 1). -/
theorem ricardo_tradeEqm_price_mem {a₁ a₂ L a₁' a₂' L' p : ℝ} {y d y' d' : ℝ × ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L')
    (hca : a₁ / a₂ < a₁' / a₂') (h : ricardoIsTradeEqm a₁ a₂ L a₁' a₂' L' p y d y' d')
    (hd₁ : 0 < d.1 + d'.1) (hd₂ : 0 < d.2 + d'.2) : a₁ / a₂ ≤ p ∧ p ≤ a₁' / a₂' := by
  obtain ⟨hy, hy', -, -, -, -, -, -, hc1, hc2⟩ := h
  constructor
  · by_contra hlt
    replace hlt := not_le.mp hlt
    rw [ricardo_supply_of_lt ha₂ hL.le hlt, Set.mem_singleton_iff] at hy
    rw [ricardo_supply_of_lt ha₂' hL'.le (hlt.trans hca), Set.mem_singleton_iff] at hy'
    rw [hy, hy'] at hc1
    simp only [add_zero] at hc1
    linarith
  · by_contra hlt
    replace hlt := not_le.mp hlt
    rw [ricardo_supply_of_gt ha₁ ha₂ hL.le (hca.trans hlt), Set.mem_singleton_iff] at hy
    rw [ricardo_supply_of_gt ha₁' ha₂' hL'.le hlt, Set.mem_singleton_iff] at hy'
    rw [hy, hy'] at hc2
    simp only [add_zero] at hc2
    linarith

/-- Feenstra, p. 4: trade follows comparative advantage. If the free-trade price lies above home's
autarky price (as it does when `pᵃ < p < pᵃ*`, `a₁/a₂ < a₁*/a₂*`), then in any free-trade
equilibrium in which home consumes some good 2, home exports good 1 (`d₁ < y₁`) and foreign
exports good 2 (`d₂* < y₂*`). -/
theorem ricardo_tradePattern {a₁ a₂ L a₁' a₂' L' p : ℝ} {y d y' d' : ℝ × ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hL : 0 < L) (hp : a₁ / a₂ < p)
    (h : ricardoIsTradeEqm a₁ a₂ L a₁' a₂' L' p y d y' d')
    (hd : 0 < d.2) : d.1 < y.1 ∧ d'.2 < y'.2 := by
  obtain ⟨hy, -, -, -, -, -, hb, -, -, hc2⟩ := h
  have hp0 : 0 < p := lt_trans (div_pos ha₁ ha₂) hp
  rw [ricardo_supply_of_gt ha₁ ha₂ hL.le hp, Set.mem_singleton_iff] at hy
  subst hy
  simp only [add_zero] at hb hc2 ⊢
  refine ⟨?_, by linarith⟩
  by_contra hle
  replace hle := not_lt.mp hle
  have := mul_le_mul_of_nonneg_left hle hp0.le
  linarith

/-- Feenstra, p. 4: non-vacuity of `ricardo_tradePattern`, with home absolutely less productive in
both goods (`a₁ = 2 > a₁* = 1`, `a₂ = 4 > a₂* = 1`) but with the comparative advantage in good 1
(`1/2 < 1`): at `p = 3/4` home produces `(2, 0)`, foreign `(0, 1)`, and consumption `(1, 3/4)` and
`(1, 1/4)` is a free-trade equilibrium in which home exports good 1. -/
theorem ricardo_tradeEqm_instance :
    ricardoIsTradeEqm 2 4 4 1 1 1 (3 / 4) (2, 0) (1, 3 / 4) (0, 1) (1, 1 / 4) ∧
      (1 : ℝ) < 2 ∧ (1 / 4 : ℝ) < 1 := by
  refine ⟨⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · rw [ricardo_supply_of_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ricardo_supply_of_lt (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Feenstra, footnote 2, p. 4: when `pᵃ < p < pᵃ*`, home's wage is `w = p/a₁`, foreign's is
`w* = 1/a₂* > p/a₁*`, and if home is less productive in good 1 (`a₁ > a₁*`) then `w < w*`: wages
are set by absolute advantage. -/
theorem footnote_2 {a₁ a₂ a₁' a₂' p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₁' : 0 < a₁')
    (ha₂' : 0 < a₂') (hp : a₁ / a₂ < p) (hp' : p < a₁' / a₂') (habs : a₁' < a₁) :
    ricardoWage a₁ a₂ p = p / a₁ ∧ ricardoWage a₁' a₂' p = 1 / a₂' ∧ p / a₁' < 1 / a₂' ∧
      ricardoWage a₁ a₂ p < ricardoWage a₁' a₂' p := by
  have hp0 : 0 < p := lt_trans (div_pos ha₁ ha₂) hp
  have h1 : 1 / a₂ < p / a₁ := by
    rw [div_lt_div_iff₀ ha₂ ha₁]; rw [div_lt_iff₀ ha₂] at hp; linarith
  have h2 : p / a₁' < 1 / a₂' := by
    rw [div_lt_div_iff₀ ha₁' ha₂']; rw [lt_div_iff₀ ha₂'] at hp'; linarith
  have h3 : p / a₁ < p / a₁' := div_lt_div_of_pos_left hp0 ha₁' habs
  have e1 : ricardoWage a₁ a₂ p = p / a₁ := max_eq_left h1.le
  have e2 : ricardoWage a₁' a₂' p = 1 / a₂' := max_eq_right (h2.le)
  exact ⟨e1, e2, h2, by rw [e1, e2]; linarith⟩

/-- Feenstra, p. 4: the trade budget set `{d ≥ 0 : p d₁ + d₂ ≤ p y₁ + y₂}` contains the PPS
(trade never shrinks the consumption possibilities). -/
theorem ricardo_pps_subset_tradeBudget {a₁ a₂ L p : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ ricardoSupply a₁ a₂ L p) :
    ricardoPPS a₁ a₂ L ⊆ {d | 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ p * d.1 + d.2 ≤ p * y.1 + y.2} :=
  fun d hd => ⟨hd.1, hd.2.1, hy.2 d hd⟩

/-- Feenstra, p. 4: gains from trade. If the free-trade price differs from the autarky price
`a₁/a₂`, then for any autarky consumption point `A` with both goods consumed there is a point `C`
in the trade budget set with more of both goods; if `A` is on the PPF, `C` lies above it. -/
theorem ricardo_gainsFromTrade {a₁ a₂ L p : ℝ} {y A : ℝ × ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (hp0 : 0 < p) (hp : p ≠ a₁ / a₂) (hy : y ∈ ricardoSupply a₁ a₂ L p)
    (hA : A ∈ ricardoPPS a₁ a₂ L) (hA₁ : 0 < A.1) (hA₂ : 0 < A.2) :
    ∃ C : ℝ × ℝ, (0 ≤ C.1 ∧ 0 ≤ C.2 ∧ p * C.1 + C.2 ≤ p * y.1 + y.2) ∧ A.1 < C.1 ∧ A.2 < C.2 ∧
      (a₁ * A.1 + a₂ * A.2 = L → C ∉ ricardoPPS a₁ a₂ L) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  have hgap : p * A.1 + A.2 < p * y.1 + y.2 := by
    rcases lt_or_gt_of_ne hp with h | h
    · rw [ricardo_supply_of_lt ha₂ hL.le h, Set.mem_singleton_iff] at hy
      rw [hy]
      rw [lt_div_iff₀ ha₂] at h
      simp only [mul_zero, zero_add]
      rw [lt_div_iff₀ ha₂]
      nlinarith
    · rw [ricardo_supply_of_gt ha₁ ha₂ hL.le h, Set.mem_singleton_iff] at hy
      rw [hy]
      rw [div_lt_iff₀ ha₂] at h
      simp only [add_zero]
      have e : p * (L / a₁) = p * L / a₁ := by ring
      rw [e, lt_div_iff₀ ha₁]
      have := mul_le_mul_of_nonneg_left hA3 hp0.le
      nlinarith
  set ε := p * y.1 + y.2 - (p * A.1 + A.2) with hε
  have hε0 : 0 < ε := by linarith
  set δ := ε / (p + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨(A.1 + δ, A.2 + δ), ⟨by simp only; linarith, by simp only; linarith, ?_⟩,
    by simp only; linarith, by simp only; linarith, fun hfr hC => ?_⟩
  · simp only
    have e : p * (A.1 + δ) + (A.2 + δ) = p * A.1 + A.2 + ε := by
      rw [hδ]; field_simp; ring
    linarith
  · obtain ⟨-, -, hC3⟩ := hC
    simp only at hC3
    nlinarith

/-- Feenstra, footnote 1, p. 4: if home is large relative to foreign, in the sense that world
relative demand at home's autarky price is below `(L/a₁)/(L*/a₂*)`, then (with relative demand
positive and nonincreasing) any world equilibrium price, at which relative demand equals world
relative supply, is home's autarky price `pᵃ = a₁/a₂`. -/
theorem footnote_1 {a₁ a₂ L a₁' a₂' L' p : ℝ} {D : ℝ → ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hL : 0 < L) (ha₁' : 0 < a₁') (ha₂' : 0 < a₂') (hL' : 0 < L') (hca : a₁ / a₂ < a₁' / a₂')
    (hDpos : ∀ q, 0 < D q) (hDanti : ∀ q q', q ≤ q' → D q' ≤ D q)
    (hlarge : D (a₁ / a₂) < (L / a₁) / (L' / a₂'))
    (heqm : D p ∈ ricardoWorldRelSupply a₁ a₂ L a₁' a₂' L' p) : p = a₁ / a₂ := by
  rcases lt_trichotomy p (a₁ / a₂) with h | h | h
  · rw [ricardo_relSupply_of_lt_autarky ha₂ hL ha₂' hL' h (h.trans hca),
      Set.mem_singleton_iff] at heqm
    exact absurd heqm (hDpos p).ne'
  · exact h
  · exfalso
    have hD : D p < (L / a₁) / (L' / a₂') := lt_of_le_of_lt (hDanti _ _ h.le) hlarge
    rcases lt_trichotomy p (a₁' / a₂') with h' | h' | h'
    · rw [ricardo_relSupply_between ha₁ ha₂ hL ha₂' hL' h h', Set.mem_singleton_iff] at heqm
      linarith
    · rw [ricardo_relSupply_at_autarky_foreign ha₁ ha₂ hL ha₁' ha₂' hL' h h', Set.mem_Ici] at heqm
      linarith
    · rw [ricardo_relSupply_of_gt_autarky ha₁ ha₂ hL ha₁' ha₂' hL' h h'] at heqm
      exact heqm

/-- Feenstra, footnote 1, p. 4: at the autarky price `p = a₁/a₂` there is no gain from trade: the
trade budget set of any competitive output is exactly the PPS. -/
theorem footnote_1_noGain {a₁ a₂ L p : ℝ} {y : ℝ × ℝ} (ha₂ : 0 < a₂) (hL : 0 ≤ L)
    (hp : p = a₁ / a₂) (hy : y ∈ ricardoSupply a₁ a₂ L p) :
    {d : ℝ × ℝ | 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ p * d.1 + d.2 ≤ p * y.1 + y.2} = ricardoPPS a₁ a₂ L := by
  rw [ricardo_supply_of_eq ha₂ hL hp] at hy
  obtain ⟨-, -, hy3⟩ := hy
  have hpa : a₂ * p = a₁ := by rw [hp]; field_simp
  have e : ∀ x₁ x₂ : ℝ, a₂ * (p * x₁ + x₂) = a₁ * x₁ + a₂ * x₂ := fun x₁ x₂ => by
    rw [← hpa]; ring
  ext d
  simp only [Set.mem_ofPred_eq, ricardoPPS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have := mul_le_mul_of_nonneg_left h3 ha₂.le
    rw [e, e] at this
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have : a₂ * (p * d.1 + d.2) ≤ a₂ * (p * y.1 + y.2) := by rw [e, e]; linarith
    exact le_of_mul_le_mul_left this ha₂

end Feenstra.TwoSectorModels
