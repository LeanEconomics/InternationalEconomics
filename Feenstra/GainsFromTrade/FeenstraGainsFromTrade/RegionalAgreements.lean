/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import FeenstraGainsFromTrade.TariffReform

/-!
# Regional trade agreements: Kemp–Wan and Krishna–Panagariya (Feenstra, pp. 192–196)

Goods are indexed by `Fin 4 × Fin N` (the book's 4N goods): block `0` is produced in the union
and sent to the union, block `1` produced and sent outside, block `2` produced in the union and
sent outside, block `3` produced outside and sent into the union. Union members are a finite type
`γ`; each country has households indexed by `η` (the same index type in every member, a
simplification of the book's setting).

**The gap in the printed proofs (pp. 194, 196).** World prices `p*` include the prices of
intra-union goods (block `0`), which change when intra-union tariffs are removed; only external
prices (blocks `2`, `3`) are held fixed. The per-country bound from (6.10) therefore keeps the
term `(p*⁰ − p*¹)·mⁱ⁰` on block `0`, which the printed proofs drop.
* Kemp–Wan survives if the intra-union transfer to country `i` is
  `−[(p*⁰ − p*¹)·mⁱ⁰ + t¹·(mⁱ¹ − mⁱ⁰)]` (`kempWanTransfer`) instead of the printed
  `−t¹·(mⁱ¹ − mⁱ⁰)`: these transfers still sum to zero (`kempWan`).
* Krishna–Panagariya needs an extra hypothesis, e.g. a nonnegative intra-FTA terms-of-trade
  term (`krishnaPanagariya`; special cases `krishnaPanagariya_intraPricesFixed`,
  `krishnaPanagariya_noInitialIntraTrade`), or intra-FTA transfers
  (`krishnaPanagariya_withTransfers`).
* `kempWan_printed_false` and `krishnaPanagariya_printed_false`: an explicit two-country instance
  of the hypotheses used by the printed proofs, with no production gains, in which the exporting
  member's budget falls below the printed bound `t¹·(mⁱ¹ − mⁱ⁰)`.

Also: `tradeDiversion_revenue` and `tradeDiversion_example` (p. 193, `t¹·(mⁱ¹ − mⁱ⁰) < 0`),
`equation_6_13_implies_6_12` (p. 195) and `krishnaPanagariya_transshipment` (p. 196).
-/

namespace Feenstra.GainsFromTrade

open Finset

variable {N : ℕ} {γ κ η : Type*} [Fintype γ] [Fintype κ] [Fintype η]

/-- The dot product over the 4N goods, split into the four blocks. -/
theorem regional_dot_blocks (a b : Fin 4 × Fin N → ℝ) :
    a ⬝ᵥ b = ∑ n, a (0, n) * b (0, n) + ∑ n, a (1, n) * b (1, n) + ∑ n, a (2, n) * b (2, n) +
      ∑ n, a (3, n) * b (3, n) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]

/-- Feenstra, p. 193, trade diversion: if the post-union tariff is zero on intra-union goods and a
member shifts imports `δ` from outside suppliers (block `3`) to union suppliers (block `0`), with
nothing else changing, then `t¹·(mⁱ¹ − mⁱ⁰) = −∑ₙ t¹₍₃,ₙ₎ δₙ`. -/
theorem tradeDiversion_revenue {t1 m0 m1 : Fin 4 × Fin N → ℝ} {δ : Fin N → ℝ}
    (ht0 : ∀ n, t1 (0, n) = 0) (h0 : ∀ n, m1 (0, n) - m0 (0, n) = δ n)
    (h1 : ∀ n, m1 (1, n) = m0 (1, n)) (h2 : ∀ n, m1 (2, n) = m0 (2, n))
    (h3 : ∀ n, m1 (3, n) - m0 (3, n) = -δ n) :
    t1 ⬝ᵥ (m1 - m0) = -∑ n, t1 (3, n) * δ n := by
  rw [regional_dot_blocks]
  simp only [Pi.sub_apply, ht0, h0, h1, h2, h3, zero_mul, sub_self, mul_zero, sum_const_zero,
    zero_add, mul_neg, sum_neg_distrib]

/-- Feenstra, p. 193: trade diversion with nonnegative external tariffs and nonnegative diverted
quantities, one of them positive on a good with a positive tariff, lowers tariff revenue at the
post-union tariffs: `t¹·(mⁱ¹ − mⁱ⁰) < 0`. -/
theorem tradeDiversion_revenue_neg {t1 m0 m1 : Fin 4 × Fin N → ℝ} {δ : Fin N → ℝ}
    (ht0 : ∀ n, t1 (0, n) = 0) (h0 : ∀ n, m1 (0, n) - m0 (0, n) = δ n)
    (h1 : ∀ n, m1 (1, n) = m0 (1, n)) (h2 : ∀ n, m1 (2, n) = m0 (2, n))
    (h3 : ∀ n, m1 (3, n) - m0 (3, n) = -δ n) (htpos : ∀ n, 0 ≤ t1 (3, n)) (hδ : ∀ n, 0 ≤ δ n)
    (n₀ : Fin N) (ht₀ : 0 < t1 (3, n₀)) (hδ₀ : 0 < δ n₀) :
    t1 ⬝ᵥ (m1 - m0) < 0 := by
  rw [tradeDiversion_revenue ht0 h0 h1 h2 h3, neg_neg_iff_pos]
  exact Finset.sum_pos' (fun n _ => mul_nonneg (htpos n) (hδ n))
    ⟨n₀, mem_univ _, mul_pos ht₀ hδ₀⟩

/-- Feenstra, p. 193, an example of trade diversion: one good, external tariff `1`, one unit of
imports moves from the outside supplier to a union supplier, and `t¹·(mⁱ¹ − mⁱ⁰) = −1 < 0`. -/
theorem tradeDiversion_example :
    let t1 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 3 then 1 else 0
    let m0 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 3 then 1 else 0
    let m1 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 0 then 1 else 0
    t1 ⬝ᵥ (m1 - m0) = -1 := by
  intro t1 m0 m1
  rw [regional_dot_blocks]
  simp [t1, m0, m1]

/-- Feenstra, p. 194: the corrected Kemp–Wan intra-union transfer received by member `i`,
`−[(p*⁰ − p*¹)·mⁱ⁰ + t¹·(mⁱ¹ − mⁱ⁰)]` (the book prints `−t¹·(mⁱ¹ − mⁱ⁰)`). -/
def kempWanTransfer (ps0 ps1 t1 m0 m1 : Fin 4 × Fin N → ℝ) : ℝ :=
  -((ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0))

/-- With external prices fixed (blocks `2`, `3`) and the rest of the world's net exports zero
on blocks `0`, `1`, the value `(p*⁰ − p*¹)·x*` is zero. -/
theorem kempWan_tot_zero {ps0 ps1 xs : Fin 4 × Fin N → ℝ}
    (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n)) :
    (ps0 - ps1) ⬝ᵥ xs = 0 := by
  rw [regional_dot_blocks]
  simp [(hx _).1, (hx _).2, (hfix _).1, (hfix _).2]

/-- Feenstra, the Kemp–Wan transfers are self-financing, p. 194: with (6.11) `∑ᵢ mⁱ⁰ = x*`,
(6.12) `∑ᵢ mⁱ¹ = x*`, fixed external prices and `x*` zero on blocks `0`, `1`, the corrected
transfers sum to zero (and so do the printed ones, `∑ᵢ t¹·(mⁱ¹ − mⁱ⁰) = 0`). -/
theorem kempWan_transfers_sum_zero {ps0 ps1 t1 xs : Fin 4 × Fin N → ℝ}
    {m0 m1 : γ → Fin 4 × Fin N → ℝ} (h611 : ∑ i, m0 i = xs) (h612 : ∑ i, m1 i = xs)
    (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n)) :
    ∑ i, kempWanTransfer ps0 ps1 t1 (m0 i) (m1 i) = 0 ∧ ∑ i, t1 ⬝ᵥ (m1 i - m0 i) = 0 := by
  have hs : ∑ i, t1 ⬝ᵥ (m1 i - m0 i) = 0 := by
    simp only [dotProduct_sub, sum_sub_distrib, gains_sum_dotProduct, h611, h612, sub_self]
  refine ⟨?_, hs⟩
  simp only [kempWanTransfer, sum_neg_distrib, sum_add_distrib, hs, gains_sum_dotProduct, h611,
    kempWan_tot_zero hx hfix, add_zero, neg_zero]

/-- Feenstra, Theorem (Kemp and Wan 1976; Grinols 1981), p. 194, with the corrected transfers:
members of a customs union with a common external tariff `t¹` that leaves world prices of external
trade and the rest of the world's net exports unchanged ((6.11)–(6.12)) apply the transfers (6.8)
within each country. Then no household is worse off, each member's budget plus its intra-union
transfer `kempWanTransfer` is nonnegative, and the intra-union transfers sum to zero. The
existence of such a `t¹` (Kemp and Wan's fixed-point argument) is a hypothesis here. -/
theorem kempWan [Nonempty η] {T : γ → Set ((Fin 4 × Fin N → ℝ) × (κ → ℝ))}
    {ps0 ps1 t1 xs : Fin 4 × Fin N → ℝ} {t0 p0 p1 c0 y0 y1 m0 m1 : γ → Fin 4 × Fin N → ℝ}
    {w0 w1 v0 v1 : γ → κ → ℝ} {u : γ → η → (Fin 4 × Fin N → ℝ) → (κ → ℝ) → ℝ}
    {ch c1 : γ → η → Fin 4 × Fin N → ℝ} {vh v1h : γ → η → κ → ℝ}
    (hT : ∀ i, gainsConeTech (T i)) (h0 : ∀ i, (y0 i, v0 i) ∈ T i)
    (hz0 : ∀ i, gainsProfit (p0 i) (w0 i) (y0 i) (v0 i) = 0)
    (hmax1 : ∀ i, gainsProfitMax (T i) (p1 i) (w1 i) (y1 i) (v1 i))
    (hp0 : ∀ i, p0 i = ps0 + t0 i) (hp1 : ∀ i, p1 i = ps1 + t1)
    (hc : ∀ i, ∑ h, ch i h = c0 i) (hv : ∀ i, ∑ h, vh i h = v0 i)
    (hm0 : ∀ i, m0 i = c0 i - y0 i)
    (hbud : ∀ i h, p0 i ⬝ᵥ ch i h ≤ w0 i ⬝ᵥ vh i h + t0 i ⬝ᵥ m0 i / Fintype.card η)
    (hopt : ∀ i h, gainsIsOptimal (u i h) (p1 i) (w1 i)
      (tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i) (t0 i ⬝ᵥ m0 i / Fintype.card η)
        (ch i h) (vh i h)) (c1 i h) (v1h i h))
    (h611 : ∑ i, m0 i = xs) (h612 : ∑ i, m1 i = xs) (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n)) :
    (∀ i h, u i h (ch i h) (vh i h) ≤ u i h (c1 i h) (v1h i h)) ∧
      (∀ i, 0 ≤ t1 ⬝ᵥ m1 i - ∑ h, tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i)
          (t0 i ⬝ᵥ m0 i / Fintype.card η) (ch i h) (vh i h) +
        kempWanTransfer ps0 ps1 t1 (m0 i) (m1 i)) ∧
      ∑ i, kempWanTransfer ps0 ps1 t1 (m0 i) (m1 i) = 0 := by
  refine ⟨fun i h => (hopt i h).2 _ _ ((equation_6_9 _ _ _ _ _ _ _).2 (hbud i h)), fun i => ?_,
    (kempWan_transfers_sum_zero h611 h612 hx hfix).1⟩
  have := equation_6_10 (m1 := m1 i) (hT i) (h0 i) (hz0 i) (hmax1 i) (hp0 i) (hp1 i) (hc i)
    (hv i) (hm0 i)
  unfold kempWanTransfer
  linarith

/-- Feenstra, (6.13) implies (6.12), p. 195: if each member's external trade (blocks `2`, `3`) is
unchanged, block-`1` trade is zero, and intra-union trade nets out (`∑ᵢ mⁱ¹ = 0` on block `0`),
then total union imports still equal `x*(p*⁰)`. -/
theorem equation_6_13_implies_6_12 {xs : Fin 4 × Fin N → ℝ} {m0 m1 : γ → Fin 4 × Fin N → ℝ}
    (h611 : ∑ i, m0 i = xs) (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0)
    (h613 : ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n))
    (hblock1 : ∀ i n, m1 i (1, n) = 0) (hclear : ∀ n, ∑ i, m1 i (0, n) = 0) :
    ∑ i, m1 i = xs := by
  funext ⟨b, n⟩
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
  · rw [Finset.sum_apply, hclear n, (hx n).1]
  · rw [Finset.sum_apply, (hx n).2]
    simp [hblock1]
  · rw [← h611, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => ((h613 i n).1).symm
  · rw [← h611, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => ((h613 i n).2).symm

omit [Fintype γ] in
/-- Feenstra, p. 196: transshipment through a low-tariff member, which changes some member's
imports from outside the FTA, violates (6.13). -/
theorem krishnaPanagariya_transshipment {m0 m1 : γ → Fin 4 × Fin N → ℝ} (i : γ) (n : Fin N)
    (hship : m1 i (3, n) ≠ m0 i (3, n)) :
    ¬ ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n) :=
  fun h => hship (h i n).2.symm

/-- The intra-FTA terms-of-trade term `∑ₙ (p*⁰ − p*¹)₍₀,ₙ₎ m⁰₍₀,ₙ₎` that the printed proofs
drop. -/
def krishnaPanagariyaIntraToT (ps0 ps1 m0 : Fin 4 × Fin N → ℝ) : ℝ :=
  ∑ n, (ps0 (0, n) - ps1 (0, n)) * m0 (0, n)

/-- Feenstra, p. 196: under the Krishna–Panagariya conditions the (6.10) bound
`(p*⁰ − p*¹)·mⁱ⁰ + tⁱ¹·(mⁱ¹ − mⁱ⁰)` reduces to the intra-FTA terms-of-trade term, not to zero. -/
theorem krishnaPanagariya_bound_eq {ps0 ps1 t1 m0 m1 : Fin 4 × Fin N → ℝ}
    (ht0 : ∀ n, t1 (0, n) = 0) (hb1 : ∀ n, m0 (1, n) = 0 ∧ m1 (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n))
    (h613 : ∀ n, m0 (2, n) = m1 (2, n) ∧ m0 (3, n) = m1 (3, n)) :
    (ps0 - ps1) ⬝ᵥ m0 + t1 ⬝ᵥ (m1 - m0) = krishnaPanagariyaIntraToT ps0 ps1 m0 := by
  rw [regional_dot_blocks, regional_dot_blocks, krishnaPanagariyaIntraToT]
  simp [ht0, (hb1 _).1, (hb1 _).2, (hfix _).1, (hfix _).2, (h613 _).1, (h613 _).2]

omit [Fintype γ] in
/-- Feenstra, Theorem (Krishna and Panagariya 2002), p. 195, with the needed extra hypothesis:
members of a free-trade area with member-specific external tariffs `tⁱ¹` (zero on intra-FTA goods)
keeping each member's external trade unchanged (6.13) and external world prices fixed apply the
transfers (6.8) within each country. If, in addition, each member's intra-FTA terms-of-trade term
is nonnegative (`hintra`), then no household is worse off and every member's budget is
nonnegative. -/
theorem krishnaPanagariya [Nonempty η] {T : γ → Set ((Fin 4 × Fin N → ℝ) × (κ → ℝ))}
    {ps0 ps1 : Fin 4 × Fin N → ℝ} {t0 t1 p0 p1 c0 y0 y1 m0 m1 : γ → Fin 4 × Fin N → ℝ}
    {w0 w1 v0 v1 : γ → κ → ℝ} {u : γ → η → (Fin 4 × Fin N → ℝ) → (κ → ℝ) → ℝ}
    {ch c1 : γ → η → Fin 4 × Fin N → ℝ} {vh v1h : γ → η → κ → ℝ}
    (hT : ∀ i, gainsConeTech (T i)) (h0 : ∀ i, (y0 i, v0 i) ∈ T i)
    (hz0 : ∀ i, gainsProfit (p0 i) (w0 i) (y0 i) (v0 i) = 0)
    (hmax1 : ∀ i, gainsProfitMax (T i) (p1 i) (w1 i) (y1 i) (v1 i))
    (hp0 : ∀ i, p0 i = ps0 + t0 i) (hp1 : ∀ i, p1 i = ps1 + t1 i)
    (hc : ∀ i, ∑ h, ch i h = c0 i) (hv : ∀ i, ∑ h, vh i h = v0 i)
    (hm0 : ∀ i, m0 i = c0 i - y0 i)
    (hbud : ∀ i h, p0 i ⬝ᵥ ch i h ≤ w0 i ⬝ᵥ vh i h + t0 i ⬝ᵥ m0 i / Fintype.card η)
    (hopt : ∀ i h, gainsIsOptimal (u i h) (p1 i) (w1 i)
      (tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i) (t0 i ⬝ᵥ m0 i / Fintype.card η)
        (ch i h) (vh i h)) (c1 i h) (v1h i h))
    (ht0 : ∀ i n, t1 i (0, n) = 0) (hb1 : ∀ i n, m0 i (1, n) = 0 ∧ m1 i (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n))
    (h613 : ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n))
    (hintra : ∀ i, 0 ≤ krishnaPanagariyaIntraToT ps0 ps1 (m0 i)) :
    (∀ i h, u i h (ch i h) (vh i h) ≤ u i h (c1 i h) (v1h i h)) ∧
      ∀ i, 0 ≤ t1 i ⬝ᵥ m1 i - ∑ h, tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i)
          (t0 i ⬝ᵥ m0 i / Fintype.card η) (ch i h) (vh i h) := by
  refine ⟨fun i h => (hopt i h).2 _ _ ((equation_6_9 _ _ _ _ _ _ _).2 (hbud i h)), fun i => ?_⟩
  have := equation_6_10 (m1 := m1 i) (hT i) (h0 i) (hz0 i) (hmax1 i) (hp0 i) (hp1 i) (hc i)
    (hv i) (hm0 i)
  rw [krishnaPanagariya_bound_eq (ht0 i) (hb1 i) hfix (h613 i)] at this
  linarith [hintra i]

/-- Feenstra, Krishna–Panagariya, p. 195: the extra hypothesis holds when intra-FTA world prices
do not change. -/
theorem krishnaPanagariya_intraPricesFixed {ps0 ps1 m0 : Fin 4 × Fin N → ℝ}
    (h : ∀ n, ps0 (0, n) = ps1 (0, n)) : 0 ≤ krishnaPanagariyaIntraToT ps0 ps1 m0 := by
  simp [krishnaPanagariyaIntraToT, h]

/-- Feenstra, Krishna–Panagariya, p. 195: the extra hypothesis holds when the member had no
initial intra-FTA trade. -/
theorem krishnaPanagariya_noInitialIntraTrade {ps0 ps1 m0 : Fin 4 × Fin N → ℝ}
    (h : ∀ n, m0 (0, n) = 0) : 0 ≤ krishnaPanagariyaIntraToT ps0 ps1 m0 := by
  simp [krishnaPanagariyaIntraToT, h]

/-- Feenstra, Krishna–Panagariya with intra-FTA transfers, p. 195: without the extra hypothesis,
the transfers `−krishnaPanagariyaIntraToT` make every member's budget nonnegative, and they sum
to zero over the FTA because initial intra-FTA trade nets out (`∑ᵢ mⁱ⁰ = x*`, zero on block
`0`). -/
theorem krishnaPanagariya_withTransfers [Nonempty η]
    {T : γ → Set ((Fin 4 × Fin N → ℝ) × (κ → ℝ))}
    {ps0 ps1 xs : Fin 4 × Fin N → ℝ} {t0 t1 p0 p1 c0 y0 y1 m0 m1 : γ → Fin 4 × Fin N → ℝ}
    {w0 w1 v0 v1 : γ → κ → ℝ} {ch : γ → η → Fin 4 × Fin N → ℝ} {vh : γ → η → κ → ℝ}
    (hT : ∀ i, gainsConeTech (T i)) (h0 : ∀ i, (y0 i, v0 i) ∈ T i)
    (hz0 : ∀ i, gainsProfit (p0 i) (w0 i) (y0 i) (v0 i) = 0)
    (hmax1 : ∀ i, gainsProfitMax (T i) (p1 i) (w1 i) (y1 i) (v1 i))
    (hp0 : ∀ i, p0 i = ps0 + t0 i) (hp1 : ∀ i, p1 i = ps1 + t1 i)
    (hc : ∀ i, ∑ h, ch i h = c0 i) (hv : ∀ i, ∑ h, vh i h = v0 i)
    (hm0 : ∀ i, m0 i = c0 i - y0 i)
    (ht0 : ∀ i n, t1 i (0, n) = 0) (hb1 : ∀ i n, m0 i (1, n) = 0 ∧ m1 i (1, n) = 0)
    (hfix : ∀ n, ps0 (2, n) = ps1 (2, n) ∧ ps0 (3, n) = ps1 (3, n))
    (h613 : ∀ i n, m0 i (2, n) = m1 i (2, n) ∧ m0 i (3, n) = m1 i (3, n))
    (h611 : ∑ i, m0 i = xs) (hx : ∀ n, xs (0, n) = 0 ∧ xs (1, n) = 0) :
    (∀ i, 0 ≤ t1 i ⬝ᵥ m1 i - ∑ h, tariffReformTransfer (p1 i) (p0 i) (w1 i) (w0 i)
          (t0 i ⬝ᵥ m0 i / Fintype.card η) (ch i h) (vh i h) -
        krishnaPanagariyaIntraToT ps0 ps1 (m0 i)) ∧
      ∑ i, krishnaPanagariyaIntraToT ps0 ps1 (m0 i) = 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · have := equation_6_10 (m1 := m1 i) (hT i) (h0 i) (hz0 i) (hmax1 i) (hp0 i) (hp1 i) (hc i)
      (hv i) (hm0 i)
    rw [krishnaPanagariya_bound_eq (ht0 i) (hb1 i) hfix (h613 i)] at this
    linarith
  · simp only [krishnaPanagariyaIntraToT]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_apply, h611, (hx n).1, mul_zero]

/-! ### The counterexample to the printed per-country bound -/

/-- Counterexample data: world prices, intra-union good `(0, 0)` at `2` initially and `1` after,
all other goods at `1`. -/
def kwCexPs0 : Fin 4 × Fin 1 → ℝ := fun j => if j.1 = 0 then 2 else 1

/-- Counterexample data: world prices after the union, all `1`. -/
def kwCexPs1 : Fin 4 × Fin 1 → ℝ := fun _ => 1

/-- Counterexample data: country `1` produces two units of the intra-union good. -/
def kwCexY0 : Fin 2 → Fin 4 × Fin 1 → ℝ := fun i j => if i = 1 ∧ j.1 = 0 then 2 else 0

/-- Counterexample data: country `1` uses two units of its one factor. -/
def kwCexV0 : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 1 then 2 else 0

/-- Counterexample data: each country's single household consumes one unit of the intra-union
good. -/
def kwCexC0 : Fin 2 → Fin 4 × Fin 1 → ℝ := fun _ j => if j.1 = 0 then 1 else 0

/-- Counterexample data: initial imports `c⁰ − y⁰`: country `0` imports one unit of the
intra-union good from country `1`. -/
def kwCexM0 : Fin 2 → Fin 4 × Fin 1 → ℝ := fun i => kwCexC0 i - kwCexY0 i

/-- Counterexample data: initial wages, `2` in country `1` (zero profit at `p⁰`), `1` in
country `0`. -/
def kwCexW0 : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 1 then 2 else 1

/-- Counterexample data: wages after the union, `1`. -/
def kwCexW1 : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

/-- Counterexample: member `1`'s budget surplus `t¹·m¹ − ∑ Rʰ` after the transfers (6.8) is `−1`
(its single household supplies two units of the factor). -/
theorem kwCex_budget :
    (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 -
        ∑ _h : Fin 1, tariffReformTransfer kwCexPs1 kwCexPs0 (kwCexW1 1) (kwCexW0 1)
          ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 / Fintype.card (Fin 1)) (kwCexC0 1)
          (fun _ => 2) = -1 := by
  simp only [tariffReformTransfer, zero_dotProduct, zero_div, add_zero, Fin.sum_univ_one,
    zero_sub]
  rw [regional_dot_blocks]
  simp [kwCexPs0, kwCexPs1, kwCexW0, kwCexW1, kwCexC0, dotProduct]
  norm_num

/-- Feenstra, p. 194, the printed Kemp–Wan step is false: in this two-country union (no
tariffs before or after, one household per member, external prices and the rest of the world's
trade `x* = 0` unchanged, `m¹ = m⁰`, no production gains since `(y⁰, v⁰)` earns zero profit at
both price systems), the exporting member `1`'s budget surplus after (6.8) is `−1`, below the
printed bound `t¹·(m¹ − m⁰) = 0`; the printed transfers `−t¹·(mⁱ¹ − mⁱ⁰) = 0` leave it in
deficit. -/
theorem kempWan_printed_false :
    (∀ i, gainsProfit kwCexPs0 (kwCexW0 i) (kwCexY0 i) (kwCexV0 i) = 0) ∧
      (∀ i, gainsProfit kwCexPs1 (kwCexW1 i) (kwCexY0 i) (kwCexV0 i) = 0) ∧
      kwCexPs0 = kwCexPs0 + (0 : Fin 4 × Fin 1 → ℝ) ∧
      kwCexPs1 = kwCexPs1 + (0 : Fin 4 × Fin 1 → ℝ) ∧
      (∀ i, ∑ _h : Fin 1, kwCexC0 i = kwCexC0 i) ∧
      ∑ _h : Fin 1, (fun _ => 2 : Fin 1 → ℝ) = kwCexV0 1 ∧
      (∀ i, kwCexM0 i = kwCexC0 i - kwCexY0 i) ∧
      ∑ i, kwCexM0 i = 0 ∧
      (∀ n, (0 : Fin 4 × Fin 1 → ℝ) (0, n) = 0 ∧ (0 : Fin 4 × Fin 1 → ℝ) (1, n) = 0) ∧
      (∀ n, kwCexPs0 (2, n) = kwCexPs1 (2, n) ∧ kwCexPs0 (3, n) = kwCexPs1 (3, n)) ∧
      (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 -
          ∑ _h : Fin 1, tariffReformTransfer kwCexPs1 kwCexPs0 (kwCexW1 1) (kwCexW0 1)
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 / Fintype.card (Fin 1)) (kwCexC0 1)
            (fun _ => 2) <
        (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (kwCexM0 1 - kwCexM0 1) := by
  have hp : ∀ i : Fin 2, gainsProfit kwCexPs0 (kwCexW0 i) (kwCexY0 i) (kwCexV0 i) = 0 := by
    intro i
    rw [gainsProfit, regional_dot_blocks]
    fin_cases i <;> simp [kwCexPs0, kwCexW0, kwCexY0, kwCexV0, dotProduct]
  have hp1 : ∀ i : Fin 2, gainsProfit kwCexPs1 (kwCexW1 i) (kwCexY0 i) (kwCexV0 i) = 0 := by
    intro i
    rw [gainsProfit, regional_dot_blocks]
    fin_cases i <;> simp [kwCexPs1, kwCexW1, kwCexY0, kwCexV0, dotProduct]
  refine ⟨hp, hp1, by simp, by simp, fun _ => by simp, by funext; simp [kwCexV0],
    fun _ => rfl, ?_, fun _ => by simp, fun _ => by simp [kwCexPs0, kwCexPs1], ?_⟩
  · funext j
    simp only [kwCexM0, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, kwCexC0, kwCexY0,
      Pi.zero_apply]
    by_cases hj : j.1 = 0
    · simp only [hj, ite_true, Fin.zero_eq_one_iff, and_true]
      norm_num
    · simp [hj]
  · rw [kwCex_budget]
    simp

/-- Feenstra, p. 196, the printed Krishna–Panagariya step is false: the same data satisfy the
FTA conditions (zero tariffs, (6.13) with `m¹ = m⁰`, block `1` empty, external prices fixed), yet
the bound `(p*⁰ − p*¹)·m⁰ + t¹·(m¹ − m⁰)` for member `1` is its intra-FTA terms-of-trade term
`−1 < 0` rather than `0`, and its budget surplus after (6.8) is exactly `−1`. -/
theorem krishnaPanagariya_printed_false :
    (∀ n, (0 : Fin 4 × Fin 1 → ℝ) (0, n) = 0) ∧
      (∀ n, kwCexM0 1 (1, n) = 0 ∧ kwCexM0 1 (1, n) = 0) ∧
      (∀ n, kwCexPs0 (2, n) = kwCexPs1 (2, n) ∧ kwCexPs0 (3, n) = kwCexPs1 (3, n)) ∧
      (∀ n, kwCexM0 1 (2, n) = kwCexM0 1 (2, n) ∧ kwCexM0 1 (3, n) = kwCexM0 1 (3, n)) ∧
      (kwCexPs0 - kwCexPs1) ⬝ᵥ kwCexM0 1 + (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (kwCexM0 1 - kwCexM0 1) =
        krishnaPanagariyaIntraToT kwCexPs0 kwCexPs1 (kwCexM0 1) ∧
      krishnaPanagariyaIntraToT kwCexPs0 kwCexPs1 (kwCexM0 1) = -1 ∧
      (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 -
          ∑ _h : Fin 1, tariffReformTransfer kwCexPs1 kwCexPs0 (kwCexW1 1) (kwCexW0 1)
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ kwCexM0 1 / Fintype.card (Fin 1)) (kwCexC0 1)
            (fun _ => 2) < 0 := by
  have hb1 : ∀ n, kwCexM0 1 (1, n) = 0 ∧ kwCexM0 1 (1, n) = 0 := fun _ => by
    simp [kwCexM0, kwCexC0, kwCexY0]
  have hfix : ∀ n, kwCexPs0 (2, n) = kwCexPs1 (2, n) ∧ kwCexPs0 (3, n) = kwCexPs1 (3, n) :=
    fun _ => by simp [kwCexPs0, kwCexPs1]
  refine ⟨fun _ => rfl, hb1, hfix, fun _ => ⟨rfl, rfl⟩,
    krishnaPanagariya_bound_eq (fun _ => rfl) hb1 hfix fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [krishnaPanagariyaIntraToT, kwCexPs0, kwCexPs1, kwCexM0, kwCexC0, kwCexY0]
    norm_num
  · rw [kwCex_budget]
    norm_num

/-! ### Non-vacuity of `kempWan` and `krishnaPanagariya` -/

/-- Instance data: unit prices of the 4N goods. -/
def kwOneG : Fin 4 × Fin 1 → ℝ := fun _ => 1

/-- Instance data: unit wage or unit labour supply. -/
def kwOneF : Fin 1 → ℝ := fun _ => 1

/-- Instance data: one unit of the intra-union good `(0, 0)`. -/
def kwInstE : Fin 4 × Fin 1 → ℝ := fun j => if j = (0, 0) then 1 else 0

/-- Instance data: the technology `∑ⱼ yⱼ ≤ v` (a cone). -/
def kwInstTech : Set ((Fin 4 × Fin 1 → ℝ) × (Fin 1 → ℝ)) := {q | kwOneG ⬝ᵥ q.1 ≤ q.2 0}

/-- Instance data: utility `∑ⱼ cⱼ − v²/2`. -/
noncomputable def kwInstU (c : Fin 4 × Fin 1 → ℝ) (v : Fin 1 → ℝ) : ℝ :=
  kwOneG ⬝ᵥ c - v 0 ^ 2 / 2

theorem kwInst_one_dot_e : kwOneG ⬝ᵥ kwInstE = 1 := by
  simp [kwOneG, kwInstE, dotProduct]

theorem kwOneF_dot (v : Fin 1 → ℝ) : kwOneF ⬝ᵥ v = v 0 := by
  simp [kwOneF, dotProduct]

theorem kwInstTech_cone : gainsConeTech kwInstTech := by
  rintro q hq α hα
  simp only [kwInstTech, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
    smul_eq_mul, Pi.smul_apply] at hq ⊢
  exact mul_le_mul_of_nonneg_left hq hα

theorem kwInst_profitMax : gainsProfitMax kwInstTech kwOneG kwOneF kwInstE kwOneF := by
  refine ⟨by simp [kwInstTech, kwInst_one_dot_e, kwOneF], ?_⟩
  rintro q hq
  simp only [kwInstTech, Set.mem_ofPred_eq] at hq
  rw [gainsProfit, gainsProfit, kwInst_one_dot_e, kwOneF_dot, kwOneF_dot]
  simp only [kwOneF]
  linarith

theorem kwInst_optimal :
    gainsIsOptimal kwInstU kwOneG kwOneF
      (tariffReformTransfer kwOneG kwOneG kwOneF kwOneF
        ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1)) kwInstE
        kwOneF) kwInstE kwOneF := by
  simp only [tariffReformTransfer, sub_self, zero_dotProduct, zero_div, add_zero]
  refine ⟨by rw [kwInst_one_dot_e, kwOneF_dot]; simp [kwOneF], fun c' v' hb => ?_⟩
  simp only [kwInstU, kwInst_one_dot_e]
  rw [kwOneF_dot] at hb
  simp only [kwOneF]
  nlinarith [sq_nonneg (v' 0 - 1)]

theorem kwInst_zero_profit : gainsProfit kwOneG kwOneF kwInstE kwOneF = 0 := by
  rw [gainsProfit, kwInst_one_dot_e, kwOneF_dot]
  simp [kwOneF]

theorem kwInst_budget :
    kwOneG ⬝ᵥ kwInstE ≤ kwOneF ⬝ᵥ kwOneF +
      (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1) := by
  rw [kwInst_one_dot_e, kwOneF_dot]
  simp [kwOneF]

/-- Non-vacuity of `kempWan`: two identical members with no tariffs, all prices and wages `1`,
each producing and consuming one unit of the intra-union good with one unit of labour; every
hypothesis of `kempWan` is discharged for this economy. -/
theorem kempWan_instance :
    (∀ (_i : Fin 2) (_h : Fin 1), kwInstU kwInstE kwOneF ≤ kwInstU kwInstE kwOneF) ∧
      (∀ _i : Fin 2, 0 ≤ (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) -
          ∑ _h : Fin 1, tariffReformTransfer kwOneG kwOneG kwOneF kwOneF
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1))
            kwInstE kwOneF +
        kempWanTransfer kwOneG kwOneG 0 0 0) ∧
      ∑ _i : Fin 2, kempWanTransfer kwOneG kwOneG 0 0 0 = 0 :=
  kempWan (γ := Fin 2) (η := Fin 1) (T := fun _ => kwInstTech) (u := fun _ _ => kwInstU)
    (p0 := fun _ => kwOneG) (p1 := fun _ => kwOneG) (w0 := fun _ => kwOneF)
    (w1 := fun _ => kwOneF) (y0 := fun _ => kwInstE) (y1 := fun _ => kwInstE)
    (c0 := fun _ => kwInstE) (v0 := fun _ => kwOneF) (v1 := fun _ => kwOneF)
    (ch := fun _ _ => kwInstE) (c1 := fun _ _ => kwInstE) (vh := fun _ _ => kwOneF)
    (v1h := fun _ _ => kwOneF) (t0 := fun _ => 0) (m0 := fun _ => 0) (m1 := fun _ => 0)
    (xs := 0) (fun _ => kwInstTech_cone) (fun _ => kwInst_profitMax.1)
    (fun _ => kwInst_zero_profit) (fun _ => kwInst_profitMax) (fun _ => by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => kwInst_budget) (fun _ _ => kwInst_optimal) (by simp) (by simp)
    (fun _ => by simp) (fun _ => ⟨rfl, rfl⟩)

/-- Non-vacuity of `krishnaPanagariya`: the same economy as an FTA (member tariffs zero); every
hypothesis, including the extra intra-FTA terms-of-trade hypothesis, is discharged. -/
theorem krishnaPanagariya_instance :
    (∀ (_i : Fin 2) (_h : Fin 1), kwInstU kwInstE kwOneF ≤ kwInstU kwInstE kwOneF) ∧
      ∀ _i : Fin 2, 0 ≤ (0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) -
          ∑ _h : Fin 1, tariffReformTransfer kwOneG kwOneG kwOneF kwOneF
            ((0 : Fin 4 × Fin 1 → ℝ) ⬝ᵥ (0 : Fin 4 × Fin 1 → ℝ) / Fintype.card (Fin 1))
            kwInstE kwOneF :=
  krishnaPanagariya (γ := Fin 2) (η := Fin 1) (T := fun _ => kwInstTech)
    (u := fun _ _ => kwInstU) (ps0 := kwOneG) (ps1 := kwOneG)
    (p0 := fun _ => kwOneG) (p1 := fun _ => kwOneG) (w0 := fun _ => kwOneF)
    (w1 := fun _ => kwOneF) (y0 := fun _ => kwInstE) (y1 := fun _ => kwInstE)
    (c0 := fun _ => kwInstE) (v0 := fun _ => kwOneF) (v1 := fun _ => kwOneF)
    (ch := fun _ _ => kwInstE) (c1 := fun _ _ => kwInstE) (vh := fun _ _ => kwOneF)
    (v1h := fun _ _ => kwOneF) (t0 := fun _ => 0) (t1 := fun _ => 0) (m0 := fun _ => 0)
    (m1 := fun _ => 0) (fun _ => kwInstTech_cone) (fun _ => kwInst_profitMax.1)
    (fun _ => kwInst_zero_profit) (fun _ => kwInst_profitMax) (fun _ => by simp)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => kwInst_budget) (fun _ _ => kwInst_optimal) (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ => krishnaPanagariya_noInitialIntraTrade fun _ => rfl)

end Feenstra.GainsFromTrade
