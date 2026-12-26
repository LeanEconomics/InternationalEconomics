# Corrections and departures: Feenstra Chapter 6

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 6, "Gains from Trade and Regional Agreements", pp. 174–208. Pages are the printed
pages. Lean names are relative to `Feenstra.GainsFromTrade`; names from other projects are
qualified. Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 181 (and fn 1, p. 184), misreference.** Printed: zero autarky profits hold "as in (6.2)". In
   fact (6.2) is the free-trade budget constraint. The zero-profit equation pᵃ·yᵃ − wᵃ·vᵃ = 0 (p.
   179) is unnumbered, and fn 1's "(6.2) does not hold" means that equation. Confirmed in the text.
   Lean: the hypothesis `hza` of `equation_6_4_identity` / `equation_6_4` (no counterexample
   needed).
2. **p. 189, (6.6), misprint.** Printed: "p⁰ is the autarky vector of commodity prices, w⁰ the
   autarky vector of factor prices". These are the *initial* (restricted-trade) prices, copied from
   (6.1). Confirmed. Lean: `grinolsWong_juKrishna` (no autarky assumption), and
   `grinolsWong_juKrishna_instance` exhibits an initial situation with m⁰ ≠ 0.
3. **p. 201, below (6.17), misprint.** Printed: "adding and subtracting the term Σ Cᵢ(vᵢᵃ, w)". It
   should be Cᵢ(yᵢᵃ, w), as in the displayed (6.17). Confirmed from the rendered page. Lean:
   `equation_6_17`.
4. **p. 202, fn 9, misreference.** Printed: "If yᵢ = yᵢᵃ then (6.20) is not defined". It should be
   (6.19); (6.20) is the social utility function on p. 207. Confirmed. Lean: `equation_6_18` (sums
   over `yᵢ ≠ yᵢᵃ`).
5. **p. 196, KP proof, misreference.** Printed: "from (6.11), the government budget in each country
   is no less than …". It should be (6.10). Confirmed. Lean: `krishnaPanagariya` uses
   `equation_6_10`.
6. **pp. 194, 196, gap in the Kemp–Wan and Krishna–Panagariya proofs (missing term).** The proofs
   claim that, with world prices fixed, each member's budget is at least t¹·(mⁱ¹ − mⁱ⁰). But in the
   4N encoding p* includes the prices of intra-union goods (block 0), and these change when
   intra-union tariffs go. The (6.10) bound keeps (p*⁰ − p*¹)·mⁱ⁰ on block 0, which is nonzero
   country by country.
   - Kemp–Wan: true with corrected transfers −[(p*⁰ − p*¹)·mⁱ⁰ + t¹·(mⁱ¹ − mⁱ⁰)]. These sum to zero
     by (6.11)–(6.12), fixed external prices and x* = 0 on blocks 0–1. The book's own paragraph
     after the proof uses exactly this summed term. Lean: `kempWan`, `kempWan_transfers_sum_zero`.
   - Krishna–Panagariya: needs an extra hypothesis. Each member's intra-FTA terms-of-trade term
     Σₙ(p*⁰ − p*¹)₍₀,ₙ₎mⁱ⁰₍₀,ₙ₎ must be ≥ 0. Two special cases are proved: intra-FTA prices
     unchanged, or no initial intra-FTA trade. The alternative is intra-FTA transfers that sum to
     zero. Lean: `krishnaPanagariya`, `krishnaPanagariya_intraPricesFixed`,
     `krishnaPanagariya_noInitialIntraTrade`, `krishnaPanagariya_withTransfers`.
   - Counterexample (`kempWan_printed_false`, `krishnaPanagariya_printed_false`, `kwCex_budget`):
     - Data: two members, no tariffs, x* = 0, external prices fixed, m¹ = m⁰ (so (6.12) and (6.13)
       hold). The intra-union price falls from 2 to 1. Member 1 exports one unit to member 0. (y⁰,
       v⁰) earns zero profit at both price systems, so there are no production gains.
     - Result: member 1's budget surplus after (6.8) is −1, which is below the printed bound t¹·(m¹
       − m⁰) = 0.
     - Scope: the counterexample covers the hypotheses that the printed step uses. These are (6.8),
       aggregation, zero profits, p = p* + t, (6.11)–(6.12)/(6.13) and fixed external prices. It is
       not a full general equilibrium: household budgets (6.6) and optimality are not imposed, and
       member 0's household has no income. So it refutes the *proof step*, not necessarily the KP
       *conclusion*; no full general-equilibrium counterexample to KP is built.
7. **p. 178, Table 6.1, factual misprint.** "ARTICLE XVII Restrictions to Safeguard the Balance of
   Payments" should be Article XII; in GATT 1947, XVII is State Trading Enterprises. The table also
   runs XVI → XVII → XIX, so this entry is out of numerical order, which supports the correction. On
   p. 177, Article XI prints "quotes" for "quotas". Both confirmed in the text. Not formalisable
   (legal text).
8. **p. 202, CRS case of (6.19).** Printed: "C_i(y_i, w) = p_i y_i = y_i AC_i(w)". The middle
   equality is wrong. If C = p·y, then AC = p and ω = 0, which contradicts the conclusion ω = (p −
   AC)/p (the markup) drawn right after. The correct statement is C_i(y_i, w) = y_i AC_i(w). Lean:
   `grinols_omega_crs` (correct formula) and `grinols_crs_printed_false` (AC = 1, p = 2, y = 1: C(y)
   = 1 ≠ p·y = 2, and ω = 1/2).
9. **p. 206, (6.20) and Fig 6.3, missing hypothesis.** Social utility φ in (6.20) need not be
   quasi-concave when W and the uʰ are quasi-concave.
   - Counterexample: two goods, two consumers, W = u¹ + u² (nondecreasing, linear), u¹ = (2c₁ +
     c₂)², u² = (c₁ + 2c₂)². Both utilities are strictly increasing and quasi-concave on ℝ²₊. Then
     φ(1,0) ≥ 4 and φ(0,1) ≥ 4, but φ(½,½) ≤ 9/4.
   - What is true: φ is quasi-concave when W is nondecreasing and quasi-concave and the uʰ are
     *concave*.
   - The book itself only assumes quasi-concave uʰ and draws convex social indifference curves in
     Fig 6.3; it does not prove convexity.
   - Lean: `samuelsonSocialUtility_not_quasiconcave` and `equation_6_20_quasiconcave`.
10. **Minor, p. 203, Corollary.** For *strict* gains, the expanding industry must have strictly
    falling average cost or a positive markup. With a CRS zero-markup industry, ω = 0 and the
    weighted sum is 0. `grinols_corollary` states this hypothesis explicitly; no separate
    counterexample was written. The ω ≥ 0 proof also uses positive outputs (yᵢ, yᵢᵃ > 0) to divide
    by output; this is in `grinols_omega_nonneg`.

## Not formalised and limitations

* **KW existence.** The existence of the Kemp–Wan tariff t¹ is a hypothesis (it is an
  equilibrium-existence statement outside the chapter's argument); `kempWan_instance` shows the
  hypotheses are jointly satisfiable. The same holds for the existence of the post-reform
  equilibrium (its conditions are hypotheses).
* **KW/KP instances.** The instances (`kempWan_instance`, `krishnaPanagariya_instance`) are no-trade
  economies. The trade case is illustrated only by the counterexample data.
* **Households in KW/KP.** Each union member has households indexed by the same type `η`. This is a
  simplification of the book's country-specific household sets.
* **Helpman–Krugman conditions (pp. 203–204) and fn 6.** Not formalised; reasons are in the table.
* **Problem 6.1.** The "equal ratios at the optimum" step (needs continuity and strict monotonicity)
  is a hypothesis of `problem_6_1`. An instance is proved; the general equalisation lemma is not.


