# Corrections and departures: Feenstra Chapter 8

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 8, "Import Quotas and Export Subsidies", pp. 254–299. Pages are the printed pages.
Lean names are relative to `Feenstra.QuotasSubsidies`; names from other projects are qualified.
Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 255, equivalent tariff.** Printed: t ≡ p₁ − p₀. True: t = p₁ − p* (Figure 8.1 has world
   price p* and no p₀). In the small country, reading p₀ as the free-trade price, it coincides with
   p*, so the misprint is harmless there. In the large country (Figure 8.2, where p₀ is the
   free-trade price) p₁ − p₀ is wrong; the equivalent tariff is the wedge p₁ − p* to the post-quota
   foreign price. Corrected: `tariffQuotaEquivalence`, `largeCountry_tariffQuotaEquivalence`.
   Counterexample: `equivalentTariff_printed_false` (M = 10 − p, X = p: the tariff p₁ − p₀ = 1 gives
   home price 11/2 ≠ 6).
2. **p. 298, Problem 8.3(c).** Printed right side: σ + (1−σ)Σⱼ pⱼcᵢ/I. True: σ + (1−σ)Σⱼ pⱼcⱼ/I (as
   in (8.9)). Corrected: `problem_8_3_c` / `equation_8_9`. Counterexample:
   `problem_8_3_c_printed_false` (σ = 2, a = 1, p = (1, 2), I = 1: true value 1, printed 0). The
   page also shows the leading minus sign on the left side.
3. **p. 268, (8.14), missing hypothesis.** The strict inequality df/dλ > 0 needs ∂g/∂z ≠ 0 (as well
   as a positive definite H). Corrected: `equation_8_14` (hypothesis `gradg ≠ 0`). Counterexample:
   `equation_8_14_needs_gradient` (g = 1 + (z−1)², f = 2 − (z−1)²: z = 1 is optimal for every λ ≥ 0,
   the second-order condition is strict, ∇g = 0, quality is constant).
4. **p. 272, Table 8.2, footnote b.** Printed: "Of the 2.106 million total"; the table entry is
   2,016,000 (and the text on p. 271 says 2.02 million). Should read 2.016 million.
   `table_8_2_footnote_b_printed_false` records it. (The difference column is arithmetically
   correct: `hedonic_table_8_2`.)
5. **p. 272, Table 8.2 dates; p. 279 dates**: confirmed from the page image. The rows "April
   1981–March 1983" and "April 1994–March 1985" should read 1982–83 and 1984–85, and "March
   1987–April 1988" (p. 279) should be April 1987–March 1988. Not formalised (labels).
6. **p. 273, fn 17**: confirmed. It speaks of "the variance of ω_it"; the error is ε_it of (8.19).
   `hedonic_fn17_variance` states it for ε.
7. **Minor, fn 19, p. 276.** 0.16/0.21 = 0.762; the book says "a pass-through of 0.75"
   (`hedonic_fn19_passThrough`). Also, "the 21% increase" is the 4% → 25% tariff in percentage
   points; the proportional rise in the border price is 1.25/1.04 − 1 ≈ 20.2%. Rounding or wording
   only; not counted as an error.
8. **(8.33)–(8.34), p. 294.** As printed, the logit denominator is Σ_{j=1}^N e^{−q_j}, and (8.34)
   then differences against an outside good 0 with q₀ = 0. With the printed denominator the shares
   of goods 1..N already sum to one, so s₀ = 0 and (8.34) cannot hold. The fix is to include j = 0
   in the sum (denominator 1 + Σ_{j=1}^N e^{−q_j}); then (8.34) follows. The survey's lead is
   confirmed. Corrected: `equation_8_33`, `equation_8_34`. Printed: `equation_8_33_printed_sum_one`,
   counterexample `equation_8_34_printed_false` (two products, q = 0).
9. **Theorem (Brander–Spencer; Eaton–Grossman), p. 291: missing hypotheses.** The statement gives no
   conditions. Part (a) needs πₓₓ < 0, p_{x*} < 0, a downward-sloping foreign reaction curve r*′ <
   0, and stability r′r*′ < 1. Part (b) needs x_p < 0, π_pp < 0, (p − C′)x_{p*} > 0, an
   upward-sloping r*′ > 0, and r′r*′ < 1. The text supplies all of these on pp. 286–290; the
   elasticity form on p. 289 implies r′r*′ < 1 (`thirdMarketBertrand_stability_of_elasticities`).
   Both parts are proved as local statements: a small subsidy (a) or a small tax (b) raises welfare.
   Lean: `branderSpencer_cournot`, `eatonGrossman_bertrand`, `branderSpencerEatonGrossman`. I give
   no counterexample to the unconditional statement. It is not cheap: in linear models the strategic
   term π_{x*}·r*′ keeps its sign (substitutes with strategic substitutes, or complements with
   strategic complements), so a counterexample needs nonlinear demand with substitutes that are
   strategic complements. This is recorded as a missing hypothesis, not a false statement.
   The original theorems take differentiable equilibrium paths and a differentiable foreign reaction
   curve as given. The versions `branderSpencer_cournot_solved`, `eatonGrossman_bertrand_solved` and
   `branderSpencerEatonGrossman_solved` assume only demands, costs, the conditions above and that
   each firm maximises profit; the `_exists` versions start from one free-trade Nash equilibrium.
   In part (b) the condition p > C′ is derived from (8.30).

## Modelling choices

* Bhagwati (p. 260): the book argues graphically. I use the FOC form: the quota output satisfies MR
  = MC, and the hypothesis "MR − MC decreasing" stands in for the second-order condition. Linear
  instances cover both y₂ < y₀ and y₂ > y₀, each with a global-optimality proof.
* Harris/Krishna (pp. 261–263) and Problem 8.2: a concrete linear differentiated Bertrand model (x =
  1 − p + q/2, y = 1 − q + p/2, zero costs). The kinked foreign reaction curve is proved to be the
  foreign constrained best response for every x̄ and q. The leader optimum is proved globally over
  all q. The general claim that the foreign firm gains is graphical in the book; it is proved for
  this instance only (with the weak home gain proved in general).
* (8.4)–(8.8): the firm's own products are the index type, and demand takes rivals' prices and
  income as fixed. (8.9)–(8.10) and (8.15) use the full CES system over all goods, with the firm
  selling a subset `F`. The FOCs are verified as exact derivatives, `HasDerivAt … 0`.
* (8.13): only the linear algebra (the implicit-function step that yields H·dz/dλ = ∇g/(g+λ)² is not
  formalised). (8.14) uses Mathlib `Matrix.PosDef`.
* (8.16): the envelope theorem is proved for min_z (g+λ)/f in the "touching from above" form (m(λ) ≤
  (g(z₀)+λ)/f(z₀) for all λ, with equality at λ₀). There, and in `equation_8_16`,
  m and μ are assumed differentiable. `ver_envelope_solved` and `equation_8_16_solved` prove this
  from continuous f and g on a compact set of characteristics, one quality among the minimisers at
  λ₀ (needed: `ver_envelope_needs_unique`), and the markup equation (8.8)–(8.9) with CES demands,
  holding the rivals' prices and total expenditure fixed.

## Not formalised and limitations

* The implicit-function derivation behind (8.13): it enters as the linear system.
* A general (non-instance) proof that the foreign firm gains under a VER at the free-trade level:
  the book's argument is graphical and needs reaction-curve shape assumptions it does not state.
* Empirical material: Tables 8.1, 8.3–8.5, Fig 8.5, (8.22) as a test.
* Problem 8.4's FOC content is also `equation_8_15`; `problem_8_4` states it with the uniqueness
  part.
* Feenstra (1986) three-good model: only the first-order terms-of-trade accounting is formalised.
  The book asserts the result without deriving it.
* Itoh–Kiyono: the general-equilibrium rise in w/w* and the final welfare comparison are not
  derived; the precise policy is in Itoh–Kiyono (1987), not in the book.
* The second-order conditions and reaction-curve slope properties enter as hypotheses. Deriving them
  is Problems 7.3 and 7.6 (Ch 7).
* In the `_solved` and `_exists` third-market theorems the second-order conditions and stability are
  assumed on an open range of quantities or prices, not only at the equilibrium, and Nash equilibrium
  means that each firm maximises profit on its range. The `_solved` versions also assume that the
  foreign firm has a best response to each home choice in the range; the `_exists` versions do not.
* (8.37) with the nested-logit derivatives substituted (the step the text mentions but does not
  carry out) is not formalised.
* Problem 8.5 is done for linear demand only (the problem asks for an illustration).


