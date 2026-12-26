# Corrections and departures: Feenstra Chapter 7

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 7, "Import Tariffs and Dumping", pp. 209–253. Pages are the printed pages. Lean names
are relative to `Feenstra.TariffsDumping`; names from other projects are qualified. Every book item
is located in the [source map](source-map.md).

## Corrections

1. **p. 223, below (7.19).** Printed: the elasticity is `η(x) = (dx/dp)(p/x) = p/(xp′(x))`. With
   that sign, `η < 0` and `p(1 − 1/η) = p − xp′`, which is not marginal revenue. True: `η =
   −(dx/dp)(p/x) = −p/(xp′)`, and then `p(1 − 1/η) = p + xp′`, so (7.19) and (7.19′) hold (with `η >
   1`). Lean: `foreignMonopolyElasticity`, `equation_7_19` (corrected),
   `equation_7_19_printed_false` (counterexample `p = x = 1`, `p′ = −1`: `2 ≠ 0`). Checked on the
   rendered PDF page (PDF p. 236): the minus sign is absent in print, not a pdftotext loss.
2. **p. 225.** Printed: "from (7.22b), dx/dt = 1/π*ₓₓ < 0". The shift of the foreign reaction curve
   comes from the foreign condition (7.22a). Lean: `cournotTariff_reaction_shift` (derived from
   (7.22a) via `equation_7_15`).
3. **p. 227.** Printed: the rise in domestic output "brings an additional terms of trade gain". The
   third term of (7.3′), `[p − C′(y)] dy/dt`, is the price–cost-margin (efficiency) gain, as the
   same page later says. Lean: `equation_7_3_prime`, `cournotTariff_small_tariff_gain` (the two
   positive terms are handled separately in the proof).
4. **p. 227.** Printed: "'perceived' marginal revenue for the foreign firm, p(z) + yp′(z)". `y` is
   home sales, so this is the home firm's perceived marginal revenue (its slope in `y` is `2p′ +
   yp″`, steeper than demand iff `p′ + yp″ < 0`). Lean: `cournotTariff_perceivedMR`,
   `problem_7_4_a`.
5. **p. 229, stability condition.** Printed: `π_qq π*_pp − π_qp π*_pp > 0`. True: `π_qq π*_pp − π_qp
   π*_pq > 0`, with the cross partial in place of the second `π*_pp`. Given the SOCs, this is
   equivalent to the product of the reaction-curve slopes being below one. Lean:
   `bertrand_stability_iff` (corrected) and `bertrand_stability_printed_false`. The counterexample
   is `π*_pp = π_qq = −1`, `π_qp = 1/2`, `π*_pq = 3`: the printed expression is 3/2 > 0, but the
   true one is −1/2.
6. **p. 232, "the fall in (p/q) shifts demand towards the domestic good"** The same page shows that
   `p/q` rises, and a rise is what shifts demand towards the domestic good. Lean:
   `bertrand_tariff_termsOfTrade`, which proves `d(p/q)/dτ > 0` along the equilibrium path. This is
   a wording error, so there is no counterexample.
7. **p. 243, the elasticities below (7.38).** Printed: `η = z/p′(z)p` and `η* = z*/p*′(z*)p*`. The
   rendered page (PDF p. 256) has no minus sign, and `z` and `p` are in the wrong places. True: `η =
   −p/(z p′(z))`, which is positive. With that value (7.38) is `p + y p′ = c`. Lean:
   `reciprocalDumpingElasticity` and `equation_7_38` (corrected), and `equation_7_38_printed_false`.
   The counterexample is `p = 1`, `p′ = −1`, `y = 1/2`, `z = 1`: then `p + yp′ = 1/2`, but the
   printed η gives `p(1 − (y/z)/η) = 3/2`.

## Not formalised and limitations

* No global existence of equilibria and no existence of the optimal tariff. The book differentiates
  equilibrium conditions without comment. The original theorems assume differentiable solution paths;
  their `_solved` versions prove the differentiability from primitives and the equilibrium condition
  near the point, and the `_exists` versions construct the path near one given equilibrium. The
  monopoly, supply, world-price and Bertrand versions also derive continuity of the path, from the
  second-order (or monotonicity) condition on an open interval containing it; with that condition at
  the equilibrium only, a path of solutions can jump (`equation_7_15_solved_atPoint_false`).
* Differentiable paths are still assumed, with no `_solved` version, in the identities (7.3)
  (`equation_7_3`, `equation_7_3_tariff`, true for any paths) and in the free-entry results
  `equation_7_26` and `antidumping_freeEntry_loss`, for which the book gives no equations.
* (7.6) is proved as an o(t²) bound for the general case and exactly for linear import demand. There
  is no closed-form Taylor remainder beyond that.
* Narrative and graphical items marked "not formalised" in the source map.
* Under Cournot competition with general costs, `cournotTariff_totalDiff_solved`,
  `equation_7_3_prime_solved` and `problem_7_4_b_solved` assume that the given path is continuous
  (`cournotTariff_totalDiff_exists` constructs one, by the implicit function theorem, and shows that
  it is locally the only equilibrium). With constant marginal costs, as in the book's welfare
  argument, continuity is derived. For Bertrand competition, existence near a given equilibrium is
  `bertrandPath_exists`; no stability condition is needed, because the ratio of the two first-order
  conditions is one strictly monotone equation in `p/q`.
* Problem 7.8 has the full instance `bertrand_ces_example` (demands from a price index with
  substitution elasticity 2), which also satisfies every hypothesis of the small-tariff welfare
  gain.
* The p. 233 optimal-tariff claims (zero under constant elasticity, a subsidy when the elasticity
  falls in price) are not formalised. They neglect the output term of (7.31). Only the
  terms-of-trade part (`dp*/dτ = 0`) is proved.
* Narrative, empirical and graphical items are marked "not formalised" in the source map.



