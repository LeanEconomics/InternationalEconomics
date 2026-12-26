# Corrections and departures: Feenstra Chapter 1

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University
Press, 2004), Chapter 1, "Preliminaries: Two-Sector Models", pp. 1–30. Pages are the printed
pages. Lean names are relative to `Feenstra.TwoSectorModels`; names from other projects are
qualified. Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 14, (1.10), typographical.** The left-hand vector is printed as `(p̂ᵢ, p̂2)`; it should be
   `(p̂1, p̂2)`. The corrected system is `equation_1_10` and `equation_1_10_matrix`.
2. **pp. 14–15, (1.12a)/(1.13), and p. 17, (1.17): implicit positivity hypotheses.** The strict
   inequality `ŵ > p̂1` needs `θ1K > 0` and `r̂ < p̂2` needs `θ2L > 0`; likewise `ŷ1 > L̂` needs
   `λ2L > 0` and `ŷ2 < 0` needs `λ1K > 0`. In the model these always hold (`jonesTheta_pos`;
   `rybczynskiShare_pos` with positive outputs). The theorems with the hypotheses are
   `equation_1_12a`, `equation_1_12b`, `equation_1_13` and `equation_1_17`; without them the strict
   inequality fails (`equation_1_12a_needs_capital_share`, `θ1K = 0`).
3. **p. 20, the Rybczynski lines are "straight".** They are straight while the endowment stays in
   the cone of diversification (`rybczynskiLine`, `equation_1_18`); outside it the output path has
   a corner where the line meets the `y1` axis (`rybczynskiLine_axis`). An imprecision only.
4. **p. 23, outside the FPE set at least one country specialises.** Proved at the integrated-world
   product prices (`factorPriceEqualization_revisited`). At other free-trade prices the statement
   needs the demand side (identical homothetic preferences, Chapter 2).
5. **pp. 9–13, factor price insensitivity.** "No factor-intensity reversals" must hold globally, in
   either orientation (`twoSectorNoFIR`), and "both goods produced" is essential:
   `factorPriceInsensitivity_needs_both_goods` is a counterexample without it. Footnote 1's "very
   large country" is made precise as an explicit condition (`footnote_1`), and Problem 1.1 needs
   free disposal of outputs (`problem_1_1`).
6. **p. 28, Lerner diagram, CES isoquants — false as printed.** Printed: if the CES elasticities
   differ across industries and the `1/pᵢ` isoquants intersect at least once, they intersect twice.
   This fails when both elasticities lie on the same side of one: the isoquants of
   `cesIndex (1/2) (1/2)` and `cesIndex (1/3) (1/3)` with `p = (9/8, 1)` meet exactly once, at
   `(L, K) = (1/3, 2/3)` (`lerner_ces_isoquant_example`; counterexample
   `lerner_ces_twice_printed_false`). With `u = 1/L`, `v = 1/K` they are the line `u + v = 9/2` and
   the ellipse `u² + 8v² = 27`, whose second intersection `(5, −1/2)` lies outside the quadrant.
7. **p. 28, Lerner diagram, CES iso-cost curves — false as printed** ("under exactly the same
   conditions"). The unit costs `cesCostFn (1/4) (1/2)` and `cesCostFn (1/2) (3/4)` with
   `p = (49/16, 1)` meet exactly once, at `(w, r) = (1/16, 81/16)` (`lerner_ces_isocost_example`;
   counterexample `lerner_ces_isocost_twice_printed_false`). True version, for `σ1 < 1 < σ2`
   (`lerner_ces_twice`): if the curves cross (some point with `c1 = p1` has `c2 > p2`) they meet
   exactly twice; if they only touch they meet at most once (`lerner_ces_touch_atMostOne`);
   `lerner_ces_twice_corrected` combines the two. The log-cost gap `G(s)`, `s = log(r/w)`, is
   strictly convex (`G′ = θ1K − θ2K` is strictly increasing) and tends to `+∞` at both ends.

## Not formalised and limitations

* The comparative static of Fig. 1.4 (a higher `p` moves production towards good 1) is not stated;
  the tangency (1.3) is (`equation_1_3`).
* `equation_1_4` and `problem_1_4_a/b` assume, as the book does, that the GDP function is
  differentiable; they identify the derivative. `twoSectorPPF_concaveOn` gives concavity of `h`,
  not `∂²h/∂y₁² ≤ 0`.
* The differential (hat) theorems of `StolperSamuelson` and `Rybczynski` take the factor-price or
  output path as differentiable. The versions with suffix `_solved` (module `DifferentiablePaths`)
  prove it from the zero-profit and full-employment conditions: product prices or endowments are
  differentiable at the point, and the response is shown to exist, to be locally unique and to be
  differentiable (`zeroProfit_exists`, `zeroProfit_path_hasDerivAt`, `equation_1_14`). Factor
  intensity gives `|A| ≠ 0`; where it is not assumed, `|A| ≠ 0` is a hypothesis, and for (1.14′) it
  is needed (`rybczynski_solved_needs_det`).
* The optimiser versions `equation_1_4_envelope_one_solved`, `equation_1_4_envelope_two_solved`,
  `equation_1_6_envelope_solved` and `problem_1_3_b_solved` need twice-differentiable technology
  at the point and a second-order condition (`h'' ≠ 0`, or a nonzero bordered Hessian), which the
  book leaves implicit. The last two also assume that the chosen inputs are continuous.
* The corrected two-intersection statement is proved for CES iso-cost curves only, not for CES
  isoquants; the mirror case `σ2 < 1 < σ1` follows by swapping the industries and is not stated
  separately.
* "FIR ⇔ two common tangents ⇔ iso-cost curves intersect twice" is not a formal equivalence for
  general technologies; the CES duality (`cesCost_isLeast`) covers interior bundles only.
* "Outside both cones the country specialises" is shown for the concrete technology of Problem 1.5
  (`fir_optimal_specialised_low`, `fir_optimal_specialised_high`), not as a general theorem.
* Narrative items (Dutch disease, factor prices under specialisation) are not formalised.
