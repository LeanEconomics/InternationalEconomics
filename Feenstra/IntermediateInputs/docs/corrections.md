# Corrections and departures: Feenstra Chapter 4

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 4, "Trade in Intermediate Inputs and Wages", pp. 99–136. Pages are the printed pages.
Lean names are relative to `Feenstra.IntermediateInputs`; names from other projects are qualified.
Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 111 / p. 113, single crossing: missing hypothesis.** The book orders the activities so that
   `a_H/a_L` is *nondecreasing* and says the cost loci CC and C*C* "can intersect at most once". The
   ratio `c/c*` depends on z only through `k = a_H/a_L`, and it is strictly decreasing in k under
   (4.11). So at most one crossing needs k *strictly* increasing.
   - True statement: `fh_relCost_strictAntiOn`, `fh_singleCrossing`.
   - Counterexample: `fh_singleCrossing_printed_false` (k constant, (4.11) holds, every z is a
     crossing).
2. **p. 113, misprints in the displayed inequalities.** The rendered page was checked.
   - (a) The first inequality is printed `c(w, r, q, z′)`, with the arguments in the wrong order. It
     should be `c(w, q, r, z′)`.
   - (b) The foreign cost is written with the home function `c(w*, q*, r*, z′)`. It should be
     `c*(w*, q*, r*, z′)`, which has constant B* (from A*), as in the line above it.
   - (c) The first inequality ends "for z′ < z*". The sentence before it considers an activity z′ >
     z*, and Figure 4.5 has Home producing (z*, 1]. So it must read "c(w,q,r,z′) < c*(w*,q*,r*,z′)
     for z′ > z*". As printed, both inequalities carry "z′ < z*" and contradict each other.
   - True statement: `fh_specialisation`.
3. **p. 130, misprint.** "Δln p_m + ETFP_m" should have subscript n, as in (4.28)–(4.29). This is
   notation only; Lean: `equation_4_30_additivity` uses the index n.
4. **p. 99, (4.1) read factor by factor (loose interpretation, not false).** (4.1) is an
   inner-product inequality. It does not imply that a rise in the import content of factor k goes
   with a fall in w_k. The text hedges ("will tend to be").
   - Example: `equation_4_1_not_factorwise`. A concave quadratic Φ satisfies every hypothesis of
     `equation_4_1`, yet the import content of factor 1 rises and its price rises too.
   - In the Cobb–Douglas case (`equation_4_1_cobbDouglas`) the factor-by-factor reading does hold,
     because wₖ = βₖ/Cₖ is separable.
5. **p. 116, final-equilibrium claim (asserted, partly proved).** The book says the relative wage of
   skilled labour rises in both countries in the final equilibrium. It cites Feenstra and Hanson
   (1996) and gives no argument.
   - What market clearing gives, with endowments fixed (`fhCapitalFlow_relWages_move_together`): q/w
     rises at Home ⇔ the cutoff rises ⇔ q*/w* rises abroad. So relative wages always move together,
     in the direction of the cutoff.
   - Not proved: that the cutoff rises in the final equilibrium (it needs the full fixed-point
     system).
6. **Problem 4.2(b), p. 132.** The sign of the nontraded price change p̂_N is not determined by
   skill intensity alone. What is determined:
   - ŵ < p̂_N < q̂, and the more skill-intensive good has the larger change (`problem_4_2_b`).
   - q̂ can be negative, and then even a strongly skill-intensive nontradable falls in price
     (`problem_4_2_a_skilled_wage_ambiguous`, `problem_4_2_b_examples`).
   - The book's p. 132 Sachs–Shatz statement is about "an example". Such an example exists
     (`problem_4_2_b_examples`, first two conjuncts), so the book is not wrong.
7. **Minor (no Lean counterexample needed).** In (4.7) the book's hypothesis "activity 1
   unskilled-labour intensive" is used as θ₁L > θ₂L. Equal capital shares are essential
   (`equation_4_7_needs_equal_capital_shares`).

## Not formalised and limitations

- **(4.10) → spending shares.** That the continuum Cobb–Douglas gives spending α(z)E on input z is
  not proved; it is the demand form assumed in `equation_4_12`. It needs cost minimisation over a
  function space.
- **p. 116, final equilibrium.** Existence of the world equilibrium, and the sign of the cutoff
  change in it, are not proved (see Correction 5).
- **p. 117, real wages (FH 1996).** Not formalised: asserted in the book, and it needs the full
  equilibrium.
- **Problem 4.1(a).** Only the "concave aggregate ⇒ real wage nonincreasing" core is formalised. Two
  things are not: that the autarky economy with a representative homothetic consumer has such an
  aggregate with the real wage equal to U′(L) (an envelope argument), and the verbal tracing and
  graph.
- **(4.2)–(4.3).** Not turned into a concrete attainable set; the revenue-function results take an
  abstract attainable set `T(V)`. Concavity in endowments assumes the convex-technology property
  (`hconv`) and does not derive it from concave fᵢ.
- **No proved instances** for:
  - the market-clearing equalities in `fhCapitalFlow_relWages_move_together`. Integrals of α
    k/(1+ρk) have no simple closed form; the theorem is an iff with equality hypotheses;
  - the convexity hypothesis of `equation_4_4_concave_endowments`.
  All other hypothesis sets have instances or are concrete continuity/positivity conditions with an
  instance (`fhRelDemand_hyps_instance`, `zeroProfit_hyps_instance`, `equation_4_4_instance`,
  `equation_4_6_instance`, `equation_4_1_instance`).


