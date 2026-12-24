# Corrections and departures: Feenstra Appendix B

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Appendix B, "Discrete Choice Models", pp. 429–441. Pages are the printed pages. Lean names
are relative to `Feenstra.DiscreteChoice`; names from other projects are qualified. Every book item
is located in the [source map](source-map.md).

## Corrections

1. **(B.15), p. 433: the minus sign is in the wrong place.**
   - Printed: F = exp(Σ_g [Σ_{j∈J_g} −e^{−ε_j/(1−ρ_g)}]^{1−ρ_g}), with the minus inside the inner
     sum.
   - That takes a fractional power of a negative number. It is not (B.4) for the H of (B.14). Under
     Mathlib's `rpow` it equals 1 for one product and ρ = 1/2.
   - True: F = exp(−Σ_g [Σ_{j∈J_g} e^{−ε_j/(1−ρ_g)}]^{1−ρ_g}).
   - Lean: `equation_B_15` (corrected) and `equation_B_15_printed_false` (counterexample at ε = 0:
     printed value 1, true value e^{−1}).
2. **p. 435: "from (B.11) the optimal prices are" (B.20).**
   - The pricing rule comes from the first-order condition (B.12), as in the parallel sentence
     before (B.13).
   - Lean: `equation_B_20`, derived from `equation_B_11_B_12`. No counterexample: this is a
     misprinted equation reference.
3. **(B.10) (and (B.18)–(B.19)), p. 432 / p. 434: the outside-option normalisation drops income y.**
   - With u_0 = 0 and u_j from (B.3), which includes y, ln s_j − ln s_0 = y + β′z_j − αp_j + ξ_j.
   - The printed equation holds when the outside option's utility is y. Equivalently, it holds when
     utilities are measured net of income, which is what footnote 1 suggests.
   - Lean: `equation_B_10` (outside utility y) and `equation_B_10_outside_zero` (literal u_0 = 0:
     the extra y). `equation_B_18` and `equation_B_19` are stated with u_j = β′z_j − αp_j + ξ_j, the
     utility net of y.
4. **Footnote 4, p. 434: wrong index.**
   - Printed: "for i, k ∈ J_g and i ≠ k".
   - It should read j, k, since the correlation is corr(ε_j, ε_k). The square root in (1 − ρ) = √(1
     − corr) is correct.
   - Not formalised (cited result).
5. **Theorem 2, p. 438**: printed "Define the cumulative distribution function F as in (B.3)". (B.3)
   is Berry's linear utility; the GEV CDF is (B.4). This is a reference misprint and has no Lean
   content.
6. **(B.27), p. 439, label**: printed `G(p, z, y) = yΣ[p_j/f(z_j)]^{−α}`. This is G̃ = exp(G) of
   (B.25′), since G = ln y + ln H by (B.25). The exponent −α *is* printed (pdftotext dropped the
   minus). Corrected: `equation_B_27`. Counterexample to the printed label:
   `equation_B_27_printed_false`. Demands are unaffected: `continuousChoice_roy_ratio_exp`.
7. **(B.29), p. 439, label**: the same issue, `G = yΣ_g(…)^{1−ρ_g}` is G̃. Corrected:
   `nestedCesAggregate` (with `equation_B_30` computing demand from it). Counterexample:
   `equation_B_29_printed_false`.
8. **(B.30), p. 440, index range**: the group-share denominator is printed Σ_{g=1}^{G} D_g^{1−ρ_g}.
   It must be Σ_{g=0}^{G}, matching (B.29) and the next paragraph's "third term", which sums from g
   = 0. Corrected: `equation_B_30` / `nestedCesDemand`. Counterexample to the printed formula:
   `equation_B_30_printed_false` (inside product demand 1/2, printed formula 1).
9. **p. 440, subscript**: the second term is printed [p_j/f(z_j)]^{−α/(1−ρ_i)}/D_g, and the text
   says "relate the parameters ρ_0 and ρ_i". Both should be ρ_g (ρ_i is not defined). The corrected
   term is the middle factor of `nestedCesDemand`. No counterexample, since the printed index is
   undefined.
10. **P_g definition, p. 440, exponent**: printed P_g ≡ [Σ_{J_g}(p_j/f_j)^{−α(1−ρ_g)}]^{−(1−ρ_g)/α}
    =
   D_g^{−(1−ρ_g)/α}. The summand exponent must be −α/(1−ρ_g) for the stated equality with D_g of
   (B.30). The rendered image shows no slash. Corrected: `nestedCesPriceIndex`. Counterexample:
   `nestedCesPriceIndex_printed_false` (one product, p/f = 2, α = 1, ρ = 1/2: printed 2^{1/4},
   correct 2).

## Theorem 2: conditional and unconditional forms

Both parts are proved from conditions (i)–(iii) alone in `continuousChoice_theorem2` (module
`GEVChoice`); the choice probability and the expectation are taken under the law of
`mcfadden_gevLaw_existsUnique`. `continuousChoiceTheorem2_a_gev` and
`continuousChoiceTheorem2_b_gev` discharge the hypotheses `hP` and `hEmax` described below for the
conditional forms.

* **(a)**: the probabilistic step is that the probability of choosing j in (B.22) equals McFadden's
  P_j = ∂ ln H(e^u)/∂u_j at u_k = ln y − ln φ_k. That is the conclusion (B.6) of Theorem 1
  (`mcfadden_choiceProbability`, proved for the logit in `mcfadden_logit`).
  `continuousChoiceTheorem2_a` takes it as the hypothesis `hP` (a `HasDerivAt` statement).
  Everything after it is proved with exact derivatives: P_j = H_j φ_j⁻¹/H by linear homogeneity
  (this uses the degree-0 homogeneity of H_j implicitly, via a change of variables), Roy's c_j, and
  ∂G/∂p_j, ∂G/∂y. Non-vacuity: `equation_B_28_theorem2` discharges every hypothesis for H linear,
  with hP from the logit gradient `continuousChoice_logSumExp_hasDerivAt`. For the logit, the
  probability is the Gumbel choice probability (`logitChoiceProbability`).
* **(b)**: `continuousChoiceTheorem2_b` assumes `hEmax : ∀ u, Emax u = ln H(e^u) + C`, the
  expected-maximum identity for the GEV model with generator H. It concludes Emax(V(p, y)) = G(p, y)
  + C by linear homogeneity. The instance `continuousChoiceTheorem2_b_instance` is H linear with C =
  Euler's constant, with Emax defined by the formula. `continuousChoiceTheorem2_b_gev` makes (b)
  unconditional for every H satisfying (i)–(iii).
* **Roy's identity reuse**: the Kreps/MWG `roys_identity_local` needs a primal utility-maximisation
  problem. The book never specifies one for (B.21): V is postulated, and a φ that is not linear
  needs an implicit outside good. So (B.23) is formalised directly as the Roy ratio with
  `HasDerivAt`, not derived from `roys_identity_local`.

## Not formalised and limitations

* **Theorem 1, form of (iii):** `gevMixedSigns` gives the mixed partials as a family indexed by
  sets of distinct variables, so independence of the order of differentiation is part of the
  condition (for continuous mixed partials it is Clairaut's theorem). All conditions are imposed on
  the positive orthant only. The book's assumption H ≥ 0 is not needed: it follows
  (`gevConditions_nonneg`).
* That (iii) fails for ρ_g outside [0, 1) is not proved. Footnote 4 and Cardell's (B.17) are cited
  results and are not formalised.
* **Reuse of `TIOProductDifferentiation.MonopolisticCompetition.logitDemand`:** dropped, because
  that module is not built in the shared dependency build (`.lake/build` has only DixitStiglitz,
  LinearCity, LinearCityGeneral and LocationChoice oleans), and building it would touch
  `.lake/packages`. A one-line bridge `logitShare (fun k : Fin n => v (A k)) j = logitDemand v n A
  j` (via `Fin.sum_univ_eq_sum_range`) can be added once that module is built.
* **The pricing results are necessary conditions only:** (B.13) and (B.20) are proved at a local
  profit maximum. That such a maximum exists, and the second-order conditions, are not formalised
  (the book does not claim them).
* φ(p_j, z_j) is modelled as `φ j : ℝ → ℝ` (the characteristics z_j are fixed and absorbed into the
  product index). Partial derivatives are one-coordinate `HasDerivAt` along `Function.update`, not
  `HasFDerivAt`.
* Example 4 requires ρ_g < 1 (the book's nested-logit range 0 < ρ ≤ 1 includes ρ = 1, where the
  exponent α/(1−ρ_g) is undefined). Positive prices and qualities are assumed throughout.
* BLP: definitions and elementary facts only. The simulation estimator is not formalisable.


