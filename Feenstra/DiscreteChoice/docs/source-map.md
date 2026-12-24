# Source map: Feenstra Appendix B

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Appendix B, "Discrete Choice Models", pp. 429–441. Pages are the printed pages. Lean names
are relative to `Feenstra.DiscreteChoice`; names from other projects are qualified. Departures from
the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Intro, p. 429 | aggregation narrative (McFadden, ADT, Berry) | not formalised: narrative |
| (B.1), p. 429 | random utility V_j = u_j + ε_j | built into `logitChoiceEvent` (utility `V k + ε k`) |
| (B.2), p. 430 | P_j = Prob[V_j ≥ V_k ∀k] = Prob[ε_j − ε_k ≥ u_k − u_j ∀k] | `logitChoiceEvent`, `equation_B_2`, `gevChoiceEvent`, `gevStrictChoiceEvent` (any finite set of alternatives) |
| (B.3), p. 430 | Berry utility u_j = y + β′z_j − αp_j + ξ_j | `gevBerryUtility` |
| fn 1, p. 430 | deflating by a numeraire price makes utility homogeneous of degree 0 | not formalised: a remark about the specification |
| Thm 1 (i), p. 430 | H homogeneous of degree 1 | `gevHomogeneous`; instances `gevLogitH_homogeneous`, `nestedLogitH_homogeneous` |
| Thm 1 (ii), p. 430 | H → ∞ in each argument | `gevUnbounded`; `gevLogitH_unbounded`, `nestedLogitH_unbounded` |
| Thm 1 (iii), p. 430 | mixed partials of order k alternate in sign | `gevMixedSigns` (all orders, distinct variables), `gevConditions` ((i)–(iii) together); k = 1: `gevFirstOrderSign`, `gevMixedSigns_firstOrderSign`; instances `gevLogitH_conditions`, `nestedLogitH_mixedSigns`, `nestedLogitH_conditions`; consequences `gevConditions_nonneg`, `gevConditions_pos`, `gevConditions_monotone`, `gevConditions_continuousOn` |
| (B.4), p. 431 | GEV CDF F = exp[−H(e^{−ε})] is the CDF of a law | `gevCDF`, `gevLaw`; `gevLaw_exists_density` (existence, continuous density), `gevLaw_unique`, `mcfadden_gevLaw_existsUnique`, `gevLaw_absolutelyContinuous`; partial ∂_jF: `gevDensityJ`, `gevCDF_hasDerivAt_coord`; logit: `equation_B_8`, `gevLogit_law_iff` |
| (B.5), p. 431 | G = ln H(e^{u}) is expected utility up to a constant | `gevG`; general H: `gevMax_law` (the maximum is Gumbel with location G(u)), `gevMax_integrable`, `gev_expectedMaximum` (the constant is γ); logit: `expectedMaximum_logit`, `mcfadden_expectedUtility_logit` |
| (B.6), p. 431 | P_j = ∂G/∂u_j | general H: `gev_choiceProbability_hasDerivAt`, `gev_choiceProbability` (P_j = e^{u_j}H_j/H), `gev_choiceProbability_eq_diagonal_integral` (discharges `hP`), `gevChoice_ties_null`, `gevChoice_ae_existsUnique`, `gev_choiceProbability_sum_one`; **`mcfadden_theorem1`** (whole theorem); earlier forms: `gevG_hasDerivAt`, `gevPartial_homogeneous_zero`, `gev_diagonal_integral`, `mcfadden_choiceProbability`, `mcfadden_logit_instance`, `mcfadden_logit`, `nestedLogit_mcfadden`, `mcfadden_choiceProbabilities_sum_one` |
| (B.5′), p. 431 | G̃ = y + ln H(e^{β′z−αp+ξ}) | `equation_B_5_prime`, `gevGTilde`, `gevG_add_const` |
| Roy reading, p. 431 | ∂G̃/∂y = 1, P_j = −(∂G̃/∂p_j)/(∂G̃/∂y) when α = 1 | `gev_roy_identity` (gives ∂G̃/∂p_j = −α∂G/∂u_j for any α) |
| (B.7), p. 431 | logit generator H = Σ x_j | `gevLogitH` (+ the three condition instances) |
| (B.8), p. 432 | F = ∏ exp(−e^{−ε_j}): iid extreme value | Gumbel law built: `gumbelCDF`, `gumbelPDF`, `gumbelCDF_hasDerivAt`, `gumbelPDF_integral`, `gumbelMeasure`, `gumbelMeasure_isProbabilityMeasure`, `gumbelMeasure_Iic`, `gumbelMeasure_cdf`; `equation_B_8` (the product law `Measure.pi` has this CDF), `equation_B_7_B_8` |
| fn 2, p. 432 | reference for the extreme value distribution | not formalised: citation |
| (B.9), p. 432 | logit probabilities e^{u_j}/Σe^{u_k} | the logit theorem from iid Gumbels: `logitChoice_lintegral`, `logitChoice_integral_formula` (P_j = ∫ f(ε)∏_{k≠j}F(V_j−V_k+ε)dε), `logitChoiceProbability`, `logitChoiceProbability_real`; the gradient form: `equation_B_9`, `equation_B_9_berry`, `logitShare_eq_gumbel`, `logitShare_pos`, `logitShare_sum_one`; `equation_B_9_gev` (from the general Theorem 1) |
| (B.10), p. 432 | ln s_j − ln s_0 = β′z_j − αp_j + ξ_j | `equation_B_10` (outside utility = y), `equation_B_10_outside_zero` (u_0 = 0 literally); see correction 3 |
| (B.11)–(B.12), p. 432 | π = (p−g)s; FOC p = g − s/(∂s/∂p) = g − (∂ ln s/∂p)⁻¹ | `equation_B_11_B_12` (at a local maximum) |
| p. 432 | logit ∂ ln s_j/∂p_j = −α(1−s_j) | `logit_logShare_price_hasDerivAt`, `logit_logShare_hasDerivAt` |
| (B.13), p. 432 | p_j = γ′z_j + 1/[α(1−s_j)] + ω_j | `equation_B_13` (needs a second alternative so s_j < 1: `logitShare_lt_one`) |
| p. 433, fn 3 | IV estimation of (B.10), (B.13) | not formalised: econometric practice |
| IIA, p. 433 | s_j/s_k independent of any third product; equal cross effects | `logit_iia`, `logit_iia_independent`, `logit_crossElasticity_equal` |
| (B.14), p. 433 | nested-logit generator | `nestedLogitH`, `nestedLogitInner`, `nestedLogitH_exp`, `nestedLogitHj`, `nestedLogitH_hasDerivAt` |
| p. 433 | 0 ≤ ρ_g < 1 needed for (iii) | `nestedLogitMixed`, `nestedLogitCoef_sign`, `nestedLogitH_mixedSigns`, `nestedLogitH_conditions` (sufficiency; that (iii) fails for other ρ_g is not formalised) |
| (B.15), p. 433 | the nested CDF | `equation_B_15` (corrected), `equation_B_15_law` (exactly one law has this CDF), `nestedLogit_law_ne_gumbel` (not the iid Gumbel law), `nestedLogitPrintedCDF`, `equation_B_15_printed_false`; see correction 1 |
| fn 4, p. 434 | (1−ρ_g) = √(1 − corr) (Johnson–Kotz) | not formalised: cited result, needs the joint law; see correction 4 |
| (B.16), p. 434 | nested probabilities with inclusive values D_g | `nestedLogitD`, `nestedLogitCondShare`, `nestedLogitGroupShare`, `nestedLogitShare`, `equation_B_16` (= ∂G/∂u_j via Theorem 1), `nestedLogitShare_sum_one`, `nestedLogitShare_rho_zero` (ρ = 0 gives the logit); `equation_B_16_probability` (the share is the choice probability under the law (B.15)), `nestedLogit_expectedMaximum` |
| (B.17), p. 434 | Cardell's ζ decomposition | not formalised: cited existence result (positive stable laws) |
| p. 434 | s_j = s_{j\|g}s̄_g; D_0 = 1, s_0 = [ΣD_g^{1−ρ_g}]⁻¹ | `nestedLogitShare` (definition), `nestedLogitD_outside`, `nestedLogitShare_outside`, `nestedLogit_log_condShare`, `nestedLogit_log_share` |
| (B.18), p. 434 | ln s_j − ln s_0 = (β′z−αp+ξ)/(1−ρ_g) − ρ_g ln D_g | `equation_B_18` |
| p. 435 | s̄_g/s_0 = D_g^{1−ρ_g}, ln s̄_g − ln s_0 = (1−ρ_g) ln D_g | `nestedLogit_groupShare_ratio` |
| (B.19), p. 435 | ln s_j − ln s_0 = β′z − αp + ρ_g ln s_{j\|g} + ξ | `equation_B_19` |
| fn 5, p. 435 | instruments | not formalised: econometric practice |
| p. 435 | ∂ ln s_j/∂p_j = −α/(1−ρ)[1 − ρs_{j\|g} − (1−ρ)s_j] | `nestedLogit_logShare_hasDerivAt`, `nestedLogit_logShare_price_hasDerivAt` |
| (B.20), p. 435 | nested-logit pricing rule | `equation_B_20`, `nestedLogit_bracket_pos`; see correction 2 |
| (B.3′), p. 435 | utility with individual coefficients u_j^h = β^h z_j − αp_j + ξ_j | `blpUtility` |
| (B.1′), p. 436 | with β^h = β̄ + η^h: V = β̄z − αp + ξ + (η^h z + ε) | `blpMeanUtility`, `blpRandomUtility`, `equation_B_1_prime`, `blpRandomUtility_eta_zero` |
| p. 436, simulated choice probabilities | P_j = the share of draws in which j has the highest utility | `blpSimulatedShare`, `blpSimulatedShare_nonneg`, `blpSimulatedShare_le_one`. Estimation (matching shares and pricing equations) not formalised: computation |
| p. 436, "theorem 1 cannot be used, no closed form" | | not formalised: a remark about the class of distributions, not a claim with content we could state |
| p. 437, ideal-variety approach (Bresnahan; Feenstra–Levinsohn; ADPT equivalence) | | not formalised: narrative / cited |
| (B.21), p. 437 | V_j = ln y − ln φ(p_j, z_j) + ε_j | `continuousChoiceUtility` (φ_j a function of p_j, z_j fixed) |
| (B.22), p. 437 | P_j = Prob[V_j ≥ V_k ∀k] | `gevChoiceEvent (continuousChoiceUtility φ p y) j` under `gevLaw H μ` |
| (B.23), p. 437 | Roy's identity: c_j = −(∂V/∂p_j)/(∂V/∂y) = y ∂ln φ/∂p_j | `equation_B_23`; derivatives `continuousChoiceUtility_hasDerivAt_price`, `continuousChoiceUtility_hasDerivAt_income` |
| (B.24), p. 437 | X_j = c_j P_j | `continuousChoiceExpectedDemand` |
| (B.25), p. 438 | G = ln y + ln H(φ_1⁻¹, …, φ_N⁻¹) | `continuousChoiceAggregate`; `continuousChoiceHomogeneous` (Theorem 1 (i)); `continuousChoiceHomogeneous_sum` |
| **Theorem 2 (a)**, p. 438 | expected demand (B.24) = −(∂G/∂p_j)/(∂G/∂y) | `continuousChoiceTheorem2_a_gev`, **`continuousChoice_theorem2`** (from (i)–(iii) alone); conditional form `continuousChoiceTheorem2_a`; pieces `continuousChoice_choiceProb_eq`, `continuousChoiceAggregate_hasDerivAt_price`, `continuousChoiceAggregate_hasDerivAt_income`, `continuousChoice_update_inv`; instance `equation_B_28_theorem2` |
| **Theorem 2 (b)**, p. 438 | G = E max_j V_j up to a constant | `continuousChoiceTheorem2_b_gev`, **`continuousChoice_theorem2`** (constant γ); conditional form `continuousChoiceTheorem2_b`; `continuousChoice_H_exp_utility`, `continuousChoice_log_H_exp_utility`; instance `continuousChoiceTheorem2_b_instance` |
| (B.25′), p. 438 | G̃ = exp G = yH(φ⁻¹) | `continuousChoiceAggregateExp`, `equation_B_25_prime` |
| p. 438, "monotonic transformation G̃" | Roy's ratio is the same for G and G̃ | `continuousChoice_roy_ratio_exp` |
| (B.26), p. 438 | V_j = ln y − α ln(p_j/f_j) + ε_j is (B.21) with φ = (p/f)^α | `cesChoicePhi`, `equation_B_26`, `cesChoicePhi_inv` |
| (B.27), p. 439 | G̃ = yΣ(p_j/f_j)^{−α} (label corrected) | `cesChoiceAggregate`, `equation_B_27`; `equation_B_27_printed_false` |
| (B.28), p. 439 | X_j = y α p_j^{−α−1}f_j^{α}/Σ(p_k/f_k)^{−α} | `cesChoiceDemand`, `equation_B_28` (Roy on G̃, exact derivatives `cesChoiceAggregate_hasDerivAt_price/_income`, `cesChoice_term_hasDerivAt`); `equation_B_28_theorem2` (the same demand as c_j P_j via Theorem 2 (a), with logit P_j) |
| p. 439, σ = 1 + α | elasticity of substitution 1 + α | `cesChoice_relativeDemand`, `cesChoice_elasticity`, `cesChoice_logRatio_hasDerivAt`; via Obstfeld–Rogoff: `cesChoice_twoGood_obstfeldRogoff`, `cesChoice_twoGood_elasticity` (uses `ObstfeldRogoff.RealExchangeRate.CESIndex.cesDemand_elasticity`, θ = 1 + α) |
| p. 439, ADPT (1989, 1992) | CES arises from discrete choice with iid EV errors | this is the content of `equation_B_28_theorem2` (given the logit probabilities) |
| Example 4 set-up, p. 439 | groups J_g, outside option J_0, H as in (B.14) | groups `grp : ι → κ`; `nestedCesInclusive` (D_g) |
| (B.29), p. 439 | G̃ = yΣ_{g=0}^{G} D_g^{1−ρ_g} (label corrected) | `nestedCesAggregate`; `equation_B_29_printed_false` |
| (B.30), p. 440 | X_j = (αy/p_j)·(x_j/D_g)·(D_g^{1−ρ_g}/Σ_{g=0} D^{1−ρ}) | `nestedCesDemand`, `equation_B_30` (Roy on G̃, exact derivatives `nestedCesAggregate_hasDerivAt_price/_income`, `nestedCesInclusive_hasDerivAt`, `nestedCesInclusive_update_of_ne`); `equation_B_30_printed_false`; positivity lemmas `nestedCesInclusive_pos`, `nestedCes_sum_pos`; `equation_B_30_gev` (the demand is c_j P_j under the nested logit law) |
| (B.31), p. 440 | X_i/X_j = (f_i/f_j)^{α/(1−ρ_g)}(p_i/p_j)^{−[α/(1−ρ_g)]−1} | `equation_B_31` |
| p. 440, within-group elasticity | 1 + α/(1−ρ_g) > 1 | `equation_B_31_elasticity` |
| (B.32), p. 440 | Σ_{J_g} p_i X_i / Σ_{J_h} p_j X_j = D_g^{1−ρ_g}/D_h^{1−ρ_h} | `equation_B_32_expenditure`, `equation_B_32` |
| P_g, p. 440 | P_g = D_g^{−(1−ρ_g)/α} (exponent corrected) | `nestedCesPriceIndex`, `nestedCesPriceIndex_rpow` (P_g^{−α} = D_g^{1−ρ_g}); `nestedCesPriceIndex_printed_false` |
| (B.33), p. 441 | real-expenditure ratio = (P_g/P_h)^{−α−1} | `equation_B_33`, `nestedCes_realExpenditure_ratio` |
| p. 441, between-group elasticity | 1 + α > 1 | `equation_B_33_elasticity` |
| p. 441, Feenstra–Hanson–Lin (2002) | | not formalised: empirical application |
| fn 7, fn 8, fn 9 (p. 438) | Dubin–McFadden; proof in Feenstra 1995; numeraire normalisation | not formalised: citations / remark (fn 9's homogeneity of degree zero is a one-line remark) |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|


