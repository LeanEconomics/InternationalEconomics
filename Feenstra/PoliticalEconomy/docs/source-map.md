# Source map: Feenstra Chapter 9

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 9, "Political Economy of Trade Policy", pp. 300–337. Pages are the printed pages.
Lean names are relative to `Feenstra.PoliticalEconomy`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| p. 300, GATT name | "General Agreement on Trade and Tariffs" | not formalised: misprint in prose (see Correction 1) |
| p. 301, median voter principle | single-peaked preferences ⇒ the median voter's ideal policy wins majority vote | `medianVoter_isPeak`, `medianVoter_condorcet` (MWG `proposition_21_D_1`), `medianVoter_isMedianAgent_monotone`, `medianVoter_isMedianAgent_antitone` |
| (9.1), p. 302 | V(p,I) = I − p d(p) + U(d(p)); Roy: ∂V/∂p = −d | `medianVoterIndirectUtility`, `medianVoter_roy`, `equation_9_1` |
| (9.2), p. 302 | Iʰ = w + rKʰ + T/L = (1/L)(wL + ρʰ rK + T) | `medianVoterRho`, `equation_9_2` |
| (9.2′), p. 302 | Iʰ = (1/L)[(ρʰ−1) rK + y₀ + p y + T] given GDP = wL + rK | `equation_9_2_prime` |
| (9.3), p. 302 | dVʰ/dt = (ρʰ−1) r′ K/L + t m′/L | `medianVoterImports`, `medianVoterUtilityOfTariff`, `equation_9_3`; solved: `equation_9_3_solved`, `equation_9_3_solved_capital` (from `MedianVoterProduction`, `MedianVoterDemand`; `r′`, `m′ < 0` and `G′ = y` derived) |
| (9.4), p. 303 | tᵐ = (1−ρᵐ) r′ K/m′ | `equation_9_4`; solved: `medianVoter_optimalTariff_pos_solved`, `medianVoter_optimalTariff_neg_solved`, instance `medianVoter_optimalTariff_example` |
| p. 303, signs of (9.4) | ρᵐ<1, m′<0: tᵐ>0 ⇔ r′<0; r′<0 iff the import is labour intensive (Stolper–Samuelson) | `equation_9_4_sign`, `medianVoter_rental_falls_of_laborIntensive_import`, `medianVoter_rental_rises_of_capitalIntensive_import`, `medianVoter_tariff_pos_of_laborIntensive_import`, `medianVoter_tariff_neg_of_capitalIntensive_import` (via Ch 1 `equation_1_9_prime_prices`, `jonesThetaL_lt`); solved: `medianVoter_rental_falls_of_laborIntensive_import_solved`, `medianVoter_rental_rises_of_capitalIntensive_import_solved`, `medianVoter_tariff_pos_of_laborIntensive_import_solved`, `medianVoter_tariff_neg_of_capitalIntensive_import_solved` |
| p. 303, majority vote over (9.4) | in the model with constant r′, m′<0: single-peaked utilities, and (9.4) at the median ρ is the Condorcet winner | `medianVoterQuadraticUtility`, `medianVoterQuadraticUtility_hasDerivAt`, `medianVoterQuadraticUtility_peak`, `medianVoter_tariff_condorcet` |
| (9.5), p. 303 | dtᵐ/d(1−ρᵐ) = (r′K/L)/(d²Vᵐ/dt²); its signs | `medianVoter_secondDerivative`, `equation_9_5` (solution path is a hypothesis, i.e. the IFT), `equation_9_5_sign`, `equation_9_5_instance`; solved: `equation_9_5_solved`, `equation_9_5_exists`, `equation_9_5_exists_instance` (path proved to exist and be differentiable) |
| (9.6), p. 303 | Dutt–Mitra regression | not formalised: empirical specification |
| (9.6′), p. 304 | ∂TR/∂INEQ = α₁ + α₂ k changes sign at k = −α₁/α₂ > 0 | `equation_9_6_prime` |
| p. 304, Dutt–Mitra estimates, Fernandez–Rodrik | empirical / narrative | not formalised: empirical, narrative |
| (9.7), (9.7′), p. 305 | V = I + S(p), ∂S/∂pⱼ = −dⱼ | `ProtectionForSaleEconomy`, `protectionForSaleSurplus`, `equation_9_7_prime` |
| (9.8), p. 305 | πᵢ(pᵢ) = max (pᵢ fᵢ − Lᵢ); Hotelling πᵢ′ = yᵢ | `equation_9_8` (envelope), `equation_9_8_max` (the first-order condition gives the max when f is concave) |
| p. 306, imports and revenue | mᵢ = dᵢL − yᵢ, T = Σ(pᵢ−pᵢ*)mᵢ, ∂T/∂pⱼ | `protectionForSaleImports`, `protectionForSaleRevenue`, `protectionForSale_revenue_hasDerivAt` |
| (9.9a), (9.9b), p. 306 | welfare of owners and of workers | `protectionForSaleOwners`, `protectionForSaleWorkers` |
| (9.10), p. 306 | W = Σπᵢ + L(1+S) + T | `protectionForSaleWelfare`, `equation_9_10` |
| (9.11), p. 306 | G = Σ_{J_o} Rⱼ + αW | `grossmanHelpmanObjective` |
| (9.12), p. 307 | truthful schedules Rⱼ = max{0, Wⱼ − Bⱼ}; Bernheim–Whinston: a truthful equilibrium exists | `grossmanHelpmanTruthful`, `grossmanHelpmanGovBest`, `grossmanHelpmanEquilibrium`, `bernheimWhinstonTruthfulEquilibrium`; proved for any finite set of lobbies: `bernheimWhinston_equilibrium_iff` (exact condition), `bernheimWhinston_compact`, `bernheimWhinston_compactOn`, `bernheimWhinston_finite`; one lobby with explicit B: `bernheimWhinston_singleLobby`; instances `bernheimWhinston_instance`, `bernheimWhinston_twoLobby_instance`, `grossmanHelpman_instance`, `grossmanHelpmanTwoLobby_instance` (Correction 16) |
| p. 307 | "the lobbies can do no better" than a truthful schedule, given the others' schedules | `bernheimWhinston_truthful_bestResponse` |
| p. 307, which policies and constants Bⱼ | the equilibrium policies are the maximisers of αW + Σ_{J_o} Wⱼ; the B's are the Pareto frontier of Σ_S Bⱼ ≤ V(J_o) − V(J_o∖S) | `bernheimWhinstonSurplus`, `bernheimWhinstonValue`, `bernheimWhinstonFeasible`, `bernheimWhinstonTight`, `bernheimWhinston_truthful_iff`, `bernheimWhinston_tight_iff_maximal`, `bernheimWhinston_policy_iff`, `bernheimWhinston_exists_of_max`; two opposed lobbies: `bernheimWhinston_twoLobby_iff` |
| fn 3, p. 307 | net welfare Wⱼ − Rⱼ = min{Wⱼ, Bⱼ} | `grossmanHelpman_footnote_3`, `grossmanHelpmanTruthful_nonneg` |
| (9.11′), p. 307 | substituting (9.12): G = Σ_{J_o}[(1+α)Wⱼ − Bⱼ] + Σ_{∉J_o} αWⱼ | `grossmanHelpmanObjectivePrime`, `grossmanHelpman_objective_truthful_eq`, `grossmanHelpman_objective_truthful_ge`, `equation_9_11_prime`, `grossmanHelpman_objectivePrime_eq`, `grossmanHelpman_objective_closedForm`; the equilibrium maximises it: `grossmanHelpman_truthful_maximizes`; as the joint surplus: `protectionForSale_surplus_eq` |
| (9.13a), p. 307 | ∂Wⱼ/∂pⱼ for organised j | `protectionForSale_owners_hasDerivAt`, `equation_9_13a` |
| (9.13b), p. 307 | ∂Wᵢ/∂pⱼ, i ≠ j | `equation_9_13b` (see Correction 7) |
| (9.13c), p. 308 | ∂W₀/∂pⱼ | `equation_9_13c` |
| (9.14), p. 308 | ∂G/∂pⱼ, organised and unorganised j | `grossmanHelpman_objectivePrime_hasDerivAt`, `grossmanHelpmanLambda`, `equation_9_14`, `equation_9_14_unorganized` |
| (9.14′), p. 308 | dG/dpⱼ = yⱼ(δⱼ − λ_o) + (α+λ_o) tⱼ mⱼ′ | `grossmanHelpmanDelta`, `equation_9_14_prime` |
| (9.15), p. 308 | tⱼ/pⱼ = −((δⱼ−λ_o)/(α+λ_o))(yⱼ/mⱼ)(mⱼ′pⱼ/mⱼ)⁻¹ | `equation_9_15`, `grossmanHelpman_tariff_eq`; in any truthful equilibrium: `grossmanHelpman_equation_9_15`; with existence proved: over all prices `protectionForSale_equilibrium_iff`, `grossmanHelpman_equation_9_15_of_max`; over a box of prices `protectionForSale_box_exists`, `grossmanHelpman_box_foc`, `grossmanHelpman_box_equation_9_15`, `grossmanHelpman_equation_9_15_exists`; two lobbies in conflict `grossmanHelpmanTwoLobbyEconomy`, `grossmanHelpmanTwoLobby_conflict`, `grossmanHelpmanTwoLobby_policy_iff`, `grossmanHelpmanTwoLobby_instance`, `grossmanHelpmanTwoLobby_box_instance`; worked instance `grossmanHelpmanExampleEconomy`, `grossmanHelpmanExample_welfare`, `grossmanHelpmanExample_owners`, `grossmanHelpman_instance` (t/p = 1/6) |
| pp. 308–309, signs | 0<λ_o<1: organised t>0, unorganised t<0 | `grossmanHelpman_tariff_sign` |
| p. 309, λ_o ∈ {0,1} | free trade | corrected `grossmanHelpman_freeTrade`; printed false `grossmanHelpman_freeTrade_printed_false` (Correction 4) |
| p. 309, y/m comparative statics | effect of y/m has the sign of δⱼ − λ_o | covered by the form of `equation_9_15` and `equation_9_16`, no separate theorem |
| (9.16), p. 309 | Goldberg–Maggi: e·t/p = β₁(y/m) + β₂δ(y/m), β₁ = −λ_o/(α+λ_o), β₂ = 1/(α+λ_o) | `equation_9_16`, `grossmanHelpman_beta_inversion`, `grossmanHelpman_beta_signs` (β₁<0<β₂, β₁+β₂ = (1−λ_o)/(α+λ_o) > 0) |
| p. 310, estimates | GM: α ≈ 93, λ_o ≈ 0.88; GB: α ≈ 3,175, λ_o ≈ 0.98 | `goldbergMaggi_recovery` (93 < α < 94, 0.87 < λ_o < 0.88), `gawandeBandyopadhyay_recovery` (3173 < α < 3174, 0.98 < λ_o < 0.99; Correction 5); standard errors and alternative estimates: not formalised (empirical) |
| p. 311, λ_o = λ_k n_o | under symmetry | `lobby_lambda_symmetric`, `lobby_ownerShare_symmetric` |
| (9.17), p. 311 | (9.15) with λ_o = λ_k n_o | `equation_9_17` (Corrections 2, 3) |
| (9.18), p. 311 | d(t/p)/d(λ_k n_o) = (α+δ)/(α+λ_k n_o)² · (y/m)(m′p/m)⁻¹ < 0 | `equation_9_18`, `lobby_elasticityTerm_neg`, `equation_9_18_neg` |
| p. 312, reinforcement via y/m | prose | not formalised: the book gives no derivation |
| (9.19), (9.20), p. 312 | ΔW = W_o − W_u = π(p_o) − π(p_u) > 0; NB = ΔW − R_o | `lobbyGrossBenefit`, `lobbyNetBenefit`, `lobbyGrossBenefit_pos`; ΔW′ < 0 is Problem 9.3 |
| p. 313, NB′ < 0 | from Mitra (1999) | stated without proof in the book, so a hypothesis (`StrictAnti NB`) in the next row |
| pp. 313–315, Figs 9.1–9.2 | NB(n_oλ_k) = C(n_o): C′>0 ⇒ when λ_k falls n_o rises but n_oλ_k falls; C′=0 ⇒ n_oλ_k unchanged | `lobby_mitra_increasingCost`, `lobby_mitra_constantCost`, `lobby_mitra_increasingCost_instance`, `lobby_mitra_constantCost_instance` (global, non-differential form) |
| (9.21), p. 315 | market clearing `m(p^w τ) = x*(p^w/τ*)` determines `p^w(τ, τ*)` | `twoCountryExcessDemand`, `twoCountry_excessDemand_strictAntiOn`, `equation_9_21_unique`, `equation_9_21_exists` (IVT); solved: `TwoCountryMarket`, `twoCountryClears`, `twoCountryClears_unique`, `twoCountryPrice_exists`, `twoCountryPrice_hasFDerivAt`, `twoCountryPrice_hasDerivAt_curve` |
| (9.22), p. 315 | `dp^w/dτ < 0 < dp/dτ`, `dp^w/dτ* > 0 > dp*/dτ*` | `equation_9_22_tau`, `equation_9_22_tauStar` (exact formulas + signs); instances `twoCountry_example_tau`, `twoCountry_example_tauStar` (differentiability of `p^w` is a hypothesis; the IFT step is not done); solved: `equation_9_22_tau_solved`, `equation_9_22_tauStar_solved`, `twoCountryPriceDeriv_signs` (here differentiability of `p^w` is proved) |
| p. 316 | ad valorem revenue `T = (τ − 1)p^w[d − y]` | `twoCountryTariffRevenue`, `equation_9_23_revenue` |
| (9.23), p. 316 | `G(p^w, τ) = V[p^w τ, I^m(p^w, τ)]` | `twoCountryObjective` (def) |
| fn 10, p. 316 | `G(p, p*)` rewritten as `G(τp*, p*)` | not formalised: change of variables only |
| (9.24a,b), p. 316 | politically optimal tariffs: `G_τ = 0`, `G*_τ* = 0`; (9.4)/(9.15) satisfy it | `bagwellStaiger_politicalOptimum_isMax` (FOC + concavity in own tariff ⇒ global max); that (9.4)/(9.15) are these FOCs belongs to the pp. 300–315 agent |
| (9.25a,b), pp. 316–317 | Nash FOCs `G_p ∂p^w/∂τ + G_τ = 0`, foreign analogue | `equation_9_25a`, `equation_9_25b` (chain rule), `twoCountry_partial_fst`, `twoCountry_partial_snd`, `twoCountry_linear_apply`; solved: `equation_9_25a_solved`, `equation_9_25b_solved`, `bagwellStaigerNash`, `bagwellStaigerNash_foc` |
| (9.26a,b), p. 317 | reduced forms `G̃`, `G̃*` and their partials | `bagwellStaiger_reducedForm_fderiv`, `bagwellStaiger_reducedForm_fderiv_foreign`, `equation_9_26_cross`; solved: `bagwellStaiger_reducedForm_fderiv_solved`, `bagwellStaiger_reducedForm_fderiv_foreign_solved`, `equation_9_26_cross_solved` |
| p. 317, Fig 9.3 | iso-curves at N: slopes ∞ and 0; mutual-gain region below-left of N | `bagwellStaiger_a_belowLeft`; solved: `bagwellStaiger_a_belowLeft_solved` |
| Theorem (a) (Bagwell–Staiger; Grossman–Helpman), p. 317 | Nash equilibrium not efficient | `bagwellStaiger_a`, `bagwellStaiger_a_not_efficient`, `bagwellStaiger_a_book`, `bagwellStaiger_nash_not_tangent`; defs `bagwellStaigerDominates`, `bagwellStaigerEfficient`; helper `bagwellStaiger_ray_deriv`; solved: `bagwellStaiger_a_book_solved`, `bagwellStaiger_a_exists`, instance `bagwellStaiger_tariffWar_example` |
| p. 318 | GH (1995a): large-country tariff = (9.15) + inverse export-supply elasticity | not formalised: cited from GH 1995a, not derived in the book (the inverse-elasticity term is Ch 7's `equation_7_11`) |
| p. 318 | terms-of-trade terms in (9.25) "G̃_τ and G̃*_τ*" | `bagwellStaiger_termsOfTrade_printed_false` (correction 9) |
| (9.27), p. 318 | tangency condition; holds at `G_τ = G*_τ* = 0` | `equation_9_27`, `equation_9_27_politicalOptimum` |
| Theorem (b), pp. 317–318 | political optimum efficient | `bagwellStaiger_b`, `bagwellStaiger_b_of_concave`, `bagwellStaiger_b_example`; `bagwellStaiger_b_foc_printed_false` (correction 10) |
| p. 319 and fn 11 | N worse for both than A (assuming symmetry) | not formalised: the book says it is not shown; fn 11's asymmetric case is assumed away |
| (9.28), p. 319 | reciprocity `p^{w0}Δm = Δm*` ⇔ `p^{w1} = p^{w0}` | `equation_9_28`, `bagwellStaiger_reciprocity` (needs `m¹ ≠ 0`) |
| (9.29), p. 319 | iso-`p^w` locus has slope `−(∂p^w/∂τ*)/(∂p^w/∂τ) > 0` | `equation_9_29`; solved: `equation_9_29_solved`, `equation_9_29_exists`, `equation_9_29_exists_example` |
| p. 320, Fig 9.4 | PP lies in the lens; reciprocal cuts from N raise both objectives | `bagwellStaiger_reciprocity_gains`, `bagwellStaiger_reciprocity_example`; solved: `bagwellStaiger_reciprocity_gains_solved` |
| p. 320 | symmetric countries: PP meets EE at A; asymmetric: point B | not formalised: asserted, no model given |
| p. 321 | bargaining mechanisms, nondiscrimination, GATT | not formalised: narrative |
| pp. 321–322 | Levy setup: prohibitive initial tariffs, vote on bilateral then multilateral with veto; multilateral beats autarky | `levyRejectValue`, `levy_rejectValue_eq` (path (1)) |
| p. 322 | four voting paths | `levyApproved`, `levyAfterBilateral`, `levyAccepts`, `levyPath3`, `levyPath4` |
| p. 322 | path (4) excluded by the short-bilateral-phase (timing) assumption | `levy_path4_excluded` |
| p. 322 | only path (3) can block | `levy_bilateral_blocks_iff_path3` |
| Fig 9.5, pp. 322–323 | median-voter PPF, budget at `p`, gains from trade | `levyBudget`, `levy_revenue_convex`, `levy_budget_subset_union` |
| p. 323 | `p(k_w)` decreasing (good 1 labour-intensive) | hypothesis `AntitoneOn pk K` in `levy_utility_quasiconvex_of_antitone`. Not derived: that needs the integrated equilibrium with homothetic demand |
| Fig 9.6, pp. 323–325 | `U_m(k_w)` quasi-convex | `levy_medianVoterUtility_quasiconvex`, `levy_utility_quasiconvex_of_antitone`, `levy_medianVoter_example`. Not formalised: "a slight fall in p lowers welfare" (envelope sign) |
| p. 325 | rejection set `(k_b, k_a)` is convex | `levyRejectionSet`, `levy_rejectionSet_convex`, `levy_rejectionSet_not_mem` |
| p. 325 | `k_a1 < k12 = (K₁+K₂)/(L₁+L₂) < k_a2` | `levy_k12_between` |
| Fig 9.7, p. 325 | both gain bilaterally only if the rejection sets are disjoint | `levy_rejectionSets_sides`, `levy_rejectionSets_disjoint`, helper `levy_quasiconvexOn_between` |
| Theorem (Levy 1997) (a), p. 326 | HO: both gain bilaterally ⇒ at least one gains multilaterally | `levyStrictQuasiconvex`, `levy_a`, `levy_a_weak`, `levy_a_needs_strict` (correction 11), `levy_a_no_stumblingBlock` |
| p. 326 | logic extends to FTAs with any number of countries | not formalised: remark only |
| Theorem (Levy 1997) (b), pp. 326–327 | product variety: path (3) possible | `levy_b_productVariety`, `levy_b` (reduced-form payoffs: variety gain plus price loss; the monopolistic-competition HO model is not built because the book argues verbally) |
| fn 14, p. 327 | McLaren sunk costs | not formalised: citation |
| (9.30a,b), p. 328 | utility and CES aggregate; demands | `chinaPriceIndex`, `china_priceIndex_rpow`, `equation_9_30_demand` (MU = price), `china_variety_term`, `equation_9_30_aggregate` (`D = P^{−γ}`) |
| p. 329 | markup pricing; `c_m < c_f + t` ⇒ `p_m < p_f` | `china_markupProfit`, `china_pm_lt_pf` |
| (9.31), p. 330 | entry iff `(1−τ)p_m d_m/σ − F ≥ p_f d_f/σ` | `chinaEntryGap`, `equation_9_31`, `china_revenue_rpow`, `china_priceIndex_pow` |
| p. 330 | at equality, `dM/dτ < 0`, `dM/dt > 0` (asserted) | `china_dM_dtau`, `china_importPrice_deriv`, `china_dM_dt`; instances `china_entry_example_tau`, `china_entry_example_t`; solved: `china_dM_dtau_solved`, `china_dM_dtau_exists`, `china_dM_dt_solved`, `china_dM_dt_prices_solved`, `china_dM_dt_exists`; instances `china_dM_dtau_exists_example`, `china_dM_dt_exists_example` |
| (9.32), p. 330 | provincial objective | `chinaObjective` (def) |
| (9.33), p. 330 | joint choice of `τᵢ`, `t` | `equation_9_33_separable` |
| p. 331 | FOC `∂G/∂M = −Mπ_m/(∂M/∂τ)` | `china_foc`; solved: `china_foc_solved` |
| (9.34), p. 331 | estimating equation | not formalised: derived only in Branstetter–Feenstra 2002. The sign of `η` is `china_eta_sign` |
| Tables 9.1–9.2, pp. 332–334 | estimates | not formalised (empirical), except the arithmetic `china_table_9_2_alpha` (α̂ = 3.62/14.9 ≈ 0.243, 2.19/6.4 ≈ 0.342, β̂ − α̂ = 1.42, ratio ≈ 1/7) |
| Conclusions, pp. 334–335 | — | narrative |
| Problems 9.1–9.3, pp. 335–336 | — | other agent (pp. 300–315) |
| Problems 9.5–9.6 | — | do not exist: Chapter 9 has only Problems 9.1–9.4 |
| Empirical Exercise 9.1, p. 336 | STATA regressions | not formalised: data |
| Empirical Exercise 9.2, pp. 336–337 | variance formulas for α̂ and α̂ − β̂ | `empiricalExercise_9_2_taylor` (expansion exact for the quadratic), `empiricalExercise_9_2_variance` (from Mathlib `variance_sub`), `empiricalExercise_9_2_alpha_gradient` (delta-method gradient for α = a/(σ−1)). Not formalised: the delta method as a probabilistic approximation, and the numerical standard errors (they need the covariance) |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 9.1, p. 336 | π convex, y′ = −f_L²/(p f_LL) > 0 | `problem_9_1`, `problem_9_1_instance`; solved: `problem_9_1_solved`, `problem_9_1_exists`, `problem_9_1_exists_instance` |
| Problem 9.2, p. 336 | dt_o/dλ_o < dt_u/dλ_o | `problem_9_2` (closed forms of both derivatives; needs a second-order condition, Correction 6); solved: `problem_9_2_solved`, `problems_9_2_9_3_exists`, `problems_9_2_9_3_exists_instance` |
| Problem 9.3, p. 336 | ΔW′(λ_o) = π′(p_o)dt_o/dλ − π′(p_u)dt_u/dλ < 0 | `problem_9_3`, `problems_9_2_9_3_instance`; solved: `problem_9_3_solved`, `problems_9_2_9_3_exists` |
| Problem 9.4, p. 336 | prove (9.22) | `problem_9_4`; solved: `problem_9_4_solved`, `problem_9_4_exists` |
| p. 302, production side of the median voter model | competitive production at given prices: GDP equals factor income, outputs maximise the value of production, the law of supply, and the envelope property the book cites | `MedianVoterProduction`, `medianVoterProduction_gdp`, `medianVoterProduction_revenue_le`, `medianVoterProduction_supply_mono`, `medianVoterProduction_hasDerivAt`, `medianVoterProduction_exists`; demand from `U′(d) = p`: `MedianVoterDemand`, `medianVoterDemand_hasDerivAt` |

