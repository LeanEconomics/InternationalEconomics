# Source map: Feenstra Chapter 11

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 11, "Multinationals and Organization of the Firm", pp. 371–409. Pages are the printed
pages. Lean names are relative to `Feenstra.Multinationals`; names from other projects are
qualified. Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| (11.1), p. 376 | `Δy = ∫_{K₀}^{K₀+K*} f_K dK = A + B` | `equation_11_1`, `capitalFlowNetGain`, `capitalFlowForeignPayment` |
| p. 376 | net gain to home is area A, A ≥ 0, A > 0 if `f_KK < 0`, `K* > 0` | `capitalFlow_welfareGain`, `capitalFlow_netGain_nonneg`, `capitalFlow_netGain_pos` |
| p. 376, Fig 11.3 | inflow depresses the rental; area C ≥ 0 | `capitalFlow_rental_falls`, `capitalFlowRedistribution` |
| fn 3, pp. 376–377 | wage bill rises by A + C; A accrues to labour | `footnote_11_3`, `footnote_11_3_labour_gains` |
| (11.1)/fn 3 instance | `√(LK)`, `K₀ = 1`, `K* = 3`: A = 1/4, B = 3/4, C = 1/4 | `capitalFlow_instance`, `capitalFlow_sqrt_strictAnti` |
| pp. 377–378 | wage and spillover studies | not formalised: empirical |
| p. 378 | tariff `t > 0` on capital-intensive good 1: `r(p₁+t,p₂) > r(p₁,p₂)` (Stolper–Samuelson); also real rental up, wage down | `mundell_tariff_raises_rental` (from Ch 1 `stolperSamuelson` on `twoSectorSwapGoods`), `mundell_swap_c`, `mundell_tariff_instance` |
| p. 378 | with `t > 0` rentals can never be equal | `mundell_rentals_differ` |
| fn 4, p. 378 | refer to Fig 2.3 | not formalised: cross-reference |
| p. 379 | capital inflow raises good-1 and lowers good-2 output; trade falls | `mundell_inflow_reduces_trade`, `mundell_inflow_instance` |
| p. 379 | flow ends on the diagonal (equal K/L) | `mundell_diagonal_inflow` |
| pp. 379–380 | end state: autarky, tariff redundant, no imports, residents' income = original GDP | `mundell_end_state`, `mundell_end_state_instance` (see correction 5 for what "autarky" means) |
| p. 380 | prices and rental unchanged from pre-tariff values | `mundell_rental_unchanged` (Ch 1 `factorPriceInsensitivity`) |
| fn 5, p. 380 | `wL¹ + r(K¹+K*) − rK* = wL¹ + rK¹`, welfare unchanged | `mundell_end_state` (parts iii–iv) |
| p. 380, fn 6 | VER example, FDI/imports substitutes, Neary | not formalised: empirical / narrative |
| p. 381 | `AYʲ = Vʲ`, `A = [[a₁L, βȳ],[a₁H, α]]` | `equation_vertical_AY`, `verticalFactorUse` |
| p. 381, Fig 11.5 | FPE set = parallelogram | `vertical_parallelogram_iff` (Ch 1 `fpeSet`, `fpeSet_iff`) |
| p. 382, Fig 11.5 | `a₁L/a₁H > βȳ/α`; country with more skilled labour than embodied in consumption imports good 1, net exports varieties | `vertical_trade_pattern`, `vertical_trade_pattern_instance` |
| fn 7, p. 382 | `Dʲ = [d₁ʲ, (N¹+N²)sʲ]` | `footnote_11_7` |
| p. 383, Fig 11.6 | fragmentation; three activity vectors `(βȳ,0)`, `(a₁L,a₁H)`, `(0,α)`; FPE set = their zonotope (Dixit–Norman) | `verticalZonotope`, `vertical_sector2_splits`, `vertical_zonotope_iff` |
| p. 383 | the zonotope is larger than the parallelogram | `vertical_parallelogram_subset_zonotope`, `vertical_zonotope_strictly_larger`, `vertical_instance` |
| p. 384 | HQ located where skilled labour is cheap ("sector 1": misprint) | correction 2; `vertical_sector2_splits` |
| p. 384 | minimum-trade allocation in `0¹S′Q′`; country 1 imports good 1 | `vertical_hq_export` |
| p. 384, fn 8 | balanced net trade in differentiated goods in the illustrated case; could go either way | not formalised: depends on the figure's particular endowment point |
| p. 385 | current account: goods deficit financed by HQ receipts | `vertical_current_account` |
| p. 385, fn 9 | `N* = L*/(βȳ)`, HQ export `αN* = αL*/(βȳ)` = segment `C′V′` | `vertical_hq_export` |
| p. 385, fn 10 | trade patterns in `0²R′S′Q′` | not formalised: no derivation in the text (refers to Helpman 1984c) |
| p. 385–386, fn 11 | vertical MNEs enlarge FPE set; comparison with Ch 4 | enlargement: `vertical_zonotope_strictly_larger`; comparison: not formalised (narrative) |
| (11.2), p. 387 | CES demand `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}(Yʲ/Pʲ)` | `equation_11_2` (Ch 5 `borderDemand`, `equation_5_24`, `border_demand_budget`) |
| (11.3), p. 387 | price index | `equation_11_3` (Ch 5 `borderPriceIndex_rpow`, `equation_5_25`) |
| (11.4), p. 387 | export profit `(pⁱ − wⁱβ)Tⁱʲcⁱʲ` | `horizontalExportProfit`, `equation_11_4`, `horizontalExportProfit_eq_priceProfit` |
| p. 388 | optimal price `pⁱ(1 − 1/σ) = βwⁱ` | `horizontal_optimal_price` (Ch 5 `equation_5_10_markup`) |
| (11.5), p. 388 | maximised export profit `(1/σ)(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ` (three forms) | `equation_11_5` |
| (11.2′), p. 388 | local-sales demand | used in `horizontalPlantProfit` |
| (11.5′), p. 388 | plant profit `(1/σ)(pʲ/Pʲ)^{1−σ}Yʲ − wʲαʲ` | `equation_11_5_prime`; printed `wⁱαʲ`: `equation_11_5_prime_printed_false` |
| (11.6), (11.6′), p. 388 | plant beats export | `horizontalPlantBeatsExport`, `equation_11_6` |
| (11.7), p. 389 | (11.6)∧(11.6′) ⇒ product condition | `horizontalProductCondition`, `equation_11_7` |
| p. 389 | (11.7) only necessary | `equation_11_7_not_sufficient` |
| Theorem (Markusen–Venables) (a), p. 389 | higher transport costs | `markusenVenables_a` |
| Theorem (b), p. 389 | lower plant fixed costs | `markusenVenables_b` |
| Theorem (c), p. 389 | higher GDPs | `markusenVenables_c_size` |
| Theorem (c), p. 389 | more similar GDPs | `markusenVenables_c_similar_symmetric` (with symmetric cost terms); literal: `markusenVenables_c_similarity_printed_false`, `markusenVenables_c_similarity_11_7_printed_false` (correction 3) |
| fn 12, p. 389 | (11.7) LHS ↑ and RHS ↓ in `T`; RHS ↑ in `α` | `footnote_11_12_transport`, `footnote_11_12_fixedCost` |
| (11.8), p. 389 | `YⁱYʲ = (Yⁱ+Yʲ)²sⁱsʲ = (Yⁱ+Yʲ)²[1−(sⁱ)²−(sʲ)²]/2`; index ≤ 1/2, max iff equal size | `equation_11_8`, `markusenVenables_dispersion_le`, `markusenVenables_dispersion_eq_half_iff` (Ch 5 `helpmanDispersion`) |
| (11.7′), p. 390 | (11.7) divided by `Yⁱ+Yʲ` | `equation_11_7_prime` |
| fn 13, p. 390 | share changes move the RHS only slightly when costs are similar | the counterexamples in correction 3 show the effect is decisive when costs differ |
| p. 390 | Cournot versions; relative endowments similar | not formalised: no model in the text |
| pp. 390–391, fn 14–16 | knowledge-capital model narrative; skill intensities; absolute values | not formalised: narrative |
| (11.9), p. 391 | regression | `knowledgeCapitalSales` |
| p. 392 | horizontal signs `β₁>0, β₂<0, β₃<0, β₄<0`; vertical `β₁=β₂=0, β₃>0, β₄>0` | `knowledgeCapitalHorizontal`, `knowledgeCapitalVertical`, `knowledgeCapital_predictions_exclusive`, `knowledgeCapital_horizontal_sum`, `knowledgeCapital_horizontal_dispersion`, `knowledgeCapital_horizontal_skill`, `knowledgeCapital_vertical_sum`, `knowledgeCapital_vertical_skill`, `knowledgeCapital_instances` |
| pp. 392–396 | estimates; Tables 11.2–11.3; Hanson–Mataloni–Slaughter; Nike | not formalised: empirical |
| Organization of the Firm, intro (p. 396) | Perry's three reasons to integrate | not formalised: narrative, no model |
| Technological externalities (p. 396) | IRS / HQ fixed cost as a reason to integrate | not formalised: narrative (the headquarters model is formalised on pp. 380–390) |
| Transactions costs (pp. 396–397) | Coase/Williamson: asset specificity and holdup lead to inefficiency and integration | not formalised: verbal, no model or investment problem given (no precise holdup claim to state) |
| Market power (pp. 397–398), fn 17 | Stigler coal cartel; business groups, multiple equilibria (Feenstra–Huang–Hamilton) | not formalised: narrative, model not given in the text |
| Imperfect information (pp. 398–399), fn 18 | Horstmann–Markusen, Ethier: moral hazard / rents | not formalised: narrative |
| Fig. 11.7, p. 400 | circle of producers, arc distance z ≤ 1/2 | not formalised: figure (the uniform search on [1/2−k/2, 1/2] is built into (11.13)) |
| (11.10), p. 400 | g(w,z) = max_L f(L,z) − wL, = zπ(w) for f HD1 | `matchingJointVentureProfit`, `matchingJointVentureProfitSet`, `matchingJointVentureProfitSet_scale`, `equation_11_10` |
| p. 400 | labour, output and profit proportional to z | `matchingJointVenture_argmax_scale` |
| p. 401 | envelope theorem: L = −zπ′(w) | `matchingJointVenture_envelope` (instance: `problem_11_4_laborDemand`) |
| p. 401 | π convex | `matchingJointVenture_convexOn` (hypothesis instance: `problem_11_4`) |
| p. 401 | iso-elastic π = b w^{−γ}, dL/dw < 0 | `rauchTrindadeProfit`, `rauchTrindadeLaborDemand`, `rauchTrindadeProfit_hasDerivAt`, `rauchTrindadeLaborDemand_pos`, `rauchTrindadeLaborDemand_strictAntiOn` |
| fn 19 / Problem 11.4, pp. 401, 409 | Cobb–Douglas f gives the iso-elastic π | `matchingCobbDouglas`, `matchingCobbDouglas_homogeneous`, `problem_11_4`, `problem_11_4_isoElastic`, `problem_11_4_laborDemand` |
| (11.11), p. 401 | autarky wage −π′(w_a)/4 = L, exists and is unique | `equation_11_11`, `rauchTrindade_rpow_solve` |
| p. 401 | L* > L ⟹ w_a* < w_a | `equation_11_11_compare`, `rauchTrindadeLaborDemand_lt_iff` |
| fn 20 / Problem 11.5, pp. 401, 409 | capital mobility: equal rentals ⟹ equal K/L and equal wages | `problem_11_5_marginalProducts`, `problem_11_5_a`, `problem_11_5_b`, `problem_11_5_instance` |
| p. 402, fn 21 | status-quo payoffs π/4; division by Nash bargaining | not formalised: the division rule is not used (fn 21 says so) |
| (11.12), p. 402 | z̄ = (1/4)[1 + π(w)/π(w*)], = (1/4)[1 + x^{−γ}] for iso-elastic π | `equation_11_12`, `equation_11_12_isoElastic`, `rauchTrindadeZbar` |
| p. 402 | z̄ ≤ 1/2 iff w* ≤ w; z̄ increasing in w*/w | `rauchTrindadeZbar_le_half_iff`, `footnote_23` (first part) |
| (11.13), p. 403 | P = (1 − 2z̄)/k | `rauchTrindadeProb`, `equation_11_13`, `rauchTrindadeProb_zbar` |
| p. 403 | P higher when w*/w lower or k lower | `rauchTrindadeProb_antitone` |
| fn 22, p. 403 | z̄ ∈ [1/2 − k/2, 1/2] in equilibrium; otherwise home labour demand is zero | `rauchTrindadeProb_mem_Icc_iff`, `footnote_22`, `rauchTrindade_one_sub_prob_pos` |
| (11.14), p. 403 | home labour market (1 − P)(−π′(w))/4 = L | `rauchTrindadeHomeDemand`, `rauchTrindadeEquilibrium` |
| p. 403 | home wage below autarky, w < w_a | `rauchTrindade_wage_lt_autarky` |
| (11.15), p. 403 | foreign labour market | `rauchTrindadeForeignDemand`, `rauchTrindadeForeignDemand_eq`, `rauchTrindade_integral` |
| (11.16), p. 404 | (11.15)/(11.14): x^{γ+1}[1 + 8/(k(1−P))∫z dz] = L*/L | `rauchTrindadeLHS`, `rauchTrindadeLaborDemand_ratio`, `rauchTrindadeForeignDemand_eq_LHS_mul`, `equation_11_16`, `equation_11_16_converse`, closed form `rauchTrindadeH`, `rauchTrindadeLHS_eq`, `rauchTrindadeLHS_eq_of_domain` |
| p. 404 | LHS strictly increasing, = 1 at x = 1 | `rauchTrindadeLHS_strictMonoOn`, `rauchTrindadeLHS_one`, helpers `rauchTrindadeH_nonneg/_pos/_strictAnti/_strictAnti_k`, `rauchTrindade_u_*`, `rauchTrindadeDomain`, `rauchTrindadeDomain_pos/_u` |
| p. 404 | LHS → ∞ as x → ∞ (as printed) | corrected: `rauchTrindadeDomain_iff_of_lt_half`, `rauchTrindadeDomain_iff_of_half_le`, `rauchTrindadeLHS_unbounded`, `rauchTrindadeLHS_tendsto_of_lt_half`, `rauchTrindadeLHS_tendsto_of_half_le`, `rauchTrindadeLHS_continuousOn`; counterexample `rauchTrindadeLHS_printed_false` (Correction 6) |
| fn 23, p. 404 | z̄ falls, P and the integral rise with w/w* | `footnote_23` |
| Theorem (Rauch–Trindade) (a), p. 404 | equilibrium exists and is unique | `rauchTrindade_a_ratio` (relative wage), `rauchTrindade_a` (the pair (w, w*); needs L ≤ L*, domain w ≥ w*, P < 1) |
| Theorem (b), p. 404 | k → 0 ⟹ w/w* → 1 | `rauchTrindade_u_bound`, `rauchTrindade_b`, `rauchTrindade_b_exists` |
| Theorem (c), p. 404 | dw/dk > 0, dw*/dk < 0 | monotone (finite-difference) form: `rauchTrindade_c` (needs L < L*), `rauchTrindade_c_ratio`, `rauchTrindade_X_mul_u` |
| Theorem (d), p. 404 | d ln(w/w*)/d ln(L*/L) ≤ 1/(1+γ) | arc form `rauchTrindade_d`; derivative form `rauchTrindade_d_deriv` (also gives ≥ 0); derivative proved to exist and computed from (11.16), one-sided at the corner `L* = L`: `rauchTrindade_d_deriv_solved`, `rauchTrindade_d_deriv_solved_exists`, `rauchTrindade_d_equilibrium_solved`, instance `rauchTrindade_d_deriv_solved_instance` (with `rauchTrindadeElasticity`, `rauchTrindadeLHSElasticity`, `rauchTrindadeLHSElasticity_gt`, `rauchTrindadeH_hasDerivAt`, `rauchTrindadeLHS_log_hasDerivAt`) |
| Theorem (d) | the elasticity is increasing in k | not formalised: needs the equilibrium derivative compared across k; only checked numerically; now formalised: `rauchTrindade_d_elasticity_strictMono_k` (via `rauchTrindadeLHSElasticity_eq`), and at `L* = L` the elasticity is `1/(γ + 1 + γ/k)` (`rauchTrindadeElasticity_one`) |
| Theorem (d) | lim_{k→0} elasticity = 0 | arc form `rauchTrindade_d_limit` (derivative-form limit not formalised); the derivative form is now formalised: `rauchTrindade_d_elasticity_limit`, with the bound `rauchTrindadeElasticity_le` |
| p. 405 | elasticity = 1/(1+γ) with z̄ fixed (and in autarky); 0 under wage equalisation | `rauchTrindade_d_fixedZbar`, `equation_11_11_elasticity` |
| p. 405, fn 24 | FPI fails with matching frictions; migration (→ 11.6) | not formalised: verbal extension to the HO model |
| Chinese networks (pp. 405–406) | Rauch–Trindade (2002) gravity evidence | not formalised: empirical |
| Hong Kong traders (p. 406) | Feenstra–Hanson (2001) markups | not formalised: empirical |
| Conclusions (pp. 406–407), fn 25 | networks, Rauch–Watson intermediaries | not formalised: narrative |
| Fig. 11.8, p. 408 | endowment path V^i → E^i → V^i′ | not formalised: figure (its content is in 11.1–11.3) |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 11.1, p. 408 | dV/dK* = −t ∂y/∂K < 0 (import capital-intensive) | `brecherDiazIncome`, `problem_11_1` |
| Problem 11.2 (a)(b), p. 409 | in autarky the inflow lowers p and r and raises welfare | `problem_11_2` (partial: p′ < 0 and r′ > 0 are hypotheses), `problem_11_2_instance`; solved in a two-by-two general equilibrium (`autarkyInflowEquilibrium`): `problem_11_2_solved_global` (two equilibria compared, no derivatives), `problem_11_2_solved`, `problem_11_2_solved_exists`, instance `problem_11_2_solved_instance`; uniqueness `autarkyInflow_unique`, Walras' law `autarkyInflow_walras` |
| Problem 11.3, p. 409 | welfare is U-shaped in K*; endpoint welfare = free-trade welfare | `problem_11_3`, `problem_11_3_endpoint` (the graph is not formalised) |
| Problem 11.6 (a), p. 409 | one sector: w falls, capital income rises, natives gain a triangle | `problem_11_6_a` |
| Problem 11.6 (b), p. 409 | Ricardian migration lowers native welfare (Davis–Weinstein) | illustrative model: `problemF2MigrationRelPrice`, `problemF2NativeWelfare`, `problem_11_6_b_marketClearing`, `problem_11_6_b_relSupply` (reuses ch. 1 `ricardo_relSupply_between`, `ricardoWage`), `problem_11_6_b`, `problem_11_6_b_instance` |

