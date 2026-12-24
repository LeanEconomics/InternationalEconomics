# Source map: Feenstra Chapter 8

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 8, "Import Quotas and Export Subsidies", pp. 254–299. Pages are the printed pages.
Lean names are relative to `Feenstra.QuotasSubsidies`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Fig 8.1, p. 255 | import demand M = D − S; a strictly decreasing M gives a unique quota price; the quota binds iff p₁ > p* | `quotaImportDemand`, `quotaPrice_unique`, `quota_binding_iff` |
| p. 255, equivalence (Bhagwati) | the tariff t = p₁ − p* gives the same price, consumption, output and imports as the quota; and conversely | `tariffQuotaEquivalence`, `tariffQuotaEquivalence_converse` |
| p. 255, printed t ≡ p₁ − p₀ | misprint (see Corrections 1) | `equivalentTariff_printed_false`, `equivalentTariff_instance`, `largeCountry_tariffQuotaEquivalence` |
| Fig 8.1 areas, pp. 255–256 | a+b+c+d, a, c, b, d as integrals; b + d = ∫(M − M(p₁)); b, d, b + d ≥ 0 | `quotaConsumerLoss`, `quotaProducerGain`, `quotaRent`, `quotaAreaB`, `quotaAreaD`, `quotaDeadweight`, `quotaDeadweight_eq_add`, `quotaDeadweight_eq`, `quotaAreaB_nonneg`, `quotaAreaD_nonneg`, `quotaDeadweight_nonneg` |
| p. 256, home licences | loss −(b+d), the same as the tariff | `quotaWelfareChange`, `tariffWelfareChange`, `quotaWelfare_homeLicences`, `quotaWelfare_tariff_eq` |
| pp. 256–257, rent seeking | loss −(b+c+d) | `quotaWelfare_rentSeeking` |
| p. 257, auction | loss −(b+d) | `quotaWelfare_auction` |
| p. 257, VER | loss −(b+c+d); the extra loss relative to the tariff is c ≥ 0 | `quotaWelfare_VER`, `quotaWelfare_VER_minus_tariff` |
| Fig 8.1, linear curves | b = δ(p₁−p*)²/2, d = β(p₁−p*)²/2 | `quotaLinear_areas` |
| Fig 8.2, p. 257, large country | equivalent tariff = p₁ − p* (foreign price); rents = c + e; foreign deadweight loss f ≥ 0 | `largeCountryTariffEqm`, `largeCountry_tariffQuotaEquivalence`, `largeCountry_rents`, `quotaForeignDeadweight`, `quotaForeignDeadweight_nonneg` |
| Table 8.1, pp. 258–259 | cost estimates | not formalised: empirical |
| Fig 8.3, p. 260, Bhagwati monopoly | MR on the residual demand D − m₁ is below P(y₁) = C′(y₁); if MR − MC is decreasing then y₂ < y₁ and p₂ > p* + t | `bhagwati_mr_below`, `bhagwati_quota_price` |
| p. 260, y₂ < y₀ possible (or y₂ > y₀) | linear instances, with y₂ the global profit maximiser | `bhagwati_example_output_falls`, `bhagwati_example_output_rises` |
| p. 259, free trade removes monopoly power | narrative (price taker at p*) | not formalised separately: trivial |
| Fig 8.4(a), p. 261, Bertrand B | in the linear instance x = 1 − p + q/2, y = 1 − q + p/2, zero costs, B = (2/3, 2/3) is the unique Bertrand equilibrium | `verForeignDemand`, `verHomeDemand`, `verForeignProfit`, `verHomeProfit`, `harris_bertrand_eqm` |
| p. 261 and fn 7, reaction elasticity < 1 | r*′q/r* < 1 in the instance | `harris_reaction_elasticity` |
| fn 8 (Problem 7.7), demand rises along the reaction curve | Ch 7 problem | not formalised here: Ch 7 |
| Fig 8.4(b), p. 262, kinked reaction R*BX̄ | the foreign best response under the VER is max(free reaction, constraint) | `verForeignReaction`, `verForeignReaction_isBest` |
| p. 262, π_S ≥ π_B | general: a leader on a follower curve through B gains weakly | `harris_leader_weak_gain` |
| p. 262, Harris/Krishna VER at free-trade level | S = (13/18, 7/9); both prices rise; imports unchanged; π_S = 49/108 > 4/9 and π*_S = 13/27 > 4/9 | `harris_ver_stackelberg` (concrete linear model; the book's general claim is graphical) |
| p. 262, a zero tariff has the same imports and no price effect | trivial | not formalised: trivial |
| (8.1), p. 263 | utility U[f(z₁)c₁, …] | `qualityUtility` |
| (8.2), p. 264 | CES utility Σ(f c)^((σ−1)/σ) | `qualityCESUtility` |
| p. 264 | q = p/f, d = f c | `qualityAdjustedPrice`, `qualityEffective` |
| (8.3), p. 265 | Lagrangian in (d, q) form; the consumer problems in c and in d are equivalent | `quality_expenditure_eq`, `equation_8_3`, `equation_8_3_argmax` |
| (8.4), p. 265 | the profit in p-form equals the profit in q-form; (p, z) is optimal iff (p/f, z) is | `qualityProfitP`, `qualityProfitQ`, `equation_8_4`, `equation_8_4_argmax` |
| p. 265, minimise g/f | with z chosen along with q and d > 0, each zᵢ minimises gᵢ/f | `quality_characteristics_min` (generic), `equation_8_5_min` |
| (8.5), p. 265 | FOC (1/f)∇f = (1/g)∇g at an interior minimum of g/f | `equation_8_5` |
| (8.6), p. 266 | multiproduct FOC dᵢ + Σⱼ(qⱼ − gⱼ/f)∂dⱼ/∂qᵢ = 0 (from Tirole `eq_1_6_separable`) | `equation_8_6` |
| p. 266 and fn 12, CES symmetry ∂dᵢ/∂qⱼ = ∂dⱼ/∂qᵢ | from the CES derivatives | `ces_deriv`, `problem_8_3_b` |
| (8.7), p. 266 | elasticity form of (8.6) under symmetry; κ/q = g/p | `equation_8_7`, `quality_costPriceRatio` |
| p. 266, the bracket is the Lerner index | (μ−1)/μ = (p−g)/p | `quality_lerner` |
| (8.8), p. 266 | common markup ⇒ (μ−1)/μ = 1/(−Σ elasticities) | `equation_8_8` |
| (8.9), p. 267 | CES: −Σ_{j∈F} ∂ln dᵢ/∂ln qⱼ = σ + (1−σ)·(firm share) | `equation_8_9` |
| p. 267, the markup rises with market share | μ = ε/(ε−1) exists (S < 1, σ > 1) and rises in S | `ces_markup_exists`, `ces_markup_mono` |
| (8.10), p. 267 | pᵢ = μgᵢ satisfies the FOCs (profit derivative is zero, CES) | `ces_markup_foc`, `equation_8_10` |
| p. 267, VER constraint | Σcᵢ = Σdᵢ/f ≤ X̄ | `verExports` |
| (8.11), p. 268 | Lagrangian combines into Σ(q − (g+λ)/f)d + λX̄ | `equation_8_11` |
| p. 268 / (8.12) | z minimises (g+λ)/f; FOC (1/f)∇f = (1/(g+λ))∇g | `equation_8_12_min`, `equation_8_12` |
| (8.13), p. 268 | H·dz/dλ = ∇g/(g+λ)², H PD ⇒ dz/dλ = H⁻¹∇g/(g+λ)² (the linear system; the implicit-function step that produces it is not formalised) | `equation_8_13` |
| (8.14), p. 268 | df/dλ = ∇f·dz/dλ > 0 (needs ∇g ≠ 0) | `equation_8_14`, `equation_8_14_needs_gradient` |
| (8.4′), p. 269 | ad valorem profit identity; characteristics still minimise g/f | `equation_8_4_prime`, `equation_8_4_prime_min` |
| (8.15), p. 269 (Problem 8.4) | pᵢ = μ(gᵢ+λ) satisfies the FOCs of (8.11), CES | `equation_8_15`; with uniqueness `problem_8_4` |
| pp. 269–270, price ratio | (g₁+λ)/(g₂+λ) < g₁/g₂ for any markups | `ver_priceRatio_falls` |
| p. 270, Washington apples | homothetic two goods: d₁/d₂ rises; an ad valorem tariff leaves it unchanged | `ver_washingtonApples`, `ver_adValorem_relative_unchanged` |
| p. 270, envelope | m′(λ) = 1/f(z₀) for m = min (g+λ)/f | `ver_envelope`; solved: `ver_envelope_solved`, `ver_envelope_exists`, `ver_envelope_of_quality`, `ver_quality_continuousAt`; `ver_envelope_needs_unique` |
| (8.16), p. 270 | d ln qᵢ/dλ = d ln μ/dλ + μ/pᵢ; smallest for the highest pᵢ | `equation_8_16`, `equation_8_16_smallest_for_highest`; solved: `equation_8_16_solved`, `equation_8_16_exists` (also dμ/dλ < 0), `equation_8_16_exists_example` |
| p. 271, ln g = β′z + ξ | definition | `hedonicCost` |
| (8.17), p. 271 | ln p = α + β′z + ξ, α = ln μ | `equation_8_17` |
| Table 8.2, p. 272 | difference column and footnote a check; footnote b misprint | `hedonic_table_8_2`, `table_8_2_footnote_b_printed_false` |
| (8.18), p. 272 | p = exp(α + β′z + ξ) + s, s = μλ | `equation_8_18` |
| (8.19), p. 273 | ε = (e^ξ − 1)exp(α + β′z) | `hedonicError`, `equation_8_19` |
| (8.20), p. 273 | p = exp(α + β′z) + s + ε | `equation_8_20` |
| fn 17, p. 273 | Var(ε) ∝ exp(α + β′z)² | `hedonic_fn17_variance` |
| p. 273, exp(0.36) ≈ 1.43, exp(0.69) ≈ 2 | numeric bounds | `hedonic_width_coefficient`, `hedonic_horsepower_coefficient` |
| Tables 8.3–8.5, Fig 8.5 | regressions | not formalised: empirical (Table 8.3 arithmetic quoted in the text is checked: `hedonic_table_8_3`) |
| (8.21), p. 276 | truck hedonic equation; an ad valorem tariff is absorbed into α* | `equation_8_21` |
| (8.22), p. 276 | α*ₜ = αₜ + 0.16, a cross-equation restriction to be tested | not formalised: an empirical hypothesis |
| fn 19, p. 276 | pass-through 0.16/0.21 | `hedonic_fn19_passThrough` |
| p. 276, rents ≈ $1000 × 2.2M = $2.2B | arithmetic | `hedonic_table_8_3` |
| p. 278, 57.5% and 37% | arithmetic | `hedonic_table_8_3` |
| pp. 277–281 (Dinopoulos–Kreinin, Ries, Goldberg, BLP, Table 8.5) | empirical | not formalised: empirical |
| Export subsidies intro, pp. 281–282 | welfare = surplus change minus revenue cost | `exportSubsidyWelfareChange` (def) |
| Fig 8.6 areas, p. 282 | a, b, c, d as areas in the price band | `exportSubsidyAreaA/B/C/D` (defs) |
| Fig 8.6, p. 283 | CS loss a+b, PS gain a+b+c, subsidy cost b+c+d | `exportSubsidy_areas` |
| p. 283, small country | −(a+b)+(a+b+c)−(b+c+d) = −(b+d) | `exportSubsidy_small_welfare` |
| p. 283 | "always negative" (b, d ≥ 0 when D decreasing, S increasing) | `exportSubsidy_areaB_nonneg`, `exportSubsidy_areaD_nonneg`, `exportSubsidy_small_loss` |
| p. 283, Fig 8.6(b) | b+d is the triangle under export supply X | `exportSubsidy_deadweight_triangle` |
| p. 283, linear case | b = βσ²/2, d = δσ²/2 | `exportSubsidy_linear_areas` |
| p. 283, large country | world price falls from p* to p′, and p′ < p* < p′+s | `exportSubsidy_large_price` |
| Fig 8.7, p. 283 | welfare change = −(b+d) − e, an unambiguous loss | `exportSubsidyAreaE`, `exportSubsidy_large_welfare`, `exportSubsidy_large_loss` |
| p. 284, Feenstra 1986 | with complements, a subsidy can raise the overall terms of trade | partial: `exportSubsidy_feenstra1986` (first-order ToT accounting Σ xᵢΔpᵢ > 0 under the stated condition), `exportSubsidy_feenstra1986_instance`; the three-good GE model is asserted in the book, not formalised |
| (8.23), p. 285 | [w a(z₁) − s] = w* a*(z₁) ⇔ w/w* − s/(w*a(z₁)) = a*(z₁)/a(z₁) | `equation_8_23` |
| p. 285 | direct effect: w/w* > a*(z₁)/a(z₁) | `itohKiyono_direct_effect`; the net rise of w/w* (GE) is asserted only: not formalised |
| p. 285 | left side of (8.23) = after-tax relative wage (w − s/a(z₁))/w* | `itohKiyono_afterTax_relWage` (see Remark B) |
| p. 285 | right side, hence after-tax relative wage, decreasing in z₁ | `itohKiyono_afterTax_strictAnti` |
| p. 285 | uniform subsidy lowers the after-tax relative wage | `itohKiyono_uniform_lowers_afterTax` |
| p. 285, targeted subsidy | goods in [0, z₀] still exported without subsidy | `itohKiyonoMinSubsidy` (def), `itohKiyono_noSubsidy_below` |
| p. 285 | ToT gain on unsubsidised goods is first order | `itohKiyono_targeted_price_gain` |
| p. 285 | revenue cost of the targeted subsidy is second order | `itohKiyono_targeted_cost_secondOrder` (∫ s q ≤ K (w − w₀)², given slopes of A in [−M, −m]); instance `itohKiyono_linear_instance`. The welfare conclusion ("better off") and the IK 1987 policy are not formalised: they are not in the book |
| fn 25, p. 285 | goods just below z̄ must be subsidised (no gaps) | `itohKiyono_gap` |
| (8.24), p. 286 | π = p(x,x*)x − C(x) | `thirdMarketCournotProfit` with s = 0 |
| (8.25), p. 286 | FOC p + x pₓ − C′ = 0 | `equation_8_25_8_27` (s = 0) |
| p. 286 | SOC πₓₓ < 0; reaction curves downward sloping; stability (RR cuts R*R* from above) | hypotheses `hsoc`, `hdown`, `hstab` (r′r*′ < 1) of `branderSpencer_cournot`; deriving them is fn 27 → Problem 7.3 (Ch 7, not mine) |
| (8.26), p. 287 | π = [p + s]x − C(x) | `thirdMarketCournotProfit` |
| (8.27), p. 287 | FOC p + s + x pₓ − C′ = 0 | `equation_8_25_8_27`; solved: `ThirdMarketCournot.isNash_iff` (with the foreign condition) |
| p. 287 | dx/ds = −1/πₓₓ > 0 (reaction curve shifts right) | `thirdMarketCournot_dx_ds`; equilibrium version `thirdMarketCournot_equilibrium_dx_ds` (see Remark A); solved: `thirdMarketCournot_dx_ds_solved`, `thirdMarketCournot_dx_ds_exists`, `thirdMarketCournot_equilibrium_dx_ds_solved` |
| p. 287 | the subsidy raises x and lowers x* | `thirdMarketCournot_equilibrium_dx_ds` (x′ > 0) with x*′ = r*′x′ < 0 (`thirdMarket_path_hasDerivAt`); solved: `thirdMarket_path_hasDerivAt_solved`, `branderSpencer_cournot_solved` (x′ > 0 and x*′ < 0) |
| (8.28), p. 288 | W = [p+s]x − C − sx = p x − C | `thirdMarketCournotWelfare`, `equation_8_28` |
| p. 288 | the move C → D raises welfare | `thirdMarketCournot_welfare_hasDerivAt` (dW/ds = π_{x*} r*′ x′), `branderSpencer_cournot`; solved: `thirdMarketCournot_welfare_hasDerivAt_solved`, `branderSpencer_cournot_solved` |
| p. 288, Fig 8.9 | optimal subsidy = iso-welfare tangent to R*R* (the Stackelberg point) | `thirdMarketCournot_optimalSubsidy_iff_stackelberg` (reuses Tirole `IsStackelbergSPE`), `thirdMarketCournot_tangency`; solved: `thirdMarketCournot_tangency_solved` |
| linear Cournot instance | x = (A+2s)/3, x* = (A−s)/3; W = (A−s)(A+2s)/9; s = A/4 optimal, A²/8 > A²/9; Stackelberg x = A/2 | `thirdMarketCournotLinP`, `thirdMarketCournotLin_nash`, `thirdMarketCournotLin_welfare`, `thirdMarketCournotLin_optimal`, `thirdMarketCournotLin_stackelberg`, `branderSpencer_cournot_instance` |
| (8.29), p. 289 | π = (p+s)x(p,p*) − C[x] | `thirdMarketBertrandProfit` |
| (8.30), p. 289 | FOC x + (p+s)x_p − C′x_p = 0 | `equation_8_30`; solved: `ThirdMarketBertrand.isNash_iff` (with the foreign condition) |
| p. 289 | reaction curves upward sloping, with elasticities < 1 | `thirdMarketBertrand_stability_of_elasticities` (these elasticity conditions give r′r*′ < 1); deriving them is fn 29 → Problem 7.6 (Ch 7, not mine) |
| (8.31), p. 290 | dp/ds = −x_p/π_pp < 0 | `equation_8_31`; equilibrium version `thirdMarketBertrand_equilibrium_dp_ds`; solved: `equation_8_31_solved`, `equation_8_31_exists`, `thirdMarketBertrand_equilibrium_dp_ds_solved` |
| (8.32), p. 290 | W = (p+s)x − C − sx = px − C | `thirdMarketBertrandWelfare`, `equation_8_32` |
| p. 291 | a subsidy lowers W; an export tax raises it | `eatonGrossman_bertrand`; solved: `eatonGrossman_bertrand_solved` |
| Theorem (Brander–Spencer 1985; Eaton–Grossman 1986), p. 291 | (a) Cournot: subsidy raises W; (b) Bertrand: tax raises W | `branderSpencer_cournot` (a), `eatonGrossman_bertrand` (b), `branderSpencerEatonGrossman` (both), with the slope conditions (Correction 9); instances `branderSpencer_cournot_instance`, `eatonGrossman_bertrand_instance`; solved: `branderSpencer_cournot_solved`, `branderSpencer_cournot_exists`, `eatonGrossman_bertrand_solved`, `eatonGrossman_bertrand_exists`, `branderSpencerEatonGrossman_solved`, `branderSpencerEatonGrossman_exists`; instances `branderSpencer_cournot_solved_example`, `branderSpencer_cournot_exists_example`, `eatonGrossman_bertrand_solved_example`, `eatonGrossman_bertrand_exists_example`, `branderSpencerEatonGrossman_exists_example` |
| pp. 291–293, other considerations | free entry, Carmichael, Brainard–Martimort, subsidy war, Janeba, Dixit–Kyle, Maggi, Bagwell | not formalised: narrative literature survey (the subsidy war is Problem 8.5 below) |
| p. 293–294, aircraft history | 1992 agreement, A-380 financing | not formalised: empirical/historical |
| p. 294 | q_j = αp_j − β′z_j − ξ_j | `aircraftQualityAdjPrice`, `aircraftUtility` (defs) |
| (8.33), p. 294 | logit shares | `equation_8_33` (corrected, outside good in the denominator); `equation_8_33_printed_sum_one` (Correction 8) |
| (8.34), p. 294 | ln sᵢ − ln s₀ = β′zᵢ − αpᵢ + ξᵢ | `equation_8_34`; printed form refuted: `equation_8_34_printed_false` |
| (8.35), p. 295 | nested logit ln sᵢ − ln s₀ = β′zᵢ − αpᵢ + ρ ln s_{i\|g} + ξᵢ | `equation_8_35` (from App. B `equation_B_19`) |
| p. 295 | ρ estimated at 0.41 ∈ [0,1) | `aircraft_rho_estimate_admissible`; the estimation itself is not formalised (empirical) |
| (8.36), p. 295 | max Σ (pᵢ − gᵢ) sᵢ H | `aircraftProfit` |
| (8.37), p. 295 | FOC sᵢ + Σⱼ (pⱼ − gⱼ) ∂sⱼ/∂pᵢ = 0 | `equation_8_37` (via Tirole `eq_1_6_separable`) |
| p. 295–296 | gᵢ = γ′zᵢ + ωᵢ; markups ≈ 2× MC; A-380 simulations | not formalised: empirical |
| Conclusions, pp. 296–297 | summary | not formalised: narrative (each claim is covered by the rows above) |
| Empirical exercises 8.1–8.5, pp. 298–299 | STATA replication | not formalised: empirical |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 8.1(a) | Cournot VER at free-trade quantity: equilibrium unchanged (linear instance, uniqueness) | `verCournotForeignProfit`, `verCournotHomeProfit`, `verCournotIsNash`, `problem_8_1_freeTrade`, `verCournot_nash_iff`, `problem_8_1_a` |
| Problem 8.1(b) | below it: x = x̄, home on its reaction curve; home output, price and home profit rise | `problem_8_1_b` |
| Problem 8.2 (PARTIAL) | Bertrand VER below free trade, linear instance: home profit rises; foreign profit falls (x̄ = 1/3) or rises (x̄ = 3/5) | `problem_8_2_profit_falls`, `problem_8_2_profit_rises` |
| Problem 8.3(a) | CES demands exhaust the budget and maximise Σaᵢcᵢ^θ | `cesPriceSum`, `cesDemand`, `cesPriceSum_pos`, `cesDemand_eq_book`, `cesDemand_budget`, `ces_rpow_tangent`, `problem_8_3_a` |
| Problem 8.3(b) | ∂cᵢ/∂pⱼ = ∂cⱼ/∂pᵢ | `ces_weight_hasDerivAt`, `ces_priceSum_hasDerivAt`, `ces_deriv`, `problem_8_3_b` |
| Problem 8.3(c) | (8.9) corrected; the printed version is false | `problem_8_3_c`, `problem_8_3_c_printed_false` |
| Problem 8.4, p. 298 | VER-constrained prices are pᵢ = µ(gᵢ + λ) (8.15) | `problem_8_4_foc` (FOCs of (8.11)), `problem_8_4` (common markup µ = E/(E−1) solves the FOCs; it is the unique solution if ∂d/∂q is nonsingular), `problem_8_4_instance` |
| Problem 8.5, p. 298 | Nash equilibrium of a Cournot subsidy war | partial ("illustrate"), done for linear demand: `problem_8_5_equilibrium`, `problem_8_5_bestResponse`, `problem_8_5` (s = s* = A/5; welfare 2A²/25 < A²/9; output 2A/3 → 4A/5) |
| pp. 286–290, equilibrium paths | the two firms' first-order conditions determine a differentiable equilibrium path and foreign reaction curve; the book differentiates them without comment | `thirdMarket_reaction_hasDerivAt`, `thirdMarket_equilibriumPath_hasDerivAt`, `thirdMarket_equilibriumPath_exists`, `thirdMarket_smoothPath_hasDerivAt`, `thirdMarket_smoothPath_exists`, `thirdMarket_stability_iff`, `thirdMarket_max_iff`; data and conditions `ThirdMarketCournot`, `ThirdMarketCournot.Regular`, `ThirdMarketCournot.IsNash`, `ThirdMarketBertrand`, `ThirdMarketBertrand.Regular`, `ThirdMarketBertrand.IsNash`, with instances `thirdMarketCournotLinModel_regular`, `thirdMarketCournotCubicModel_regular`, `thirdMarketBertrandLinModel_regular`, `thirdMarketBertrandCubicModel_regular` |
| (8.8)–(8.9), (8.15), pp. 266–269, markup under the VER | with CES demands and the rivals' prices fixed, the markup solves one strictly monotone equation, so µ(λ) exists, is differentiable and falls with λ | `IsVERMarkup`, `IsVERMarkup.foc`, `verPrices_share`, `verMarkup_iff`, `verMarkup_hasDerivAt`, `verMarkup_exists` |

