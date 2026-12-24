# Source map: Feenstra Chapter 10

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 10, "Trade and Endogenous Growth", pp. 338–370. Pages are the printed pages. Lean
names are relative to `Feenstra.TradeEndogenousGrowth`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Intro, pp. 338–339 | Ricardo corn/velvet, Prebisch | not formalised: narrative |
| p. 339, before (10.1) | `ẏ = Ȧf + A(f_L L̇ + f_K K̇)` | `productivity_hasDerivAt`, `productivity_clm_apply` |
| (10.1), p. 339 | `ŷ = Â + (f_L L/f)L̂ + (f_K K/f)K̂` | `equation_10_1` |
| p. 340 (competitive shares) | elasticities = revenue shares | `productivity_competitive_shares` |
| (10.1′), p. 340 (printed "(10.1)") | CRS: `θ_K = 1−θ_L`, TFP = `Â` | `equation_10_1_prime` |
| fn 3, p. 340 | discrete/dual TFP, Törnqvist | not formalised: definitional; Törnqvist is Appendix A |
| fn 4, p. 340 | degree-µ homogeneity ⇒ `µf = f_L L + f_K K` | `productivity_euler`, `productivity_euler_instance` |
| (10.2), p. 340 | `ŷ = Â + (f_L L/f)(L̂−K̂) + µK̂` | `equation_10_2` |
| (10.3), p. 341 | real wage `[(η−1)/η]Af_L` | `equation_10_3` |
| (10.4), p. 341 | `θ_L = [(η−1)/η] f_L L/f`, understates elasticity | `equation_10_4`, `equation_10_4_understates` |
| (10.5), p. 341 | `ŷ = Â + [η/(η−1)]θ_L(L̂−K̂) + µK̂` | `equation_10_5` |
| fn 5, p. 341 | TFP `= Â + θ_L(L̂−K̂)/(η−1) + (µ−1)K̂` | `equation_10_5_footnote_5` |
| second (10.5), p. 341 (Harrison estimating eq.) | discrete form + regression error | not formalised: empirical (same algebra as (10.5)) |
| p. 342, Harrison 12% | `−0.25 × 0.5 = −0.125` | `productivity_harrison_arithmetic` |
| (10.6), p. 342 | `ŷ = Â + [η/(η−1)](θ_L L̂ + θ_K K̂)` | `equation_10_6` |
| fn 7, p. 342 | zero profit: `θ_L+θ_K=1`, `µ = η/(η−1)`, (10.5) = (10.6) | `equation_10_6_footnote_7` |
| pp. 342–343 Levinsohn | Turkey estimates | not formalised: empirical |
| Fig. 10.1, p. 344 | diagram | not formalised: figure |
| (10.7), p. 343 | `dG = y₁dp + (p y₁′ + y₂′)dα` (envelope) | `immiserizing_envelope`, `equation_10_7`; outputs solved from the frontier: `SmoothFrontier`, `immiserizingSolved_foc`, `immiserizingSolved_supply_mono`, `immiserizingSolved_output_hasFDerivAt`, `immiserizingSolved_output2_hasFDerivAt`, `immiserizing_envelope_solved`, `equation_10_7_solved`; by the envelope theorem alone: `equation_10_7_solved_envelope`; second-order condition needed: `immiserizingSolved_output_needs_secondOrder` |
| (10.8), p. 344 | `dW = (y₁−c₁)dp + G_α dα` (`W_p = −c₁`, `W_G = 1`) | `equation_10_8`; outputs, demand and price solved: `equation_10_8_solved`, `immiserizingSolved_demand` |
| (10.9), p. 344 | welfare-neutral price drop | `equation_10_9` |
| (10.10), p. 345 | equilibrium `dp/dα` from `y₁ − c₁ = m₁*` | `equation_10_10`; price solved from market clearing: `equation_10_10_solved`, `equation_10_10_solved_exists` |
| (10.11), p. 345 | welfare falls iff (10.11) | `equation_10_11` |
| (10.12), p. 345 | (10.11) iff (10.12) (elasticity form) | `equation_10_12` |
| p. 345–346 | LHS of (10.12) > 1 iff `dy₂/dα < 0`; inelastic/elastic cases | `bhagwati_lhs_gt_one_iff`, `bhagwati_inelastic_instance`, `bhagwati_elastic_instance` |
| **Theorem (Bhagwati 1958)**, p. 346 | iff (10.12); necessary: `ε* < 1` or `dy₂/dα < 0` | `bhagwati`; from primitives and market clearing: `bhagwati_solved` |
| (concrete immiserizing economy) | endowment economy, `ln c₁ + c₂`, `m₁* = 1`: welfare falls; (10.8)/(10.10) give `dW/dα = −2` | `immiserizingWelfare`, `immiserizingPrice`, `immiserizing_example_discrete`, `immiserizing_example`; any market-clearing price path: `immiserizing_example_solved`; an economy with production, `dW/dα = −2/3`: `bhagwati_solved_instance` (`immiserizingFrontier`, `immiserizingFrontierPrice`, `immiserizingFrontierPrice_spec`) |
| p. 346, Rybczynski remark | (b) holds if export-intensive factor grows | not formalised here: Rybczynski is Ch. 1 / MWG 15 |
| (10.13), p. 346 | `G(pA₁,V) = max pA₁f₁(v₁)+f₂(v₂)`, `v₁+v₂=V` | `findlayGrubertPPS`, `findlayGrubertGDP`, `equation_10_13` |
| p. 346 (`∂G/∂p = y₁`, Ch. 1) | Hotelling | `findlayGrubert_hotelling` |
| (10.14), p. 346 | `y₁ = G₁(pA₁,V)A₁` | `equation_10_14` |
| p. 347, convexity | `G` convex in prices, `G₁₁ ≥ 0` | `findlayGrubertGDP_convexOn`, `findlayGrubert_G11_nonneg` |
| (10.15), p. 347 (Findlay–Grubert) | `ŷ₁ = Â₁(1 + pA₁G₁₁/G₁) ≥ Â₁` | `equation_10_15`, instance `findlayGrubert_instance` (`findlayGrubertExampleSet`, `findlayGrubert_example_gdp`) |
| p. 347 | `pA₁G₁₁/G₁` = supply elasticity ≥ 0 | `findlayGrubert_supply_elasticity` |
| Fig. 10.2, p. 347; "industry 2 contracts" | Rybczynski-like effect | figure not formalised; contraction proved as `problem_10_1_b` |
| p. 348 Harrigan/Kee | empirical | not formalised: empirical |
| (10.16), p. 349 | CES over N inputs | `varietyGrowthCES` |
| (10.17), p. 349 | `y = N^{σ/(σ−1)}x = N^{1/(σ−1)}X` | `equation_10_17`, `varietyGrowth_output_strictMonoOn` |
| fn 12, p. 349 | σ < 1 inputs essential | not formalised: remark |
| (10.18)–(10.19), p. 350 | consumer problem, budget | not formalised as an optimisation (Problem 10.3, other agent); FOC form used in `equation_10_20` |
| (10.20), p. 350 | `Ė/E = Ṙ − ρ`; `E ≡ 1 ⇒ Ṙ = ρ` | `equation_10_20`, `equation_10_20_normalisation` |
| (10.21), p. 350 | `p = wσ/(σ−1)`, unique monopoly price | `equation_10_21`, `equation_10_21_monopoly` (from Ch. 5 `equation_5_10_markup`) |
| (10.22), p. 351 | `π = wx/(σ−1)` | `equation_10_22` |
| (10.23), p. 351 | `V(t) = ∫_t^∞ e^{−ρ(τ−t)}π = αw/N` | `varietyGrowthValue`, `varietyGrowthValue_eq`; at a general interest rate: `growthPathsValue`, `growthPathsValue_autarky`, `growthPathsValue_eq`, `growthPaths_tail` |
| (10.24), p. 351 | `V̇ = ρV − π`; RHS `αẇ/N − αwṄ/N²` | `equation_10_24`, `equation_10_24_fixed_cost`; solved: `growthPathsValue_hasDerivAt`, `VarietyEconomy.wage_eq`, `VarietyEconomy.hasDerivAt`, and in `equation_10_25_solved` |
| (10.25), p. 351 | no-arbitrage `(Nx/α)/(σ−1) + ẇ/w − Ṅ/N = ρ` | `equation_10_25`; paths solved from (10.23), cumulated R&D and `E ≡ E₀`: `equation_10_25_solved` (`VarietyEconomy`, `VarietyEconomy.continuousAt_variety`, `VarietyEconomy.continuousAt_wage`, `growthPaths_cumulated_continuousAt`, `growthPaths_cumulated_hasDerivAt`, `autarkyPath_production_eq`) |
| (10.26), p. 352 | full employment, `X = L − αg` | `equation_10_26` |
| (10.27), p. 352 | `[(L−αg)/α]/(σ−1) + ẇ/w − g = ρ` | `equation_10_27`; solved: `equation_10_25_solved` |
| (10.28), p. 352 | `g_a = [L/α − (σ−1)ρ]/σ`, `> 0` iff `L/α > (σ−1)ρ` | `equation_10_28`, `equation_10_28_pos`, `varietyGrowth_production_labour_pos` |
| p. 352 | `ẏ/y = g_a/(σ−1)` | `varietyGrowth_output_growth`, `varietyGrowth_output_rate` |
| (non-vacuity of (10.23)–(10.28)) | the BGP satisfies `V = αw/N` and (10.25) | `varietyGrowthValue_exp`, `varietyGrowth_bgp_value`, `varietyGrowth_bgp`; the BGP in levels: `autarkyPath_bgp` |
| fn 15, p. 352 | welfare not maximised (Problem 10.4) | not formalised here: Problem 10.4 is the other agent's |
| (10.29), p. 353 | log-CES utility over the two final goods, elasticity η > 1 | `spilloverUtility` |
| (10.30), p. 353 | CES demands `y = (p_y/P)^{−η}(E/P)`, same for y*; they exhaust and maximise | `spilloverDemand`, `spilloverDemand_eq_border`, `equation_10_30` |
| (10.31), p. 353 | CES price index `P = [p_y^{1−η} + p_y*^{1−η}]^{1/(1−η)}` | `spilloverPriceIndex`, `spilloverPriceIndex_eq_border`, `spilloverPriceIndex_pos` |
| p. 353 | `U(y, y*) = ln(E/P)` at the demands | `equation_10_29_logRealExpenditure` |
| p. 353 | with E = 1 the real interest rate is ρ in both countries | uses (10.20) = Problem 10.3 (`problem_10_3`); the normalisation itself is narrative; without spillovers `E ≡ E₀` gives `Ṙ = ρ`: `noSpillover_rate_of_expenditure` |
| (10.32), p. 353 | "blown-up autarky": integrated world with spillovers grows at `[(L+L*)/α − (σ−1)ρ]/σ` | `equation_10_32` (from national full employment + world arbitrage), `spillover_steadyState_iff`, `spilloverGrowthRate` |
| pp. 353–354 | scale effect: g_w exceeds the autarky rates; growth positive iff L/α > (σ−1)ρ | `spillover_scaleEffect`, `spilloverGrowthRate_pos_iff` |
| p. 354 | semi-endogenous growth: costs α/N^β, β < 1, no population growth ⇒ product development stops | `semiEndogenous_growth_tendsto_zero` (g → 0). The R&D-subsidy remarks are narrative: not formalised |
| (10.33)–(10.34), p. 354 | arbitrage conditions with nominal rate Ṙ | hypotheses `harb` of `equation_10_35` |
| (10.35), p. 355 | `g = L/(ασ) − ((σ−1)/σ)(Ṙ − ŵ)`, same abroad | `equation_10_35`; in equilibrium: `noSpillover_growthRates_solved` |
| (10.36), p. 355 | `g − g* = (L−L*)/(ασ) + ((σ−1)/σ)(ŵ − ŵ*)` | `equation_10_36`; in equilibrium: `equation_10_39_solved` |
| p. 355 | ŵ = ŵ* = 0 is inconsistent with the dynamics (no steady state) | `feenstra1996_no_steadyState` |
| p. 355 | `p_y = wσ/[(σ−1)N^{1/(σ−1)}]`, so `p̂_y = ŵ − g/(σ−1)` | `noSpilloverFinalPrice`, `noSpillover_finalPrice_hasDerivAt`, `noSpillover_hasDerivAt_rpow_mul`; solved: `noSpillover_finalPrice_hasDerivAt_solved` |
| (10.37), p. 355 | `p̂_y − p̂_y* = (ŵ − ŵ*) − (g − g*)/(σ−1)` | `equation_10_37`; in equilibrium: `equation_10_39_solved` |
| p. 356 | CES demands imply `p_y/p_y* = (y/y*)^{−1/η}`; log-differentiate | `noSpillover_priceRatio_of_demand`, `noSpillover_priceRatio_logDeriv`; solved: `noSpillover_priceRatio_logDeriv_solved` |
| p. 356 | `y = N^{1/(σ−1)}X` grows at `g/(σ−1) + X̂` | `noSpillover_output_hasDerivAt`; solved: `noSpillover_output_hasDerivAt_solved` |
| (10.38), p. 356 | `p̂_y − p̂_y* = −(1/η)[(g−g*)/(σ−1) + X̂ − X̂*]` | `equation_10_38`; in equilibrium: `equation_10_39_solved` |
| (10.39), p. 356 | `g − g* = Δ(L−L*)/(ασ) − Δ((σ−1)/(ησ))(X̂ − X̂*)` | `equation_10_39`; in equilibrium: `equation_10_39_solved` |
| (10.40), p. 356 | `Δ = [1 − (η−1)/(ησ)]⁻¹ > 1` | `feenstra1996Delta`, `equation_10_40`, `feenstra1996_denom_mem` |
| p. 356 | trade magnifies the growth gap by Δ (limit of g − g*) | `feenstra1996` (first conjunct) |
| Theorem (Feenstra 1996) (a), pp. 356–357 | `lim g = g_a` | hypothesis of `feenstra1996`. Derived in `feenstra1996_of_problem_10_5` from Problem 10.5(a) under explicit hypotheses (correction 6); an equilibrium with `L > L*` and `g → g_a` exists for all parameters: `noSpilloverEquilibrium_exists` |
| Theorem (Feenstra 1996) (b), p. 357 | `lim g* = g_a* − (Δ−1)(L−L*)/(ασ) < g_a*` | `feenstra1996`, `feenstra1996_of_problem_10_5`; instance `feenstra1996_instance`; without X̂−X̂*→0: `feenstra1996_without_hypothesis_false`; for the equilibrium in levels: `feenstra1996_solved`; with existence of the equilibrium for `L > L*`: `feenstra1996_exists`, `feenstra1996_exists_instance` |
| Theorem (Feenstra 1996) (c), p. 357 | `lim(ŵ − ŵ*) > 0`, `lim(p̂_y − p̂_y*) < 0` | `feenstra1996` (explicit limits `Δ(1−1/η)A/(σ−1)` and `−ΔA/(η(σ−1))`); for the equilibrium in levels: `feenstra1996_solved`; with existence of the equilibrium for `L > L*`: `feenstra1996_exists`, `feenstra1996_exists_instance` |
| p. 357, fn 18 | welfare / price-index comparison η vs σ+1 (inputs not traded, w* = 1) | made precise at the level of asymptotic growth rates: `noSpillover_priceIndex_hasDerivAt`, `feenstra1996_priceIndex_tendsto`, `feenstra1996_footnote18`, `feenstra1996_priceIndex_instance`. The direction comes out reversed: correction 7; index growth solved: `noSpillover_priceIndex_hasDerivAt_solved`; `w* ≡ 1` makes `R` differentiable: `noSpillover_rate_of_foreignWage` |
| pp. 357–358 | with traded inputs the small country gains for t large | not formalised: stated without derivation, and it needs level dynamics the text does not give |
| p. 358 | positive spillovers raise innovation in both countries (GH 1991 ch. 9; Rivera-Batiz–Romer) | not formalised: results cited from other works |
| pp. 358–363 | size, convergence, spillover evidence | not formalised: empirical |
| (10.41), p. 363 | nonsymmetric CES production function | `varietyOutput` |
| (10.42), p. 363 | dual unit-cost function with `b_i = a_i^σ` | `varietyUnitCost`, `equation_10_42` (duality: max output Y/c, attained by the Shephard bundle), `varietyUnitCost_univ` (= Ch. 5 `borderPriceIndex`) |
| p. 363 | cost-minimising purchases `x_i = y ∂c/∂p_i` | `varietyUnitCost_hasDerivAt` (Shephard's lemma), `varietyDemand_scaled` |
| Theorem (Sato 1976; Vartia 1976), (10.43)–(10.44), p. 364 | `c(p_t,I)/c(p_{t−1},I) = ∏(p_it/p_it−1)^{w_i}` with log-mean weights | `satoVartia`, `satoVartia_of_scaled`, `satoVartiaIndex`, `satoVartiaWeight`, `varietyShare`, `varietyShare_of_scaled`, `satoVartia_weighted_logShare`; instance `satoVartia_instance` |
| p. 364 | log mean lies between the two shares; weights sum to one | `satoVartiaLogMean`, `satoVartiaLogMean_mem_Icc`, `satoVartiaLogMean_mul_log_sub`, `satoVartiaLogMean_pos`, `satoVartiaLogMean_comm`, `satoVartiaLogMean_self`, `satoVartiaWeight_sum` |
| Theorem (Feenstra 1994), (10.45), p. 364 | `c(p_t,I_t)/c(p_{t−1},I_{t−1}) = (λ_t/λ_{t−1})^{1/(σ−1)} P_SV` | `feenstra1994`, `varietyUnitCost_eq_mul_lambda`, `feenstra1994_fixed`; instance `feenstra1994_instance` |
| (10.46), p. 365 | `λ_τ(I)` and its form "1 − new-goods share" | `varietyLambda`, `varietyLambda_eq_one_sub`, `varietyLambda_of_scaled`, `varietyLambda_pos`, `varietyLambda_le_one` |
| p. 365 | a lower λ_t cuts unit costs more when σ is lower | `feenstra1994_correction_lowerSigma` |
| (10.47), p. 365 | dual TFP = ln P_SV − ln(unit-cost ratio) | `varietyTFP` |
| (10.48), p. 365 | `TFP = (σ−1)⁻¹ ln(λ_{t−1}/λ_t)`, positive when variety grows | `equation_10_48`, `varietyTFP_nonneg`, `feenstra1994_instance` (TFP = ln 2) |
| pp. 365–366 | Korea/Taiwan, Funke–Ruhwedel, Hummels–Klenow, Schott | not formalised: empirical |
| Conclusions, pp. 366–367 | summary | not formalised: narrative |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 10.1(a), p. 368 | `ŵ > Â₁ > 0 > r̂` | `problem_10_1_a` (from Ch. 1 `equation_1_13`) |
| Problem 10.1(b), p. 368 | `ŷ₁ > Â₁ > 0 > ŷ₂` (needs σ > 0) | `problem_10_1_b_cramer`, `problem_10_1_b_weak`, `problem_10_1_b`, `problem_10_1_b_needs_substitution` |
| Problem 10.1(c), p. 368 | Lerner diagram | not formalised: graphical |
| Problem 10.2 setup, p. 368 | `ln yᵢ = ln sᵢ + ln G − ln pᵢ`; share and ln G derivatives | `problem_10_2_log_output`, `translogOwnPath`, `problem_10_2_share_hasDerivAt`, `problem_10_2_logG_hasDerivAt` |
| Problem 10.2(a), p. 368 | `∂ln yᵢ/∂ln pᵢ = γᵢᵢ/sᵢ + sᵢ − 1`, > 0 iff `γᵢᵢ > sᵢ(1−sᵢ)` | `problem_10_2_a`, `problem_10_2_a_pos_iff` |
| Problem 10.2(b), p. 368 | `∂ln yᵢ/∂ln Aᵢ` = (a) + 1 > 1 | `problem_10_2_b`, `problem_10_2_b_gt_one`, `problem_10_2_instance` |
| Problem 10.3, pp. 368–369 | pointwise maximisation of the Lagrangian gives (10.20) | `problem_10_3_pointwise` (unique maximiser `E = e^{R−ρτ}/λ`), `problem_10_3` (`Ė/E = Ṙ − ρ`) |
| Problem 10.4, p. 369 | planner's optimum `g^{opt} = L/α − (σ−1)ρ > g_a` | `problem104Welfare`, `problem_10_4_integral` (the integral, via Mathlib's Gamma integral), `problem_10_4_foc`, `problem_10_4` (unique maximiser, `= σ g_a`, `> g_a` iff `g_a > 0`) |
| Problem 10.5 (setup), pp. 369–370 | `ṡ/s = ŵ − αġ/(L−αg) − (Ṙ−ρ)`; bracket = Ṙ − ρ; real-rate identities | `problem105Share`, `problem_10_5_share_hasDerivAt`, `problem_10_5_bracket`, `problem_10_5_realRate`; printed form refuted by `problem_10_5_printed_false` (correction 5); in equilibrium (`g` itself differentiable): `problem_10_5_share_hasDerivAt_solved` |
| Problem 10.5(a), p. 370 | s → 1 ⇒ home real rate → ρ ⇒ g → g_a | `problem_10_5_a` under the explicit hypotheses ṡ/s → 0, αġ/(L−αg) → 0 (correction 6); `problem_10_5_instance`; in equilibrium: `problem_10_5_a_solved`; an equilibrium with `L > L*` that satisfies both hypotheses exists: `noSpilloverEquilibrium_exists` |
| Problem 10.5(b), p. 370 | foreign real rate and growth limits | `problem_10_5_b`: foreign real rate → `ρ + (σ/(σ−1))(Δ−1)A > ρ`, and `ṡ*/s* + αġ*/(L*−αg*) → −(σ/(σ−1))(Δ−1)A < 0`. The foreign growth limit itself is theorem (b) |
| pp. 354–357, the equilibrium without spillovers in levels | zero profits, cumulated R&D, Euler equations and final-good markets make all paths differentiable where the cumulative interest rate is; the numeraire is free, so that condition is needed | `NoSpilloverEquilibrium`, `NoSpilloverEquilibrium.hasDerivAt`, `NoSpilloverEquilibrium.symm`, `NoSpilloverEquilibrium.production_eq`, `NoSpilloverEquilibrium.production_pos`, `NoSpilloverEquilibrium.continuousAt_production`, `noSpilloverWorldDemand`, `noSpilloverWorldDemand_eq`, `noSpilloverWorldDemand_differentiableAt`, `noSpilloverFinalPrice_pos`, `spilloverPriceIndex_comm`, `noSpillover_differentiableAt_div`, `noSpillover_euler_eq`, `noSpillover_euler`; numeraire: `VarietyEconomy.rescale`, `NoSpilloverEquilibrium.rescale`, `noSpillover_numeraire_needed`, `spilloverPriceIndex_smul`, `noSpilloverWorldDemand_smul`; instance (two equal countries) `noSpilloverEquilibrium_instance`, `spilloverDemand_equal` |
| pp. 354–357, existence of the equilibrium without spillovers for `L > L*` | for all `σ, η > 1`, `α, ρ > 0`, `L > L* > 0` and constant expenditures an equilibrium satisfying the hypotheses of the theorem exists, with innovation in both countries at every date if the two limiting growth rates are positive | `noSpilloverEquilibrium_exists`, `noSpilloverEquilibrium_exists_innovating`; reduction to three equations: `noSpilloverEquilibrium_of_reduced`, `noSpilloverOddsGrowth`, `noSpillover_restPoint`, `noSpillover_reduced_exists`; tool: `stablePath_exists`; converse of the differential form: `varietyEconomy_of_hasDerivAt`. Only for some (large) initial `N/N*`; uniqueness not proved |

