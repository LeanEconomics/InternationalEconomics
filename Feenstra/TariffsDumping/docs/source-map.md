# Source map: Feenstra Chapter 7

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 7, "Import Tariffs and Dumping", pp. 209–253. Pages are the printed pages. Lean names
are relative to `Feenstra.TariffsDumping`; names from other projects are qualified. Departures from
the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Tariff/antidumping legal background, Table 7.1, Noerr–Pennington (pp. 210–213) | narrative | not formalised: legal and empirical narrative |
| Quasi-linear consumer, fn 1, Problem 7.1 (pp. 213, 251) | non-numeraire demand independent of income, `c₀ = I − p·d(p)` | `problem_7_1`, `problem_7_1_income_free`, `problem_7_1_quasilinear` |
| (7.1) (p. 213) | `W(p,I) = Σ[Iʰ − p dʰ + Uʰ(dʰ)]`; last two terms = consumer surplus | `tariffSocialWelfare`, `tariffSocialWelfare_eq` |
| Envelope below (7.1) (p. 214) | `∂W/∂p = −Σ dʰ(p) = −d(p)` | `equation_7_1_consumer`, `equation_7_1`, `equation_7_1_quasilinear` |
| (7.2) (p. 214) | `W[p, L + tm + py − C(y)]` | `tariffWelfare`, `equation_7_2` |
| fn 2 (p. 214) | with N firms replace `C(y)` by `NC(y)`, `py` by `Npy` | not formalised: notational remark (free entry (7.26) covered with zero profits) |
| (7.3) (p. 215) | three-line decomposition of `dW/dt` | `equation_7_3`, `equation_7_3_second`, `equation_7_3_third`, `equation_7_3_tariff` |
| (7.4) (p. 216) | small country, `dW/dt = t dm/dp` | `smallCountryWelfare`, `equation_7_4`, `smallCountry_hasDerivAt_shift`; solved: `equation_7_4_solved` |
| (7.4′) (p. 216) | `dW/dt = 0` at `t = 0` | `equation_7_4_prime`; solved: `equation_7_4_prime_solved` |
| (7.5) and `dm/dp = d′ − 1/C″ < 0` (p. 216) | `d²W/dt²(0) = dm/dp < 0` | `equation_7_5`, `smallCountry_hasDerivAt_mul_zero`, `smallCountry_supply_deriv`, `smallCountry_dm_dp`, `smallCountry_dm_dp_neg`; solved: `equation_7_5_solved`, `competitiveSupply_hasDerivAt`, `competitiveSupply_exists`, `smallCountry_supply_deriv_solved`, `smallCountry_dm_dp_solved` |
| Global maximum (p. 216) | `t = 0` only critical point, global max; optimal tariff zero | `smallCountry_unique_critical`, `smallCountry_globalMax_of_deriv`, `smallCountry_globalMax`, `smallCountry_globalMax_of_local_slope_false`, `smallCountry_example`; solved: `smallCountry_unique_critical_solved`, `smallCountry_globalMaxOn_of_deriv`, `smallCountry_globalMax_solved`, `smallCountry_solved_example` |
| (7.6)–(7.7) (p. 216) | 2nd-order Taylor; `W(t) − W(0) ≈ ½t² dm/dp = ½ΔpΔm < 0` | `equation_7_6` (explicit o(t²) remainder), `equation_7_7` (exact for linear import demand) |
| Fig 7.1 (p. 217) | `−(a+b+c+d) + a + c = −(b+d)` | `figure_7_1_areas` |
| (7.7′) and example (p. 217) | DWL/(pm) = ½(t/p)²(dm/dp)(p/m); 10%, ε = 2 ⇒ 1% | `equation_7_7_prime`, `equation_7_7_prime_example` |
| Varieties, quotas remarks (pp. 217–218) | DWL may exceed (7.7) | not formalised: narrative / other chapters |
| (7.8) (p. 218) | large country, `dW/dt = t (dm/dp)(dp/dt) − m dp*/dt` | `largeCountryWelfare`, `equation_7_8`; solved: `largeCountry_welfare_hasDerivAt`, `equation_7_8_solved` |
| Fig 7.2 argument (p. 218) | upward export supply ⇒ `dp*/dt < 0`, `dp/dt < 1` | `largeCountry_foreignPrice_deriv`, `largeCountry_foreignPrice_falls`; solved: `largeCountryPath_hasDerivAt`, `largeCountryPath_exists`, `largeCountry_foreignPrice_deriv_solved` |
| (7.9) (p. 219) | `dW/dt(0) = −m dp*/dt > 0`; a small tariff raises welfare | `equation_7_9`, `tariff_small_gain_of_deriv_pos`, `largeCountry_small_tariff_gain`, `largeCountry_example`; solved: `largeCountry_small_tariff_gain_solved`, `largeCountry_small_tariff_gain_exists`, `largeCountry_solved_example` |
| Fig 7.2 areas (p. 219) | `−(a+b+c+d) + a + (c+e) = e − (b+d)` | `figure_7_2_areas` |
| "net gain negative for large tariffs" (p. 219) | qualitative | not formalised: no precise claim |
| (7.10) (p. 219) | optimal tariff FOC | `equation_7_10` |
| `m = x ⇒ (dm/dp)(dp/dt) = dx/dt` (p. 219) | totally differentiate clearing | `largeCountry_foreignPrice_deriv` (first conjunct) |
| (7.11) (p. 220) | `t*/p* = 1/ε*ₓ` | `equation_7_11` |
| (7.12) (p. 220) | `t*/p = ε_m⁻¹ (dp*/dt)/(dp/dt)`; positive if `dp*/dt < 0` | `equation_7_12`, `largeCountry_optimalTariff_pos` |
| Pass-through (p. 220, p. 221) | `dp/dt < 1 ⇔ dp*/dt < 0` | `largeCountry_passThrough_lt_one_iff`, `equation_7_17` (second conjunct) |
| "smaller pass-through, larger optimal tariff" (p. 220) | qualitative reading of (7.12) | not formalised: comparative reading with the elasticity held fixed, not a claim about equilibria |
| (7.13) (p. 221) | foreign monopoly profits | `foreignMonopolyProfit` |
| (7.14) (p. 221) | FOC `p + xp′ = C*′ + t` | `equation_7_14`, `equation_7_14_second` (π*″); solved: `monopolyPath_foc_of_isLocalMax` (maximisers solve it) |
| (7.15) (p. 221) | `dx/dt = 1/π*″ < 0` | `equation_7_15`; solved: `monopolyPath_hasDerivAt`, `monopolyPath_exists`, `equation_7_15_solved`, `equation_7_15_solved_atPoint_false` |
| (7.16) (p. 221) | `dp/dt = p′/π*″ > 0` | `equation_7_16`; solved: `equation_7_16_solved` |
| (7.17) (p. 221) | `dp/dt < 1 ⇔ p′ > π*″` | `equation_7_17` |
| (7.17′) (p. 222) | with `C*″ = 0`: `⇔ p′ + xp″ < 0`; holds for linear/concave demand | `equation_7_17_prime`, `foreignMonopoly_concave_demand` |
| Fig 7.3 (p. 222) | `−(c+d) + (c+e) = e − d` | `figure_7_3_areas`; welfare derivative `foreignMonopolyWelfare`, `foreignMonopoly_welfare_deriv`; solved: `foreignMonopoly_welfare_deriv_solved` |
| Constant elasticity (pp. 222–223) | MR flatter than demand ⇒ `dp*/dt > 0`, import subsidy | `foreignMonopoly_constElasticity_hasDerivAt`, `foreignMonopoly_constElasticity` (pass-through `1/(1−k) > 1`) |
| (7.18) (p. 223) | ad valorem profits, FOC `p + xp′ = (1+τ)C*′` | `foreignMonopolyAdValoremProfit`, `equation_7_18` |
| (7.19) (p. 223) | `p(1 − 1/η) = (1+τ)C*′` with `η = −p/(xp′)` | `foreignMonopolyElasticity`, `equation_7_19`, `equation_7_19_printed_false` (Correction 1) |
| "dx/dτ < 0, dp/dτ > 0" (p. 223) | straightforward | `foreignMonopoly_adValorem_dx`; solved: `foreignMonopoly_adValorem_dx_solved` |
| (7.19′) (p. 223) | `p* = [η/(η−1)] C*′` | `equation_7_19_prime`; solved: `monopoly_adValorem_elasticity` (from the first-order condition) |
| (7.20) (p. 223) | `dp*/dτ = −η′C*′(dx/dτ)/(η−1)²`; `< 0 ⇔ η′ < 0` | `equation_7_20`, `equation_7_20_sign`; solved: `equation_7_20_solved` |
| Theorem (Brander–Spencer) (a) (p. 223) | specific tariff, MR steeper than demand ⇒ ToT gain, welfare up | `branderSpencer_a`, `branderSpencer_a_example`; solved: `branderSpencer_a_solved`, `branderSpencer_a_exists`, `branderSpencer_a_exists_example` |
| Theorem (Brander–Spencer) (b) (p. 223) | ad valorem, `η′ < 0` ⇒ ToT gain, welfare up | `adValoremWelfare`, `adValoremWelfare_deriv`, `branderSpencer_b`, `branderSpencer_b_example`; solved: `adValoremWelfare_deriv_solved`, `branderSpencer_b_solved`, `branderSpencer_b_exists`, `branderSpencer_b_exists_example` |
| Krugman (1979) remark (p. 224) | `η′ < 0` for linear/concave demand | not formalised in general (the linear case is the instance `branderSpencer_b_example`) |
| (7.21a,b) (p. 224) | Cournot profits | `cournotForeignProfit`, `cournotHomeProfit` |
| (7.22a,b) (p. 224) | FOCs | `equation_7_22a`, `equation_7_22b` |
| SOCs, cross partials, stability (p. 224) | `π*ₓₓ, π_yy < 0`, `Δ > 0` | `cournotTariff_partials`; stability as hypothesis in `cournotTariff_comparativeStatics`, `problem_7_4_a` |
| Reaction curves, fn 3, Problem 7.3 (pp. 224–225, 251) | slopes, downward sloping conditions; home cuts foreign from above | `problem_7_3_foreign`, `problem_7_3_home`, `cournotTariff_stability_iff`; solved: `cournotReaction_hasDerivAt`, `cournotReaction_exists`, `problem_7_3_foreign_solved`, `problem_7_3_home_solved` |
| Fig 7.4 iso-profit directions (p. 225) | profits higher for smaller rival sales | not formalised: graphical (∂π/∂x = y p′ < 0 is immediate) |
| Reaction shift (p. 225) | `dx/dt = 1/π*ₓₓ < 0` "from (7.22b)" | `cournotTariff_reaction_shift` (Correction 2); solved: `cournotTariff_reaction_shift_solved` |
| C → D (p. 225) | x falls, y rises, home profits rise | `cournotTariff_totalDiff`, `cournotTariff_comparativeStatics`, `problem_7_4_a`, `problem_7_4_b`; solved: `cournotPath_hasDerivAt`, `cournotPath_exists`, `cournotTariff_totalDiff_solved`, `cournotTariff_totalDiff_exists`, `cournotTariff_totalDiff_exists_example`, `cournotConstMC_hasDerivAt`, `cournotConstMC_exists` |
| (7.23) (p. 225) | summed FOC | `equation_7_23` |
| (7.24a) (p. 225) | `dz/dt = 1/(3p′ + zp″)` | `equation_7_24a`, `problem_7_4_a_constMC` (same from the 2×2 system); solved: `cournotIndustry_hasDerivAt`, `equation_7_24a_solved` |
| (7.24b) (p. 226) | `dp/dt = p′/(3p′ + zp″)` | `equation_7_24b`; solved: `equation_7_24b_solved` |
| (7.25) (p. 226) | `dp/dt < 1 ⇔ 2p′ + zp″ < 0` | `equation_7_25` |
| Constant elasticity satisfies (7.25) (p. 226) | `mr′ = p′(1 − 1/η) < 0` | `cournotTariff_constElasticity` |
| (7.3′) (p. 227) | `dW/dt = t dx/dt − x dp*/dt + [p − C′] dy/dt` | `cournotWelfare`, `equation_7_3_prime`; solved: `equation_7_3_prime_solved` |
| Welfare conclusion (p. 227) | optimal tariff positive (small tariff raises W) | `cournotTariff_small_tariff_gain`, `cournotTariff_example` (Correction 3 on wording); solved: `cournotTariff_small_tariff_gain_solved`, `cournotTariff_small_tariff_gain_exists`, `cournotTariff_small_tariff_gain_exists_example` |
| fn 4, perceived MR (p. 227) | `dy/dt > 0` if `p′ + yp″ < 0`; home firm's perceived MR steeper than demand; weaker than (7.17′) | `problem_7_4_a`, `cournotTariff_perceivedMR`, `cournotTariff_perceivedMR_weaker` (Correction 4) |
| fn 5 (p. 227) | last term of (7.3′) can be negative while profits rise | `cournotTariff_lastTerm_sign_example` |
| (7.26) (p. 228) | free entry: `dW/dt = −d p′ + m + t dm/dt` | `freeEntryWelfare`, `equation_7_26` |
| Free-entry criterion (p. 228) | small tariff raises W iff `dp/dt < m/d(p)`; `dp/dt < 1` not sufficient | `freeEntry_small_tariff_iff`, `freeEntry_passThrough_lt_one_not_sufficient` |
| 50–75% pass-through estimates (p. 228) | empirical | not formalised: empirical |
| Bertrand setup (p. 228) | imperfect substitutes; demands `d(p,q,I)`, `d*(p,q,I)` HD0 | hypotheses of `problem_7_5_*`, `problem_7_7_a` |
| (7.27a,b) (p. 229) | foreign and home profits | `bertrandForeignProfit`, `bertrandHomeProfit` |
| (7.28a,b) (p. 229) | FOCs `p(1−1/η*) = (1+τ)C*′`, `q(1−1/η) = C′` | `equation_7_28a`, `equation_7_28b` |
| SOCs and stability (p. 229) | `π*_pp, π_qq < 0`; `π_qqπ*_pp − π_qpπ*_pq > 0` (printed with `π*_pp`) | `bertrand_stability_iff`, `bertrand_stability_printed_false` (Correction 5) |
| Reaction curves `r*(q,τ)`, `r(p)`, Fig 7.6 (p. 229) | intersection is equilibrium B | used as differentiable paths in `problem_7_6_*`; solved: `bertrandReaction_hasDerivAt` |
| Iso-profit directions, Fig 7.6 (p. 229) | profits rise with rival's price | not formalised: graphical |
| Unit income elasticity ⇒ `η*(p/q)`, `η(q/p)`, fn 6 (p. 229) | elasticities depend on the price ratio | `problem_7_5_c`, `problem_7_5_c_income_free` |
| `η*′ > 0`, `η′ > 0` ⇒ upward reaction curves, dampened, fn 7 (pp. 229–230) | elasticities in (0,1) | `problem_7_6_a_foreign`, `problem_7_6_a_home`, `bertrand_reaction_slope_sign`; solved: `bertrand_reaction_slope_sign_solved` |
| Tariff shifts `R*` right (p. 230, Fig 7.7) | `∂ ln r*/∂ ln(1+τ) ∈ (0,1)` | `problem_7_6_b`; solved: `problem_7_6_b_solved` |
| fn 8 (p. 230) | `(dp/dτ)(1+τ)/p = 1 + (dp*/dτ)(1+τ)/p*`; pass-through `< 1 ⇒ dp*/dτ < 0` | `bertrand_footnote_8`; solved: `bertrand_footnote_8_solved` |
| Pass-through < 1 under `η*′, η′ > 0` (pp. 230–232) | terms-of-trade gain | `problem_7_6_c`, `bertrand_hat_solution`, `bertrand_tariff_termsOfTrade`, `bertrand_tariff_example`; solved: `bertrandPath_hasDerivAt`, `bertrandPath_exists`, `bertrand_tariff_termsOfTrade_solved` |
| "less convex than constant elasticity" (p. 231) | qualitative | not formalised: no precise statement |
| (7.29) (p. 231) | `p*(1 − 1/η*) = C*′` | `equation_7_29` |
| (7.30) (p. 231) | `dp*/dτ = −[p*η*′/(η*(η*−1))] d(p/q)/dτ` | `equation_7_30`; solved: `equation_7_30_solved` |
| D below the ray through B (p. 232) | `p/q` rises | `bertrand_tariff_termsOfTrade` (5th conjunct) (Correction 6); solved: `bertrand_tariff_termsOfTrade_solved` |
| (7.31) (p. 232) | `dW/dτ = τp* dx/dτ − x dp*/dτ + [q − C′] dy/dτ` | `bertrandWelfare`, `equation_7_31`; solved: `equation_7_31_solved` |
| Welfare at small τ (p. 232) | first term vanishes, ToT gain positive | `bertrand_small_tariff_gain`; solved: `bertrand_small_tariff_gain_solved`, `bertrand_small_tariff_gain_exists`, `bertrand_ces_example` |
| fn 9 (p. 232) | `dy > 0` iff home reaction elasticity `< (η−1)/η` | `bertrand_footnote_9`, `problem_7_7_b` |
| Expenditure not constant, fn 10 (pp. 232–233) | output may fall | not formalised: narrative (other models) |
| Constant elasticity ⇒ optimal tariff zero; decreasing ⇒ subsidy (p. 233) | | `bertrand_constElasticity_noTermsOfTrade` (no ToT effect, `dp*/dτ = 0`); the optimal-tariff claim is not formalised, because it ignores the output term (7.31); solved: `bertrand_constElasticity_noTermsOfTrade_solved` |
| Trucks/motorcycles history, Section 201 (pp. 233–235) | narrative | not formalised |
| (7.32) (p. 236) | `p(1 − 1/η*) = (1+τ)ec*` | `trucksPricingFOC`, `equation_7_32` |
| fn 14, `η*(p,q,I)` HD0 (p. 236) | | hypothesis of `equation_7_33` (proved in `problem_7_5_b`) |
| (7.33) (p. 236) | `p = φ[(1+τ)ec*, q, I]`, HD1 | `equation_7_33`, `equation_7_33_product`, `trucks_constElasticity_example` |
| (7.34) (p. 236) | log-linear regression | `trucksPriceFn`, `trucks_log_priceFn`, `trucksLogPrice`, `equation_7_34` |
| (7.35a) (p. 237) | `Σβᵢ = β` | `equation_7_35a` |
| Unit income elasticity ⇒ `δ = 0` (p. 237) | | `trucks_price_income_free`, `trucks_income_free_delta_zero` |
| (7.35b) (p. 237) | `Σβᵢ + Σγⱼ + δ = 1` ⇔ HD1 | `equation_7_35b` |
| Table 7.2, estimates 0.58, 12%/9% (pp. 237–238) | empirical | not formalised |
| Motorcycles, infant industry, dumping narrative (pp. 239–241) | narrative | not formalised |
| (7.36) (p. 242) | profit of a home firm | `reciprocalDumpingProfit` |
| (7.37a,b) (p. 242) | FOCs | `equation_7_37a`, `equation_7_37b` |
| Equal c.i.f. prices ⇒ reciprocal dumping (p. 242) | Brander–Krugman | `reciprocalDumping_equal_prices` |
| (7.38) and elasticity definitions (p. 243) | `p(1 − (y/z)/η) = c` | `reciprocalDumpingElasticity`, `equation_7_38`, `equation_7_38_printed_false` (Correction 7) |
| (7.39) (p. 243) | foreign firms' FOCs | `equation_7_38` (same identity, for `x`, `x*` and `cT`, `c`) |
| (7.40) (p. 243) | shares add to one | `equation_7_40` |
| (7.40′) (p. 243) | matrix form | `equation_7_40_prime` |
| (7.41) (p. 243) | inverse, `N`, `N*` | `equation_7_41`, `equation_7_41_matrix` |
| local > imports ⇒ `D > 0` (p. 243) | | `reciprocalDumping_share`, `reciprocalDumping_local_gt_import`, `reciprocalDumping_D_pos` |
| (7.42a,b) (p. 244) | `N = (η/D)(cT/p − c/p*) > 0 ⇔ p/T < p*`; `N*` likewise | `equation_7_42a`, `equation_7_42b` |
| Theorem (Weinstein 1992; Feenstra, Markusen, Rose 1998) (p. 244) | reciprocal dumping | `reciprocalDumping_weinstein`, `reciprocalDumping_example` |
| Weinstein's general case, without `η = η*` (p. 244) | | not formalised: the book only cites it |
| N* grows: `N = 0`, still `p*/T < p` (p. 244) | unilateral dumping | `reciprocalDumping_unilateral` |
| Fig 7.8, fixed number of firms: welfare ambiguous (p. 245) | | not formalised: an ambiguity claim, illustrated by a figure |
| fn 19 (p. 245) | `cη/(η−1) > cT ⇔ η < T/(T−1)` | `reciprocalDumping_footnote_19` |
| Free entry: welfare rises iff price falls (p. 246) | `W(p, L)` | `reciprocalDumping_freeEntry_welfare` |
| "prices unambiguously fall" with free entry (p. 246) | Brander–Krugman claim | not formalised: the book asserts it without a model or proof |
| Initial investigation (p. 247) | duty `1+τ₂ = p*/(p₁/T) > 1`; any price rise is a welfare loss | `antidumpingDuty`, `antidumping_lessThanFairValue`, `antidumping_initial_investigation_loss` |
| Withdrawal of cases (pp. 247–248) | empirical / narrative | not formalised |
| Continuing investigations (p. 248) | `1+τ₃ = (1+τ₂)[p*/(p₂/T)]`; `= 1+τ₂` if `p* = p₂/T` | `antidumping_continuation` |
| (7.43) (p. 248) | `p₂/[T(1+τ₂)] ≥ p* ⇔ p₂ ≥ p*T(1+τ₂) > p₁(1+τ₂)` | `equation_7_43` |
| `p₂/p₁ > 1+τ₂` (p. 248) | more than complete pass-through | `antidumping_overshifting` |
| Pass-through > 1 ⇒ `dp*/dt > 0`; fails (7.26) criterion (p. 249) | welfare loss with free entry | `antidumping_passThrough_gt_one`, `antidumping_freeEntry_loss` |
| Conclusions (pp. 249–251) | narrative | not formalised |
| Empirical Exercises 7.1, 7.2 (p. 253) | STATA replication | not formalised: empirical |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 7.2 (p. 251) | linear demand, constant MC: `t* = (a−c)/3` | `problem_7_2` (FOC, pass-through ½, (7.12) ⇔ `t = (a−c)/3`), `problem_7_2_welfare_max` (global max) |
| Problem 7.4 (a), (b) (p. 251) | `dy/dt > 0` if `p′ + yp″ < 0`; home profits rise | `problem_7_4_a`, `problem_7_4_a_constMC`, `problem_7_4_b`; solved: `problem_7_4_b_constMC_solved`, `problem_7_4_b_solved` |
| Problem 7.5(a) (p. 252) | derivative of HD-α is HD-(α−1) | `problem_7_5_a` (Fréchet), `problem_7_5_b_partial` (partial); `bertrand_euler` |
| Problem 7.5(b) (p. 252) | `d_q` HD(−1); `η` HD0 | `bertrandOwnElasticity`, `problem_7_5_b_partial`, `problem_7_5_b` |
| Problem 7.5(c) (p. 252) | `d = φ(p,q)I`: `η` independent of `I`, function of `q/p` | `problem_7_5_c_income_free`, `problem_7_5_c`, `bertrand_demand_example` |
| Problem 7.6(a) (p. 252) | reaction curves upward, elasticities < 1 | `problem_7_6_a_foreign`, `problem_7_6_a_home`; solved: `problem_7_6_a_foreign_solved`, `problem_7_6_a_home_solved` |
| Problem 7.6(b) (p. 252) | elasticity of `r*` w.r.t. τ | `problem_7_6_b` (w.r.t. `1+τ`: `A*/(A*+B*)`); solved: `problem_7_6_b_solved` |
| Problem 7.6(c) (p. 252) | total changes in `p`, `q` | `problem_7_6_c`; solved: `problem_7_6_c_solved` |
| Problem 7.7(a) (p. 252) | `d_q q + d_p p + d_I I = 0`; `d_p p/d = η − 1` | `problem_7_7_a` |
| Problem 7.7(b) (p. 252) | output rises iff `qη′/(pη) < (η−1)²` | `problem_7_7_b`; solved: `problem_7_7_b_solved` |
| Problem 7.8 (p. 252) | foreign profits fall | `problem_7_8`; solved: `problem_7_8_solved`, `bertrand_ces_example` |
| Problem 7.9, (7.44) (pp. 252–253) | FOC; threat raises `p₁` | `antidumpingThreatObjective`, `problem_7_9_foc`, `problem_7_9_marginal_profit`, `problem_7_9_price_rises` (fixed `q₁`), `problem_7_9_equilibrium` (Bertrand equilibrium, linearised), `problem_7_9_example` |
| Solution paths of the first-order and market-clearing conditions (pp. 215–233) | the book differentiates solutions without comment; continuity from strict monotonicity, existence from the intermediate value theorem | `monotonePath_continuousAt`, `antitonePath_continuousAt`, `monotonePath_exists`, `antitonePath_exists`, `separableMonotonePath_exists`, `separableAntitonePath_exists`, `bertrand_ratio_strictMonoOn`, `bertrand_ratio_hasDerivAt`; hypotheses `SmoothDemandOn`, `CompetitiveHome`, `ElasticDemandOn` with instances `smoothDemandOn_linear`, `smoothDemandOn_constElasticity`, `competitiveHome_example`, `elasticDemandOn_ces` |

