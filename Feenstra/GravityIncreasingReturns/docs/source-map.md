# Source map: Feenstra Chapter 5

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 5, "Increasing Returns and the Gravity Equation", pp. 137–173. Pages are the printed
pages. Lean names are relative to `Feenstra.GravityIncreasingReturns`; names from other projects are
qualified. Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| (5.1), p. 138 | `U = Σ v(cᵢ)`, budget `w = Σ pᵢcᵢ` | `krugmanUtility`, `krugmanLagrangian` |
| (5.2), p. 138 | FOC `v'(cᵢ) = λpᵢ` | `equation_5_2` (interior local max of the Lagrangian in `cᵢ`); the FOC solution is the unique maximiser at fixed λ: `krugmanDemand_exists` |
| (5.3), p. 138 | λ fixed (large-N approximation) ⇒ `dc/dp = λ/v'' < 0` | `equation_5_3` (λ constant is an explicit hypothesis `∀ q, v'(c q) = λ q`); differentiability of demand proved: `equation_5_3_solved`, existence `krugmanDemand_exists`, instance `krugmanDemand_linear_example`; lemmas `solvedPath_inverse`, `solvedPath_hasDerivAt` |
| (5.4), p. 138 | `η = −(dc/dp)(p/c) = −v'/(cv'') > 0` | `equation_5_4`, `krugmanElasticity`; differentiability of demand proved: `equation_5_4_solved` |
| p. 139 "reader should verify" | `dη/dc < 0` for linear demand | `krugman_linearDemand_elasticity_strictAnti`, `krugman_linearDemand_below_threshold` |
| p. 139 "less convex than constant elasticity" | `η' < 0` ⇔ `v''' <` the constant-elasticity value at the same level and slope | `krugmanElasticity_hasDerivAt`, `krugmanElasticity_deriv_neg_iff`, `krugmanCurvatureThreshold`, `krugman_constElasticity_at_threshold` |
| (5.5), p. 139 | labour `α + βy`; AC, MC | used in (5.7)–(5.9), (5.11) |
| (5.6), p. 139 | MR = MC ⇔ `p/w = βη/(η−1)` | `equation_5_6`, `krugmanPP` |
| (5.7), p. 140 | P = AC ⇔ `p/w = α/(Lc) + β` | `equation_5_7`, `krugmanZZ` |
| p. 140, Fig. 5.2 | PP increasing (η' < 0), ZZ decreasing; one equilibrium | `krugmanPP_strictMonoOn`, `krugmanZZ_strictAntiOn`, `krugman_equilibrium_unique`, `krugman_equilibrium_exists` (IVT, explicit sign change and continuity); PP = ZZ solved for L: `krugman_equilibrium_iff_labour`, `krugman_labour_hasDerivAt`; the equilibrium as a differentiable function of L: `krugman_equilibrium_path_exists` |
| (5.8), p. 140 | full employment `L = N(α + βLc)` | `equation_5_8` |
| (5.9), p. 140 | `N = 1/(α/L + βc)` | `equation_5_9` |
| p. 141 | trade = larger L: ZZ shifts down; c and p/w fall; y rises; per-country N falls; world N rises | `krugmanZZ_shift_down`, `krugman_trade_effects`, `krugman_trade_doubling` (two identical countries = 2L); as derivatives, with differentiability proved: `krugman_equilibrium_solved`, and from the curvature of `v`: `krugman_equilibrium_preferences_solved` |
| (non-vacuity) | linear-demand instance, L = 3 → 15 | `krugman_linear_example`, `krugman_linear_example_trade`; the path c(L) = (√(1+L) − 1)/L: `krugman_equilibrium_linear_example` |
| (5.10), p. 143 | CES `Σ c^{(σ−1)/σ}`: η = σ; markup `p/(βw) = σ/(σ−1)` | `equation_5_10_derivs`, `equation_5_10_elasticity`, `equation_5_10_markup_PP`, `equation_5_10_markup` (from Tirole `eq_7_19`) |
| (5.11), p. 144 | `π = w(βy/(σ−1) − α)` | `equation_5_11` |
| (5.12), p. 144 | zero profit ⇔ `y = (σ−1)α/β` | `equation_5_12` (from Tirole `eq_7_20`) |
| p. 144 | `N = L/(α+βy)` does not depend on trade; varieties consumed rise | `ces_no_scale_no_selection` |
| p. 144 | CES is homothetic, "will not hold for any other choice of v" | `ces_homothetic`; correction: `ces_log_homothetic`, `ces_log_not_power`, `ces_homotheticOnly_printed_false` |
| fn 5–7, p. 143–144 | pointers to Problems 5.2, 5.4; Melitz/Yeaple | not formalised: pointers and citations |
| (5.13), p. 145 | `Xₖⁱʲ = sʲ yₖⁱ` from identical homothetic demand, specialisation, balanced trade | `equation_5_13`, `gravity_demand_exists`, `gravityGDP`, `gravityWorldGDP`, `gravityShare`, `gravity_shares_sum` |
| (5.14), p. 145 | `Xⁱʲ = sʲYⁱ = YⁱYʲ/Yʷ = sʲsⁱYʷ = Xʲⁱ` | `equation_5_14`, `gravityExports` |
| (5.15), p. 145 | `Xⁱʲ + Xʲⁱ = (2/Yʷ)YⁱYʲ` | `equation_5_15` |
| (5.16), p. 146 | `= 2sⁱsʲYʷ` | `equation_5_16` |
| p. 146 derivation | `(Xⁱʲ+Xʲⁱ)/Yᴬ = 2sⁱᴬsʲᴬsᴬ`, `2sⁱᴬsʲᴬ = 1 − (sⁱᴬ)² − (sʲᴬ)²` | `helpman_two_country` |
| Helpman theorem (5.17), p. 146 | volume of trade in A / GDPᴬ = `sᴬ(1 − Σ(sⁱᴬ)²)`, any finite region | `helpman_equation_5_17`, `helpman_offDiagonal_sum`, `helpman_equation_5_17_gravity` |
| p. 147 | dispersion index max `1 − 1/N` exactly at equal shares | `helpmanDispersion`, `helpmanDispersion_eq`, `helpmanDispersion_le`, `helpmanDispersion_eq_max_iff` |
| p. 147 | index → 0 as one share → 1 | `helpmanDispersion_bounds`, `helpmanDispersion_tendsto_zero` |
| (5.18), p. 147 | log form for a pair | `helpman_equation_5_18` |
| (5.19), Table 5.1, pp. 147–149 | Debaere regressions | not formalised: empirical |
| (5.20), Table 5.2, pp. 149–151 | McCallum regression; border effects 22, 16.4, 15.7 | not formalised: empirical (regression specification and estimates) |
| p. 151 example | Canada: ×5.5, ×½, relative 11; US: 19/9 "slightly more than 2" | `border_example_canada`, `border_example_us`; correction: `border_example_sizes`, `border_example_ten_printed_false`, `border_example_ten_exact` |
| p. 152 | iceberg `pⁱʲ = Tⁱʲpⁱ`, `Tⁱⁱ = 1`, `T ≥ 1` | `border_iceberg`, `border_exports_strictAnti_cost` |
| (5.21)–(5.22), pp. 152–153 | equal consumption within a source ⇒ `Uʲ = Σ Nⁱ(cⁱʲ)^{(σ−1)/σ}` | `border_equation_5_22` |
| (5.23), p. 153 | budget `Yʲ = Σ Nⁱpⁱʲcⁱʲ` | `border_demand_budget` |
| (5.24), p. 153 | CES demand maximises (5.22) subject to (5.23) | `equation_5_24`, `borderDemand` (C-country version of O&R `CESIndex`, via `ces_rpow_le_tangent`) |
| (5.25), p. 153 | price index; utility = `(Y/P)^ρ` | `borderPriceIndex`, `borderPriceIndex_pos`, `borderPriceIndex_rpow`, `border_weights_sum`, `equation_5_25` |
| (5.26), p. 153 | `Xⁱʲ = NⁱYʲ(pⁱʲ/Pʲ)^{1−σ}` | `equation_5_26`, `border_value_identity`, `border_imports_sum` |
| p. 154, `Yⁱ = Nⁱpⁱȳ` | GDP with fixed firm output (5.12) | hypothesis `Nⁱ = Yⁱ/(pⁱȳ)` in (5.26′) |
| (5.26′), p. 154 | `Xⁱʲ = (YⁱYʲ/(pⁱȳ))(pⁱʲ/Pʲ)^{1−σ} = (YⁱYʲ/((pⁱ)^σȳ))(Tⁱʲ/Pʲ)^{1−σ}` | `equation_5_26_prime`, `equation_5_26_prime_demand` (CES system), `priceIndex_rpow_split` |
| (5.27), p. 154 | log first differences | `priceIndex_log_form`, `equation_5_27` |
| (5.27′), p. 154 | `YⁱYʲ = (Yⁱ+Yʲ)²sⁱsʲ`; Δ-form with `2Δln(Yⁱ+Yʲ) + Δln(sⁱsʲ)` | `priceIndex_product_decomp`, `equation_5_27_prime` |
| p. 154 | `sⁱ+sʲ = 1 ⇒ sⁱsʲ = [1−(sⁱ)²−(sʲ)²]/2`, equal to Helpman's index /2 | `priceIndex_shares_identity`, `priceIndex_shares_dispersion` |
| (5.28), pp. 154–155 | Baier–Bergstrand regression, 150/100/38/12% accounting | not formalised: empirical |
| fn 9–10, pp. 155–156 | real vs nominal, price-index base periods | not formalised: narrative |
| (5.29), p. 156 | `ln Tⁱʲ = τⁱʲ + ρ ln dⁱʲ + εⁱʲ` | `avwTradeCost`, `equation_5_29` |
| (5.30), p. 156 | `yⁱ = ΣⱼcⁱʲTⁱʲ` ⇒ `pⁱyⁱ = Σⱼpⁱʲcⁱʲ` | `equation_5_30` |
| (5.31)–(5.32), p. 157 | AvW prices and the multilateral-resistance system | `avwPrice`, `avwSystem`, `avw_cif_rpow` |
| AvW proof, step 1, p. 157 | (5.31) in (5.25) gives `Pʲ = P̃ʲ` | `avw_priceIndex` (no symmetry needed) |
| (5.33), p. 157 | `Nⁱpⁱyⁱ = NⁱΣⱼ(pⁱTⁱʲ/Pʲ)^{1−σ}Yʲ` | `equation_5_33` |
| (5.34), p. 157 | `Yⁱ = sⁱΣⱼ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ}Yʲ` | `equation_5_34` |
| AvW proof, last step, p. 157 | (5.34) ⇒ (5.32) under `T` symmetric | `avw_divide_step`; correction: `avw_summing_step_printed_false` |
| **Anderson–van Wincoop theorem**, p. 157 | symmetric `T`, `P̃` solves (5.32) ⇒ (5.31) solves (5.25) and (5.30) | `andersonVanWincoop`; non-vacuity: `andersonVanWincoop_exists` |
| (5.35), p. 157 | `Xⁱʲ = sⁱYʲ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = (YⁱYʲ/Yʷ)(⋯)` | `equation_5_35`, `avw_rpow_div_mul`, `avw_rpow_inj` |
| p. 157 (assumed) | (5.32) has a solution | `multilateral_exists` (Brouwer), `multilateral_exists_x`, `multilateralMap`, `multilateral_system_iff`, `multilateral_bounds` |
| (added) | the solution of (5.32) is unique | `multilateral_unique`, `multilateral_unique_x` |
| fn 11, p. 158 | weighted average `Σᵢ sⁱ(Tⁱʲ/(P̃ⁱP̃ʲ))^{1−σ} = 1` | `avw_footnote11_average` |
| fn 11, p. 158 | `T ≡ 1` ⇒ the solution is `P̃ ≡ 1` | `avw_footnote11_one`, `avw_footnote11_unique` |
| fn 11, p. 158 | "solution involves a normalization on the level of prices" | `multilateral_level_pinned` (see note 6) |
| (5.36), p. 158 | log-linear form with (5.29) | `equation_5_36`, `avw_log_flow` |
| (5.37), p. 159 | with `(1−σ)τ = γ(1−δ)`, `α = ρ(1−σ)` | `equation_5_37` |
| p. 159 | `exp(τ) = exp(γ/(1−σ))`, σ = 5,10,20 ⇒ 1.5, 1.2, 1.09 | not formalised: arithmetic on estimates |
| (5.38), p. 160 | with/without-border ratio `e^{γ(1−δ)}(P̃ⁱP̃ʲ)^{σ−1}/(P̄ⁱP̄ʲ)^{σ−1}` | `equation_5_38` |
| p. 160 | 4.3, 1.05, 0.41, 10.5, 2.6, 5.2 = e^{1.65} | not formalised: estimates |
| fn 12–13, p. 160 | GDPs unaffected; σ = 5 | assumptions of `equation_5_38` (same `Yⁱ`); estimates not formalised |
| (5.39), p. 161 | fixed-effects form of (5.37), `β = ln(P̃)^{σ−1}` | `equation_5_39` |
| pp. 161–163 | γ̂ = −1.55, Rose–van Wincoop, Redding–Venables | not formalised: empirical |
| p. 163 | wages one, `L = α + βy`, homogeneous numeraire | setting of `HomeMarket` |
| fn 16, p. 163 | `U = c₀^{1−φ}(Σc^{(σ−1)/σ})^{φσ/(σ−1)}` ⇒ share `φ` on differentiated goods | `homeMarket_footnote16`, `homeMarket_amgm` |
| (5.40), p. 163 | `cⁱʲ = (pⁱʲ/Pʲ)^{−σ}φLʲ/Pʲ` | `homeMarket_footnote16` (optimal bundle = `borderDemand` at `φL`); `homeMarketConsumption` |
| (5.41), p. 163 | market clearing `ȳ = Σⱼ cⁱʲTⁱʲ` with `ȳ = (σ−1)α/β` | `homeMarketEquilibrium` (with (5.40) and (5.25)); with `(Tⁱʲ)^{1−σ}` nonsingular it determines `cⁱʲ`, so the text's guess is proved: `homeMarket_consumption_fixed` (lemmas `homeMarket_shipment_eq`, `homeMarket_scale_fixed`); `equation_5_12` gives `ȳ` |
| (5.42), p. 164 | `cⁱʲ` fixed ⇒ `0 = (σ−1)P̂ʲ + L̂ʲ` | `equation_5_42` (log-derivatives along a path); differentiability of `Pʲ` proved: `equation_5_42_solved`; level form, linear in `N`: `homeMarket_equilibrium_iff`, `homeMarket_linear_iff` |
| (5.43), p. 164 | `P̂ʲ = (1/(1−σ))ΣN̂ⁱφⁱʲ`, `Σφⁱʲ = 1` | `equation_5_43`; `border_weights_sum` (G1) for the sum; from the level equations: `equation_5_43_solved`; path `N(t)` exists, unique, differentiable: `homeMarket_path_exists`; `homeMarketShare`, `homeMarketShare_eq`, `homeMarketIndexSum`, `homeMarketIndexSum_pos` |
| (5.44), p. 164 | `L̂ʲ = ΣᵢN̂ⁱφⁱʲ` | `equation_5_44`; derived from the level equations: `equation_5_44_solved` |
| p. 164 | `Φ` invertible "for example if `φⁱⁱ > φⁱʲ`" | C = 2: `homeMarket_det_pos_two`; C = 3: `homeMarket_det_pos_three`; false C ≥ 4: `homeMarket_invertible_printed_false`, `homeMarket_singular_of_four_le`, `homeMarketPhi4`, `homeMarketKer4`, `homeMarketPhi4_spec`; `Φ` invertible iff `(Tⁱʲ)^{1−σ}` is: `homeMarket_share_det_ne_zero_iff`, `homeMarketCostMatrix`; C = 2, `φⁱⁱ > φⁱʲ` derived from `T¹²T²¹ > 1`: `homeMarket_share_lt`, `homeMarket_cost_det_pos` |
| (5.45), p. 164 | 2×2 solution via adjugate | `equation_5_45` |
| (5.46), p. 165 | `|Φ| = φ¹¹ − φ¹² = φ²² − φ²¹` | `equation_5_46` |
| (5.47), p. 165 | `N̂¹ = φ²²L̂¹/(φ²²−φ²¹) > L̂¹ > 0`, `N̂² < 0` | `equation_5_47`; from the level equations: `equation_5_47_solved` |
| p. 165 | exports change in proportion to `N`; country 1 net exporter | `krugman1980`; correction: `krugman1980_netExporter_printed_false`; from primitives: `krugman1980_exports`, `krugman1980_netExporter_printed_false_solved` |
| **Krugman (1980) theorem**, p. 165 | larger market produces more products and is a net exporter | `krugman1980` (local, from symmetry), `homeMarket_eventually_lt`; instance `krugman1980_example`; from primitives: `krugman1980_solved` (local, text's version), `krugman1980_path_exists`, `krugman1980_global_solved` (any `L¹ > L²`), closed form `krugman1980_equilibrium_iff`, `krugman1980_exists_iff`, `krugman1980_linear`; instance `krugman1980_solved_example`; definitions `krugman1980Cost`, `krugman1980Equilibrium`, `krugman1980Exports`, `homeMarketExports` |
| fn 17–19, pp. 165–166 | Armington; φ may differ; Rauch classification | not formalised: narrative (fn 18 not formalised) |
| pp. 166–167 | Davis–Weinstein, Head–Ries, FMR tests | not formalised: empirical |
| p. 166 | `X̂¹² = N̂¹ > L̂¹` | `krugman1980` (exports `N¹(t)v`), `equation_5_47` |
| Conclusions, pp. 167–169 | Melitz, Yeaple, business groups | not formalised: narrative |
| Appendix (5.48), p. 170 | geometric mean of intra-Canada with/without ratios | `borderLemma_intra_prod` |
| (5.48′), p. 170 | `= (Πaⁱ)^{1/5}` (general `2/n`) | `equation_5_48_prime` |
| (5.49)–(5.49′), pp. 170–171 | US, exponent `1/15` | `equation_5_48_prime` with `n = n_U` |
| (5.50)–(5.50′), p. 171 | cross-border, `e^{γ̂}(Πb)^{1/30}(Πa)^{1/10}` | `borderLemma_cross_prod`, `equation_5_50_prime`; Canada→US identical: `borderLemma_cross_symm` |
| Appendix counting, pp. 170–171 | 90, 180, 18, 1/5; 870, 1740, 58, 1/15; 300, 1/30, 1/10 | `borderLemma_counting` |
| **Lemma**, p. 170 | geometric mean of CA and US border effects `= e^{−γ̂}` | `borderLemma`, `borderLemma_sqrt`; correction: `borderLemma_square_printed_false` |
| Empirical exercises 5.1–5.2, p. 173 | STATA regressions | not formalised: empirical |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 5.1, p. 171 | more goods at fixed income ⇒ better off | `problem_5_1_symmetric` (Jensen), `problem_5_1`, `problem_5_1_better_off` |
| Problem 5.2(a), p. 172 | `c₁/c₂ = (p₁/p₂)^{−σ}` | `problem_5_2_a` |
| Problem 5.2(b) | elasticity of substitution `σ = 1/(1−θ)` | `problem_5_2_b` |
| Problem 5.2(c) | `cᵢ = pᵢ^{−σ}I/Σpₖ^{1−σ}`, optimal | `problem_5_2_c` (from `equation_5_24`) |
| Problem 5.2(d) | own-price elasticity `−σ + (σ−1)s₁ → −σ` | `problem_5_2_d` |
| Problem 5.3, price relation | `y = (σ−1)α`, `p₁ = AC = (σ/(σ−1))c₁(w,r)` | `problem_5_3_price` (markup from `equation_5_10_markup`) |
| Problem 5.3(a) | Stolper–Samuelson survives | `problem_5_3_a` (Leontief coefficients, labour-intensive industry 1) |
| Problem 5.3(b) | Rybczynski survives for the index `N(α+y)` | `problem_5_3_b` |
| Problem 5.3, last part | fixed costs in other proportions | partial: `problem_5_3_c`, `problem_5_3_c_example` (see "not done") |
| Problem 5.4(a), p. 172 | (5.52) ⇒ homogeneous of degree one | `problem_5_4_a`, `translogB_spec`, `translog_line`, `translogLogE`, `translogB` |
| Problem 5.4(b) | `sᵢ = 1/N + Σⱼbᵢⱼ ln pⱼ` | `problem_5_4_b`, `translogShare`, `translog_single_sum` |
| Problem 5.4(c), p. 173 | `η = 1 − bᵢᵢ/sᵢ = 1 + γ(N−1)/(Nsᵢ)` | `problem_5_4_c` (at fixed income), with `translogB_spec` for `bᵢᵢ` |
| Problem 5.4(d) | markup `η/(η−1)` rises in rivals' prices | `problem_5_4_d`, `problem_5_4_d_share` |

