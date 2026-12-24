# Source map: Feenstra Chapter 1

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University
Press, 2004), Chapter 1, "Preliminaries: Two-Sector Models", pp. 1–30. Pages are the printed pages. Lean names
are relative to `Feenstra.TwoSectorModels`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Ricardian model, p. 2 | wage `pᵢ/aᵢ` in each industry; equal iff `p = a₁/a₂` | `ricardoWage`, `ricardo_wageEqual_iff` |
| Ricardian model, p. 2 | both goods produced only if `p = a₁/a₂`; `p < a₁/a₂` ⇒ only good 2, `p > a₁/a₂` ⇒ only good 1 | `ricardoPPS`, `ricardoSupply`, `ricardo_supply_of_lt`, `ricardo_supply_of_gt`, `ricardo_supply_of_eq`, `ricardo_bothProduced_iff` |
| Fig. 1.1, p. 2 | PPF intercepts `L/aᵢ`, slope `a₁/a₂`; autarky prices equal these slopes | covered by `ricardo_supply_*` (figure itself not formalised) |
| Fig. 1.2, p. 3 | stair-step world relative supply: 0 below both autarky prices, `[0, (L/a₁)/(L*/a₂*)]` at `pᵃ`, `(L/a₁)/(L*/a₂*)` between, `[·, ∞)` at `pᵃ*`, none (∞) above | `ricardoWorldRelSupply`, `ricardo_relSupply_of_lt_autarky`, `ricardo_relSupply_at_autarky`, `ricardo_relSupply_between`, `ricardo_relSupply_at_autarky_foreign`, `ricardo_relSupply_of_gt_autarky` |
| p. 3 | with positive world demand for both goods the free-trade price lies in `[pᵃ, pᵃ*]` | `ricardoIsTradeEqm`, `ricardo_tradeEqm_price_mem` |
| p. 3 | relative demand homothetic and downward sloping | taken as a hypothesis (`D` antitone, positive) in `footnote_1` |
| fn 1, p. 4 | a very large home country trades at `p = pᵃ` and does not gain | `footnote_1` (large: `D(pᵃ) < (L/a₁)/(L*/a₂*)`), `footnote_1_noGain` (trade budget set = PPS) |
| p. 4 | gains from trade: consumption above the PPF when `p ≠ pᵃ` | `ricardo_pps_subset_tradeBudget`, `ricardo_gainsFromTrade` |
| p. 4 | trade pattern follows comparative advantage (home exports good 1) even with absolute disadvantage in both goods | `ricardo_tradePattern`, `ricardo_tradeEqm_instance` (`a₁ > a₁*`, `a₂ > a₂*`) |
| fn 2, p. 4 | `w = p/a₁`, `w* = 1/a₂* > p/a₁*`, and `a₁ > a₁*` ⇒ `w < w*` | `footnote_2` |
| p. 4 | production functions increasing, concave, HD1 | MWG `TwoByTwo.IsModel` (HD1, cost minimisers); concavity as a hypothesis where used |
| p. 5, Canada–US FTA, increasing returns | narrative | not formalised: narrative |
| (1.1), p. 5 | resource constraints; production possibilities set | `twoSectorPPS` (= MWG `productionPossibilitySet`) |
| p. 5 | PPF `y₂ = h(y₁, L, K)` concave | `twoSectorPPF`, `twoSectorPPF_domain_convex`, `twoSectorPPF_concaveOn`, instance `twoSector_ppf_instance` |
| p. 5, fn 4 | PPS convex | `twoSectorPPS_convex` (from MWG `exercise_15_D_2`) |
| (1.2), p. 6 | competitive outputs maximise GDP; GDP function | `twoSectorGDP`, `twoSector_invisibleHand`, `twoSector_gdp_eq_competitive`, instance `twoSector_gdp_instance` |
| p. 6 | substitute the constraint: maximise `p₁y₁ + p₂h(y₁)` | `twoSector_gdp_substitution` |
| (1.3), p. 6 | FOC `p = p₁/p₂ = -∂h/∂y₁` | `equation_1_3`, instance `twoSector_ppf_instance` |
| fn 5, p. 6, Fig. 1.4 | price line tangent to the PPF; higher `p` ⇒ more good 1 | tangency = `equation_1_3`; the comparative static in Fig. 1.4 not formalised (drawing; it follows from concavity of `h` but needs a monotone-selection statement) |
| (1.4), p. 7 | `∂G/∂pᵢ = yᵢ` (envelope theorem) | `equation_1_4` (general set, `G(p') ≥ p'·y` argument), instance `equation_1_4_instance`; the book's bracket argument: `equation_1_4_envelope_one`, `equation_1_4_envelope_two`; output choice solved from the second-order condition: `equation_1_4_envelope_one_solved`, `equation_1_4_envelope_two_solved`, instance `equation_1_4_envelope_solved_instance` |
| (1.5), p. 8 | unit-cost function as a minimum | `twoSectorMinUnitCost`, `equation_1_5` |
| p. 8 | CRS: unit cost = average cost = marginal cost | `twoSectorCost`, `twoSector_cost_eq_mul_unitCost`, `twoSector_averageCost_eq_unitCost`, `twoSector_marginalCost_eq_unitCost` |
| p. 8 | unit cost nondecreasing and concave (and HD1) | `twoSector_unitCost_mono`, `twoSector_unitCost_concaveOn`, `twoSector_unitCost_hom` |
| p. 8 | `cᵢ = w a_iL + r a_iK` | `twoSectorUnitCost_eq` |
| (1.6), p. 8 | Shephard: `∂cᵢ/∂w = a_iL`, `∂cᵢ/∂r = a_iK` | `equation_1_6_labour`, `equation_1_6_capital` (from MWG `unitCost_hasDerivAt`); total derivative `unitCost_hasFDerivAt`; `C¹` on `w, r > 0`: `unitCost_contDiffAt`, `unitCost_input_continuousOn` |
| pp. 8–9 | the bracket in (1.6) vanishes (isoquant + `pᵢfᵢL = w`, `pᵢfᵢK = r`) | `equation_1_6_envelope`, instance `equation_1_6_envelope_instance`; inputs solved from isoquant + tangency + bordered Hessian: `equation_1_6_envelope_solved`, `equation_1_6_envelope_solved_exists`, `isoquant_minimiser_foc`, `isoquant_tangency_hasFDerivAt`, instance `equation_1_6_envelope_solved_instance` |
| (1.7), p. 9 | zero-profit conditions | `twoSectorZeroProfit`; solved for `(w, r)`: `zeroProfitDet`, `zeroProfitDet_pos`, `zeroProfit_exists`, `zeroProfit_path_exists`, `zeroProfit_path_hasDerivAt`, `zeroProfit_path_continuousAt` |
| (1.8), p. 9 | full-employment conditions with `Lᵢ = yᵢa_iL`, `Kᵢ = yᵢa_iK` | `twoSectorFullEmployment`; equivalence with a competitive equilibrium: `equations_1_7_1_8` (from MWG `interior_eqm_iff`), instance `equations_1_7_1_8_instance` |
| Lemma (factor price insensitivity), p. 10 | both goods produced, no FIR ⇒ `(p₁, p₂)` determines a unique `(w, r)`, independent of `(L, K)` | `twoSectorNoFIR`, `twoSectorSwapGoods`, `twoSectorSwapGoods_isModel`, `factorPriceInsensitivity`, `factorPriceInsensitivity_endowments`; the "both goods produced" hypothesis is needed: `factorPriceInsensitivity_needs_both_goods` |
| p. 10 | one-sector contrast: `w = p f_L` falls as `L` grows when `f_LL < 0` | `oneSector_wage_strictAntiOn`, instance `oneSector_wage_instance` |
| Figs 1.5–1.6, pp. 10–12 | one crossing (no FIR) vs two (FIR) | no-FIR case = `factorPriceInsensitivity`; FIR case: `fir_factorPrices_opposite`, `lerner_fir_laborAbundant_lowWage` |
| p. 10 | gradients `(a_iL, a_iK)` orthogonal to the iso-cost curves | `footnote_7` (first conjunct) |
| fn 7, p. 11 | iso-cost slope `dr/dw = -a_iL/a_iK = -Lᵢ/Kᵢ`; gradient slope `Kᵢ/Lᵢ` | `footnote_7`, `footnote_7_inputs`, instance `footnote_7_instance`; no assumption on `ρ` but positivity: `footnote_7_solved`, `footnote_7_solved_exists`, `unitCost_strictMonoOn_rental` |
| p. 11 | `(a₁L, a₁K)` flatter than `(a₂L, a₂K)` ⇔ industry 1 labour intensive | definitional (`TwoByTwo.FactorIntensity`); not stated separately |
| p. 11–12, New Balance / Nike | narrative | not formalised: narrative |
| p. 12 | which country sits at which FIR equilibrium | `fir_laborAbundant_lowWage`, `fir_capitalAbundant_highWage` |
| FPE theorem (Samuelson 1949), p. 13 | same technology, no FIR, both countries diversified ⇒ equal `(w, r)` | `factorPriceEqualization`, instance `factorPriceEqualization_instance` |
| p. 13 | one-sector contrast under free trade: labour-abundant country pays the lower wage | `oneSector_wage_strictAntiOn` (same statement, read across countries with one price `p`) |
| p. 13, FPE intuition (one-sector contrast) | narrative | not formalised: narrative |
| (1.9), p. 13 | `dpᵢ = aᵢL dw + aᵢK dr` along the zero-profit conditions | `equation_1_9` (with helpers `jonesUnitCost_eq_rel`, `jonesUnitCost_eq_sum`, `jonesFactorPrices_pos`); factor prices solved: `equation_1_9_solved` |
| (1.9) second form / (1.9′), p. 14 | `p̂ᵢ = θᵢL ŵ + θᵢK r̂`, θ = cost shares, `θᵢL + θᵢK = 1` | `equation_1_9_prime`, `equation_1_9_prime_prices`, `jonesHat_hasDerivAt`, `jonesThetaL`, `jonesThetaK`, `jonesTheta_add`, `jonesTheta_pos`, `jonesThetaL_eq`; algebra `jonesCostShare`, `jonesCostShare_add`, `jonesCostShare_mem_Ioo`; factor prices solved: `equation_1_9_prime_solved`, `equation_1_9_prime_prices_solved` |
| (1.10), p. 14 | inverse of the θ matrix; solution for `(ŵ, r̂)` | `equation_1_10`, `equation_1_10_matrix` |
| (1.11), p. 14 | `\|θ\| = θ1Lθ2K − θ1Kθ2L = θ1L − θ2L = θ2K − θ1K` | `equation_1_11` |
| fn 9, p. 14 | `L1/K1 > L2/K2 ⇔ θ1L > θ2L` | `footnote_9`; in the model `jonesThetaL_lt` |
| (1.12a), p. 14 | `ŵ = [(θ2K−θ1K)p̂1 + θ1K(p̂1−p̂2)]/(θ2K−θ1K) > p̂1` | `equation_1_12a`; the needed `θ1K > 0`: `equation_1_12a_needs_capital_share` |
| (1.12b), p. 14 | `r̂ = [(θ1L−θ2L)p̂2 − θ2L(p̂1−p̂2)]/(θ1L−θ2L) < p̂2` | `equation_1_12b` |
| p. 15, real wage/rental | `w/p1`, `w/p2` rise; `r/p1`, `r/p2` fall | `stolperSamuelson_differential` (derivatives of `ln(w/pᵢ)`, `ln(r/pᵢ)` and their signs); global `stolperSamuelson` |
| Stolper–Samuelson (1941) theorem, p. 15 | a rise in a good's relative price raises the real return of its intensive factor and lowers the other's | `stolperSamuelson` (global: any rise in `p1/p2`, all four real ratios, from MWG `proposition_15_D_1` + `exercise_15_D_3` by rescaling with HD1); `stolperSamuelson_differential`; instances `stolperSamuelson_instance`, `stolperSamuelson_differential_instance`; differential form for every zero-profit path: `stolperSamuelson_differential_solved` |
| p. 15, p̂ᵢ is a weighted average | `p̂ᵢ` lies between `ŵ` and `r̂` | `jonesWeightedAverage_between` |
| (1.13), p. 15 | magnification `ŵ > p̂1 > p̂2 > r̂` | `equation_1_13` (algebra), `stolperSamuelson_magnification` (along a zero-profit path in the model), `equation_1_13_instance`; every zero-profit path: `stolperSamuelson_magnification_solved`; existence: `stolperSamuelson_magnification_solved_exists`; Cobb–Douglas instances `stolperSamuelson_solved_instance`, `stolperSamuelson_solved_exists_instance` (`cdTwoByTwo`, `cdTwoByTwo_isModel`, `cdTwoByTwo_factorIntensity`, `cdTwoByTwo_c`, `cdUnitCost`, `cdUnitCost_pos`, `log_cdUnitCost`, `cdUnitCost_le`, `cdUnitCost_exp`) |
| Figure 1.7, pp. 15–16 | along a ray, `p` and `(w, r)` scale together (HD1); `w1 > w*`, i.e. `ŵ > p̂1` | `figure_1_7_ray` (MWG `c_smul`); the inequality is the first conjunct of `stolperSamuelson` |
| (1.14), p. 16 | `a1L dy1 + a2L dy2 = dL`, `a1K dy1 + a2K dy2 = dK` | `equation_1_14` (outputs differentiable along the endowment path, explicit Cramer derivatives) |
| p. 16, coefficients fixed | fixed product prices ⇒ fixed factor prices and `aᵢⱼ` | `rybczynski_factorPrices_fixed` |
| (1.14′), p. 17 | `λ1L ŷ1 + λ2L ŷ2 = L̂`, `λ1K ŷ1 + λ2K ŷ2 = K̂`; `λ1L + λ2L = 1` | `equation_1_14_prime`, `rybczynskiShare`, `rybczynskiShare_add`, `rybczynskiShare_pos`; outputs solved: `equation_1_14_prime_solved`; `|A| ≠ 0` needed: `rybczynski_solved_needs_det` |
| (1.15), p. 17 | inverse of the λ matrix | `equation_1_15` |
| (1.16), p. 17 | `\|λ\| = λ1L − λ1K = λ2K − λ2L` | `equation_1_16` |
| fn 10, p. 17 | `L1/K1 > L/K > L2/K2 ⇔ λ1L > λ1K ∧ λ2K > λ2L` | `footnote_10`; in the economy `rybczynskiShare_lt` |
| (1.17), p. 17 | `ŷ1 = λ2K L̂/(λ2K − λ2L) > L̂ > 0 > ŷ2 = −λ1K L̂/\|λ\|` | `equation_1_17` (algebra), `equation_1_17_differential` (along a path), general `ŷ1 > L̂ > K̂ > ŷ2`: `jonesMagnification_endowments`, `rybczynski_differential`; instances `equation_1_17_instance`, `rybczynski_differential_instance`; outputs solved: `equation_1_17_differential_solved`, `rybczynski_differential_solved`, `rybczynski_differential_solved_exists`, instance `rybczynski_solved_instance` |
| Rybczynski (1955) theorem, p. 18 | a rise in an endowment raises the output of the good using it intensively and lowers the other | `rybczynski` (labour, with magnification `y1'/y1 > L'/L > 1 > y2'/y2` and unchanged factor prices), `rybczynski_capital`; `rybczynski_instance` |
| (1.8′), p. 18 | vector form of full employment; outputs unique | `equation_1_8_prime_unique` |
| Cone of diversification, p. 19, Fig. 1.8 | outputs > 0 ⇔ `(L, K)` strictly inside the cone | `equation_1_8_prime` (linear algebra), `coneOfDiversification` (equilibrium, MWG `exercise_15_D_6b`); `equation_1_8_prime_instance` |
| p. 19, outside the cone | only one good is produced | `coneOfDiversification_outside` |
| p. 19, factor prices when specialised | set by marginal products, depend on endowments | not formalised: narrative (one-sector contrast `oneSector_wage_strictAntiOn`) |
| pp. 19–20, Fig. 1.9 | industry 1 absorbs the extra labour, ratios unchanged | `rybczynski_factorPrices_fixed` (same `w`, so same `aᵢ(w)`), `rybczynski` |
| Dutch disease, p. 20 | example | not formalised: narrative |
| Rybczynski line, p. 20, Fig. 1.10 | lines straight because the coefficients are fixed | `rybczynskiLine` (`ΔL`), `rybczynskiLine_capital` (`ΔK`, slope `−a1L/a2L`) |
| (1.18), p. 21 | `a1K dy1 + a2K dy2 = 0`, slope `−a1K/a2K` | `equation_1_18`; outputs solved: `equation_1_18_solved` |
| p. 21, line meets the y1 axis | endowment on the ray of `a1` ⇒ `y2 = 0`, `y1 = K/a1K` | `rybczynskiLine_axis` |
| p. 21, beyond the axis | specialised, lemma no longer applies | not formalised: narrative |
| Integrated world equilibrium, pp. 22–23, Fig. 1.11 | IWE with world endowment `V^w`, `Aᵢ = aᵢ Dᵢʷ`, `V^w = A1 + A2` | hypothesis `IsFactorEqm M.f p Vw w (Dᵢ aᵢ(w))`; `fpeSet_world_endowment` |
| FPE set, p. 23 | the parallelogram `0A1 0*A2` | `fpeSet`, `fpeSetOpen`, `fpeSet_vertices` |
| p. 23, point B replicates the IWE | allocations `0B1, 0B2, 0*B1*, 0*B2*` reproduce world production | `fpeSet_iff`, `fpeSetOpen_iff`, `fpeSet_outputs_add` |
| p. 23, FPE within the set | inside the set both countries are diversified with equal factor prices | `factorPriceEqualization_revisited` (⇔), `factorPriceEqualization_fpeSet` (factor prices = IWE `w`, outputs add to `D`) |
| p. 23, point B′ outside | at least one country specialised | ⇐ direction of `factorPriceEqualization_revisited`; instance `factorPriceEqualization_revisited_instance` (`(3, 1/10)` in the Leontief model) |
| p. 23, trade in goods still occurs | demand side | not formalised: Chapter 2 (needs preferences) |
| FIR, Fig. 1.12, p. 24 | the two zero-profit solutions A, B have w and r moving in opposite directions; the techniques form two cones, ordered by factor intensity | `fir_revealed_le`, `fir_factorPrices_opposite`, `fir_cones_ordered` |
| FIR, pp. 24–25 | a labour-abundant endowment in cone A gets (w_A, r_A), low wage and high rental; a capital-abundant one in cone B gets the high wage | `fir_laborAbundant_lowWage`, `fir_capitalAbundant_highWage`; instance `fir_instance` |
| FIR, p. 25 | factor prices vary with endowments across cones but not within a cone | across cones: the two theorems above; within a cone: `lerner_factorPriceInsensitivity` (primal); the dual lemma is in the pp. 1–23 agents' sections |
| FIR, p. 25 | an endowment outside both cones means full specialisation | `fir_optimal_specialised_low`, `fir_optimal_specialised_high` (for the concrete FIR technology); the general statement is true by definition of a cone (not formalised separately) |
| FIR, p. 25 and fn 13 | outputs depend non-monotonically on endowments | `problem_1_5`, `problem_1_5_nonMonotone`, `fir_optimal_coneA`, `fir_optimal_coneB` |
| p. 25, Korea/Taiwan textiles; fn 14 | empirical examples and literature | not formalised: empirical |
| Conclusions, pp. 25–26 | narrative | not formalised: no claim |
| Appendix, p. 26 | revenue = cost; on the isoquant p_i y_i = 1 cost minimisation puts the point on wL + rK = 1 | `lernerSupports`, `lernerTangentAt`, `lernerCRS`, `lerner_supports_iff_profit_le`, `lerner_tangent_of_zeroProfit` |
| Appendix, p. 27, Fig. 1.13 | the cone of diversification is spanned by the tangency rays; factor prices are the reciprocal intercepts 1/w, 1/r | `lerner_intercepts`, `lerner_equilibrium_of_mem_cone` |
| Appendix, p. 27 | primal proof of factor price insensitivity: inside the cone factor prices do not depend on endowments; FPE for two countries | `lerner_factorPriceInsensitivity`, `lerner_factorPriceEqualization`; instance `lerner_instance`, `lerner_leontief_crs` |
| Appendix, pp. 27–28, Fig. 1.14 | with FIR there are two common tangents and two cones; (L_A, K_A) gets the low wage and high rental, (L_B, K_B) the high wage | `lerner_fir_laborAbundant_lowWage` (from `fir_laborAbundant_lowWage`); instance `lerner_fir_instance`. The equivalence "isoquants intersect twice ⇔ two common tangents" is not formalised as an equivalence (it is used only as a picture) |
| Appendix, p. 28 | CES unit cost; duality with CES production | `cesCostFn`, `cesCost_eq_mul_cesPrice`, `cesCost_isLeast` (from O&R `cesPrice_isLeast_cost`) |
| Appendix, p. 28 | equal σ (different weights): the isoquants cannot intersect twice | `lerner_ces_equalSigma_isoquants` (isoquants meet at most once), `lerner_ces_equalSigma_isocost` (iso-cost curves meet at most once: no FIR); helpers `cesCost_eq_linear`, `cesIndex_eq_linear`, `cesCost_linear_unique` |
| Appendix, p. 28 | different σ and at least one intersection imply two intersections (isoquants) | **false as printed**: `lerner_ces_twice_printed_false`, `lerner_ces_isoquant_example`; see Correction 5 |
| Appendix, p. 28 | "under exactly the same conditions" the iso-cost curves of Fig. 1.6 intersect twice | **false as printed**: `lerner_ces_isocost_twice_printed_false`, `lerner_ces_isocost_example`; corrected: `lerner_ces_twice`, `lerner_ces_touch_atMostOne`, `lerner_ces_twice_corrected`, instance `lerner_ces_twice_instance`; tools `cesLogRay`, `cesShare`, `lernerCESGap`, `cesCost_eq_exp_logRay`, `cesCost_ray_point`, `cesLogRay_hasDerivAt`, `cesShare_strictMono`, `cesShare_strictAnti`, `lernerCESGap_strictConvexOn`, `lernerCESGap_continuous`, `lernerCESGap_ge_right`, `lernerCESGap_ge_left`, `lernerCES_mem_crossings_iff`, `lernerCES_crossing_of_gap`, `lernerCES_strictConvex_three`, `cesLogRay_arg_pos`, `cesLogRay_log_bounds`; see Correction 6 |
| Appendix, pp. 28–29 | so FIR is "very likely"; Minhas (1962) evidence | not formalised: a judgement and empirical evidence |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 1.1, p. 29 | PPS with full employment convex under concave `fᵢ` (the hint's allocation) | `twoSectorPPSFullEmployment`, `problem_1_1` |
| Problem 1.2, p. 29 | `f_L` is HD0; `f_L(L/K, 1) = f_L(L, K)` | `problem_1_2_a`, `problem_1_2_b`, instance `problem_1_2_instance` |
| Problem 1.3, p. 29 | Lagrangian FOCs; PPF slope `dy₁/dy₂ = -f₁L/f₂L = -f₁K/f₂K` | `problem_1_3_a` (Lagrange multipliers, Mathlib), `problem_1_3_b`, instances `problem_1_3_a_instance`, `problem_1_3_b_instance`; allocation solved from the second-order condition: `problem_1_3_b_solved`, instance `problem_1_3_b_solved_instance` |
| Problem 1.4(a), p. 29 | `∂G/∂pᵢ = yᵢ` | `twoSectorGDPAlloc`, `twoSectorGDPAlloc_ge`, `problem_1_4_a`, instance `problem_1_4_a_instance` |
| Problem 1.4(b), p. 29 | `∂G/∂L = w`, `∂G/∂K = r` (value of marginal products, equal across industries) | `problem_1_4_b_labour`, `problem_1_4_b_capital`, instance `problem_1_4_b_instance` |
| Problem 1.4(c), p. 30 | `∂²G/∂pᵢ∂L = ∂²G/∂L∂pᵢ`: `∂yᵢ/∂L = ∂w/∂pᵢ` (Rybczynski = Stolper–Samuelson) | `problem_1_4_c` (Mathlib `ContDiffAt.isSymmSndFDerivAt`), `problem_1_4_c_reciprocity`, instance `problem_1_4_c_instance` |
| Problem 1.5, p. 30 (cone A part) | as K grows inside cone A, `y1` falls and `y2` rises linearly; `y1 = 0` at the edge `K/L = a2K/a2L` | `problem_1_5_coneA` |
| Problem 1.5, p. 30 | trace outputs as capital grows through cone A, cone B and beyond | the drawing is not formalised; the claim behind it is: `problem_1_5`, `problem_1_5_nonMonotone` with `fir_optimal_specialised_low`, `fir_optimal_coneA`, `fir_optimal_coneB`, `fir_optimal_specialised_high` (`firGDP`, `firFeasible`, `firOptimal`) |
| implicit in all differential results | solution paths of equations are differentiable (implicit function theorem; continuous solutions; monotone equations; linear systems; optimisers; envelope) | `implicitPath_exists`, `implicitPath_hasFDerivAt`, `solutionPath_eventuallyEq`, `scalarPath_exists`, `scalarPath_exists_real`, `scalarPath_hasFDerivAt`, `scalarPath_hasDerivAt`, `scalarPath_continuousAt_of_strictMonoOn`, `scalarPath_continuousAt_of_strictAntiOn`, `scalarPath_hasDerivAt_of_strictMonoOn`, `scalarPath_hasDerivAt_of_strictAntiOn`, `separablePath_exists`, `separablePath_hasDerivAt`, `separablePath_hasDerivAt_of_strictMonoOn`, `separablePath_hasDerivAt_of_strictAntiOn`, `pairPath_exists`, `pairPath_exists_real`, `pairPath_hasFDerivAt`, `pairPath_hasDerivAt`, `separablePair_exists`, `separablePair_hasDerivAt`, `linearPair_iff`, `linearPair_hasDerivAt`, `linearPair_exists`, `extremumPath_hasDerivAt`, `envelopePath_hasFDerivAt`, `envelopePath_hasDerivAt` |
