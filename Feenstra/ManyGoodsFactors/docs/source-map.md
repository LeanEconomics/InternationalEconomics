# Source map: Feenstra Chapter 3

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 3, "Many Goods and Factors", pp. 64–98. Pages are the printed pages. Lean names are
relative to `Feenstra.ManyGoodsFactors`; names from other projects are qualified. Departures from
the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| (3.1), p. 65 | zero profits `pᵢ = cᵢ(w)` | `gdpZeroProfit` (def) |
| (3.2), (3.2′), pp. 65–66 | full employment `∑ᵢ aᵢⱼ yᵢ = Vⱼ`, i.e. `AY = V` | `gdpFullEmployment`, `equation_3_2` |
| (3.3), p. 66 | GDP function as maximal output value; at an equilibrium it equals equilibrium revenue | `gdpRevenueSet`, `gdpFunction`, `gdp_isGreatest`, `equation_3_3` |
| (3.4a), p. 66 | `∂G/∂pᵢ = yᵢ` | `equation_3_4a` (via `gdp_fderiv_eq_of_support`, `gdpLinear`); instance `gdp_oneGood_instance` (`gdpOneGood`, `gdpOneGood_eqm`, `gdpOneGood_gdp`) |
| (3.4b), p. 66 | `∂G/∂Vⱼ = wⱼ` | `equation_3_4b` (from MWG `factorEqm_supergradient`); same instance |
| (3.4c), p. 66 | reciprocity `∂wⱼ/∂pᵢ = ∂yᵢ/∂Vⱼ` for C² G | `equation_3_4c` (`gdpOutput`, `gdpFactorPrice`, `gdp_fderiv_apply_const`; Mathlib `ContDiffAt.isSymmSndFDerivAt`) |
| p. 67, FIR | proportional columns ⇒ A singular; proportionality in two factors kills a 2×2 minor | `factorIntensityReversal_det_zero`, `factorIntensityReversal_minor_zero` |
| (3.5), (3.6), p. 68 | minor conditions | `univalenceIsPMatrix` (all principal minors > 0, via `univalenceMask`, `univalenceMask_det`), `univalenceIsPMatrix_fin_two_iff`. The bounds `b`, `B` of (3.6) are not formalised: uniqueness doesn't need them (see Correction 2) |
| Lemma (Samuelson; Nikaido), p. 68 | factor price insensitivity | `factorPriceInsensitivity` (uniqueness; corrected), `factorPriceInsensitivity_printed_false`, instance `factorPriceInsensitivity_instance` (`fpiLeontief`, `fpiLeontiefDeriv`, `fpiLeontief_conditions`) |
| (behind the Lemma) Gale–Nikaido 1965 | P-matrix Jacobian on a rectangle ⇒ injective (general n) | `univalence_galeNikaido`; steps `univalence_nonneg_eq_zero` (no sign reversal), `univalence_gordan`, `univalence_semipositive`, `univalence_block`, `univalenceIsPMatrix_transpose`, `univalenceIsPMatrix_reflect`, `univalence_cramer_diag`, `univalenceJacobian(_mulVec)`, `univalenceReflect(_apply/_reflect)` |
| p. 68 | w = w(p) independent of V | `factorPriceInsensitivity` |
| (3.7), p. 68 | `G = ∑ⱼ wⱼVⱼ` (CRS); `∂²G/∂V∂V = 0` under FPI | `gdp_euler`, `equation_3_7`, `equation_3_7_secondDeriv` |
| p. 68 | N×N FPE | `factorPriceEqualization_square` |
| p. 69 | FPE set = hyper-parallelogram | `fpeSet_eq_image_box` |
| (3.8), p. 69 | `p̂ᵢ = ∑ⱼ θᵢⱼ ŵⱼ`, shares sum to 1 | `jonesTheta`, `jonesTheta_sum_one`, `equation_3_8`; solved for `N = M` from the zero-profit conditions: `equation_3_8_solved`, `equation_3_8_solved_exists`, `equation_3_8_solved_continuousAt`, counterexample `equation_3_8_solved_needs_regular` (with `jonesRequirementsEquiv`, `jonesRequirementsEquiv_apply`, `jonesRequirementsEquiv_symm_apply`, `jonesRequirements_hasFDerivAt`, `jonesRequirements_of_pMatrix`); weak Stolper–Samuelson: `weakStolperSamuelson_solved` |
| p. 69 | weak Stolper–Samuelson: some `ŵⱼ ≥ p̂ᵢ`, some `ŵₖ ≤ 0` | `weakStolperSamuelson` (helpers `jonesScheinkman_exists_ge/_le`) |
| p. 69, fn 3 | strict version under Ethier's `aᵢⱼ > 0` | `weakStolperSamuelson_strict`. Jones–Scheinkman's weaker condition (≥ 2 inputs per industry, etc.): not formalised, only cited in the text |
| (3.9a,b), p. 69 | Rybczynski derivatives exist and are unique if A is nonsingular | `equation_3_9` |
| pp. 69–70 | weak Rybczynski: some output rises, another falls | `weakRybczynski` (with `aᵢⱼ > 0`, another factor), `weakRybczynski_printed_false` |
| Theorem (Jones–Scheinkman 1977), p. 70 | each factor has a natural enemy | `jonesScheinkman`, `jonesScheinkman_realReturn`, instance `jonesScheinkman_instance` (`jonesScheinkmanBilinear(_apply)`, `jonesScheinkman_bilinear_output`, `jonesScheinkman_bilinear_rybczynski`); solved from zero profits alone (no GDP function): `jonesScheinkman_solved`, `jonesScheinkman_realReturn_solved`, `jonesScheinkman_inverse_signs`, instance `jonesScheinkman_solved_instance` |
| p. 70 | no natural friend in general (N = M ≥ 3) | `jonesScheinkman_noNaturalFriend` (`jonesScheinkmanFriendA`, `jonesScheinkmanFriend_w3`): explicit 3×3 example |
| fn 4, p. 70 | Ethier's "qualified friend" | not formalised: a result cited from Ethier (1984), not proved in the text |
| (3.10), pp. 70–71 | `Y = A⁻¹V` | `equation_3_10`; Harrigan (1995) regressions are empirical, not formalised |
| p. 71 | (3.8) and weak SS still hold for M > N; JS fails | `weakStolperSamuelson` is stated for general N, M; `specificFactors_labour_noNaturalEnemy` |
| (3.11)–(3.12), pp. 72–73 | unique equilibrium labour allocation | `specificFactors_equation_3_12`, `specificFactors_equation_3_12_instance`; equilibrium of the full model: `SpecificFactorsTech`, `specificFactorsIsTech`, `specificFactorsIsModel`, `specificFactorsEquilibrium`, `specificFactors_rental_eq`, `specificFactors_gap_strictAntiOn`, `specificFactors_unique`, `specificFactors_local_exists`, `specificFactors_path_exists` |
| p. 73 | no FPE: wage depends on capital | `specificFactors_wage_strictMono_K1` (global) |
| fn 5 | see Problem 3.1 | not formalised (see below) |
| (3.13), p. 73 | `0 < ŵ < p̂₁` | `equation_3_13` (linearised, as in text), `specificFactors_wage_p1` (global); solved: `equation_3_13_solved`, `specificFactors_path_hasDerivAt`, counterexample `specificFactors_solved_needs_secondOrder` |
| fn 6, p. 73 | `Δw < Δp₁f₁L` ⇒ `Δw/w < Δp₁/p₁` | `specificFactors_footnote_6` |
| p. 74 | real wage ambiguous; JS fails | `specificFactors_labour_noNaturalEnemy`; solved: `specificFactors_labour_noNaturalEnemy_solved` |
| (3.14), p. 74 | `r̂₂ < 0 < ŵ < p̂₁ < r̂₁` | `equation_3_14`; solved: `equation_3_14_solved` |
| (3.14′), p. 74 | `r̂₂ < p̂₂ < ŵ < p̂₁ < r̂₁` | `specificFactors_wage_between` (derives `p̂₂ < ŵ < p̂₁`), `equation_3_14_prime`; solved: `equation_3_14_prime_solved`, `equation_3_14_prime_solved_exists` (`specificFactors_jones`), instance `specificFactors_solved_instance` (`specificFactorsSqrtTech`, `specificFactorsSqrtTech_isModel`, `specificFactorsSqrtTech_secondOrder`) |
| p. 75, ↑K₁ | w↑, L₁↑, r₁↓, r₂↓, y₁↑, y₂↓ | `specificFactors_increase_K1` (linearised), `specificFactors_wage_strictMono_K1` (global wage); solved: `specificFactors_increase_K1_solved` (`f₁LK > 0` derived) |
| fn 7, p. 75 | f HD1, concave ⇒ `f_LK ≥ 0` | `specificFactors_footnote_7` (Euler on f_L), `specificFactors_footnote_7_instance`; from the technology itself: `specificFactors_cross_eq`, `specificFactors_euler`, `specificFactors_marginal_homogeneous`, `specificFactors_chain` |
| fn 8, p. 75 | which rental falls most | `specificFactors_footnote_8` (larger fall where θ_L/θ_K is larger); solved: `specificFactors_footnote_8_solved` |
| p. 75, ↑L | w↓, 0 < ΔL₁ < ΔL, rᵢ↑, yᵢ↑ | `specificFactors_increase_L`; solved: `specificFactors_increase_L_solved` |
| (3.15), p. 76 | translog `ln G(p, V)` | `TranslogParams`, `translogLnG`, `translogGDP` (defs); `translogLnG_line` (exact quadratic along any line) |
| (3.16), p. 76 | restrictions making `G` HD1 in `p` | `translogPriceRestrictions` (def); `equation_3_16` (level HD1: `G(λp,V) = λG`) |
| (3.17), p. 76 | restrictions making `G` HD1 in `V` | `translogEndowmentRestrictions` (def); `equation_3_17` |
| fn 9, p. 76 | (3.16) + symmetry ⇒ HD1 in prices | `problem_3_2_a`, `equation_3_16` (misprint "cost" for "GDP": correction 6) |
| (3.18), p. 77 | `∂ ln G/∂ ln pᵢ = sᵢ = αᵢ + Σγᵢⱼ ln pⱼ + Σφᵢₖ ln Vₖ` | `translogOutputShare` (def); `equation_3_18` (log form, HasDerivAt); `equation_3_18_level` (`∂G/∂pᵢ = sᵢG/pᵢ`) |
| (3.19), p. 77 | `∂ ln G/∂ ln Vₖ = sₖ = βₖ + Σδₖₗ ln Vₗ + Σφᵢₖ ln pᵢ` | `translogFactorShare` (def); `equation_3_19`; `equation_3_19_level` |
| p. 77 | each share system sums to one (so one equation is dropped) | `translogOutputShare_sum`, `translogFactorShare_sum` (`translogOutputShare_sum_eq` general) |
| p. 77 | `(N+M−2)T` observations | arithmetic only; Kohli instance `kohli_observation_count` |
| fn 10, p. 77 | testing symmetry/homogeneity | not formalised: statistical testing |
| (3.20), p. 77 | Rybczynski elasticity `∂ ln yᵢ/∂ ln Vₖ = φᵢₖ/sᵢ + sₖ` | `translogOutput` (def `yᵢ = sᵢG/pᵢ`); `equation_3_20` |
| p. 77 (price analogue) | supply elasticity `∂ ln yᵢ/∂ ln pⱼ = γᵢⱼ/sᵢ + sⱼ − [i=j]` | `translog_supply_elasticity` (not printed; used for (3.22) by duality) |
| (3.21), p. 78 | SS elasticity `∂ ln wₖ/∂ ln pᵢ = φᵢₖ/sₖ + sᵢ` | `translogFactorPrice` (def); `equation_3_21` |
| (3.22), p. 78 | `∂ ln wₖ/∂ ln Vₗ = δₖₖ/sₖ + sₖ − 1` (k = l), `δₖₗ/sₖ + sₗ` (k ≠ l) | `equation_3_22`, `equation_3_22_ne` |
| p. 78 | (3.22) = 0 iff `δₖₖ = sₖ(1−sₖ)`, `δₖₗ = −sₖsₗ` | `translog_fpi_local_iff` |
| p. 78 | FPI (3.7) "cannot be imposed globally" on the translog | `translog_fpi_not_global` (M ≥ 2, (3.17): own elasticities cannot vanish at all V) |
| p. 78–79 | Kohli (1978, 1990a) estimates, sign puzzle | not formalised: empirical |
| fn 11, p. 79 | Kohli: γ 10, δ 1, φ 4 free parameters, total 25 | `footnote_11_gamma`, `footnote_11_delta`, `footnote_11_phi`, `footnote_11` (as `finrank` of the restricted subspaces; general `translogSymColSumZero_finrank`, `translogRowColSumZero_finrank`, `translogSumZero_finrank`) |
| p. 79–80 | Burgess cost-function results | not formalised: empirical |
| fn 12, p. 80 | import price ↑ ⇒ rental ↓, relative wage ↑ (Problem 3.3) | `problem_3_3_b` |
| (3.23), p. 80 | nonjoint aggregate cost `C(Y,w) = Σ yᵢcᵢ(w)` | not formalised: a functional-form hypothesis whose test is empirical |
| fn 13, p. 80 | terminology | not formalised: terminology |
| p. 80–81 | Kohli (1993b) "almost nonjointness" | not formalised: empirical |
| (3.24), p. 81 | Hicks-neutral `yᵢ = Aᵢfᵢ(vᵢ)`: `G` depends on `Aᵢpᵢ` | `translogTechGDP` (def); `equation_3_24` |
| (3.25), p. 81 | share equations in `ln(Aⱼpⱼ)` | `equation_3_25` |
| fn 14, 15, p. 82 | time trends; further reading | not formalised: empirical specification |
| fn 16, p. 82 | Harrigan: γ 28, φ 35 "after (3.16)", total 77 | `footnote_16_gamma`, `footnote_16` (35 under (3.17)), `footnote_16_total`; `footnote_16_printed_false` (36 under (3.16)) — correction 7 |
| Table 3.1, p. 83 | Harrigan's Rybczynski estimates | not formalised: empirical |
| pp. 83–84, Fig. 3.6 | with N > M zero profit holds only at special prices | `moreGoods_zeroProfit_nongeneric` (proper subspace), `moreGoods_zeroProfit_measure_zero` (Lebesgue null); fixed coefficients `A` |
| p. 84 | at such prices outputs are underdetermined | `moreGoods_outputs_indeterminate` (`moreGoods_exists_ker`) |
| p. 84, Fig. 3.7 | ruled segments on the PPF; price plane tangent along them | `moreGoods_gdp_eq`, `moreGoods_ruled_segment` |
| p. 84 | for most prices, specialisation in M goods | not formalised: needs a basic-solution (Carathéodory-type) theorem for the LP; only the "not all N goods break even" half is formalised (`moreGoods_zeroProfit_measure_zero`) |
| fn 17, p. 84 | `G` not differentiable in prices | `footnote_17` (`moreGoods_bddAbove`, `moreGoods_deriv_eq_of_optimal`); instance `footnote_17_instance` |
| p. 85 | equilibrium prices with all goods produced are common for a wide range of endowments | covered by the FPE-set results below |
| (3.26), p. 86 | world full employment `Σ(a_iL,a_iK)Dᵢʷ = (Lʷ,Kʷ)` | `equation_3_26` |
| p. 86, Fig. 3.8 | FPE set: both countries reproduce the integrated equilibrium | `moreGoodsFPESet` (def); `moreGoods_fpeSet_iff`, `moreGoods_fpe_gdp` |
| p. 86 | B in the set = positive combination of `aᵢDᵢʷ` from either origin | `moreGoods_fpeSet_zonotope`, `moreGoods_fpeSet_foreign` |
| Fig. 3.8 | chain points from both origins | `moreGoods_chain_mem`, `moreGoods_chain_foreign_mem` (that the 2-D region between the chains equals the zonotope is not formalised: planar geometry with sorted intensities) |
| p. 86 | many decompositions inside the set (indeterminacy) | `moreGoods_fpeSet_indeterminate` |
| fn 18, p. 86 | Dixit–Norman attribution | not formalised: citation |
| (3.27), p. 86 | `B = A⁻¹` ⇒ `AB = I_M` | `equation_3_27` |
| p. 86 | test: if (3.27) fails, production is indeterminate | `bernsteinWeinstein_identity`, `bernsteinWeinstein_identity_regressors`, `bernsteinWeinstein_identity_intercept`, `bernsteinWeinstein_test_uninformative`, `bernsteinWeinstein_test_printed_false` (`moreGoodsDeterminate` def) — correction 8 |
| p. 87, fn 19 | Bernstein–Weinstein Japanese results | not formalised: empirical |
| p. 88 | Bhagwati/Deardorff chain proposition, transport costs | not formalised: narrative (no statement precise enough in the text; Deardorff's proof is not given) |
| (3.28), p. 88 | production of good z increasing, concave, HD1 in (L, K) | general f kept abstract; Leontief instance `hoContinuumLeontief`, `hoContinuumLeontief_hom` |
| (3.29), p. 88 | unit cost c(w,r,z) = min {wL + rK : f ≥ 1} | `hoContinuumUnitCost`; Leontief value `hoContinuumUnitCost_leontief` (= `hoContinuumLeontiefCost`) |
| p. 88 | a_L = c_w, a_K = c_r; no FIR: a_K/a_L nondecreasing in z | `HOContinuumTechnology` (fields `hom`, `shephard`, `euler`, `costMin`, `aL_pos`, `aK_pos`, `fir`); instances `hoContinuumTechnology_leontief`, `hoContinuumTechnology_leontief_strictFIR`, `hoContinuumTechnology_uniform` |
| (3.30), p. 88 | Cobb–Douglas utility; constant shares α(z) | `hoContinuumLogUtility`, `hoContinuumDemand`, `equation_3_30_budget`, `hoContinuum_gibbs_pointwise`, `equation_3_30` (demand maximises ∫ α ln y on the budget set) |
| (3.31), p. 89 | autarky y(z) = α(z)(wL+rK)/c(w,r,z) | `hoContinuumAutarkyOutput`, `equation_3_31` (value of output = income) |
| (3.32), p. 89 | L/K = ∫ a_L y / ∫ a_K y | `hoContinuumRelDemand`, `equation_3_32` |
| fn 20, p. 89 | (3.31) and (3.32) depend only on w/r | `footnote_20_output`, `footnote_20` |
| (3.31′), p. 89 | under FPE the outputs y, y* are indeterminate | `equation_3_31_prime_indeterminate` (any zero-factor-content reallocation preserves all conditions), `equation_3_31_prime_instance` (a nonzero such reallocation, keeping outputs ≥ 0) |
| Figure 3.9, pp. 89–90 | FPE set with smooth boundaries | not formalised: a figure; the construction is the integrated-equilibrium analogue of (3.26) |
| (3.33), p. 90 | p(z) = min {c(w,r,z), c(w*,r*,z)} | `hoContinuumPrice`, `equation_3_33_home`, `equation_3_33_foreign` |
| p. 91 | CC and C*C* intersect at least once (full employment) | `hoContinuum_cheapest_somewhere`, `hoContinuum_crossing_exists` (continuity in z assumed, as in the book) |
| p. 91 | single crossing: c(w,r,z)/c(w*,r*,z) rises with z when w/r < w*/r* (book: "expect") | `hoContinuum_costRatio_antitoneOn`, `hoContinuum_costRatio_strictAntiOn`, `hoContinuum_cost_eq_rental_mul`, `hoContinuum_cost_pos`, `hoContinuum_ratio_le_of_scaled`, `hoContinuum_ratio_lt_of_scaled`, `hoContinuum_singleCrossing`, `hoContinuum_singleCrossing_strict`, `hoContinuum_singleCrossing_instance` |
| p. 91 | the loci intersect at most once | `hoContinuum_crossing_unique` (strict FIR); `hoContinuum_crossing_unique_printed_false` (weak FIR) |
| p. 92 | Home makes [0, z*), Foreign (z*, 1] | `hoContinuum_specialisation`, `hoContinuum_specialisation_instance` (z* = 1/2) |
| (3.34a,b), p. 92 | outputs α(z)Iʷ/c on each country's range | `equation_3_34a`, `equation_3_34b` (one good), `equation_3_34` (all goods) |
| (3.35a,b), p. 92 | L/K and L*/K* equal relative demand on [0,z*] and [z*,1] | `equation_3_35a`, `equation_3_35b`; world income cancels: `hoContinuum_relDemand_scale` |
| Figure 3.11, p. 93 | D(z*) relative labour demand | `figure_3_11_antitone` (D nonincreasing in z* at given prices); the slope in w/r is drawn, not derived, so not formalised |
| (3.36), p. 92 | trade balance ∫_{z*}^1 α(wL+rK) = ∫_0^{z*} α(w*L*+r*K*) | `hoContinuum_income_eq_output_value`, `equation_3_36_iff`, `equation_3_36` (derived from income = value of output and (3.34a)) |
| p. 92 | four equations determine z*, (w,r), (w*,r*) up to normalisation | not formalised: equation count only, with no existence or uniqueness claim |
| p. 93 | chain: every Home good has a higher L/K ratio than every Foreign good | `hoContinuum_labourIntensity_le` (substitution from cost minimisation), `hoContinuum_chain`, `hoContinuum_chain_strict`; `hoContinuum_chain_strict_printed_false` (weak FIR) |
| (3.37), p. 94 | ln a_ijk = αⁱ + β_jk + γ_k Kⁱ/Lⁱ + ε | `dfsHOPredictedReq`, `dfsHOResidual`, `equation_3_37`, `equation_3_37_perfectFit` |
| pp. 93–94 | higher K/L endowment ⇒ higher K/L intensity in all goods | `dfsHO_capitalIntensity_lt` (in the fitted technology, γ_K > γ_L) |
| fn 22, p. 94 | δⁱ = exp(−αⁱ); δ = 1 for the average country | `dfsHODelta`, `footnote_22`, `footnote_22_delta_eq_one`, `footnote_22_delta_lt_one` |
| (3.38), p. 95 | F̂ⁱʲ = Âⁱ Xⁱʲ | `bilateralHOVFactorContent` |
| (3.39), p. 95 | exports ∝ purchaser's GDP: X̂ⁱʲ = sʲ Yⁱ | `bilateralHOVPropExports` |
| (3.40), p. 95 | Vⁱ − sⁱ Σ Vʲ = Σ_{j≠i} F̂ⁱʲ − Σ_{j≠i} F̂ʲⁱ | `bilateralHOV_equation_3_40` (identity under ÂY = V, (3.39)); `bilateralHOV_perfectFit`; `bilateralHOV_equation_3_40_needs_proportional` (fails with (3.38)) |
| p. 95 | sign test; "no coincidence" (Trefler 1998) | `bilateralHOVSignTest`, `bilateralHOV_signTest` |
| pp. 94–95 | Davis–Weinstein sample and 46/50/86/92% sign-test results; fn 23 | not formalised: empirical |
| p. 96 Conclusions | summary | not formalised: summary of earlier items |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 3.1, p. 98 | specific factors: trade pattern and gains | not formalised: needs a demand side, and part (b) is open-ended |
| Problem 3.2(a), p. 98 | translog HD1 in p iff (3.16) (γ symmetric) | `problem_3_2_a` (iff, log form) |
| Problem 3.2(b), p. 98 | translog HD1 in V iff (3.17) (δ symmetric) | `problem_3_2_b` |
| Problem 3.3(a),(b), p. 98 | totally differentiated zero profits; r̂ < 0; wage ambiguous | `problem_3_3_a`, `problem_3_3_b`, `problem_3_3_wage_ambiguous`, `problem_3_3_wage_rises`. (c) is qualitative and not formalised. Not explicitly assigned: drop if another agent also did it |
| Problem 3.3(c), p. 98 | endogenous nontraded price | not formalised: qualitative |

