# Source map: Feenstra Chapter 2

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 2, "The Heckscher-Ohlin Model", pp. 31–63. Pages are the printed pages. Lean names
are relative to `Feenstra.HeckscherOhlin`; names from other projects are qualified. Departures from
the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| HOS assumptions, pp. 31–32 | identical CRS technology, no FIR, identical homothetic tastes, L/K > L*/K* | `TwoByTwo.IsModel`, `TwoByTwo.FactorIntensity`, `hoRelDemand`, `hoLabourAbundant` |
| p. 32, FPE in the cone | both countries diversified ⇒ common factor prices | built into `hoIsFreeTrade` (common ω); Chapter 1 `factorPriceEqualization`; `hoOutput_eq_of_isFactorEqm` |
| Autarky equilibrium, p. 32, Fig. 2.1 point A | zero excess demand, both goods produced | `hoIsAutarky`, `hoModelExcessDemand`, `hoOutput_isFactorEqm` |
| p. 33, homothetic consumption on the ray through A | consumption = ray ∩ budget line | `hoConsumption1`, `hoConsumption2`, `hoConsumption_budget`, `hoConsumption_unique`, `hoExcessDemand_eq`; Cobb–Douglas: `hoCobbDouglas_relDemand`, `hoCobbDouglas_consumption` |
| p. 33, Fig. 2.1 (H1), case L* = L, K* > K | Rybczynski (point B) + homotheticity (point C) ⇒ z*(pᵃ) > 0 | `heckscherOhlin_foreign_excessDemand_pos` (from Ch. 1 `rybczynski_capital`) |
| fn 2, p. 32 | same result for any L/K > L*/K* (CRS + homothetic scaling) | `ho_footnote_2` (via `hoOutput_smul`, `hoModelExcessDemand_smul`) |
| p. 33, "bid up the relative price" ⇒ pᵃ* > pᵃ | autarky price ranking (needs uniqueness/monotonicity) | `heckscherOhlin_autarkyPrice_lt`; uniqueness `heckscherOhlin_autarky_unique`; tools `hoOutput_mono`, `hoRevealed`, `hoExcessDemand_pos_of_lt_autarky`, `hoExcessDemand_neg_of_autarky_lt` |
| p. 34, "reversing the argument" | z(pᵃ*) < 0 | `heckscherOhlin_home_excessDemand_neg` |
| p. 34, continuity of excess demand | z, z* continuous in the price | `hoModelExcessDemand_continuousOn` (with `hoOutput_continuousOn`, `hoPrice_continuousOn`, `hoDet_continuousOn`) |
| p. 34, IVT (H2) | ∃ free-trade p with pᵃ < p < pᵃ* | `heckscherOhlin_freeTrade_exists` (Mathlib `intermediate_value_Ioo'`); uniqueness `heckscherOhlin_freeTrade_unique` |
| HO theorem, p. 32 (proof p. 34, Fig. 2.2) (H3) | home exports good 1 and imports good 2; foreign the reverse; every free-trade p in (pᵃ, pᵃ*) | `heckscherOhlin` |
| p. 35, trade triangles identical | exports of one = imports of the other, both goods | `heckscherOhlin_tradeTriangles` |
| fn 3, p. 35 (H4) | p·export₁ = import₂ (balanced trade), both countries | `ho_footnote_3`; in equilibrium third conjunct of `heckscherOhlin_tradeTriangles` |
| p. 35, abundant factor gains, scarce loses (H5) | HO + Stolper–Samuelson, real returns in both goods, both countries | `heckscherOhlin_stolperSamuelson` (from Ch. 1 `stolperSamuelson`) |
| p. 35, labour earned less at home in autarky | home autarky real wage lower in both goods (rental higher) | `heckscherOhlin_autarky_realReturns` |
| p. 35, "absorbing the abundant factor without lowering its wage" | narrative | not formalised: narrative (the content is `heckscherOhlin_stolperSamuelson`) |
| p. 35, undergraduate illustrations | narrative / anecdotes | not formalised: narrative |
| Non-vacuity | Leontief technology, d(p) = 1/p, V = (3,3), V' = (3,7/2): autarky ω = 1, 11/2; free trade ω = 17/8 | `heckscherOhlin_instance`, `heckscherOhlin_instance_tradePattern`, helpers `hoOutput_leontief`, `hoPrice_leontief` |
| Leontief paradox explanations, p. 37 | list of criticisms | not formalised: empirical/discursive |
| HOV setup, p. 37 | identical technology A (M×N), FPE, identical homothetic tastes | setting of `hov_equation_2_1` (A : Matrix κ γ ℝ) |
| fn 4, p. 37 | total requirements A = Ã(I − B)⁻¹ | `hovTotalRequirements`, `hov_footnote_4` (Ã X = A Y when X = BX + Y), `hov_footnote_4_recursion` (A = Ã + AB) |
| p. 38 | F = AT; AY = V | definitions in `hov_equation_2_1` |
| p. 38 | identical homothetic tastes ⇒ D^i = s^i D^w | `hov_consumption_proportional` |
| fn 5, p. 38 | s^i = pD^i / pD^w | `hov_footnote_5` |
| fn 6, p. 38 | balanced trade ⇒ s^i = GDP^i/GDP^w | `hov_footnote_6` |
| (2.1), p. 38 | HOV theorem F^i = AT^i = V^i − s^iV^w | `hov_equation_2_1` |
| p. 38–39 | abundant (V_k/V^w_k > s) ⇔ F_k > 0; scarce ⇔ F_k < 0 | `hovAbundant`, `hov_abundant_iff_export`, `hov_scarce_iff_import` |
| (2.2a), (2.2b), p. 39 | F_K = K − sK^w, F_L = L − sL^w | `equation_2_2a`, `equation_2_2b` |
| p. 39 | definition: capital abundant relative to labour | `leamerCapitalAbundant` |
| Theorem (Leamer 1980), (2.3), p. 39 | K/L > (K − F_K)/(L − F_L) | `leamer1980_equation_2_3`, `leamer1980_hov` |
| Table 2.2, p. 40 | US 1947 numbers | not formalised: empirical |
| p. 40 (Fig 2.3) | consumption point on diagonal; ratio K^w/L^w | `leamer_consumption_ratio` |
| p. 40 | with balanced trade the slope V^i→AD^i is the factor price ratio | `leamer_balanced_slope` |
| p. 40 | AD^i "necessarily" right of and below V^i | false as printed, see Correction 1: `leamer_diagram_printed_false`; corrected `leamer_diagram_balanced`, `leamer_diagram_of_share` |
| p. 40 | (2.3) robust to unbalanced trade | `leamer1980_robust_imbalance` |
| p. 41 + fn 7 | with a surplus both factors exported, (2.3) still holds | `leamer_both_exported` |
| fn 7, p. 41 (Brecher–Choudhri) | F_L > 0 ⇔ pD/L < pD^w/L^w | `brecherChoudhri_footnote_7` |
| (2.4), p. 42 | A square invertible ⇒ T = A⁻¹(V − sV^w) | `equation_2_4`, `equation_2_4_hov` (helper `partialTests_inv_mulVec_of_mulVec`) |
| Baldwin (1971) regression, pp. 42–43 | regression output | not formalised: empirical |
| (2.5), p. 43 | β̂ = (AA′)⁻¹AT = (AA′)⁻¹(V − sV^w) | `partialTestsOLS`, `partialTests_ols_normal`, `partialTests_ols_min` (OLS minimises SSR), `equation_2_5` |
| p. 43 | (AA′)⁻¹ positive definite | `partialTests_gram_posDef`, `partialTests_gram_inv_posDef`, `partialTests_gram_isUnit_det` (needs full row rank, see Correction 3) |
| p. 43 | sign pattern of β̂ can differ from that of V − sV^w | `partialTestsExampleA`, `partialTests_sign_reversal` (A = [[1,1,0],[1,1,1]], V − sV^w = (1,2), β̂ = (−1/2, 1)) |
| Bowen–Sveikauskas 1992, Romalis 2001, p. 44 | sign reversals rare in practice | not formalised: empirical |
| (2.6), p. 44 | T_j = Σ_k β_jk(V_k − sV^w_k), β = A⁻¹ | `equation_2_6` |
| p. 44 | β_jk are Rybczynski effects | `partialTests_rybczynski_effect` |
| Table 2.3, Table 2.4, pp. 45–47 | Leamer 1984 estimates, summary | not formalised: empirical |
| p. 46–47 | sign test, rank test (definitions) | `hovSignTest`, `hovRankTest`; both pass when (2.1) is exact: `hovSignTest_of_hov`, `hovRankTest_of_hov` |
| pp. 47–48, Table 2.5 | BLS 1987/Trefler 1995 success rates | not formalised: empirical |
| fn 13, p. 48 | s^i = (GDP^i − pT^i)/GDP^w | `hov_footnote_13` |
| fn 14, p. 48 (Debaere) | reformulated sign test results | not formalised: empirical |
| p. 50 | Σ_i F^i = 0 (world factor content balances) | `hov_world_factor_content`, `hov_world_factor_content_trade` |
| (2.7), p. 50 | F_k^i = π_k^iV_k^i − s^iΣ_jπ_k^jV_k^j | `treflerEquation_2_7` |
| Theorem (Trefler 1993a), p. 50 | unique π with π^US = 1 solving (2.7) "for almost all datasets" | `trefler1993a` (one factor), `trefler1993a_all_factors`; for all data, see Correction 2: `trefler1993a_reduced_mulVec`, `trefler1993a_det`, `trefler1993a_reduced_det` (det = s^US ∏V), `trefler1993a_reduced_isUnit`; hypotheses needed: `trefler1993a_not_unique_zero_endowment`, `trefler1993a_not_unique_zero_share` |
| pp. 50–51 | nothing guarantees π > 0 | `trefler1993a_negative_productivity` |
| Fig 2.4, p. 51–52 | productivity vs wages, correlation 0.9 | not formalised: empirical |
| fn 16, p. 52 (Gabaix) | zero labour content ⇒ π = GDP per capita | `problem_2_1_gabaix` |
| (2.8), p. 52 | δ^iA^i = A^US ⇒ A^i = A^US/δ^i | `equation_2_8` |
| (2.9), p. 52 | A^iT^i = V^i − A^i(s^iΣ_jY^j) | `equation_2_9` |
| (2.10), p. 53 | A^US T^i = δ^iV^i − s^iΣ_jδ^jV^j | `equation_2_10` |
| pp. 53–54 | Trefler 1995 δ estimates, missing trade 0.032, R² 0.486, sign test 62% | not formalised: empirical |
| fn 17, 18, p. 54 | weighted sign test; nonhomothetic tastes | not formalised: empirical / see Problem 2.2 |
| p. 55 | T^i = Σ_{j≠i}X^{ij} − Σ_{j≠i}X^{ji}; under (2.11) this is Y^i − s^iY^w | `trefler1998_net_exports` |
| (2.11), (2.11′), p. 55 | X^{ij} = s^jY^i ⇒ F^{ij} = A^iX^{ij} = s^jV^i | `equation_2_11_prime` |
| (2.12), p. 55 | V^i − s^iΣV^j = (1 − s^i)V^i − s^iΣ_{j≠i}V^j = (Σ_{j≠i}s^j)V^i − s^iΣ_{j≠i}V^j | `equation_2_12` |
| Theorem (Trefler 1998), (2.13), p. 56 | V^i − s^iΣ_jV^j = Σ_{j≠i}F^{ij} − Σ_{j≠i}F^{ji} | `trefler1998_equation_2_13` |
| (2.14), p. 57 | p^aD ≥ p^aD^a = p^aY^a ≥ p^aY | `equation_2_14` (revealed preference taken as a hypothesis, as in the book); from primitives with strict gains from trade: `deardorff_equation_2_15_model` |
| (2.15), p. 57 (Deardorff 1984b) | (p^a − p)·T ≤ 0 | `deardorff_equation_2_15`, `deardorff_equation_2_15_model` (strict), instance `deardorff_instance` |
| p. 57 | 2×2×2: home exports good 1 with p > p^a | `deardorff_two_goods` (relative autarky price lower for the exported good) |
| p. 57 | extension to restricted trade (tariffs) | not formalised: stated without proof (Deardorff 1984b) |
| Bernhofen–Brown 2001, pp. 57–58 | Japan test | not formalised: empirical |
| (2.16), p. 58 | p(Y^j + X^{ij}) ≤ G(p,V^j + F^{ij}) ≤ pY^j + w^jF^{ij} | `equation_2_16` (MWG `factorEqm_supergradient`, plus `helpman_superadditive`), book form `equation_2_16_gdp` (MWG `concave_le_fderiv`); `helpmanExports`, `helpmanFactorContent` |
| p. 59 | CRS ⇒ pX^{ij} = w^iF^{ij} | `helpman_zero_profit`, `helpman_value_exports` |
| (2.17), p. 59 | (w^j − w^i)F^{ij} ≥ 0 | `equation_2_17`, `equation_2_17_gdp` |
| (2.18), p. 59 | (w^j − w^i)F^{ji} ≤ 0 | `equation_2_18` |
| (2.19), p. 59 (Helpman 1984a) | (w^j − w^i)(F^{ij} − F^{ji}) ≥ 0 | `helpman1984a_equation_2_19`; instance without FPE `helpman_instance` (helper def `helpmanExampleTech`) |
| Choi–Krishna 2001/2004, pp. 59–60 | success rates | not formalised: empirical |
| Conclusions, pp. 60–61 | discussion | not formalised: discursive |
| Empirical exercises 2.1–2.3, pp. 62–63 | Stata on Trefler's data | not formalised: empirical |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 2.1, p. 61 | F = 0 in (2.7): π^i/π^j = (s^i/V^i)/(s^j/V^j) | `problem_2_1`, `problem_2_1_ratio`, `problem_2_1_gabaix` |
| Problem 2.2(a), p. 62 | LES demand from Stone–Geary utility | `problemLESDemand`, `problem_2_2_a_budget`, `problem_2_2_a` (global maximum, by weighted AM–GM) |
| Problem 2.2(b), p. 62 | d_i = δ_i + φ_iI at p = 1, δ_i = d̄_i − φ_iΣd̄_j; interpret δ | `problem_2_2_b`, `problem_2_2_b_sum` (Σδ = 0), `problem_2_2_b_share` (budget share falls with income ⇔ δ_i > 0) |
| Problem 2.2(c), p. 62 | HOV with LES: AT^i = V^i − s^iV^w − Aδ(L^i − s^iL^w) | `problem_2_2_c` |

