# Source map: Feenstra Appendix A

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Appendix A, "Price, Productivity, and Terms of Trade Indexes", pp. 410–428. Pages are the
printed pages. Lean names are relative to `Feenstra.IndexNumbers`; names from other projects are
qualified. Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| (A.1), p. 410 | Laspeyres price index | `laspeyres` |
| (A.2), p. 410 | Paasche price index | `paasche` |
| (A.3), p. 411 | Fisher ideal index = (P_L P_P)^{1/2} | `fisher`, `equation_A_3` |
| (A.4), p. 411 | Törnqvist index, product form with average shares | `expenditureShare`, `tornqvist`, `tornqvist_pos`, `expenditureShare_sum` |
| (A.4′), p. 411 | log form of Törnqvist | `equation_A_4_prime`, `tornqvist_eq_exp` |
| basic properties | P(p,p)=1; linear homogeneity in p¹; time reversal; Fisher between P_P and P_L | `laspeyres_self`, `paasche_self`, `fisher_self`, `tornqvist_self`, `laspeyres_smul`, `paasche_smul`, `fisher_smul`, `tornqvist_smul`, `expenditureShare_smul`, `laspeyres_swap`, `fisher_time_reversal`, `tornqvist_time_reversal`, `fisher_between`, `indexNumbers_spend_pos` |
| (A.5), p. 411 | cost function C^t(p,y) = min{p·q : (q,y) ∈ S^t} | `inputCost`, `inputCost_le` |
| (A.6), p. 412 | theoretical index P^t(p⁰,p¹,y) = C^t(p¹,y)/C^t(p⁰,y) | `inputPriceIndex` |
| (A.7), p. 412 | observed inputs cost-minimising: C^t(p^t,y^t) = p^t·q^t | `inputCost_eq_of_isMin` (hypothesis `hA7` elsewhere) |
| p. 413 (Fisher–Shell, Archibald) | P⁰(p⁰,p¹,y⁰) ≤ P_L | `inputPriceIndex_le_laspeyres` |
| p. 413 | P¹(p⁰,p¹,y¹) ≥ P_P | `paasche_le_inputPriceIndex` |
| (A.8), p. 413 | constant technology: P_P ≤ C(p¹,y¹)/C(p⁰,y¹), C(p¹,y⁰)/C(p⁰,y⁰) ≤ P_L | `equation_A_8` |
| (A.9), p. 414 | single output, CRS: P_P ≤ c(p¹)/c(p⁰) ≤ P_L | `equation_A_9`, `paasche_le_laspeyres_of_constantTechnology`; instance `indexNumbersLeontiefTech`, `indexNumbersLeontief_cost`, `equation_A_9_instance` |
| p. 414, quadratic (qᵀAq)^{1/2} and footnote 2 | flexible quadratic; fn 2's conditions | `footnote_2_inconsistent`, `footnote_2_printed_false`, `diewertFootnoteMatrix`, `footnote_2_corrected` (correction 1) |
| p. 414, dual unit cost (pᵀBp)^{1/2} | Shephard quantities q = y Bp/c(p); gradient; p·q = y c(p) | `diewertQuadForm`, `diewertQuadraticCost`, `diewertShephardQuantity`, `diewertQuadForm_comm`, `diewertQuadForm_eq_translogQuadratic`, `diewertShephard_sum`, `diewertShephard_spend`, `diewertQuadraticCost_hasDerivAt_line`, `diewertShephard_laspeyres`, `diewertShephard_paasche` |
| p. 414, dual for which B (missing hypothesis) | (A.9) holds under reverse Cauchy–Schwarz (concave c), reversed for PSD B, false for B = I | `diewertQuadratic_bounds_of_reverseCS`, `diewertQuadratic_reverseCS_instance`, `diewertQuadForm_line`, `diewertQuadForm_cauchySchwarz`, `diewertQuadratic_bounds_reversed_of_posSemidef`, `equation_A_9_quadratic_printed_false` (correction 2) |
| **Theorem 1 (Diewert 1976)**, (A.10), p. 414 | Fisher exact for quadratic unit cost, any symmetric B | `theorem_1` |
| p. 415 text, "(A.11)" | refers to (A.10) | prose misprint, no Lean content (correction 3) |
| (A.11), p. 415 | mixture cost C(p,α) over (1−α)S⁰+αS¹ with output (1−α)y⁰+αy¹ | `mixtureTech`, `mixtureCost`, `mixtureTech_zero`, `mixtureTech_one`, `mixtureCost_zero`, `mixtureCost_one` |
| (A.12), p. 415 | P(p⁰,p¹,α) = C(p¹,α)/C(p⁰,α) | `mixturePriceIndex` |
| p. 415 text, "output indexes" | should be input indexes | prose misprint, no Lean content (correction 4) |
| **Theorem 2 (Diewert 1983)**, (A.13), p. 415 | some α ∈ [0,1] has P(α) between P_P and P_L | `theorem_2_abstract`, `theorem_2` (with continuity hypothesis), `theorem_2_abstract_without_continuity_false`, `mixtureCost_singleton`, `theorem_2_instance` (correction 5) |
| p. 416 (after (A.13)) | Fisher as an average of P_L and P_P approximates the true index | `fisher_between` |
| (A.14), p. 416 | translog cost function | `TranslogParams`, `translogLogCost`, `translogCost`, `translogShare`, `translogConst`, `translogLinear`, `translogLogCost_eq_quadratic`, `translogShare_eq_grad`, `translogShare_hasDerivAt` |
| (A.15), p. 416 | restrictions ⟹ linear homogeneity in p | `TranslogRestrictions`, `equation_A_15`, `translogRestrictions_cobbDouglas`, `translogShare_sum`, `translogShephard_shares` |
| translog quadratic identity (Diewert; used in Thms 3–5) | f(z¹)−f(z⁰) = ½(∇f(z¹)+∇f(z⁰))ᵀ(z¹−z⁰) for symmetric quadratic | `translogQuadratic`, `translogQuadraticGrad`, `translog_quadratic_identity`, `translogQuadratic_cross_swap`, `translogQuadratic_grad_swap`, `translogQuadratic_line`, `translogQuadratic_hasDerivAt_line` |
| p. 416 sentence before Thm 3 | "P⁰(p⁰,p¹,y¹) and P¹(p⁰,p¹,y¹)" | `translogMisprintParams`, `theorem_3_sentence_printed_false` (correction 6) |
| **Theorem 3 (Caves–Christensen–Diewert 1982)**, (A.16), p. 416 | [P⁰(·,y⁰)P¹(·,y¹)]^{1/2} = P_T with common γ | `theorem_3_log`, `theorem_3`, `translogCost_ratio` |
| (A.17), p. 417 | decomposition with period-0 technology first | `equation_A_17` |
| (A.18), p. 417 | decomposition with period-1 technology first | `equation_A_18` |
| (A.19), p. 417 | TFP = geometric mean of technology ratios | `tfp` |
| (A.20), p. 417 | C⁰/C¹ = P_T⁻¹ · TFP · [output term]^{1/2} | `equation_A_20`, `equation_A_20_translog` |
| (A.21), p. 418 | single output CRS: ln TFP = ln P_T − ln[c¹(p¹)/c⁰(p⁰)] | `equation_A_21`, `translogCost_crs`, `equation_A_21_translog` |
| p. 418 | competition: unit cost = output price, dual Törnqvist TFP | `equation_A_21_competition` |
| p. 418 "widely thought to be the best measure" | opinion | not formalised: opinion |
| (A.22), p. 418 | GDP function G(p, v) = max p·q over (q, v) ∈ S (net outputs of any sign) | `gdpFunction`; `gdpFunction_twoSector` (equals Ch. 1 `twoSectorGDP`); `gdpFunction_ge` |
| (A.23), p. 419 | theoretical GDP price index G(p¹, v)/G(p⁰, v) | `gdpPriceIndex` |
| (A.24), p. 419 | competitive behaviour: G⁰(p⁰, v⁰) = p⁰q⁰, G¹(p¹, v¹) = p¹q¹ | `equation_A_24` |
| p. 419 | P⁰(p⁰, p¹, v⁰) ≥ P_L | `laspeyres_le_gdpPriceIndex` |
| p. 419 | P¹(p⁰, p¹, v¹) ≤ P_P | `gdpPriceIndex_le_paasche` |
| p. 420 | bounds are the reverse of the input-index bounds | the two theorems above versus A1's `inputPriceIndex_le_laspeyres`, `paasche_le_inputPriceIndex` |
| (A.25), p. 420 | mixture GDP function G(p, α) on (1−α)S⁰ + αS¹ at (1−α)v⁰ + αv¹ | `gdpMixtureFunction`, `gdpMixtureFunction_zero`, `gdpMixtureFunction_one`, `gdpMixtureFunction_singleton` |
| (A.26), p. 420 | P(p⁰, p¹, α) = G(p¹, α)/G(p⁰, α) | `gdpMixturePriceIndex` |
| Theorem 2 for GDP, p. 420 | some α ∈ [0, 1] puts P(p⁰, p¹, α) between P_L and P_P | `theorem_2_gdp` (with continuity, correction 7), `theorem_2_gdp_instance` |
| p. 420 | constant technology: Paasche GDP index ≥ Laspeyres | `gdpPriceIndex_constantTechnology`, `laspeyres_le_paasche_of_constantGDP` |
| p. 420 | Gerschenkron effect: in data P_L > P_P even for GDP | not formalised: empirical regularity |
| fn 6, p. 420 | Q_L P_P = Q_P P_L = p¹q¹/p⁰q⁰; so P_L > P_P ⟹ Q_L > Q_P | `quantityLaspeyres`, `quantityPaasche`, `footnote_6`, `footnote_6_quantity_lt` |
| fn 7, p. 420 | empirical references | not formalised: citations |
| Fig. A.1, p. 421 | constant PPF: P_L = 0A′/0A < 0B/0A < P_P | `gdpIndexTriangle_figure_A_1` (two-good instance on the Ch. 1 triangle: 1/2 < 1 < 2) |
| Fig. A.2, pp. 421–422 | shifting PPF, Laspeyres = Paasche on a ray, Gerschenkron off the ray | not formalised: geometric illustration |
| p. 423 | Theorem 2 justifies the Fisher index for output prices | not formalised: interpretation (A1's `fisher_between` gives the Fisher index between P_P and P_L) |
| (A.27), p. 423 | translog GDP function | `translogGDP` (reuses A1's `TranslogParams`, `translogCost` with v in place of y) |
| (A.28), p. 423 | restrictions ⟹ linear homogeneity in p | `equation_A_28` (from `equation_A_15`) |
| (A.29), p. 423 | restrictions ⟹ linear homogeneity in v | `TranslogGDPEndowmentRestrictions`, `translogGDPSwap`, `translogLogCost_swap`, `equation_A_29` |
| Theorem 4 (A.30), p. 424 | common γ, revenue-maximising q ⟹ [P⁰(·, v⁰) P¹(·, v¹)]^{1/2} = P_T | `theorem_4`, `theorem_4_log`; Hotelling step `translogGDP_hotelling`; `translogGDP_revenue_le_of_gdpFunction`; `theorem_4_instance` |
| p. 424 | no positivity of q needed; (A.29) not needed | `theorem_4` has neither hypothesis; `theorem_4_instance` has q₂ < 0 |
| pp. 424–425 | Fig. A.2 real GDP and cost-of-living discussion | not formalised: geometric illustration |
| (A.31), p. 425 | terms of trade = GDP price index / cost-of-living index | `termsOfTrade` |
| (A.32), p. 425 | balanced trade ⟹ ln P_T(y) − ln P_T(q) = Σ ½(net-export shares) ln(p¹/p⁰) | `equation_A_32`, `equation_A_32_termsOfTrade`, `termsOfTrade_shares`, `termsOfTrade_instance` |
| p. 425 | the weights are negative for imports, so this is a terms-of-trade index | `termsOfTrade_instance` (export price rise gives log index 1/2 > 0); the rest is interpretation |
| (A.33), p. 426 | R(p, v) = G¹(p, v)/G⁰(p, v); R_L = R(p⁰, v⁰), R_P = R(p¹, v¹) | `productivityIndex` (correction 8) |
| Theorem 5 (A.34), p. 426 | (R_L R_P)^{1/2} = (p¹q¹/p⁰q⁰)/[P_T Q_T] | `theorem_5`, `theorem_5_log`, `theorem_5_instance`; `diewertMorrison_quadratic_identity`, `translogLogCost_eq_joint`, `diewertMorrisonJointMatrix(_symm)`, `diewertMorrison_grad_inl/inr`; `theorem_5_printed_false`, `theorem_5_without_factorPrices_false` (corrections 9, 4) |
| (A.35), p. 426 | ln Q_T = Σ ½(factor shares) ln(v¹/v⁰) | `factorQuantityTornqvist`, `equation_A_35` (sum over the M factors, correction 11) |
| p. 426 | under (A.29), p'q = w'v | `diewertMorrison_factorIncome` (needs w = ∇_v G); `diewertMorrisonFactorShare`, `diewertMorrisonFactorShare_hasDerivAt`, `diewertMorrisonFactorShare_sum`, `diewertMorrison_factorShare_obs` |
| p. 426 | Theorem 5 generalises (A.19)–(A.21) | not formalised: remark |
| (A.36), p. 427 | ln P_T splits into domestic, export and import sums, shares on total GDP | `equation_A_36`; `gdpShareTornqvist`, `gdpShareTornqvist_pos`, `tornqvist_sum_split` |
| (A.37), p. 427 | p¹q¹/p⁰q⁰ = (R_L R_P)^{1/2} P_T(d) P_T(xm) Q_T | `equation_A_37` (from (A.34)), `equation_A_37_of_theorem_5` (translog, from `theorem_5`) |
| (A.38), p. 427 | Kohli real welfare: nominal GDP growth / P_T(d) = (R_L R_P)^{1/2} P_T(xm) Q_T | `equation_A_38` |
| (A.39), p. 428 | real GDP growth: nominal growth / P_T = (R_L R_P)^{1/2} Q_T | `equation_A_39` |
| p. 428 | Kohli (1990b, 2004): Swiss real welfare grows faster than real GDP | not formalised: empirical |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|


