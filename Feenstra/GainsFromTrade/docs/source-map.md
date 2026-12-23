# Source map: Feenstra Chapter 6

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 6, "Gains from Trade and Regional Agreements", pp. 174–208. Pages are the printed
pages. Lean names are relative to `Feenstra.GainsFromTrade`; names from other projects are
qualified. Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Intro, Table 6.1 (pp. 174–179) | GATT history and article texts | not formalised: narrative/legal text |
| Zero autarky profits, CRS (p. 179) | maximal profit is 0 under CRS | `gains_profit_zero_of_cone`, `gains_profit_le_zero`, `gains_profitFn_eq_zero` (MWG bridge) |
| (6.1)–(6.3) (pp. 179–180) | under (6.3) the autarky bundle is affordable at free-trade prices ⇔ (6.1) | `equation_6_3`, `equation_6_3_eq` |
| (6.4) (p. 181) | −ΣRʰ = (pᵃ−p)·yᵃ − (wᵃ−w)·vᵃ = −(p·yᵃ − w·vᵃ) ≥ 0 | `equation_6_4_identity`, `equation_6_4` |
| (6.4) efficiency gains (p. 182) | revenue > 0 ⇔ autarky point not profit-maximising at p | `equation_6_4_strict_iff` |
| (6.4′), Fig 6.2 (p. 182) | fixed v: −ΣRʰ = p·y − p·yᵃ ≥ 0; = GDP − p·yᵃ | `equation_6_4_prime`, `equation_6_4_prime_gdp` |
| Pareto gains, lump sum (pp. 180–182) | no one worse off, budget ≥ 0 | `gainsFromTrade_lumpSum`, instance `gainsFromTrade_lumpSum_instance` |
| Fig 6.1 (p. 181) | consumption gains | covered by `gainsFromTrade_lumpSum` (no separate statement) |
| Irwin 2001, Bernhofen–Brown 2002 (p. 183) | empirical magnitudes | not formalised: empirical |
| Incentive compatibility (p. 183) | transfers are not incentive compatible | not formalised: the book places it beyond scope |
| Dixit–Norman taxes (p. 184) | consumers face (pᵃ, wᵃ) | `dixitNorman_consumer_prices` |
| (6.5) (p. 184) | tax revenue = expression in (6.4) ≥ 0 | `equation_6_5` |
| Poll subsidy (p. 184) | revenue > 0 ⇒ everyone strictly better off | `dixitNorman_pollSubsidy` (with local nonsatiation; instance `gainsLocallyNonsatiated_instance`) |
| fn 1 (p. 184) | a fictitious fixed factor turns DRS into CRS with zero profit | `footnote_6_1_fixedFactor`, `gainsHomogenised_cone` |
| Moving-cost kink (p. 185) | production stuck at A ⇒ revenue (6.5) = 0 | `dixitNorman_kink_revenue_zero` |
| TAA, German unification, fn 2–3 (pp. 185–188) | policy narrative | not formalised: narrative |
| (6.6)–(6.8) (p. 189) | setup p = p* + t, m = c − y, transfers (6.8) | `tariffReformTransfer` |
| (6.9) (p. 190) | initial bundles affordable after reform | `equation_6_9` |
| (6.10) (p. 190) | t¹m¹ − ΣRʰ = [profit terms] + (p*⁰−p*¹)m⁰ + t¹(m¹−m⁰) ≥ (p*⁰−p*¹)m⁰ + t¹(m¹−m⁰) | `equation_6_10_identity`, `equation_6_10`, `equation_6_10_eq` (tight with no production gains) |
| Theorem (Grinols–Wong 1991; Ju–Krishna 2000a) (pp. 189–190) | condition ≥ 0 ⇒ no one worse off, budget ≥ 0 | `grinolsWong_juKrishna`, instance `grinolsWong_juKrishna_instance` (with m⁰ ≠ 0) |
| Corollary (a) (p. 191) | from autarky, t¹·m¹ ≥ 0 suffices; free trade beats autarky | `grinolsWong_corollary_a`, `samuelsonKemp_freeTradeBeatsAutarky` |
| Corollary (b) (p. 191) | small country, t¹(m¹ − m⁰) ≥ 0 suffices; free trade beats restricted trade | `grinolsWong_corollary_b`, `freeTradeBeatsRestrictedTrade_small` |
| Ohyama (1972) remark (p. 191) | revenue at final tariffs must rise | covered by `grinolsWong_corollary_b` |
| 4N-good encoding (p. 192) | goods indexed by origin/destination block | `Fin 4 × Fin N`, `regional_dot_blocks` |
| Trade creation (p. 192) | corollary (a) within the union | covered by `grinolsWong_corollary_a` |
| Trade diversion (p. 193) | t¹·(mⁱ¹ − mⁱ⁰) < 0 possible | `tradeDiversion_revenue`, `tradeDiversion_revenue_neg`, `tradeDiversion_example` |
| (6.11)–(6.12) (pp. 193–194) | union imports = x*(p*⁰) before and after | hypotheses `h611`, `h612` of `kempWan` |
| Kemp–Wan existence of t¹ (p. 194) | a common external tariff satisfying (6.12) exists | not formalised: a GE fixed-point statement, taken as a hypothesis (decision); `kempWan_instance` shows the hypotheses are satisfiable |
| Theorem (Kemp–Wan 1976; Grinols 1981) (p. 194) | CU members gain with intra-union transfers | `kempWan` (corrected transfers `kempWanTransfer`), `kempWan_transfers_sum_zero`, `kempWan_tot_zero`, `kempWan_instance`; printed step refuted by `kempWan_printed_false` (see Correction 6) |
| (6.13) and (6.13) ⇒ (6.12) (p. 195) | each FTA member's external trade unchanged | `equation_6_13_implies_6_12` |
| Theorem (Krishna–Panagariya 2002) (pp. 195–196) | FTA members gain with no intra-FTA transfers | `krishnaPanagariya` (extra hypothesis `hintra`), `krishnaPanagariya_bound_eq`, `krishnaPanagariya_intraPricesFixed`, `krishnaPanagariya_noInitialIntraTrade`, `krishnaPanagariya_withTransfers`, `krishnaPanagariya_instance`; printed version refuted by `krishnaPanagariya_printed_false` |
| Transshipment / ROO (p. 196) | transshipment violates (6.13) | `krishnaPanagariya_transshipment` |
| fn 6 (pp. 196–197) | an FTA is dominated by some Kemp–Wan CU | not formalised: needs the KW existence result |
| Evidence (pp. 197–199) | Grinols 1984, Chang–Winters, Clausing, Romalis | not formalised: empirical |
| IRS/IC intro (p. 200) | Graham, Ethier, Markusen losses | not formalised: cited results |
| (6.14)–(6.16) (p. 201) | profit shares λʰ; autarky bundle affordable | `grinolsTransfer`, `equation_6_16` |
| (6.17) (p. 201) | −ΣRʰ = (p·y − p·yᵃ) − Σ[Cᵢ(yᵢ) − Cᵢ(yᵢᵃ)] + [w·vᵃ − ΣCᵢ(yᵢᵃ)] | `equation_6_17` (both displayed lines) |
| last bracket ≥ 0 (p. 202) | autarky output feasible with vᵃ | `grinols_cost_feasible` (MWG `supportFn`) |
| (6.18)–(6.19), fn 9 (p. 202) | first two terms = Σ pᵢωᵢ(yᵢ − yᵢᵃ) over yᵢ ≠ yᵢᵃ | `grinolsOmega`, `grinolsOmega_mul`, `equation_6_18` |
| CRS case (p. 202) | ωᵢ = (pᵢ − ACᵢ)/pᵢ | `grinols_omega_crs`; printed `Cᵢ = pᵢyᵢ` refuted by `grinols_crs_printed_false` |
| Theorem (Grinols 1991) (p. 202) | (6.18) > 0 ⇒ Pareto gains via a poll subsidy; 0 ≤ ωᵢ ≤ 1 | `grinols1991` (+ instance `grinols1991_instance`), `grinols_omega_le_one`, `grinols_omega_nonneg` (both yᵢ ≷ yᵢᵃ), instance `grinols_omega_instance` |
| Corollary (p. 203) | no IRS/IC industry contracts and one expands ⇒ gains | `grinols_corollary` (strictness at the expanding industry made explicit) |
| Helpman–Krugman conditions (pp. 203–204) | firm/industry output and varieties do not fall ⇒ gains | not formalised: needs a full monopolistic-competition welfare model (Ch 5) |
| Conclusions, Krugman 1991a/b, Frankel (pp. 204–206) | "three blocs is worst", natural blocs | not formalised: stylised numerics and narrative |
| (6.20) (p. 207) | Samuelson social utility φ | `samuelsonSocialUtility`, `samuelsonFeasible`, `equation_6_20_monotone`, `equation_6_20_quasiconcave` (concave uʰ), `samuelsonSocialUtility_not_quasiconcave` |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 6.1 (p. 207) | a W such that φ↑ ⇒ every uʰ↑ | `problem61W` (Leontief), `problem_6_1`, `problem_6_1_instance`, `problem_6_1_utilitarian_fails` |
| Problem 6.2(a) (p. 207) | initial bundles affordable under DN taxes + poll subsidy | `problem_6_2_a` |
| Problem 6.2(b) (p. 207) | budget ≥ 0 if (p*⁰−p*¹)m⁰ + t¹(m¹−m⁰) ≥ 0 | `problem_6_2_b` |
| Problem 6.3 (p. 208) | trade balance ⇒ condition = p¹·(m¹ − m⁰) | `problem_6_3` |

