# Source map: Feenstra Chapter 4

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 4, "Trade in Intermediate Inputs and Wages", pp. 99–136. Pages are the printed pages.
Lean names are relative to `Feenstra.IntermediateInputs`; names from other projects are qualified.
Departures from the book are in [corrections](corrections.md).

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| (4.1), p. 99 | Deardorff–Staiger `(w²−w¹)·(F²−F¹) ≥ 0`, endowments fixed | `equation_4_1` (revealed-preference form: `V − Fᵗ` maximises `Φ(C) − wᵗ·C`); `equation_4_1_cobbDouglas`, `equation_4_1_instance` (Cobb–Douglas case) |
| p. 99, reading of (4.1) | more imports of factor k "will tend to" lower w_k | `equation_4_1_not_factorwise` (the factor-by-factor reading does not follow; see Correction 4) |
| p. 100 | link to (2.19), Helpman | not formalised: narrative |
| pp. 101–106, Figs 4.1–4.2, Tables 4.1–4.3 | US wage and employment facts, within/between decompositions | not formalised: empirical |
| (4.2)–(4.3), p. 107 | concave CRS production of inputs; resource constraints | used abstractly as the attainable set `T` in `revenueFn` (convexity hypothesis `hconv` in `equation_4_4_concave_endowments`) |
| (4.4), pp. 107–108 | revenue function `Gₙ` | `revenueFn`; `equation_4_4_homogeneous`, `equation_4_4_convexOn`, `equation_4_4_mono_endowments`, `equation_4_4_concave_endowments`, `equation_4_4_instance` |
| Fig. 4.3, p. 108 | PPF/isoquant diagram with balanced trade | not formalised: diagram |
| (4.5), p. 109 | zero profit `pᵢ = cᵢ(w,q,r)` | hypothesis form `p = c(x(t))` in `equation_4_6` |
| (4.6), p. 109 | `p̂ᵢ = Σⱼθᵢⱼx̂ⱼ`, `Σθ = 1` | `equation_4_6` (n factors, from CRS + Fréchet derivative + Euler), `intermediateInputs_euler`, `equation_4_6_instance` |
| (4.7), p. 109 | `θ₁K = θ₂K ⇒ p̂₁−p̂₂ = (θ₁L−θ₂L)(ŵ−q̂)`; `p̂₁<p̂₂ ⇒ ŵ<q̂` | `equation_4_7`, `equation_4_7_relWage`; `equation_4_7_needs_equal_capital_shares` |
| Fig. 4.4, p. 110 | iso-cost curves | not formalised: diagram (content is (4.7)) |
| p. 110 | `p̂ₙ = θₙ₁p̂₁ + θₙ₂p̂₂`; `p̂₁ < p̂ₙ < p̂₂`, `p̂ₙ − p̂₁ > 0` | `simpleModel_finalPrice_between` (derivation of the weighted average: `equation_4_6` with n = 2) |
| p. 111 | domestic vs import prices in Table 4.2 | not formalised: empirical |
| (4.8)→(4.9), pp. 111–112 | min cost of Leontief-in-Cobb–Douglas is `B(waL+qaH)^θ r^{1−θ}` | `equation_4_9` (IsLeast), `fhOutput`, `fhB`, `fhUnitCost`, `fhB_mul` |
| (4.9), Shephard | unit factor demands and cost shares θ, 1−θ | `fhUnitCost_hasDerivAt_w/_q/_r`, `fhUnitCost_labourShare`, `fhUnitCost_capitalShare`, `fhUnitCost_pos`, `fhUnitCost_continuousOn` |
| (4.10), p. 112 | Cobb–Douglas final good over the continuum | used as the demand form `x(z) = α(z)E/c(z)` in `equation_4_12`; deriving these spending shares from the continuum Cobb–Douglas is not formalised (infinite-dimensional optimisation); `∫α = 1` instance in `fhRelDemand_hyps_instance` |
| (4.11), p. 112 | `q/w < q*/w*`, `r < r*` | hypothesis `h411` (and `r < r*` where used) |
| p. 113, Fig. 4.5, fn 11 | `c/c*` falls in z; curves cross at most once | `fh_relCost_eq`, `fh_labourCostRatio_lt`, `fh_relCost_strictAntiOn`, `fh_singleCrossing` (needs k strictly increasing); `fh_singleCrossing_printed_false` (Correction 1) |
| p. 114 | Foreign specialises in `[0,z*)`, Home in `(z*,1]` | `fh_specialisation`, `fh_foreign_weakly_cheaper_iff` (via `DFSStatic.home_produces_iff`) |
| (4.12), p. 114 | `D(z*) = ∫c_q x / ∫c_w x` | `fhRelDemand`, `equation_4_12` (reduces to `∫αk/(1+ρk)/∫α/(1+ρk)`, ρ = q/w), `fh_costQ_mul_demand`, `fh_costW_mul_demand`, `fhRelDemand_denom_pos`, `fhWeight_continuousOn` |
| p. 114, Fig. 4.6 | D and D* decreasing in q/w | `equation_4_12_strictAnti_relWage` (any non-constant k ≥ 0; covers D on `[z*,1]` and D* on `[0,z*]`) |
| fn 12, p. 114 | factor prices also move input prices and x(z) | remark only: under (4.10) `E`, `B`, `r`, `θ` cancel from D (`equation_4_12`) |
| p. 114 | equilibrium conditions, Figs 4.5–4.6 simultaneously | not formalised: existence of the world equilibrium is asserted, not derived |
| (4.13), p. 114 | `rK = (1−θ)(wL+qH)/θ` | `equation_4_13` (from Shephard + factor-market clearing as interval integrals) |
| p. 115 | with K fixed, (4.13) determines r; capital outflow raises r, lowers r* | `equation_4_13_rental_rises` |
| p. 115, Fig. 4.7 | r↑, r*↓ at fixed wages ⇒ z* rises | `fhCapitalFlow_cutoff_rises`; general `fh_cutoff_rises` |
| pp. 115–116, Fig. 4.8 | offshored activities less skill-intensive than Home's, more than Foreign's ⇒ D and D* shift out | `equation_4_12_strictMono_cutoff`, `equation_4_12_foreign_strictMono_cutoff`, `fhCapitalFlow_firstRound` |
| p. 116 | final equilibrium: q/w rises in both countries | PARTIAL: `fhCapitalFlow_relWages_move_together` (with fixed endowments, q/w rises at Home ⇔ cutoff rises ⇔ q*/w* rises abroad); that the cutoff does rise in the final equilibrium is asserted (FH 1996), not proved |
| p. 117 | real wages need not fall (FH 1996) | not formalised: asserted and cited, needs the full general equilibrium |
| p. 117 | same statics for capital growth abroad / technical progress abroad | `fh_cutoff_rises`, `fhForeignProgress_cutoff_rises` (first round, fixed wages) |
| p. 117 | Yi (2003) vertical specialisation | not formalised: narrative |
| (4.14), p. 118 | `Gₙ = pₙGₙ(1,p/pₙ)`; real value added | `equation_4_14` (including homogeneity of degree 0) |
| p. 118 | Gₙ increasing, concave in (L,H,K) | `equation_4_4_mono_endowments`, `equation_4_4_concave_endowments` |
| (4.15), p. 118 | short-run cost function | `srCost`, `equation_4_15_homogeneous`, `equation_4_15_mono` |
| (4.16), p. 119 | translog cost function | `translogLnC`, `translogLnC_line`, `translogLnC_shift` |
| (4.17), p. 119 | `∂lnC/∂lnwᵢ = sᵢ = αᵢ + Σγᵢⱼlnwⱼ + Σφᵢₖlnxₖ` | `translogShare`, `equation_4_17`, `equation_4_17_costShare` |
| fn 14, p. 119 | symmetry; `Σα = 1`, `Σᵢγᵢⱼ = Σᵢφᵢₖ = 0` for homogeneity | `footnote_14` (iff, given γ symmetric) |
| fn 15, p. 120 | shares sum to one, drop one equation | `footnote_15` |
| (4.18), p. 120 | differenced share regression | `equation_4_18`, `equation_4_18_dropWages`; the regression itself and Table 4.4 are empirical |
| Table 4.4, pp. 120–123; Slaughter (2001) etc. | estimates | not formalised: empirical |
| (4.19), p. 124 | long-run cost function | `lrCost` |
| (4.20), p. 125 | `C = Y c` under CRS | `equation_4_20` |
| (4.21), p. 125 | `pₙ = cₙ(wₙ,qₙ,rₙ,zₙ)` | `equation_4_21` (profit maximum at Y > 0 under CRS ⇒ p = c) |
| (4.22), p. 125 | dual TFP | `dualTFP`, `equation_4_22` |
| (4.23), p. 125 | `Δln p = −TFP + Σθ Δln w` | `equation_4_23` |
| fn 20, p. 125 | primal TFP; average (Törnqvist) shares | `footnote_20_tornqvist` (dual TFP with averaged translog shares = −Hicks-neutral shift exactly), `intermediateInputsQuadraticIdentity`; primal definition not formalised (definition only) |
| (4.24), p. 125 | mandated-wage regression | data/regression; OLS analysis in `equation_4_24_ols_iff` |
| Table 4.5, p. 127; fn 21 | estimates | not formalised: empirical |
| (4.25)–(4.26), p. 128 | rewrite with averages and the error ε | `wageDifferentialTerm`, `equation_4_25` |
| p. 128 | OLS β̂ equals average actual changes iff ε uncorrelated with shares | `equation_4_24_ols_iff` (iff `Θᵀε = 0`), `zeroProfit_normalEq_iff`, `zeroProfit_orthogonal_sum_zero` (shares sum to one ⇒ orthogonal = zero sum = uncorrelated); `zeroProfit_normalEq_isLeastSquares` |
| (4.27), p. 128 | `ETFP = TFP − ε = Σθ·avg − Δln p` | `effectiveTFP`, `equation_4_27` |
| (4.28), p. 129 | `Δln p = −ETFP + Σθβ`: no error, exact fit | `equation_4_28`; `zeroProfit_exactFit`, `equation_4_28_ols` (ETFP coefficient constrained), `equation_4_28_ols_free` (ETFP coefficient estimated, returns −1) |
| (4.29)–(4.30), pp. 129–130 | two-step decomposition | `zeroProfit_normalEq_sum`, `zeroProfit_normalEq_const`, `equation_4_30_additivity` (pieces' coefficients add up to the average factor-price changes); `zeroProfit_hyps_instance` |
| p. 130, Haskel–Slaughter; pp. 131–133 nontraded goods | empirical results | not formalised: empirical |
| p. 132 | Sachs–Shatz example: capital outflow raises skill-intensive nontradable prices | `problem_4_2_b_examples` (the example exists) |
| Empirical exercises 4.1–4.3, pp. 135–136 | NBER data, STATA | not formalised: empirical |

## Problems

| Source (item, p.) | Claim (one line) | Lean names |
|---|---|---|
| Problem 4.1(a), p. 134 | autarky: rise in L lowers the real wage | PARTIAL: `problem_4_1_a` (concave aggregate ⇒ real wage nonincreasing), `problem_4_1_a_strict`; verbal tracing and graph not formalised; the reduction of autarky to a utility aggregate is in the docstring, not proved |
| Problem 4.1(b), p. 135 | free trade, fixed prices: real wage independent of L in the cone | `problem_4_1_b` |
| Problem 4.1(c), p. 135 | outside the cone the real wage falls with L | `problem_4_1_c` |
| Problem 4.2(a), p. 135 | relative unskilled wage definitely falls | `problem_4_2_a` (also ŵ < 0), `problem_4_2_a_skilled_wage_ambiguous` |
| Problem 4.2(b), p. 135 | nontraded-good price; skill- vs unskilled-intensive | `problem_4_2_b` (ŵ < p̂_N < q̂; ranking), `problem_4_2_b_examples` (sign ambiguous) |

