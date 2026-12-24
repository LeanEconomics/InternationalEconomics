# International Economics in Lean

Checked international macroeconomics, following Obstfeld and Rogoff (1996),
*Foundations of International Macroeconomics* (MIT Press). Each folder is an
independent Lean/Mathlib project for one chapter, with precise statements, a
source map to the book's equations and pages, and reproducible proof checks.

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [IntertemporalTrade](IntertemporalTrade/README.md) | 1. Intertemporal Trade and the Current Account Balance | 272 theorems: gains from trade and the trade pattern by revealed preference, world equilibrium existence and efficiency, Fisher separation, the optimal tax on borrowing, labour mobility, Marshall–Lerner | [Chapter overview](IntertemporalTrade/README.md) |
| [SmallOpenEconomyDynamics](SmallOpenEconomyDynamics/README.md) | 2. Dynamics of Small Open Economies, with Supplements A–C | 379 theorems: transversality ⇔ intertemporal budget constraint, Euler sufficiency and necessity, the fundamental current-account equation, Hall's martingale, Campbell's present-value test, Tobin's q saddle path, firm value = capital, trend growth and the debt–output ratio | [Chapter overview](SmallOpenEconomyDynamics/README.md) |
| [LifeCycleFiscalPolicy](LifeCycleFiscalPolicy/README.md) | 3. The Life Cycle, Tax Policy, and the Current Account | 288 theorems: Ricardian equivalence and its failure, Barro altruism, the debt-financed transfer, the small open Diamond economy, global stability of the two-country OLG model, Weil's perpetual youth, dynamic inefficiency, tax smoothing | [Chapter overview](LifeCycleFiscalPolicy/README.md) |
| [RealExchangeRate](RealExchangeRate/README.md) | 4. The Real Exchange Rate and the Terms of Trade | 281 theorems: Balassa–Samuelson with exact log-derivatives and corrected signs, the CES price index and duality, consumption dynamics, the Dornbusch–Fischer–Samuelson model with transport costs, costly capital and a saddle-point theorem | [Chapter overview](RealExchangeRate/README.md) |
| [InternationalFinancialMarkets](InternationalFinancialMarkets/README.md) | 5. Uncertainty and International Financial Markets | 503 theorems: full insurance iff fair prices, first-order conditions necessary and sufficient, Epstein–Zin, comparative advantage for arbitrary preferences, global risk sharing and the planner, spanning iff full rank (correcting the book's `S ≤ N+1`), the consumption CAPM and Hansen–Jagannathan, Lucas's welfare cost in exact form, stochastic infinite-horizon pricing and bubbles, infinite event trees, the consumption–portfolio problem with a verification theorem | [Chapter overview](InternationalFinancialMarkets/README.md) |
| [CapitalMarketImperfections](CapitalMarketImperfections/README.md) | 6. Imperfections in International Capital Markets | 738 theorems: optimal contracts under sovereign risk for every utility, reputation and trigger strategies as an infinite-horizon game, Bulow–Rogoff on an event tree, Worrall convergence, the debt ceiling and debt overhang, a declining Laffer curve, Rubinstein bargaining, hidden information and moral hazard with equilibrium existence and uniqueness | [Chapter overview](CapitalMarketImperfections/README.md) |
| [GlobalGrowth](GlobalGrowth/README.md) | 7. Global Linkages and Economic Growth | 927 theorems: global convergence of Solow and its extensions, Ramsey–Cass–Koopmans existence, uniqueness and convergence with Euler plus transversality, the global OLG saddle path, AK and Romer growth with transition dynamics, borrowing-constrained OLG, immigration, Brock–Mirman on a Markov chain, the two-country RBC share, portfolio diversification and growth | [Chapter overview](GlobalGrowth/README.md) |
| [MoneyExchangeRates](MoneyExchangeRates/README.md) | 8. Money and Exchange Rates under Flexible Prices | 820 theorems: the Cagan model with bubbles and the unique no-bubble solution (deterministic, stochastic, continuous time), seignorage, speculative attacks, target zones with smooth pasting and a lattice limit, money in utility and the dichotomy, deflationary bubbles and hyperinflations, dollarization, cash in advance, nominal asset pricing with whole-plan optimality, Siegel and Fama, and the maximum principle | [Chapter overview](MoneyExchangeRates/README.md) |
| [NominalRigidities](NominalRigidities/README.md) | 9. Nominal Price Rigidities: Empirical Facts and Basic Open-Economy Models | 567 theorems: the Dornbusch model with an exact global saddle path, overshooting, stochastic and continuous-time versions, Barro–Gordon credibility, reputation as an infinite-horizon repeated game, Rogoff's conservative central banker and Walsh contracts, the escape-clause peg, Poole's comparison with the optimal feedback rule and exact determinacy, policy coordination | [Chapter overview](NominalRigidities/README.md) |
| [StickyPriceModels](StickyPriceModels/README.md) | 10. Sticky-Price Models of Output, the Exchange Rate, and the Current Account | 597 theorems: the two-country redux model with household optimality, steady-state existence and uniqueness, the log-linear system as an exact derivative, exact no-overshooting and welfare, fiscal and productivity shocks, preset wages, exact overshooting with nontradables, pricing to market and pass-through | [Chapter overview](StickyPriceModels/README.md) |

## Feenstra, Advanced International Trade

A second programme formalises Robert C. Feenstra (2004), *Advanced International Trade: Theory and
Evidence* (Princeton University Press), in `Feenstra/`: one project per chapter and appendix, with
the same verification, source maps and corrections files. Unlike the Obstfeld–Rogoff projects, the
Feenstra projects depend on other proved libraries rather than copying from them: on earlier
projects in this repository by Lake `path` requires, and on
[LeanEconomics/LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics) and
[LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics) by pinned `git`
requires. The plan and its decisions are in [PROPOSAL-Feenstra.md](PROPOSAL-Feenstra.md). All eleven
chapters and both appendices are formalised: 2,537 theorems in thirteen projects.

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [TwoSectorModels](Feenstra/TwoSectorModels/README.md) | 1. Preliminaries: Two-Sector Models | 275 theorems: the Ricardian model, GDP and cost duality, factor price insensitivity and equalisation, Jones's hat algebra, Stolper–Samuelson and Rybczynski with magnification, the cone of diversification and the FPE set, factor-intensity reversals, the Lerner diagram with the CES claim on p. 28 corrected; solution paths proved differentiable by the implicit function theorem | [Chapter overview](Feenstra/TwoSectorModels/README.md) |
| [HeckscherOhlin](Feenstra/HeckscherOhlin/README.md) | 2. The Heckscher-Ohlin Model | 122 theorems: the Heckscher–Ohlin theorem with unique autarky and free-trade equilibria, HOV and the factor content of trade, Leamer, the partial tests, Trefler (1993a, 1998) with uniqueness for all data, Deardorff, Helpman; the p. 40 consumption-point claim corrected | [Chapter overview](Feenstra/HeckscherOhlin/README.md) |
| [ManyGoodsFactors](Feenstra/ManyGoodsFactors/README.md) | 3. Many Goods and Factors | 246 theorems: the Gale–Nikaido univalence theorem and factor price insensitivity (existence corrected), GDP functions and reciprocity, Jones–Scheinkman, specific factors, the translog GDP function, more goods than factors with the Bernstein–Weinstein test refuted, the Heckscher–Ohlin continuum with single crossing proved; specific-factors model and square-case factor prices solved from equilibrium conditions | [Chapter overview](Feenstra/ManyGoodsFactors/README.md) |
| [IndexNumbers](Feenstra/IndexNumbers/README.md) | Appendix A. Price, Productivity, and Terms of Trade Indexes | 138 theorems: Laspeyres, Paasche, Fisher and Törnqvist indexes, Diewert's exact-index theorems, the translog quadratic identity and the Caves–Christensen–Diewert theorems, the GDP price index, terms of trade, and Diewert–Morrison with its missing hypotheses | [Appendix overview](Feenstra/IndexNumbers/README.md) |
| [IntermediateInputs](Feenstra/IntermediateInputs/README.md) | 4. Trade in Intermediate Inputs and Wages | 88 theorems: Deardorff–Staiger, the simple model of outsourcing, the Feenstra–Hanson continuum of inputs with corrected single crossing, relative demand for skilled labour, translog share equations, dual productivity and the zero-profit regressions | [Chapter overview](Feenstra/IntermediateInputs/README.md) |
| [GravityIncreasingReturns](Feenstra/GravityIncreasingReturns/README.md) | 5. Increasing Returns and the Gravity Equation | 187 theorems: Krugman monopolistic competition, the gravity equation, Helpman's dispersion theorem, border effects and the Anderson–van Wincoop theorem with existence and uniqueness of multilateral resistance, the home market effect with the invertibility claim refuted for four countries; equilibrium paths proved differentiable, with the home market effect from primitives | [Chapter overview](Feenstra/GravityIncreasingReturns/README.md) |
| [GainsFromTrade](Feenstra/GainsFromTrade/README.md) | 6. Gains from Trade and Regional Agreements | 87 theorems: gains from trade with transfers and with commodity taxes, partial tariff reform (Grinols–Wong, Ju–Krishna), Kemp–Wan and Krishna–Panagariya with the intra-union price term the printed proofs omit, Grinols (1991) with increasing returns, Samuelson social utility | [Chapter overview](Feenstra/GainsFromTrade/README.md) |
| [DiscreteChoice](Feenstra/DiscreteChoice/README.md) | Appendix B. Discrete Choice Models | 228 theorems: the Gumbel distribution on Mathlib measures, the logit choice probabilities and expected maximum utility, McFadden's GEV theorem in general (existence and uniqueness of the law) with logit and nested logit, Theorem 2 with continuous quantities, CES and nested CES as representative-consumer logits | [Appendix overview](Feenstra/DiscreteChoice/README.md) |
| [TariffsDumping](Feenstra/TariffsDumping/README.md) | 7. Import Tariffs and Dumping | 267 theorems: tariff welfare for small and large countries and the optimal tariff, foreign monopoly and pass-through, Cournot and Bertrand duopoly with tariffs, Japanese trucks, reciprocal dumping, antidumping duties; small-tariff welfare results from primitives, with equilibrium paths proved to exist and be differentiable | [Chapter overview](Feenstra/TariffsDumping/README.md) |
| [QuotasSubsidies](Feenstra/QuotasSubsidies/README.md) | 8. Import Quotas and Export Subsidies | 221 theorems: tariff–quota equivalence and nonequivalence, quality upgrading under export restraints, export subsidies, Itoh–Kiyono, Brander–Spencer and Eaton–Grossman with their missing hypotheses, logit shares for commercial aircraft; Brander–Spencer and Eaton–Grossman from demands, costs and one free-trade Nash equilibrium | [Chapter overview](Feenstra/QuotasSubsidies/README.md) |
| [PoliticalEconomy](Feenstra/PoliticalEconomy/README.md) | 9. Political Economy of Trade Policy | 275 theorems: the median voter tariff, protection for sale with truthful contributions (Bernheim–Whinston existence proved for any finite set of lobbies) and endogenous lobbies, Bagwell–Staiger with Theorem (b) corrected, Levy's regional agreements with strict quasi-convexity, foreign investment in China; median voter tariff and Bagwell–Staiger from primitives, with the world price proved differentiable | [Chapter overview](Feenstra/PoliticalEconomy/README.md) |
| [TradeEndogenousGrowth](Feenstra/TradeEndogenousGrowth/README.md) | 10. Trade and Endogenous Growth | 227 theorems: productivity with markups, Bhagwati's immiserizing growth and Findlay–Grubert, variety growth in autarky and with knowledge spillovers, the Feenstra (1996) theorem with its missing hypotheses, Sato–Vartia and the new-goods price index; Immiserizing growth and variety-growth paths solved from equilibrium conditions, not assumed differentiable; existence of the Feenstra (1996) equilibrium for all parameters with a larger home country | [Chapter overview](Feenstra/TradeEndogenousGrowth/README.md) |
| [Multinationals](Feenstra/Multinationals/README.md) | 11. Multinationals and Organization of the Firm | 176 theorems: gains from capital inflows and Mundell's substitution of factor movements for trade, vertical multinationals and the enlarged FPE set, horizontal multinationals and Markusen–Venables with part (c) corrected, Rauch–Trindade matching on its correct domain; Rauch–Trindade elasticity and Problem 11.2 solved from their equilibrium equations | [Chapter overview](Feenstra/Multinationals/README.md) |

## Scope

The projects formalise all ten chapters of the book, in order: the two-period
Fisher economy and world equilibrium, the infinite-horizon small open economy
(intertemporal budget constraint, permanent-income current account, Hall's
random walk, Tobin's q), overlapping-generations fiscal policy (Ricardian
equivalence and its failure, the Diamond model, Weil's perpetual youth, dynamic
inefficiency), the real exchange rate with traded and nontraded goods
(Balassa–Samuelson, the Dornbusch–Fischer–Samuelson continuum),
international financial markets under uncertainty (complete markets, risk
sharing, portfolio diversification, asset pricing), and imperfections in
international capital markets (sovereign risk, reputation, debt overhang,
bargaining, hidden information, moral hazard), growth (Solow,
Ramsey–Cass–Koopmans, OLG, endogenous and stochastic growth), and money and
exchange rates under flexible prices (Cagan, speculative attacks, target zones,
money in utility, nominal asset pricing), and nominal rigidities (Dornbusch
overshooting, credibility of monetary policy, regime choice), and the
sticky-price two-country model (the redux model, nontradables, pass-through), with
uncertainty as a finite set
of states or a tree of histories. Provable end-of-chapter exercises are included. The
projects together check 5372 theorems.

Where the book argues from a diagram, the Lean statement is a theorem with
explicit hypotheses. Where the book leaves a hypothesis implicit (interiority,
strict concavity, summability, transversality, stability), it is stated. Where
the book's claim is false or imprecise as printed, the corrected statement is
proved and the change is recorded in that project's `docs/corrections.md`.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Python 3.12+. Each project
pins Lean and Mathlib `v4.34.0`, and its Lake manifest pins transitive
dependencies. From the repository root:

```sh
cd IntertemporalTrade
lake exe cache get
python scripts/verify.py
```

and the same in `SmallOpenEconomyDynamics/`, `LifeCycleFiscalPolicy/`,
`RealExchangeRate/` and `InternationalFinancialMarkets/`.

The verifier builds the complete project, freshly recompiles every contributed
proof without importing its compiled project module, and audits each named
declaration's transitive axioms. Only `propext`, `Classical.choice`, and
`Quot.sound` are allowed. Warnings, failed proofs, or placeholder axioms fail
the check. Every file carries the Apache 2.0 header that Mathlib's header linter
checks. GitHub Actions runs all five projects independently on pushes and pull
requests. The generated `verification/verification.json` records source hashes
and axiom lists. Proof checking happens in Lean's kernel; the JSON is a record
of a run.

The layout follows
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth).
Each Obstfeld–Rogoff project is self-contained: a lemma needed by more than one
chapter is copied into each project that uses it, rather than shared through a
cross-project dependency. The Feenstra projects instead depend on the libraries
they reuse (see above).

## Development and provenance

These contributions are developed with **Claude Code** (Anthropic), under the
direction of Robert Kirkby. The book is cited by equation and page number and is
not reproduced; see each project's `THIRD_PARTY_NOTICES.md`.

## License

Apache License 2.0; see [LICENSE](LICENSE).
