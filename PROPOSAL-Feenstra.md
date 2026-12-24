# Proposal: Feenstra, *Advanced International Trade: Theory and Evidence*, in Lean

**Source.** Robert C. Feenstra, *Advanced International Trade: Theory and Evidence*, Princeton
University Press, 2004: 11 chapters plus Appendix A (price, productivity and terms-of-trade
indexes) and Appendix B (discrete choice models). PDF (497 pages, clean text layer):
`~/Dropbox/Papers_and_Textbooks/Various Textbooks/ToFormalize/Feenstra - Advanced International Trade: Theory and Evidence.pdf`.
Printed page = PDF page − 13 throughout. Nothing from the book is reproduced in the repository.

**Target repository.** `LeanEconomics/InternationalEconomics`
(`LeanInternationalEconomics/InternationalEconomics`), which holds Obstfeld–Rogoff Ch 1–10 (10
projects, 5,372 theorems, all merged into `main` at `8dd8e67`). Conventions there: Apache-2.0
headers (`Copyright (c) 2026 Robert Kirkby`), one Lake project per chapter, Lean/Mathlib `v4.34.0`,
`scripts/verify.py` (build, fresh concatenated elaboration, axiom audit), `docs/source-map.md` and
`docs/corrections.md` per project, CI matrix in `.github/workflows/check.yml`, namespaces
`ObstfeldRogoff.<Project>`. Every Obstfeld–Rogoff project depends **only on Mathlib** (shared
lemmas were copied).

**Surveys.** Four survey agents read every chapter and appendix (2026-12-24). Notes, per-chapter
inventories, problem verdicts, error checks (Python scripts) and rendered page images are in
`LeanInternationalEconomics/notes/feenstra/` (`survey_chNN.md`, `summary.tsv`, `scratch/`, `img/`).

## 1. What the book is

A graduate trade text that alternates theory and evidence. The theory is mostly duality-based
general equilibrium (GDP and unit-cost functions, envelope results), finite-dimensional linear
algebra (HOV, many goods and factors), CES monopolistic competition (gravity, home-market effect,
variety), partial-equilibrium trade policy (tariffs, quotas, dumping, strategic policy,
political economy), endogenous growth with trade, multinationals, index numbers and discrete
choice. Results are rarely numbered: they are named theorems (Stolper–Samuelson, Rybczynski,
factor price equalisation, HOV, Kemp–Wan, Brander–Spencer, Grossman–Helpman, ...) and numbered
equations, plus end-of-chapter problems. The empirical material (HOV tests, gravity estimates,
wage studies, regressions, data tables) is listed but not formalised.

## 2. Chapter projects (survey estimates)

| # | Project | Content | Est. new thms | Difficulty | Analytic problems | Main reuse | Main obstacle |
|---|---|---|---|---|---|---|---|
| 1 | `TwoSectorModels` | Ricardo, 2×2 HO production, GDP and cost duality, Jones hat algebra, Stolper–Samuelson, Rybczynski, FPE (Dixit–Norman), factor-intensity reversals, Lerner diagram | 32 | med | 4/5 | MWG 15.D `TwoByTwo` (SS, Rybczynski, FPE, PPS convexity), MWG Shephard/Hotelling | envelope theorems for GDP/cost functions |
| 2 | `HeckscherOhlin` | 2×2×2 HO theorem, HOV, Leamer, Trefler, Deardorff, Helpman | 24 | low–med | 2/2 | Acemoglu `SolowData.TreflerHOV`, MWG 15.D, `FactorMarkets` | demand side + IVT for the HO theorem; otherwise linear algebra |
| 3 | `ManyGoodsFactors` | n×m GDP functions, reciprocity, Jones–Scheinkman, weak Rybczynski, specific factors, translog, HO continuum (DFS) | 40 | high | 2/3 | MWG Hotelling, IE `RealExchangeRate.DFSStatic` | Gale–Nikaido univalence; C² GDP functions; continuum of goods |
| A | `IndexNumbers` | Laspeyres/Paasche/Fisher bounds, Diewert exactness (Fisher, Törnqvist via translog quadratic identity), productivity and terms-of-trade indexes | 35 | med | — | MWG `RevealedData`, Shephard | translog quadratic identity on ℝⁿ |
| 4 | `IntermediateInputs` | outsourcing on a continuum of inputs (Feenstra–Hanson), cutoff and its comparative statics, 3-factor cost duality, wage effects | 24 | med | 1/2 | MWG 15.D, `Cost`, IE `DFSStatic` cutoff lemmas | continuum of inputs (interval integrals, single crossing) |
| 5 | `GravityIncreasingReturns` | Krugman CES monopolistic competition, gravity, Anderson–van Wincoop multilateral resistance, border effects, home-market effect | 38 | med | 4/4 | Tirole `DixitStiglitz`, IE `CESIndex` (generalise to N countries), Acemoglu `ExpandingVariety` | N-country CES price index; existence for (5.32) |
| 6 | `GainsFromTrade` | gains from trade with heterogeneous households and transfers, Kemp–Wan, Krishna–Panagariya, Ohyama | 26 | low–med | 3/3 | MWG `Profit`, `Cost`, welfare theorems | a GE setup with transfers; existence taken as hypothesis |
| 7 | `TariffsDumping` | small/large country tariffs, optimal tariff, monopoly and Cournot/Bertrand with tariffs, dumping, pass-through | 45 | med | 9/9 | MWG 10 surplus/DWL, MWG 12 Cournot, Tirole strategic substitutes, IE `PassThrough` | comparative statics (implicit function, stability conditions) |
| 8 | `QuotasSubsidies` | quota equivalence, quality upgrading under VERs, Bertrand VER, Brander–Spencer and Eaton–Grossman export subsidies, targeted subsidies | 34 | med–high | 3/5 | Tirole `Multiproduct`, Lerner, Stackelberg, logit; IE `CESIndex`, `DFSStatic` | multiproduct CES pricing with quality under a constraint |
| 9 | `PoliticalEconomy` | median voter tariff, Grossman–Helpman protection for sale, Bagwell–Staiger, Levy | 30 | med | 4/5 | MWG 15.D, `SinglePeaked`, median voter; Volume1 envelope; Acemoglu `MedianVoterGrowth` | chained envelope results; Bernheim–Whinston truthful schedules assumed in the book |
| 10 | `TradeEndogenousGrowth` | Romer/Grossman–Helpman variety growth in open economies, Feenstra (1996) scale effects, Bhagwati immiserising growth, Findlay–Grubert, Sato–Vartia and Feenstra (1994) variety-adjusted prices | 55 | med | 4/5 | IE `CESIndex`, Acemoglu `ExpandingVariety`, MWG 15.D | continuous-time asset pricing and t → ∞ limits |
| 11 | `Multinationals` | vertical and horizontal FDI, FPE set with a third activity, Markusen–Venables, Rauch–Trindade, incomplete contracts and the firm | 40 | med | 3/6 | MWG 15.D, IE CES, MWG envelope | FPE-set geometry (zonotope); implicit comparative statics |
| B | `DiscreteChoice` | logit and nested logit (McFadden GEV), E[max] = ln H + γ, CES as a representative logit consumer | 30 | med–high | — | IE CES, Micro Roy's identity, Mathlib `eulerMascheroniConstant` | no Gumbel/GEV distributions in Mathlib |

**Total survey estimate: about 450 new theorems.** Earlier programmes ended at 2–3 times their
survey estimate (Acemoglu: 2,020 estimated, 5,500 built), so expect 1,000–1,400.

## 3. What the surveys found in the text

About 70 printed errors, each checked against the rendered page and, where algebra is involved, a
Python script (`notes/feenstra/scratch/`). Most are misprints (equation cross-references,
subscripts, signs). The substantive ones:

- **False as stated:** p. 28 (Ch 1 appendix), CES iso-cost curves with different elasticities that
  meet once must meet twice: false when both elasticities lie on the same side of 1 (true for
  σ₁ < 1 < σ₂). p. 40 (Ch 2), the consumption point lies right of and below the endowment point:
  needs balanced trade (the book's fn 7 is a counterexample). Ch 5, home-market invertibility "for
  example if φⁱⁱ > φⁱʲ": false for 4 or more countries (explicit singular counterexample). App A
  fn 2: the conditions are inconsistent for linearly homogeneous `f`.
- **False logic:** pp. 86–87 (Ch 3), the Bernstein–Weinstein test `AB = I` holds automatically under
  exact full employment, so it cannot detect indeterminacy of production.
- **Proof gaps:** Ch 6, Kemp–Wan and Krishna–Panagariya ignore the change in intra-union prices
  (an extra term that sums to zero over the union: Kemp–Wan survives with transfers,
  Krishna–Panagariya needs an extra hypothesis). Ch 9, Bagwell–Staiger (b) shows only tangency
  (efficiency needs quasi-concave objectives). Ch 10, Feenstra (1996) rests on assumed asymptotics.
- **Missing hypotheses:** weak Rybczynski (3.9) needs `a_ij > 0`, `M ≥ 2`; Ch 4 single crossing
  needs `a_H/a_L` strictly increasing; Brander–Spencer/Eaton–Grossman omit reaction-curve slope
  conditions; App A Theorem 5 needs `w = ∇_v G`, Theorem 2 continuity in α, and the quadratic cost
  must be concave.
- **Understatement:** Trefler (1993a)'s solution is unique for all data with positive endowments
  (the determinant is `s^US ∏V`), not only almost all.

## 4. Decisions (settled by the user, 2026-12-24: all as recommended below, in **bold**)

1. **Folder and names:** **`InternationalEconomics/Feenstra/<Project>`, library `Feenstra<Project>`,
   namespace `Feenstra.<Project>`** (keeps the Obstfeld–Rogoff projects at the top level
   untouched; mirrors `EconomicGrowth/Acemoglu/`). Alternative: top-level folders like the
   Obstfeld–Rogoff projects.
2. **Dependencies (the biggest choice):** much of the book's theory is already proved elsewhere —
   MWG's 2×2 model (Stolper–Samuelson, Rybczynski, FPE), MWG duality (Shephard, Hotelling, Roy),
   Tirole's Dixit–Stiglitz and oligopoly results, LeanEconomics' fixed-point theorems, and the
   Obstfeld–Rogoff CES and DFS modules in this repo. **Depend, not copy:** path requires to other
   projects in this repo (Obstfeld–Rogoff and earlier Feenstra chapters) and pinned git requires
   to LeanMicroeconomics and LeanEconomics (import submodules only, never a library root), with the
   pin-consistency rule used in EconomicGrowth. This breaks with the Obstfeld–Rogoff precedent
   (Mathlib only, copied lemmas), so CI needs the full-cache rule EconomicGrowth uses for projects
   with more than one require. Acemoglu's EconomicGrowth projects are not yet pushed, so they
   cannot be git dependencies: anything reused from them (Trefler HOV, expanding variety, median
   voter growth) is proved again in Feenstra's own setting, or added later once those branches are
   on `main`. Alternative: Mathlib only, copy what is needed.
3. **Citations:** **equation numbers, named results and printed pages** ("p."), from the 2004
   Princeton edition.
4. **Scope:** **every analytic claim and analytic problem in; empirical sections (tests,
   regressions, data, tables) listed in the source maps as not formalised**; partial problems
   formalised in the part that is a claim.
5. **Order:** **book order, with Appendix A (index numbers) after Chapter 3** (Chapters 4 and 10 and
   the Chapter 3 GDP-function work use it) and Appendix B before Chapter 8 (logit demand).
   So: 1, 2, 3, A, 4, 5, 6, 7, B, 8, 9, 10, 11.
6. **Hard results:** the surveys flag four results the book uses but does not prove:
   Gale–Nikaido univalence (Ch 3, factor price insensitivity for n × n), McFadden's GEV theorem
   and the Gumbel distribution (App B), existence of the multilateral-resistance solution (5.32)
   (Ch 5), and Bernheim–Whinston truthful contribution schedules (Ch 9).
   **Prove the first three in the chapter that needs them (univalence for P-matrix Jacobians on
   rectangles; Gumbel/GEV built on Mathlib measures, logit and nested logit first; (5.32) by
   Brouwer from LeanEconomics); state Bernheim–Whinston as a hypothesis with a proved instance and
   ask about it after the book** (as decision 6 in the Acemoglu programme).
7. **Errors:** **recorded in each project's `docs/corrections.md`, with Lean counterexamples where
   the printed claim is false; nothing sent to the author.**
8. **Cadence:** **chapter by chapter without stopping, committing each chapter when green, and a
   report at the end** (as for the last part of the Acemoglu programme). Alternative: ask after
   blocks (1–3+A, 4–7+B, 8–11). The user added: continue to the end of the book without pausing.
9. **Git:** **a worktree from `origin/main` (`8dd8e67`), branch `feenstra-scaffold`, then one
   stacked branch per chapter; nothing pushed by the assistant.** The local checkout's untracked
   `PROPOSAL-ObstfeldRogoff-Ch1-3.md` is left alone.

## 5. Plan

Phase 0 (after your decisions): worktree and scaffold branch; this proposal moved into the repo;
the root README gains a Feenstra section; the CI matrix and cache rule; a dependency test on a stub
project (a path require to an Obstfeld–Rogoff project plus a git require to LeanMicroeconomics,
checking the Mathlib pin is untouched); tooling (project template with Apache headers and
`verify.py`, agent brief, merge recipe) copied from the Acemoglu programme. Then one chapter at a
time: base project with declared dependencies, two or three section agents in scratch copies, a
merge with clash checks, docs, `verify.py` in the real project, a commit on a stacked branch, the
README row and this proposal's status updated.

Status: proposal written and all nine decisions settled 2026-12-24. Phase 0 done (scaffold
commit). The whole book is done 2026-12-24: 1,916 theorems in thirteen projects, one stacked
branch per chapter in the order 1, 2, 3, A, 4, 5, 6, B, 7, 8, 9, 10, 11 (Appendix B was finished before
Chapter 7), each passing `verify.py`. Its main open items were closed afterwards, as follows.

Open items closed 2026-12-24 (621 further theorems; library total 2,537):

- **Appendix B:** the general GEV probability law.
- **Ch 9:** the truthful equilibrium with several lobbies (Bernheim–Whinston).
- **Solution paths:** the book differentiates equilibrium conditions without comment, and the first
  versions of the theorems assumed the solution paths differentiable. Chapters 1, 3, 5, 7, 8, 9, 10
  and 11 now have versions with the suffix `_solved` that prove it from the primitives and the
  equilibrium conditions, and versions with the suffix `_exists` that construct the path near one
  equilibrium. The original theorems are kept.
- **Ch 10:** an equilibrium with `L > L*` that satisfies the hypotheses of the Feenstra (1996)
  theorem exists for all parameter values.

Still open: the direction of footnote 18 in Chapter 10, to be checked against Feenstra (1996); the
cases where a path is still assumed differentiable, because the book gives no equation for it or the
equations do not determine it ((3.8) with more factors than goods, the free-entry results (7.26), the
quality path behind (8.13), Problem 11.3); Cardell's distribution result (B.17). The full lists are
in each project's `docs/corrections.md`, under "Not formalised and limitations" or the like.
