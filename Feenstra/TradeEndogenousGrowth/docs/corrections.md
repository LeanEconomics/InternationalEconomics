# Corrections and departures: Feenstra Chapter 10

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 10, "Trade and Endogenous Growth", pp. 338–370. Pages are the printed pages. Lean
names are relative to `Feenstra.TradeEndogenousGrowth`; names from other projects are qualified.
Every book item is located in the [source map](source-map.md).

## Corrections

1. **Problem 10.1(b), p. 368 — missing hypothesis.** Printed: `ŷ₁ > Â₁ > 0 > ŷ₂`. True: `ŷ₁ ≥ Â₁`
   and `ŷ₂ ≤ 0` always; the strict inequalities need a positive elasticity of substitution in at
   least one industry (with Leontief technologies the unit input requirements of good 1 fall exactly
   at rate `Â₁`, so `ŷ₁ = Â₁`, `ŷ₂ = 0`). Lean: `problem_10_1_b` (corrected), `problem_10_1_b_weak`,
   counterexample `problem_10_1_b_needs_substitution`. (Problem 10.1(a) also needs `θ₁ₖ, θ₂ₗ > 0`
   for strictness, as in Ch. 1's `equation_1_13`.)
2. **Problem 10.2, p. 368 — equation reference.** "the GDP function in (10.12)" should be (10.13).
   Lean: docstring of the ProblemsE1 module / `problem_10_2_a`.
3. **Numbering, pp. 340–341.** Two equations are labelled (10.1) (decomposition and TFP) and two
   (10.5) (theory and Harrison's estimating equation). Lean: `equation_10_1`, `equation_10_1_prime`;
   the estimating (10.5) is empirical and not formalised.
4. **(10.15), p. 347 — minor.** `ŷ₁ = Â₁(1+ε) ≥ Â₁` needs `Â₁ ≥ 0` (progress, as the text intends);
   for `Â₁ < 0` the inequality reverses. Lean: `equation_10_15` (hypothesis `0 ≤ Ah`).
5. **Problem 10.5, pp. 369–370.** The book prints `ṡ/s = ŵ − ġ/(L − αg) − [...]` and `Ṙ − ŵ = ρ −
   ṡ/s − ġ/(L − αg)` (and the same abroad). Since `s ∝ w(L − αg)/(E + E*)`, the term is `αġ/(L −
   αg)` in all three places. Corrected: `problem_10_5_share_hasDerivAt`, `problem_10_5_realRate`.
   Counterexample to the printed identity: `problem_10_5_printed_false` (σ = α = 2, L = 8, g(t) = t,
   t = 1: ṡ/s = −1/3, printed −1/6).
6. **Feenstra (1996) theorem, pp. 356–357, and Problem 10.5(a).** As printed the theorem rests on
   two unproved asymptotics: X̂ − X̂* → 0 ("we can safely presume") and (a) g → g_a, which is
   deferred to Problem 10.5. Problem 10.5(a) argues from s → 1, but s → 1 does not imply ṡ/s → 0,
   and the argument also needs αġ/(L − αg) → 0. Proved version: `feenstra1996` takes X̂ − X̂* → 0
   and (a) as hypotheses; `feenstra1996_of_problem_10_5` replaces (a) with ṡ/s → 0 and αġ/(L − αg) →
   0 (`problem_10_5_a`). Without X̂ − X̂* → 0, (b) fails: `feenstra1996_without_hypothesis_false`.
   No Lean counterexample was built for "s → 1 ⇒ ṡ/s → 0" (e.g. s = 1 − (1 + sin t²)/(4t)): see
   below.
7. **p. 357 text and footnote 18 (possible reversal; not confirmed against the original paper).**
   The text says trade brings an overall gain to the small country if η > σ + 1, and a potential
   loss if η ≤ σ + 1. Footnote 18 says the price index under free trade exceeds that under autarky
   for large t when η ≤ σ + 1. Take the book's own limits from theorem (b)–(c), the numeraire w* = 1
   (so p̂_y* = −g*/(σ−1)), and the fact that the home good's share of the foreign CES index tends to
   1 (its relative price falls without bound, by (c)). Then the foreign price index grows
   asymptotically at −[g_a* − (Δ−1)A]/(σ−1) − ΔA/[η(σ−1)] under trade, against −g_a*/(σ−1) in
   autarky. The difference is A(Δ − 1 − Δ/η)/(σ−1) = A(η − σ − 1)/[(σ−1)ησD], with D = 1 −
   (η−1)/(ησ) > 0. It is positive iff **η > σ + 1**. So the price index under trade eventually
   exceeds autarky exactly when η > σ + 1, the reverse of the printed direction. Intuition: for
   large η the relative final-good price barely moves, so the foreign country gains little from the
   home good and loses from its slower variety growth. Lean: `feenstra1996_footnote18` (the identity
   and the iff), `feenstra1996_priceIndex_tendsto`, `noSpillover_priceIndex_hasDerivAt`. Caveats:
   Feenstra (1996) Prop. 2 was not consulted, and its "weak additional condition" is not stated in
   the book. There is no `_printed_false` theorem, because the printed claim is not a precise
   statement, and the direction should be checked against Feenstra (1996) before this is treated as
   a misprint. A further remark (not formalised): with integrated capital markets, foreign
   expenditure obeys Ė*/E* = Ṙ − ρ, so foreign welfare ln(E*/P) also depends on how E* moves. The
   text's price-index argument leaves that term out.

## Not formalised and limitations

* Bhagwati (10.8)–(10.10) are proved with real functions (`HasFDerivAt` outputs, welfare and price
  path; c₁ depends on p only, by quasi-linearity), and (10.11)–(10.12) and the theorem as algebra on
  the resulting derivatives; the concrete economy instantiates `equation_10_8` with genuine
  functions (`immiserizing_example`). These versions take outputs and the price path as
  differentiable. The versions with suffix `_solved` (module `ImmiserizingSolved`) prove it from a
  production frontier, quasi-linear utility, foreign import demand and market clearing; the result
  is `bhagwati_solved`. They need a frontier with strictly decreasing slope and `∂²h/∂y₁² < 0`,
  `u″ < 0` and `dm₁*/dp ≤ 0` near the equilibrium, which the book leaves implicit; without the first
  the output need not be differentiable (`immiserizingSolved_output_needs_secondOrder`).
* (10.24)–(10.25) take `w` and `N` as differentiable. `equation_10_25_solved` derives this from zero
  profits at every date, cumulated R&D and the normalisation `E ≡ 1`. Zero profits alone determine
  only `w/N`.
* (10.20) is proved from the pointwise FOC `e^{−ρτ}/E = λe^{−R}`; deriving that FOC from the
  intertemporal problem (10.18)–(10.19) is Problem 10.3 (other agent).
* In (10.1)–(10.6) the growth-rate hypothesis `ŷ = Â + …` (10.1) is proved by `equation_10_1` from
  derivatives; the later items take it, and the markup FOCs, as equation hypotheses.
* The 2×2 cost-minimisation substitution identities `âᵢⱼ = …σᵢ(ŵ−r̂)` in Problem 10.1(b) enter as
  hypotheses (Jones's algebra, Ch. 1), not re-derived from unit-cost functions.
* No Lean counterexample to "s → 1 ⇒ ṡ/s → 0" (correction 6). It needs an oscillating path and a
  proof that its derivative does not converge, which is not cheap. The corrected theorem simply
  assumes the needed limits.
* The "s → 1" share limit in the footnote-18 rate theorem is a hypothesis
  (`feenstra1996_priceIndex_tendsto`), with a constant-path instance. Deriving it from lim(p̂_y −
  p̂_y*) < 0 would mean integrating a derivative bound, and was not done.
* The time paths in `feenstra1996` are paths of growth rates linked by (10.36)–(10.38) at each date.
  The level-to-rate steps ((10.37), (10.38)) are proved separately as `HasDerivAt` lemmas.
  `feenstra1996_solved` starts from the whole model in levels (`NoSpilloverEquilibrium`) and proves
  the paths differentiable and (10.36)–(10.39). It assumes that the cumulative interest rate `R` is
  differentiable. That is a condition on the numeraire: it holds when `E ≡ 1` or `w* ≡ 1`, and it
  cannot be dropped (`noSpillover_numeraire_needed`). The asymptotic hypotheses stay,
  and they can be met: for all `σ, η > 1`, `α, ρ > 0` and `L > L* > 0` an equilibrium that satisfies
  them exists (`noSpilloverEquilibrium_exists`, `feenstra1996_exists`). It starts from some large
  initial ratio `N/N*`. That every equilibrium with `L > L*` satisfies them, existence from a given
  initial ratio, and uniqueness are not proved.
* Not formalised: the traded-inputs welfare claim (pp. 357–358), the cited positive-spillover
  results (p. 358), and the empirical sections. These are listed in the source map.
* The autarky model (10.16)–(10.28) belongs to the other agent. Here only the steady-state
  conditions are restated locally (`spillover_steadyState_iff`, `spilloverGrowthRate`) for (10.32)
  and the theorem. A merge may want to identify `spilloverGrowthRate` with the other agent's g_a.


