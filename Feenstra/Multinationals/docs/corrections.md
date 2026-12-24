# Corrections and departures: Feenstra Chapter 11

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 11, "Multinationals and Organization of the Firm", pp. 371–409. Pages are the printed
pages. Lean names are relative to `Feenstra.Multinationals`; names from other projects are
qualified. Every book item is located in the [source map](source-map.md).

## Corrections

1. **(11.5′), p. 388 (misprint, wrong wage).** Printed: plant profit `… Yʲ − wⁱαʲ`. True: the plant
   fixed cost is paid at country `j`'s wage, `− wʲαʲ` (as (11.6) on the same page uses). Lean:
   `equation_11_5_prime` (corrected), `equation_11_5_prime_printed_false` (σ = 2, β = 1, wʲ = 1, pʲ
   = 2, Pʲ = Yʲ = 2, αʲ = 1, wⁱ = 2: profit 0 vs printed −1).
2. **p. 384 (misprint, wrong sector).** Printed: "any firm in sector 1 would choose the country with
   lowest wage of skilled labor for headquarters". True: sector 2 (the differentiated good; only its
   activity splits into headquarters and production). Wording error; supporting Lean:
   `vertical_sector2_splits`, `verticalZonotope` (sector 1 keeps one activity vector). No
   counterexample (not a claim).
3. **Markusen–Venables theorem (c), p. 389 (missing hypothesis).** Printed: horizontal
   multinationals are more likely when GDPs are "higher or more similar". The text's argument holds
   prices, price indexes and wages fixed (fn 12–13). With that hypothesis stated: "higher" (both
   GDPs scaled up, shares fixed) is true for (11.6), (11.6′) and (11.7) (`markusenVenables_c_size`);
   "more similar" (same sum, larger product) is true for (11.7) when the two cost terms
   `σwⁱαⁱ(pⁱTⁱʲ/Pʲ)^{1−σ}` and `σwʲαʲ(pʲTʲⁱ/Pⁱ)^{1−σ}` are equal
   (`markusenVenables_c_similar_symmetric`). Without that symmetry it is false even with prices
   fixed: σ = 2, T = 2 both ways, prices/indexes/wages 1, αⁱ = 13/100, αʲ = 1/100: GDPs (3/5, 2/5)
   satisfy (11.6) and (11.6′), the more similar (1/2, 1/2) violate (11.6′)
   (`markusenVenables_c_similarity_printed_false`); and for (11.7) itself with Tⁱʲ = 2, Tʲⁱ = 1, αⁱ
   = 1/5, αʲ = 7/500: holds at (4/5, 1/5), fails at (1/2, 1/2)
   (`markusenVenables_c_similarity_11_7_printed_false`). This sharpens survey item 4 (which only
   noted the fixed-price reading): fn 13's "only by a small amount" fails when fixed or transport
   costs differ across countries.
4. **(11.7), p. 389 (not an error; recorded).** The text calls (11.7) a necessary condition; it is
   not sufficient: `equation_11_7_not_sufficient` ((11.7) holds, (11.6′) fails).
5. **Mundell end state, p. 379 (imprecision).** Printed: "both economies are in autarky" and (p.
   380) country 1's residents, after paying `rK*`, are back at their original consumption. Both hold
   only with "autarky" read as production = all spending located in the country: the payment `rK*`
   to foreign capital must be made in goods, a bundle `(rK*/GDPʷ)Yʷ` proportional to world output,
   so country 1's residents do trade (they export that bundle). What is true, and proved: absorption
   located in country 1 equals its production, residents' income is the original GDP, country 1
   imports neither good, the tariff collects nothing (`mundell_end_state`), and prices and factor
   prices are the free-trade ones (`mundell_rental_unchanged`). The "tariff becomes
   prohibitive/redundant" claim is derived exactly in that form (zero imports at the free-trade
   price).
6. **p. 404, (11.16), missing domain hypothesis.** As printed, the left side of (11.16) "approaches
   infinity as (w/w*) → ∞". For k < 1/2 the equation is valid only while P < 1, i.e. on [1, x̄) with
   x̄ = (1 − 2k)^{−1/γ}. The left side tends to +∞ as x → x̄⁻. Read as a formula beyond x̄ it is
   negative and does not tend to infinity. For k ≥ 1/2 the printed statement holds. Uniqueness and
   existence (part (a)) still hold on the domain, as the survey said; confirmed.
   - Corrected: `rauchTrindadeDomain_iff_of_lt_half`, `rauchTrindadeLHS_tendsto_of_lt_half`,
     `rauchTrindadeLHS_tendsto_of_half_le`, `rauchTrindadeLHS_unbounded`, `rauchTrindade_a_ratio`,
     `rauchTrindade_a`.
   - Counterexample: `rauchTrindadeLHS_printed_false` (γ = 1, k = 1/4: LHS(x) < 0 for all x > 2).
7. **p. 404, Theorem (c) and (a), implicit hypotheses (not an error).** (c) needs L < L*. If L = L*
   then w = w* for every k, and nothing moves strictly. (a) is uniqueness among equilibria with w ≥
   w* and P < 1, the book's maintained case (pp. 402–403). This is recorded in the hypotheses of
   `rauchTrindade_c` and `rauchTrindade_a`.
8. **p. 404, wording in the proof of (b) (minor, not formalised).** "the term multiplying the
   integral goes to infinity (meaning that w/w* goes to zero)" cannot be literal, since w/w* ≥ 1 on
   the domain. The intended statement is that the left side would blow up. The formal proof
   (`rauchTrindade_u_bound`) gives the bound 1 − x^{−γ} ≤ 4k(L*/L − 1)/3, which forces x → 1.

## Not formalised and limitations

* `lake build` of `Mundell` and `VerticalMultinationals` (environment issue above).
* Footnotes 8 and 10 and the region-`0²R′S′Q′` trade patterns (figure-specific, no derivation in the
  text). The minimum-trade selection itself is not formalised as an optimisation; its allocation in
  region `0¹S′Q′` is (`vertical_hq_export`, `vertical_current_account`).
* The one-sector model takes output `y(K)` at fixed `L` with derivative `f_K` (hypotheses
  `HasDerivAt`, antitone), and Euler's identities as hypotheses; instance `√(LK)` provided.
* Mundell's end state is proved at fixed unit requirements (linear algebra) plus Ch 1's factor price
  insensitivity; the demand side (identical homothetic tastes) is the proportional rule `D =
  (income/GDPʷ)Yʷ`, not derived from preferences (as in Ch 1's FPE set module).
* Problem 11.1 re-derives the three-line Rybczynski derivative (Cramer's rule) instead of citing
  Chapter 1's `equation_1_14`.
* Theorem (d): `rauchTrindade_d_deriv` assumes that the derivative exists;
  `rauchTrindade_d_deriv_solved` proves it from (11.16). At `L* = L` the derivative is one-sided,
  because the model is stated for `L* ≥ L`. "Increasing in k" and the derivative-form limit are
  `rauchTrindade_d_elasticity_strictMono_k` and `rauchTrindade_d_elasticity_limit`.
* Problem 11.2: in `problem_11_2` the signs p′ < 0 and r′ > 0 are hypotheses. The versions
  `problem_11_2_solved_global` and `problem_11_2_solved` derive them from a 2×2 general equilibrium.
  Added there, since the problem leaves it open: foreign capital is paid in the exportable good, so
  that good 2 clears at home; both goods are produced; for the derivatives only, the labour
  requirements are differentiable and u″ < 0 at the equilibrium. Problem 11.3's endpoint equality
  uses the Mundell/footnote 5 result (`mundell_end_state`, pp. 378–380). Only its income identity is
  proved here.
* Problem 11.6 (b) is "illustrate". It is formalised in one concrete Ricardian specification
  (complete specialisation, equal Cobb–Douglas shares), stated as such.
* No pp. 376–396 material was needed beyond the identity above. No prefixed local copies of Mundell
  or Markusen–Venables were made.



