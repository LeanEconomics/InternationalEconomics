# Corrections and departures: Feenstra Chapter 9

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 9, "Political Economy of Trade Policy", pp. 300–337. Pages are the printed pages.
Lean names are relative to `Feenstra.PoliticalEconomy`; names from other projects are qualified.
Every book item is located in the [source map](source-map.md).

## Corrections

1. **p. 300**: printed "General Agreement on Trade and Tariffs". The correct name is the General
   Agreement on Tariffs and Trade. Prose only, no Lean.
2. **p. 308 and p. 311, subscripts**: below (9.14′) the book prints `t_j = (p_j − p_i*)`, which
   should be `p_j*`. In (9.17) the numerator has `δ_i`, which should be `δ_j`. Both confirmed on the
   rendered pages. Correct forms: `equation_9_15`, `equation_9_17`. These are misprints, so there is
   no counterexample.
3. **pp. 308, 311, 312, equation references**: on p. 308, "(9.13)" appears twice where (9.14) is
   meant: the term `(1+α)y_j` first appears in (9.14), and the simplification to (9.14′) starts from
   (9.14). On p. 311, "substituting λ_o = λ_k n_o into (9.16)" should say (9.15). On p. 312,
   "computed from (9.16)" should say (9.15)/(9.17). All confirmed. Lean:
   `equation_9_14_unorganized`, `equation_9_14_prime`, `equation_9_17`.
4. **p. 309, free trade at λ_o ∈ {0, 1}**: the printed claim is false without owners in every
   industry. For λ_o = 1, an unorganised industry with `H_i = 0` and `y_i > 0` still gets `δ − λ_o =
   −1`, so `t_i ≠ 0`. Similarly, for λ_o = 0 an organised industry with `H_j = 0` gets `t_j ≠ 0`.
   The correct version assumes `H_i > 0` for all `i` and `Σ H_i ≤ L`; then λ_o = 0 forces `J_o = ∅`
   and λ_o = 1 forces `J_u = ∅`. Corrected: `grossmanHelpman_freeTrade`. Counterexample:
   `grossmanHelpman_freeTrade_printed_false` (H = (1, 0), L = 1, J_o = {0}, y = 1, m′ = −1, α = 1
   give `t_1 = −1/2`). The same holds in the λ_o = 0 case.
5. **p. 310, Gawande–Bandyopadhyay**: from β = (−0.000309, 0.000315), α = 1/β₂ + β₁/β₂ = 3173.6. The
   book prints 3,175, a rounding slip. Lean: `gawandeBandyopadhyay_recovery` (3173 < α < 3174). The
   Goldberg–Maggi values check (`goldbergMaggi_recovery`: α = 93.46, λ_o = 0.877).
6. **p. 336, Problem 9.2**: printed "where δ_o = 1 and δ_o = 0"; the second should be `δ_u = 0`
   (confirmed in the text). There is also a missing hypothesis: the claimed inequality uses the
   government's second-order condition `(1 − λ_o) y′(p_o) + (α + λ_o) m′ < 0`, which makes `1 − g_o
   y′(p_o) > 0` in the implicit derivative. It also needs α ≥ 0 and y > 0, y′ ≥ 0 at both prices.
   The book states none of these. Lean: `problem_9_2` (hypothesis `hsoc`). No counterexample was
   built for the case without the SOC.
7. **p. 307, (9.13b)**: it is labelled "for i ∈ J_u", but the same derivative holds for every
   organised `i ≠ j` too. The sum in (9.14), with Σ_{i∈J_o} H_i, uses it for those industries. The
   label is incomplete rather than wrong. Lean: `equation_9_13b` (any `i ≠ j`).
8. **Implicit hypotheses made explicit (not errors)**: (9.4) and (9.5) assume single-peakedness and
   `d²Vᵐ/dt² < 0`. (9.5) treats the tariff as a differentiable function of `1 − ρᵐ`; that is a hypothesis in
   `equation_9_5` and is proved in `equation_9_5_solved` and `equation_9_5_exists` from the
   second-order condition on an open interval of tariffs. The equilibrium tariff (9.15)
   assumes contributions in the region `W_j ≥ B_j` (hypothesis `hB`, included in
   `bernheimWhinstonTruthfulEquilibrium`, whose existence is Correction 16). Mitra's `NB′ < 0` is a hypothesis.
* (9.3), (9.5), (9.14′), (9.15) and (9.18) are correct as printed. All are proved.
* (9.15) is formalised in the book's `t/p` form (Grossman–Helpman write `t/(1+t)`).
9. **p. 318, the terms-of-trade effect.** Printed: the effect is "included in (9.25) by the terms
   G̃_τ and G̃*_τ*". True: G̃_τ and G̃*_τ* are the total derivatives, which are zero at the Nash
   equilibrium. The terms-of-trade terms are `G_p ∂p^w/∂τ` and `G*_p ∂p^w/∂τ*`. When they are
   nonzero, Nash tariffs violate `G_τ = 0`. Confirmed on the rendered page Lean:
   `bagwellStaiger_termsOfTrade_printed_false`.
10. **pp. 317–318, Theorem (b).** The proof shows only the tangency (9.27) from `G_τ = G*_τ* = 0`,
    and the
   first-order conditions do not imply efficiency. Counterexample
   `bagwellStaiger_b_foc_printed_false`: `G = −p + (τ−1)²`, `G* = p + (τ*−1)²`, `p^w = τ*/τ` meet
   every sign condition of the book. At (1, 1), `G_τ = G*_τ* = 0`, yet (2, 2) raises both
   objectives. The corrected theorem is `bagwellStaiger_b`. Hypotheses: `τ_A` maximises `G(p^w_A,
   ·)`, `τ*_A` maximises `G*(p^w_A, ·)`, `G` is strictly decreasing in `p^w` and `G*` strictly
   increasing. These are Bagwell–Staiger's own argument; no differentiability is needed.
   `bagwellStaiger_b_of_concave` derives the max from the FOC and concavity in the own tariff; the
   instance is `bagwellStaiger_b_example`. Quasi-concave objectives would not suffice:
   quasi-concavity of the reduced forms is not enough with a tangency/FOC point. It does not exclude
   a weak improvement for one country, and a quasi-concave function such as `τ³` can have a zero
   derivative at a non-maximum. The hypotheses that are needed are the own-tariff maximum (for
   example concavity in τ) and monotonicity in the world price.
11. **p. 326, Theorem (Levy 1997) (a).** It needs **strict** quasi-convexity of `U_m(k_w)`; p. 325
    asserts
   only quasi-convexity. Under quasi-convexity alone: `levy_a_weak` shows that, given strict
   bilateral gains, one voter *weakly* gains from multilateral free trade. Counterexample
   `levy_a_needs_strict`: `U₁ = min(k, 1)`, `U₂ = −k`, `k_a1 = 0`, `k12 = 1`, `k_w = 2`, `k_a2 = 3`.
   Both voters prefer multilateral free trade to autarky and both accept the bilateral agreement.
   Voter 1 is indifferent and voter 2 vetoes, so the bilateral agreement blocks multilateral free
   trade. Corrected: `levy_a` (strictly quasi-convex ⇒ for `k_w ≠ k12` one voter strictly gains) and
   `levy_a_no_stumblingBlock` (with the voting game, the multilateral deal is approved). The proofs
   do not need each median voter's dip k_m to lie below their own country's endowment: `levy_a` uses
   only `k_a1 < k12 < k_a2` and (weak) bilateral gains.
12. **p. 316, (9.24b).** Printed `G*_τ(p^w, τ*) = 0`; it should be `G*_τ*(p^w, τ*) = 0` (subscript).
    Misprint,
   seen on the rendered page; no Lean content.
13. **p. 330, (9.33).** Printed `max_{τ_j, t} Σ_i G_i[M_i(τ_i, t), τ_i, t]`; the choice variables
    are `τ_i`
   (subscript j/i). Misprint; `equation_9_33_separable` uses one index.
14. **p. 330, `dM/dτ < 0`, `dM/dt > 0`.** Asserted, not derived. Proved as `china_dM_dtau` and
    `china_dM_dt`
   from (9.30)–(9.31). They need `σ > 1`, `σ > γ` (the book's restriction, which is essential: with
   `σ < γ` the sign of `dM/dτ` flips), `F > 0`, `p_m < p_f`, `Q > 0`, and, for `dM/dt`, `M ≤ N_f`
   (implicit: `N_f − M` is a number of varieties). These are missing hypotheses rather than an
   error.
15. Missing hypotheses: Theorem (a) needs `G_p, G*_p ≠ 0` and `∂p^w/∂τ, ∂p^w/∂τ* ≠ 0`
   (`bagwellStaiger_a_book`); (9.27) needs `G_p, G*_p ≠ 0` (`equation_9_27_politicalOptimum`);
   (9.28) needs `m¹ ≠ 0` (`equation_9_28`).
16. **p. 307, existence of a truthful equilibrium.** The book accepts the Bernheim–Whinston result
   without conditions. It needs `α W + Σ_{J_o} W_j` to attain its maximum and `α W + Σ_S W_j` to be
   bounded above for every `S ⊆ J_o`. These are necessary and sufficient
   (`bernheimWhinston_equilibrium_iff`), and hold for continuous welfare on a compact set of prices
   (`bernheimWhinston_compact`). Counterexample without boundedness:
   `bernheimWhinston_unbounded_false` (`W_0 = q`, `W_1 = −q`, `W = 0` over `q ∈ ℝ`). Substituting
   (9.12) into (9.11) to get (9.11′) also needs `W_j(p₀) ≥ B_j`, which the book leaves implicit.
   Without it, schedules of the form (9.12) can support a policy that does not maximise (9.11′):
   `bernheimWhinston_region_needed` (two lobbies gain 1 each from policy 0, policy 1 is worth 3/2 to
   the government, `B_j = 5`: nobody contributes and policy 1 is chosen). These are missing
   hypotheses, not a misprint.
* Minor, not counted: p. 334, "between four and seven times": 1.30/0.34 ≈ 3.8 and 1.66/0.24 ≈ 6.9.

## Not formalised and limitations

* (9.15) needs a truthful equilibrium. Over all price vectors one exists only when the objectives are
  bounded above and the joint one attains its maximum (`protectionForSale_equilibrium_iff`); over a
  box of prices it always exists for continuous primitives, and (9.15) holds in every industry whose
  price is interior.
* The original theorems for (9.5) and Problems 9.1–9.3 take differentiable solution paths as
  hypotheses. The `_solved` versions prove differentiability from the first-order conditions, with
  the second-order condition on an open interval of tariffs (needed for (9.5) and for the organised
  industries only), and the `_exists` versions construct the paths from one solution. In (9.5) the
  functions `r′` and `m′` of the tariff remain primitives with derivatives.
* `equation_9_3_solved` and `medianVoter_optimalTariff_pos_solved` (and `_neg_`) assume that the
  cost-minimising unit inputs are differentiable in the relative factor price, so that outputs are
  differentiable; the book uses `m′(p)` without comment. The two-by-two model itself gives only
  continuous inputs.
* The Mitra lobby comparative statics are proved in global (finite-change) form, not as the book's
  differential `dn_o/n_o < −dλ_k/λ_k`.
* Name clash risk at merge: `medianVoter…` and `grossmanHelpman…` prefixes, and the structure
  `ProtectionForSaleEconomy`, might also be used by the pp. 315–337 agent (for example in Levy's
  median voter or in the two-country G).
* In the original theorems of the two-country model the differentiability of `p^w(τ, τ*)` is a
  hypothesis. In the `_solved` versions it is proved from market clearing with `m′ < 0 < x*′` on
  open intervals of prices; existence is local, near one equilibrium (`twoCountryPrice_exists`).
* In `china_foc_solved` the province's profit base `R(M) = M π_m` and the rest of its objective are
  given differentiable functions of `M`; only the path `M(τ)` is solved for.
* `p(k_w)` decreasing in the integrated equilibrium (needs a 2×2 HO demand side), and the envelope
  sign of `U_m` near autarky. Both enter as hypotheses or are not formalised.
* Levy (b) as a full monopolistic-competition HO model. The book's argument is verbal; it is
  formalised in reduced form (variety gain + price loss).
* Grossman–Helpman's large-country tariff formula, the symmetric "PP meets EE at A" claim and point
  B: asserted in the book without a model.
* (9.34) and the estimates (Branstetter–Feenstra 2002; empirical).


