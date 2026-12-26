# Corrections and departures: Feenstra Chapter 3

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Chapter 3, "Many Goods and Factors", pp. 64–98. Pages are the printed pages. Lean names are
relative to `Feenstra.ManyGoodsFactors`; names from other projects are qualified. Every book item is
located in the [source map](source-map.md).

## Corrections

1. **Lemma (Samuelson 1953–54; Nikaido 1972), p. 68: existence is false as printed.** The text says
   that under (3.6), for all w ≫ 0, the system (3.1) has a unique solution w ≫ 0 for *all* p ≫ 0.
   Take the Leontief technology c₁(w) = w₁, c₂(w) = 2w₁ + w₂. Its A = [[1,0],[2,1]] is a P-matrix
   with leading minors 1, 1, so (3.5) holds and (3.6) holds with b = B = 1. Yet p = (1,1) would need
   w₂ = −1. What is true is uniqueness (factor price insensitivity), which is all the text uses
   afterwards. Lean: corrected `factorPriceInsensitivity`; counterexample
   `factorPriceInsensitivity_printed_false` (with `fpiLeontief_conditions`).
2. **Lemma's hypothesis (note, no counterexample).** (3.5)/(3.6) bound only the *leading* principal
   minors. The Gale–Nikaido theorem used here needs *all* principal minors positive (a P-matrix),
   and that is the hypothesis formalised. Whether Nikaido's bounded-leading-minor condition alone
   gives uniqueness on the orthant is not formalised.
3. **Weak Rybczynski, p. 69: missing hypothesis.** "Some output falls" needs, for instance, aᵢⱼ > 0
   and a second factor (M ≥ 2). With A = I (nonsingular, aᵢⱼ ≥ 0) the unique solution of (3.9) for
   factor 1 is x = (1, 0), and no output falls. Lean: `weakRybczynski`; counterexample
   `weakRybczynski_printed_false`.
4. **Misprint, p. 69 (twice):** "Figure 1.9" should be Figure 1.11 (the FPE parallelogram). (Figure
   1.9 is the Rybczynski diagram, Figure 1.11 the parallelogram 0A₁0*A₂.) No Lean content.
5. **fn 9, p. 76.** Printed: (3.16) and symmetry make the translog *cost* function HD1 in prices.
   True: the translog *GDP* function (3.15) (Problem 3.2(a) says so). Lean: `problem_3_2_a`,
   `equation_3_16`. No counterexample needed.
6. **fn 16, p. 82.** Printed: the 7 × 6 matrix `[φ_ik]` has 35 free parameters "after taking into
   account (3.16)". (3.16)'s restriction on φ is on column sums `Σᵢ φᵢₖ = 0` over all goods; imposed
   on the 7 × 6 block it would leave `6 · 6 = 36` parameters (and it cannot be imposed, since the 7
   sectors are not all goods). The count 35 = 42 − 7 is the row restriction `Σₖ φᵢₖ = 0` of
   **(3.17)**. Lean: corrected `footnote_16` (35 under (3.17)), `footnote_16_total` (77);
   counterexample to the printed version `footnote_16_printed_false` (36 ≠ 35 under (3.16)).
7. **pp. 86–87, the Bernstein–Weinstein test.** Printed: one estimates (3.10) and tests `AB = I_M`
   (3.27); failure is taken to mean production is indeterminate. True: if full employment `AYᶜ = Vᶜ`
   holds exactly in every region (the first test, which the text says passes), the OLS coefficients
   satisfy `A B̂ = A Y Vᵀ(VVᵀ)⁻¹ = I_M` identically, for any `N ≥ M` and however indeterminate
   production is (with an intercept as well: `A · intercept = 0`, `A · slopes = I_M`). So (3.27) can
   fail only through failures of full employment or noise, and passing it says nothing about
   determinacy. Lean: the identity `bernsteinWeinstein_identity` (and `_regressors`, `_intercept`);
   `bernsteinWeinstein_test_uninformative` (with `M < N` and one region producing every good: `AB =
   I_M` *and* production indeterminate); counterexample `bernsteinWeinstein_test_printed_false` (2
   factors, 3 goods, 2 regions: `A = [[1,1,1],[1,2,3]]`, `Y = [[1,1],[1,2],[1,3]]`, `det(VVᵀ) =
   36`). (This concerns the book's account; Bernstein–Weinstein's own procedure may differ.)
8. **Misprint, (3.34b), p. 92.** It is printed `y*(z) = α(z)[(wL + rK) + (w*L* + r*K*)]/c(w*, r*,`
   and the argument `z)` is missing. It should be `/c(w*, r*, z)` for z ∈ (z*, 1]. The corrected
   statement is `equation_3_34b` / `equation_3_34`.
9. **Missing hypothesis, single crossing, p. 91.** The book assumes no FIR in the weak form (a_K/a_L
   *nondecreasing* in z) and concludes that CC and C*C* "can intersect at most once". That is false
   in the weak form. With c = w + r for every good and (w,r) = (1,3), (w*,r*) = (3,1) (so w/r <
   w*/r*), the curves coincide at every z. What is true:
   - with weak no-FIR, the relative cost is nondecreasing (`hoContinuum_singleCrossing`);
   - with strictly increasing a_K/a_L it is strictly increasing, so the crossing is unique
     (`hoContinuum_singleCrossing_strict`, `hoContinuum_crossing_unique`).

   The counterexample is `hoContinuum_crossing_unique_printed_false`. The book only "expects" the
   step; it is proved here from Shephard's lemma, HD1 and no FIR. The proof differentiates
   c(t,1,z')/c(t,1,z) in t. Its derivative has the sign of a_L(z')a_K(z) − a_K(z')a_L(z) ≤ 0.
10. **Missing hypothesis, chain proposition, p. 93.** "All the goods [0, z*) … having a higher
   labor/capital ratio … than all the goods (z*, 1]" needs strict no-FIR. The same uniform example
   gives equal ratios. The weak form is `hoContinuum_chain`, the strict form
   `hoContinuum_chain_strict`, and the counterexample `hoContinuum_chain_strict_printed_false`.
11. **Imprecision (not a formal error), p. 91.** The book says c(w*, r*, z) "need not even be a
   continuous function" and then assumes continuity. The existence of a crossing good z* with equal
   costs (`hoContinuum_crossing_exists`) uses that continuity. Without it, the argument only gives a
   cutoff between the two cost-ranking sets.

## Modelling choices / limitations

* `HOContinuumTechnology` takes Shephard's lemma (`HasDerivAt` of c in w equals a_L) and cost
  minimality (the bundle at (w,r) is feasible at any (w',r')) as fields, rather than deriving them
  from the sInf definition (3.29) for a general f. Ch 1 proves Shephard for its two-sector model.
  Deriving it for a parametric family of f(·,·,z) was not attempted. Non-vacuity: the Leontief
  instance satisfies every field, and its unit cost is computed from (3.29)
  (`hoContinuumUnitCost_leontief`).
* Strict FIR is passed as an extra hypothesis `∀ x y > 0, StrictMonoOn (fun z => aK x y z / aL x y
  z) (Icc 0 1)`.
* The four-equation equilibrium (existence and uniqueness of (z*, w, r, w*, r*)) is not formalised.
  The book only counts equations.
* The comparative statics of Figure 3.11 in w/r are not derived in the text, so not formalised. The
  z*-monotonicity of D is proved (`figure_3_11_antitone`).

## Not formalised and limitations

* The Gale–Nikaido theorem is proved in full generality: any finite index type, any rectangle ∏ Iᵢ
  of intervals, F differentiable at each point of the rectangle. The proof uses no sign reversal by
  Cramer's rule, then Gordan's alternative by Hahn–Banach, then semipositivity, then a minimisation
  argument by induction on blocks, then reflection. Only the N = 2 minor characterisation is stated
  (`univalenceIsPMatrix_fin_two_iff`).
* (3.4a)/(3.4b) assume differentiability of G, as the text does ("require differentiability of the
  GDP function"). C² is the hypothesis for (3.4c) and Jones–Scheinkman.
* The specific-factors comparative statics (3.13), ↑K₁ and ↑L are formalised as in the text: totally
  differentiated equilibrium conditions with the derivatives as real numbers. Global
  (non-infinitesimal) versions are proved for the wage effects of p₁ and K₁. The `_solved`
  versions start from the equilibrium conditions instead and prove that the derivatives exist. They
  need `fᵢLL < 0` at the equilibrium: with `fᵢL` strictly decreasing only, the solution can fail to
  be differentiable (`specificFactors_solved_needs_secondOrder`).
* (3.8) and Jones–Scheinkman also have `_solved` versions, in which factor prices are found from
  zero profits with N = M and A nonsingular. With M > N zero profits do not determine factor
  prices, so there (3.8) stays a statement about a given differentiable path.
* Problem 3.1 is not formalised: it needs a demand side, and part (b) is open-ended.
* "For most price vectors there is specialisation in M goods" (p. 84): needs a basic-optimal-
  solution theorem for linear programs; only the measure-zero statement for break-even prices is
  proved.
* Figure 3.8's region "between the two chains" equals the zonotope (2-D, goods sorted by
  labour/capital ratio): only the zonotope description and membership of the chain points are
  proved.
* Zero-profit with general (non-Leontief) unit costs `cᵢ(w)`: the non-genericity result is for fixed
  techniques `A`.
* (3.23), Problem 3.3(c): see the source map.

