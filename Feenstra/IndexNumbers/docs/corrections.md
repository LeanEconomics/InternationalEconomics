# Corrections and departures: Feenstra Appendix A

Robert C. Feenstra, *Advanced International Trade: Theory and Evidence* (Princeton University Press,
2004), Appendix A, "Price, Productivity, and Terms of Trade Indexes", pp. 410–428. Pages are the
printed pages. Lean names are relative to `Feenstra.IndexNumbers`; names from other projects are
qualified. Every book item is located in the [source map](source-map.md).

## Corrections

1. **Footnote 2, p. 414 (false as printed).** Printed: for any linearly homogeneous f the parameters
   A can be chosen with (q*ᵀAq*)^{1/2} = f(q*), Aq* = f_q(q*) and A = f_qq(q*). True: Euler gives
   f_qᵀq* = f(q*) > 0 and f_qq q* = 0, so A = f_qq forces Aq* = 0 ≠ f_q; the three are inconsistent.
   Correct choice A = f f_qq + f_q f_qᵀ: then F(q) = (qᵀAq)^{1/2} has F(q*) = f, gradient Aq*/F(q*)
   = f_q (note: Aq* itself equals f(q*) f_q, so the printed "Aq* = f_q" is also off by the factor
   f(q*)), and Hessian A/F − (Aq*)(Aq*)ᵀ/F³ = f_qq. Lean: `footnote_2_inconsistent`,
   `footnote_2_printed_false` (f = (q₁q₂)^{1/2} at (1,1)), `footnote_2_corrected`. The value,
   gradient and Hessian of f are taken as data satisfying the Euler relations (not derived from a
   function f).
2. **Dual unit cost (pᵀBp)^{1/2}, p. 414 (missing hypothesis).** The text offers c(p) = (pᵀBp)^{1/2}
   for symmetric invertible B, implicitly as a cost function for which (A.9) holds. True: the Fisher
   identity (A.10) holds for every symmetric B (`theorem_1`), but the bounds (A.9) need concavity,
   i.e. the reverse Cauchy–Schwarz inequality (p⁰ᵀBp⁰)(p¹ᵀBp¹) ≤ (p⁰ᵀBp¹)²
   (`diewertQuadratic_bounds_of_reverseCS`, instance B = [[1,2],[2,1]] in
   `diewertQuadratic_reverseCS_instance`). For positive semidefinite B the bounds are reversed, P_L
   ≤ c(p¹)/c(p⁰) ≤ P_P (`diewertQuadratic_bounds_reversed_of_posSemidef`); for B = I, p⁰ = (1,2), p¹
   = (2,1): P_P = 5/4 > 1 = c(p¹)/c(p⁰) (`equation_A_9_quadratic_printed_false`).
3. **p. 415, equation reference (misprint).** "ratio of the unit-cost functions in (A.11)" should be
   (A.10). Prose; no Lean statement.
4. **p. 415, wrong word (misprint).** "Paasche and Laspeyres output indexes" before Theorem 2 should
   be input indexes. Prose; no Lean statement.
5. **Theorem 2, p. 415 (missing hypothesis).** The IVT step needs α ↦ C(p, α)
   continuous on [0,1] (and C(p⁰,α) ≠ 0). Lean: `theorem_2` assumes it; `theorem_2_abstract` is the
   IVT step; `theorem_2_abstract_without_continuity_false` shows the step fails for a discontinuous
   family (I did not build a technology whose mixture cost is discontinuous, so this counterexample
   is at the level of the index family, not of technology sets); `theorem_2_instance` shows the
   hypotheses are satisfiable (single-point technologies with different input requirements).
6. **p. 416, sentence before Theorem 3 (misprint).** Printed: the geometric mean of P⁰(p⁰,p¹,y¹) and
   P¹(p⁰,p¹,y¹) equals P_T. True: (A.16) uses P⁰(p⁰,p¹,y⁰) (`theorem_3`). Counterexample to the
   sentence: `theorem_3_sentence_printed_false` (two inputs, one output, φ = (1/4,−1/4): the
   sentence's left side is e^{3/4}, P_T = e^{5/8}).
7. **Theorem 2 for the GDP index, p. 420.** ("continues to hold as stated"). Printed: the
   intermediate-value result holds for (A.26). True: it needs α ↦ G(p, α) continuous on [0, 1], with
   G(p⁰, α) ≠ 0 The proof applies `theorem_2_abstract` to −P, because the endpoint bounds are
   reversed. Corrected: `theorem_2_gdp`. Counterexample to the IVT step without continuity: A1's
   `theorem_2_abstract_without_continuity_false`.
8. **R_P misprint, p. 426.** Printed: R_P ≡ R(p¹, v¹) = G¹(p¹, v¹)/G¹(p¹, v¹), which is identically
   1. True: R_P = G¹(p¹, v¹)/G⁰(p¹, v¹), as (A.33) gives. `productivityIndex` uses (A.33).
   Counterexample: the printed formula is 1 by definition, so no separate theorem.
9. **Theorem 5, missing hypothesis: common second-order terms, p. 426.** Printed: "translog form in
   (A.27)–(A.29)", and (A.27) gives every parameter a superscript t. True: (A.34) needs γ, δ, φ
   common to the two periods (as Theorem 4 assumes for γ). Only α₀, α, β may change. Corrected:
   `theorem_5` (hypotheses `hcγ hcδ hcφ`). Counterexample: `theorem_5_printed_false`. It has one
   good and two factors, p = 1, v⁰ = (1, 1), v¹ = (e, 1), δ⁰ = 0 and δ¹ = −¼[[1, −1], [−1, 1]]. All
   of (A.28)–(A.29) hold, q is revenue maximising and nonzero, and factor prices are competitive and
   positive. Then (R_L R_P)^{1/2} = e^{−1/16}, but the right side is 1.
10. **Theorem 5, missing hypothesis: factor prices, p. 426.** Printed:
   Q_T(w⁰, w¹, v⁰, v¹) with w never tied to G. True: it needs wₖᵗvₖᵗ = Gᵗ ∂ln Gᵗ/∂ln vₖ, that is wᵗ
   = ∇_v Gᵗ (`diewertMorrisonFactorShare_hasDerivAt` shows that the hypothesis says exactly this).
   The sentence "p'q = w'v under (A.29)" also needs it (`diewertMorrison_factorIncome`). Corrected:
   `theorem_5` (hypotheses `hw₀ hw₁`). Counterexample: `theorem_5_without_factorPrices_false` uses a
   constant technology, so all parameters are common, with w⁰ = w¹ = (1, 1) and v¹ = (e, 1).
11. **(A.35) index range, p. 426.** Printed: Σ_{i=1}^{N}.
   True: the sum runs over the M factors. `equation_A_35` sums over the factor type `κ`.
12. **Minor, p. 427.** "denoted by the Törnqvist price index P_T = (p_d⁰, …)" has a stray "=".
   This is only typographical.

## Not formalised and limitations

* Converse of (A.15): only ⟹ proved.
* The duality claim "the cost function of (qᵀAq)^{1/2} is y(pᵀA⁻¹p)^{1/2}" is not proved as a
  minimisation; the quadratic cost is handled through Shephard quantities and its gradient.
  Correction 2 covers why the claim needs a restriction on B.
* The Hessian claim in `footnote_2_corrected` is the algebraic Hessian formula of (qᵀAq)^{1/2}; only
  first derivatives are proved as derivatives.
* Figures A.1–A.2 as geometry. Fig. A.1 has only a two-good numeric instance.
* No counterexample theorem for the R_P misprint: the printed formula is identically 1.

