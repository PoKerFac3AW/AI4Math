# Goldbach Centered Triangle / Stage 26
The same signed finite-zero route. No proof of the frozen triangle
statement, and no official submission.

**New Lean result.** GoldbachShortInterval.compact_mellin_explicit
passes pinned Lean 4.36 with the three standard axioms only. Under RH
it gives the limit of the zero sum with multiplicity for a smooth
complex compact test on the positive axis, with the polar main
term, the exact prime sum, and the retained left-line integral.
This is the complete smooth-test contour identity, not a uniform
bound on its left-line integral, not the quantitative finite cutoff,
and not the triangle theorem. Compile previously bundled BlueRHBase
(Stage 24, including license), BlueEntireRectangle, BlueMellinEntire,
then BlueMellinVertical, BlueMellinRight, BlueMellinLeft (Stage 25),
and the new BlueMellinStrip, BlueMellinHorizontal, BlueMellinExplicit
in order.

**Focused test on the whole zero arc.**
- WholeZeroArcCondition gives a sufficient same-x height-summed
  Montgomery bound. This bound is not an assumption of the frozen
  theorem and is not a conclusion of ordinary RH used here;
  the ordinary bound remains one logarithm too large. Earlier
  averaged theorems do not give this fixed-x result. The companion
  papers being compared include Goldston--Suriajaya arXiv:2110.14250
  Theorem 5(B) (additional correlation assumption), and Carneiro et
  al., A Tale of Three Integrals, Theorem 1 (an alpha average, not a
  pointwise bound).
- WholeSignedSelberg tests a different treatment of the same sum:
  subtract the true low-frequency Selberg model in both variables
  without losing signs. The result isolates one high-frequency
  correlation. Its existing L2 inequality still gives only the
  extra-log bound over all the shells. This is a record of the
  focused attempt and its exact remaining test, not a new closure.

The whole-zero-arc statements concern the specified height range and
do not imply control of other arcs. Neither paper assumes the needed
conclusion in any Lean module.
