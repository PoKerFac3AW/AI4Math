# OpenAI math ABC review for the Goldbach triangle

Pinned revision: 0a7d702ba75db81ba09de7600adeefcd637588c1.
Primary source prefix:
https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/

Read ABC/Main.lean, Effective/Main.lean, FiniteObstruction.lean,
Effective/Line/Nonvanishing.lean and Count/Main.lean at that revision,
all under OAI/NumberTheory/. The classical output uses an algebraic
finite obstruction and rational reduction; the effective module gives
radical bounds and cutoff/optimal-multiplier declarations. The
nonvanishing concerns auxiliary polynomials at admissible ratios,
not the complex line for the Riemann zeta function.
ComparatorChallenges/ClassicalABC.json permits the three standard
axioms; a configuration file alone is not an execution receipt. The
release toolchain is Lean 4.34.1, and no independent build or import
into the pinned 4.36.0 project is claimed. The older local checkout
at 231fff3d lacks ABC; remote raw sources were read instead.

Exact check against the cross-prime alias bottleneck: for distinct
primes p,q and integers 0<k<p, 0<l<q, consider nonzero e=kq-lp.
Divide the equality (with signs placed on the appropriate side) by
gcd(kq,lp). Neither p nor q divides this gcd. The radical of the
normalized product is consequently at least pq, while the largest
entry is strictly below pq. Even the radical bound with exponent
1 and unit multiplier already holds here. Thus the classical
or effective ABC conclusion does not constrain how close the two
aliases are, let alone control their signed sum. Highly powerful
triples might be another application, but current prime-power tails
are already dealt with by the separate triangle argument.

A more plausible idea is borrowed from ABC/Count/Main.lean:
use moment/concentration bounds to limit the constraints, then
construct one auxiliary object simultaneously adapted to multiple
coordinate systems. For Goldbach, an analogue could be one
normalized kernel over several scales with selected frequency
constraints. This is only a design idea: one must show that the
constraints leave a solution with bounded norm and preserve the
target main term, and bound the discarded true-prime correlations.
Do not replace any of these with a dimension count alone.
Another possible transfer is an explicit finite certificate AFTER
an analytic uniform tail bound, not instead of that bound.

The companion ExtendedRiemannHypothesis/Main.lean in the same
commit has a Mathlib RiemannHypothesis declaration. Its correctness
was not independently checked here. The frozen triangle already
assumes RH, so this declaration alone gives no new two-zero
correlation or fixed-N signed estimate.
