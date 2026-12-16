# Goldbach Centered Triangle / Stage 24
This continues the same signed finite-zero route, not a different
target. No complete proof or official submission.

Paper results (independently audited):
- MixedZeroTrim bounds the true mixed zero-response operator with
  multiplicities, so the largest and smallest responses on the stated
  sides can be removed at the available shell budget.
- MixedPeakPersistence gives a necessary condition for a genuine peak:
  many height shells must contribute with a common sign; within each
  selected shell a common set of actual, moderate-size responses
  persists across a quantified neighborhood. This neither proves
  that such alignment happens nor rules it out.

Lean 4.36 checked modules (see included local logs):
- BlueCriticalUnit: unit critical-zero counts with multiplicity
  from the permitted RH premise, without a large-t restriction.
- BlueEntireRectangle: cased rectangle contour identity for every
  entire test W at safe heights, with multiplicities and pole at 1,
  from the official-derived BlueRHBase. This does NOT yet formalize
  the concrete Fourier--Mellin test, its inversion and residue error.
- BlueMellinEntire: the Mellin transform of a continuous compactly
  supported test bounded away from zero is entire, so the exact
  rectangle formula applies to the modulated test class. The
  inversion wrapper still assumes absolute vertical integrability;
  the concrete contour errors and signed analytic bound remain.
- MixedThreshold and MixedPersistent: finite Cauchy/threshold
  bookkeeping and a common surviving set over neighboring centers.
  They take the numerical analytic estimates as hypotheses.

The Lean logs show only propext, Classical.choice, Quot.sound; the
frozen theorem itself is not in this archive. The source trail for
BlueRHBase and its Apache 2.0 notice are supplied. To replay in the
pinned project, compile the included BlueRHBase (then the two modules
that import it), and MixedThreshold before MixedPersistent, with
their directory on the project's Lean search path. No older
Anthropic Lean package is claimed to have been imported.

Compile BlueMellinEntire after BlueEntireRectangle.
