# Goldbach Centered Triangle / Stage 23
Research proofs and actual local Lean logs; no proof of the complete
pointwise statement and no official submission.

- Zeta23FiniteArc connects the precise Anthropic zeta23 explicit
  formula, zero multiplicity count and separated-frequency Hilbert
  inequality to the actual zero arc. It replaces the arc by a
  finite complex square over one common true zero list with an
  error O(sqrt(X) log²(2+U)), simultaneously for all stated cutoff
  radii U and centers n. The actual list was not numerically
  generated here, and the signed finite square is still unbounded.
  It uses ordinary RH as stated. The upstream Lean 4.33.0-rc2
  declarations are mathematical references, not imported into 4.36.
  The note also distinguishes known literature results that require
  stronger pair correlation or a symmetric smoothed weight.
- BlueReflectArea and BlueTreeParity are new checked Lean 4.36
  finite reflection lemmas. Odd reflection kernels erase like
  parities; symmetric tent kernels erase the mixed term instead.
  Compilation logs show the standard three axioms only. These
  formal lemmas do not prove the analytic estimate.
- WholeBoxMaximum (paper): instead of only averaging across integer
  N, the argument bounds a maximum over all N and cutoffs in each
  fixed dyadic box, averaged over the box index. The target holds
  at all centers in boxes passing this maximum test. Rare whole
  boxes can still be exceptional; not a uniform result.
- CurvedMinor (paper): enlarges the previously proven nonzero
  rational major region to the stated nonrectangular family. Its
  dependencies GridMajorArcs and GridMajorSigned are in Stage 22.
  It does not include the zero arc or all remaining minor arcs.

The phase contains different equivalent reductions and partial
estimates; do not intersect or combine error budgets without a proof.
