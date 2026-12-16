# Goldbach Centered Triangle / Stage 21
Independently audited paper results. No new Lean theorem, complete
pointwise proof, or official submission.

- AdaptiveGridTZ: avoid the naive alias loss on a sparse arithmetic
  grid by using the common underlying reduced rational of the folded
  frequencies. The true high alias band has an RMS below the adaptive
  target on each preselected grid in the stated range
  D<=X^(1/3-epsilon); this is not a supremum estimate.
- GridMax: use a single local maximal-function bound for the low
  band and the above alias estimate for the rest. This controls the
  squared maximum over admissible j after an average, even for
  simultaneous coverage of the corresponding grid cells. Each grid
  offset is chosen beforehand. It is not a maximum over offsets or
  a claim that every point of an exceptional cell is actually large.
- HighSevenTwelfths: true high frequency ordinary RMS down to
  V>=X^(7/12+delta), any fixed delta>0, via the 2026 prime exponential
  sum result of Maynard--Pandey--Radziwill, arXiv:2608.14777 Theorem 1.1,
  plus fixed-modulus density. All Dirichlet approximations are in
  lowest terms. The earlier three-fifths version is an independent
  fallback. Neither claim is a pointwise bound.
- PersistentSignInteriors: deep portions of exceptionally long
  constant-sign regions can be removed from the actual prime response
  under a soft interior cutoff. Neither their edges nor the whole
  surviving signed response are removed.

Compare domains before combining any of these reductions. The
sparse-grid pointwise criterion from Stage 20 remains open.
