# Goldbach Centered Triangle / Stage 22
Checked paper results, not a new Lean theorem or complete proof.

- GridMajorSigned, with the earlier GridMajorArcs comparison: in the
  sharp low-pass the aggregate of all nonzero rational major arcs
  of denominator 2<=q<=X^(1/4-epsilon) has a true pointwise signed
  bound O_epsilon(X log² X). This improves the earlier individual-shell
  bound and is not an estimate for an arbitrary inserted multiplier.
  The zero arc beyond the already-settled extreme low band and the
  remaining minor arcs are still in the problem.
- ActualPeakTree: use the SAME exact centered triangle coefficients and
  take dyadic conditional means on the integers. Bounded signed
  differences give a joint maximal tail bound, which limits but does
  not exclude exceptional paths. The aligned shell and prefix tests
  are parallel NECESSARY conditions, not sufficient to make a peak.
  The cutoffs L_R in this proof have the same integral definition for
  real R>=2.
- SublinearAlias: choose the slightly denser but still sparse grid
  D_j=R_j 2^ceil(sqrt(j)). The whole folded band can now be paid
  pointwise at o(j X log² X), even including the extra shell for
  exact Nyquist. The equivalent criterion is on the remaining
  low band, or equivalently on dyadic ancestor means. The joint bad
  cell tail is not a bound on its maximum.

These results combine earlier comparison, persistence and local energy
lemmas. They cannot convert an average estimate to a uniform bound
without an additional proof. No official submission has been made.
