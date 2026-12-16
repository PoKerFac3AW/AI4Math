# Goldbach Centered Triangle / Stage 13
Paper results and finite checks, not a complete proof, no new Lean proof,
and no platform submission. Earlier stages provide the comparisons and
definitions.

- Whole completed window, same actual clipping as Stage 12:
  MicrolocalMatched removes very short scales and those mismatched to
  the frequency, leaving only O(log log N) dyadic scales for each
  middle frequency. The signed sum on the matched region is still open.
- Separate complete high-denominator square: Subpower rigorously extends
  the small-divisor removal under RH using the negative moments of
  Bui--Florea--Heycock (arXiv:2610.27591) and positive moments of
  Soundararajan. For k=3/2 the remaining small arithmetic cofactors are
  below exp(C(log N/log log N)^(3/4)); still no signed bound there.
- JointTypeI and ReducedSignedDrift are two related deterministic-drift
  identities and genuine signed estimates for fixed Type I sub-blocks.
  ReducedSignedDrift treats all active numerators in that sub-block.
  Mixed terms with the complement and larger factors have not been bounded.
  The removable drift is not a justification for estimating each prime
  branch independently.

Do not intersect the top-box and whole-window reductions without
a further comparison proof.
