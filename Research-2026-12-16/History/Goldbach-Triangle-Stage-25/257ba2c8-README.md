# Goldbach Centered Triangle / Stage 25
Original signed finite-zero route. No complete pointwise proof,
no proof of the frozen statement in Lean yet, and no submission.

- SignedPhaseTable, MesoscopicGap and CoherentPairs (audited):
  compress the same genuine zero list into signed modes or local
  phase moments, keeping the rotated real square and multiplicities.
  The pair-shift diagnostics identify intermediate gaps as necessary
  for a peak; Montgomery's proved close-pair count handles the very
  closest entries. Good opposite-phase pairing would suffice; its
  existence in the actual list is NOT established. The nested
  SignedModes.lean checks vanishing for finite kernel directions,
  not that the actual all-ones input has a sufficiently small projection.
- New actual Lean 4.36 builds (standard three axioms only):
  BlueMellinVertical proves absolute vertical integrability/inversion
  for smooth compactly supported tests; BlueMellinRight proves the
  exact weighted prime sum on the right line; BlueMellinLeft proves
  absolute integrability on the left line. To replay, use the project
  Lean toolchain and dependencies BlueRHBase -> BlueEntireRectangle
  -> BlueMellinEntire from Stage 24, then these three in listed order.
  The uniform horizontal/left error and final signed estimate remain.
- PhaseMomentDiagnostic uses a local set of 10,000 high zeros from
  Andrew Odlyzko's published table zeros3. On its explicitly stated
  48 probes, the phase-moment ratio to the diagonal was close to one.
  This is a reproducible empirical check of one local piece, not
  uniform evidence, a certified full list computation, or a proof.
  The script fetches the public file and reports its SHA256. The
  upstream data are not redistributed here.
