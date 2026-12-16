# Goldbach Centered Triangle / Stage 20
Independently checked paper results, not a full pointwise proof,
a new Lean theorem, or a submission.

- AdaptiveSpectralPeak: a large pointwise value persists at nearby
  integers. A signed average and RH local energy force a large
  sharp low-pass value at bandwidth 1/R, with R selected from the
  height. This gives an equivalent sparse dyadic grid test, not
  established yet. The fallback absolute shell calculation must take
  the principal value correctly at zero before taking absolute values.
- AdaptiveShortLobes: on the same low-pass comparison, the short
  components of constant sign in the true odd response may be
  deleted using the prime-window estimates and Poincare's inequality.
  The remaining long lobes paired against the same prime stream
  have not been controlled.
- HighThreeFifths: ordinary [X,2X] RMS on the true high-frequency
  part, now |t|>=X^(-2/5)(log X)^8, with no exceptional samples
  discarded there. It uses the unconditional fixed-modulus
  log-free zero density bound in Thorner--Zaman (arXiv:2108.10878,
  Theorem 2.1, (2.1)), Vaughan's exponential sum bound, and ordinary
  RH only in the local energy used by Bessel/Parseval. If zeros
  in the density count are read as distinct, their possible
  multiplicities contribute O(1+j) in real-part bin j and are
  harmless in the exponentially converging sum. This estimate
  remains an average, not an estimate on every N or the low-pass
  grid; the untreated middle band is not bundled into the claim.

Earlier archives contain exact-transform, persistence, and RH local
energy prerequisites. No official submission has been made.
