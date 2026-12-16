# Goldbach Centered Triangle / Stage 20
Independently checked paper results, not a full pointwise proof,
a new Lean theorem, or a submission.

- AdaptiveSpectralPeak: a real, excessively large pointwise value
  persists at nearby integers. A signed average, plus RH local energy,
  forces a large sharp low-pass value at bandwidth 1/R with R selected
  from the height. This gives an equivalent sparse dyadic grid test;
  the grid test is not established. For the fallback absolute shell
  calculation, take the principal value at zero properly (or
  subtract the constant symmetrically) before using absolute values.
- AdaptiveShortLobes: on the same low-pass comparison, one can delete
  all the sufficiently short components of constant sign in the
  actual odd response and sample a single consistently smoothed
  prime stream. Long components and the mixed true signed sampling
  remain unresolved.
- HighBeyondQuarter: genuine extension of ordinary [X,2X] RMS on the
  true high-frequency part, now |t|>=X^(-0.2529), without discarding
  exceptional samples there. This is not an estimate for the low-pass
  grid, the untreated middle band, or every N. The comparison of the
  detector with rectangular cutoffs is at the same product-length U.

Earlier archives contain exact-transform, persistence and
RH local-energy prerequisites. No official submission was made.
