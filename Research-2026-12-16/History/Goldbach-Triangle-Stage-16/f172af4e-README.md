# Goldbach Centered Triangle / Stage 16
Audited paper results; no new Lean theorem, complete frozen proof, or
platform submission. Earlier stages supply prerequisites.

- SeriesResidual combines all the odd windows before estimating. The
  corrected template is S(k)[2 Ψ(k−1)−(k−1)]. Singularity-series
  replacement costs O(N log N) in the whole kernel. The centered
  linear correction cannot be dropped at low shell heights.
- OddLogRMS proves on RH an actual bound of the target scale on
  logarithmic root-mean-square average: for sqrt(X)<=N<=X,
  sum (|tri(N)|^2+|D(N)|^2)/N^3 << (log X)^5, where D is the
  corrected odd residual. This uses the proved compact-support
  result of Montgomery, not his pair-correlation conjecture.
  Normalization by sum 1/N yields RMS O((log X)^2) for tri(N)/N.
  It neither implies a uniform per-N estimate nor a short
  dyadic-interval density result at that scale.
- MellinJointMixed and SecondConvolution are independently checked
  arithmetic-side estimates removing additional mixed terms against
  the entire arithmetic coefficient array, respectively including
  the exact m=2 contribution and a growing balanced convolution
  region subject to the ranges stated in the papers. They do not
  imply a bound on the remaining square. Do not mix different
  partitions or use the same removed contribution twice.
