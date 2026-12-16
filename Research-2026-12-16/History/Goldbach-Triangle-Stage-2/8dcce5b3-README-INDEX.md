# Goldbach centered triangle | Stage 2

Completed in this stage: under RH, the exact Selberg short-interval input is now formalized for the true Chebyshev psi for every integer 1 <= h <= M. RHFar.lean checks the exact equivalence with the remaining DistinctHaarBound under RH. The original conjecture is not proved and nothing has been submitted.

The nested archives are unmodified, with source, proof statuses and reproduction instructions. A clean build of all baseline files was not rerun; the linked integration used the pinned Lean 4.36 project and existing baseline modules. The Type II packet is a paper proof and finite checks, not a Lean theorem.

01. Lean: complete RH -> Selberg variance formalization; frozen triangle goal equivalent to RH -> DistinctHaarBound. | 01-RH-Selberg-Far-Stage2.zip | 259728 bytes | 280d71629e1609ad5c451073eace47b255cda6cfe2acab52c172d3a80de5c7aa
02. Lean: physical divisor-tail reformulation, pointwise arithmetic coefficients, and unconditional weighted energy. | 02-Goldbach-Triangle-Stage-Euler-Mean.zip | 203826 bytes | 8a6f6ab596832905b28a2425a17db63538f0d49095658069e839c3161d0c2d34
03. Lean: exact rational expansion, unconditional coefficient-energy bound by a second route, and removal of every same-denominator cross term under the now-established variance input. | 03-Goldbach-Smooth-Average.zip | 220966 bytes | 3b7015cfb417572fbeac99ad5dfed8ada04b22c6cc91f5a361f9813bcd489e57
04. Lean: true arithmetic near-gap removal with its explicit parameter budget; the asymptotic parameter choice is explained on paper. | 04-Goldbach-Haar-03-PrimeGap.zip | 10003 bytes | c7c566874bd68e752fb7d7fae920d2c62df86fc1572bb778c24a6cf148779fe8
05. Paper estimates and finite Python checks only: wider prime cutoff, signed local main term, actual long-pair saving for sufficiently large cofactor gcd. Small-gcd discrepancy is not bounded. | 05-Goldbach-Triangle-lane4-SignedGcd.zip | 27282 bytes | 9ec29689d23c60d43d0c4077de310593e70e18293bc4b11c512f119a258519bd
