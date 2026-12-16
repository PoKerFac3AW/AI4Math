# Two rough cofactors: latest note and literature scope

TwoRough.md extends CoprimeWheel.md with a DIFFERENT lower threshold
P=N^(3/10), N^eps<=H<=N^(1/6)/(log N)^18. Under the usual RH band
energy (displayed in the note), both cofactors in the remaining signed
prime-pair discrepancy must avoid primes <=eps log(N)/800.
No estimate of this final residual is claimed. Paper only; the check
script and recorded output verify finite arithmetic, not analysis.

Theorem 1.2 (1.1) in https://arxiv.org/pdf/1309.2730 supplies the
primitive-character mean value used in Section 5. Here the shift
weight is summed before taking absolute values. A bound on each
individual shift with only arbitrary logarithmic savings does not
compensate a polynomial H by an absolute sum over shifts.

In contrast Theorems 1.1 and 3.1 in https://arxiv.org/pdf/2606.29559
allow O_A(X/log^A X) exceptional centers, which could contain an
entire requested H window. Their 1/6 is a distribution exponent
for moduli, not a signed shift estimate. The latter theorem uses
one Lambda and one structured convolution of Lambdas, with each
factor in polynomial-sized ranges when there are multiple factors;
it is not a theorem on unrestricted pairs of our wheel-rough weights.
Theorem 1 of https://link.springer.com/article/10.1007/s40993-026-00767-6
under RH gives existence of a Goldbach number in (x,x+123 log^2 x],
not a local density estimate or signed error. None of these supplies
the missing all-center two-rough-cofactor estimate.
