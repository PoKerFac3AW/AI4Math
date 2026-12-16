# Removing RH from the two-sided local-bias subtraction

Supplement to ReflectedUnitPair.md. Its exact algebra and §3 stay in
force. Both (1) and (2) there in fact hold with O_A(N/log^A N)
**unconditionally**, still ineffective via Siegel-Walfisz. This does
not change the conditional power version or bound the remaining A_g.

Write lambda=log(2N), E=exp(lambda^.55).
By Johnston-Yang https://arxiv.org/pdf/2204.01980 Theorem 1.4 (1.7),
  sup_{1<=y<=N} |psi(y)-y| << N E^(-10)
for sufficiently large N: above sqrt N use their Vinogradov-Korobov
exponent 3/5 with the (log log)^(-1/5) factor and below use Chebyshev.
Every application of RH in §1 of ReflectedUnitPair thus works with the
prefix error N E^(-10) instead of sqrt N log^2 N. The number of
nonunit powers weighed by Lambda still costs O(lambda^2), and the
additional c tau(q) term for h,g costs N^o(1); hence all these errors
are smaller than N/log^A N for every fixed A.

For (4) of that note keep the r<=N^.01 argument in its §3, which never
used RH. For the remaining r|q set e=N/r. If e<=E there are at most E
possible r, and the sawtooth has variation O(E); the preceding uniform
PNT and the exact zero mean of S_r on [1,N] suffice. If e>E use the
same additive expansion as in §2, now retaining the denominator s|r
in the sum. The s contribution to |U_r| is
  << lambda^5 (s/r) (N/sqrt(s)+sqrt(Ns)+N^.8).
The first and third terms summed over s give at most
  C lambda^5 tau(r) (N/sqrt r + N^.8),
which has a fixed power saving after summing r|N, r>N^.01.
The second costs at most C lambda^5 sqrt(Nr) per r since
sum_{s|r} (s/r)^(3/2) <= zeta(3/2).
To sum this last term use theta=1/log lambda:
  sum_{e|N,e>E} e^(-1/2)
     <= E^(-theta) prod_{p|N} (1-p^(-1/2+theta))^(-1)
     <= exp(-lambda^.55/log lambda + O(sqrt lambda)).
Indeed there are O(lambda) distinct primes, the j-th is at least j+1,
and sum_{j<=C lambda} j^(-1/2+theta)<<sqrt lambda. The bound is smaller
than every fixed negative power of lambda, including after multiplication
by c lambda^5. This completes the unconditional refinement.

All these cancellations concern the replacement of f by g on **both**
sides, not an upper bound for the surviving two-prime expression.
