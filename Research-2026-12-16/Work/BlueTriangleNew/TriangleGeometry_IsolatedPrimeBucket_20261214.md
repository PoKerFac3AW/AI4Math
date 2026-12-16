# Isolated genuine-prime buckets in the hard positive divisor square

Paper elementary proof, conditional only on the precise endpoint being the full hard bucket expression below. No Lean check. This concerns a positive component, not the whole signed centered triangle.

For positive integer N let J_k=(N/(k+1),N/k], 1<=k<=N, and b_k=Σ_(r∈J_k∩Z) Λ(r)−|J_k|. Put E=(1/2)Σ_(d<=N) φ(d)(Σ_(m<=N/d) b_(md))². Consider any prime p<=√N/3, and k=⌊N/p⌋.

If an integer r>=1 lies in J_(mk) with m>=1, then mk<=N/r<mk+1. Also N/p−1<k<=N/p. Combining the two inclusions gives
mr <= N/k <= 2p,
mr−p < mr*p/N,
p−mr < pr/N.
Here the last inequality follows from N<r(mk+1)<=r(mN/p+1); the preceding upper bound follows from (m r)(N/p−1)<N. Since r<=mr and 2p²/N<=2/9, |mr−p|<1 and hence the integer identity mr=p. The only possible pairs are (m,r)=(1,p) and (p,1), and (1,p) certainly occurs by definition of k. Since Λ(1)=0, exact discrete mass in these selected buckets is log p. The continuous mass is bounded by
0<=Σ_(m<=N/k)|J_(mk)|=Σ_(m<=N/k) N/(mk(mk+1)) <= (N/k²) Σ_m m^(-2) <= 4(π²/6)p²/N.
Use p<=√N/10 for an immediate conservative constant less than .07, so every relevant square has mass at least c log p for an absolute c>0. The k's associated to distinct primes in this range are distinct, since N/p−N/q≥N/(p q)>1 for distinct p,q. Consequently
E >= (1/2)Σ_(p<=√N/10) φ(⌊N/p⌋) (log p−(2π²/3)p²/N)^2
for sufficiently large N.

As a rate, φ(k) ≫ k/loglog(3k) and k≥N/(2p). Chebyshev lower bound on weighted primes, by partial summation, gives Σ_(p<=Y) (log p)^2/p ≫ (log Y)^2 for sufficiently large Y. For example, taking disjoint multiplicative intervals (Y/C,Y] with fixed sufficiently large C, Chebyshev's upper/lower constants give weighted prime mass ≫Y in each interval, then each interval contributes ≫log Y. Thus E ≫ N(log N)^2/loglog(3N). This is not a contradiction to an O(N log²N) conjecture; it locates a genuine near-target positive component that cannot be made to vanish by orbit symmetry. To prove the full triangular statement by a route requiring this positive term to disappear, an explicit cancellation against another signed component is necessary. If b_k is truncated, has a different continuous density, or is not formed from J_k for all listed k, the theorem must be rechecked in that setting rather than imported wholesale.

