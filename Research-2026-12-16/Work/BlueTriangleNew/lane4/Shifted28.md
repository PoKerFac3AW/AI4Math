# Enlarging the prime cut by high moments of the translated character sum

Date: 2026-12-12. Status: analytic proof on paper, not formalized in Lean.
This is a new subrange of the smooth-band reduction, NOT a proof of the
Goldbach centered triangle inequality. There is no change to the RH premise.
No distribution hypothesis on primes in arithmetic progressions is used in
the additional cross estimate.

## Statement

Use e(x)=exp(2 pi i x), and fhat(y)=integral f(t)e(-ty)dt. Let L=log N,
N sufficiently large integral. Fix 0<eps<1/32. Put
  N^eps <= H=N/K <= N^(1/32),
  P0=floor(sqrt(N)/(H L^16)),  P1=floor(sqrt(N)/(H^(7/13) L^32)).
For all sufficiently large N these are ordered, with P1/P0 asymptotic to
H^(6/13)/L^16. At H=N^(1/32), the upper prime exponent increases
from 15/32 to 201/416 (about 0.46875 to 0.48317).

F is the real cutoff of BlueCenteredFirstPrime4.md: support in
[1/L^2,3/2], bounded variation and sup norm O(1), with Gevrey-2
smoothness ||F^(j)||_1 <= C^(j+1) (j!)^2 L^(2j), and
||F^(j)||_1 <<_j 1+L^(2j-2) for j>=1 (fixed scaled left taper).
V is fixed smooth compactly supported in (1,2).
Set
  [D,E] = (1/K) sum_{k in Z} V(k/K)e(-k/4) D(k) E(k),
  X(k)=sum_n (Lambda(n)-1) F(n/N)e(kn/(4N)),
  Y(k)=sum_{P0<p<=P1} log p sum_{r>=1} F(pr/N)e(kpr/(4N)),
  R_j(k)=sum_{p>Pj} log p sum_{r>=2} F(pr/N)e(kpr/(4N)).
Here p always denotes a prime. Then unconditionally
  |[X,Y]| << N(1+log(P1/P0)).                                   (1)
The same holds with any subset of that prime interval. Assuming the
smooth-band RH reduction for P0 of DirectTail.md, we therefore have
  [X,X] = [R_1,R_1]_{distinct prime labels} + O_eps(N L).          (2)
Only the stated H range and this smooth band are being treated.
The long-long distinct-prime part has NOT been bounded.
The gain in (1) uses both a high moment and a large-value split;
using just a fourth moment of the translated character sum loses the gain.

## 1. Shifted residue formula

Put G(s)=F(s)F(1-s). Then ||G||_infty+||G'||_1 << 1,
||G''||_1 << L^2. Write w(h)=Vhat(-h/(4H)). The exact formula up to a
negligible freezing error is
  [X,Y] = sum_p log p sum_n (Lambda(n)-1)G(n/N)
                   sum_{h == n-N mod p} w(h) + O(P1 H L^4+1).    (3)
Here and below == means congruence. To see this, use Poisson on the
r-polynomial for p. The result is (N/p) sum_a Fhat(Na/p-k/4).
Only a/p in [1/(8H),1/H] matters; omitted tails are smaller than any
power of N by integration by parts with j of order sqrt(|y|)/L, as
the distance is at least K/8 and N/p >= 1. Freeze V(k/K) at
V(4Ha/p) and sum k over all Z. The error for one a,p is at most
C N^2 log p/(p K^2) times
  sum_k |k-4x| |Fhat(x-k/4)| << L^4,   x=Na/p.
Indeed use the trivial estimate near zero and the L1 norm of F''' away.
There are at most p/H such a, and sum_{p<=P1} log p << P1 by Chebyshev.
Quarter-spaced Poisson gives, for n in the support of F(n/N),
  sum_k Fhat(x-k/4)e(k(n/N-1)/4)
    = 4 F(1-n/N)e((n-N)a/p),
since only the zero translate is in the support. The remaining a-sum,
extended by zero-weight terms, satisfies
  (4H/p) sum_a V(4Ha/p)e((n-N)a/p)
    = sum_{h == n-N mod p} w(h)
by Poisson. This proves (3) with its signs and normalization.

The Schwartz weights satisfy sum_h |w(h)| << H and sum_h w(h)=0
by V(4Hj)=0 for all integers j. The -1 in (3) therefore costs
O(P1 H): for each progression the G sum is (N/p) integral G + O(1),
by bounded variation. For the Lambda sum terms with p|N+h, n is a
power of p; their total is O(P1 L), since the total weight over the
one residue class of shifts is O(1+H/p)=O(1).
On units, use multiplicative character orthogonality. The principal
character costs O(N sum_p log p/(p-1))=O(N(1+log(P1/P0))):
sum_{p not dividing N+h} w(h) is O(1) by the same zero sum, and use
Chebyshev for the weighted prime-power count and again for partial
summation over p. It remains to bound
  sum_p log p/(p-1) sum_{chi mod p, chi nonprincipal}
       |sum_n Lambda(n) G(n/N) chi(n)| |C(chi)|,                  (4)
  C(chi)=sum_{|h|<=N^(1/16)} w(h) conjugate(chi(N+h)).
Truncating here costs less than every negative power of N, by
H<=N^(1/32) and Schwartz decay; do not truncate before using zero sum.

## 2. A 28th moment with no unproved cancellation

On each dyadic R<p<=2R (intersected with the prime interval), sum over
these primes and nonprincipal characters, denoted by sum*. Then
  sum* |C|^28 << R^2 H^14 + R H^28 << R^2 H^14.                  (5)
Enlarge the character sum to all characters. Orthogonality reduces the
moment to pairs of ordered 14-tuples of shifts with
  product_i (N+h_i) == product_i (N+k_i) mod p.
All factors in either integer product are positive. Integer equality
forces identical multisets: compare the elementary symmetric coefficients
in the expansions in powers of N from the constant term upwards.
Each coefficient difference is bounded by
2*binom(14,j)*N^(j/16) < N for every 1<=j<=14, for large N.
A difference divisible by N must be zero. Induct on the powers; equality
of the two monic polynomials gives the assertion by unique factorization.
These pairs cost at most O(R^2) times
14! (sum |w(h)|^2)^14 << R^2 H^14. For any other pair the nonzero
absolute difference is <=2(2N)^14 and has O(1) distinct prime divisors
exceeding R >= N^(15/32)/(2L^16). Each such p contributes at most 2R.
Take absolute values of the weights after applying orthogonality: this
part costs O(R)(sum |w|)^28. Finally H^14<=N^(14/32)=o(R).

## 3. Elementary character estimates

For any complex coefficients a_n on an interval of length M,
  sum* |sum_n a_n chi(n)|^2 << (M+R^2) sum |a_n|^2.               (6)
For completeness: the nonprincipal Gauss sums at prime p have modulus
sqrt(p) by character orthogonality (expand the square, write x=ty and
sum e((t-1)y/p) over y != 0). Hence the sum over those characters is
at most sum_{1<=a<p} |sum_n a_n e(an/p)|^2 by orthogonality on
the nonzero residues. Distinct reduced frequencies are separated on
the circle by >=1/(4R^2). For the trigonometric polynomial T, remove
its starting frequency by modulation. Average |T|^2 on disjoint arcs
of length 1/(4R^2) centered at these frequencies; the sum of errors is
bounded by integral |(|T|^2)'| <= 2 ||T||_2 ||T'||_2 << M sum |a_n|^2.
This proves (6). The same Gauss expansion and a geometric sum show
  |sum_{m in any interval} chi(m)| << sqrt(p) log p               (7)
for nonprincipal characters: full periods cancel, and the sum over
frequencies of min(p,1/||a/p||) is O(p log p).

## 4. Vaughan decomposition

D=floor(N^(1/12)). Write * for Dirichlet convolution, mu for Moebius.
  Lambda = mu_{<=D} * log + Lambda_{<=D}
           - mu_{<=D} * 1 * Lambda_{<=D}
           + mu_{>D} * (1 * Lambda_{>D}).
This follows from log=1*Lambda and mu*1=delta_1. The second term
vanishes on the support. By (7) and bounded-variation summation on the
unweighted last variable, the two Type I sums together are
O(D^2 sqrt(R) L^2) per nonprincipal character: the log-weighted inner
sum costs at most one extra L, and sum_{l<=D} Lambda(l)<<D.
With |C|<<H and O(R^2) characters, their contribution to (4) per block is
  << D^2 H R^(3/2) L^3 <= N^(11/12 + 5/(26*32)) L^3 = o(N/L),
using R<=P1 and H*H^(-21/26)=H^(5/26).

For Type II put the smaller dyadic variable on scale M, the other on
B>=M, both >D in the actual sum. Thus MB<<N, M<<sqrt(N),
B<<N^(11/12)<<R^2, with fixed factors allowed. The two coefficient
sequences are bounded by L times an absolute constant because
sum_{l|b} Lambda(l)=log b. Separate G(mb/N) by Fourier inversion of
g(u)=G(exp(u)): ||ghat||_1 << L^2 as ||g||_1 << 1+log L and
||g''||_1 << L^2. This introduces independent factors of modulus one
per variable, harmless in (6).
Let A and B' denote the resulting respective character polynomials.
Uniformly in the Fourier parameter, (6) yields
  sum* |A|^2 << R^2 M L^2,     sum* |B'|^2 << R^2 B L^2,
  sum* |A|^4 << (M^2+R^2) M^2 L^7 << N M^2 L^7.                 (8)
For the fourth moment apply (6) to A^2. Its coefficients are at most
O(L^2 tau(n)), and sum_{n<=Z} tau(n)^2 << Z log^3(2Z), since
tau(n)^2 <= tau_4(n) on prime powers, hence for all n, and one may
sum over three factors with the last one bounded by division.

## 5. The exceptional-set gain

Split at W=H^(7/13). Small values |C|<=W cost, omitting log p for now,
  R^(-1) sum* |A B' C| 1_{|C|<=W}
      << R sqrt(N) W L^2 << N L^(-30)
by (8). For the large values, (5) gives
  sum*_{|C|>W} |C|^4 << R^2 H^14 / W^24.
Use Hoelder with exponents 4,2,4 on A,B',C respectively. Their cost is
  R^(-1) sum* |A B' C| 1_{|C|>W}
      << N^(3/4) R^(1/2) H^(7/2) W^(-6) L^(11/4)
      << N L^(-16+11/4).
Indeed H^(7/2) W^(-6) = H^(7/26) = sqrt(W).
This is why the fourth moment alone would not suffice. Restore the
log p factor O(L), Fourier inversion O(L^2) and all O(L^3) dyadic
choices of R,M,B. This gives o(N) for (4), proving (1).

## 6. Passing to the larger residual

Here is a direct justification that the improvement in the cross really
removes the labels, including the signed self interaction. Let A0 be the
small-prime-power polynomial at P0 from DirectTail.md, and B0 its smooth
log minus one and higher powers. Then R0=B0-X-A0, and R1=R0-Y since
the r=1 term vanishes by P1<N/L^2. We have [A0,Y] negligible:
the retained nonzero centers a/d for d<=P0 are distinct from b/p
for p>P0, as 0<b<p. Their N-scaled distance is >=N/(P0 P1)>>L^6.
Truncate both transforms at L^6 with superpolynomially small error,
using Gevrey decay; their products vanish. Likewise different labels
of Y have disjoint packets, since N/P1^2 >> L^6. For the equal labels,
at each integer total m<3N there are <=m/P0 ordered pairs, up to an
absolute constant: sum_{p>P0,p|m} m/p <= m log(3N)/(P0 log P0).
The band kernel is O((1+|m-N|/H)^(-2)) by summation by parts twice
and |m-N|<=2N. Thus these equal labels cost O(N H L^2/P0)=o(N).
This proves [Y,Y]=o(N) and also bounds the equal labels in either R_j.

Finally [B0,Y] is negligible on the required scale. For the log minus
one component, repeated summation by parts in n saves arbitrary powers
of K/L^2. For the remaining higher powers >P0 the coefficient l1 mass
is O(N L^2/sqrt(P0)): sum over powers l^j>P0, j>=2, in dyadic boxes
of size Z with at most O(sqrt(Z)L) possible powers per box and at most
O(N/Z) multiples of each. Each Y coefficient is at most log(2N);
hence the band kernel estimate costs O(N H L^3/sqrt(P0))=o(N).
So [R0,Y]=-[X,Y]+o(N), and the identity
  [R1,R1]=[R0,R0]-2[R0,Y]+[Y,Y]
proves (2) using the prior DirectTail.md reduction. No absolute estimate
for the full distinct-prime residual is claimed.

## Reproducibility and limits

The accompanying check_moments.py verifies exact rational powers,
the small finite instance of the shifted-product argument, and the
Vaughan identity on a finite initial interval. These checks are not
a machine proof of the analytic assertions. The paper proof of (1)
is self-contained up to standard Fourier/Poisson inversion, character
orthogonality, unique factorization, Chebyshev's upper bound and basic
real analysis. Formula (2) additionally uses the previous P0 reduction.
