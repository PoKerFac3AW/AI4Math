# Signed overlapping clusters beyond the progression square-root cutoff

Continue SignedLcmBV, retaining its variables K, M, q=gu<gv=q',
D=guv, L=ceil(log(2X)) and dyadic bins G,U,V. This is a paper
estimate on true Mobius coefficients. It is not a bound for all of (R).

For every fixed A>=0,N>0 there is B=B(A,N) such that the signed
off-diagonal terms of (R) with
   D <= X L^A,    V >= exp(sqrt L),    V/U >= L^B,
   a >= (1+U^2/V) L^B                                        (1)
have total modulus <<_{A,N} X/L^N. We impose no U<=sqrt V
condition. In particular this controls a portion of the first cell
a<u when sqrt V<U<V and V/U is sufficiently large, and every
later cell once V/U>=3 L^B. A bounded multiplier depending on r,
not v, can be inserted. One may restrict to the first cell alone.
This complements rather than supersedes SignedLcmBV, which allowed
all a when U<=sqrt V/L^B.

## 1. Exact reduction before the progression maximum

Use section 2 of SignedLcmBV, but decompose a into dyadic intervals
Y<=a<2Y. Fix k, g, l, d|g as there. Put P=gl|k| and
alpha_v = mu(v) 1_{(v,P)=1} for V<=v<2V. Instead of taking a
maximum over residues in (3), replace sum_{u~U} E by
 T=(1/Y) sum_{u~U} sum_{a~Y, (a,ud)=1}
        max_I |sum_{v in I, v=k/a mod ud} alpha_v|,           (2)
where (k,ud)=1 is imposed throughout on u,d; I is any subinterval
of [V,2V). Indeed 1/a<=1/Y and each a has O(L) possible r.
All other restrictions in a can be dropped after the absolute value
in (2). Terms incompatible with (k,ud)=1 were already zero.
Thus it suffices to save arbitrarily many powers of L in
  sum_{g~G} 1/g sum_{l<=3X} 1/l sum_{d|g} T/V.                (3)
All counts of bins, k and r and partial summation factors in the
previous note are fixed powers of L. For d>Z=L^P1 with P1 large
depending on the desired saving H in (3), use the same trivial bound
T << V/d+U and the divisor average. Assume d<=Z henceforth.

## 2. Small reduced frequencies

Use additive orthogonality in (2), grouping frequencies by their
REDUCED denominator s|ud. For a residue y modulo s introduce
  F_s(y,I)= sum_{b mod s,(b,s)=1} e(-by/s) sum_{v in I} alpha_v e(bv/s).
The progression sum is exactly
  (ud)^(-1) sum_{s|ud} F_s(k/a mod s,I).
This includes s=1. Throughout
  sum_{u~U,s|ud} 1/(ud) << gcd(s,d)/(s d) <= 1/s,              (4)
since u is a multiple of s/gcd(s,d).

For s<=L^F, F fixed, the contribution to T is
  << L^F V [O_H'(L^(-H')) + O(V^(-3/8) R(P))],
for any fixed H'. Indeed |F_s| is at most s times the largest
additive sum, and (4) pays this s. The additive sums on arbitrary
subintervals satisfy the bracketed bound times V: expand
mu(v)1_{(v,P)=1} as the convolution of mu and the indicator of
integers supported on primes dividing P. For the latter factor
t<=sqrt V, apply Davenport's uniform estimate
 sup_theta |sum_{n<=x} mu(n)e(n theta)| <<_C x/(log x)^C
at both endpoints of size V/t (take C>2H'+6). See H. Davenport,
On some infinite series involving arithmetical functions (1937),
https://academic.oup.com/qjmath/article-abstract/os-8/1/8/1564852 .
For t>sqrt V the trivial bound is O(V/t) even for sqrt V<t<=2V;
sum t^(-1) <= V^(-3/8) R(P), with
 R(P)=prod_{p|P}(1-p^(-1/4))^(-1).
As in SignedLcmBV section 3 the weighted mean of R(P) in (3)
costs only O_A(L^3). No uniform estimate for R(P) is assumed.

## 3. Large reduced frequencies: residue spacing and the additive sieve

Let E_s=sum_{y mod s} max_I |F_s(y,I)|^2. In each fixed u the
map a -> k/a mod s hits each residue at most 1+Y/s times. Cauchy
in a, then (4), show that the contribution to T of S<=s<2S is at most
  C sum_{s~S} s^(-1) (1/Y+1/s)^(1/2) E_s^(1/2)
  << (1/Y+1/S)^(1/2) S^(-1/2) (sum_{s~S}E_s)^(1/2).         (5)
There is no assumption of equidistribution of the inverses.

On the other hand
  sum_{s~S} E_s << L^2 S (V+S^2) V.                         (6)
To justify the interval maximum, partition [V,2V) into the standard
dyadic tree (V a power of two). Every interval is a disjoint union
of at most two nodes per level. Cauchy therefore bounds the maximum
square by O(L) times the sum of squares over all tree nodes. For
each node J, orthogonality over y gives exactly
 sum_{y mod s}|F_s(y,J)|^2
   =s sum_{b mod s,(b,s)=1} |sum_{v in J} alpha_v e(bv/s)|^2.
Sum over s using distinct reduced fractions separated by >=1/(4S^2)
on the circle, and the additive large sieve of FixedWindowMobius
section 3. This costs O(S(V+S^2) sum_{v in J}|alpha_v|^2).
Sum over the disjoint nodes at one level, then all O(L) levels.
The coefficients alpha_v depend on g,l,k only, NOT on u,d,s,a.

From (5)-(6), after division by V the cost per S is at most
  C L (1/sqrt(Y) + 1/sqrt(S) + S/sqrt(Y V) + sqrt(S/V)).    (7)
Choose S>=L^F/2 with F sufficiently large compared to H and the
fixed polynomial losses. Since S<=2UZ, Y >= L^B(1+U^2/V)/2,
the first and third terms save arbitrary powers by increasing B.
The ratio condition V/U>=L^B in (1) handles the last term. Thus all four terms save the desired amount, including the
O(L) choices of S, the divisor average and harmonic l sum in (3).
This proves (1). No conclusion is drawn from (7) when
the ratio bound fails; the noninitial cells for D<=X are instead covered by
SignedLcmCells.

The actual difficult unhandled first cells include
1<=a < L^B(1+U^2/V) for U beyond the square-root range. This is
only the part within D<=X L^A. No claim of a uniform bound in the
large-determinant region is made.
