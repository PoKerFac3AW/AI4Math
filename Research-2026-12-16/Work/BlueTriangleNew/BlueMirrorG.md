# A reflected rational-cluster theorem, including the first cell

Paper proof in the notation of FixedRationalClusters.md, SignedLcmBV.md
and SignedLcmAverage.md. The new point is real oscillation in the
common divisor g: this is NOT available for the conjugated square.
It does not prove the whole triangle, nor the positive Central criterion.

## Scope and normalization

Keep X,L,M=8X,Q=sqrt(X L), the taper chi, K and b_q of
FixedRationalClusters. Let X/2<=N<=4X be an integer. For real r put

  Zq(r) = b_q sum_{0<a<q,(a,q)=1} K(r/M-a/q) theta((X/L)(r/M-a/q))

where theta is 1 on [-2^20,2^20] and supported in [-2^21,2^21],
smooth and bounded. On L^2<r<M/L^2 there is no relevant wrap;
replacing the sharp cutoff by theta on this interval changes the sum
over q by O(X^-7) by the original taper estimate. Let W(r) be any
smooth function supported in that interval such that
|W^(h)(r)|<=C_h r^(-1-h) for all fixed h>=0. For example one may
take a smooth interior cutoff times 1/[M(1-e(-r/M))]. Then

  sum_{r integer} e(Nr/M) W(r)
      sum_{Q<q,q'<=3X; lcm(q,q')<=X OR q=q'} Zq(r) Zq'(r)
        = O(X L^2).                                               (A)

The same holds for the part q<q', first cell a<q/gcd(q,q') alone.
In the latter assertion the first cell is imposed on the numerator in
the inner sum, not after summing the numerators. Negative frequencies
are available by conjugation. For fixed A>=0 and H>0 there is a
constant B such that off-diagonal boxes with D<=X L^A, G>=L^B and
V>=exp(L^.4) contribute O(X L^-H). This last refinement uses the
BV and large-sieve arguments in the two companion files with
sqrt(L) there replaced by L^.4 (all occurrences of log V used
there only need a fixed power of L, and the elementary omitted-prime
factor in BV section 1 is exp(O((log V)^.25))).

The test is on a smooth interior band of the nonconjugate square,
not an assertion that the full original X-taper is 1 on every
summand of the triangle. Applying it to a sharp theta cutoff is
harmless, as above. No hard cutoff in W is claimed here.

## Diagonal and absolute bookkeeping

As before eta(q)=q/phi(q), |b_q|<<eta(q)/q, and eta has bounded
fixed moments. Put z=a/q. The truncated K-sum has l1 norm O(X)
on the r grid and supremum O(X), by
  |K(r/M-z)| << X/(1+|r-Mz|)^2
on the relevant interval. For fixed q, all the fractions a'/q
together have the same O(X) supremum by spacing M/q>=8/3.
Because r is comparable to M a/q on the retained supports, the
entire q=q' part costs
  << X sum_{Q<q<=3X} eta(q)^2/q sum_{a<=q} 1/a << X L^2.
This is an absolute bound, not a claim of zero diagonal.

Write q=gu<q'=gv, gcd(u,v)=1, D=guv and k=av-a'u.
In dyadic boxes G,U,V for g,u,v put B0=GUV, tau=B0/X.
Only 0<|k|<<L D/X occur (so B0>>X/L), and (k,uv)=1. A fixed
pair of numerators has absolute total cost in r at most
  C eta(g)^2 eta(u)eta(v) (X/D) (u/a)/(1+X|k|/D)^2.            (B)
Indeed one of the two distances is >=|k|/(2D), and the other kernel
is summable on the grid. For D<=X the k-factor is O(tau/k^2).
Use eta(n)<<log(2L), which follows from Mertens by separating
primes <=L and the O(L/log L) larger divisors of n<=X^C.
For fixed k,u,a with (a,u)=1 there are O(V/U) v in the required
class mod u. Thus each dyadic A0<=a<2A0 costs at most
O(B0 tau (log(2L))^4/k^2), including A0<U. The full box costs
O(B0 tau L (log(2L))^4). For V<exp(L^.4) there are O(L^.8)
choices of U,V and the sum of B0*tau over G is O(X).
If G<L^B, q,q'>Q and D<=X imply Q/(4G)<=U<=V<<sqrt X
(up to absolute factors: v=D/q<X/Q). There are O_B((log L)^3)
choices of G,U,V. Thus all these exceptional boxes fit (A).

## Reduction to reciprocal sums in g

For the stronger off-diagonal assertion, allow D<=X L^A. Constants
in polylogarithmic factors below can depend on A. The estimates of
SignedLcmBV apply unchanged for U<=sqrt(V)/L^C with C sufficiently
large: for fixed g,u,a,k,r the extra e(Nr/M)W(r)*r does not depend
on v, and theta has bounded variation in the same strip. Thus take
U>sqrt(V)/L^C, in particular V<=U^2 L^(2C), U>=exp(c L^.4).

For fixed g,u,v,a,k apply Poisson to the r sum. The frequency of
the l-th term is N_l=N+lM (a reindexing of l). Translate by Mz so
the term takes the form
   e(N_l a/(gu)) int e(N_l y/M) W(y+Mz)
           K0(y) K0(y+Mk/D) dy,                                (C)
where K0(y)=K(y/M)theta(Xy/(ML)). Every fixed derivative of K0
is O_h(X), since chi has support in [0,3X]; support length O(L).
The integral in (C), as a function of g in [G,2G), has
supremum plus total variation
   <<_J (X^2 G U/(X a)) L^3 (1+|l|)^(-J)
for any fixed J. Indeed differentiate in y for decay, and once in
g multiplied by G for variation: Mz is comparable to r in W,
G|(Mz)'|=O(Mz), G|(Mk/D)'|=O(L). These bounds remain valid through
the edges of the support. Also |N_l| asymp X(1+|l|), which is where
the assumption on N enters. Terms |l|>L cost O(X L^-H) on summing
by taking J large: the crude bound from (C) with |b_q|<<L/q is
L^5 (X/D)(u/a) per term before the l decay, with only polynomially
many k and logarithmically many dyadic boxes and harmonic sums.

For |l|<=L expand b_{gu} and b_{gv} exactly. For example
 b_{gu}=mu(g)mu(u)/(gu) 1_{(g,u)=1}
    sum_{s<=3X/(gu)} mu(s)/s 1_{(s,u)=1}1_{(s,g)=1} log(3X/(gus)).
Keep s,t fixed in the two expansions: their harmonic sums lose O(L^2).
All factors outside the g sum are bounded by 1 except the explicit
1/(s t), 1/(u v); the two log factors and g^-2 have BV cost
O(L^2/G^2) inside all cutoffs. The size constraints on g are intervals.
Partial summation in g, and the ordinary triangle inequality in all
outside indices, reduce the proof on a dyadic A0<=a<2A0 to showing
an arbitrary L^-P saving relative to G A0 V in
  sum_{u,v,a} max_{I subset [G,2G)} |
    sum_{g in I} mu(g)^2 1_{(g,st)=1} 1_{(g,u v a a')=1}
                       e(N_l a/(g u)) |.                       (D)
Here I denotes intervals, a'=(av-k)/u is integral and positive,
(a,u)=(a',v)=1. Indeed the prefactor after partial summation is
<<L^5 X/(G V A0) before the harmonic sums over s,t.
For (A) or its first-cell version arbitrary powers suffice after
summing all polynomially many log losses. No phase in v is required.

## The averaged coprimality and reciprocal phase estimates

For the first cell, A0<=2U. The mean of d(u v a a') over the triples
in (D), divided by A0 V, is bounded by L^c with fixed c; d denotes
the divisor-counting function. Here are details allowing arbitrary
polylog-sized k. There are O(A0 V) triples, and fixing u,a leaves
O(V/U) choices for v. For each a,a', the congruence a'u=-k mod a
leaves O((1+U/A0)|k|) u, since gcd(a,a') divides k. Also
a'<<A0 V/U. This proves the fixed-moment bounds for d(u),d(a),
d(a') by summing standard divisor moments. For d(v), fixing a,v
leaves at most d(av-k) choices of u. For each a, Cauchy reduces
the moment bound to the mean of d(av-k)^2 over V<=v<2V.
Since 0<av-k<<V^2, split its prime factors greedily into at most
three groups of product <=sqrt(av-k), with a possible exceptional
single prime exceeding that root: two adjacent completed groups
cannot fit together. Hence d(av-k)^2 is at most
  4 sum_{d | av-k, d<<V} d(d)^6.
There are <=|k|(V/d+1) admissible v for each d (discard d unless
gcd(a,d)|k). This proves the required bound. The standard moment
sum d(n)^j over n<=Y is O_j(Y log(2Y)^(2^j-1)), by comparison
with the 2^j-fold divisor function. Holder finishes the claim.

For later cells a>=u we may restrict to V/U<=L^C' for a sufficiently
large C': the rest is already covered by SignedLcmAverage (the same
fixed-r multiplier remark applies). Thus fixing v,a' leaves O(1)
choices of u since (a',v)=1; fixing u,a leaves O(V/U) choices of v.
This proves the needed divisor moments here as well. The subsequent
oscillatory argument uses a=iu+a0, 1<=a0<u, with the phase in (D)
split into e(N_l i/g) times e(N_l a0/(gu)). There are O(1+A0/U)
i, and the first factor is a harmless coefficient of g. The
coprimality removal below is applied BEFORE this split.

Expand 1_{(g,u v a a')=1} by divisors d of u v a a'. For d>L^P'
the inner sum is bounded by 2G/d (zero if d>2G). The mean divisor
bound above makes this negligible by enlarging P'. For each
remaining d, leave 1_{d|g} in the g coefficients, which still have
modulus <=1. Drop the restriction d|u v a a' outside absolute values.
In the first cell there are O(V/U) v for each u,a, and the maximum
is now independent of v. In later cells do the same after fixing i.
It remains to show, for arbitrary |c_g|<=1, every fixed 1<=a0<2U,
   sum_{U<=u<2U} max_I |sum_{g in I} c_g e(N_l a0/(gu))|
       <<_J U G L^(-J).                                        (E)
J can be as large as needed by fixing B large AFTER choosing J,P'.

Any interval is a union of O(L) dyadic intervals; Cauchy bounds
the squared maximum by O(L) times the sum of squared sums over
all dyadic nodes. For each level the nodes are disjoint. Expand
the squares and write F=|N_l| a0 |1/g-1/g'|/U. Pairs with
|g-g'|<=G L^-P'' cost O(U(G+G^2 L^-P'')) per level.
For all other pairs,
  V L^(-P''-A) << F << U^3 L^(2C+2),
using X/L << GUV << X L^A, 1<=a0<=2U, |l|<=L.
On u~U the fourth derivative of the reciprocal phase has absolute
value comparable to F/U^4. Difference twice as follows. Use shift length
H0=floor(U^(4/5)/F^(1/5)). Then H0>>U^(.19) and H0<<U^(.61)
for large X. For 1<=h,k'<=H0 the mixed difference has second
derivative comparable to F h k'/U^4. The second derivative bound,
divided by U, is
  O(sqrt(F h k')/U^2 + U/sqrt(F h k')).
Averaging over h,k' makes this O(sqrt(F) H0/U^2 + U/(sqrt(F) H0)).
For F between U^.99 and U^3.01, these exponents are at most
-.297 and -.097 respectively, uniformly. Both inequalities hold
eventually since V>=U, U>=exp(c L^.4). The twice iterated van der
Corput inequality bounds the fourth power of the original normalized
sum by a constant times 1/H0 plus this last mean. To see this apply
the elementary shift inequality |sum f/U|^2 << 1/H0 +
avg_h |sum f(u+h)conj(f(u))/U|, square, use Cauchy and apply it
again with the intersection interval. Endpoints cost no main term.
The uniform off-diagonal saving thus exceeds all powers of L.
Choose P'' and B large enough for the near pairs, and sum the O(L)
levels and take Cauchy in u. This proves (E), hence (D) and (A).

The proof can alternatively avoid the quoted second derivative test
by splitting into where the first derivative is within sqrt(lambda)
of an integer and its complement, with lambda the absolute second
derivative scale. For lambda<=1/16, there are O(1+U lambda)
monotonicity intervals between consecutive integers in derivative,
each contributing O(1/sqrt(lambda)) by counting the near set and
geometric summation by parts on the far set. For larger lambda
the trivial bound suffices.

Remaining difficulty: large D, and the full assembly of the signed
tapers. In particular this argument does not estimate the positive
square of FixedRationalClusters, where the N_l carrier at l=0
disappears. Every proof step here is paper-level.

