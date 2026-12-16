
# A few-prime-factor prime-modulus sieve by random deletion

This is a quantitative strengthening of SharpFourEdge section 9.
All estimates here are paper arguments. Set L=log(2A), J=log(2L)
and Omega(n)=sum_{p^v || n} v with Omega(1)=0. Use the normalized
measure log(p)/(A(p-1)) on nonprincipal characters modulo primes
A<=p<2A. For any fixed D>0, J^(-D)<=s<=.1,
 X<=A^(2-s), and b supported on n<=X with Omega(n)<=epsilon J,
we have for a sufficiently small absolute epsilon>0
        integral |sum b_n chi(n)|^2 dmu/A <<_D s^(-1) sum |b_n|^2.  (S)
No lower bound on the individual prime factors is required.
In particular this estimate allows a moving weak sieve scale
without losing a second reciprocal of that scale.

## 1. Random deletion in the length-dominant hybrid estimate

Use the notation and proof of SharpRoughPrimeSieve (5), including
its hyperbolic version. Replace the rough support by Omega<=epsilon J,
and assume the length-dominance margin sigma>=J^(-D)/4. Take
 B=A^(sigma/10), shrinking sigma below .1 if necessary.
Independently retain each prime <=B in a sieve set S with probability
1/2. The chance that a fixed allowed integer misses all primes in S
is at least 2^(-epsilon J). The dual sum in (5) is nonnegative term
by term before expanding the square. Thus it is bounded by
2^(epsilon J) times the expectation of the corresponding dual sum
over integers avoiding S.

For each S insert the squared elementary sieve of that note, now
with squarefree divisors <=B supported on S. All Fourier spacing
estimates are unchanged and uniform. In the main term (6) the
same upper bound 1/G(S) holds: in its proof only the divisors of q
supported on S enter, so their unrestricted reciprocal-totient sum
is at most q/phi(q), and the uniqueness argument uses the same
restricted divisor set. By section 1 of that note for fixed small
absolute kappa>0,
 G(S) >> prod_{p<=B^kappa, p in S} (1-1/p)^(-1).
Indeed weighting squarefree products by 1/phi, the expected log
of such a product is <=sum_{p<=B^kappa} (log p)/p, so at least
half the weight is <=B. Consequently
 E[1/G(S)] << prod_{p<=B^kappa} (1-1/(2p)) << (sigma L)^(-1/2).
This uses Mertens only. The hybrid replacement for L^(-1) is
therefore O(2^(epsilon J)/sqrt(sigma L)). Bounds for integrations
by parts are uniform by the Gevrey argument of SharpFourEdge (5)
with order ceil(C0 J^D). The same error estimates apply after
expectation since they held for every S separately.

## 2. Exceptional additive arcs

Run SharpRoughPrimeSieve sections 2,4,5 on a layer
 A^(2-1.2s)<=n<=A^(2-s), s<=.1.

One must not bound the number of low-Omega divisors of an
ARBITRARY denominator c by exp(O(epsilon J)) pointwise. Instead
perform character orthogonality BEFORE Cauchy. For completeness
write the original Fourier sum at a/c+beta for (a,c)=1 as
 sum_{g|c} sum_{m:(m,d)=1} b_{gm} e(beta g m) e(a m/d),
 d=c/g.
Expand e(a m/d) on the unit group mod d, with coefficient of
conjugate(chi(a)) equal to a Gauss sum divided by phi(d) times
chi(m), up to simultaneous conjugation depending on convention.
Lift all these characters to modulus c. Orthogonality in a mod c
gives phi(c) times a sum of squares, one for each primitive
character psi of conductor q|c; the possible inducing characters
mod d for fixed psi are unique, and require q|d. Their Gauss sums
have absolute value <=sqrt(q) by the induced Gauss identity.

Within this square remove (m,d)=1 by inclusion-exclusion with
l|d and (l,q)=1, putting m=l u. All nonempty terms satisfy
             g l | c/q,     Omega(g l)<=epsilon J.
Apply Cauchy to the pairs g,l at this stage only. Its cost is
at most, with 0<theta<1 fixed and F(v)=sum_{w|v} theta^Omega(w),
 sum_{w|c/q, Omega(w)<=epsilon J} tau(w)
      <= (2/theta)^(epsilon J) F(c/q).
The remaining coefficient of the square of
 B_{g,l,psi}(beta)=sum_u b_{glu} psi(u)e(beta g l u)
is bounded before this Cauchy cost by
           phi(c) q/phi(d)^2 <= g q/phi(d),
exactly the previous weight. With d=q l k,
 F(c/q)=F(g l k)<=F(g l) F(k)<=2^(epsilon J) F(k).
Now F has sufficiently small average:
 sum_{k<=x} F(k) <= x sum_{w<=x} theta^Omega(w)/w << x L^theta
for x<=A^3, by the Euler product and Mertens. Hence (8) of
SharpRoughPrimeSieve acquires at most the factor
             O((4/theta)^(epsilon J) L^theta)
by partial summation on the same bounded-ratio intervals in k.
The puncture in beta is unchanged. The remaining u still satisfies
Omega(u)<=epsilon J. Apply section 1 above in the Mellin step with
sigma=s/3. Finally the number of pairs g,l with gl|n for any fixed
input n is at most 4^Omega(n)<=4^(epsilon J). Thus the exceptional
cost relative to the good-density bound is at most
     O_D(J^(4+D) (32/theta)^(epsilon J) L^(theta-1/2)).
Choose theta=.1 and epsilon=.01, for which the exponent of L is
strictly negative. As in SharpFourEdge the good-density bound
itself is O(1/s). Combine the layers by increasing s by factor
1.2 until reaching .1 and summing the geometric square-root costs.
The remaining length below a fixed margin can be split into a
bounded number of power layers as in SharpRoughPrimeSieve, with
the same argument at fixed margin and ordinary orthogonality on
n<=100A. This proves (S).

## 3. Consequence for weak arithmetic slots

Let E denote the coefficient square-mass upper bound in
VaughanThinEnergy with delta>=J^(-D) and a fixed number of slots,
including possible repetitions. For s>=J^(-D) the normalized
mean square is
                      <<_D poly(V) E/s.                           (W)
Indeed apply (S) to the low-Omega part. For the tail use (4) of
SharpFourEdge. The tail mass is at most
       (1.1)^(-epsilon J) poly(V) delta^(-C)
for a fixed C. Insert (1.1)^Omega into the unrestricted squared
mass majorant. The coefficient after removing n^(-1/2) is bounded
by tau_k(n) times a bounded factor per prime and, for each prime
p<=N^(c delta), one factor min(1,V log p/(delta log N)).
The Euler product for the weighted square is polynomial in V and
1/delta by Chebyshev and Mertens, and the higher powers converge
since 1.1<2. Thus the tail beats any fixed power of J including
that in (4), and also any fixed power of delta required by E.
All outside scalar costs are carried unchanged. This proves (W)
without requiring a separate small-prime divisibility estimate.

The argument gives no power saving for lengths above A^2, and
the few-prime restriction in (S) is material.


## 4. Small fixed powers of log and a divisor-count variant

In (S) one may take s>=L^(-.01) with the same epsilon=.01.
Indeed the order of integration by parts can be ceil(C L^.01);
the Gevrey constants are exp(O(L^.01 log L))=A^o(1).
In the proof of (9) of SharpRoughPrimeSieve,
V0^2 A^(-s/8)=o(1) uniformly. The hybrid loss sigma^(-1/2)
is at most O(L^.005). Thus the exceptional bound is at most
 O(J^4 L^(.005+.1-.5+.01 log(320))),
still negligible. In (W) we may correspondingly take delta
as small as L^(-eta) for sufficiently small fixed eta depending
on the slot count and the exponent of delta in E, since
(1.1)^(-.01 J) saves a fixed power of L. Below that delta
the ordinary bound O(J/s) absorbs J into delta^(-epsilon')
for any fixed epsilon'>0.

There is also a direct variant of (S) for tau(n)<=exp(.005 J)
instead of the Omega condition. The number of DISTINCT prime
divisors then is <=.01 J, enough for random deletion. At the
pair-count step put F(v)=prod_{p^a || v} (1+.1 a).
For gl|n we have tau(gl)<=exp(.005 J) and omega(gl)<=.01 J,
where omega counts distinct primes. Thus
 #pairs <= exp(.005 J) 10^(.01 J) F(c/q).
Indeed sum over w|c/q with omega(w)<=.01J, and bound the
multiplicity tau(w) first under its actual restriction. This F
is submultiplicative by prime powers, F(gl)<=tau(gl), and its
mean is O(L^.1) by writing F(v)=sum_{w|v} .1^omega(w).
The final pair count on n is <=tau(n)^2<=exp(.01 J).
All costs fit the preceding constants; the inherited restriction
on u follows by divisibility. Thus the same (S) holds. In
particular arbitrary coefficients with bounded divisor-weighted
square mass sum tau(n)|b_n|^2 may be estimated in terms of that
mass with cost O(1/s) for s>=L^(-.01), by applying (4) of
SharpFourEdge to the tail. This variant does not require the
specific weak majorants from VaughanThinEnergy.

