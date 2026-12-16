# Common-height Hecke grouping of the signed determinant kernel

Paper theorem. Keep the setup and references of VaughanHarperTrueTrace
(VTT), ordinary RH in the original triangle, with NO improvement of
Kim-Sarnak assumed. We now beat the positive 31/448 in that note at
the central double four-sevenths for denominators admitting the
indicated carrier. This does NOT include all denominators. In
particular two prime slots both near 2/7 with tiny complementary
product need not admit the carrier.

Put H=X/T=T^h0, where h0>=0. Use doubled q~A=T^a, q'~B=T^b with
.50<=a<=b<=.65, m=a+b-1, and remove q=q'. A factor v* of q
of doubled size T^z is to be selected as in
VaughanHarperFactoredCross section 1 (or an already separated
bounded-coefficient factorization with the same squarefree
and hard-cut rules). Put theta=7/64. The signed integral is
O(X^(1-c)) whenever, with fixed strict slack,

  z>m+h0,    z<a,    m+z<1,
  E := m+2h0+3z/2-(a+b)/2 + theta (a+b+z) < 0.                (1)

The second side may be an arbitrary independent bounded mask.
The first side can use the actual deterministic witness rule
of FactoredCross on any interior band of z satisfying (1), with
slack for binning and greedy overshoot, not arbitrary further
subsets. We allow any hard interval on q, q', lcm, ordering,
and any bounded exact-gcd multiplier including g=1. All large
gcds in this statement use the original signed field as in
section 1 below. The scope is the true shell without sign or
center averaging.

Example: at a=b=4/7, h0<=.01, all z in [.155,.17] have
strict slack (E at .17 is below -.009). Thus one can select
a true-factor mask across a nonzero fixed-width band in both
denominator exponents, not just a moving window. To make this
explicit, all .570<=a<=b<=.574, h0<=.01 and .160<=z<=.165
work: the first slack is at least .002 and the largest E is
.148+.020+.2475-.574+(7/64)*1.313 < -.014.
For example take small-prime mesh delta=.00005 and the first
subhistogram with R<=.1645 and R+log_T y(q)>=.1605 as in
FactoredCross. Then every squarefree q having a divisor with
exponent in [.161,.164] is included, and every accepted
factor lies in [.160,.165]. For use outside an existing whole
square simply intersect the q' interval with q'>B0(T). No
subtraction or summation over competing witness choices is used.

## 1. Change the order of Cauchy and remove primitive flags first

Write g=(q,q'), I=A/g,J=B/g. First remove g>=H X^sigma by
VaughanHarperAntiSpokes applied to the ORIGINAL masks, for
sufficiently small fixed sigma>0. Its power saving permits
order and lcm cuts. Thus throughout the remaining proof
g<=H X^sigma. If one starts with a sum over separately
factorized coefficients rather than an actual mask, apply
that deletion to the resulting bounded (or subpower) q
coefficients before opening the factors.

Keep the Fourier shift h of VTT fixed, outside Cauchy,
and pay H X^sigma by triangle inequality in amplitude.
This is important: no equality of two shifts is assumed in
the original integral. With lift data d,e|g, r=(d,e),
d0=d/r, e0=e/r, c0=g/(r d0 e0), ignore the term unless
c0|X+h, and set
   a0=(X+h)/c0, k=r kappa, |k|<=K=C L^3 A B/(g X).
Here a0 is a positive integer. The phase is exactly
 e_(e0 v w)(a0 kappa inv(d0 j)),
where i=q/g=v w, j=q'/g. As in FactoredCross remove
d*=(g,v*) to obtain
 V~T^z/d*, W~A/(g V), v~V,w~W.
In particular K/V<<L^3 T^(m-h0-z) and W/J<<1/V.
All hard cuts are separated before Cauchy as in VTT.
The sharp intervals and large Perron characters do not enter
the differentiated weights.

Enforce (kappa,v)=1 inside the v sum. Expand the two other
primitive tests by Mobius on f|kappa,w and u|kappa,j.
Since (w,j)=1 only (f,u)=1 contributes. For each f,u put
 w=f w1,  j=u j1,  kappa=f u k1,
 W1=W/f, J1=J/u, K1=K/(r f u).
The u and f disappear from the phase by exact cancellation:
             e_(e0 v w1)(a0 k1 inv(d0 j1)).                       (2)
Indeed (u,e0 v w1)=1, f is canceled from numerator and
modulus, and (d0,e0 v w1)=1. We retain the tests (g,f u)=1,
(g,v)=1, (f u k1,v)=1. All extra conditions (g,w1 j1)=1,
(f,j1)=1, (u,w1)=1 and any fixed outer weights are functions
only of w1,j1 and can be left on the outside of Cauchy.
In the inner sum retain exactly (j1,e0 v w1)=1 and
(d0,w1)=1 for the inverse. These imply the needed (w1,j1)=1.
Any pre-existing squarefree v,w separation is as in FactoredCross:
one must do the color/ordering separation before this step.
Only nonempty K1>=1 need be treated, so u,f<=K and
               W1/J1 << K/V << T^(-c2)
for some fixed c2>0. The shift to fixed h has not enlarged
the determinant k window.

## 2. The spectral estimate used in place of a point evaluation

Let n0 be squarefree, A0 a positive integer, all parameters
of polynomial size in X. For a sequence beta_n supported on
1<=n<=N<=n0, using the normalized coefficients of Blomer-Khan
https://arxiv.org/pdf/1706.01245 sections 3 and 11, at infinity
or an Atkin-Lehner cusp, we have
 sum_spectrum |sum_n beta_n rho(A0 n)|^2
   << X^epsilon (1+U)^O(1) A0^(2theta) (A0,n0) sum |beta_n|^2.   (3)
Here the spectrum has height at most U, the same conventions
as VTT (5), both signs separately and the continuous measure
included. We detail the conductor issue because simply applying
a sieve at length A0 N would lose the saving.

For the cuspidal part use new level n1 and old index M0 with
n1 M0|n0. In (3.11) of Blomer-Khan separate a fixed divisor
d|M0. Put e=(A0,d), d'=d/e. The input n=d' k is forced,
and the eigenvalue remaining is lambda((A0/e) k).
The ordinary Hecke identity gives
 lambda((A0/e) k) =
  sum_{l|(A0/e,k), (l,n1)=1} mu(l) lambda(A0/(e l)) lambda(k/l).
This is inversion of the usual Hecke product formula including
the multiplicative bad-prime factors. For a fixed l use
Kim-Sarnak (or Deligne) on the first factor, and the spectral
large sieve at level n1 on the second, with sequence
beta_(d' l j) and length N/(d'l). The large sieve norm factor
in the square is O(X^epsilon (1+U)^O(1)(1+N/(d'l n1))).
One may use the standard spectral large sieve cited in VTT;
equivalently use the embedded-strip proof in SMQ section 1
when the length is <=n1. For larger lengths split is not
needed: the strip at y~1/P for P>n1 has overlap O(1+P/n1).
Indeed, relative to one point in it, translates returning to
the strip have |c|<<P, n1|c and |c x+d|<<1 on their lower
row. Each c has boundedly many d and each primitive row gives
one transform modulo translations. Bessel therefore loses
at most this overlap. Dyadize the length with log cost.

The squared normalization relative to level n1 contributes
at most
 X^epsilon n1/n0 * (M0/d)^(2theta) d^2/M0
             <= X^epsilon n1 d/n0.
Multiplying by the sieve factor gives O(X^epsilon(1+e))
apart from the polynomial height cost, since d n1<=n0
and N<=n0. Here e<= (A0,n0). All divisor sums including l
cost subpower and the coefficients restricted to subsequences
never increase their original l2 norm. This proves the
cuspidal claim.

At squarefree n0 the Eisenstein conductor in Blomer-Khan
(3.4) must equal 1. By their (3.6), at index M0|n0 the
coefficient at A0 n is bounded by subpower factors times
 (M0 n0)^(-1/2) sum_{d|M0,d|A0 n} d.
By Cauchy on n multiples of d/e, the squared cost of this
d-term is at most d e N/(M0 n0)<=e times the beta norm
squared. Sum the divisors and integrate, proving (3).
The change of cusp is unitary on each spectral eigenspace
as described in VTT. No simultaneous Hecke basis at both
cusps is required.

## 3. The true short determinant, multiplicities and trace

Apply Cauchy on w1,j1. Use smooth doubled majorants as in VTT.
Write p=(v,v'), v=p v1,v'=p v2, and
   R=e0 [v,v'],    Q=R W1,  n0=d0 R,
   n*=k1 v2-k1' v1,    D=a0 n*.
The crucial point is that n0 is SQUAREFREE: v,v' are
squarefree on the selected side, e0,d0 are coprime squarefree
and coprime to v v'. The discarded w1,j1 coefficients have
not inserted any other factor into the level. Moreover
   |n*| << N*=K1 V/p << n0 T^(-c3),
   Ndual=Q/J1 << n0 T^(-c3),      Q J1 d0 << X^epsilon a0 N*,
   a0 N* << X^epsilon Q J1 d0.                                  (4)
Here the comparability has log slack from the choice of K,
and follows from g=c0 r d0 e0 and |h|=o(X). In particular
N*/n0<<K1/V; Ndual/n0=W1/(J1 d0). Adjust c3>0 if needed.

For n*=0 the normalized Cauchy square divided by (I J1/f)^2
=(V W1 J1)^2, before the h sum, costs O(X^epsilon K1/V)
by the same reduced-fraction count as VFC. For the complete
Ramanujan terms at nonzero D it costs O(X^epsilon K1^2/(W1 V^2))
by VFC2 (D is independent of p and w1 given v1,v2,k1,k1').
The latter is dominated by the former: K1<=V and W1 is
bounded below on nonempty terms.

For fixed v,v' and varying k1,k1', the coefficients beta_n
on n*=n in the nonzero-frequency Kuznetsov formula are bounded
in the following way. On |n|~N<=C N*, writing
 Bp=1+K1 p/V, we have
   sum |beta_n|^2 << X^epsilon K1 (1+N p/V) Bp.                 (5)
Indeed at fixed k1 the number of k1' in this range is
O(1+N p/V), and at fixed n the number of solutions is at most
O(Bp) by (v1,v2)=1. All weights are bounded up to subpower.
To justify this grouping when k1,k1' occur in the smooth
kernel, first expand that kernel on the fixed doubled
w1/W1,j1/J1 coordinates in smooth Fourier series. The resulting
coefficients, possibly depending on k1,k1', have arbitrarily
summable decay including fixed polynomial derivative costs.
This is valid since k and k' are bounded by K and the original
scaled kernel derivatives cost log powers only. Thus the
remaining smooth weights are independent of k1,k1' on each
separated term.

Poisson in j1 and use the same geometric normalization as in
VTT at cusps infinity,1/R, with s=d0 and modulus R w1 sqrt(d0).
The first spectral variable is now A0 n with A0=a0, the other
has length M<=X^epsilon Ndual. As in Drappeau
https://arxiv.org/pdf/1504.05549 proof of (4.33) Fourier
separate BOTH n/N and the dual variable after substituting
the Bessel argument. Their normalized derivatives have the
same bounds as in VTT, since both coordinates stay in fixed
doubled ranges and the two smooth test arguments depend on
their square roots or ratios. The transforms include the
factor max(1,Q^2 d0/(a0 N M))^theta. With (3) on the n side
and the short sieve on the dual side, sum geometrically over
M as in VTT, using theta<1/2. For each N the result is at most
 X^epsilon sqrt(J1 Q d0) a0^theta sqrt((a0,n0))
                      (1+N*/N)^theta ||beta||_2.                (6)
This is before the outer Cauchy factor. The possible trace
diagonal is covered by Cauchy on the two coefficient vectors.
All spectral transformations retain the actual sign and the
same fixed h; the fact that a0 is the same for every n on
this side is indispensable.

For N>=V/p, (5) makes the last two factors of (6) involving
N and beta at most X^epsilon K1 sqrt(Bp), since theta<1/2.
For smaller N the crude bound
   (1+N*/N)^theta ||beta||_2 << X^epsilon (N*)^theta K1 sqrt(Bp)
suffices. In both cases we may pay (a0 N*)^theta instead of
a0^theta. The coefficient gain of one K1 versus K1^2 survives.

Finally sum the v,v' pairs:
 sum_{v,v'} sqrt(Bp) sqrt((a0,n0)) << X^epsilon V^2 sqrt(g).
Indeed sum Bp<<X^epsilon V^2 by the ordinary gcd mean and
K1<=V, and (a0,n0)<=g (a0,v)(a0,v') has sum
O(X^epsilon g V^2). This verifies the average even when
a0 has many factors in common with the level.

## 4. Restoring the original scales

Use Q d0 << g I V/f, J1=J/u and a0 N*<<X^epsilon AB T^z.
After the outer Cauchy factor W1 J1 and normalization as above,
the nonzero-frequency squared bound, still before h summation,
is at most
  X^epsilon (K1/W1) sqrt(g I V u/(f J)) sqrt(g)
                                                (A B T^z)^theta.
Since K1/W1=K/(r u W), this is bounded by
  X^epsilon (A B/X) T^(3z/2) g (AB)^(-1/2)
                                                (A B T^z)^theta.
Here we used W~A/(g V) and discarded a gain 1/(r sqrt(f u)).
Restore h by multiplying this square by H^2 X^(2sigma).
Since AB/X=T^m/H and g<=H X^sigma, the final exponent is E
in (1), up to arbitrarily small losses. The zero determinant
cost after h is at most X^epsilon H^2 K/V
 << X^epsilon T^(h0+m-z), also strictly saving.
For the amplitude the normalization relative to I J still
has factor 1/(f u). Sum over f,u harmonically, then lift
choices at divisor cost and g with the original X/g weight.
Choose sigma and all auxiliary losses sufficiently small
in terms of the margins. This proves (1).

For orientation, at h0=0, z just above m the limiting spectral
exponent is now 2m-1/2+theta(1+2m), rather than
3m-1/2+theta(1+2m). The gain comes from grouping the real
signed shifts, not from an assumed change in the Ramanujan
exponent. The remaining factor-selection condition is real:
nothing here turns a balanced pair of 2/7 primes into a divisor
near 1/7. Nor does this argument give a saving for every lower
height in the original triangle.
