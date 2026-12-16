# Mixed mirror, D<=X: all close neighbors, and a single-loglog remainder

Paper complement to BlueMirrorAssembly. We work with its continuous
integral, X=N, R=3X, Q=sqrt(XL), and the SAME N, W, chi, t and K.
This concerns only q<=Q<q' and D=lcm(q,q')<=X. The large-D
part of the mixed term is separate. Set g=(q,q'), q=gu, q'=gv,
G,U,V the lower ends of the respective dyadic bins. Then u<v.
For each pair of retained primitive numerators write k=av-a'u;
k!=0 and |k|X/D << L^3. The gap is |k|/D.

Result. The following all cost O(X L^2), individually and together:
* every noninitial cell a>=u;
* every box with G>=L^B, or V/U<=L^C;
* every first-cell term except those with
   G<L^B, V/U>L^C, U>sqrt(V)/L^C, a<=(1+U^2/V)L^C;           (1)
* all pairs whose gap is <=C0/X, for any absolutely fixed C0,
  including (1). More quantitatively the entire mixed D<=X piece
  restricted by |k|X/D<=R0 costs
        O(X L^2 (1+log(2+R0))),  1<=R0<<L^3.              (2)
Here B,C are sufficiently large absolute constants. Thus there is
no missing log from the common factor g, even when it is small.
The bound for arbitrary R0 is not uniform in R0. In particular the
current worst remaining cost is X L^2 log L.

## Prior pieces and the thin boxes

By BlueMirrorG (its off-diagonal proof does NOT need q>Q except
in the small-G exception), with the continuous taper changes in
BlueMirrorAssembly, G>=L^B suffices when V>=exp(L^.4).
For smaller V use the absolute boxes there. For G<L^B,
D>>X/L^3 forces V>=sqrt(X)/L^O(1) since U<=V. If V/U<=L^C,
G,U,V each have O(log L) choices. The absolute estimates of
BlueMirrorAssembly cost O(X L (log L)^O(1)) for all these boxes:
the mixed upper cutoff on q does not increase those absolute counts.
The remaining V/U>L^C boxes outside (1) follow from SignedLcmBV
and SignedLcmAverage: at fixed g,u,a,k,alpha, the mirror multiplier
is independent of v and of bounded size after its factor 1/alpha
is removed. The smooth alpha integration has length O(L^3) after
rescaling by X, and all the variation bounds there may lose arbitrary
fixed powers of L. One may impose |k|X/D<=R0 at the same time since
it is a size interval in v, and in g for the common-factor argument.
Choose B first for the large-G argument, then C large enough also
for the estimates below. Enlarging C only makes the V/U<=L^C boxes
a fixed larger family of the same size. On (1) we still take a<u.

## Exact freezing of the carrier up to power-smaller errors

In (1), U>=X^.31 and V<=X^.69 for all sufficiently large X.
Here q,q' are both between X^.30 and X^.70, and
  b_q=mu(q)/phi(q)+O(X^(-.04)/q).
Indeed RH gives M(y)<<y^(3/4); excluding divisors of q costs
exp(O(L^.25)) by the usual convolution over q-smooth integers.
At s=1 the series sum_{(n,q)=1} mu(n)n^(-s) and its derivative
therefore converge by partial summation, with values 0 and q/phi(q)
from the Euler product at s>1 and the simple pole of zeta.
The tail from 3X/q, including the log, has the stated bound.
This use of ordinary RH does not require uniformity in reduced
residue classes. The errors summed by the previous absolute estimates
are power smaller.

Since z=a/(gu)>=1/Q and |alpha-z|<<L^3/X, replace W(alpha) by
W(z) with relative-to-envelope error O(L^3 Q/X); this costs a
power smaller by the same absolute argument. Keep the location
z in [L^8/(2X),2/L^2], restoring zero terms where W vanishes.
Remove the two kernel cutoffs and integrate over a full period.
All omitted tails are O(X^-9) per discarded kernel by the ramp
estimate. To avoid introducing an artificial sharp edge in k, one
may restrict to 0<|k|<=C1 L^3 D/X throughout, with C1 a fixed
constant large enough to contain the original strip; we do so.
Also impose |k|X/D<=R0 for the quantitative assertion. Exact Fourier
orthogonality in alpha gives
  e(X z) t^X H(k/D),   H(y)=sum_n chi(n)chi(X-n)e(-ny).        (3)
In the notation of (1) the sign in H follows by using n for the
second numerator. Write w_0(z)=z W(z) and H_0(y)=y H(y).
They are bounded uniformly: the latter by one finite difference on
the product of the two ramps, of total variation O(1).
Furthermore |z w_0'(z)|=O(1) and |y H_0'(y)|<=O(L^6)
on |y|<=C1 L^3/X, by direct differentiation of the finite sum.

## Cancellation in every small common-divisor bin

Fix k,G,U,V and A0<=a<2A0, with 1<=A0<=2U. The exact prefactor
after (3) apart from t^X and (G U)/(a k) is
  mu(u)mu(v) eta(u)eta(v) * mu(g)^2 eta(g)^2/g
times the bounded factors (g/G)(u/U), w_0(z), H_0(k/D), the carrier e(Xa/(gu))
and the coprimality tests; eta(m)=m/phi(m). Indeed
  (g^2uv)^(-1) (gu/a) (D/k)=u/(ak).
The only g-dependent arithmetic tests are (g,u v a a')=1.
All others may be discarded AFTER taking the modulus of the g sum;
retain (a,u)=1 and the congruence av=k mod u. On this enlarged
set a'=(av-k)/u is still positive and <gv for large X, because
a<u, V is a power of X and |k| is polylogarithmic. The extra
restriction a<=(1+U^2/V)L^C is a dyadic-bin bound; if interpreted
with the actual variables it just gives another monotone cutoff.

Let T(a,u,v) be this inner g sum, retaining all size tests and
amplitude factors. For fixed u,a the eligible v lie in a single
class mod u, and
  sum_{v~V in class} eta(v)^2 << V/U .
In detail expand eta(v)^2=sum_{d|v} c(d), c squarefree supported,
0<=c(d)<=8^omega(d)/d. For classes coprime to u, divisors d
sharing any prime with u give no hits, so the cost is bounded by
sum_{d<=2V} c(d)(V/(U d)+1)<<V/U+L^8. Retain (k,u)=1 from
the original restrictions, making the class reduced; take C>10.
Also sum_{u~U}eta(u)^2<<U. Thus Cauchy bounds the box by
  O( G U sqrt(A0 V)/(A0 |k|) * (sum_{a,u,v} |T(a,u,v)|^2)^(1/2) ).
We claim this last square sum is O(A0 V/G).

The diagonal g=g' follows from the O(A0 V) count and
sum_{g~G}eta(g)^4/g^2<<1/G. For g!=g' put m=lcm(g,g')<=4G^2.
The tests require (u a,m)=1. Along v=k/a mod u the remaining
tests on v are precisely
  (v,m)=1,   (a v-k,m)=1 .
This uses invertibility of u mod m. The number b of allowed
residues mod m depends only on a,k,m. Each gives one class mod um.
For fixed a,u replace the sum over this progression by (um)^(-1)
times its integral over V<=v<2V with all the same size cutoffs.
The error per class is O(L^7) by one-dimensional partial summation:
the two bounded w_0 H_0 factors have total variation O(L^6),
and the support is an intersection of O(1) intervals. This costs
O(A0 U G^2 L^7) after both g weights are summed, since their total
absolute mass is bounded. Choosing C>3B+10 makes this O(A0 V/G).
No uniform progressions theorem on mu is used at this step.

For the integral main term interchange v and u summations/integration.
For fixed a,v the only arithmetic restriction on u is now
  (u,a k m)=1.
There is a factor b/m<=1 and a factor 1/u. Size tests on u give
a bounded number of intervals; variation of the remaining amplitude
is O(L^7/U). The oscillation is
  e(X a(1/g-1/g')/u).
Expand the coprimality via d|a k m. The d>U^.01 terms lose at most
O(U^(-.01+o(1))) after absolute summation with 1/U, since
tau(a k m)=U^o(1). For d<=U^.01 put u=d j. The length scale
T=U/d is at least U^.99; the phase size
  F=X a |1/g-1/g'|/U
is between T^.98 and T^3.1 for large X since
V>=U, V<=U^2 L^(2C), g,g'<=2L^B, X/L^3<<GUV<=X.
The reciprocal-phase proof of BlueMirrorG, with length
floor(T^.8/F^.2) in the two differencings, now gives a power
saving uniformly over subintervals: the two normalized second-
derivative terms have exponents <= -.27 and <= -.094 respectively,
and the shift length is at least T^.18 up to rounding.
The logarithmic variation and divisor count are harmless. Thus
all integral off-diagonal terms are O(A0 V X^(-c)) for some c>0.
This proves the square-sum claim with no residual logarithm in G.

## Summation and limitation

The bound per k,G,U,V,A0 is
   O(G U sqrt(A0 V) sqrt(A0 V/G)/(A0 |k|))
       = O(G U V/(sqrt(G) |k|)).
Thus for fixed G,U,A0,k summing V with GUV<=X is geometric, costing
O(X/(sqrt(G)|k|)). Summing over dyadic G again costs an absolute
constant, and there are O(L^2) choices of U,A0. Finally |k|<=R0
since D<=X. This proves (2). In particular all determinant classes
|k|<=C0 have the desired bound EVEN WITHOUT a lower bound on D/X.
For unrestricted k the uniform price still contains the harmonic
sum up to O(L^3); that is a single log L. A bound for the resulting
signed k sum independent of L is not established here.

