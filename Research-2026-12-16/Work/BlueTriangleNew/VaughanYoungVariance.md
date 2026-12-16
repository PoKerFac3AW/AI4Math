# A fixed-power advance below the sixth-moment transition

Paper estimate for the off-diagonal requirement in SharpSingleVariance,
using SharpCommonCentres and VaughanTwoSlotArc. It concerns the two
smoothed shallow-sieve factors G, not arbitrary rough coefficients.
The new ingredient is Young's rational large sieve, Theorem 1.2,
https://arxiv.org/pdf/2208.03358 p.3. The estimate retains the
fixed N and uses no new hypothesis on zeros. Not Lean.

Write w=10^(-5), 0<e0<w/10000, A large,
 A^(1/3) <= K <= A^(1/3+w/100),   A^2<=N<=A^3,  H=A/K.
The lower end can be enlarged to K>=A^(.332) without any change.
Take the joint-sieve direct pair G of the preceding notes, supported
on doubled smooth rectangles of X,Y=A^(.5 +- e0), divisor lengths
<=A^e0, normalized as in VaughanTwoSlotArc. Allow A^o(1) rectangles
and all its indicated twists and normalized derivatives. For the
full pair assume the diagonal hypotheses of SharpSingleVariance
(with an upper mass bound O(1)); this is needed only for the
O(1) rather than A^o(1) cost of the diagonal and constant mode.
Then the normalized mixed mean
    integral |T B|^2 dmu/(A H)
is bounded. In fact the centered j!=0 part in that note saves a
fixed power of A. The off-diagonal proof below permits two different
rectangles G_1 and G_2. The A^o(1) factors in the proof may depend
on w. Write R_i=X_i Y_i, X_* comparable to K max_i R_i (or a
common upper support bound K A^(1+2e0) times a fixed constant),
D=sqrt(K A), and E as in that note. Thus any piece with
 Z=sum_{j!=0} integral_E |S_j(alpha)|^2 d alpha << K A^(-w/4)
                                                               (1)
suffices by SharpSingleVariance (4), since
 K^2 X_* / A^2 << A^(3w/100+2e0).
Here S_j is K^(-1) times the sum over k,k'=k-j both comparable
to K of G_1(k alpha) conjugate(G_2(k' alpha)) with bounded weights
v_k conjugate(v_k'). Both k's are positive (split signs first).
All interval endpoints and implied constants below are harmless.

## 1. Remove rare sets without ever taking a fourth moment of a peak

For each k and each rectangle use a reduced approximation
k alpha=a/q+beta, prioritizing the arcs P=q(1+R_i|beta|)
<=A^(.5-3e0) as in SharpCommonCentres. These are unique; elsewhere
choose one Dirichlet approximation as in VaughanTwoSlotArc.
Write q~Q, 1+R_i|beta|~B, and P~Q B on dyadic ranges.
In all cases P<<A^(.5+2e0), and
 |G_i| << A^(10e0+o(1)) sqrt(R_i)/(Q B).                          (2)
In the priority arcs there is arbitrary extra B decay (up to an
arbitrarily small absolute error). The reduced centre of alpha is
c/d=a/(k q) modulo one. Its distance from alpha is O(B/(K R_i)),
and q=d/(d,k). These statements require no uniqueness outside
priority arcs.

First subtract from the original centered expression all pairs in
two priority arcs with the same centre c/d and d<=D A^(-w).
Their full contribution saves a power by SharpCommonCentres section 1:
the d restriction is independent of the numerator and of p.
Do NOT insert any other alpha mask in that use of prime cancellation.
Define the rare set F by covering all fractions c/d of denominator
d<=D A^(-w) by |alpha-c/d|<=2/(d D) plus a width A^(w/2)/D^2.
Also include all intervals |alpha-c/d|<=2/(d D) with d<=D
whose squarefull part (the product of exact powers p^a||d, a>=2)
exceeds A^(10w). Then |F|<<A^(-w). Indeed squarefull integers
are of the form u^2 v^3 and their reciprocal tail above Z is
O(Z^(-1/2)) by dyadic counting. Each individual d contributes
O(1/D) from the first width. Outside F the subtracted pairs
are negligible: at least one B>>A^(w/2-2e0), so use arbitrary
decay. Thus outside F the full uncut S_j can be used.

On F intersect E, the remaining pairs with P_1 P_2>A^(1-w/4)
satisfy (1) immediately by (2), the measure of F, and O(K)
choices of j. For different centres and the complementary product
range apply SharpCommonCentres section 2 verbatim with (2):
its grid counts allow arbitrary restrictions and require no
amplitude smoothness or uniqueness. Explicitly the squared integral
per fixed pair k,k' summed over denominators costs A^(40e0+o(1));
the local degree per j is at most
 A^o(1) K Q_1 Q_2 B_1 B_2/min R_i << K A^(-w/4+2e0+o(1)).
Thus this part satisfies the slightly weaker exponent -w/5 in
(1), still sufficient. We use this weaker threshold throughout
if necessary.

For remaining same-centre pairs, sum by d~D_0. At a fixed alpha
their common
radius is bounded by W=min_i O(B_i/(K R_i)), and
 D_0^2 W << K min_i(Q_i^2 B_i/R_i).
This last bound alone need not be O(1). Use instead the following
two regimes. For D_0<=D A^(-w) with a nonpriority arc, or more
generally any D_0, the number is O(1+D_0^2 W) by Farey spacing.
For one centre each slot has at most A^o(1) K Q_i /D_0 choices,
by the divisor argument of SharpCommonCentres (2). By Cauchy
at fixed j the maximum multiplicity is at most
 A^o(1)(1+D_0^2 W) K min(Q_i)/D_0.
Integrate the squared products by summing over O(D_0^2) centres,
each of width O(W), and the product of the two choice counts.
After K^(-2) normalization the bound is
 A^(44e0+o(1)) (1+D_0^2 W) A/(D_0 max(Q_i) B_1^2 B_2^2)
                          * min(B_i).                              (3)
The part with D_0^2 W costs at most A^(46e0+o(1)) using
D_0<<K min(Q_i) and W<<min(B_i)/(K A^(1-2e0)).
For the other part when D_0>D A^(-w), use max(Q_i)>>D_0/K
to get O(A^(2w+44e0+o(1))). Otherwise some P_i>A^(.5-3e0)
and the holes of E give D_0>>K A^(-2e0)/min(B_i) since the
sample is a nonzero fraction with prime denominator ~A and
D_0<A. So the term costs O(A^(.5+49e0+o(1))/K), also sufficient.
This finishes F. All dyadic summations have subpower cost.

## 2. Large Farey denominators and removal of exceptional k

Outside F fix a measurable choice of reduced alpha=c/d+theta
with D A^(-w)<d<=D and |theta|<=2/(d D) by Dirichlet.
For k in the interval discard those with gcd(k,d)>A^(10w)
in either slot, at the following cost. There are at most
K A^(-10w+o(1)) of them by summing over divisors of d.
Their total absolute G mass at each alpha is
                    << K A^(-2w).                               (4)
Indeed P>=A^(.5-4w) costs at most A^(4w+11e0+o(1)) each.
For smaller P ignore B>A^(w/4) by rapid decay. Each remaining
centre has denominator d0>D A^(-w) since alpha is outside F,
and d0<=4 K A^(.5-4w). In a doubled d0 range of size D0 the
count of centres is << 1+D0^2 A^(w/4+2e0)/D^2. For each centre
the sum over all eligible k costs at most
 A^o(1) K sqrt(R_i)/D0
by (2) in its sharp priority version and the divisor count.
Multiplication and dyadic summation give (4) with room.
By the elementary discrete convolution inequality l1*l2 -> l2
for the j correlations, the loss in Z from these pairs is at most
 A^(-4w) sum_k integral |G_i(k alpha)|^2 d alpha << K A^(-4w+o(1))
by Parseval and divisor bounds. Split the pairs by the first bad
slot to avoid double counting.

Thus we only need k,k' with both gcd's small. Open the four
divisors in the two rectangles, initially fixing them (there
are <=A^(4e0) choices). In one rectangle with divisors f,h
put U=X/f,V=Y/h,b=fh, g=gcd(k b,d)<=A^(11w), d'=d/g,
l=k b/g. Double Poisson modulo d', using (c l,d')=1, gives exactly
 G_{f,h}(k alpha)= sqrt(R)/(b d') sum_{u,v in Z}
      e_{d'}(-inv(c l) u v)
      I(u U/d',v V/d', k R theta),                                (5)
 I(x,y,z)=integral W(s,t) e(z s t-x s-y t) ds dt,
where e_m(x)=e(x/m) and inv means inverse modulo the subscript.
Indeed the complete bilinear transform is d' e_{d'}(-inv(c l)uv).
Here |k R theta|<<A^(w+2e0). Truncate |u|,|v|<=sqrt(K) A^(3w)
by arbitrary integration by parts, with error O(A^(-100)).
For |u| beyond this range, |u|U/d'>>A^(3w-2e0), larger than
the first derivatives of the remaining phase factor; the same
applies to v. A product-decay estimate follows by differentiating
W e(zst), with each derivative costing O(A^(w+2e0+o(1))).
The tail bound includes the sum over the untruncated variable.

The two coordinate axes must be combined BEFORE truncating.
For u=0, summing I(0,vV/d',z) over all v gives zero by Poisson:
the t support contains no multiple of d'/V>>sqrt(K) A^(-13w).
For v=0 the same holds. Thus their union contributes exactly
-I(0,0,z), since the origin was counted twice. Retain this as
one signed origin, not O(sqrt(K)) separate terms.

Rescale theta=t0/D^2, |t0|<=2 A^w. For fixed t0 on a doubled
d range d~D1, the product of the two I factors can be separated
from d via a Fourier series in d/D1 (smooth cutoff one on the
interval). Its harmonics have absolute coefficients bounded by
 A^(36w+o(1))/(1+|m|)^2.
Indeed each scaled derivative costs at most O(A^(16w+o(1)))
by the bounds on u,v,g,d and U,V. The d^-2 factor in the product
of prefactors is treated identically after extracting D1^-2.
We can therefore keep just one harmonic with arbitrary bounded
coefficients independent of c,d, at squared cost A^(72w+o(1)).
The normalized prefactor of the two slots, including K^-1,
is bounded by K^-2 A^(25w) after this extraction. The ensuing
integral may be enlarged to all reduced c and all d in the range
and |t0|<=2 A^w, since the squared expression is nonnegative;
the Jacobian is D^-2. No derivative of a Farey cell is taken.

## 3. Arithmetic separation and rational multiplicities

Fix g_1,g_2 in (5). Let b0 be the full part of d on primes dividing
g_1 g_2. Since the squarefull part is at most A^(10w),
 b0<=g_1 g_2 A^(10w)<=A^(32w).
Write d=b0 s, (b0,s)=1. Fix s and c modulo b0 as residue
classes for the small CRT factors (not the integer s itself).
The conditions gcd(k b_1,b0)=g_1 and gcd(k' b_2,b0)=g_2 are
now independent of s. The remaining coprimality condition is
(s,k b_1 k' b_2)=1. CRT in (5) and its conjugate gives, up to
unit factors independent of s and of c modulo s, the phase
                  e_s(-inv(c b0) r),
 r= g_1^2 u_1 v_1/(b_1 k) - g_2^2 u_2 v_2/(b_2 k').               (6)
The sign on the second term is essential. We can restrict to the
small-part residue conditions when defining coefficients and
enlarge s,c modulo s after taking squared absolute values.

For fixed j=k-k'!=0 let C_j(r) be the summed coefficient of
the reduced rational value in (6), initially ignoring the part
of the coprimality involving s. The bound needed below, valid with
any absolute-value-one-or-smaller coefficients, is
 sum_{j!=0,r} |C_j(r)|^2 << K^4 A^(120w+o(1)).                    (7)
Also for r=a/b' reduced and nonzero,
                 |a| b' << K^4 A^(32w).                          (8)
Here and below slot-dependent divisors b_i are fixed, not b'.
To verify, set t_i=g_i^2 u_i v_i. First restrict to u_i v_i!=0.
Each t_i has A^o(1) representations by the divisor bound and
|t_i|<=K A^(28w); thus |r|<<A^(28w) and
b' divides b_1 b_2 lcm(k,k'). This proves (8).
Split by h0=gcd(k,k')|j, at subpower Cauchy cost. For a given k,
the equation for t_1,t_2 has at most h0 A^(29w+o(1)) solutions
because the step in t_1 is b_1 k/gcd(b_1 k,b_2 k') and
gcd(b_1 k,b_2 k')<=b_1 b_2 h0.
For given b', the count of k's is at most
 A^o(1)(1+K b_1 b_2/b'): each prime power of b'/(b',b_1 b_2)
can be allocated entirely to k or k', giving one residue class
modulo their allocated product. Thus each tuple can be charged
at most h0 A^(30w+o(1))(1+K/b') matches. The 1 part summed over
all tuples is <<K^4 A^(43w+o(1)) since
sum_{k,k'} gcd(k,k')<<K^2 log(2K) and each pair has O(K^2 A^(12w))
tuples. For the K/b' part, for fixed k,k' sum over possible b'|b_1
b_2 lcm(k,k') and O(b' A^(28w)) numerators; each has at most
h0 A^(29w+o(1)) tuples. This costs at most
 K A^(87w+o(1)) sum_{k,k'} gcd(k,k')^2 << K^4 A^(87w+o(1)).

If exactly one t_i is zero use the single origin just proved.
The fixed-k bound for the other t is then A^o(1), so the same
estimates apply. For both origins there are O(K) tuples per j
and O(K) choices of j, costing O(K^3). This proves (7).

## 4. Young's sieve and final exponents

Here is the precise variant needed. For rational inputs r=a/b'
in lowest terms, b'>0, 0<|a| b'<=Y0, coefficients C(r), one has
 sum_{s<=D} sum_{x mod s}^*
      |sum_{(b',s)=1} C(r) e_s(x r)|^2
          << A^o(1)(D^2+Y0) sum_r |C(r)|^2,                        (9)
for polynomial sizes. Indeed Young Theorem 1.2 gives this with
(ab',s)=1 after splitting signs and dyadic ranges. Split further
by z=gcd(|a|,s) with Cauchy cost tau(s), replace s by z s1 and
a by z a1, and note the x lift has multiplicity at most z.
Use the theorem with D/z,Y0/z, retaining (b',z)=1 on inputs.
The cost z((D/z)^2+Y0/z) is sufficient, since each input occurs
for at most tau(|a|) different z. The zero rational can be added
separately with cost O(D^2). The trailing dt in the displayed
arXiv definition of the additive norm has no integration variable;
the accompanying text explicitly states that the T aspect is
omitted. The phase is a times the inverse of b' modulo s.

For the additional (s,k b_1 k' b_2)=1 restriction insert
sum_{l|s, l|k b_1 k' b_2} mu(l), with Cauchy cost tau(s), and
retain (b',s)=1 redundantly throughout. For each l extend s to
all s and apply (9). Summing the resulting coefficient squares
over l costs at most A^o(1) times the absolute collision count
(7), since each tuple admits at most tau(k b_1 k' b_2) choices.
As c modulo s varies, -inv(c b0) covers the units once. Imposing
the fixed c class modulo b0 as well thus has no further lift cost.
Everything in (9) is applied to the sum with s-independent
coefficients, after the harmonic separation of section 2.

For completeness the number of external choices of the four
divisors, g_1,g_2, b0 and the two small residue classes is at most
 A^(4e0+22w+96w)<=A^(119w).
Use Minkowski, costing at most A^(238w) on the squared norm.
Thus (5)-(9) bound the remaining Z by
 D^(-2) A^(w+o(1)) K^(-4) A^(50w+72w+238w)
              * (D^2+K^4 A^(32w)) K^4 A^(120w+o(1))
     << A^(515w+o(1)) (1+K^3/A).
This is much smaller than K A^(-w/4) in the stated range.
Together with sections 1 and 2 this proves the asserted power
saving (using -w/5 in (1) when specified). The power losses allow
all fixed logarithmic costs, also from the smooth Mellin restrictions
and the two Sobolev inputs. The diagonal and constant mode remain
exactly as in SharpSingleVariance; no log loss is permitted there.

## 5. Consequence and boundaries

Apply Cauchy with the first two direct half-slots in T B, and
the remaining three plus all spectators in the other bucket of
length at most A^(3*.51+.22). This has a fixed margin below A^2
and uses the ordinary fixed-margin sieve of VaughanJointSieve.
For the first pair the full mass with tau weight is bounded by
the same Euler argument (use submultiplicativity and Cauchy on
factorizations), and additive twists leave its absolute coefficients
unchanged, so SharpSingleVariance's diagonal condition holds.
Take exponent bins and divisor bounds sufficiently small compared
with e0, keeping the corrections of VaughanJointSieve fixed; this
is possible because the exceptional neighbourhood in SharpThreeBin
can be arbitrarily small but fixed. Mellin twists outside fixed
log powers are truncated as in the original Gevrey step, not by
taking absolute values of divergent tails.

The resulting O(A sqrt(N H) log N) bound for these exceptional
blocks in the critical A window is sufficient by the same geometric
summation as VaughanJointSieve. Since log_A K=1-2h/(1-h)+o(1)
there, this gives for example the whole extra fixed interval
                 1/4-10^(-8) <= h <= 1/4
on the five-slot side (the derivative magnitude is <4 nearby).
It is a small fixed-power extension, not the full interval to 1/5,
and does not address other branches of the triangle problem.
