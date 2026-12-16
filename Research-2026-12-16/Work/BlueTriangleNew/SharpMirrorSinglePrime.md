# A single large prime, no medium divisor, at the actual coprime edge

Paper result, ordinary RH. This is a second application of
SharpMirrorDyadicDivisor (SDD), but not subtraction from any of its
masks. It uses BOTH long smooth variables when one-sided dispersion
would be at its endpoint. In particular no bound for an arbitrary
cross term is inferred from two unrelated signed estimates.

## 1. Precise packet and conclusion

Use the middle integral of BlueMirrorAssembly at the actual X,
X^.91<=T<=X, L=ceil(log(2X)). Fix 0<delta<=.05,
      4/7 <= theta <= 4/7+delta/50.
On each side take q=x p with p a prime, T^delta<=x<=T^.13,
squarefree x, and attach to the original b_q the mask
              a(x) V_x(x p/T^theta).
Here |a(x)|<=1 is arbitrary and the V_x are arbitrary uniformly
smooth functions supported in [1,2] with all fixed derivatives
bounded uniformly. The decomposition is unique. In particular
p>=T^.441 and q has NO divisor of exponent between .14 and .4,
so this is outside the middle-divisor mechanism even though
q itself is exactly of size T^theta. The two sides can choose
different masks. Then on this shell
 |int W(alpha)e(X alpha) sum_{(q,q')=1} Zq(alpha) Zq'(alpha)
                                                     d alpha| << X L.   (1)
The shell cutoff is included in W and the displayed masks in Zq.
This includes all determinants, all lifts and the original sharp
center. Indeed both q exceed sqrt(X L) and q q'>X L, with power
margins. Summing shells gives O(X L^2).

The claim is stronger than a separate signed result in one respect:
we prove the same simultaneous projection inequality (2) of SDD,
so this packet can be added to either of that note's eligible d
vectors before the Cauchy step, including the mixed signed products,
when the common shell and lcm requirements hold. In particular for
theta as above any q of our packet has only the prime p above
T^.4 and cofactor below T^.13, and cannot belong to the G mask
of SDD with sufficiently small eta. Thus the union is disjoint.

## 2. The vector and the off-axis restrictions

Use the d projection and physical expansion of SDD sections 1-3.
The D=0 bound follows by the one-interval harmonic budget (3) there.
For the physical diagonal expand c_p(n) and use exactly SDD section
2 with P=p, cofactor x: the additive large sieve term T^.26 is
smaller than X/p and the p harmonic sum is bounded. Thus both
axes cost O(X L) with every d included; freezing and interpolation
also obey the same estimates.

It remains to handle the terms l D nonzero in VaughanMirrorSquare
(4). In this section g is the INTERNAL gcd, not the external test
in (1). Open the two sides as
 q=g m i,   q'=g m' j,   (i,j)=1,     i~A, j~B.
Write f=log_T(gm), f'=log_T(gm'), so A and B are comparable up to
fixed factors to T^(theta-f) and T^(theta-f'). Put
 U=C X^(2epsilon) A B/T
for sufficiently small fixed epsilon in terms of delta; only
1<=|lD|<=U occurs up to arbitrary power tails. Nonemptiness gives
 f+f' <= 2theta-1+O(epsilon)+o(1).
In particular g m divides x, g m' divides x'. In the simultaneous
projection d|q,d|q' the prime p cannot divide q', since it exceeds
x' and equality p=p' would contradict (i,j)=1. Thus EXACTLY the
tests d|x,d|x' suffice. As before retain also d|g m m', a necessary
condition before either prime variable is expanded. This costs
only X^o(1) choices per fixed g,m,m'. These steps are needed to
leave the long smooth slots free of congruence conditions.

Here we may replace b_q by mu(q)/phi(q) **on these off-axis terms
only**. Indeed the Perron identity of VaughanMirrorRough section 3
can use Re z=-.45 by ordinary RH: 1/zeta(.55+it) is subpower in
the height and the product of local correction moduli is X^o(1).
The error per coefficient is O(q^-1 X^o(1)(3X/q)^(-.45)).
This relative scale is at most X^(-.192+o(1)), more than enough
even charging U<=X^.146 for all frequency pairs with divisor cost.
The prefactor under this normalization is X/(g A B m m') up to
subpower, as in SharpMirrorCoprimeTwins section 3. The p factor in
the residue simplifies by p/(p-1)=1+O(T^(-.441)); the remaining
factor x/phi(x), signs and cofactor weights have subpower size.

Write y=x/(gm), so i=y p, and analogously on the other side.
Replace the prime indicator on p by Lambda(p)/log p. All higher
powers have relative count O(T^(-.220+o(1))) at each x by the
elementary square-root count of prime powers on its doubled
interval; U still fits. No new coprimalities between p and x
are required after this change: the weights defined by the prime
case are extended as written to these negligible exceptions.
Keep (i,j)=1. Expand Lambda=mu*log by the exact identity (c)
of VaughanMirrorFourSevenths on mu, with its short threshold
T^.01, then use smooth doubled partitions on all the variables.
Each side now has the atom y carrying an arbitrary coefficient,
short Mobius slots of exponent <=.01, and smooth free slots (one
may carry a logarithm). Every representation count is subpower.
A smooth partition on i,j themselves may also be used. In the
off-axis calculation their length scales are bounded below by
T^.42. Hard tests on x or on d remain solely on y.

## 3. Selection with a short but nonvanishing atom

Write b=2theta-1+delta/50, c=2-3theta-delta/50. On the first
side use the sum of log_T lower lengths for exponents, up to
o(1) for fixed doubling factors. Put b0=b-f. Nonempty blocks
have b0>0. Either some subproduct has exponent in [b0,c], up
to o(1), or there is a single smooth free slot whose complementary
product has exponent <=b0+o(1).

To prove this suppose no subproduct works. Every atom is then
below b0 or above c. We have
    2b-c <= .20 delta,    theta-2c <= .18 delta,
    c-b > .135.
If f>=delta/2 there is at most one atom above c since the total
is theta-f+o(1). The sum of any collection of atoms below b0
cannot reach b0, since the first crossing is <=2 b0<c. Thus a
unique large atom exists and the complement is short.
If f<delta/2, y has exponent e between delta/2-o(1) and .13+o(1).
It is below b0; two atoms above c are impossible by the bound
on theta-2c and this positive e. Every other atom below b0 must
in fact be below b0-e, since its pair with y has exponent at most
b0+.13+o(1)<c. Starting with y and adding the other small atoms,
the first crossing would be below 2b0-e+o(1)<c. The same conclusion
follows. The unique atom above c is free since y and all irregular
Mobius atoms are shorter. Treat the second side identically.

## 4. The one-factor and two-free estimates

If either side has the indicated subproduct, apply the four-variable
DI estimate of SDD section 3 with that subproduct as V. If it is
the second side use reciprocity
 e_j(l D inv(i)) = e_i(-l D inv(j)) e(l D/(ij)).
The correction is smooth, of scaled derivatives X^O(epsilon)
at each fixed order, since |lD|<=U. All coupled weights separate
at the same small cost. In particular expand V_x(i g m/T^theta)
in its smooth argument, retaining the x-dependent coefficients on
y, and do likewise for 1/log p on the doubled p interval. Such an
interval may be selected by a smooth partition, not a sharp cutoff.
These operations do not require any smoothness in x. All the bounds
in SDD section 3 apply with its eta equal to delta/50; the relation
V>=T^(b-f) makes U<<V. This gives a fixed power saving.

Otherwise write i=r d1, j=s c1, with d1,c1 the respective long
smooth variables, and r,s their complements. If r=1, sum over
that free slot first by incomplete inverse completion, with arbitrary
subpower coefficients on j. As in VaughanMirrorFourSevenths section 3
the relative cost is X^(O(epsilon)+o(1)) times U/B+U sqrt(B)/A,
which saves a fixed power since B<=O(T^theta), 3theta/2<1.
The case s=1 is identical by reciprocity. Hence assume r,s>=2
and choose doubled intervals with lower bounds >=1. Denote dyadic lengths
by D1,C1,R,S, respectively. Apply the five-variable DI estimate
in the formulation of Drappeau, Theorem 2.1, q=1, pp. 6-7,
https://arxiv.org/pdf/1504.05549 . Its phase is exactly
   e_(s c1)(n inv(r d1)),      n=|l D|,     (r d1,s c1)=1,
using conjugation for the other sign. The coefficients of n,r,s
have size X^o(1) after the separations, since divisor and slot
multiplicities are subpower. In detail, the smooth weights depending
on i/A,j/B at fixed l,D are expanded in the logarithms of i/A,j/B.
This includes the actual Fhat and W factors of VaughanMirrorSquare.
The family V_x in its smooth argument and the factor 1/log p on
the doubled interval are expanded the same way. The latter factor
can be handled on a smooth doubled partition of p, using finitely
many overlap terms on each block, or extended smoothly to all
p>=T^.43. Characters of products then split, and the x-dependent
coefficients always stay on the short side. Discard normalized
Fourier frequencies >X^(C epsilon) with arbitrary power accuracy
using sufficiently many fixed derivatives (the cutoff on |lD|
allows a fixed C). The retained modes have total coefficient cost
X^O(epsilon) with derivatives in the log of c1,d1 of order j
costing at most X^(C j epsilon) after factoring out the coefficients.
Use smooth partitions strictly inside doubled intervals; one can
take shorter-ratio geometric progressions if necessary. No sharp
test survives on c1,d1. Smooth auxiliary cutoffs on n,r,s may be
taken identically one on their coefficient ranges. Since C1,D1
exceed T^.41, the small derivative slack epsilon0 in the theorem
can be taken O(epsilon). All losses can be made arbitrarily small.

The bound is thus X^O(epsilon) X^o(1) sqrt(U R S) K, where an
admissible enlarged bound is
 K^2 << C1 S (R S+U)(C1+R D1)
      + C1^2 D1 S sqrt((R S+U)R) + D1^2 U R S.
The last term even allows S in place of 1/S.
For transparency write a=log_T A, e=log_T B, r0=log_T R,
s0=log_T S, u=log_T U, w=max(r0+s0,u). Then up to o(1)
   .42<=a,e<=.574,    0<=r0,s0,u<=.15,    w<=.30.
The log_T exponents of the three squared terms including U R S are
at most
  e+w+max(a,e)+u+r0+s0,
  2e+a+(w+r0)/2+u,
  2a+2u+2s0.
Each is strictly below 2a+2e. For the first, 2a+e-max(a,e) is either 2a or a+e.
In both cases the gap
is >= .84-.30-.45=.09. The second gap is >=.42-.225-.15=.045,
and the third gap is >=.84-.30-.30=.24. Thus for sufficiently
small epsilon this saves a power relative to A B.

Restoring X/(g A B m m'), summing d at divisor cost and the other
fixed indices harmonically gives a power saving off both axes. This completes the d-vector bound and (1).
The result does not address x below every fixed power at the
critical exponent, nor arbitrary unsmoothed prime endpoints.

## 5. Sharp prime endpoints at theta=4/7

For theta=4/7 the V_x in the statement may instead be arbitrary
complex functions on [1,2] of uniformly bounded supremum and
total variation, extended by zero. In particular the entire sharp
dyadic interval is admissible. This version still handles all
T^delta<=x<=T^.13 simultaneously.

Choose an arbitrarily small fixed kappa>0, small enough in terms
of the fixed .045 saving and the absolute derivative losses in the
five-variable estimate. In sections 2-4 replace the margins
delta/50 in b,c by a positive eta much smaller than both kappa
and delta, say eta<min(kappa,delta)/100. Choose epsilon last,
sufficiently small compared with eta. All the selection inequalities
and the four-variable savings remain strict. For the latter step
use the usual half-integer Perron separation at fixed y on the
list of possible p values: decompose the BV list into prefixes,
whose coefficients and endpoints may depend on y, with bounded
sum of absolute coefficients. The common Fourier twist on p
factors over all the HB slots, leaving the integrated prefix
coefficient bounded uniformly on y. No smoothness of V_x is
needed in that step.

In the two-free case alone write V=V_sm+E, smoothing in log(q/T^theta)
at width T^(-kappa) by a fixed smooth probability bump. The smooth
weight retains its variation bound and has order-j logarithmic
derivative O_j(T^(kappa j)). The smooth-smooth term is covered by
the same five-variable estimate; for precision, one can expand
V_sm in its logarithmic variable up to T^(2 kappa) modes. Their
absolute coefficient norm is O(log T) by bounded variation, with
arbitrary power tails by smoothness. The derivative slack in the
five-variable theorem is now O(kappa+epsilon), absorbed by our
choice of kappa. The fixed smooth partitions on the free variables
themselves are unchanged.

Use the two-term telescoping identity for the difference from
the smooth-smooth product. Suppose the error E is on i=r d1.
At fixed r and fixed underlying short tuple, varying d1~D1 gives
     sum_{d1~D1} |E| << D1 T^(-kappa) + 1.
Indeed the logarithmic sample points are separated by c/D1.
Integrate the variation measure over intervals of radius T^(-kappa)
around them, and use the bounded overlap with this multiplicity.
The same estimate for BV representatives with point discontinuities
follows by using their full variation function. Grouping over short
tuples shows the total error weight on i is O(X^o(1) A T^(-kappa))
since D1>T^.41. Keep the bounded BV factor on j, complete the c1
sum on the second side by Weil after reciprocity, and bound the
other terms absolutely. More explicitly, at fixed i,s,n=|lD|
the inverse phase is e_i(±n inv(s c1)) with the smooth correction
e(±n/(ij)). On (s,i)=1, completion costs
 X^O(epsilon) X^o(1)
       [ C1 (n,i)/i + sqrt(i (n,i)) ].
This also bounds the BV-weighted sum by Abel; coupled smooth
weights have the same small loss. For each fixed i sum the gcd
factors over 1<=n<=U at divisor cost O(U tau(i)), counting
the original l,D pairs at subpower multiplicity. There are
O(S X^o(1)) short tuples on that side. Dividing by A B gives
 X^O(epsilon) X^o(1) T^(-kappa)
        [U/A + U sqrt(A) S/B].
Here U/A << X^(2epsilon) T^(theta-1), and the other term without
the saving is at most X^(2epsilon) T^(3theta/2+b-1+o(1))
= X^(2epsilon) T^(eta+o(1)). Thus the error saves a fixed power.
If the BV error is instead on j, complete d1 directly. This uses
the boundary density on one side and the genuine inverse phase on
the other; a trivial absolute bound on both sides would not work.

Consequently at theta=4/7 we can include the whole sharp family
 [T^(4/7),2T^(4/7)] intersect {q=x p: T^delta<=x<=T^.13, p prime}
with arbitrary x weights and no smoothing assumption on the endpoints.
For clarity, in using SDD on the same dyadic interval, its upper
bound T^theta may be enlarged by a fixed factor 2 throughout:
this changes none of its strict inequalities or harmonic costs.

