# Rough slots at the four-sevenths seam: a short-projection escape

Paper result, ordinary RH. Not a full triangle estimate. We use the
four-variable quantitative estimate of SharpMirrorQuantitative (SQ)
with its own dependencies, and the fixed-margin two-free estimate
of SharpMirrorSinglePrime (SSP). Notation as in BlueHarperJoin:
X^.91<=T<=X, L=log(2X), l=log L. Let
  h=l^(-.55), 4/7<=theta<=4/7+h, R=T^theta, I any interval in [R,2R].
For all sufficiently large X the true signed coprime pairing on this
shell with the FULL I on each side is O(X L), intervals independent.
This is for ONE doubled interval, not for a union of many scales.
In fact we bound the positive vector on exactly the common retained
coordinates S of BlueHarperJoin, after the signed deletions there.

## 1. Reductions to a single prime

Do the signed deletion before splitting. The hypotheses of
BlueHarperPrimeCharge hold uniformly with upper exponent .59.
Write D=d E in S, d<=H=X^o(1) supported at p<=L^C, E supported
at p>X^.1. Set z=100 h, b=2theta-1+h, c=2-3theta-h.
Use the small-prime mass proof of SharpMirrorSmallMass (SMS)
with threshold T^z and marking primes <=T^(1/7-20h) instead
of T^.13. Here and below all margins are for large enough X.
The prefix can overshoot by at most 1/7-20h<c-b; both
2b-c and theta-2c are <=10h<z/2, so the SMS selection proof
is unchanged. The two-free saving has fixed slack and the SQ
loss exp(O(L/l)) is absorbed by T^(h/4), using epsilon=c0 h
with sufficiently small absolute c0 throughout. The physical
diagonal of the complement works since the rough primes exceed
T^.13 and its cofactor is <T^z. This handles large marked mass.

For the complement write q=x B, x<T^z, all primes in B above
T^(1/7-20h). For B with >=2 prime factors, discard in positive
norm the q with a B-prime of exponent within 30h of 1/7 or 2/7.
Indeed for fixed x their harmonic mass is O(h/L): sum this prime
at cost O(h) by Chebyshev on doubled intervals, another at cost
O(1/L) on its required doubled interval, all others at bounded
cost. By the short charge of BlueHarperJoin this costs
O(X L (z+1/L) h l)=O(X L). Otherwise a B-prime lies in [b,c]
in exponent: all exceed b and two above c+30h are impossible.
Use the physical D=0 and l_shift=0 axes of SDD (SharpMirrorDyadicDivisor)
and the rough-cofactor large sieve there. Off both axes, in SSP
notation gm<=T^(2theta-1+O(epsilon)), hence that prime belongs
to i and is the DI factor v. Here choosing the least B-prime is
unambiguous; separate its ordering against remaining primes by
half-integer Perron, keeping the prime ranges on their respective
slots. The excluded narrow bands are individual prime tests, x
and the others carry their own independent coefficients. To be
explicit, open the original inner n as in SMS, decompose fixed
gm into its marked part and its list of large primes, enumerate
the remaining (bounded number of) B-primes in increasing order,
keep squarefreeness within the marked part and coprimality to
gm n on each variable. Assign D-primes by first occurrence as
in SMS after requiring D|g m m'. All interval restrictions separate
as in SMS. The SQ estimate applies with slack h.

Only q=x p with a single prime p remains. E>1 forces E=p.
For fixed p,d the reduced rational frequencies of all these q
are distinct with separation >=1/(4R T^z), since p is shared.
This exceeds X^-1 by a power. By the physical taper's rapid
Fourier tail the doubled m shell has diagonal cost
  << X sum_{x:d|x} q |b_q|^2 + negligible,
since O(q T/X) centers per q intersect it, and each has kernel
squared integral <<X in alpha before multiplying by X/T.
Here q T/X is large by a power. Summing p,d costs O(X L) by
SDD (3). We now need only E=1 and d|x. The x=1 part alone
is covered by BlueHarperJoin's Gram argument (cost O(X)).
Replace b_q by mu(q)/phi(q) by the RH estimate of SSP section
2 and VaughanHarperWindows (VHW), with power saving in norm.
Expanding c_p=p 1_{p|n}-1, the -1 part has Gram cost at most
  O(L^-2) sum_{x<T^z} tau0(x)/phi(x) << 1
by the harmonic doubled prime bound. Here tau0 counts divisors
supported at p<=L^C. The factor p/(p-1) on the other part may
be replaced by one with power saving, for instance by (2) below.
Up to a global sign the field thus has coefficients
 C_d(n)=sum_{1<x<T^z,d|x} mu(x)c_x(n)/phi(x)
                sum_{t|n,(x,t)=1,xt in I} a(x,t),                  (1)
initially a(x,t)=1_{t prime}. Only squarefree x are used.

## 2. A robust error norm, including both physical axes

For weights of size exp(O(L/l)), put
  J=sum_{d<=H allowed} sum_v phi(v)|B_{d,v}|^2,
 B_{d,v}=sum_{xr=v,d|x} mu(x)/phi(x)
           sum_{t:r|t,(t,x)=1,xt in I} a(x,t)/t.
Indeed t 1_{t|n}=sum_{r|t} c_r(n) and (x,t)=1. This identity
works for nonsquarefree t as well. Thus J controls the shell
energy by O(X L J)+O(X^.9), by VHW with the general Ramanujan
polynomials sum_{w|v} mu(v/w) w^(1-s), not just squarefree v.
They have zero at 1 since x>1. Their Gram inversion is unchanged.
The coefficients at w in the Dirichlet polynomial are X^o(1)
since B_{d,v}<<X^o(1)/v by the doubled t interval.

If t has only primes >T^u and z<u, x is uniquely determined by v,
and Cauchy on multiples of r (sum 1/t <<1/r) gives
 J << sum_x tau0(x)/phi(x) sum_{xt in I} tau(t)|a(x,t)|^2/t.       (2)
For unrestricted t, put u=1/log l, and group primes <=T^u into
bands j>=0 between T^(u/2^(j+1)) and T^(u/2^j), lower excluded.
Set w(p)=(j+1)^(-2) there, w(p)=0 above; set
 M(x)=prod_{p|x}(1+w(p)), N(t)=prod_{p|t,w(p)>0}(1+1/w(p)).
Then (2) holds with added factors M(x)N(t) in its summand.
Indeed at fixed v distribute each band prime independently to
x or r with probabilities 1/(1+w) and w/(1+w), using its entire
power. Cauchy with these probabilities gives exactly the indicated
loss or less since (x,r)=1. The old harmonic bound
 sum_x tau0(x) M(x)/phi(x) << (1+z L) l
still holds: expand M by squarefree divisors, use submultiplicativity
of tau0 and sum prod(2w(p))/phi(divisor) by the uniformly bounded
harmonic mass of each band and sum_j (j+1)^(-2).

If J<<1, both axes of the physical expansion cost O(X L) as well.
For D_frequency=0 this follows from VaughanMirrorSquare (5)
by sigma_1(v)/phi(v)<<l^2 (or two Mertens products), and likewise
for its intersection with shift zero. For the full shift-zero
diagonal here are details avoiding any divisor multiplicity on n.
On n~Y<=3X isolate log n with disjoint translates of a fixed
smooth bump f(Y(y-log n)) supported in radius .01/Y. Apply this
to C_d(n)/sqrt(n), summing over all n>=1. For Y>=2 and y in
the enlarged log interval this gives by disjointness a squared
integral >=c Y^-2 sum_{n~Y}|C_d(n)|^2. Fourier inversion or
Mellin inversion from Re s=2 moves to Re s=1/2 with no pole,
so global Plancherel at that line bounds the last sum by
 << int_R |zeta(1/2+it) Cpoly_d(1/2+it)|^2 (1+|t|/Y)^(-10) dt.
Indeed the Mellin test is f(Y(y-log n)); after shifting the
integral its multiplier is Y^-1 fhat(t/Y) up to conventions.
For |t|<=X^.8 use RH Lindelof and the elementary Dirichlet
mean value theorem on length <=2R to pay X^(.8+o(1)) even
summed over d<=H. Above X^.8 use VaughanHarperGram on each
doubled band to pay O(Y L J) after summation. Sum Y geometrically
(the n=1 term is trivial). This proves the asserted axis control.
In particular a good field obtained by subtracting J<<1 errors
from the original field inherits both axis bounds: use triangle
in the physical diagonal and the positive sigma_1 majorant on the
other axis. For the original field these follow from SSP section 2
(the same rough large sieve works with x<T^z), or directly by
(2) without the L on the sigma axis and the bounded number of
large prime divisors on the physical one.
## 3. Rough HB splitting and the exceptional boxes

Use u=1/log l as above; z=o(u). Replace a by
  1_{Pmin(t)>T^u} Lambda(t)/log t.
Prime powers differ negligibly in (2) by their square-root
count on each doubled interval of length >=T^.54.
Expand Lambda=mu*log using the exact short Mobius identity
of VaughanMirrorFourSevenths (c), at threshold T^.01. Impose
roughness on EVERY slot, which is exactly roughness of their
product. In total there are at most 125 slots. Use bounded
overlap smooth doubled partitions on the free slots, with
units separate and the short slots at most T^.01. Any log
factor divided by log t is bounded. All classifications below
are at the level of these slot boxes, independent of d and gcd.

Keep boxes possessing a subset of exponent in [b,c], or a
single free slot with complementary product of exponent <=b
(with o(1/log^(.5) T) tolerances for doubling). All other boxes
have a slot within 20h of 1/7 or 2/7. Indeed otherwise all slots
are below 1/7-20h or above 2/7+20h; the small slots cannot
first cross b because the resulting sum would be <=b+1/7-20h<c.
Two large slots exceed the total, and the unique large slot is
free. Any exceptional box therefore gives t with a divisor r
near one of these exponents, with t/r>=T^.23. This conclusion
uses the actual HB factors, not a forbidden restriction on
factorizations after replacing a prime by a log convolution.

The total deleted coefficient is bounded by O(tau_125(t)) by
bounded overlap. On rough t its contribution to the inner sum
in (2) is <<h l^o(1)/L, uniformly in x. To see this, dominate
all multiplicities by tau(t)^B with a fixed B, split t=r v
as above, and use submultiplicativity. The unrestricted rough
harmonic sum weighted by tau^B up to 3X is u^(-O_B(1)) by
the Euler product. On a doubled interval of lower endpoint
>=T^.12 it is <<u^(-O_B(1))/L: choose one prime factor above
T^u and sum it last using Chebyshev. Thus r costs
O(h u^(-O_B(1))) and v costs O(u^(-O_B(1))/L). Since
 (1+z L) l h l^o(1)/L=o(1)
the exceptional sum is harmless. Crucially this is one Gram
bound on the combined discarded boxes, not their norms added
after the dyadic partition.

## 4. Opening a rough long slot without losing the density

Only on boxes of the second kind not already assigned a subset,
the single long free slot a has exponent >=theta-z-b-o(1)>.41.
Replace its rough indicator by the product over bands j of
  sum_{e|a, e squarefree in band j, omega(e)<=k_j} mu(e),
where k_j is even, rounded up from
  C1 ( log l/loglog l + (j+1)^6 ).
Here loglog l means log(log l), and C1 is a sufficiently large
fixed constant. The combined divisor e of this product has
log_T e <= sum_j k_j u/2^j = o(1). Indeed u=1/log l. Empty
bands are ignored. The number of nonempty bands is O(l).
The slot still carries the exact condition (a,x)=1.

To check the error in the weighted (2), the partial binomial
sum is 1 for no band prime, zero for 1 through k_j distinct
ones and at most 2^omega_j otherwise. The error thus requires
some occupied band, and every occupied band in t must have
>k_j primes, since all the other slots are rough. The combined
error coefficient is bounded by O(tau(t)^130) times this test.
For any fixed B, writing bad for this support, we have
 sum_{xt in I, bad} tau(t)^B N(t)/t << l^(-10)/L.                  (3)
Here is the uniform doubled-interval proof. At a band prime
the total weighted harmonic mass of its positive powers is
<=C_B (j+1)^2/p. Summing these over the band costs <=C'_B(j+1)^2.
If one prime power is stripped off t, allow at least k_j in
place of >k_j for occupied bands; there is still a nonempty
band. Thus the remaining reciprocal mass with this relaxed test
is at most u^(-O_B(1)) times
 prod_j (1+sum_{r>=k_j} (C'_B (j+1)^2)^r/r!) - 1
where the subtraction is inside the multiplier u^(-O_B(1)).
This is <<l^-30 for sufficiently large C1: uniformly in j the
factorial tail is <=l^-40 exp(-j), since for j+1<=
(log l/loglog l)^(1/6) the log of k_j/(e C'_B (j+1)^2)
is >=.5 loglog l eventually, and for larger j the sixth
power gives at least this much as well. Now weight by log t
and extract p^a exactly dividing t with weight a log p.
For fixed remainder the sum of these weights times
(a+1)^B N(p^a)/p^a on the required doubled interval is O_B(l^2):
for a=1 use Chebyshev and j=O(l), for a>=2 absolute convergence.
Divide by log t >> L, proving (3). This costs neither a fixed
power of L nor a worst-case count of all small divisors.
Consequently (2) pays the full de-sieving error.

## 5. The surviving off-axis pieces

By section 2 only nonzero shift and nonzero frequency remain for
the combined retained field. Expand c_x by its divisor r|x,
put m=x/r, so the physical divisor is r t=g i and q=x t=g m i.
The divisor coefficient is mu(x) mu(m) r/phi(x) times the slot
coefficient, with size <=exp(O(L/l))/m. Use primes on the other
side identically (primed notation). The internal gcd g is
specified by g|r t, g|r' t' and (i,j)=1. Thus the prefactor
and cutoff are exactly those of SSP:
 X/(g A B m m'),   U<<X^(2epsilon) A B/T,
 A~R/(g m), B~R/(g m'),  1<=|shift frequency|<=U.
Here A,B denote dyadic lengths, not the earlier rough cofactor.
The projection d divides both x,x'; it necessarily divides
g m m', hence its choices are at SQ divisor cost. Keep d|x on
the short variable r. We detail how the slot manipulations fit
the hypotheses of the two DI estimates.

Assign g among r and all t slots by successive gcd with the
unallocated part. For factors a_j in order, g_j=gcd(a_j,G_j)
where G_1=g, G_(j+1)=G_j/g_j, and end with remaining part 1.
For fixed such allocation, write a_j=g_j a'_j and impose
(a'_j,G_(j+1))=1, a one-variable test. There are at most
tau(g)^126 allocations. The product of reduced factors is i.
If a subset was selected, all slots are still rough, hence
(x,t)=1 automatic. Divide the subset by its allocated g-part:
its new exponent is between b-f and c, up to doubling errors,
f=log_T(gm). All x tests are on r. Separate xt in I by Perron
and smooth weights as in SSP. Thus if either side has a selected
subset, SQ applies. For the opposite long side one may combine
ALL surviving tuples into a single arbitrary coefficient on j:
even the expanded Brun divisor sums have multiplicities bounded
by a fixed power of tau. Its x tests and endpoints are internal
to that coefficient, not shared with i.

If both sides require long slots, assign the long one LAST.
Then the remaining g-part merely divides it. At fixed Brun
divisor e (itself assembled over disjoint bands), combine it
with this g-part by lcm. Enforce coprimality to x by inversion
over l0|x, combined in the same lcm. Equivalently, group by
l0 first and put l0|m r on the short side. The divisor e and
l0 now become part of the short tuple, not fixed parameters
summed outside the DI bound: after dividing out the allocated
g-part, the new multiplier is
  w=lcm(e,l0,g_last)/g_last <=T^o(1).
For a fixed w there are only exp(O(L/l)) choices since both
e,l0 divide w g_last. Bin w dyadically. The long free variable
is unrestricted after extracting the lcm; its smooth cutoff
depends on w only by a bounded dyadic rescaling, separable by
smooth Fourier expansion. All the resulting short coefficients
have SQ divisor size, the remaining long lengths exceed T^.26,
and the two complementary lengths have exponents <=b+z+o(1)<.15.
Indeed each is bounded by the original short product times
r w. If a complementary length is one the inverse completion
of SSP applies; otherwise use SSP section 4, whose fixed .045
or greater exponent gaps use only .42<=log_T A,log_T B<=.574
and the .15 bounds, with arbitrarily small fixed slack. The
long length .26 in place of .41 suffices to absorb derivative
losses since it is a fixed positive exponent. For sharp I use
SSP section 5: choose fixed kappa first. The exceptional cost
after inverse completion on the other side is
 T^(-kappa+3theta/2+.15-1+o(1))
with .15 here replaceable by b+z+o(1)=1/7+o(1), hence a saving.
The endpoint sample spacing is still inverse long length.
All other SQ transfer losses (interpolation, smooth separation,
divisor powers and dyadic counts) fit since h l tends to infinity.
This completes the retained-vector argument. Together with
BlueHarperJoin's signed deletions and Cauchy on the same S it
gives the claimed shell estimate. No Lean verification is asserted.

