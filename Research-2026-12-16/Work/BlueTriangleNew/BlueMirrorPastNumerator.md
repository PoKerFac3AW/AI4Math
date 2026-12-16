# A power beyond the full numerator: average c before forming the a norm

Paper theorem under ordinary RH, for the actual middle integral
in BlueMirrorAssembly. Set q=gu<q'=gv, (u,v)=1, D=guv>X,
q'>sqrt(XL), 1<=a<u. The first q can be on either side of
sqrt(XL). Set g~G,u~U,v~V,a~Y as in the preceding notes.
Fix 0<delta<.01. There exist rho,eta>0, depending only on delta,
such that all complete dyadic boxes satisfying
  Y>=X^delta,   G>=Y X^delta,   U>=Y^3 X^delta,
                     G U^3 <= X Y X^rho                          (1)
together cost O_delta(X^(1-eta)). The hard second-denominator
edges, including arbitrary complete v bins, are retained here.
This crosses GU^3=XY when the other conditions have slack.
For instance take exponents Y=.06, G=.19, U=.29+rho/6,
V=.60; this has GU^3=X^(1.06+rho/2) and q is mixed.
This is a sector theorem, not a proof at arbitrary G or Y.

## 1. Common reductions

Use SharpMirrorMovingDivisor and SharpMirrorTwoPhases with
P=GUV/X, J=X/(GV), and the notation of BlueMirrorRepeat:
g=s c, v=f d w, u=d h z, ell=h y, Z=U/(d h), C=G/s.
Write f~F, s~S, B=V/(F d), B1=C0 s F J/h with C0 absolute,
Delta=Y F d/P. Thus w has scale B, y<=B1, and
 B Delta=XY/(GU)>=U^2 X^(-rho),  X/(GU)>>U X^delta
for rho sufficiently small. In particular v>u and q'>Q
are automatic on D>X: for mixed q use gv>X/u>=G Q/L,
and for large q use v>u. The two global cuts of MirrorAllLater
are automatic on the support since G,Y are powers and a<u.
All reciprocal phases below have size bounded above by X^O(1)
and below by a fixed positive power.

Put kappa=delta/100 and initially take 0<rho<kappa/10.
For P<=4 the bounded-product proof of SharpMirrorMovingDivisor
section 4 applies directly: |k|<<L^3, the v progression has
O(V/U) points, the g phase has scale XY/(GU) and G>=X^delta.
This handles all edges of D>X there. For P>4 no joint D edge
remains. For S F>=P X^kappa the absolute divisor argument in
SharpMirrorTwoPhases section 1 costs O(X^(1-kappa+o(1))).
Indeed k=f j with j nonzero, a v/f-j=s u r>0; at fixed
a,v/f,j the pair s,u has subpower multiplicity. This uses
the original kernels before restoring the second one.
Henceforth S F<P X^kappa.

The additive sieve after restoration has the two phases
           e(X a/(s c d h z)),     e(-a y w/(s z)).
For fixed s and f block the two normalized costs in the notation
of SharpMirrorMovingDivisor (4), after charging F choices of f
and averaging c~C, are, apart from X^o(1),
      1/(sqrt(s) d h),    U sqrt(F/V)/(d^(3/2) h^2).             (2)
The first term is the length part of the sample sieve and the
second term the spacing part. We retain the derivative gain in c
for the first term when s is small. The new point is to save a
power over the spacing estimate of BlueMirrorTwisted even when
Y F d/P is large.

## 2. Cases already controlled by the ungrouped sample bound

If s>=Y X^(3 kappa), the second term of (2) saves a power since
 U^2 F/V <=Y X^(rho+kappa)/S.
The first term saves as well. Otherwise C>>X^(delta-3 kappa).
If d h>=Y X^(3 kappa), summing the second term over those d,h
also saves a power, since
 sum_{d h>=M} d^(-3/2) h^(-2) << M^(-1/2).
If Delta<=X^(-kappa), use instead
 U^2 F/V<= X^rho Delta/d.
For these last two ranges, both bounds on the second term
remain valid while obtaining cancellation for the first:
expand (c,dw)=1 by e|c,w since (c,d)=1. For e<=X^(2 kappa)
the c/e squarefree reciprocal sum saves a power on its full
length, and on every interval, by BlueMirrorRepeat section 2.
This uses C/e>>X^(delta-5 kappa), independent of rho, and
the first phase size; the w sample bound with e|w is no worse
than the original one, by SharpMirrorSmallNumerator (3).
For e>X^(2 kappa) apply the moving-divisor proof in
SharpMirrorMovingDivisor section 3 (move e and its supported
factor into the sample). It saves E^(-1/2) over BOTH terms
of (2) at e~E. That proof only uses B Delta>>1, squarefree
coprimality and the unchanged support/variation estimates here.
This finishes those ranges. No conclusion about the spacing part
in the remaining range is drawn from (2) alone.

We may now suppose
 s<Y X^(3 kappa),   d h<Y X^(3 kappa),    Delta>X^(-kappa).
In particular Z>>Y^2 X^(delta-3 kappa).
We still expand (c,dw)=1 by e|c,w. At fixed e the w-sample
norm relative to the unconditioned estimate is at most
 min(1, 1/sqrt(e min(1,Delta)))
by SharpMirrorSmallNumerator (3) and the local sampling proof
there. This applies to DISTINCT frequencies as well, without a
multiplicity factor. For e>X^(2 kappa) it saves X^(-kappa/2)
in the norm. The c choices are O(C/e), hence summing over e
is harmonic. For the length term use the original multiplicity
bound in (2); for the spacing term, at each fixed c, use
BlueMirrorTwisted (3) to replace multiplicity as in (5) there.
Its summed cost before this saving is
 X^o(1) sqrt(P/Y) U/sqrt(V) <= X^(rho/2+o(1)).
The principal estimate in that note only requires X/(GU)>>1,
which holds by section 1. This treats large e in the new range.

## 3. Simultaneous removal of the physical weight

Fix e<=X^(2 kappa) and put c=e n, n~N0=C/e. We may separate
the w and y and n intervals in the taper, losing at most powers
of L. For precision, extend chi(m)exp(-m/X) from its integer
samples by integrating its original transform K against e(m beta)
on |beta|<=C1 L^3/X. The discarded error at every integer is
O(X^(-A)) for arbitrary fixed A by the ramp estimate of
BlueMirrorAssembly, enlarging C1 once. The continuous extension
has derivatives of orders j<=3 bounded by
 O(L^O(1) X^(-j)) by direct integration. On the enlarged box
c d w h y=O(X), 1<=y<=B1. Hence the smooth product of this
extension with e(-t c d w h y/X) for |t|<<L^3 has polylog
mixed variation in n,w,y, by the chain rule; equivalently use
the normalized coordinates n/N0,w/B,y/B1. Three Abel summations
leave independent interval cutoffs. All integer variables and
counts are polynomial, so the initial uniform error is harmless.

The second log_+ weight couples n and w, but equals an integral
of two separate interval indicators:
 log_+(3X/(s c f d w m2))
   = integral 1_{s c<=exp r} 1_{f d w m2<=3X exp(-r)} dr
over 0<=r<=log(3X). The first log_+, q cutoff and W weight stay
with n,z,a. They are bounded with polylog variation in n at
fixed a,z and in a at fixed n,z after removal of the common
size factor (the pertinent ratio is Y W(alpha)/(gu)).
All remaining tests on n are fixed gcd exclusions at each a,z
and squarefreeness. Indeed mu(c)^2=mu(n)^2 for squarefree e,
(n,e)=1; common exclusions also include s,u,f,m1,m2,a.
There is no residual w dependence in these tests. No new
arithmetic condition on y appears except (y,z)=1.

## 4. The averaged coefficient norm

In each distinct frequency class of BlueMirrorTwisted, FIRST
sum n into the a coefficient. Up to harmless bounded factors
depending only on z this coefficient is
 A_z(a) = sum_{n~N0} mu(n)^2 1_gcd V(n,z,a) e(Xa/(s e n d h z)),
where 1_gcd denotes the actual coprimality exclusions, including
(a,s e n d h z)=1, and V includes the just-described smooth
weights and intervals. Uniformly
           |A_z(a)| << N0 X^(-lambda)                            (3)
for some lambda>0 depending only on delta, by the reciprocal
estimate and Abel in n. Here N0>>X^(delta-5 kappa) and the
phase scale is at least U^2 X^(-rho), so one can take the same
lambda for every rho<kappa/10.

Proceed as in BlueMirrorTwisted section 2: split b=(y,s),
write y=b y0 with y0 a unit modulo R=(s/b)z and length <=B1/b.
A residue class a y mod s z is represented by a y0 mod R.
For every z the fourth moment over ALL characters modulo R,
normalized by phi(R), of sum_a A_z(a) chi(a) is bounded by
 X^o(1) Y^2 N0^4 X^(-4 lambda).
Indeed Y^2<<Z and R>=z: products in the orthogonality congruence
have at most a fixed number of integer values per residue and a
subpower number of divisors. For the nonprincipal characters
the analogous normalized fourth moment of the y0 interval sum
is O(X^o(1) (B1/b)^2): use the untwisted primitive estimate (2)
in BlueMirrorTwisted and lift by divisors, summing conductors.
Cauchy therefore pays the nonprincipal part of the squared
coefficient norm by
             X^o(1) Z Y B1 N0^2 X^(-2 lambda).                  (4)

For the principal character retain n averaging before squaring.
Put S_z=sum_a A_z(a) over the admissible a. We prove
 max_z |S_z| << X^o(1) (N0+Y),
 sum_{z~Z} |S_z| << X^o(1) (N0 Z+Y).                            (5)
At fixed n,z, expand the a gcd test. With l|s e d h n z
the geometric sum over multiples of l costs, by Abel, at most
 X^o(1) min(Y/l, 1/|| X l/(s e d h n z) ||)
and only l<=2Y occurs. For the first bound write
l=l0 l1 with l0|s e d h z and l1|n. Put n=l1 m. At threshold
H>=1, the points with ||X l0/(s e d h z m)||<=1/H have count
 << X^o(1) (1+N0/(l1 H)):
the integer product m j is within O(N0/(l1 H)) of
X l0/(s e d h z), and is positive since X/(GU)>>1.
Sum the dyadic thresholds H<=O(Y/(l0 l1)), treating bounded
thresholds trivially. Then sum l1 harmonically and l0 by the
divisor bound. This proves the first assertion. For the second,
replace n by the single index n z of size N0 Z with subpower
multiplicity and l0|s e d h, and repeat. Any n,z exclusions
were dropped only after taking the geometric upper bound.

Since Z>>Y^2, (5) gives
 sum_z |S_z|^2 << X^o(1) Z Y N0^2 (1/Y+1/N0).
Multiplying by (B1/b)^2/phi(R) and summing b|s as in
BlueMirrorTwisted proves, together with (4), the bound
 X^o(1) Z Y B1 N0^2 (1+ f d/P) X^(-2 lambda1)                  (6)
for the full squared coefficient norm, where
lambda1=min(lambda,delta/4). This is a true power gain even
over the improved repeated-frequency norm, not just over the
multiplicity bound. It uses both the actual mirror phase and
the fact that the a and y variables enter as a product.

## 5. Finish

For the spacing term apply (6) and the full-circle distinct
sample bound, using that e|w only improves it. After restoring
N0/C=1/e, BlueMirrorTwisted (5) and its convergent or harmonic
summations give
             X^o(1) X^(-lambda1) sqrt(G U^3/(XY)).
The length term uses (3) itself, the old count of the a,y
multiplicities and the local RH sample estimate as in (2),
giving X^(-lambda+o(1)) after harmonic summations.
These may be used simultaneously on the same coefficient
norm by taking the smaller of the valid bounds before multiplying
by the sample norm. The intervals in section 3 may all be
retained. Summing 1/e, then C=G/s over s, costs only logs and
the required overall G. Finally choose rho less than both
kappa/10 and lambda1. All terms save fixed powers as asserted.
The new estimate relies on ordinary RH through local sampling;
it does not follow for unconstrained frequency coefficients.
