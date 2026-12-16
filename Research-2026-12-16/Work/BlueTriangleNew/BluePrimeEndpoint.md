# Exact stability threshold for prime-supported perturbations

Paper result under ordinary RH, refining BlueEulerStability and
BluePrimeWavelets. Unlike the unrestricted coefficient class, a
prime-supported perturbation has a different sharp logarithmic
endpoint because its smallest windows can be controlled arithmetically.

Fix 0<delta<1/2, sigma=1/2-delta, 0<=r<=1 and put b=4-2r.
Assume a(n)=0 off primes and |a(p)| << (log p)^r. Keep the
holomorphy and polynomial strip growth of F(s)=sum a(n)n^-s
from BlueEulerStability. Put f=Lambda-1. Then the condition

 int_{T<=|t|<=2T} |F(sigma+it)|^2 dt
                 << T^(1+2 delta) log^(2+2 b delta)(2T)           (1)

implies |S_{f+a}(X)-S_f(X)| << X log^2(2X) uniformly.
Conversely, multiplying the bound (1) by ANY nondecreasing
function psi(T) tending to infinity allows the normalized
difference to be unbounded, even with a(p)=o((log p)^r) and
a positive Euler model as in BluePrimeWavelets, properties 1
and polynomial growth in property 2. This is a sharp result
for the stated class, NOT a proof about the absolute size of
the original S_f. At r=1 the exponent is 2+4 delta and at
r=0 it is 2+8 delta.

## 1. Positive direction

Write L=log(2X). Repeat BlueEulerStability sections 1-3, replacing
each log square attached to a by log^(2+2 b delta); all geometric
summations there apply unchanged. On shells with window length
h>=L^b the two separate squared costs in its measure dmu are
   X h^(-2 delta) L^(2+2 b delta),      X L^2.
Thus their mixed cost and the first square sum to O(X L^2)
on those shells, by geometric summation.

For h<L^b, integers near the origin n<=sqrt X cost negligibly
in windows of polylogarithmic length by direct counting; elsewhere
|a(n)| << L^(r-1) Lambda(n). The averaged shifted-prime upper sieve
used in BlueMirrorAssembly section 1 gives
 sum_i (sum_{0<=j<h} Lambda(i-j))^2 << X h (L+h)
on the needed indices up to 3X, with Lambda zero on nonpositives.
Indeed the diagonal uses sum Lambda^2 << XL and the positive double
sum at shifts 1,...,h has total O(Xh) before the window multiplicity.
This application only needs h<=L^4; the same proof applies as in
SharpMirrorSignedFold section 4. Therefore the a squared cost on
a shell is at most C X L^(2r-2)(L+h), using its bounded taper.
Its sum is O(X L^2) by b=4-2r. For the mixed term use X L^2
on the f side: the sum of the costs is
  << X L^r [sqrt L log(2L)+L^(b/2)] << X L^2.
This proves the asserted stability.

## 2. Prime packets in genuinely short cells

Use BluePrimeWavelets sections 1-2 with the following changes.
Let L=log X within each selected block, and put
   Y=min(L, psi(sqrt X)^(1/(2 delta))).
Choose all doubled integer h in
             L^b sqrt Y <= h <= L^b Y.
There are asymptotically log Y/(2 log 2) such scales. Remove the
factor 1/log L from the packet amplitudes, so the signed local
weights are L log p/sqrt h times the same corrected polynomials.
The sum of their sup norms across h is O(L^r Y^(-1/4)).

For the prime measure log p/h in each cell require only a sufficiently
small FIXED discrepancy eta>0. The same affine moment corrections
have coefficients O(eta), and 1/70+O(eta) remains bounded below.
Choose a grid of O_eta(1) fixed prefix fractions with mesh <=eta/10.
For sliding cells with arbitrary integer start, each prefix failure
of size eta h/4 occurs at O_eta(X L^2/h) starts by the same RH
window bound, also after reflection and removal of prime powers
as in BluePrimeWavelets. This is o(X), since h/L^2 tends to
infinity. Average now over the h possible starting residues for
the disjoint grid separately at each scale. There exists a grid
with o(X/h) failed cells; discard them. A fixed test on all grid
prefixes implies the required discrepancy by monotonicity and
rounding. There is no loss from selecting sparse window endpoints.

The exact vanishing of moments of degree 0,1 on each half cell
and the reflected inclusion are unchanged. Thus the independent
packet signs give expected quadratic term >> X L^2 log Y.
Use the same five choices of block scalars after obtaining a
good realization (see below). We obtain simultaneously
 |S_{f+a}(X)|, |S_{f+a}(X)-S_f(X)| >> X L^2 log Y
on the selected sequence. Only these two bounds, not the stronger
pointwise short-interval statement (1) of BluePrimeWavelets,
are needed in the converse.

## 3. Verification of the precise mean square

Use the same Z=zeta exp D and F=-D' as in BluePrimeWavelets.
The earlier cancellation estimates still hold, since h<=L^5
and the per-cell absolute mass is O(L sqrt h). In particular
the continuation and polynomial growth on 0<=Re s<=2 follow
by (3) of that note. For one block and scale write P=X/h.
On T<P the separated-frequency Taylor estimate of that note
gives the squared norm
           << L^2 X^(2 delta) P (T/P)^4.                         (2)
The power L^2 here is the actual square of its displayed
L2 bound before rounding up to L^3 in (4) of that note.

For T>=P replace the crude Dirichlet polynomial bound by
           << T X^(2 delta) L^2 (L/h+P/T).                       (3)
Indeed majorize the height interval by a nonnegative Schwartz
weight at scale T with compactly supported transform (square
the absolute value of the Fourier transform of a suitably
narrow smooth bump). On expansion only pairs at distance O(X/T)
remain. The coefficients are bounded by C L Lambda(n)/sqrt h
before n^-sigma; the sum of products of the two Lambda factors
is O(X(L+X/T)) by the same shifted sieve since X/T<=h<=L^5.
If X/T<1 the diagonal and a bounded number of shifts suffice.
This proves (3) after including T X^(-2 sigma).

For fixed X and T use Minkowski. After factoring sqrt(T) X^delta L
from the norm, (2) contributes a geometric sum of (T/P)^(3/2)
and (3) contributes sums of sqrt(L/h) and sqrt(P/T), all O(1).
When X>T L^b Y there is the additional factor (T L^b Y/X)^(3/2).
For blocks X<=T sum geometrically in X^delta. Between T and T^2
there is at most one selected X for large T; since
Y<=psi(T)^(1/(2 delta)) and L<=2 log T there, the normalized
extra factor is bounded using
  (X/T)^delta min(1,(T L^b Y/X)^(3/2)) <= (L^b Y)^delta.
For X>T^2 the rapid additional decay makes the sum negligible
relative to sqrt(T) T^delta. This proves (1) with the allowed psi.

Finally for D on sigma'>=1/2 the unsigned contribution per
packet is O(sqrt(h/X)). Its sum of squared bounds is O(log L)
per block. The same simultaneous random-sign mesh as in
BluePrimeWavelets section 4 gives
 |D_X(sigma'+it)| << sqrt(log L (L+log(3+|t|)))
for 1/2<=sigma'<=2 with failure probability O(X^-10).
This is compatible with the quadratic lower bound and gives
D=o(log(3+|t|)) by the geometric spacing of log X and (3)
of that note for X>(3+|t|)^6. This verifies the claimed
right-side growth of both quotient and reciprocal, completing
the sharpness proof.

