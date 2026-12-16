# Sharp moving strips, including the actual selector boundary

Paper theorem assuming ordinary RH. This strengthens the moving
a-window result of ActualMovingStrip (AMS), not the a-b strip
there. No extra assumption on Dirichlet L-functions. X is a large
integer, L=log(2X), f=Lambda-1 on positive integers, and n is in
[X/2,X]. Define
  S_I(n) = sum_{a,b>=1, a+b<=n, a in I} f(a) f(b).
The n boundary and both interval boundaries can be sharp and
inclusive, with either open/closed convention.

1. For the full integer interval with normalized measure,
  RMS_n max_{I subset [eps X,n-eps X], length(I)<=X/L}
                      |S_I(n)| <<_eps X L^2.                        (1)
The maximum is over intervals. For any fixed 0<lambda<1,
the larger window
              I_n=[lambda n+c1,lambda n+c2],
with c1,c2 real independent of n, c1<=c2,
c2-c1<=X/sqrt L, I_n subset [eps X,n-eps X], satisfies
                    RMS_n S_{I_n}(n) <<_eps,lambda X L^2.           (2)
Here and below assume the interior condition throughout the full
integer interval; if lambda is very small, eps may be taken smaller.

2. Equation (2) ALSO holds with n=floor(XU/u), u integer in
(U,2U], U>=exp(C L^(2/3)(log L)^(1/3)), C large enough.
Section 5 extends even (1) to the sparse sample.
We retain the original signed product and the complete b range.
No conclusion on the sum of all complementary strips or a
prescribed center is implied.

## 1. Window estimates at all scales

Continue AMS with D=X/Y now anywhere from sqrt L through X, so
Y>=1. We consider smooth windows of width Y centered at iY,
each in a fixed interior range, with support at most C0 Y on
either side and uniformly bounded derivatives after rescaling.
A bounded number per i is allowed. For their transforms Q_i
as in AMS and 0<=X|alpha|<=T, 1<=T<=X, we have
       sum_i |Q_i(alpha)|^2 << X L^2 (1+T/D).                       (3)
Proof. First let T<=D. The modulated windows w have differences
O(1/Y), so for A(m)=sum_{k<=m} f(k), Abel summation gives
   Q_i=sum_m (w(m)-w(m+1))(A(m)-A(r))
for any r in the enlarged support interval; here the modulation
and exponential are both in w. Cauchy then averaging over r gives
 |Q_i|^2 << Y^(-2) sum_{m,r in enlarged interval}|A(m)-A(r)|^2.
Sum over i, use bounded overlap and then the RH window bound
from AMS (3)'s proof at each length 1<=h<=C Y:
 Y^(-2) sum_{h<=C Y} X h L^2 << X L^2.
For T>D subdivide into O(1+T/D) smooth pieces per window of
width X/T by a smooth partition with bounded total overlap.
Cauchy within each original window and the preceding proof on
the finer grid prove (3). The argument applies at alpha=0
without the exponential as well.

On T<=X|alpha|<2T, T>=D, one also has
     sum_i int_shell |Q_i|^2 << T L^2                                (4)
by the proof of AMS (3), since its actual condition h<=Y holds
already. For T>=D^2 we retain the individual AMS (2)
             |Q_i(alpha)| << sqrt(X T) L/D.                         (5)
Only (5) uses a pointwise zero estimate. Individual constants
in (3)-(5) require finitely many uniform derivative bounds, so
the Fourier series device of AMS section 3 is available.

## 2. One moving smooth piece, averaged over ordinary integers

Let a window of width Y about a point c(n) inside the stated
interior be arbitrary from one integer n to the next, with
uniform smoothness after rescaling. Use AMS section 4's i,j
nearest to c(n)/Y,(n-c(n))/Y and the same completed b step,
leaving an active pair of windows. For fixed (i,j) there are
O(Y) possible n because |n-(i+j)Y|<=Y. The Fourier expansion
of AMS section 3 allows the active product windows to use
fixed translates for each i and j (times modulations) and
bounded coefficients depending on n; normalization constants
for these coefficients decay faster than all powers of the
mode indices. Thus (3),(4) apply on each side separately.

Completed product: the complete a factor has sum of squares
over i bounded by X L^2 by (3) at zero. The b factor B_j,
a prefix with a smooth step down over width Y near jY, obeys
                sum_j |B_j|^2 << D X.
Indeed Abel writes it as an average of A(m) on a bounded
overlap interval of length O(Y) with weights O(1/Y); apply
Cauchy and discrete Cramer sum_{m<=2X} |A(m)|^2 << X^2 under RH
as in BlueMirrorAssembly. Since each pair occurs at most O(Y)
times, the RMS contribution is O(X L). This bound, even summed
over O(L) different widths, is acceptable.

Active product, X|alpha|<D: for each frequency its RMS over n
is at most
      (C Y/X sum_i |Q_i|^2 sum_j |Q_j|^2)^(1/2)
                     << X L^2 / sqrt D.
Use Minkowski with the exact geometric kernel
1/(1-exp(-1/X)e(-alpha)), of absolute integral O(log(2D))
on this part. This gives O(X L^2 log(2D)/sqrt D).

Active product, X|alpha|>=D: square and sum over all possible
edges, applying Parseval in n on the WHOLE upper range for
each one. Restricting to the n selecting that edge only
decreases its mean square. As in AMS remove exp(n/X)
at bounded cost. For each doubled T>=D the contribution to
the resulting sum of normalized squares is at most
  X^(-1) (X/T)^2 sup_shell sum_i |Q_i(alpha)|^2
                      sum_j int_shell |Q_j(alpha)|^2
                   << X^2 L^4 / D,                                 (6)
by (3),(4), without needing a degree bound. Summing the disjoint
shells, the RMS is O(X L^(5/2)/sqrt D). For the affine c(n)
of (2), each vertex has bounded degree in the allowed edge set.
For D<=T<D^2 use (6) on O(log(2D)) shells. For T>=D^2 replace
the first sum by O(X T L^2/D^2) using the bounded number
of neighbors per j and (5). Thus the entire upper RMS in this
case costs
         O(X L^2 sqrt(log(2D)/D) + X L^(5/2)/D).
All these estimates also hold at terminal width Y comparable
to 1. Uniformly smooth bump interpolation at the integers may
then realize any bounded weights on the bounded number of
admissible a's.

## 3. Pass to sharp intervals

For (1) choose a maximizing interval for each n, so its length
is at most Y0=X/L; in (2) use Y0=X/sqrt L. Convolve its indicator
in a with a fixed smooth compact probability bump at width Y0.
This is a single admissible moving piece about the midpoint.
Halve the smoothing width successively until it lies in [1,2).
Each difference of smoothings is the sum of two uniformly smooth
pieces at the two endpoints on the larger width: write the interval
as the difference of two half-lines, whose smoothing differences
vanish away from their endpoints. Finally correct to the exact
indicator on the integers by the bounded-width interpolation above.
This also works for a singleton, independently of endpoint
conventions. In (2) all three center functions are affine with
the same slope. In (1) no regularity is required. All support
enlargements lie in the interior for X large.

Apply Minkowski over widths. The O(X L) completed costs sum to
O(X L^2). The series sum_D log(2D)/sqrt D over doubled D>=1
is absolutely bounded. In (1) the remaining geometric upper
cost sums to O(X L^(5/2)/sqrt L); in (2) the term with log(2D)
also sums absolutely after removing X L^2 and the remaining
geometric cost sums to O(X L^(5/2)/sqrt L). This proves both
claims on the ordinary integer interval.

## 4. Sparse reciprocal centers with any real slope

Do NOT transfer the tiny physical subwindows individually.
Instead smooth the affine interval indicator in a by a fixed
bump of width 1, writing it as F(a-lambda n). This changes the
sum at O(1) integer a's per center, each costing O(sqrt X L^3)
by the classical RH pointwise Chebyshev error times |f(a)|<=C L.
One may for instance use the standard truncated explicit formula
at a half-integer with height comparable to X and the unit zero
count to obtain |A(m)|<<sqrt X L^2. For m small use the same
bound at its own dyadic scale. The smoothed profile has
  |Fhat(beta)| << min(X,1/|beta|) (1+|beta|)^(-3).
With P0 the full upper-only tapered polynomial of
ActualRoundedTransfer, the smoothed sum times exp(-n/X)
is exactly the double integral of
   Fhat(beta) P0(alpha-beta) P0(alpha)
       e(n(alpha-lambda beta))/(1-exp(-1/X)e(-alpha))
over real beta and |alpha|<=1/2. This identity needs n<=X.
In particular no rational approximation to lambda or rounding
of either endpoint is needed.

Its absolute integrand has integral O(X L^4). In detail the RH
energy bound gives int_{|alpha|<=A} |P0(alpha)|^2 << X A L^2
for 1/X<=A<=1 by BlueMirrorAssembly (2) and the geometric sum
argument there, with periodic extension for larger A. Split into
doubled absolute sizes A,B of alpha,beta including the innermost
cell of size 1/X in each. On the cells the weight costs
O(1/(AB(1+B)^3)). For B<=A apply Cauchy in alpha to the two
polynomials, giving O(X A L^2) for each beta. For B>A integrate
first in beta on P0(alpha-beta), costing O(B sqrt X L), then
in alpha on P0(alpha), costing O(A sqrt X L). The summed cost
is O(X L^4), as stated.

Expand the squared modulus with these integrals. Use
ActualRoundedTransfer (1) on the difference of the two combined
frequencies, with the bounded-variation weight
exp(2 floor(X/v)/X), v=u/U, to restore the exponential. The
resulting discrepancy in normalized squares is
  << exp(-c (log U)^3/(L+log U)^2) X^2 L^8 << X^2
for C large enough. The continuum comparison weights each
integer by O(1/X), so (2) on the integer interval and the
bounded smoothing error give (2) on the sparse sample as well.
For odd X the possible extra integer floor(X/2) can equivalently
be included in the integer proof above, with eps reduced by
a fixed factor. This completes the proof.

## 5. Strengthening: transfer even the adaptive maximum (1)

In fact (1) holds ALSO for the sparse reciprocal sample, with the
same X/L width. Moreover the X/sqrt L width works for intervals
whose left and right endpoints g(n) separately have either g
or n-g satisfying the lower Lipschitz property of AMS (throughout
the ordinary integer interval, not merely on the sample).
Here the interval length may vary from center to center. To keep
the coarsest smoothing's center within that condition use the
LEFT endpoint, not the midpoint, for the first piece of section 3.
Thus this strengthens (2) too. Only this section claims the
additional transfer. We give its details since a naive sum of
pointwise quadrature errors would charge up to X^2 rectangles.

Use integer grid mesh Y at each stage, for example choose the
initial width ceil(X/L) or ceil(X/sqrt L), then round up the
successive halves until 1. The estimates and smoothness in
section 3 are unchanged up to constants. For each piece select
i,j as in section 2. Change the completed b step to a smooth
prefix at n-iY-C1 Y, transitioning over length Y. More precisely
use f(b) with multiplier
 Bstep(n-iY-b)=sum_{k<=n-iY-b} h_Y(k),
where h_Y is a nonnegative probability on integers k in
[C1 Y,(C1+2)Y] formed from samples of a fixed smooth bump
at k/Y, positive at C1+1, then normalized; C1 is a large integer.
This is 1 sufficiently far below the threshold, and vanishes
unless b<=n-a for ALL a in the window. It has a uniformly smooth
interpolation on scale Y: for real t write
   Bstep(t)=sum_{r>=0} h_Y(t-r)
using the smooth sampled formula for h_Y. On the relevant range
|t|<=C2 Y all derivatives of order j are O_j(Y^(-j)).
For large positive t only agreement with the constant 1 at
integer points is needed. Thus the active b mask, multiplied
by a smooth bump restricting |b-jY|<=C3 Y and equal to one
where the remaining sum is nonzero in the triangle, is still
an admissible smooth window. The completed term is now
             Q_i^plain(0) sum_k h_Y(k) A(n-iY-k)
for fixed Fourier mode on the a window, with A zero at
nonpositive inputs. Q_i^plain omits the exponential damping.

First, uniformly in all integer shifts m>=0 relevant here,
               E_sample |A(n-m)|^2 << X.                            (7)
Indeed on n<=X this is the ordinary prefix with upper-only
taper, multiplied back by exp((n-m)/X), including the case
n-m<=0 when the coefficient vanishes. Its Fourier integral
has absolute norm at most
 int |P0(alpha)|/(X^(-1)+|alpha|) d alpha << sqrt X L^2
by Cauchy and the RH energy estimate. ActualRoundedTransfer (1)
with weight exp(2(floor(X/v)-m)/X) has uniform error
O(exp(-c (log U)^3/(L+log U)^2) X L^4)=O(X), while the ordinary
integer mean is O(X) by discrete Cramer. This proves (7).
Jensen in k and summation over i using (3) at zero give the
O(X L) completed RMS per layer even if i is selected arbitrarily.
For (7) and the rest of this section the possible left endpoint
floor(X/2) is included in the integer bounds.

For the active product retain the union of all relevant edges;
if necessary take the full graph. For each multiply the integral
giving its damped coefficient by
             psi((n-(i+j)Y)/Y),
a fixed smooth compact bump equal to one on [-1,1]. Its Fourier
representation in n has bounded absolute cost independent of Y.
For all i put
    E_i=int |Q_i(alpha)|^2/(X^(-1)+|alpha|) d alpha.
By (3) for X|alpha|<D and (4) on the remaining shells,
                         sum_i E_i << X L^3.
For any fixed mode pair as before, the Fourier representation
on either the lower or the whole upper range has absolute cost
O(sqrt(E_i E_j)) by Cauchy, EVEN AFTER inserting psi. Coefficients
from the n-dependent mode expansions are left outside, bounded
by their uniform envelopes. Thus after squaring and applying
ActualRoundedTransfer (1), the sum of all quadrature errors
for this pair of modes is at most a constant times
           exp(-c (log U)^3/(L+log U)^2) X^2 L^6.
This is uniform in D, and absorbable even after Minkowski over
O(L) scales. Constants of polynomial growth in the modes are
summable after the envelopes. The comparison mean on integers
is the sum of the squares with the inserted bump, not the square
of a sum. For low frequencies its support has O(Y) possible
centers per edge, exactly what section 2 used. For the upper
frequencies discard the bump by boundedness and use the same
Parseval calculation. A lower Lipschitz projection gives bounded
degree on that vertex class, and (5) is applied on its opposite
neighbors, with (4) on the bounded-degree class. The full graph
uses (6). These integer majorants do not require knowing the
selector off the sample in the maximal assertion. The preceding
estimates prove both strengthened claims by section 3.

The maximal assertion is for actual signed sharp sums before
taking the maximum. The transfer need not hold for an arbitrary
uncontrolled frequency-dependent coefficient; here it is the
short-window energy summed over the grid that pays for it.

