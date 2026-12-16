# First-cell denominator intervals without completion

Apply the direct c_g c_v opening of MirrorDirectLater to MirrorFirstMean.
This removes the requirement there to sum the whole second denominator.
In particular under
   1<=a<u,   Y²>=U X^delta,   G Y>=U X^delta,   X Y>=G U³ X^delta
one may restrict lcm=guv to any interval, and separately use intervals
on v and q'=gv. The conclusion is still O_delta(X^(1-eta)) for the
oriented continuous integral q<q'. These cuts do not depend on a.
The same proof allows a bounded number of joint interval restrictions
in g,u,v given by integer monomials with fixed exponents and positive
thresholds. First-side restrictions on a, such as a<u or a particular
numerator bin, must also give intervals in d when other indices are fixed.

Use the notation of MirrorDirectLater, in particular d,r,t,family
denominator v=b k with b|m. In the long-repetition case J>=X^(delta/10)
that note's (2),(3) directly give a power saving since H>=X^delta
up to constants and sqrt(1+R/(Hl))/R is bounded. We detail the short
case because a varying interval maximum in b cannot simply be pushed
past an oscillatory sum in d.

All joint monomial cuts can be separated with absolute coefficient
norm O(log X) per cut. In fact for any two positive integral monomials
P,Q0<=X^C the inequality P/Q0<=w0 on the finite box may be implemented
exactly on these values by a smooth periodic step in log(P/Q0).
Successive DISTINCT logs are separated by at least c X^(-3C) by
integrality and the mean value theorem. Move the edge into the gap,
using a transition of width X^(-4C) there, with a return step beyond
the log range. The period is O_C(log X). The first derivative has
bounded L1 norm, the second O(X^(4C)); integrating by parts once or
twice proves the asserted Fourier norm. A cut allowing no values or
all values is constant. Each harmonic is a product of unimodular
powers of the individual positive variables. This argument uses (only)
the d,t,r,b,k dependence of the joint denominator cuts, not a.
For the second positive-part logarithm use the s integral as in
MirrorFirstMean: 1_{dr<=exp s} 1_{b<=3X exp(-s)/(kp)}. Likewise the
first logarithm can be left as a bounded-variation multiplier in d.

Fix one harmonic of each cut and bound uniformly in their frequencies.
Expand (b,d)=1 with h|b,d after expanding (b,t)=1 with l|b,t;
(h,l)=1, since d,t are coprime. For m=l n1 the n1 polynomial now has
coefficients O(X^o(1)) supported on h|n1, after V(dm) is removed by
two-dimensional Abel. Indeed sum the twisted mu(b) over divisors of
l n1 with hl|b and (b,kp)=1 and the common logarithmic threshold.
These coefficients are independent of d,r,t,a.
The residual d weight is mu²(d) times d^(i tau) and the exclusion
(d,t k p p1 a)=1, where p1 is the harmonic index of the first b_q.
The scalar logarithm, first-side interval cuts and W are treated by
Abel in d. All remaining factors are independent of d or bounded
in modulus. For fixed t there are only X^o(1) possibilities for r|t.
Thus (4) of MirrorFirstMean holds with the modified E involving the
factor d^(i tau) and the enlarged fixed exclusion modulus. Formula (5)
there is uniform in both modifications: after expanding (d,a)=1
the coefficients in the d square are bounded and independent of
k0=a/b0, where b0 is the inclusion divisor of (d,a). They are never
differentiated. The geometric progression, nearest-integer divisor
count, and final summation of that note now apply verbatim.
This proves the interval form without subtracting an unestimated overlap.

## Unified statement, including the seam a comparable with u

For clarity even the restriction a<u may be removed under the same
three size inequalities. Write A=Y/U and H=X/(GU²) as before.
There is now only the condition AH>=X^delta, not H>=X^delta by
itself. If J>=X^epsilon (epsilon=delta/10), then R<<A l/X^epsilon.
After (2),(3) of MirrorDirectLater the squared relative factor is
 << 1/(A²l²) + R/(A² H l³)
 << X^(-2 epsilon) + X^(-epsilon)/(AH).
For J<X^epsilon one has Y/T<<X^epsilon with T=RU up to constants.
Thus in MirrorFirstMean (5) one may lose X^epsilon in the nonzero
target estimate at k0=0 (and nowhere else there), as Y is no longer
necessarily <=T. The subsequent summation in that note still works:
the three cross terms from R/(Hl) after ignoring l powers are
  U R/(G Y H) << 1/(AH),    1/(H² Y),    U/(H Y²)=1/(AH Y).
The middle expression needs care if H is small: use the sharper
zero-target bound TD/(X Y h²) in (5), already proved in that note,
so this middle expression becomes 1/(H² Y²)<=1/(AH)² since Y>=A.
The main terms are bounded by U/(GY), 1/(H Y² R), U/(R Y²), all
O(X^(-delta)) by hypothesis. In total the loss X^(2 epsilon)
is harmless. With no second denominator completion the case u=1
is also allowed: the method uses only c_g c_v for v>u and does not
truncate by the determinant. Therefore on an alpha shell T0~X alpha
the unified tests (up to fixed dyadic constants) are
  T0>=U² X^delta,    Y²>=U X^delta,    G Y>=U X^delta.
This includes a~u without a missing transition zone.

