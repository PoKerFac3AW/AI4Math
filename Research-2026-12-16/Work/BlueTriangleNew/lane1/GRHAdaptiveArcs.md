# Numerator-adaptive rational arcs by the common residue convolution

Conditional paper theorem: **Dirichlet GRH** is used, not just RH for zeta.
Let X be large, lambda=1+log X, E(t)=sum_{m>=1}(Lambda(m)-1)
eta(m/(3X)) e(mt), with the extension of AdaptiveSpectralPeak.
On the circle with distance ||.|| to zero, let U be the union over
  2<=q<=sqrt X,   1<=|a|<=q/2,  gcd(a,q)=1,
of the arcs
  ||t-a/q|| <= max( |a|/(q^3 lambda^2),
                     min(1/X, |a|/(q^3 lambda)) ).
Then
  integral_U |E(t)|^2 / ||t|| dt << X lambda^2.                           (1)
Thus for the whole signed centered triangle the contribution on U, or
its intersection with any sharp low-pass or other measurable mask, is
within budget at every individual n. The union need not be disjoint.
At fixed a=1 the first radius is already >>1/X through q<=X^(1/3-eps)
for every fixed eps>0. This is not a claim of coverage of the zero arc:
t=0 and points sufficiently close to it are excluded.

## 1. A common estimate for primitive and induced characters

For any character modulo q define
  C_chi(v)= sum_m Lambda(m) chi(m) eta(m/(3X)) e(mv)
                   - 1_{chi principal} I(v),
  I(v)=integral_0^infty eta(y/(3X)) e(yv)dy.
Uniformly for 0<W<=X/4,
  integral_{|v|<=W/X} |C_chi(v)|^2 dv << W lambda^2,                       (2)
  sup_{|v|<=1/X} (|C_chi(v)| + X^(-1)|C_chi'(v)|) << sqrt X lambda.         (3)
Pass to the primitive inducer: the prime powers omitted at primes
dividing q cost O(lambda^2) pointwise also after scaled differentiation.
For a smooth dyadic block m~Y, Y>=8 and Y<<X, put B=W Y/X.
Apply the primitive Dirichlet explicit formula as in MicrolocalRH §2
with the polar integral removed only for the conductor-one character.
For precision, shift the Mellin integral of -L'/L from 2 to -1/2.
The possible residue at 0 is O(1) and the vertical integral costs
O(Y^(-1/2)(1+B)lambda): use the functional equation, absolute convergence
at 3/2 and decay of the scaled transform beyond height 100(1+B).
Here B may be large, so for clarity this last crude bound alone is not
used. Instead shift past all trivial zeros using the compact support
[Y/2,2Y], whose lower endpoint is >1. The total trivial residues cost
O(1) on that support, uniformly in v. Equivalently send Re s to
-2m-1/2 for fixed Y,v, where the functional equation bounds -L'/L by
O(log(q(2+m+|Im s|))), and two integrations by parts give decay with
a polynomial in m times (Y/2)^(-2m). Ordinary horizontal sides along a
sequence away from zeros vanish by rapid decay. The stated uniform
O(1) now comes from the trivial-zero geometric sum.

The nontrivial terms have form
  integral g_Y(x) x^(-1/2+i gamma) e(vx) dx
with g_Y the bounded smooth block weight and ordinate multiplicity
retained. The standard unit count for primitive Dirichlet zeros is
O(log(q(2+|gamma|))). The sum over |gamma|>100(1+B) costs
O(sqrt Y lambda/(1+B)) by twice integrating by parts in log x against
the full phase. For B<=1 the retained zeros cost O(sqrt Y lambda)
pointwise. For B>1 apply continuous Plancherel to their sum, extending
v to the whole real line. The square integral is bounded by
  C sum_{gamma,gamma' retained}(1+|gamma-gamma'|)^(-2) << B lambda^2,
by smoothness in log(x/Y) and the unit counts. Thus each block costs
O(sqrt B lambda) in L^2 on the specified band. Minkowski and the
geometric sum over sqrt Y give (2). For (3) take W=1: all B are
bounded, and inserting 2 pi i x/X preserves the scaled derivative bounds.
The pieces near m=1 and the continuous integral there are O(1). This
proof uses GRH for real parts of the ordinates; no zero spacing or
cancellation between different characters is assumed.

## 2. Simultaneous rational numerators

For reduced a set
 D_a(v)=sum_{(m,q)=1} Lambda(m) eta(m/(3X)) e(mv+ma/q)
                            - mu(q) I(v)/phi(q).
Then by orthogonality of the common residue classes,
  sum_{a mod q, (a,q)=1}|D_a(v)|^2
      = (1/phi(q)) sum_{chi mod q} |tau(chi)|^2 |C_chi(v)|^2,              (4)
since the principal Gauss sum is mu(q). This is true for induced
characters too and sum_chi |tau(chi)|^2=phi(q)^2. Hence
  sum_a integral_{|v|<=W/X}|D_a(v)|^2 dv << q W lambda^2,
  sum_a sup_{|v|<=1/X}|D_a(v)|^2 << q X lambda^2.                           (5)
For the second statement one cannot put a supremum inside (4).
Instead use the one-dimensional Sobolev bound after v=z/X, |z|<=1,
then sum over a; apply (4) to values and scaled derivatives and use (3).

For the first radius group the positive and negative numerators in
A<=|a|<2A with A dyadic. The denominator costs O(q/A) throughout.
Enlarge W to 2X A/(q^3 lambda^2). From (5) the weighted square cost
of D_a for this q,A is
  << (q/A) q W lambda^2 << X/q.
There are O(lambda) numerator blocks and sum_{q<=sqrt X}1/q<<lambda.
For the second radius use (5) directly, with no dyadic numerator loss:
the integral length times q/|a| is O(1/(q^2 lambda)), so the cost per
q is O(X lambda/q). Both costs are within (1).

The omitted nonunits are O(lambda^2) pointwise by prime powers.
The subtracted unweighted sum at a/q+v is O(q/|a|) by geometric
summation. Their combined squared size is O(X), and on the larger
union the length times q/|a| per numerator is O(1/(q^2 lambda)).
This costs O(X) after summation. Finally the squared principal term
uses integral_R |I(v)|^2 dv << X, so its total cost is
  << X sum_{q<=sqrt X} q log(2q)/phi(q)^2 << X lambda^2.
Indeed (q/phi(q))^2 <= prod_{p|q}(1+6/p); expand over squarefree
divisors and sum 1/q on multiples, using prod_p(1+6/p^2)<infinity.
This proves (1), treating repeated endpoints at q=2 by a fixed factor.

## 3. What the parity identity actually gives

Write C(t)=sum_m eta(m/(3X))e(mt). Odd primes and powers of two give
 E(t+1/2) = -E(t) - C(t) - C(t+1/2)
             + 2 sum_{2^j, j>=1} log(2) eta(2^j/(3X)) e(2^j t).
There is no independent opposite spike to cancel the kernel at t=0:
the translated factor 1/(1-e(t+1/2)) stays bounded there, while
1/(1-e(t)) is singular. In fact the entire translated neighborhood
||t-1/2||<=1/4 costs O(X lambda) by Parseval. Thus (1) uses simultaneous
residue orthogonality, not an unjustified pairing of zero with one-half.
The signed complementary region and the PV center remain to be handled
by other arguments; the full triangle is not proved here.
