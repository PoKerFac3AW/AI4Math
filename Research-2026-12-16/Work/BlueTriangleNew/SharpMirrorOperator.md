# The common-divisor phase as a convolution operator

Paper theorem under ordinary RH for BlueMirrorAssembly. Use the
ORIGINAL fixed b_q, or the global cutoff average in
SharpMirrorSmoothGlobal. On the mixed or large-large term write
q=gu<q'=gv, (u,v)=1, D=guv, g~G,u~U,v~V,a~Y. Use the original
physical middle weight. Put T=XY/(GU). For fixed 0<delta<.01
ALL complete boxes with
               G>=X^delta,        T>=X^delta                        (1)
together cost O_delta(X^(1-eta)), eta>0. No other relative-size
hypothesis. The original sharp D>X, q,q' and u<v conditions
are allowed. One can even retain interval restrictions on any
fixed number of monomials in g,u,v. Intervals for the first
numerator are allowed; the proof uses the complete corresponding
second-numerator range, or a subinterval. This theorem does not
give a uniform estimate for arbitrary correlated subsets.

In particular all mixed G>=X^delta are covered (T>>sqrt(X/L)).
For large-large G>=X^delta, P=GUV/X>8 and T<X^(delta/2), use
SharpMirrorTriple section 5 with the global average and the smooth
g partition there; for T>=X^(delta/2) use (1) with half the
margin. Thus with this global choice every G>=X^delta, P>8
is covered. Small G remains; this is not a full triangle theorem.

## 1. Keep g finite

Work as in SharpMirrorTriple section 1 with both numerators
unopened and t=X(alpha-a/(gu)), |t|<<L^3. The amplitude bound
apart from arithmetic and outer harmonic weights is
X L^O(1)/(G V Y). Write Y1=Y, Y2=Y V/U, A_i=a_i/Y_i, a1=a,
a2=a'. Both A_i lie in fixed compact subintervals of the positive
line, and Y_i<<T because q,q'<=3X. The first and second upper
numerator limits are automatic on the support. This remains true
for the smooth extension of the weights. The arithmetic is
     mu(g)^2 mu(u) mu(v) 1_{(g,u)=(g,v)=(u,v)=1}
     1_{(g,a a' m1 m2)=(u,a m1)=(v,a' m2)=1}.                    (2)

Strip off all hard dyadic and monomial interval cuts and both
positive logarithms by the Fourier-power construction of
MirrorDirectFirst, at cost L^O(1). Sharp jumps on integer monomial
ratios are moved to gaps then smoothed on a fixed inverse polynomial
scale. A positive-part logarithm can likewise be smoothed inside
a gap, preserving every value at discrete points (at an exact
zero endpoint keep zero). Alternatively it is the integral of
hard cuts with total mass O(L). All translations are thus bounded
by X^B with a fixed B, up to arbitrary power errors by the
smoothed-step construction. Gevrey smooth partitions may also
be used. Keep the finite g interval. The factored denominator
weight 1/(gu gv) relative to 1/(G^2 U V) can be included in
the separated profiles using bounded extensions.

Use Mellin inversion only for u/U,v/V, NOT g. Set
 c=log(g/G),   x=log(gu/(GU A1)),   y=T log(A2 u V/(A1 v U)).
Then
  u/U=A1 exp(x-c),    v/V=A2 exp(x-y/T-c),
  H=Xa/(gu)=T exp(-x), H'=Xa'/(gv)=T exp(-x+y/T).
Insert a smooth compact x cutoff and a smooth y cutoff to
|y|<=C L^3 equal to one on the original support, before
removing dyadic weights. Here and below C can change from
line to line. At bounded c and A_i, these cutoffs guarantee
u/U and v/V stay bounded above and below, so no tails in
the original arithmetic variables were added by the separation.
One may keep compact u,v profiles until this insertion.
The Jacobian in log u,log v is 1/T. The only fast physical
phase is e(H), NOT e(H-H').

Denote the Mellin imaginary parts by tau,omega; let tau',omega'
be their translates by the two separated Fourier powers. There
is also a fixed imaginary power of g/G. After moving both
lines to sigma=1/2+epsilon, the normalized transform is
  A1^(sigma+i tau') A2^(sigma+i omega')
  exp(-2 sigma c + i beta c)
  (1/T) int int F(x,y) e(T exp(-x))
      exp(i(tau'+omega')(x-c)-i omega' y/T) dx dy .                    (3)
Here beta is the original separated g power, the Dirichlet series
still uses tau,omega, and F contains only the fixed real factors
exp(2 sigma x-sigma y/T) and physical weights, with no high
Fourier translations. 
The common symbol F is independent of g,a,a' and has all
fixed derivatives O_j(L^Cj), since the second scaled kernel
is evaluated at t+T exp(-x)(1-exp(y/T)). Its derivatives have
at most fixed log costs, and the W estimates and the first
kernel are as in SharpMirrorTriple. All factors in (3) are
normalized as above, excluding (U V)^sigma and outer unimodular
constants. This holds at the start of Mellin inversion on lines
to the right of 1 with their real parts in place of sigma.

## 2. Arithmetic separation with a summable cost

For fixed g,a,a' the u,v series is absolutely convergent to
the right of 1. Its local factor is
   1-1_{p does not divide g a m1} p^(-z)
    -1_{p does not divide g a' m2} p^(-w),
where z=sigma+i tau and w=sigma+i omega on the new lines.
In addition we must impose (g,a a')=1, while (g,m1 m2)=1
is retained on g throughout. Extract 1/(zeta(z)zeta(w)).
Thus the remaining local expression is the displayed polynomial
times the indicator excluding p|g and p|a a' simultaneously,
divided by (1-p^(-z))(1-p^(-w)). These factors give analytic
continuation to both half-planes Re>1/2, by absolute convergence
outside finitely many primes. The shifts follow under RH with
no pole, using the same Littlewood bounds as SharpMirrorTriple.

Expand each quotient as a multilinear polynomial in the three
Boolean flags p|g, p|a, p|a'. The coefficients are absolutely
convergent sums of separated functions of tau and omega:
use the two geometric series in the denominator. In the l1
norm of these separated exponential coefficients, at p not
dividing m1 m2, the constant flag term is 1+O(p^(-2 sigma))
because the two linear terms cancel. A nonconstant flag term
has norm O(p^(-sigma)) unless it includes BOTH the g flag
and at least one numerator flag; these exceptional coefficients
have norm O(1). This follows directly by setting both p^(-z)
and p^(-w) to zero, leaving only the coprimality exclusion.
For p|m1 m2 the same nonconstant bounds hold and the constant
is 1+O(p^(-sigma)) in norm, a total X^o(1) change.

Let l|g, d1|a,d2|a' be the resulting squarefree divisibility
indices, and B(l,d1,d2) the total absolute coefficient norm
of all separated exponentials for these flags. For fixed
epsilon>0,
     sum B(l,d1,d2) l^(-3/4) (d1 d2)^(-1/2) << X^o(1).            (4)
Indeed single numerator flags cost O(p^(-sigma-1/2)), the g
flag alone costs O(p^(-sigma-3/4)), and a mixed g-numerator
flag costs O(p^(-5/4)) or less. Thus even the simultaneous
coprimalities cost a convergent product. This expansion preserves
the product structure in tau and omega, not just a pointwise
bound on a two-variable weight.

## 3. The operator norm

Restrict |tau'|,|omega'|<=T X^epsilon. Outside this rectangle
the transform for each g and numerator pair is negligible to
any prescribed power by fixed-order integration by parts in
x or y (orders may depend on epsilon). Indeed the two Fourier
coordinates are tau'+omega' and -omega'/T. One may enlarge
the rectangle by a factor 4, so either the y frequency is
large or the sum frequency dominates the order-T derivatives
in x. Do this before splitting the y integral. All original
heights are polynomial and the reciprocal zeta factors cost
arbitrarily small powers under RH. In the following X^o(1)
includes arbitrarily small losses on choosing epsilon sufficiently
small after delta.

For each separated term in (4), sum the numerator weights on
d_i multiples. On the restricted intervals the L2 norm of each
resulting one-variable factor, including 1/zeta, separated
unimodular exponentials and the y translation, is at most
         X^o(1) sqrt(T Y_i/d_i).
This is the elementary integral mean square in SharpMirrorTriple
section 5, since Y_i<<T, and remains true for all translations.

At fixed y the remaining kernel depends only on lambda=tau'+omega':
   K_y(lambda) =
     sum_{g~G,l|g,(g,m1 m2)=1} mu(g)^2 exp(-2 sigma c+i beta c)
       int F(x,y) e(T exp(-x)) exp(i lambda(x-c)) dx.
By Plancherel and Cauchy, its bilinear pairing against the two
one-variable functions is at most an absolute constant times
their L2 norms times the supremum over real b of
   |sum_{g~G,l|g,(g,m1 m2)=1} mu(g)^2 exp(-2 sigma c+i beta c)
                   F(b+c,y) e(T exp(-b) G/g)|.                   (5)
Indeed this is the inverse Fourier kernel, after x=b+c.
The lack of conjugation is harmless: reflect one frequency.
Critically, the fast phase is evaluated AFTER summing g into
the kernel, not bounded by its Fourier L1 norm.

For l>X^(delta/4), (5) is O(L^C G/l) if nonempty. For smaller
l it is O((G/l) X^(-rho)) for a fixed rho>0. Here b is bounded
on nonempty support, so the true reciprocal parameter is
comparable to T. The amplitude apart from exp(i beta c) has
bounded log variation up to fixed log powers. The required
squarefree derivative bound with a twist follows as in
SharpMirrorSmallNumerator (6'), with the following detail.
Write g=l n, require (n,l m1 m2)=1, and expand the small square
and coprimality divisors exactly there. The short discarded
lengths have the same trivial bounds. On each surviving
progression the variable has length H>=X^(delta/4), and the
phase after scaling to r in a fixed compact subinterval of
(0,infinity) is a0/r + beta log r with |a0| comparable to T.
Its k-th and (k+1)-st derivatives in r, ignoring fixed signs
and factorials, are proportional to k a0-beta r and
(k+1) a0-beta r with the corresponding bounded powers of r
in the denominator. At each r at least one has modulus comparable
to |a0|+|beta|. Partition into O_k(1) intervals according to
these linear inequalities. Choose k large enough that H^k
dominates X^2 (|a0|+|beta|), uniformly for the fixed polynomial
cutoff. The reciprocal derivative test of MirrorBeyondTaper
applied with order k or k+1 now saves a fixed power, since
|a0|+|beta|>>X^delta. To be explicit in the earlier expansion,
discard square roots above X^kappa trivially, and steps above
X^(delta/4) for smaller roots at cost O(X^(-delta/4)) per
step relative to G/l. The surviving lengths are at least
X^(delta/2) up to constants. Choose kappa after the derivative
saving so summing the square roots costs less than half that
saving. All coprimality divisor counts are subpower. This
proves the claimed bound uniformly in beta.

## 4. Restoring normalization

Thus (5) is always at most X^o(1) G l^(-3/4) X^(-eta0)
for fixed eta0>0, using l^(-1/4) on the large l branch. The
two L2 norms cost T sqrt(Y1 Y2/(d1 d2)) up to subpowers.
The y integral has length O(L^3), and the factor 1/T in (3)
cancels that T. Summing (4), and restoring all scales, gives
in units of X a bound
    X^(-eta0+o(1)) G sqrt(U V Y1 Y2)/(G V Y)
       = X^(-eta0+o(1)).
This proves (1), including the polynomial-height losses by
taking epsilon small enough. This computation is independent
of square-root cancellation in a pointwise Mobius twist at a
rational angle: it uses ordinary RH only on two Mellin lines
and the genuinely signed reciprocal phase in g.

