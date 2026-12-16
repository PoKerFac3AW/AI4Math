# Hard denominator cuts by centering the two numerator measures

Paper extension under RH of MirrorFiveSixths, MirrorFordCutoff and
SharpMirrorOperator (M56, MFC and SMO). Write L=ceil(log(2X)).
Use smooth doubled partitions in the two numerators and use the
genuine nonconjugate physical mirror. The two assertions concern
HIGH physical frequencies; low frequencies are addressed separately
in section 6. The original fixed b_q or the averaged version is
allowed. For fixed 0<eta<1/50 the following high-frequency pieces
are O_eta(X exp(-L^(.5+eta))) in aggregate.

(A) G>=exp(L^(5/6+eta)), T>=exp(L^.80). With the globally
averaged b*_q allow arbitrary fixed hard intervals on monomials
in u,v (in particular q<q' or q=q') and on g separately.
If T>=X^.1 one can use ANY fixed monomial denominator cuts
including q,q',D and use the original b_q as well. The original
mixed cuts q<=Q<q', D>X therefore qualify. See section 6 for
the full remaining large-large region.

(B) G>=exp(L^(6/7+eta)), T>=exp(L^(6/7)). Permit any fixed
number of hard interval conditions on monomials of g,u,v,
including q<=Q<q', D=guv>X, and sharp doubled u,v ranges.

As usual q=gu, q'=gv, (u,v)=1, T=XY1/(GU), Y_i are the two
numerator scales, Y2 comparable to Y1 V/U, and Y_i<<T.
This note does not impose a sharp cut on a numerator or its ratio
to a denominator. The new issue is the pole from the first and
second numerator measures at small Mellin height: after large
Fourier translations the reciprocal zeta there need not be small.
We remove that pole exactly BEFORE estimating the new integrals.

## 1. Centering costs a negligible error on the physical side

Consider one numerator at fixed q,alpha with smooth doubled profile
f(a/Y) multiplying
             K(alpha-a/q) theta((X/L^3)(alpha-a/q)).
Use the actual physical support 0<alpha<1/L^2. In a contributing
high-frequency box, Y/q is comparable to T/X, so for all sufficiently
large X the doubled support lies in (0,q) (enlarge constants in the
box comparison if necessary). The contributions are zero otherwise
unless alpha is comparable to T/X, by the narrow theta bounds.
For a test function of the numerator define the linear operation
on a divisibility flag by
  L_Y(1_{d|a}; f) =
        sum_{d|a, a positive} f(a/Y) - (1/d) integral_0^infty f(x/Y) dx.
Use the same operation on the full smooth integrand. A product
of flags is the flag of their lcm. Replacing the primitive sum
by this operation applied to sum_{d|q} mu(d)1_{d|a} subtracts
exactly (phi(q)/q) times the continuous integral.

That integral is negligible at the required precision. First remove
theta: the discarded K tails are estimated below, using the L
short boxes of BlueMirrorAssembly. Then use the finite polynomial
defining K.
At each index n in its support the oscillatory integral is
 O_A(Y (1+nY/q)^(-A)),   nY/q >> T/L^2.
Since T may be subpolynomial we use Gevrey-2 profiles here:
j integrations instead give O(Y (C j^2 L^2/T)^j) up to a fixed
factor, so j=ceil(L) suffices. This proves the claim. The theta
tail estimate deserves care: the shortest physical lower box
has length asymptotic to X/(8 L^3), so the immediate bound from
L boxes at a CONSTANT factor times L^3/X is only a FIXED power.
To obtain any required exponent A one may initially choose the
constant in theta sufficiently large depending on A, without
changing the original assembly error. Alternatively keep the
original 2^20 and use the resulting O(X^-9) tail here: the
physical replacement is at the original finite sums, and this
is already sufficient. Indeed each pointwise numerator integral
costs O(X^-8), there are O(X) denominators with |b_q|<=O(1),
the other entire side is absolutely O(X^3) even with integral
terms, and integral |W| is O(L). The same conclusion follows
for the two replacements successively. We use fixed sufficiently
large constants throughout. Thus both new measures may be used.

## 2. Centering persists through the arithmetic expansion

Make the two Mellin inversions of SMO. Their smooth support
coordinates x,y and the compact envelopes are as in SMO (3).
The additional denominator cuts are initially imposed at the
integer sums; after the compact envelopes they can be replaced
by their Fourier representations on log monomials. No arithmetic
weight on the continuous part is evaluated at a noninteger:
at each fixed pair of integer denominators both numerator
operations are linear on the finite Boolean algebra of the
divisibility flags. The same SMO Euler factors and their multilinear
expansion therefore apply to BOTH measures. On the initial lines
this also follows by absolute convergence; on the moved lines the
weighted absolute coefficient estimate MFC (6) justifies passage
through the operations. In particular the continuous contribution
on a d flag need not vanish for d>Y and is retained.

Use the notation of MFC section 3 with effective Mellin variables
w1,w2 (the translated variables of SMO). The profile on a/d=n
has B=Y/d, and the actual centered polynomial at height w becomes
  A_B(w)= sum_{n>=1} f(n/B) (n/B)^(i w)
                  - B integral f(v) v^(i w) dv,                 (2)
with bounded real powers included in the smooth compact profile.
The pole of the numerator zeta Mellin formula is now cancelled
EXACTLY, including near w=0. Real powers arising from the original
1/q factors may instead be separated at the denominator stage.
For 0<B<1 with empty sum the integral still obeys the same bound
below. For each fixed p>=1 and Z>=T the M56 positive moment proof
gives
       integral_{|w|<=Z} |A_B(w)|^(2p) dw <<_p B^p Z L^C          (3)
for polynomial Z, uniformly in B. Indeed shift the Mellin expansion
of the discrete sum to real part 1/2; the subtracted integral
is exactly its residue at 1. Minkowski, rapid Mellin decay of f,
and Harper's positive moment under RH, https://arxiv.org/abs/1305.4618 ,
give (3) on the ENTIRE interval, with no exceptional inner region.

## 3. Continuous averaging of high translations

For every sharp cut use a smooth extension of its log interval
across the gaps between the finitely many distinct rational
monomial values, as in MirrorDirectFirst. Fourier INTEGRALS on
the real line, not isolated Fourier modes, may be used. Each
such extension has Fourier coefficient dominated by
   C L 1_{|t|<=1} + C/|t| 1_{1<|t|<=X^B0}
apart from a negligible L1 tail, with fixed B0 sufficiently large:
integrate by parts twice or more using the polynomial gap.
Use the same construction on a positive-part logarithm, with
an extra log-power allowed, or average its cutoff levels.
All these separations may be made first at finite integer sums
with the compact physical envelopes retained; the inverse-power
errors can be as small as required. Thus there are only log
losses and products of normalized box measures dt/M on |t|<=M,
1<=M<=X^B0. The two shifted zeta heights are w_i - b_i(t),
where b_i are fixed real linear combinations of these variables
plus translations O(L^C) from any remaining smooth profiles.
Indeed monomials act directly on g,u,v, not on the numerator.
Smooth u,v profiles can always be separated as in MFC with
only O(L^C) translations. The logarithms involving q and q'
are treated as functions of those integer monomials as well.

Put H=log T, eps=H^(-1/2+eta), sigma=1/2+eps,
k=1/(1-eta), p=1/eta, Z=T L^C4 with C4 large as in MFC.
For each such linear form b we have
  average_t integral_{|w|<=Z} |1/zeta(sigma+i(w-b(t)))|^(2k) dw
                          <<_eta Z L^C_eta.                     (4)
If all active translation scales are O(Z), this follows directly
from M56 section 1 over an enlarged centered interval. Otherwise
let M be the largest active scale, where fixed nonzero coefficients
can be absorbed into constants. Integrate FIRST in that coordinate
with all others frozen. The translated argument lies in a centered
interval of length O(M) and the normalized density is O(1/M).
The integral over this interval is O_eta(M L^C_eta): below
exp(H/(log L)^2) use MFC (5), and at larger dyadic heights use
Bui--Florea, https://arxiv.org/pdf/2302.07226 Theorem 1.2 (1.3),
as in M56, since the shift requirement holds throughout to
polynomial height. This proves (4), without any negative-moment
estimate on a short interval translated to very large height.

Apply Holder with (3),(4) on the product measure of w and ALL
translation parameters. The result for each side is
 average_t integral_{|w|<=Z} |A_B(w)/zeta(sigma+i(w-b(t)))|^2 dw
                          <<_eta B Z L^C_eta.                   (5)
When the two sides share a translation, apply Cauchy to their
two L2 norms in those SAME parameters. Uniform coefficient
majorants, the arithmetic summation of MFC (6), and the kernel
supremum may be taken separately. No independence assumption
on the two translated zeta values was made.

## 4. Which frequency enters the reciprocal phase

In SMO (3) a pure denominator twist g^(it_g) u^(it_u) v^(it_v)
introduces beta=t_g in kernel (5) there: the other two shifts
are already in w1,w2. Thus in (A) cuts on u,v give beta=0,
even if they depend jointly on u and v. A separate sharp g
interval is retained in the finite kernel, not transformed.
Below T=X^.1 use the smooth global log weights as in MFC;
their translations are only polylogarithmic, which also allows
(3) by enlarging the integration interval. When T>=X^.1
all fixed polynomial translations have log size O(log T). The W and K weights,
Gevrey envelopes and t displacement have the same polylog
variation as in MFC; after removal of the powers on g,u,v
there are no high frequencies left in the physical symbol.
The restriction |w_i|<=T L^C4 is therefore legitimate by
the same Gevrey integrations as MFC section 2, using the
crude bound (5) there at all polynomially translated heights.
In particular at such heights the bound is exp(O(L log L)),
so choose C4 sufficiently large before those integrations.
In (B) one can have |beta|<=X^C, including the D cutoff.

For clarity an elementary extension of BlueMirrorVinogradov (1)
is needed here. Use log N>=c L^(5/6) and log Q>=c L^.80,
keeping the same conclusion and fixed upper power.
In its section 1 stop the moment iteration at H<=exp(C d^2),
rather than exp(d^4); here H denotes the moment length.
For larger H there are enough primes in the doubled interval
since H^(1/d)>=exp(C d). The small-length loss is now
exp(O(d^4)), and summing the recurrence overhead O(s+d^2)
for O(d log d) steps gives O(d^3 log^2(2d)) in the logarithm.
Thus replace p^9 in section 2 there by O(p^4).
When Q>=N, p=O(L^(1/6)) and p^4=o(log N), as required.
When Q<N use the
fixed second/third derivative argument without that restriction
on p. These are the only bounds used below.

## 5. Savings and restoration

Apply the progression proof in MFC section 4 to g with the
last reciprocal estimate including beta. Retain the harmonic
average of tau(m1 m2) there and absorb tau(l0) by l0^.25,
where l0 is the g flag. This avoids a maximal divisor loss.
Write B0'=L^(5/6+eta) or L^(6/7+eta) respectively. In (A)
the saving exponent is bounded below up to fixed factors by
  min(H,B0',(B0')^3/H^2) / log L,
since beta is polylogarithmic or log(2+|beta|)<<H. As in M56, this dominates
L eps and L^(.5+eta), even after the log divisor.
In (B) replace H^2 in the third entry by L^2, since beta can
have any polynomial size. Then the saving exponent is at least
 c L^(4/7+3 eta)/log L
while L eps<=L^(4/7+(6/7) eta). All other Euler costs are
exp(O(sqrt(L)+log L)), as in MFC. For the kernel when beta
dominates T the (1) estimate uses Q=max(T,|beta|) up to fixed
constants; the first small-Q branch costs no more than stated.
Using (5) on both sides finishes the same normalization as MFC,
proving (A) and (B).

## 6. Physical edges for the full problem

For the original mixed region T>=c sqrt(X/L), so (A) applies
with all original denominator cuts. For large-large (A) on
exp(L^.80)<=T<X^.1 the original q,q'>Q cuts are automatic.
On P>8, D>X is automatic as well. On P<=8 the bounded-edge
argument in MirrorLowEdge applies directly: U,V<<T,
G>>X/T^2, and T sqrt(G)<<G/T since T<X^.1. Its cost is
O(X L^C T^(-.9)), negligible in this range. Sharp D cuts
are harmless in that calculation. For a whole large-large term using
the global smooth conventions, the low bands below the stated
high thresholds can be treated BEFORE imposing interior cuts
by MFC section 2 (replace L^.90 there by L^.80 or L^(6/7)).
Since the corresponding exponents are strictly less than those
of log G, the low bound including exp(O(log T log L+L^.79))
is sufficient. At low T the q,q'>Q cuts are automatic; a
D>X restriction, if needed, may be recovered by the separate
bounded-product argument of MirrorLowEdge for P<=8, since
there U,V<<T, G>>X/T^2 and T=X^o(1). For P>8 the cut is
automatic with the usual doubled conventions. These last low
statements use the global smooth g convention, not an arbitrary
additional sharp subdivision at low T. In particular (A) can be
combined with the separately proved O(XL^2) near-D removals
whenever the full denominator ranges of that argument are kept.
