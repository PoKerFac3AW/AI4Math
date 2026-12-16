# Reflected overlap with lcm polynomially larger than X

Paper result for the nonconjugated sum of BlueMirrorG.md. It does
not bound the positive Central criterion. It is a new sector, not
a solution for all denominators. The argument below is independent
of RH once the rational representation has been made.

Use X,L,M,chi,K,theta,W,N and Zq as in that note. In particular
M=8X, X/2<=N<=4X, W supported at L^2<r<M/L^2 with
|W^(k)(r)|<<_k r^(-1-k). Write q=gu<q'=gv, gcd(u,v)=1,
q,q' in (sqrt(XL),3X], and bin g,u,v and the first numerator a
dyadically at G,U,V,Y. Put

             P=GUV/X,       J=X/(GV)=U/P.

For any fixed 0<delta<1/10 there is eta>0 such that the signed sum
in (A) of BlueMirrorG over all boxes satisfying

   P>=X^delta,    G U^3<=X^(1-delta),    Y>=P               (1)

is O_delta(X^(1-eta)). Both the initial cell 1<=a<u and later cells
are covered within this sector. One can restrict separately to either.
For example G,U,V,Y of exponents .38,.17,.54,.12 work for delta=.05:
the lcm has exponent 1.09, and this is in the first cell.
This does not claim that all of D>X is proved.

We write X^{o(1)} throughout for divisor and fixed-log factors.
Consequences of (1) used below are
  P U^2/V <= X^(-delta),     V >> U^2 X^delta,
  U >> P,                   G >> X^delta.
For the third use GV<=3X, and for the fourth use GU>>sqrt(XL)
and GU^3<=X^(1-delta) (in fact G>>X^(1/4+delta/2)).
In particular U>1 and u<v automatically on nonempty boxes here.

## 1. Opening only the second numerator sum

Poisson in the sample r gives integrals with multiplier e(N' r/M),
N'=N+bM, b integral. First prove a uniform power saving for
|b|<=X^epsilon, epsilon<1/2, with exponent independent of epsilon.
Indeed X/2<=|N'|<=10 X^(3/2). The discarded modes cost O(X^(-5))
on choosing a sufficiently large fixed number of integrations by parts:
the two kernels and their r derivatives of any fixed order are O_k(X)
since n<=3X, the other weights have bounded derivatives, and the
lengths and number of terms are polynomial in X. Finally choose
epsilon smaller than half the continuous saving. This also proves
the continuous assertion itself.

Use t=X(r/M-a/q), so dr=8 dt, |t|<<L, r=M a/q+8t.
Keep the first kernel and its cutoff. For the second primitive
numerator use
  1_{(a',gv)=1}=sum_{s|g, f|v, sf|a'} mu(s)mu(f)
since gv is squarefree in every nonzero term. Here s is a divisor
of g; below write g=sc, v=f b_0. (This b_0 is unrelated to b.)
Before removing the second narrow cutoff we can truncate f<<P L:
k=av-a'u is nonzero since (u,v)=(u,a)=1 and u>1, and f|k,
|k|<<D L/X<<P L. This truncation is made BEFORE removing (u,v)=1.
For each retained s,f restore all a'=sf m, 0<=m<c b_0,
with the uncut kernel. This is harmless: all omitted kernel values
are O(X^(-9)), including m=0, because r/M>=L^2/M excludes the
wraparound neighborhood and theta equals 1 up to 2^20 L/X.
Even counting the O(X^4) numerator/denominator choices with divisor
multiplicities and integrating over O(X) costs a negative power.
Orthogonality in m now gives exactly
 c b_0 sum_{ell>=1} chi(c b_0 ell) e(-a b_0 ell/(su))
                                      e(-t c b_0 ell/X).     (2)
In particular ell is of size s f J within fixed factors.

Expand the two b_q amplitudes as in FixedRationalClusters, with
inner divisors m_1,m_2, positive-part logarithms log_+(3X/(q m_1))
and log_+(3X/(q' m_2)), and the two coprimality tests. The weights
1/m_i cost only log factors after taking absolute values outside.
Use mu(gu)mu(gv)=mu(g)^2 mu(u)mu(v) with (g,u)=(g,v)=1, and
mu(v)=mu(f)mu(b_0) if (b_0,f)=1, else zero.
The size factor from K(t/X), W(r), 1/(gu), and c b_0/(gv)
is O(1/(Y s f)), apart from the logarithms. The two important
phases left are
            e(N'a/(s c u)),         e(-a b_0 ell/(s u)).      (3)
The first is precisely the advantage of reflection.

## 2. A simultaneous additive sieve with the true repetitions

Fix s,f,c,t,m_1,m_2 initially. Expand (u,b_0)=1 by d|u,b_0.
Write u=d h z, b_0=d w, ell=h y, where h=gcd(u/d,ell).
Then (a y,z)=1. The second phase of (3) is e(-a y w/(s z)).
The lengths are, up to absolute constants,
    z ~ U/(dh),    a ~ Y,    y ~ s f J/h,    w ~ V/(fd).
A nonempty sum implies each displayed length is bounded below by a
positive absolute constant, so ceilings are harmless.

The w coefficients have modulus <=1 after removal of smooth weights:
mu(d w), (d w,s c f m_2)=1 and any further w-only conditions.
Crucially they are independent of z,a,y. The tests (f,u)=1,
(u,m_1)=1, (u,s c)=1 and (a,s c u)=1 involve no w. The weights
in w of bounded variation can be removed by partial summation at
a fixed cost polynomial in L, allowing an interval maximum on w.
Section 3 details their joint removal with the c weights.

For a polynomial of length O(V/(fd)) with those coefficients,
the sum of squared interval maxima over the indicated z,a,y
is at most
 X^{o(1)} (1+Y f d/P) ( V/(fd) + s (U/(dh))^2 ) V/(fd).      (4)
Indeed distinct frequencies modulo one are separated by
>=const/(s (U/(dh))^2), not by its analogue with s^2, because s
is common. Equal frequencies force equal z since (a y,z)=1;
then a y agrees modulo s z. The number of possible positive products
in a class is O(1+Y f d J/U)=O(1+Y f d/P), each with divisor
multiplicity X^{o(1)}. Now apply the elementary additive large sieve
and the dyadic interval tree of SignedLcmAverage. No spacing gain
from repeated numerators has been assumed.

By Cauchy multiply the square root of (4) by
 (Y s f)^(-1) sqrt((U/(dh)) Y (s f J/h)).
After division by V J=X/G the upper bound is
 X^{o(1)} sqrt[ P/(Y s f^3 d^3 h^2) * (1+Y f d/P)
                              * (1+s f U^2/(V d h^2)) ].      (5)
The factor for fixed s here is to be summed over s|g when g is
fixed. Since Y>=P, expanding the square root into four terms and
summing d,h and f<=C P L costs at most
       X^{o(1)} ( s^(-1/2) + U sqrt(P/V) ).                   (6)
More explicitly the terms in (5) are majorized by
 1/(sqrt(s) f^(3/2) d^(3/2) h), 1/(sqrt(s) f d h),
 U/(sqrt(V) f d^2 h^2), U/(sqrt(V f) d^(3/2) h^2).
Thus s>=X^sigma for fixed small sigma gives a power saving after
summing g and its divisors by (1). The remaining small s require
the first phase in (3).

## 3. Small s: use the c oscillation before the same sieve

Take sigma=delta/8 and C=G/s for s<X^sigma. Thus C>>X^(delta/2).
Fix s,f,d,h,t,m_1,m_2,z,a,y, but leave c~C and w variable.
In addition to mu(s)mu(f) the c weights are
 mu(c)^2,   (c,s u f m_1 m_2 a)=1,   (c,b_0)=1.
Any tests on g,u,v not already listed are c-only or w-only.
For clarity, (g,v)=1 requires (s,f)=(s,b_0)=(c,f)=(c,b_0)=1,
and the two logarithm coprimality conditions are
(s c u,m_1)=(s c f b_0,m_2)=1.
The sole joint *arithmetic* test is (c,b_0)=1; expand it by
sum_{e|c,b_0} mu(e). The w-only condition e|d w can be retained
in (4). If e and d share factors the improvement in the square
root is only sqrt(gcd(e,d)/e), not 1/sqrt(e).

The size cut on g v<=3X and g v>sqrt(XL) might appear to couple
c,w discontinuously. The lower bound is automatic from gu>sqrt(XL)
and v>u. The upper one can be dropped because log_+(3X/(g v m_2))
vanishes there. Similarly the remaining cuts on g and gu are
intervals in c. We impose (1) only on the dyadic boxes, not as a
joint cutoff on c and w.

We record explicitly the partial summation fact used here. On
rescaling c/C and w/(V/(fd)) to fixed compact positive intervals,
the smooth amplitude has bounded sup, edge variations and mixed
variation all O(L^O(1)), after removing 1/(Y s f). The factors
depending on c alone have this property by |r^i W^(i)(r)|<<1/r
on the support, since there r asymp M a/(s c u). The logarithms
are bounded by O(L); log_+(3X/(c s f d w m_2)) is a function of
log c+log w with derivative of bounded variation. Finally extend
chi linearly between integers. Its first derivative has supremum
O(1/X) and total variation O(1/X) by the two long boxes. Hence
chi(c d w ell)e(-t c d w ell/X) is likewise a function of
log c+log w with first derivative bounded and of total variation
O((1+|t|)^2) on the relevant compact domain (c d w ell~X).
For a function F(x+y), the sum of absolute rectangular differences
over any grid is bounded by the x-length times Var(F'): integrate
F' on each x cell and sum its y differences. Products preserve
these bounds by the difference rule, with cross terms bounded by
the products of the uniform Lipschitz constants here. Two finite
Abel summations therefore charge only a polynomial in L times the
product of the c and w interval maxima. Outside the support of W,
the derivative assertion follows by extending W by zero. These
estimates include the positive-part cutoffs, and apply also to the
one-variable partial summation in section 2.

For large e>E=X^epsilon0 use the trivial c count O(C/e).
In (4) the dual coefficient energy can be multiplied by
gcd(e,d)/e since e|d w, with no enlargement in the large sieve
spacing or length. For each d,
 sum_{e>E} e^(-1) sqrt(gcd(e,d)/e)
  <= E^(-1/4) sum_{l|d} sqrt(l) sum_{l|e} e^(-5/4)
  << E^(-1/4) X^{o(1)}.
This legitimately sums the joint test, including d with many factors.
Combining with (6) and summing C=G/s over small s gives a power
saving.

For e<=E we claim, uniformly over interval cutoffs inside c~C,
the c sum of the first phase in (3) with the c arithmetic weights
and e|c is O(C X^(-rho)) for some rho=rho(delta)>0 independent
of epsilon0 (which will be chosen smaller). Indeed put
 F=|N'|a/(s C u). Then
     X^(delta/2) << V <= O(F),       F << X^2.
The first assertion uses a>=Y>=P, |N'|>=X/2 and P=GUV/X;
the upper uses a<su c on a nonempty interval. Expand mu(c)^2
by l^2|c and the remaining coprimality by divisors p of
s u f m_1 m_2 a. There are X^{o(1)} such p. Terms with
l>X^kappa cost O(C X^(-kappa)+sqrt C). For the others c runs
over multiples of m=lcm(l^2,p,e); any m>X^(delta/4) costs
O(C X^(-delta/4)) per l,p (or has no multiples). For smaller m
the variable c/m has length H=C/m >> X^(delta/4). The ordinary
kth derivative estimate applied to the reciprocal phase on that
variable saves a fixed power of X, uniformly over subintervals.
In detail take k>20/delta, so its kth derivative has size
lambda asymp_k F/H^k << X^-2, and H^k lambda >> X^(delta/2).
The classical van der Corput kth derivative bound (or Heath-Brown's
kth derivative estimate) gives O(H X^-rho1) for some rho1>0;
for very short subintervals use the trivial bound, and for lengths
>=H X^(-delta/(8k)) the kth power times lambda is still a positive
power of X. Choose kappa much smaller than rho1 and delta/4 to
pay the l sum. This proves the c estimate without a hypothesis
on Mobius cancellation. Taking epsilon0<rho/2 pays the e<=E sum.
The w interval maximum is now handled by (4) just as before,
using the fixed coefficient condition e|d w. Summing C over s
completes the proof.

The unsolved part of the large-lcm region includes G U^3 near or
above X, or numerators much smaller than P. The new phase estimate
uses e(N' a/(gu)); one cannot drop it and infer a positive-energy
bound from this argument.
