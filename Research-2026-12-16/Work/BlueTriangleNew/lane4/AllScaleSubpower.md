# All dyadic scales: reducing BOTH cofactors to a subpower range

Paper proof conditional only on RH, for the **completed unrestricted top
square**, using the two RH papers cited below. Not Lean and not a bound
for the remaining square. This strengthens the fixed-power cutoff in
AllScaleSmallDivisors.md. We use that note's clip argument and notation;
the moving-line estimate here is independent of its fixed-epsilon bounds.

Fix k>1. Write L=log(3N), R=(L/log(2L))^(2k/(2k+1)), and write E*
for exp(O_k(R)), with constants allowed to increase. Thus e.g. k=3/2
gives exponent 3/4. All estimates below are uniform for 1<=V<=N,
1/2<theta<=1. Let
 I=integral_{1/2}^theta log(1/x) dx/x,
 rho(u)=zeta(2)^(-1) prod_{p|u} p/(p+1),
 E(N/u;u)=sum_{N/2<us<=theta N,(u,s)=1} mu(s)^2 log(N/(us))/s - I rho(u),
 A_V(n)=sum_{u|n,u<=V} mu(u) E(N/u;u),  B_V=A_N-A_V.
For H_h f(i)=sum_{0<=d<h}(f(i-d)-f(i-h-d)), the claim is
  sum_{2h<=i<=N} |H_h A_V(i)|^2 << h V E*.                             (1)
Consequently for some sufficiently large fixed C_k one may set
  V=N exp(-C_k R)
and replace P by B_V on BOTH sides of the completed top reflection,
including all clips and normalized dyadic layers, for a total difference
O_k(N exp(-R)). Thus only u>V and b=n/u<exp(C_k R) remain, with the
same upper bound for the internal s in E. There is no assumption of
coprimality between the two sides. Constants depend on k; this does not
allow k=1. In particular the retained cofactors are NOT polylogarithmic.

## 1. Uniform moment inputs with a low-height regularization

Set T0=exp(R), alpha=C0/(R^(1/(2k)) log R), sigma=1/2+alpha.
Take C0 sufficiently large in terms of k and N sufficiently large that
0<alpha<1/10. Then N^alpha=E*. We use these primary sources:

* Bui, Florea, Heycock, https://arxiv.org/pdf/2610.27591, Thm 1.3:
  RH gives the dyadic mean of |1/zeta(sigma+it)|^(2k) at most
  O_k(alpha^(-k^2)) for T<=t<=2T and
  C(k)/((log T)^(1/(2k)) log log T)<=alpha=o(1). Theorem 1.4 at
  order one gives |M(x)|<<sqrt(x) exp(O(sqrt(log(3x)))) for the
  summatory Mobius function (we weaken its log-log improvement).
* Soundararajan, https://arxiv.org/pdf/math/0612106, Corollary A:
  under RH every fixed positive even-real moment on Re s=1/2 has
  at most a fixed power of log(3T) as its mean for 0<=t<=T.

For any p>=1 fixed, the latter implies, for 1<=T<=20N^8,
 avg_{|t|<=T}|zeta(sigma+it)|^p <<_p (L/alpha)^O_p(1).                  (2)
Indeed apply Cauchy inversion in the strip [1/2,2] to zeta(z)
exp((z-s)^2)/(z-s), s=sigma+it. The pole at 1 costs O(1), the right
boundary O(1), and the left boundary is bounded by a constant times
alpha^(-1) integral exp(-(y-t)^2)|zeta(1/2+iy)|dy. Jensen and
integration in t prove (2) (split the tails into successive intervals
of length T and use Gaussian decay). We also use (2) on a subinterval
of length comparable to T inside [-T,T].

The issue for inverse moments is that t+tau+v can be tiny even for
three large heights. Use the entire multiplier and the regularized
reciprocal
 chi(z)=pi^(-1/2) integral_{-T0}^{T0} exp((z-iy)^2) dy,
 Z1(z)=(1-chi(z))/zeta(z).
On Re z=sigma, |chi|<<1, and for |Im z|<=T0/2 we have
 |1-chi(z)|<<exp(-T0^2/8)
by completing the whole Gaussian integral. On that low range
 |1/zeta(z)|<=exp(O((1+log T0)/alpha)).
Indeed apply Borel-Caratheodory to log zeta on disks centered at
2+it with outer radius 3/2-alpha/2 and inner radius 3/2-alpha for
|t|>=3. Use polynomial growth for the upper bound on the real part
of log zeta and RH for absence of zeros. For |t|<=3 apply the same
argument to log((z-1)zeta(z)) instead. It follows that for T>=1,
 avg_{|y|<=T} |Z1(sigma+iy)|^(2k) <<_k 1+alpha^(-k^2).                 (3)
Above T0/2 sum the cited dyadic bound, enlarging the last interval
if necessary. The lower shift condition holds for every such dyadic
height by the choice of C0. The low-height regularization cannot simply
be omitted in (3).

We need the complementary multiplier chi/zeta in physical space.
With K(y)=exp(-y^2/4) sin(T0 y)/(pi y), its bilateral Laplace
transform is chi(z) (Gaussian integration). Let
 m0(x)=x^(-1) sum_{n>=1} mu(n) K(log(x/n)), x>0.
Its transform integral m0(x)x^(-z)dx equals chi(z)/zeta(z) for
Re z>1 by absolute convergence. For 0<x<=2N,
                         |m0(x)| << x^(-1/2) E*.                     (4)
Partial summation bounds x |m0(x)| by
 integral |M(x exp(-y)) K'(y)| dy.
The Mertens input gives a bound sqrt(x) exp(O(sqrt L))
times exp(-y/2+O(sqrt(|y|))) there, and the derivative of K is at
most C(T0+T0^2)(1+|y|) exp(-y^2/4), proving (4).

## 2. Two exact smooth endpoint interpolations

For the cutoff u<=V choose a smooth Psi(x) equal to one from zero
through floor(V)+1/4 and zero above floor(V)+3/4, with fixed smooth
transition shape. Thus its values at positive integers are EXACT.
For q=us use a smooth Phi(x) equal to log(N/x) on each included
integer N/2<q<=theta N and zero on all other positive integers.
Take the difference of two transitions of this same kind at theta N
and N/2, times log(N/x). Let the Mellin transforms be
 Psi*(z)=integral_0^infty Psi(x)x^(z-1)dx, and similarly Phi*.
On the lines used below, for arbitrary fixed j,
 |Phi*(w)| <<_j N^Re(w) (1+|Im w|)^(-1)(1+|Im w|/N)^(-j),
 |Psi*(v)| <<_j V^Re(v) (1+|Im v|)^(-1)(1+|Im v|/N)^(-j),               (5)
provided Re v>=1/4 and all real parts are bounded. Use one integration
by parts in log x and then j more when necessary. Also Phi*(0)=I+O(1/N)
by the endpoint transition lengths. No cost proportional to a wide
transition region is allowed.

Write z=sigma+it and J_V(z)=sum_{u<=V} mu(u) E(N/u;u) u^(-z).
Mellin inversion in q of the smooth weight, then shifting w from
Re w=2 to Re w=-1/2+alpha, gives
 J_V(z)=O(sqrt(V)/N)
    + (1/(2 pi i)) integral Phi*(w) zeta(1+w)/zeta(2+2w) Q_w(z+w) dw,  (6)
 Q_w(z+w)=sum_u Psi(u) mu(u) g_w(u) u^(-z-w),
 g_w(u)=prod_{p|u}(1+p^(-1-w))^(-1).
The only crossed residue is Phi*(0)rho(u), yielding the stated error
after centering. In particular 1/zeta(2+2w) is bounded by zeta(1+2alpha)
on the new line, and 1+w=sigma+i tau. For fixed N the u sum here
is finite, and (5) justifies this shift.

The series of mu(u) g_w(u) is D_w(r)/zeta(r), where
 D_w(r)=prod_p (1-p^(-r)/(1+p^(-1-w)))/(1-p^(-r)).
Write its coefficients d_w(l). Uniformly in tau,
 sum_l |d_w(l)|/sqrt(l) << alpha^(-C).                                  (7)
Indeed the local coefficients at positive powers of p equal
1-(1+p^(-1-w))^(-1), of modulus O(p^(-1/2-alpha)), so the product
is bounded by exp(C sum_p p^(-1-alpha)) <= zeta(1+alpha)^C.

Invert Psi in Q_w on Re v=2, so r=z+w+v. Split 1/zeta(r) into
chi(r)/zeta(r) and Z1(r). For the first part Mellin inversion and (4)
give the exact physical expression
 sum_l d_w(l) integral_0^infty m0(x) (lx)^(-z-w) Psi(lx) dx.
Its absolute value is O(E* V^(1/2-2alpha)) by integrating x up to
2V/l and using (7); the exponent at zero -1/2-2alpha is integrable.
For the second part shift to Re v=1/2-alpha, so Re r=sigma, obtaining
 Q_w(z+w)=O(E* V^(1/2-2alpha))
    + (1/(2 pi i)) integral Psi*(v) D_w(z+w+v) Z1(z+w+v) dv.           (8)
There is no pole of the reciprocal in the shift by RH. For each fixed
N the reciprocal has polynomial growth on this closed substrip by
the fixed-distance RH bound (or the usual log-zeta three-circles
argument); chi is bounded on it. This justifies the shift with (5)
before using any estimates with constants required to be uniform in N.

## 3. Simultaneous averaging, not a pointwise inverse-zeta bound

For 1<=T<=N^8 we claim
  avg_{|t|<=T} |zeta(z) J_V(z)|^2 << (V/N) E*.                           (9)
Inserting the error term of (8) into (6) costs at most
 E* N^(-1/2+alpha) V^(1/2-2alpha)
before the outside zeta factor. This uses (5), (2) on dyadic tau
intervals, and the absolutely convergent Gaussian-free tails of (5)
with polynomial zeta growth. The residue error in (6) is smaller
than the target norm as well.

For the double integral in (6),(8), split tau=Im w and y=Im v
dyadically in absolute value, with a unit box around zero. Denote
their lengths up to constant factors by W,D>=1. For W,D<=N^8,
Jensen/Cauchy on the two normalized boxes and the L2 norm in t
reduce each box, after the scalar factors in (5),(7), to bounding
 avg_{t,tau,y} |zeta(sigma+it) zeta(sigma+i tau)
                       Z1(sigma+i(t+tau+y))|^2.
Use Holder with conjugates k and k/(k-1). The positive moments
separate in t,tau and are bounded by (2). For the negative moment
integrate in the LONGEST of the three variables, the other two fixed.
The sum of heights lies in [-6P,6P], P=max(T,W,D); the normalized
interval has length comparable to P and density O(1/P), so (3)
applies even at complete cancellation of the three heights.
This costs only powers of L and 1/alpha. The total scalar outside
is N^(-1/2+alpha) V^(1/2-alpha) times such powers. There are O(L^2)
boxes. For max(W,D)>N^8 use the same negative-moment argument, and
bound the positive zeta factors by O((1+P)^2) each by Euler summation.
The decay in (5), e.g. j=20, sums these boxes with room. By Minkowski
this proves (9).

## 4. Physical estimate and true reflection

In the summatory function of A_V subtract J_V(1)x; the remaining
function is the inverse Mellin transform of zeta(z)J_V(z)/z on
Re z=sigma, with kernel x^z. As in AllScaleSmallDivisors.md, this
follows by testing against compact smooth functions before shifting,
and then using Plancherel. For |t|>N^8, |J_V(z)|<=C sqrt(V) since E
is bounded. Corollary A and the same Gaussian Cauchy estimate as (2)
give the dyadic mean of |zeta(z)|^2 there at most
 O(alpha^(-2) log^C(3+|t|)), with |t| interpreted as the box height.
Thus the remote squared norm with t^(-2) weight is
 O(V alpha^(-2) N^(-8) L^C).

For Z=N+1, T=Z/h, (9) and the tail just established give
 integral_{|t|<=T} |zeta(z)J_V(z)|^2 dt << (V/N) T E*,
 integral_{|t|>T} |zeta(z)J_V(z)|^2/t^2 dt << (V/N) E*/T.
Mellin Plancherel estimates the ordinary derivative on [0,Z] of
the low part in squared norm by Z^(2sigma-1) times the first bound,
and the high part there by Z^(2sigma+1) times the second. The Haar
second difference cancels the subtracted linear term, costs at most
4h^2 times the low derivative energy and 16 times the high energy,
and is constant on each interval [i,i+1). Since Z^(2alpha)=E* this
proves (1).

Finally P=D0+A_N, where D0(n)=I/zeta(2) prod_{p|n} 1/(p+1).
The total absolute mass of D0 through N is O(E*): insert (N/n)^beta
with beta=1/sqrt(L), extend to infinity and use
 sum_p 1/((p+1)(p^beta-1)) << 1/beta
by p^beta-1>=beta log p and sum_p 1/(p log p)<infinity
(the latter follows by dyadic Chebyshev). Thus the Haar norm of D0
is O(sqrt(h) E*). Cauchy on the two clipped reflected mixed terms
as in AllScaleSmallDivisors.md costs O(h sqrt(N V) E*) before
division by h. The dyadic sum, the three fixed translates and the
convex endpoint average therefore cost O(sqrt(N V) E*). Choosing
C_k large enough proves the claimed cutoff. This is a genuine
subpower range reduction, not a logarithmic bound for B_V.

