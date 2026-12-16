# Adaptive cancellation on the true moderate annulus, at fixed center

Paper theorem under ordinary RH. Use exactly D, B and the additive variable
u=(x+y-K)/H of lane5/OddRadialTrace, with B(x/K) fixed, real and uniformly
smooth. Write t=log H, 0<=a<=t<=b<=log K and L=1+log K. Set
  A_t(P) = integral B(x/K) P((x+y-K)exp(-t)) dD(x)dD(y).
Take a family of odd real smooth annulus profiles supported on
c<=|u|<=C (0<c<C fixed), bounded in every fixed derivative. Define
  m(P)=integral_0^infty P(u) du/u .
No K-averaging and no growth of annulus width is used.

**Adaptive zero-moment theorem.** If m(P_i)=0, set
  R_i(u)=integral_u^infty P_i(v)dv/v  (u>0), extended oddly, R_i(0)=0,
  Z_i(t)=A_t(R_i).
Take any finite number of these profiles, even growing with K. At each t
choose any measurable i(t) maximizing Z_i(t), with no charge for switching.
For every measurable real f with |f|<=1,
  | integral_a^b f(max_i Z_i(t)) A_t(P_{i(t)}) dt |
       << K log^2(2K exp(-a)).                                       (1)
The same result holds for the minimum or any fixed order statistic. In
particular one may keep only those scales where the selected signed
primitive exceeds an arbitrary threshold, or belongs to any prescribed
Borel set. The test is actual signed prime correlation on J comparable to
H. A per-scale magnitude estimate alone would lose up to an extra log K.

Proof. The zero moment makes R_i identically zero near zero, with uniform
smooth seminorms and the same annular support. OddRadialTrace (3), at
V=K exp(-t), gives |Z_i(t)| << K log^2(2K exp(-t)). Differentiation
under the finite measures gives Z_i'(t)=A_t(P_i), by -u R_i'(u)=P_i(u).
For any of the stated selections, Z(t)=Z_{i(t)}(t) is Lipschitz as an
order statistic of a finite family of Lipschitz functions. Its derivative
equals Z_{i(t)}'(t) almost everywhere: ties with unequal derivatives are
isolated zeros of some Z_i-Z_j, a null set. Hence the integral in (1)
is F(Z(b))-F(Z(a)), F(s)=integral_0^s f(v)dv. For general bounded Borel
f, this chain rule follows first for continuous f, then for bounded Borel
f by the bounded monotone class theorem applied to both integrals. It
applies to Lebesgue representatives by the same identity for indicators
of null sets, or by applying the one-dimensional area formula to |Z'|.
Take Borel representatives, or interpret products modulo |Z'|dt.
The endpoint bounds prove (1) uniformly in the family size.

**Nonzero moment: one-sided switching.** Fix P_0 of moment 1 and arbitrary
other profiles P_i of moment 1. Now use the preceding R_i, Z_i for the
differences P_i-P_0. For *any* piecewise constant choice i(t) with finitely
many switches at s, one has
  integral_a^b A_t(P_0)dt
   <= integral_a^b A_t(P_{i(t)})dt + O(K log^2(2K exp(-a)))
      + sum_s max(0, Z_{i(s+)}(s)-Z_{i(s-)}(s)).                       (2)
Thus downward switches are free for an upper bound, upward switches for
a lower bound. Indeed integrate Z_i' between consecutive switches and
retain both exterior endpoints. No absolute total variation of the choice
is required. A maximum/minimum primitive selector gives two-sided transfer
by (1) even with infinitely many switches. For example, alternative
profiles can be restricted to nested narrower subannuli inside a common
fixed moderate annulus as long as their derivative bounds are uniform.

For the unmasked case, integrating P_0((x+y-K)/H) against dH/H from 1 to
K gives sign(x+y-K) away from the bottom and top transition regions. The
bottom discrepancy costs O(KL) by Cauchy on O(1) lattice diagonals and
Chebyshev, plus O(K) for density and mixed terms. The top discrepancy is
a smooth function of (x+y-K)/K vanishing near zero, of cost O(K) by the
same estimate at V=1. More explicitly, at r=x+y-K nonzero the integral
is sgn(r) times integral from |r|/K to |r| of P_0(v)dv/v; at r=0 it is
zero. Thus (2) concerns the very same signed additive trace. It does NOT
prove that a path with small selected integral and affordable upward
switches always exists. In particular minimizing the instantaneous A_t
instead of selecting by the primitive Z_i does not justify dropping the
switch cost. No zero-moment test alone bounds the nonzero-moment mode.
