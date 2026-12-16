# The zero Ramanujan channel on the coprime top box

Paper bounds, under ordinary RH. This concerns the zero channel in the
**smooth determinant completion**, not the zero shift in the separate
hard-block argument. No bound for the full unsmoothed triangle or for
other channels is claimed.

## 1. Actual normalization

Let I_q,I_r be intervals in (N/2,N], e.g. (N/2,N-Dtop], and let
 b_v=mu(v) log(N/v)/v on these intervals.
This is exactly trueCoeff N v (BlueEndpoint.endpoint_coeff, since only
v itself is a multiple below the cutoff). Put 12h<=N, h>=1 integral,
M in {N,N-h,N-2h}, Y>=2h. Put eta(d)=1 on 0<=d<h, -1 on h<=d<2h,
zero elsewhere, d integral. Let W be a fixed smooth compactly supported
function and V=W-hat with e(-x xi) convention. Constants may depend on W.
For A=M-d-d', B=i-d, and (q,r)=1, inverse qbar modulo r, completing
the signed determinant D=sj after detecting (D,q)=1 gives the channel
 k=0: sum_{s|q} mu(s) q/(sN) V(-B/N) c_r(A s qbar)
       = phi(q)/N V(-B/N) c_r(A).                                    (1)
Indeed s qbar is a unit mod r, so it permutes the reduced residues.
In particular this is c_r(A), NOT c_r(0), and the inverse is absent.
Here c_r(A)=sum_{a|r,a|A} a mu(r/a), obtained by inserting the Mobius
formula for coprimality in the defining additive sum.

For each i put
 F_i(n)=h^(-1) sum_{d,d':M-d-d'=n} eta(d)eta(d') V((d-i)/N).
We estimate the entire zero channel **after division by h**:
 Z = (1/N) sum_{Y<i<M-Y} sum_{q in I_q, r in I_r, (q,r)=1}
              mu(q) phi(q)/q log(N/q) b_r sum_n F_i(n)c_r(n).         (2)
The same bounds hold after any convex averaging in Y as in smoothX,
and for fixed linear combinations of the three M choices. For Z(<=D)
restrict only the divisor a in c_r to a<=D; this is NOT r<=D. For
every epsilon>0, uniformly in these intervals and parameters,
 |Z|       <<_eps N^eps min(h sqrt(N),N),                             (3)
 |Z(<=D)|  <<_eps N^(1+eps) sqrt(D/h),    1<=D<=h.                    (4)
In particular for fixed delta>0 all h<=N^(1/2-delta), and also the
a<=h N^(-delta) portion at every larger h, together have a power
saving even after summing dyadic scales. The full estimate N^(1+eps)
when h>=sqrt N is NOT the required O(N log^2 N).

## 2. Uniform Mobius inputs

We give details to specify the analytic input and uniformity. Under RH,
for each fixed beta>0, eta0>0, on Re s>=1/2+beta and |Im s|>=3,
 |zeta(s)|+|1/zeta(s)| << (2+|Im s|)^eta0.                             (5)
For completeness it suffices to take 0<beta<1/4. At large height t
choose the analytic log of zeta in the disk about 2+it of radius
3/2-beta/4, fixing its value at the center by the Euler product. The disk
is zero- and pole-free by RH. The real part is O(log |t|) from above
by the polynomial zeta bound there (truncate Euler summation at
floor(|t|), bounding the remainder by O(|s| |t|^(-Re s))).
Borel-Caratheodory gives |log zeta|=O_beta(log |t|) at radius
3/2-beta/2, while radius 1/2 gives O(1) by absolute convergence.
Hadamard three circles at radius 3/2-beta yields O_beta(log^c |t|)
for some c<1. Exponentiating proves (5); the larger real parts follow
from the Euler product. At bounded heights the reciprocal extends
through s=1. At s=it the functional equation and (5) on Re s=1 give
 |zeta(it)| <<_eps (2+|t|)^(1/2+eps),                                 (6)
using continuity at small t.

For R<=N^3, g either 1 or phi(n)/n as a function of n, X<=N, we use
 sum_{n<=X,(n,R)=1} mu(n) g(n)n^(-it)
       <<_eps X^(1/2) (N(2+|t|))^eps.                                 (7)
The series is 1/zeta(s) times the correction product
 product_{p|R}(1-p^(-s))^(-1)
 times product_{p not dividing R}(1-g(p)p^(-s))/(1-p^(-s)).
For sigma>=1/2+beta the second factor is absolutely bounded since
1-g(p)<=1/p. The first is O_eps(R^eps) by bounding each sufficiently
large local factor by p^eps and absorbing finitely many others.
Apply truncated Perron to the shifted series at x=floor(X)+1/2,
initial line 1+1/log(2N) and height N^4. The error is O(N log(2N)/N^4):
indeed the summands are bounded by (x/n)^c min(1,1/(N^4|log(x/n)|)),
using half-integer spacing near x and absolute convergence away from x.
Shift to 1/2+beta; there are no poles. By (5) with a sufficiently small
exponent both horizontals cost O_eps(N (N(2+|t|))^eps /N^4) and the
vertical costs O_eps(x^(1/2+beta)(N(2+|t|))^eps log N). Taking the
auxiliary exponents smaller proves (7) for X>=1, with the empty case
trivial. For comparison, an original reference for the untwisted
ordinary RH Mertens bound is Balazard-de Roton,
https://arxiv.org/pdf/0810.3587 , first theorem. The twisted version
used here was derived above, not inferred from a pointwise untwisted
bound by cost-free partial summation.

For the first estimate in (3), sum q first for fixed r. By (7) with
R=r and partial summation of log(N/q) this costs O_eps(N^(1/2+eps)).
For 1<=n<=N,
 sum_{r in I_r} |b_r c_r(n)| <= C sum_{a|n} sum_{N/(2a)<t<=N/a} 1/t
                              << tau(n) <<_eps N^eps.
Now sum |F_i(n)| << h, and the i sum cancels 1/N. This proves the
short-scale bound even with arbitrary restrictions on the divisor a
that do not alter the q interval.

## 3. Exact Haar interpolation and the pole

Extend F_i from integers by linear interpolation, zero outside its
support. Then supp F_i is inside [N/2,N+1], of length O(h),
 ||F_i||_infty <<1,     integral F_i(x) dx = sum_n F_i(n)=0,             (8)
the last equality by summing eta(d') first. Moreover the first
derivative has total variation O(1/h), since the second difference of
the discrete convolution is the convolution of the first differences
of eta and eta(d)V((d-i)/N), each of l1 norm O(1), divided by h.
Thus for the Mellin transform P_i(s)=integral F_i(x)x^(s-1) dx,
 P_i(1)=0,
 |P_i(sigma+iv)| << N^sigma (h/N) (1+|v|h/N)^(-2)                      (9)
uniformly for 0<=sigma<=2. Indeed integrate by parts twice in log x,
using the finite measure second derivative, or use the trivial bound
for |v|<=N/h. This interpolation is exact at every integer ax; the
vanishing integral is exact, not an approximation by a discrete mean.

Write r=a t. In b_r a mu(r/a) the coefficient is
 mu(a) mu(t)^2 1_{(a,t)=1} log(N/(at))/t.
After requiring (q,t)=1 expand 1_{(q,a)=1}=sum_{u|q,u|a} mu(u).
Put q=u v, a=u w. Nonzero contributions require (u,t)=1,
(v,ut)=(w,ut)=1 and u squarefree. The factors mu(q),mu(a) then
separate, as does phi(q)/q. For fixed t,u the v sum with q in I_q
is O_eps(sqrt(N/u) N^eps) by (7) and partial summation. The w sum
apart from unit scalar factors and the outside 1/t is
 sum_{uwt in I_r, uw<=D, (w,ut)=1} mu(w) log(N/(uwt)) sum_{x>=1} F_i(uwx),
where D=N for (3). By Mellin inversion it equals
 (1/2pi i) integral P_i(s) zeta(s) u^(-s)
     sum_{w as above} mu(w) log(N/(uwt)) w^(-s) ds.                   (10)
Start on Re s=2; the zeta pole at 1 is removed by (8). For
A=N/t, all w in question are comparable to A/u, and (7) with partial
summation makes the last sum times u^(-s) at most
 C_eps A^(1/2-sigma) u^(-1/2) (N(2+|Im s|))^eps.
The cut uw<=D just intersects an interval; no smooth endpoint is assumed.

## 4. Shift the contour

For the full estimate shift (10) to sigma=1/2+beta. By (5),(9) it
costs O_eps(N^(1/2+eps)/sqrt(u)), since the integral of
(h/N)(1+|v|h/N)^(-2)(2+|v|)^eta0 is O_eta0((N/h)^eta0) for eta0<1.
For (4) use sigma=0, where (6),(9) give
 O_eps(N^eps sqrt(A/u) sqrt(N/h)).
All contour shifts are justified by (9) and the polynomial vertical
bound for zeta on 0<=sigma<=2 (for example the convexity bound from
the functional equation, or Euler summation with one extra term);
the finite Dirichlet polynomial is bounded in height for fixed N.
For a nonempty interval in (4), A<2D. Multiplying by the v sum,
summing 1/u and 1/t harmonically, and taking smaller auxiliary
exponents yields (3),(4). No lower bound for a nonzero frequency
was substituted into the zero mode. Contributions from small reduced
denominators, common factors of q,r, and k!=0 remain separate.

