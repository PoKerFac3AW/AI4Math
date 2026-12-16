# Opposite orientations of the real zeta-modulus formula

Paper theorem under ordinary RH; no GRH, no almost-all exception.
Use EulerModulus.md (1),(3),(4), with K,L,Y,T,w,b,W defined there.
Use b, not its hard upper truncation b0. Define
  p(t)=(1+exp(-t))^(-1),  m(t)=p(-t),  p(t)+m(t)=1.
This is a smooth partition of orientations (width one at zero), NOT
the discontinuous sign projection. Write J_{ij} for J(b) with extra
factor i(t)j(s), i,j in {p,m}. Then
  |J_{pm}| + |J_{mp}| <<_w K (log L)^2,                                  (1)
and consequently for each sufficiently large K the original triangle is
  2 Re J_{pp} + O_w(K L^2).                                              (2)
This controls the opposite orientations over the entire window. Using
only the uniform majorant for b on a bounded square would cost order
K^(3/2) L^4. The cancellation here uses the actual centered Euler
spectrum. It does not estimate J_pp.

## 1. Kernel and tail

Write W=K^2 exp(i(t+s)log K) D(t,s). For 0<=Im t,Im s<=3/4,
D is holomorphic on a neighborhood, as are p(t),m(s); take a=1+it,
c=1+is. Stirling in the ratio Gamma(a)Gamma(c)/Gamma(1+a+c)
gives the exponential
  exp(-pi(|r|+|v|-|r+v|)/2),   r=Re t, v=Re s.
The logistic factors cost O(exp(-max(0,-r)-max(0,v))). Together these
decay exponentially in the SMALLER of |r|,|v|, not necessarily the larger.
On the common horizontal line Im t=Im s=alpha, 0<=alpha<=3/4, for
|r|>=2(1+|v|), M<=|r|<=2M, we have, for j up to 4,
  |partial_r^j [p(t)m(s)D(t,s)]|
    <<_j M^(-2+alpha-j) (L+log(2M))^2 exp(-c0 |v|),                        (3)
where c0>0 is numerical. Indeed for |v|<=M^(1/3), Stirling on
Gamma(a)/Gamma(a+1+c) gives a^(-1-c) times a bounded factor.
Each r derivative costs O((1+|v|)^C/M) from the digamma difference
psi(a)-psi(a+1+c) and its derivatives; this follows also by integrating
the next polygamma along the straight segment. The factors from the
two parameter derivatives defining W are
  (log K+psi(a)-psi(1+a+c))(log K+psi(c)-psi(1+a+c))-psi'(1+a+c).
These satisfy the same derivative rule with the displayed logarithms.
Polynomial losses in v are absorbed by the exponential. For larger v
the exponential absorbs arbitrary powers of M, also when |r|,|v| are
comparable, by the preceding joint exponential formula and ordinary
Stirling with polynomial losses. The interchanged estimate holds with
s as large variable, including the reflected signs. The joint compact
region has bounds O_j(L^2). In particular an M shell selected by a smooth
dyadic partition in the larger variable has the same bounds after
cutoffs; smooth cones can overlap at comparable size.

One may remove w(t/T)w(s/T) and integrate on the full real plane with
error O_w(K). Indeed EulerModulus §1 gives for all real t
  |b(t)| << K^(-1/4) (L+log(2+|t|))^2/L
by exactly the same partial summation starting at Y. On each shell use
(3) at alpha=0 and |1-w(t/T)w(s/T)|<<min(1,(M/T)^2).
This costs in total
  << K^(3/2) L^(-2) sum_{M dyadic>=1}
     M^(-1) (L+log(2M))^6 min(1,(M/T)^2)
  << K^(3/2) L^4/T << K.
The bounded core is included at M=1.

## 2. Two analytic contours, before any dyadic partition

In (4) of EulerModulus truncate the physical integrals at a finite
upper limit B>=2K and expand both cosines into signs epsilon,eta=+/-1.
The exponential phases in the kernel are now exp(i(tu+sv)) with
  u=log K+epsilon log x,   v=log K+eta log y.
The measures on x,y are dM(x)/(x log x),dM(y)/(y log y) from that
note (M as a measure is distinct from a shell size). The truncated
transforms have the same bounds used for b, uniformly in B, by subtracting
the upper tail, so converge in the full integral by dominated convergence.
This order of operations never shifts a meromorphic zeta function.

Split the kernel analytically into two parts, using H=L^12,
  P(t)=(1+(t/H)^2)^(-2),  P(t)P(s)  and  1-P(t)P(s).
Also partition each physical measure smoothly at K: the lower cutoff
is 1 through K and 0 from 2K, with derivative O(1/K), and the upper
cutoff is its complement. Write alpha=1/2+1/log L for the first analytic
multiplier, alpha=3/4 for the second. Shift each line independently to
height alpha for its lower physical part, to 0 for its upper part. Call
the resulting heights a1,a2. K is sufficiently large. No poles are crossed; the same
Stirling bounds with the smaller-variable exponential give convergent
horizontal integrals and vanishing vertical edges, since the large
variable has exponent at most -5/4. For unequal imaginary parts the
power of the larger variable is -2 plus the imaginary part of the
smaller, hence still at most -5/4. The physical truncation makes all
contour operations legitimate before B tends to infinity.

Only NOW use smooth dyadic partitions on the shifted lines. Suppose
the larger real frequency r has size M, including the bounded core.
The first multiplier costs h_M=min(1,(H/M)^4), the second costs
h_M=min(1,(M/H)^2), also after j scaled r derivatives for j<=4.
For the inverse integral on this piece write the kernel as
  K^2 exp(-a1 u-a2 v) A_M(u,v).
By (3) and integration by parts in r, for i,j=0,1,
  |partial_u^i partial_v^j A_M(u,v)|
   << h_M (L+log(2M))^2 M^(-1+alpha+i) (1+M|u|)^(-3).                     (4)
Indeed multiplication by the smaller frequency or its fixed imaginary
part is harmless against the exponential; the r integral has length
O(M). For the opposite cone exchange u,v. The displayed estimate is
uniform in the signs and in the physical truncation; in (4) the true
power -1+a2+i was majorized using a2<=alpha.

## 3. Actual cancellation in each physical variable

Let F(x)=M((Y,x]) for x>=Y. For X>=Y,
  sup_[X,2X] |F| << sqrt X log^2(2X),
  ||F||_{L2[X,2X]} << X + sqrt(XY) L^2.                                  (5)
The first is RH. For the second, use Cramer's RH result for psi(x)-x
(Goldston-Yang https://arxiv.org/pdf/1601.06902 Lemma 6 (6.3)),
the pointwise O(sqrt Y L^2) lower endpoint, and O(sqrt X) for the
excluded powers by Chebyshev. No moving short-interval estimate is
assumed.

Integrate by parts in x and y against F, using the physical factors
1/(x log x) and 1/(y log y). There is no lower endpoint; upper boundary
terms tend to zero as B tends to infinity since alpha<1. For the sign
u=log(Kx) the exponential is even smaller than for u=log(K/x), and
|log(Kx)|>=|log(K/x)|. Thus, after the K^2 and the constant in (4),
the large-frequency variable costs at most
  M D_M(alpha),   D_M(alpha)=integral_Y^infty
    |F(x)| min((x/K)^alpha,1) (1+M|log(K/x)|)^(-3) dx/(x^2 log x).
Here the lower cutoff confines x<=2K, the upper to x>=K, so the
minimum is valid up to an absolute constant; differentiating the cutoff
also costs O(1/x). The smaller variable costs D_*(alpha), the same
integral without the localization. The bound is summable as shown
below, so passing to B=infinity can also be done after summation: for
fixed K the boundary terms in B are bounded by O(log B/sqrt B) times
the same kernel bounds with the relevant derivative omitted. For
the larger variable at B>=2K one also retains (1+M log 2)^(-3).

Put delta=alpha-1/2. Then for both choices of alpha,
  D_*(alpha) << 1/(sqrt K L delta),
  D_M(alpha) << 1/(sqrt K L) [M^(-1/2)+M^(-3)/delta].                    (6)
Indeed on Y<=X<=K dyadic, Cauchy and (5) bound the unlocalized
contribution, apart from 1/(sqrt K L), by
  O((X/K)^delta (1+sqrt(Y/X)L^2)).
The second term is negligible on summation since
L^2 (Y/K)^delta=o(1) and delta<=1/4. For X>=K sum the geometric
factor sqrt(K/X) instead. Outside [K/2,2K] the localization costs
O(M^(-3)); inside, Cauchy with (5) gains M^(-1/2) from the squared
integral of the weight in dx/K. Alternatively by the supremum in (5),
  D_M(3/4) << L/(sqrt K M),                                               (7)
using its L1 localization on [K/2,2K] and (6)'s outer calculation.

For the first multiplier, (4),(6) bound the sum by
  << K (log L) sum_M min(1,(H/M)^4) (1+log(2M)/L)^2
                   [M^(1/log L)+(log L) M^(alpha-3)]
  << K (log L)^2,
since H^(1/log L)=exp(12). For the second, use (7) for the larger
variable and (6) for the other. The cost is
  << K L^2 sum_M min(1,(M/H)^2) (1+log(2M)/L)^2 M^(-1/4)
  << K L^2 H^(-1/4) << K.
All sums here are dyadic, from M=1. This proves (1), and (2) follows
from simultaneous reflection and EulerModulus (3). Only equal smooth
orientations remain. In that case the joint exponential from Stirling
no longer controls the smaller frequency, so (4) cannot be reused.

