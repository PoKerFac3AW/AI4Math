# Sharpness of the left-line norm as a general stability criterion

Paper companion to BlueEulerStability. The perturbations here are
general Dirichlet coefficients, not generalized Euler products.
Write sigma=1/2-delta, 0<delta<1/2, and f=Lambda-1. For every
epsilon>0 the mean-square hypothesis in BlueEulerStability fails
as a sufficient criterion if either

 (a) log^2(2T) is relaxed to log^(2+epsilon)(2T), or
 (b) T^(1+2 delta) is relaxed to T^(1+2 delta+epsilon).

In (a) the coefficients can be bounded by O(log n) with an
appropriate separate construction below, and in (b) they can
even be o(1) and satisfy the full-scale increment bound (7)
below. All examples have analytic continuation and polynomial
growth throughout the required strip. The claims concern the
difference of the two triangles and do not assume a solution
for f.

## 1. One general block construction

For a sufficiently rapidly increasing sequence of even integers
X (say X_next>=exp X), L=log X, choose q with 1<<q<<X, q=o(X),
and amplitude B>0. Put w a fixed smooth nonnegative bump supported
in (.49,.51), positive at .5, and set
 a_X(n)=B w(n/X) cos(2 pi q(n/X-1/2)+pi/4).
Take a(n)=sum_X r_X a_X(n) with r_X in {-1,0,1}. We use either

 (a) q=X/L^b,  B=L,  b=epsilon/(2+4 delta);
 (b) q=X^alpha, B=sqrt(q/X) L^2, with
     2 delta/(2 delta+epsilon) < alpha < 1.

One may decrease epsilon below one first. In case (b) we will
replace L^2 by L in a lacunary variant in section 3 to preserve
the increment bound. In either displayed case the quadratic
coefficient of the sharp triangle at X in r_X has size
       (c+o(1)) B^2 X^2/q,  c>0.                                (3)
Here is a discrete justification even for q=X/L^b. For l=m+n
put W_l=sum_m w(m/X)w((l-m)/X). These weights have size O(X),
first differences O(1) and sum of absolute second differences O(1)
by the smooth product. The cosine difference in the product
formula contributes O_j(B^2 X^2 q^-j) for every fixed j, by
summation by parts j times in m at fixed l, since 2q/X=o(1).
The sum cosine part is
  (B^2/2) sum_{h>=0} W_{X-h} sin(2 pi q h/X).
With z=exp(2 pi i q/X), twice differencing the generating sum gives
  sum_{h>=0} W_{X-h} z^h=W_X/(1-z)+O(|1-z|^-2).
Since Im(1/(1-z))=(1/2)cot(pi q/X) and W_X/X tends to
int w(x)w(1-x) dx>0, (3) follows. Choose r_X by the second
difference to maximize |S_{f+a}(X)-S_f(X)| among the three
options. Prior blocks only affect lower-degree terms; later
blocks cannot contribute. This gives a lower bound of order
X L^(2+b) in (a) and X L^4 in (b).

## 2. Verification of the analytic hypotheses

Write F_X(s)=sum a_X(n)n^-s. For |t|<=c0 q and sigma<=u<=2
with c0>0 a sufficiently small fixed constant, we have
     |F_X(u+it)| <<_j B X^(1-u) q^-j.                            (4)
Indeed apply Poisson to the smooth n/X variable, factoring
X^(-it) out. The zero frequency phases are plus or minus
2 pi q x minus t log x and have derivative bounded below in
modulus by c q; the nonzero translates have derivative bounded
below by c |k| X since q=o(X). Repeated integration by parts
gives the stated bound after summing the translates. Thus the
series of blocks converges locally uniformly, with polynomial
growth in the strip by trivial summation for q<=|t|/c0, as
q>=X^c for some fixed c>0. Absolute convergence at 2 is clear.

By the ordinary Dirichlet polynomial mean value bound, uniformly
for T>=c0 q/2,
 int_{T<=|t|<=2T}|F_X(sigma+it)|^2 dt
                 << (T+X) B^2 X^(2 delta).                       (5)
For example expanding directly, the off-diagonal kernel is a
difference of two Hilbert sums in log n, with spacing >>1/X.
In case (a), for T>=c0 q/2 the right side is bounded by
 C T^(1+2 delta) log^(2+epsilon)(2T)
since (X/T)^(1+2 delta) <= C L^(epsilon/2) when X>=T.
In case (b) it is O(T^(1+2 delta+epsilon)), since
  B^2 X^(1+2 delta) = q X^(2 delta) L^4
       << q^(1+2 delta+epsilon)
by the strict condition on alpha. For X<T, in both cases use
(T+X)<=2T and B<=L^2, with the sharper B=L in (a).
After taking square roots sum by Minkowski. All X<=T cost at
most the largest such bound times a constant, by geometric
spacing and delta>0; at most one remaining X>T has q<=2T/c0
for large T, and the rest are summable by (4). This proves
both sharpness assertions.

## 3. Retaining the RH-type window upper bound in (b)

Choose alpha<beta<1 with alpha as above and now take all
q=4^i between X^alpha and X^beta with amplitude
      B_q=sqrt(q/X) L.
Sum these packets inside the same block with the same scalar
choice r_X. The diagonal terms of (3) contribute >> X L^3.
The cross terms are negligible by repeated differencing in m
at fixed l: both |q-r| and q+r are comparable to max(q,r)
for distinct packets. Thus the second difference still gives
       |S_{f+a}(X)-S_f(X)| >> X L^3                              (6)
infinitely often. The bound (4) and the same proof of (5)
apply termwise: at most O(log X) packets are paid per block,
which the strict power margin absorbs. For X<T one can also
use sum B_q << X^(-(1-beta)/2) L and (5) directly.
For any interval of length 1<=h<=X, partial summation of
each cosine gives the block bound
   << L sum_q sqrt(q/X) min(h,X/q)
   <<_alpha sqrt(h) (1+log(X/h)).
Indeed split geometrically at q=X/h; when X/h<X^(alpha/2)
use the extra X^(-alpha/4) saving as in BlueNearPrimeWindows.
Combining separated blocks gives, for every interval I in
[1,M] of length 1<=h<=M,
       |sum_{n in I} a(n)| << sqrt(h)(1+log(M/h)).              (7)
In particular the RH window upper bound can coexist with an
arbitrarily small power relaxation of (1) in BlueEulerStability
and with the sharp-triangle failure (6).

