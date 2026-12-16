# Only the modulus on Re s=1: a deterministic centered Euler-tail formula

Paper theorem under ordinary RH, for each sufficiently large integer K.
This is a reduction for the true signed triangle, not a proof that it
satisfies the final bound. No zero-spacing or independence assumption.
Put L=1+log K, Y=sqrt K, T=K/L^2. Use an even real C-infinity function
w supported in [-1,1], w(0)=1. Write
  b(t)=log |zeta(1+it)| + sum_{p<=Y} log |1-p^(-1-it)|
            - integral_Y^infty cos(t log x) dx/(x log x),                (1)
where the separate terms are for t nonzero; use the continuous limit
of the combination at zero. Equivalently use the finite real function
  b0(t)=sum_{Y<p<=K} cos(t log p)/p
            - integral_Y^K cos(t log x) dx/(x log x).                     (2)
For z=b OR b0 define the signed statistic
  J(z)=pi^(-2) integral_{-T}^T integral_{-T}^T
        z(t) z(s) w(t/T) w(s/T) W(t,s) dt ds,
  W(t,s)=partial_a partial_c [K^(a+c) Gamma(a) Gamma(c)/Gamma(1+a+c)]
             at a=1+it, c=1+is.
Then with Lambda(1)=0,
  sum_{m+n<=K; m,n>=1} (Lambda(m)-1)(Lambda(n)-1)
      = J(z) + O_w(K L^2).                                                (3)
The statistic is real by simultaneous reflection. The kernel is not
positive. In particular (3) makes the two choices interchangeable at
the stated tolerance without a pointwise replacement under absolute
values. No values of arg zeta, nor zeta outside the finite t window,
are needed in (1). Only the explicit small Euler factors are removed.

## 1. The center and the height-uniform arithmetic input

Let M on x>Y be
  dM(x) = sum_{p>Y, j>=1} log p delta_{p^j}(dx) - dx.
At x<=K this contains only primes since p>sqrt K. Let M0 be its
restriction to Y<x<=K. Under RH,
  b(t)=integral_{x>Y} cos(t log x) dM(x)/(x log x),                       (4)
and b0 has the same expression for M0. In fact M((Y,x]) is
O(sqrt x log^2(2x)): subtract the classical RH bound for psi at the
endpoints, and the prime powers with base <=Y but value >Y have total
weight O(sqrt x) by Chebyshev. This proves local uniform convergence
of (4) by parts. First work at 1+epsilon+it, multiplying both measures
by x^(-epsilon); the Euler logarithm is absolutely convergent and each
prime power has coefficient log p/(p^j log(p^j)). Now pass to the limit
in the difference using the preceding bound. For t nonzero the integral
in (1) converges by Dirichlet; (4) defines the removable difference at
zero. Dropping the real integral or evaluating the pole separately
would not be valid.

A useful benchmark, uniform in |t|<=T, is
   |b(t)|+|b0(t)| << K^(-1/4) L,   |b(t)-b0(t)| << K^(-1/2) L.           (5)
Here are details so the twists are not bounded by naive partial summation.
For x>=Y, the twisted RH estimate
   sum_{n<=x} Lambda(n)n^(-it) - integral_1^x v^(-it) dv
         << sqrt x log^2(2x(2+|t|))
follows by the smooth explicit formula in lane5/Zeta23FiniteArc.md (2).
Use a fixed smooth cutoff vanishing below 2 and one above 3, and a
smooth upper cutoff equal to 1 through x and 0 from x+sqrt x. Removing
the smoothing costs O(sqrt x log(2x)). At a zero 1/2+i gamma the integral
is bounded by C sqrt x min(1,1/|gamma-t|,sqrt x/|gamma-t|^2),
using zero, one or two integrations by parts in log v. Indeed the L1
norms in log v of the first two derivatives of v^(1/2) times the
cutoffs are O(sqrt x) and O(x), respectively (derivatives apply to
the entire amplitude). The unit zero count up to distance sqrt x and
the convergent inverse-square tail give the stated bound. The rational
correction to the explicit formula is bounded on this support.
Subtract at Y, remove the O(sqrt x) excluded powers and apply partial
summation with 1/(x log x). For the tail beyond K subtract instead at K.
Since x>=Y and |t|<=K, log(2x(2+|t|))<<log(2x), proving (5).

For (3) first discard all indices <=Y in the original triangle: the
cross with the whole sequence costs O(Y sqrt K L^2) by RH and Chebyshev,
and the overlap costs O(Y^2). The powers p^j>Y with j>=2 have total
weight O(sqrt K); their cross with the retained centered sequence
again costs O(K L^2), and their overlap O(K). Replacing the negative
integer counting measure above Y by -dx changes the triangle by O(K):
at either fixed other coordinate the counting error is bounded, and
the outer total variation is O(K). Thus it suffices to estimate the
sharp mass of x+y<=K for M times M or M0 times M0. These coincide.

## 2. A finite bandwidth with a sharp additive boundary

In logarithmic coordinates v=log x define nu(dv)=dM(x)/(x log x),
or use M0. Reflect nu to the negative axis and add it to itself,
giving nu_e. Let
  phi(h)=(2 pi)^(-1) integral w(t) exp(ith) dt, phi_T(h)=T phi(Th).
This real even Schwartz function has integral 1. By (4) and inversion,
  G(u)=(phi_T * nu_e)(u)=pi^(-1) integral_{-T}^T z(t) w(t/T) exp(itu) dt.
For the infinite measure one may first truncate x and then use local
uniform convergence on [-T,T]; absolute convergence on the convolution
side follows since |nu| on any unit interval is bounded by Chebyshev.
For u,v real put
  D(u,v)=e^(u+v) u v 1_{e^u+e^v<=K}.
Then J(z)=integral D(u,v)G(u)G(v) du dv, by the simplex beta integral
with the two derivatives under the integral. The factor pi^(-2)
includes the two full reflections, not a positive-frequency convention.
All interchanges are justified by the unit mass bound, Schwartz decay
and ||D||_1 << K^2 L^2.

To compare with the original mass, move the two convolution kernels
onto D. Restrict their log shifts h,h' to |h|,|h'|<=1/20. The omitted
integral is O_A(K^2 L^2 T^(-A)) for arbitrary A: the omitted convolution
against |nu_e| is O_A(T^(-A)) uniformly from unit masses and decay, and
the whole absolute convolution is O(T); increase the exponent by one.
The discarded tails in the normalization of phi_T are harmless as well.
On a negative reflected input -log x, the absolute shifted factor is
O(x^(-1)log x); after integration against |nu| it costs O(1/Y).
The other coordinate costs O(K) since a positive input must have
x<=2K. All reflected terms cost O(K/Y). On positive inputs the two
shifted factors relative to x log x and y log y have product
1+O(|h|+|h'|), costing O(K^2/T)=O(K L^2). The only remaining difference
is between the two indicators
  x e^h + y e^h' <= K,    x+y <= K.
If they differ, |x+y-K|<=2K (|h|+|h'|). Uniformly for 0<=D0<=K/5,
  integral_{|x+y-K|<=D0} |dM(x)| |dM(y)| << K (D0+L^2).                 (6)
The same holds for M0. For terms involving dx this follows by
Chebyshev. For the positive prime-power product majorize by the full
additive R(n)=sum_{a+b=n} Lambda(a)Lambda(b). With H=ceil(2D0+2)
the exponential tent e^(-n/K)(1-|n-K|/H)_+ is bounded below on the
strip. Languasco-Zaccagnini https://arxiv.org/pdf/1606.00869 Theorem 2
(3), the full symmetric tent under RH, bounds its sum against
R(n)-(2 psi(n)-n) by O(K log^2(2K/H)). The linear part is O(KH)
by Chebyshev, proving (6), including a possible atom at exact equality.
Integrating (6) against |phi_T(h) phi_T(h')| gives O(K L^2). This proves
(3) for both inputs and all K, with no exceptional centers.

For a version independent of the tent theorem one may take T=K/L
instead. For n<=2K, R(n)<=log(2K) psi(n)<<K L, so the strip costs
O(K L (1+D0)). Its integral is O(K L (1+K/T))=O(K L^2). This version
uses no inference from a sharp one-sided endpoint. The smaller T=K/L^2
above uses precisely the full tent on page 2, formula (3), not (2).

## 3. What a size test actually needs

The uniform smallness in (5) is not a proof by absolute values. For
example on t,s both comparable to T, Stirling gives |W(t,s)| comparable
to K^2 L^2 T^(-3/2): the two logarithmic derivatives contribute
L+O(1) each and the mixed trigamma is O(1/T). Where w is bounded
below in modulus on a fixed positive subinterval of (0,1), integrating
this absolute kernel with the constant majorant (K^(-1/4)L)^2 costs
order K^(3/2) L^4 sqrt(T)=K^2 L^3, well above target. This calculation
concerns the cost of the majorant, not a lower bound on J(b).

In particular the deterministic data (1), including the real continuum
subtraction, are sufficient *as a function* of t; its known uniform
size alone has not controlled the signed coupling through W. The
arithmetic reason is that the two distinct frequencies t and s retain
a common additive boundary even though the Euler product has been
peeled down to primes p>sqrt K. No average over K was used.

