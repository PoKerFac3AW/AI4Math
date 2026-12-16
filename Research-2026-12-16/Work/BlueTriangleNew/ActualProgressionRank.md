# A common arithmetic progression of physical translations and a fourth-rank test

Paper theorem under ordinary RH. This is a two-way criterion for
the dyadic RMS question, NOT the pointwise question, and does
not assume an equidistribution law for zeros. It concerns the
actual f(n)=Lambda(n)-1 on positive integers and zero elsewhere.
A motivation was the Fourier multiplier and positive shift test
viewpoint in the local OpenAI math sources under
lean/OAI/Combinatorics/Progressions, especially Fourier/
GowersFourierMultiplier.lean (OAI.Erdos3.gowersNorm_mul_fourier)
and Estimates/PositiveShiftTestingGowers.lean. The argument here
is self-contained finite linear algebra and Fourier analysis
after earlier RH estimates, not a claimed Lean import.

Take X large integer, L=log(2X), M=ceil(L), Y=X exp(-L^(4/5)).
Choose a fixed smooth upper taper u, equal to 1 up to 4 and zero
from 5 on the positive axis. Put
     a(m)=u(m/X) f(m),       m positive, zero otherwise,
     g_h(x)=h^(-1/2) sum_{0<=j<h} a(x-j),
     C_h(k)=sum_{x integer} g_h(x) g_h(x+k).
Use dyadic h in 1<=h<=Y. Alternatively use only dyadic
X^(5/12-eta)<h<=Y, 0<eta<5/12 fixed, using the peak input
in ActualHaarTents (AHT). In both cases the following statements
are equivalent, for all sufficiently large dyadic X with uniform
implied constants:

 (A) sum_{X/2<=n<=X} S(n)^2 << X^3 L^4,
where S is the original inclusive centered Goldbach triangle.

 (B) There exists ONE real q in [X/M,2X/M], common to all h,
such that
    (1/M) sum_{1<=j<M} sum_h
       ( C_h(floor(jq))^2 + C_h(ceil(jq))^2 ) << X^2 L^4.         (1)

 (C) The same bound as (1) holds on average over that q interval
with normalized Lebesgue measure.

In particular (A) implies (1) on at least 99 percent of that
interval with a suitable constant; one good q suffices conversely.
No enumeration or testing of candidate q's is used. The lags
begin far beyond h; the testing progression does NOT include
the zero lag.  No assertion that (B) has already
been established is made.

## 1. A fourth-moment identity that retains the coefficients

Let K_h=sum_k C_h(k)^2. Reversing indices in the expanded
square or applying Parseval gives the exact identity
       K_h=sum_n |(g_h*g_h)(n)|^2
          = int |ahat(alpha)|^4 |D_h(alpha)|^4/h^2 d alpha,       (2)
where * is additive convolution, D_h is the geometric sum of
length h, and Fourier transforms use e(-n alpha).
For n<=X, (g_h*g_h)(n-h) is EXACTLY V_h(n) of AHT: each index
of a is a positive integer <=X, each pair of shifts occurs in
the triangular weight, including the two extreme sums.
Thus
                  sum_h K_h << X^3 L^4                            (3)
implies (A) by the positive square identity AHT (1).

The converse needs care: taking the full line on the right of
(2) is not justified by a bound on V_h only on [X/2,X].
Instead take t=exp(-1/X), P_inf(alpha)=sum_{m>=1} f(m)t^m e(-m alpha).
Its exponential tails are absolutely summable. Parseval and
(A) at all dyadic sizes give
  int |P_inf|^4/(1/X+|alpha|)^2 d alpha
     << sum_{n>=1} t^(2n) S(n)^2 << X^3 L^4.                      (4)
Indeed divide P_inf squared by 1-t e(-alpha); the coefficients
are exactly t^n S(n). The comparison uses
|1-t e(-alpha)| comparable to 1/X+|alpha| on the circle.
The dyadic sum in n converges geometrically below X and has
exponential decay above X.

Multiply the sequence in P_inf by W(m/X), where W(x)=e^x u(x)
for x>=0 with any fixed smooth compact extension to the left.
In frequency this convolves by a kernel bounded by
C_j X (1+X||theta||)^(-j) for every j, by repeated differences.
For p(alpha)=(1/X+||alpha||)^(-1/2), the ratio
 p(alpha)/p(alpha-theta) <= (1+X||theta||)^(1/2).
Minkowski thus passes (4) to ahat without any log factor or
unsmoothed endpoint error. Finally
 sum_{h dyadic<=X}|D_h(alpha)|^4/h^2 << (1/X+||alpha||)^(-2)
by splitting at h=1/||alpha||. This proves (3).

## 2. The rank inequality, with no phase model

For ANY M integers x_i in [0,2X], 0<=i<M, set
      K(s,t)=sum_i g_h(s-x_i) g_h(t-x_i).
For a fixed integer k,
         sum_s K(s,s+k) = M C_h(k).
Only 1<=s<=8X can contribute by the supports. By Cauchy on each
diagonal, then expanding the square in the other order,
  M^2 K_h <= 8X sum_{s,t} K(s,t)^2
           = 8X sum_{i,j} C_h(x_i-x_j)^2.                         (5)
Here the final sum is the squared Frobenius norm of the Gram
matrix of the translated actual windows, and the trace is
M C_h(0). Thus it is the trace squared divided by the effective
rank whenever the trace is nonzero. A large energy cannot be
hidden by taking any one favorable family of translations.
This is not an appeal to independence of the translated windows.

Choose x_i=floor(i q). Off the diagonal each difference up to
sign is one of the two roundings in (1). The diagonal costs
    (1/M) sum_h C_h(0)^2 << X^2 L^4,
because C_h(0)<< X (1+log(X/h))^2 by BlueMirrorAssembly (2),
and there are O(L) widths. Hence (5) proves (B) implies (3).
The actual off-diagonal test
     M^(-2) sum_{i!=j} sum_h C_h(x_i-x_j)^2 << X^2 L^4
in place of (1) is also sufficient by (5), and is implied
by (1). No arbitrary single rounding at all j is asserted
sufficient by itself.

## 3. The reverse inequality in expectation

For fixed k>=1 either rounding can hit k only if
 j X/M <= k+1 and 2j X/M >= k-1.
The normalized q measure of each such event is <=M/(jX).
Since k>=X/M-1 whenever the event is possible, the sum
of 1/j over all eligible j is bounded by an absolute constant.
Consequently the expected left side of (1) is
                 << X^(-1) sum_h K_h.
This proves (3) implies (C), completing the equivalence.
A difference of distant sample positions ranges over almost
all X on the various j; no short-lag extrapolation is used.

## 4. The actual prime-pair defect with corrected local marginals

As above take u nonnegative, one through 4 and zero from 5 on, as
permitted in the argument. Put l(a)=1_{a prime} log a, and for
a positive shift r set
   w_r(a)=u(a/X)u((a+r)/X),   a>=1,
   Z_r=sum w_r(a),    B_r=sum w_r(a) l(a),
   D_r=sum w_r(a) l(a+r),     P_r=sum w_r(a) l(a) l(a+r).
Let
   S2(r)=2 C2 1_{2|r} prod_{p|r, p>2} (p-1)/(p-2),
   C2=prod_{p>2} (1-1/(p-1)^2).
Define the EMPIRICALLY NORMALIZED pair defect
           E_r=P_r-S2(r) B_r D_r/Z_r.
Only 0<r<=3X occurs below, so Z_r>=X. Then (1) remains an
equivalent test, for the same individual q, after replacing C_h(k)
by the entirely prime-pair statistic
       T_h(k)=sum_{|v|<h} (1-|v|/h) E_{k+v}.                        (6)
No prime-pair conjecture or lower bound for any individual r
is assumed. The expression in (6) is a signed excess of the
observed pair sum over its local density times the product of
the two observed marginals. This retains rather than models
the one-sided prime count fluctuations.

First, prime powers may be removed in both g_h. The omitted
sequence before interval summation has l1 norm O(sqrt X L^2)
by counting each exponent through O(L). Its mass in any
length-h interval is O(sqrt h L^2) since an interval of length
h contains O(1+h^(1/j)) powers of order j. Thus the squared l2
norm after summation and normalization is at most
             O(sqrt(X h) L^4) << X
for h<=Y. Cauchy and C_h(0)<<X L^2 therefore change each
C_h(k) by O(X L), uniformly including the tested k's.

After deletion, expand the two short sums in C_h(k). Grouping
their shifts by difference gives exactly the tent sum in (6)
but with summand P_r-B_r-D_r+Z_r. The support convention causes
no extra endpoints: k>=X/M-1>h for large X, and r is positive.
By the RH Chebyshev error, the prime-power count and partial
summation with bounded variation,
       B_r-Z_r, D_r-Z_r = O(sqrt X L^2)
uniformly on these r. Consequently replacing this summand by
P_r-B_r D_r/Z_r costs O(h L^4) after tent summation; this is
O(X) since h<=Y. The square of the small relative marginal
error is essential: replacing B_r and D_r separately by Z_r
need not give a useful estimate at large h.

Finally, for every integer z<=3X,
        sum_{1<=r<=z} (S2(r)-1) << L
in absolute value. Indeed write g(d)=prod_{p|d}1/(p-2)
for odd squarefree d and zero otherwise. Then
 sum_{r<=z} S2(r)=2 C2 sum_{d<=z} g(d) floor(z/(2d)).
Here sum_{d<=z} g(d) << log(2z), since g(d) is bounded by
d^(-1) prod_{p|d}(1+2/(p-2)) on odd squarefree d and expansion
of the latter product gives the convergent Euler factors
1+2/(p(p-2)) in the harmonic sum. Also
   C2 sum_{d>=1} g(d)/d=1
by Euler products, and the discarded tail costs O(log(2z))
after multiplication by z, by doubled summation.

On the tested length 2h interval the weight B_r D_r/Z_r has
size O(X) and variation O(h L) = O(X). Indeed Z_r and B_r
change by O(1) per step by bounded derivatives and Chebyshev.
For D_r shift a+r to be the summation variable: the interior
variation costs O(1) and the boundary contributes O(L) per step.
Multiplying by the tent still leaves O(X) variation. Abel
summation against S2-1 costs O(X L). Thus
                  |C_h(k)-T_h(k)| << X L
on both roundings, and the squared cost of this change in (1)
is O(X^2 L^3). This proves the stated equivalence including
the true arithmetic normalization.

## 5. What remains

It suffices to control the common nonzero-shift test (6) on
one such progression for each X. In particular if the RMS
bound failed by an unbounded factor, then EVERY q in the
displayed interval would have to give excessive aggregate
prime-pair defects, even after correcting both marginals and
the singular density. The lags are genuinely distant: the two
prime windows for one correlation are separated by a factor
tending to infinity relative to their width. By contrast the
unshifted Selberg integral measures C_h(0) with matching
endpoint conventions and taper (or a fixed macroscopic
restriction), not these translated products. For example
the lower bound for h<=X^.001 in Wren Aquila's preprint
https://hexagonmath.org/pdf/2611.01021v1 concerns only that
unshifted integral, and does not supply the missing estimate.

