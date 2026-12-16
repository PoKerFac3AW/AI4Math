# True short frequency energy for a truncated Mobius convolution

Paper input to the logarithmic carrier. Assume ordinary RH only.
Take all parameters polynomially bounded in X, with arbitrary fixed
exponents. Fix an integer D0>=1, a real twist tau, and any interval
I of positive integers. Put
 c(n)=sum_{b|n,b in I,(b,D0)=1} mu(b) b^(i tau),
 c0=sum_{b in I,(b,D0)=1} mu(b) b^(-1+i tau),
 r(n)=c(n)-c0.
In particular |c0|<<log X. The scalar c0 is constant in n: retaining
the ENTIRE cofactor with coefficient one here is essential.
For any subinterval I1 of [1,N] and 0<J<=1 with NJ>=1 one has
 int_{|theta|<=C J} |sum_{n in I1} r(n) e(-n theta)|² d theta
               << X^o(1) N J.                                    (1)
Constants may depend on C and the fixed exponents; X^o(1) always
allows arbitrary small fixed powers. For J>=1 the same bound on
this interval follows by complete periods, even without subtracting
c0. Thus on logarithmic theta scale the cost is N, NOT N/J.

## 1. Short windows with the exact mean subtracted

Write B(s)=sum_{b in I,(b,D0)=1} mu(b) b^(i tau-s).
On sigma>=1/2+epsilon and polynomial heights
 |B(s)|<<_epsilon X^epsilon
(up to relabelling arbitrarily small losses), by RH and truncated
Perron on 1/zeta(s-i tau) times the finite inverse Euler factors.
For precision, take any target loss eta>0 and choose 0<epsilon<eta/10.
For a partial sum up to V<=X^C use V'=floor V+1/2 and integrate
 (V')^w/w times that series at s+w from Re w=2 to Re w=-epsilon/2
at a sufficiently large polynomial height. Only w=0 contributes
a residue. Truncation at the half-integer and both horizontal errors
are negligible by increasing the fixed height exponent first. The
classical RH bounds zeta(z),1/zeta(z)<<_{epsilon,nu} (2+|Im z|)^nu
on Re z>=1/2+epsilon/2 hold away from the pole of zeta (1/zeta
is regular there). Choose nu after the height exponent. The inverse
Euler factors cost X^o(1) since D0 is of polynomial size and
sum_{p|D0} p^(-1/2)<<sqrt(log X). This proves the uniform estimate
for B by differencing. These are the same classical RH estimates
used for the shifted Mobius polynomials of the mirror argument.

Now the Dirichlet series of r(n) is (B(s)-B(1)) zeta(s). It is
regular at 1. Set R(x)=sum_{n<=x} r(n). At integer x in a fixed
multiple of [1,N] use truncated Perron after moving the endpoint to
x+1/2. Shifting to sigma=1/2+epsilon gives
 R(x)= int_{-T}^T H(t)(x+1/2)^(sigma+it)/(sigma+it) dt + O(X^-10),
 H(t)=(B(sigma+it)-B(1))zeta(sigma+it)/(2 pi), |H(t)|<< X^eta,
with T a fixed sufficiently large power of X. This implies
|R(x)|<<X^o(1) sqrt(x) for x>=1. For the L² argument we also use
the continuous version with x itself in place of x+1/2, valid with
the same error whenever the distance to the nearest integer is at
least 1/4. This follows from exactly the same truncation estimate.

For positive integer h<=N and integers x~M>=h estimate the sum
of |R(x+h)-R(x)|² by twice the integral of the same step function
on the unit subintervals [x+1/4,x+3/4]. In the continuous formula
split at |t|=M/h. For the higher part use the sum of the two
squared endpoints; Plancherel in log x bounds their integrals by
 << X^o(1) M² int_{|t|>=M/h} t^(-2) dt << X^o(1) M h.
For the lower part integrate the derivative from x to x+h.
Cauchy and translation cost h² outside the integrated derivative
square. Plancherel in log x on the enlarged range [M,3M] bounds
this by
 << X^o(1) h² int_{|t|<=M/h} dt << X^o(1) M h.
The integrals of the positive squares were extended from the safe
subintervals to the whole real range only AFTER replacing the step
functions by the Perron integrals, so no endpoint uniformity is needed.
For x<h, or for windows touching either boundary of I1, use the pointwise
prefix bound on O(h) windows. Hence
 sum_{j in Z} |sum_{j<n<=j+h,n in I1} r(n)|² << X^o(1) N h.
Parseval with h comparable to 1/J and small enough that the interval
transform has modulus >>h on |theta|<=C J proves (1). If J is bounded
below use complete periods. When NJ<1, the prefix bound and Abel
give (1) directly.

## 2. Why the pole does not cost anything in the mirror application

With g=d r0, t=r0 u, the direct second opening has v=b k,
l|b,t and h|b,d, (h,l)=1. Write b=l h b1 and m=l h n.
The b1 restrictions are precisely an interval, coprimality with a
fixed polynomial-sized integer (including l h by squarefreeness),
and a multiplicative twist after the monomial Fourier separations.
There is no restriction on the cofactor n/b1. Thus (1) applies with
N comparable to X/(D l h), D~d. The physical phase is
e(-n theta), theta=l h a/t, theta~J with N J comparable to F=X a/(gu).
The log frequency measure is d theta/theta. If J is bounded below,
use complete periods on c(n) itself. Otherwise, choose the threshold
small enough that theta<=1/2 throughout the widened box and F>=X^delta.
Subtract c0 BEFORE removing the physical taper in d,n. Its entire
contribution, for each original d,t,a on that box, is a constant times
   sum_{n>=1} chi(d l h n) exp(-d l h n/X)
          e(-y d l h n/X) e(-n theta),    |y|<<L³.
For each fixed j the j-th finite difference of the weight has l1
norm O_j(N (L^C/N)^j). Indeed at unit physical spacing the long ramp
and the j-1 short boxes give the corresponding sup bound (use one
difference per factor); step d l h differences are sums of d l h
translates for each order. The support is O(N) after sampling and
zero near n=0, with the original chi extended by zero. Hence the
displayed sum is O_j(N (L^C/F)^j), negligible to any fixed power.
The subtraction is valid for every harmonic of a separated monomial
cut: c0 is allowed to depend on all fixed variables and twists, and
the original taper has not yet been split into n intervals. After
subtracting, use two-variable Abel to leave n intervals in (1).
The exact interpolation n=0 contributes nothing.

Do not impose an artificial sharp upper bound on n/b1: a second
denominator cutoff acts on b1, not on this cofactor. Likewise, an
independent sharp n bin must not be inserted before removing the mean.
This is the reason the estimate is stated for the actual smooth taper.

