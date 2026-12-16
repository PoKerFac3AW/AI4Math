# Arithmetic sharpness on the real primes for the balanced radial odd kernel

Paper theorem under RH. This is an obstruction to a method, **not** a
counterexample for Lambda. It changes no prime locations, admissible
residues, prime powers, window or contour; it does slightly change the
individual log p weights. In particular an argument using the exact Euler
product, not just its size estimates, is not ruled out.

Use RadialWindowCollapse.md with K large, L=1+log K, T=K/L^2.
For any real signed measure mu write O(mu) for the odd quadratic form
  integral integral H(x+y) dmu(x)dmu(y),
  H(S)=(1/(2 pi)) integral_R w(r/T)(K/S)^2
                       r sin(r log(K/S))/(4+r^2) dr.
Let mu0 be the true forward centered measure there. Fix 0<alpha<=1/5.
For either phi=pi/4 or -pi/4 let
 b be a nonzero real smooth function supported in (1/4,3/4),
       symmetric about 1/2,
 u_phi(x)=b(x/K) sum_{m=2,4,8,...<=K^alpha}
              (log m) sqrt(m/K) cos(2 pi m x/K+phi),
 dnu_phi(x)=sum_{p prime} (log p) u_phi(p) delta_p(dx).
Consider the four inputs mu0 +/- nu_phi. On this central support the
actual cutoffs in mu0 are identically one. These are positive changes
of scale 1+O(K^(-(1-alpha)/2) L) to the prime weights, leaving the
continuous negative background unchanged; none of the powers move.
Then
 O(nu_phi)= K sin(2 phi)/(4 pi) (integral b(v)^2 dv)
                  sum_{m dyadic as above} (log m)^2 + O_b(K).               (1)
Thus **at least one** of the four weighted prime inputs satisfies
 |O(mu0 +/- nu_phi)| >>_{alpha,b} K L^3.
Indeed averaging the two sign choices cancels the linear terms exactly;
the two choices of phi have opposite main terms of order K L^3.
No assumption on the size or the sign of O(mu0) is needed.
The statement even holds after multiplying H(S) by any fixed smooth
cutoff in S/K equal to one near 1 and supported arbitrarily close to 1.
Thus it concerns the genuine two-sided radial imbalance, not a free
rotation of each zero or a lower bound on a sum of absolute values.

## 1. Sharp boundary calculation for the perturbation

Write B=K^alpha and a_m=(log m)sqrt(m/K). The dyadic series gives
 ||u_phi||_infty << sqrt(B/K) L,    ||u_phi'||_1 << B^(3/2) L/sqrt K.
Partial summation with the RH bound for theta(x)-x yields
 sup_v |nu_phi([0,v])-integral_0^v u_phi(x)dx| << B^(3/2) L^3.             (2)
Also the continuous primitive is O(sqrt K), since
 K sum_m a_m/m << sqrt K
by integration by parts. Hence the perturbed primitive itself is
O(sqrt K). The two measures dnu_phi, u_phi(x)dx have total variations
O(sqrt(K B) L). In the sharp additive triangle 1_{x+y<=K}, replacing
both dnu_phi by u_phi(x)dx consequently costs
  O(sqrt K B^2 L^4)=o(K)
by (2) on each slice. A fixed smooth amplitude in (x+y)/K is permitted
here by partial summation; each slice has bounded variation.

Evaluate the resulting integral after x=Kz, y=K(s-z). For unequal
signed frequencies m,n (including the sum m+n), integration in z
against b(z)b(s-z) gives O_j(max(m,n)^(-j)) by dyadic separation.
Their combined cost is O(K), since for j=3 the dyadic sum of
sqrt(mn) log m log n times this decay converges. Only the diagonal
cosine product term cos(2 pi m s+2 phi)/2 remains. The s-integral up
to 1 against (b*b)(s), optionally times the smooth cutoff, is
 sin(2 phi)(b*b)(1)/(2 pi m)+O_b(m^(-2))
before the factor 1/2, by integrating twice by parts. Since
(b*b)(1)=integral b^2, multiplying by K^2 a_m^2 proves (1) for the
sharp triangle. At equality x+y=K, switching between full, half or
zero weight costs at most O(B L^4) by individual atom bounds.

## 2. Exact return to the odd kernel

On K/2<=S<=3K/2 the inverse transform of the full radial kernel
 (K/S)^(2+ir)/(2+ir)
with the window w(r/T) differs from 1_{S<=K} by
 O_j(1/T+(1+T|S/K-1|)^(-j))
as in RadialWindowCollapse: the log step is convolved with the rescaled
Schwartz kernel, and |exp(2v)-1|<<|v| for bounded shifts. The same
O(1/T) uniform error suffices for the even part relative to
 (1/2) min(1,(K/S)^4),
whose unwindowed profile is Lipschitz on this range. These claims also
follow by Fourier inversion in log(K/S) after factoring (K/S)^2, using
the bounded profiles exp(-2v)1_{v>0} and exp(-2|v|)/2 respectively.
On integrating the errors against |dnu_phi| twice the first costs
O(B L^4). For the second, at each integer sum there are at most K
pairs and each product has size O((B/K)L^4); summing the displayed
decay costs O(B L^6). Both are o(K).
The even profile, also after the optional smooth cutoff, has distributional
second derivative of total variation O(1/K) on the relevant range.
Integrating by parts twice against the O(sqrt K) primitive bounds its
form by O(K): extend the profile smoothly to a compact interval
containing the support away from zero; the measure on the diagonal
from the derivative jump contributes O(K) as well. Equivalently
the primitive self-convolution has supremum O(K^2) on this interval,
and the jump and ordinary derivatives have total mass O(1/K).
This proves (1) for H itself.

## 3. The obstruction survives every-height smooth Mellin size estimates

In addition to (2), uniformly for every real |t|<=K, every
K/L^2<=X<=2K and each smooth g supported in [1/2,2] with bounded
scaled derivatives through order four, one has
 |integral g(x/X) x^(-it) dnu_phi(x)/(x log x)| <<_g 1/sqrt X.              (3)
This is exactly the scale of RatioMatched (3), with no averaging in t.
Only X comparable to K can contribute. First replace dnu_phi by u_phi dx.
For each signed frequency m the integral before a_m is a smooth
integral in z=x/K with amplitude O(1/L), including derivatives, and
phase +/- 2 pi m z - t log z. For |t| comparable to m the second
derivative test gives O(1/(sqrt m L)); there are O(1) such dyadic m.
Outside this range the first derivative is bounded away from zero by
a constant times m+|t|, so one integration by parts costs
O(1/((m+|t|) L)). Summing with a_m proves (3) for the continuous input.

For the replacement error first insert all prime powers. The omitted
powers cost O(||u_phi||_infty/(sqrt K L)) by Chebyshev. Apply the
smooth explicit formula from Zeta23FiniteArc (2) to each signed
frequency, keeping the pole as the continuous term just computed.
Before multiplication by a_m the zero integral is at most
 C/(sqrt K L) min(1, ((1+m)/(1+|gamma-t|))^2)
by differentiating twice in log x. The unit count sums this over all
ordinates to O((1+m)/sqrt K), since m<=K and |t|<=K. The trivial
correction is smaller. Thus the total error is
 O(B^(3/2)L/K) = o(1/sqrt K).
This establishes a simultaneous every-height estimate despite (1).

For completeness the primitive increments obey for 1<=h<=K
 sup_v |nu_phi((v,v+h])| << sqrt h log(2K/h).
For the continuous series bound each integrated mode by
C a_m min(h,K/m) and sum on either side of K/h. For h>=K/B
the error in (2) is O(B^(3/2)L^3)=o(sqrt(K/B)) since alpha<=1/5.
For h<K/B use the pointwise atom bound if h<=K/B^2: its cost is at
most C h sqrt(B/K)L^2 << sqrt h for fixed alpha>0 and large K.
For K/B^2<h<K/B use (2) when B^(3/2)L^3 <= C sqrt h log(2K/h).
To cover the borderline alpha=1/5 without any log loss, alternatively
use the elementary Brun-Titchmarsh upper bound for primes in intervals
of length h>=K/B^2>=K^.6: the Lambda mass is O(h) there, hence
the cost is O(h sqrt(B/K)L) <<_{alpha} sqrt h log(2K/h) throughout
that intermediate range. Thus the perturbation also fits the usual
RH-style primitive and increment upper bounds.

What is missing is an input specific to the **exact** values log p,
not just their support, positive size, local upper estimates, or the
individual smooth Mellin bounds. The perturbed coefficients do not
claim to satisfy the exact zeta explicit formula for Lambda.
