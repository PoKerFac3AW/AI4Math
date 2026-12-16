# A prime-supported obstruction at the exact central fold

Paper argument under ordinary RH. This is a counterexample to a
method of deduction, NOT a counterexample for von Mangoldt or RH.
It separates information retained by the real physical triangle,
the exact two-variable Mobius operator, signed prime support, RH-size
sliding variances and even uniform Mellin probes, from the missing
exact prime weights or a comparably strong arithmetic constraint.

## 1. Statement

Let M be an arbitrarily large integer and X=5M-1, L=log M. There
is a real perturbation b supported only at genuine primes in
[2M,3M-1], with |b(n)| << M^(-.45)L^2, such that:

* Uniformly in every real t and every subinterval I of this block,
  |sum_{n in I} b(n)n^(-it)| << sqrt(M) log(2+|t|).                 (1)
  The same holds with any further weight of uniformly bounded
  supremum and total variation by partial summation.
* For all integers 1<=h<=M,
  sum_{i in Z} |sum_{0<=r<h} b(i+r)|^2
                      << M h (1+log(M/h))^2.                       (2)
  Also all interval sums are O(sqrt(M)), and the integral of the
  squared primitive up to any R is O(R^2), uniformly in M.
* With S_uv(b;X)=sum_{uj+vk<=X} b(j)b(k), positive variables,
  S_11(b;X) >> X log^3 X, and S_uv(b;X)=0 for (u,v)!=(1,1).       (3)

In particular for the physical coprime functional of
BlueReverseCoprime, G_11(b;X)=S_11(b;X)/zeta(2) exactly. This is
also exact for the truncated arithmetic sum on the right of
SharpMirrorSignedFold (1): not even one omitted term contributes.
Any further two-variable dilation convolution evaluated on this
input at X sees only its constant coefficient. Thus a linear
combination of such operations which cancels this input has zero
coefficient at (1,1) and cannot recover the original S by a
convolution inverse supported on positive integral dilations.

More concretely, each sequence Lambda, Lambda+b, Lambda-b is
nonnegative with identical prime-power support, identical weights
at higher powers, and relative change O(M^(-.45)L) at primes.
They share the same RH-order bounds of the above types after
centering or subtracting the continuous Mellin main term as
appropriate. For example (1) adds only the RHS of (1) to any
Mellin estimate on the block. Nevertheless at least one of the
three centered sharp triangles at X has absolute value
>> X log^3 X. Indeed writing f=Lambda-1, the exact difference
   S(f+b)+S(f-b)-2S(f) = 2S(b)
forces this by (3). The identical conclusion holds for G_11.
The comparison is for a family uniform in M. No modified weight
is asserted to obey the exact Dirichlet series, the exact
Mellin quotient, or the arithmetic functional equation of Lambda.

## 2. An exactly coherent sine quadrature

Take all powers of two k with M^.05<=k<=M^.10. Write
  w_k=2 pi k/M, phi_k=pi/4+w_k/4, A_k=sqrt(k/M) log k,
  a(2M+j)=sum_k A_k cos(w_k j+phi_k),   0<=j<M,
and extend by zero. The block has total zero. In S_11 the condition
is exactly j+l<=M-1. The partial sum of the l-th variable for a
single mode without its amplitude is
  [sin(phi_k-w_k(j+1/2))-sin(phi_k-w_k/2)]/(2sin(w_k/2)).
All cross terms vanish by finite Fourier orthogonality since the
sums and nonzero differences of selected frequencies are not
multiples of M. On the diagonal the surviving product has average
sin(2phi_k-w_k/2)/2=1/2 before the denominator. Consequently
  S_11(a;X)=sum_k A_k^2 M/(4 sin(pi k/M)) >> M log^3 M.
Here the sign is positive for every k. Replacing all the pi/4
shifts by -pi/4 changes the sign of the answer, with unchanged
size estimates. This is precisely central sine information, unlike
the outer k,-k folding cancellation in SharpMirrorSignedFold.

For h<=M each window sum is bounded by
  C sum_k A_k min(h,M/k) << sqrt(h) (1+log(M/h)).
This follows by geometric summation on each side of k=M/h;
truncating against the support only shortens the interval. At
most 2M starts occur. Also ||a||_infty << M^(-.45)L and its
total variation including both ends is O(M^(-.35)L).

## 3. Transfer to actual primes

Set b(n)=a(n) log n for n prime and zero otherwise. On every
subinterval the sum of b-a is O(M^.15 L^3) by RH prime number
theorem with error O(sqrt(M)L^2), the variation above and Abel
summation. This is adequate for (2) when h>=M^.4; for h<M^.4
use h||b||_infty << sqrt(h). All interval sums are O(sqrt(M)),
giving the primitive assertion. The change of the triangle
after replacing a by b on one side at a time is bounded by
  O(M^.15 L^3)(||a||_1+||b||_1) << M^.70 L^5
where the coefficient norms are sums of absolute values.
Finally 2M(1+2)>X excludes every dilated term in (3).

## 4. Genuine all-height tests

Here are details ensuring (1) does not silently lose a log or
restrict t to a polynomial range. Given integer endpoints of I
take a smooth weight W(x) equal to one on their closed interval,
zero outside the interval enlarged on both sides by 1/2, using
two fixed monotone smooth ramps. Perform the following argument
for both signs of every individual exponential of frequency k.
Replacing primes by Lambda in the weighted sum costs at most
O(sqrt(M)L^2) per mode before multiplication by A_k, by counting
prime powers. Write
  U(s)=int W(x) exp(+-i w_k(x-2M)) x^(s-1) dx.
For 1/2<=sigma<=2, changing variable x=M exp(y) and integrating
by parts zero, one and two times gives
 |U(sigma+i v)| << M^sigma min(1,(1+k)/|v|,(M+k^2)/|v|^2).
The ramp derivatives in y have first and second L1 norms O(1)
and O(M), respectively. The exact Lambda sum has Mellin integrand
  -zeta'/zeta(s+it) U(s).
Shift from 2 to sigma=1/2+1/L. Only the pole at 1-it is crossed.
Under RH the logarithmic derivative on the new line is
O(L log(2+|v+t|)) by the standard local partial fraction expansion:
O(log(2+|v+t|)) zeros within unit height, each at distance >=1/L,
plus the regular error of the same order and the bounded pole term.
The same estimates on remote horizontal edges justify the shift.
For the Mellin transform bounds split at |v|=1,M; they give the
error after subtracting U(1-it) as
 O(sqrt(M) (1+k) L^3 log(2+|t|)).
After multiplication by A_k and summation this is
O(M^.15 L^4 log(2+|t|)), negligible against (1).

For U(1-it) the real phase has first derivative
+-2 pi k/M - t/x. If |t| and k are outside a fixed comparability
range, the monotone first derivative test gives O(M/(k+|t|)).
Otherwise the second derivative has magnitude comparable to
k/M^2 and the integral is O(M/sqrt(k)), uniformly in the interval
by bounded variation. Only O(1) dyadic k are comparable to |t|;
multiplication by A_k gives (1), since sum_k log(k)/sqrt(k)
over powers of two converges. No probabilistic model was assumed.

## 5. Scope

The example rules out a proof based solely on the physical Mobius
operator, scale cutoffs, signed-support geometry, the indicated
upper bounds and their consequences. It does not survive replacing
upper bounds by exact joint arithmetic phase identities. In
particular an argument using the actual Euler product or Vaughan
coefficients in a way that detects this tiny relative perturbation
is not ruled out. The object G here is the explicit physical
convolution, not a claim that the altered prime weights themselves
arise from the original regulator.

