# Rounded reciprocal sampling: exact Fourier transfer and an endpoint

This paper lemma is independent of RH in section 1. It compares
sparse reciprocal samples directly with the corresponding continuum
of centers, including the FLOOR, not just with a positive kernel.
Section 2 applies this to the exact sharp Goldbach triangle under
ordinary RH. Section 3 is an optional Dirichlet GRH application;
it is NOT a statement under ordinary RH alone.

## 1. Transfer without the sampling logarithm

Let X>=10 be an integer, U>=4 real, v=u/U, L=ceil(log(2X)),
D=(log U)^3/(L+log U)^2. For ANY interval I in [1,2],
uniformly in arbitrary real xi, one has
  | U^-1 sum_{u/U in I} e(xi floor(XU/u))
       - int_I e(xi floor(X/v)) dv | << exp(-c D),              (1)
where the sum is over integers and c>0 is absolute. Hence
both measures may be multiplied by the same function b(v)
of bounded variation at cost ||b||_infty+Var b, by partial
summation. Endpoints of I are immaterial at this precision.
Unlike an estimate involving log X/X times an L2 norm, this
allows direct transfer of arbitrarily many products by their
Fourier L1 costs and the same single error factor.

For U>X^2 this follows by ordinary Riemann sums on O(X) constant
intervals, with error O(X/U). Otherwise D<=log U<=2 log X.
We can suppose D sufficiently large. First consider the unrounded
phase e(w X/v) for |w|<=2 exp(D/8). Write Y=X|w|.
When Y<=sqrt U, the variation bound gives a quadrature error
O((1+Y)/U). When Y>sqrt U, apply Suzuki,
https://arxiv.org/pdf/1811.02556, Lemma 3, to P=U, Q=U Y,
differencing prefixes, and conjugating if necessary. Since
log Q<<L+log U, the discrete average is
   O(exp(-c1 D)+1/Y).
The integral has size O(1/Y) by one integration by parts.
Thus the unrounded comparison holds with error O(exp(-c2 D))
on the entire w range, uniformly in I. Moreover for |w|>=1/2
both integrals and discrete means are O(exp(-c2 D)), decreasing
c2 if necessary, since 1/X<=exp(-D/2).

Reduce xi modulo one into [-1/2,1/2]. The rounding multiplier
is the periodic function g(y)=e(-xi {y}), evaluated at y=X/v.
Use its Fejer mean of order M=floor(exp(D/8)); its coefficients
are O(1/(1+|j|)) for |j|<=M. On ||y||>=M^(-1/2) the approximation
has error O(M^(-1/2)+log(2M)/M): use the Lipschitz bound on
the inner half of that radius and the Fejer tail outside.
On the remaining set use a trivial constant. The measure of this
remaining set for either distribution of y modulo one is
  << M^(-1/2)+log(2M) exp(-c2 D)
by the Erdos-Turan inequality and the preceding estimates on
the nonzero integer harmonics (one may bound over all [1,2]).
Apply the unrounded quadrature comparison to w=xi+j for each
Fourier coefficient. The logarithmic cost is absorbed by
decreasing c again. This proves (1), including samples landing
exactly on a discontinuity.

For F(n)=int_{-1/2}^{1/2} G(alpha)e(n alpha) d alpha,
with G integrable, (1) implies for every integer k>=1
  | U^-1 sum_{U<u<=2U} b(v)|F(floor(X/v))|^(2k)
     - int_1^2 b(v)|F(floor(X/v))|^(2k) dv |
       << (||b||_infty+Var b) exp(-cD) ||G||_1^(2k),           (2)
Simply expand and apply
(1) to the sum of k frequencies minus k frequencies.
In particular with k=1,b=1 the discrete mean square is
    << X^(-1) ||G||_2^2 + exp(-c D) ||G||_1^2                 (3)
by the substitution y=X/v, the mass O(1/X) per integer
and Parseval. This removes the factor L from the L2 term
of MirrorThreeFifths (2), with no additional rounding error.

## 2. The exact original sharp triangle under ordinary RH

Write S(n)=sum_{a,b>=1,a+b<=n} (Lambda(a)-1)(Lambda(b)-1).
Take the upper-only taper u_X of BlueMirrorAssembly section 1,
which is exp(-n/X) on 1<=n<=X, and its polynomial P0(alpha)
for the sequence u_X(n)(Lambda(n)-1) on positive n. Then
   G0=P0^2/(1-exp(-1/X)e(-alpha)),   ||G0||_1 << X L^3,
by the same section under RH; F0(n)=exp(-n/X) S(n) exactly
through n=X. Take b(v)=v^(-2) exp(2k floor(X/v)/X) in (2),
with norm and variation at most C exp(2k). This gives
 | U^-1 sum_{U<u<=2U} v^(-2)|S(floor(X/v))|^(2k)
    - X^-1 int_{X/2}^X |S(floor y)|^(2k) dy |
          << exp(-cD) (C X L^3)^(2k).                         (4)
For every fixed k and B the error is O_{k,B}(X^(2k)L^(-B))
if U>=exp(C_{k,B} L^(2/3)(log L)^(1/3)). For U>=X^eta
it saves a fixed power even for k<=c_eta L/log L with a
sufficiently small c_eta. Thus moment bounds on the whole
integer interval and on the reciprocal sample transfer both
ways (the interval integral has the exact endpoint weights).
Similar mixed products follow from (1) with one L1 cost
per factor. This by itself gives no new pointwise estimate at X.

## 3. Optional precise square-root endpoint for sparse samples

Assume **Dirichlet GRH**, including RH. In the notation of
MirrorThreeFifths take its actual tapered P and
   V_A(n)=exp(n/X) int_{|alpha|<A} P(alpha)^2 e(n alpha)
                             /(1-exp(-1/X)e(-alpha)) d alpha.
Then for U>=exp(C L^(2/3)(log L)^(1/3)), C sufficiently large,
and A=X^(-1/2),
   U^-1 sum_{U<u<=2U} |S(floor(XU/u))-V_A(floor(XU/u))|^2
                          << X^2 L^4.                            (5)
In contrast to the earlier optional ordinary-integer RMS note,
this holds at the exact endpoint for the sparse reciprocal
samples with no log loss. It does not bound V_A itself.

The upper-only discrete weight u_X is an average of
integer translates of a broad single ramp, which is Lipschitz
but not uniformly smooth. To avoid relying on high derivative
bounds, use the following exact construction. The discrete
upper ramp is the convolution of the integer half-line with
one broad box of length floor(X/4) and L boxes of length
floor(X/(8L)). Its interpolation as a function of x=n/X
can be taken as the continuous piecewise linear interpolant
with the same samples. On x comparable to 1 the sup and
total variation are bounded, and the derivative has bounded
variation, all uniformly in X: for the single broad ramp
this follows from the two slope jumps and it persists under
averaging translations and multiplying by exp(-x). Thus we
can work directly with P0 and compare V_A using only the
lower ramp difference at cost O(X L^2).

Here is the GRH character bound needed for P0. For q<=sqrt X,
primitive conductor r|q and |beta|<=1/(q sqrt X), subtract from
the twisted von Mangoldt sum at beta the smooth integral pole
at r=1. The remainder is
    << sqrt(X(1+X|beta|)) L.
This is lane2/OptionalGRHArcs (3) with the upper taper just
specified. For details split into smooth dyadic blocks n~Y,
4<=Y<=4X, and retain bounded initial terms separately.
On each rescaled doubled support the weight has uniformly
bounded sup, variation and first-derivative variation. For
the transform at a zero with ordinate gamma the bound
after removing sqrt Y is O((1+Y|beta|)^(-1/2)) by the second
derivative test in log x, and O((1+|gamma|)^(-2)) above
100(1+Y|beta|) by two nonstationary integrations by parts.
For the latter bound integrate against the full phase: its
first derivative is comparable to |gamma| and its next two
derivatives are O(|gamma|), while the second weight derivative
is a bounded measure. The zero sum therefore costs
O(sqrt(Y(1+Y|beta|)) L). The line at -1/2 costs no more
by the same transform bounds and the functional equation;
a possible trivial residue at zero costs O(1). The Mellin
shift is justified by smooth approximation preserving these
variation bounds, or by the usual avoiding heights with
quadratic transform decay. Summing over Y proves the claim.
Imprimitive errors cost O(L^2) per character. For r=1 the
pole integral has absolute size O(X), with the dyadic
initial segment convention immaterial.

For |alpha|>=1/sqrt X choose a Dirichlet approximant with
q<=sqrt X, |beta|=|alpha-a/q|<=1/(q sqrt X). Away from the
endpoint of measure zero we have a/q nonzero and q>>1/|alpha|.
The Gauss expansion as in the optional note gives
   |P0(alpha)| << X^(3/4) L + X |alpha| log L,
using q/phi(q)<<log L for the pole and the geometric bound
for the background. On each doubled band |alpha|~T/X the
integral of |P0|^2 is << T L^2 by BlueMirrorAssembly (2)
and the geometric kernel at a single length comparable to
X/T (choose the constant small enough to avoid its zeros,
or apply Parseval near the last band). Therefore for
   G=1_{|alpha|>=1/sqrt X} G0
one obtains by geometric summation
   ||G||_2^2 << sum_T [X^(7/2)L^4/T + X^2 T L^2(log L)^2]
               << X^3 L^4.
Use (3) and ||G||_1<<X L^3 to conclude (5), with the
bounded exp(n/X) restored and the lower ramp comparison.
This exact sparse endpoint does not remove the conditional
assumption or pass from averaged centers to a prescribed one.
