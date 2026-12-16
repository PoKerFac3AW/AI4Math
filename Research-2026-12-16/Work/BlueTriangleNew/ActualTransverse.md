# The transverse hard residual: forcing both opposite offsets and close pair sums

Paper theorem, ordinary RH only. Write X large, L=log(2X),
J=log(2L), f=Lambda-1 on positive integers and
 S(n)=sum_{a,b>=1,a+b<=n} f(a) f(b).
E denotes normalized counting over integers in [X/2,X], or
n=floor(XU/u) over integers U<u<=2U with
  U>=exp(C L^(2/3) J^(1/3)), C sufficiently large.
For d=a-a', e=b-b', let R_n[M] be the sum in S(n)^2 with
multiplier M(d,e): the weight is f(a)f(b)f(a')f(b') and both
positive integer triangles are sharp and inclusive.

Fix a smooth real even cutoff w, one on [-1,1], zero outside
[-2,2]. Set H=2X/L and Y=X J^4/L^4. Then
 E S(n)^2 =
    E R_n[(1-w(d/H)) w((d+e)/Y)] + O(X^2 L^4).                     (1)
In particular the remaining signed sum is supported where
    |a-a'|>2X/L,    |b-b'|>X/L,    (a-a')(b-b')<0,
    |(a+b)-(a'+b')| <= 2 X J^4/L^4.
The transition weights in (1) remain part of the assertion.
This is a reduction in SIGNED MEAN of the original square, not a
bound for the remaining band or for an individual center. Unlike
a subtraction of separately estimated quadrants and full strips,
the identity below keeps exactly the required common mask.

## 1. A pair of Fourier estimates

Choose a fixed smooth upper taper u on the positive real axis
equal to 1 up to 1 and zero above 2, and use
     P_j(theta)=sum_{m>=1} f(m) u(m/X) exp(-j m/X) e(-m theta),
j=0,1, where e(x)=exp(2 pi i x). For V>=1,
    sup_{X|theta|<=V} |P_j(theta)|^2 << X V log^2(2V),             (2)
    int_{X|theta|<=V} |P_j(theta)|^2 d theta << V log^2(2V).       (3)
The first assertion follows by the standard RH explicit formula:
on a smooth doubled scale m~Z, put B=1+Z|theta|. After removing
sqrt Z the zero transforms cost O(B^(-1/2)) up to ordinate C B by
the second derivative in log x (trivial if B<=2). Above C B
they are O((1+|gamma|)^(-2)) by nonstationary integration by
parts. The unit zero count thus costs O(sqrt(Z B) log(2B))
after restoration. The line -1/2 costs less by the same transform
bounds and the functional equation, a possible residue at zero
is bounded, and the pole integral cancels the background up to
O(1) by Poisson at |theta|<=1/2. The contour shift uses the usual
avoiding heights and rapid decay at fixed parameters. Sum over
Z geometrically with bounded initial terms. For V>=X/2 also use
the trivial O(X) bound by Chebyshev.
For (3) at V<=X/10 multiply by a geometric sum of integer
length comparable to X/V, modulus bounded below by a constant
times X/V on the indicated interval. Apply BlueMirrorAssembly
(2), which allows these tapers and has the factor
(1+log(X/h))^2 at length h. For larger V use ordinary Parseval
and periodicity. Both estimates are valid without reducing real
theta modulo one.

## 2. The positive sum gap before imposing the d cutoff

ActualFourOffset (1), subdividing a bounded number of times
and using bounded variation, pays the full w(d/H) component.
The complementary product with 1-w((d+e)/Y) splits into two
equal sums by interchanging the primed and unprimed indices.
For the positive gap multiply by
    g(x)=(1-w(x/Y)) 1_{x>0} rho(x/X),     x=d+e,
with rho smooth compactly supported and one on [-2,2].
On this support a+b>a'+b', hence only a+b<=n is needed.
The positive integers a',b' may now be summed independently
with the undamped upper taper: the newly inserted terms with
either index >X vanish before Fourier separation. On a,b use
the damped taper and the geometric kernel K(alpha)=
1/(1-exp(-1/X)e(-alpha)). Fourier invert g in lambda and
1-w(d/H) in beta. The latter measure mu is a unit atom at zero
minus H what(H beta) d beta, with what the Fourier transform of w.
The resulting positive-gap sum is precisely the integral of
 exp(n/X) e(n alpha) K(alpha)
 P_1(alpha-lambda-beta) P_1(alpha-lambda)
 P_0(lambda+beta) P_0(lambda)                                      (4)
against d alpha on [-1/2,1/2], ghat(lambda)d lambda, dmu(beta)
on the real lines. The three Fourier variables are independent.
No sharper-than-given endpoint convention or positivity of
the oscillating terms is used here.

Put R=X/Y=L^4/J^4. Use doubled sizes T>=1 of X|lambda|,
including the central interval at T=1. Repeated differentiation,
using ||g||_1 << X and ||g^(k+1)||_1 <<_k Y^(-k), gives
    |ghat(lambda)| <<_k (X/T)(1+T/R)^(-k).
Also for each integer k>=0
    int (1+X|beta|)^k |dmu(beta)| <<_k L^k.                        (5)

## 3. Using both dimensions without a shell-count loss

First take center weights of supremum plus total variation
O(1/X) on [floor(X/2),X]. Partial summation, including the
factor exp(n/X), gives a mean phase O(1/(1+X|alpha|)).
Thus on doubled sizes A>=1 of X|alpha|, again with the central
interval included, the integrated absolute kernel after this
mean costs O(1/A). This step precedes absolute values.

Put V=1+X|beta|. By (2) the two P_0 factors combined cost at most
       C X (T+V) log^2(2(T+V)).
For fixed lambda,beta, the two P_1 factors have product at most
       C X (A+T+V) log^2(2(A+T+V)).
Therefore for A>T+V the naive estimate after multiplying by
1/A still has no geometric saving. We use instead a joint
integral. For A>T+V do the alpha integral by (3) and Cauchy:
the average product of P_1 over that shell is
O(X log^2(2A)), since both shifted ranges are contained in
X|theta|<=C A. Thus this entire part costs at most
  C X^2 (T+V) log^2(2(T+V)) sum_{A>T+V} log^2(2A)/A
  << X^2 log^4(2(T+V))
per T, apart from the factor (1+T/R)^(-k) and beta measure.

For A<=T+V use (2) ONLY on the two shifted factors
P_0(lambda+beta), P_1(alpha-lambda-beta), costing together
O(X (T+V) log^2(2(T+V))). The average of the remaining two
over lambda on this shell is, by (3) and Cauchy,
  (X/T) int_{X|lambda|<=2T}
     |P_0(lambda) P_1(alpha-lambda)| d lambda
    << X sqrt(1+A/T) log^2(2(T+V)).
Here the translate by alpha is included in X|theta|<=C(T+A),
while the unshifted factor uses only C T. Summing with the
1/A weights costs a constant since
     sum_{A dyadic>=1} sqrt(1+A/T)/A << 1.
Consequently the total estimate for fixed T,V is at most
        C_k X^2 (T+V) log^4(2(T+V)) (1+T/R)^(-k).
By (5) the beta integral replaces V here by O(L) up to an
absolute constant in the resulting bound: one can use
T+V<=(T+L)(1+V/L), then the first two moments of 1+V/L.
Finally, choosing k>=4, the dyadic T sum costs
   << X^2 (R+L log(2R)) log^4(2(R+L)) << X^2 L^4.                  (6)
A pointwise replacement of all four factors in the small A
part would square T in place of the single T above.

## 4. Exact rounded transfer

To transfer the positive-gap term to the sparse set use
ActualRoundedTransfer (1), with the BV multiplier exp(floor(X/v)/X)
for v=u/U. The continuum weights on floor(X/v) before this
multiplier are X/(n(n+1)) with at most two partial cells,
hence allowed in section 3. For the quadrature error use the
absolute integral of (4) before center averaging. The alpha
kernel now costs O(1) per shell in place of O(1/A). For this quadrature error, use (2) on all four factors for
A<=T+V, at cost O(X^2 (T+V)^2 log^4(2(T+V))) on each shell.
For A>T+V use the same Cauchy alpha average as in section 3,
now with at most O(L) terms each of size O(L^2) after
removing the prefactors. By (5) and taking k sufficiently
large the resulting absolute integral is O(X^2 L^16).
The exponential saving in ActualRoundedTransfer (1) pays
this fixed power with C large. This proves (6) also on
rounded samples, and hence (1).

