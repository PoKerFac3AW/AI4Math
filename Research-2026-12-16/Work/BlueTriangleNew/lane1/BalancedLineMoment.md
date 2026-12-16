# The line-one side input and a shorter-moment improvement at the balanced transition

Assume ordinary RH, and take the smooth FREQUENCY setting of
BalancedTransition, A=sqrt K, M>=K^(.5+beta), L=log(2K). One may
take sigma=1/2 exactly in that note: the Mellin contour involves the
product by zeta, not its reciprocal. The preliminary truncation,
functional equation and the stationary kernel estimates are unchanged.

## 1. What the line-one observation gives pointwise

For real or complex smooth w supported at positive fixed arguments set
 B(t)=sum_p (log p) w(p/A) p^(-1/2+it),
 Q(u)=u exp(u/2) w(exp(u)/A).
Use the angular transform of LineOneExtractor. Its one-sided identity
gives, for each t,
 (1/pi) integral Q-hat(v) log|zeta(1+i(-t-v))|dv = B(t)+O(1).
The sign is -t. On higher powers the weight is
(log p) w(p^j/A) p^(-j/2+ijt), so Chebyshev gives O(1) from squares
and larger exponents converge absolutely. If w is supported above 1,
all primes in B are >sqrt K. These are the cofactor-bridge primes,
not the original integers dp before arithmetic transfer.

For t comparable in modulus to M the pointwise cost O(L) follows
as in BalancedTransition. The smooth line-one prime response with
weights 1/p instead of (log p)/sqrt p has the stronger absolute bound
O(A^(-1/2) L/log A) by the same RH formula with test divided by log p.
Multiplication by the compensating weight restores a factor of order
sqrt A log A (apply the estimate to the rescaled smooth profile).
Thus the deterministic reciprocal no-alignment bound alone does not
produce a new log saving here. The improvement below is a separate
weighted mean in the auxiliary Mellin variable, still at fixed K.

## 2. A twisted second moment

For T comparable to M we prove
 integral_T^(2T) |zeta(1/2+it)|^2 |B(t)|^2 dt <<_beta T L^2.             (1)
The proof adapts the short-block strategy of A. Harper,
https://arxiv.org/pdf/1305.4618, Proposition 1 and §§3-4; (1) is
not attributed to that paper. We give the weighted details. Use the
conjugate of B if necessary to give the Dirichlet polynomials the
same orientation. Fix r>0 small depending on beta such that A<=T^(1-4r)
and A>=T^(.4) for sufficiently large K. Put l=log log T,
 beta_1=l^-2, beta_{i+1}=2 beta_i,
and let I be the largest index with beta_I<=b0, for a sufficiently
small fixed b0 depending on r. Put beta_0=0.

For each j=1,...,I, Proposition 1 with x=T^beta_j gives
 log|zeta(1/2+it)| <= Re sum_{i<=j} G_{i,j}(t) + 1/beta_j + O(1),
where the i-th block contains p in (T^beta_{i-1},T^beta_i] and
 G_{i,j}=sum_p (u_p p^(-it)+v_p p^(-2it)),
 |u_p|<=1/sqrt p, |v_p|<=1/(2p).
Coefficients depend on j; the square terms are assigned according
to p, not p^2. Put R_i=beta_i^(-3/4), N_i=ceil(100 R_i).
When |G_{i,j}|<=R_i, replacing exp(G_{i,j}) by its Taylor polynomial
of degree N_i costs a relative error O(exp(-10R_i)) by the factorial
bound and |exp G|>=exp(-R_i). The product of the comparison constants
is bounded since R_i grow geometrically in reverse order. The resulting
product D_j of Taylor polynomials has length at most T^r, by
 sum_i 2 beta_i N_i << b0^(1/4).
The bound holds for all j after choosing b0 sufficiently small.

Here lengths and coefficient square norms refer to ordinary Dirichlet
polynomials. By unique factorization the latter norms multiply on
disjoint sets of primes. For a Taylor block its absolute coefficients
are dominated coefficientwise by the full exponential with |u_p|,|v_p|.
For each prime the sum of squares of coefficients of exp(|u_p|z+|v_p|z^2)
is at most 1+1/p+O(1/p^2), since degrees >=2 have total absolute
mass O(1/p). Thus the square norm of D_j is O(log T) by Mertens.
The square norm of B is O(L) by Chebyshev and all primes in B exceed
T^b0. Every resulting polynomial of length <=T has integrated square
on [T,2T] bounded by O(T) times the square norm by the smooth majorant
row-sum argument of BalancedTransition §3.

Split by the FIRST i for which some |G_{i,j}|>R_i with j>=i.
If none, apply the preceding bound to D_I times the conjugate of B;
the factor exp(2/beta_I) is a fixed constant and (1) follows here.
On a first failure i>=2, use D_{i-1} and for the failing j insert
 |G_{i,j}/R_i|^(2m), m=floor(r/(4 beta_i)).
The new polynomial G_{i,j}^m has length <=T^(r/2), disjoint prime
support from D_{i-1} and B. Its coefficient square norm is bounded
by (C m)^m. Indeed this norm is the 2m-th moment of the corresponding
polynomial on independent uniform prime phases on the circle. For
a linear sum in those phases the multinomial expansion gives at most
m! times the m-th power of the coefficient square sum; the squared
phases are separately uniform as well, so use the triangle inequality
in L^(2m). Here sum_{p in block}1/p=O(1) by the doubled beta ratio.
The total cost relative to T L^2 is bounded by
 sum_{i>=2} (I-i+1) exp(2/beta_{i-1}) (C m beta_i^(3/2))^m.
Since m is comparable to r/beta_i, the last factor is at most
exp(-c r log(1/beta_i)/beta_i) for sufficiently small b0. It absorbs
the first exponential, and the remaining series is bounded uniformly
in I by geometric growth in reverse order.

On first failure at i=1 use m=floor(r/(4 beta_1)) and no other
polynomial. The variance sum is now O(l), so the same argument gives
measure at most
 O(I T (C m l beta_1^(3/2))^m).
Here m l beta_1^(3/2)<=r/4. Choose r sufficiently small first so
the base is below 1/2; this gives O(T exp(-c_r l^2)).
Using |B|<<L from §1, Cauchy and the classical fourth moment bound
integral_T^(2T) |zeta(1/2+it)|^4 dt << T (log T)^4
(also implied by Harper's RH theorem for k=2), this exceptional
set contributes o(T). This proves (1).

## 3. Consequence and remaining range

By (1) and Plancherel the side input in BalancedTransition satisfies
||a_i^+||_2 << sqrt(M) L. Its infinity bound on E remains
O(sqrt(MG) L). Therefore for every fixed 0<tau<1/4 the dyadic cost is
 <<_tau K L^2 G^(-1/2+tau)                                               (2)
for G up to a sufficiently small fixed power of K. Indeed choose
k>2/tau in the reciprocal moment argument and
G<=K^min(delta/2,1/(10 k)); the off-equality derivative is still a
fixed power of K. Take the divisor loss below tau/2 and use the same
Holder interpolation. Beyond that fixed power use AllPowerCoprime
as before. Thus for any fixed h>0 the total from g>=L^(2+h) is
O_h(K L) by taking tau sufficiently small. This does not cover the
smaller g window, nor arbitrary nonseparable prime weights. A
pointwise line-one bound is not being silently replaced by an average:
(1) is used only under the Mellin operator norm in a fixed-center sum.
