# An infinite divisibility regulator for the sharp signed triangle

Paper proof, ordinary RH, no GRH. This is a different decomposition
from a finite truncation of the reduced denominator sums. In particular
never identify either side of this g-cut with a finite hard mask.

Use X=N, L=ceil(log(2X)), t, chi, K, P, W of BlueMirrorAssembly
section 1. As in MirrorLowEdge raise the lower cutoff of W on the
WHOLE expression to L^B/X for a fixed sufficiently large B; the
added cost O_B(X(1+log L)^3) is admissible. We prove the following:

For any A>0 one can choose B and C such that in the regularized
expansion below, the sum over all squarefree g >=

      H = exp(C L^(2/3) (log L)^(1/3))

in the middle integral is O_A(X L^-A), diagonal included. Thus
up to O(X L^2) the original sharp centered triangle is 2 exp(1)
times the real part of the same integral restricted to g < H.
The small-g sum, not estimated by this claim, still includes g=1.

## 1. Regularizing without large Mellin translations

Write e(x)=exp(2 pi i x), h=L^3/X. Put
  K0(u) = K(u) theta(u/h) - c psi(u/h)/h,
where theta is smooth one on [-C0,C0], zero outside twice this
interval, psi smooth supported on [-1,1] of integral one, and c
is the real-line integral of the first term. Here C0 is a large
absolute constant. On C0 h <= |u| <= 1/2, K=O(X^-60): in each
of the two smoothed half-lines the L short boxes contribute at
most (O(1)/C0)^L by the geometric progression bound, before a
factor O(X). Since the period mean is zero, c=O(X^-60).
The fixed-order derivatives of k(y)=K0(y/X)/X are O_j(1), by
the finite support in n. Consequently k_n=int K0(u)e(nu) du
equals chi(n)t^n+O(X^-60) (zero extension understood), k_0=0
exactly, and |k_n| <<_j L^3 (X/|n|)^j for n nonzero.

Define (d-grouping essential)
  Z_z(alpha)=sum_{d>=1} mu(d)d^(-1-z) sum_{a in Z} K0(alpha-a/d)
    =sum_{n!=0} k_n e(-n alpha) sum_{d dividing |n|} mu(d)d^-z .
This is entire: Fourier series gives the identity separately
for each d, and the resulting double Fourier sum converges
absolutely locally uniformly. On the support of W only a>0
contributes. There
  (d/dz) Z_z |0 = P(alpha)+O(X^-10)
by the divisor identity for Lambda, using j=30 beyond |n|>X^3
and K(alpha)=O(X^-60) for the missing constant background.
Hence it suffices to apply the mixed first derivatives at zero
to the integral of W(alpha)e(X alpha) Z_z(alpha)Z_r(alpha).
There is no conjugation. The error before this substitution in
the sharp triangle is O(X L^2) by BlueMirrorAssembly section 1.

## 2. The exact gcd identity and its continuation

For Re z, Re r >1 we can group absolutely by primitive fractions:
a denominator q has coefficient
  mu(q)/zeta(1+z) prod_{p|q} (p^(1+z)-1)^(-1).
Put M(s)=int_{x>0} K0(alpha-x)x^(s-1) dx. This is entire and
rapidly decreasing on fixed strips, with M(1)=0. Mellin inversion
for its primitive numerator sum gives the line integral of
  M(s) q^s zeta(s) prod_{p|q}(1-p^-s)
with measure ds/(2 pi i). Shift from Re s>1 to sigma=1/2-1/L;
there is no residue. Do this for each q before summing there.

For s,w both on sigma the two Mellin integrands together become
M(s) M(w) times the sum over squarefree g=(q,q') of
  R(s,z) R(w,r) A_g(s,w;z,r),
  R(s,z)=zeta(s)/zeta(1+z-s),
  D_p(s,z)=(1-p^s)/(p^(1+z)-p^s),
  A_g=prod_{p not dividing g}(1-D_p D'_p) prod_{p|g} D_p D'_p,
where prime denotes the second argument pair. Indeed the raw
single-prime weight b=(1-p^s)/(p^(1+z)-1) has b/(1+b)=D_p;
normalizing the factors 1+b+b' and bb' by (1+b)(1+b') proves
the formula. We use ordered pairs including the diagonal.

Continue this identity in both variables to Re z, Re r >-1/(2L).
The Euler expressions converge absolutely even summed over g
by sum_p p^(-1-1/L) << log L. Under RH the reciprocal zetas
are holomorphic there, of polynomial growth for fixed X on
closed substrips: integrate the standard unit-neighborhood
partial fraction bound on zeta'/zeta horizontally at height
>=3, with distance >=1/(2L) from zeros; near the pole use
holomorphy of the reciprocal. Rapid Mellin decay suffices for
the continuation, uniformly in alpha on the fixed compact band.
Thus the g sum is defined by continuation, not by reordering
a conditionally convergent unregularized fractional expansion.

Apply the product rule. At z=0 the functional equation gives
  R(s,0)=chi_FE(s),  R_z(s,0)=-chi_FE(s)(zeta'/zeta)(1-s).
Both are bounded by O((1+|Im s|)^(1/L) L log(3+|Im s|))
using Stirling and the same RH partial fraction estimate.
Only derivatives of A_g need Cauchy circles |z|,|r|<=1/(8L),
cost O(L^2). In particular no off-center ratio moment or large
logarithmic twist enters the arithmetic sum.

## 3. Separating the divisor coefficients

On the Cauchy circles write D_p=-p^(s-1-z) E_p with
E_p=(1-p^-s)/(1-p^(s-1-z)). Factor g^(s+w-2-z-r) out of A_g.
The remainder is the product over p of
   A_p + 1_{p|g} C_p,  A_p=1-D_p D'_p, C_p=E_p E'_p-A_p.
Expand geometrically in characters of tau=Im s, omega=Im w.
Their absolute coefficient norms satisfy
   ||A_p|| <=1+O(p^(-1-1/L)), ||C_p|| << p^(-1/2+1/L).
Hence we have separated unimodular factors in tau and omega
with the sole remaining arithmetic restriction l|g, where l
is squarefree, and total absolute coefficient weights b(l)
satisfying sum_l b(l) l^(-3/4) << L^O(1). No division by
an individual A_p is needed.

## 4. Reciprocal phase kernel

Fix a bin g~G with G>=H (allow interval cuts). For any real b
in a fixed compact set, L^B << T << X, and smooth amplitude
V(log(g/G)) of sup and total variation <=1, we have
  |sum_{g~G, l|g} mu(g)^2 g^(2 sigma-2-z-r) V(log(g/G))
                       e(T exp(b) G/g)|
    << G^(-1/L) l^(-3/4) L^-J
for any prescribed J by choosing C and B sufficiently large.
For l>G^.1 this follows trivially from counting multiples.
Otherwise write g=l n, n~M=G/l; expand mu(n)^2 and (n,l)=1
by h1^2|n and d|l,d|n respectively, with Moebius factors.
For step v=lcm(h1^2,d)>M^.5 the count is O(tau(l) M^.75)
by summing min(M^.5,M/h1^2) up to a constant. For smaller
steps set n=v m, m~P=M/v>=G^.45. On each subinterval the
sum of the bare phase is
  << P [exp(-c (log P)^3/(log(TP))^2) + 1/T]
by Suzuki, https://arxiv.org/pdf/1811.02556 Lemma 3, applied
to the parameter of size TP, by differencing prefixes
(or use the second derivative bound O(sqrt(T)+P/sqrt(T))
when T<=P). The exponent gains at least c' C^3 log L for
X sufficiently large depending on C, by monotonicity of
u^3/(L+u)^2. Sum 1/v <= sum 1/h1^2 for each d, absorb
tau(l) << l^.25, and apply partial summation including the
slow complex power. This proves the assertion. The constants
implicit in the band endpoints do not affect the log saving.

## 5. Operator estimate with all heights included

Partition X alpha~T smoothly. In the two M integrals let x1,x2
be the positive ratios and put
  y1=X(alpha-x1), x1=T exp(x)/X, x2=x1 exp(y/T),
  y2=X(alpha-x2)=y1+T exp(x)(1-exp(y/T)).
Here x is bounded, |y|,|y1| << L^3. The measure d alpha dx1 dx2
in absolute value is x1 x2/(XT) dx dy1 dy. Combining the two K0,
the powers and W leaves the prefactor (T/X)^(s+w-2), of size
O(X/T), times the amplitude
  F=(x1 W(alpha)) k(y1) k(y2) exp((2 sigma-1)x + sigma y/T)
times the smooth band cutoff. Indeed the factor x1 W accounts
for the missing power of x1. Every fixed x,y derivative has
size L^O(1) independent of B>=8. The phases remaining after
separating powers of GT/X are
  e(y1) e(T exp(x)) exp(i(tau+omega)(x+log(g/G))) exp(i omega y/T).

For each y,y1, change b=x+log(g/G) separately for every g.
The two Fourier inputs in tau,omega have product integrated
in b against precisely the kernel of section 4 with amplitude
F(b-log(g/G),y,y1), paying L^O(1) for variation. By Plancherel
and Cauchy this costs the kernel supremum times the two L2
norms. For heights <=8T each norm is << sqrt(T) L^O(1)
by section 2. Character shifts have no cost.

For clarity on the tails, partition larger heights into rectangles
with max height comparable to 2^m T, m>=1. Each input norm
on a rectangle is << 2^m sqrt(T) L^O(1). If |omega| comparable
to this maximum integrate by parts ten times in y, giving
(T/omega)^10 and fixed derivatives of F. Otherwise |tau+omega|
is comparable to the maximum and we integrate by parts ten
times in x; differentiating the carrier leaves the same carrier
times O(T^10) with the same bound for one further derivative
of this multiplier (not of the carrier). Separate the normalized
inverse tenth power of the sum frequency by a smooth cutoff
away from zero and Fourier inversion, with bounded L1 norm
in scaled variables. These common translations also have no L2
cost. Hence the net extra factor is O(2^(-8m)), summable.
All integrations by parts precede taking kernel suprema.

The y,y1 volume, section 3 weights, Cauchy costs, number of T
bins and sum_G G^(-1/L) << L pay only a fixed power of L,
independent of B,C. The two norms cancel T in X/T. Choose J
above that fixed power plus A, then B,C accordingly. This proves
the claimed estimate of the whole regularized large-g tail.

