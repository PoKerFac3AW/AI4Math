# A parity-exact small-divisor model on the low physical band

Paper argument assuming ordinary RH. Take the original centered
von Mangoldt sequence f and the physical taper chi(n) exp(-n/X)
of BlueMirrorAssembly. Fix 0<delta<1/4. On the band

             L^12 <= X alpha <= X^(1/2-delta),                     (1)

one may replace BOTH copies of f in the signed middle integral,
up to O_delta(X L^2), by an explicit sequence supported entirely on

   n composite, Omega(n) odd and >=3,  Pmax(n) <= 2 sqrt(n).          (2)

Here Omega counts with multiplicity. In particular this excludes
all primes, all semiprimes, all even-Omega integers, and all
composites with a prime above twice the square root. The constant
2 can be any fixed number >1. This is NOT an estimate of the
remaining odd composite energy. No positive majorant is substituted
for the remaining signed coefficients.

## 1. Complementary divisors, including nonsquarefree n

Let lambda(n)=(-1)^Omega(n). Choose W(t) on t>0 nonnegative with
W(t)+W(1/t)=1, W(t)=1 on t<=1/2, W(t)=0 on t>=2, and W(exp x)
Gevrey of order 2. For instance integrate an even Gevrey bump.
Set

 B(n) = sum_{k|n} lambda(k) 2^omega(gcd(k,n/k)) W(k/sqrt(n)),
 R(n) = -log(n) B(n) 1_{n composite}.                            (3)

The exponent omega counts distinct prime factors. The unweighted
sum without W equals 1_{n=1}: on p^a with a>=1 its value is
1+(-1)^a+2 sum_{1<=j<a} (-1)^j=0. When Omega(n) is even, the two
coefficients on k and n/k agree, and pairing proves B(n)=0 for
n>1, including squares. When n=p m with p>2 sqrt(n), precisely
the divisors k|m can contribute and each has W=1. As (m,p)=1
the sum is 1_{m=1}. Thus R is supported on (2), and B(p)=1
for large primes. The coefficient 2^omega is essential: its
omission would leave a main family n=p m^2.

The exact identity for use in estimating the model is

 B(n)=sum_{c^2|n} mu(c) sum_{d|n/c^2} lambda(d) W(d/sqrt(n/c^2)).  (4)

Indeed k=c d, and c runs through squarefree divisors of both
k and n/k. Then mu(c) lambda(k/c)=lambda(k) whenever c is
squarefree. Nothing was approximated by squarefree support.

## 2. The short-square part is invisible

Use C=X^(delta/3). For c<=C and n on the taper, (4) has
D=c^2 d<=3 C sqrt(X). Every term in the Fourier transform of
log(n) times the truncated (4) is a signed copy of

  sum_{j>=1} chi(D j) exp(-D j/X) log(D j)
               W(d c/sqrt(D j)) e(-D j alpha).

Since D alpha<=3 X^(-2 delta/3), no nonzero integer alias occurs.
For j0=floor(L/4) the l1 norm of the j0-th difference of its
weight, extended by zero, is at most
       O( (X/D) L (C1 D L^4/X)^j0 ).
Here and below constants C1 do not denote the square cutoff C.
Indeed a difference of step D is a sum of D unit differences;
the rising and falling ramps of chi have sup norms of successive
differences bounded by (C1 L^3/X)^j up to j0, using one box
per difference. On the region n>=X/(2L^2), the smooth log,
exponential and W factors have j-th derivatives bounded by
O(L (C1 L^2/X)^j (j!)^2), by composition on the logarithmic
coordinate. This region contains every needed translate since
j0 D=o(X/L^2). Use the discrete product rule and support size.
Hence the above sum is O((X/D)L(C1 L^4/(X alpha))^j0).
On (1) this survives summation over all c,d with arbitrary
inverse power saving. The same argument removes the constant
background 1. This estimate is independent of RH.

## 3. Large squares by a convergent Mellin correction

For a sequence b denote its tapered Fourier transform by
   P_b(alpha)=sum_n b(n) chi(n) exp(-n/X) e(-n alpha).
If B_> is the part c>C of (4), we claim uniformly on doubled
T bands in (1),

  integral_{T<=m<=2T} |P_{log(n) B_>}(m/X)|^2 dm/T
                         <<_delta X^(1-delta/5).                  (5)

Here and below when restricting a boundary shell use its full
doubled band, with T>=L^12/2. Put eps=delta/1000. The Mellin
transform Wtilde(z) with convention W(t)=int Wtilde(z)t^(-z)
dz/(2 pi i) on Re z=eps satisfies
 |Wtilde(eps+i v)| <<_eps exp(-c sqrt(|v|))
by integrating once onto its compact derivative, then by the
Gevrey bound. Truncate at |v|<=L^3 with negligible error even
in absolute sums over n. For fixed z the Dirichlet series
of the resulting coefficients before log(n) is

   A(s,z)=(sum_{c>C} mu(c)c^(-2s))
           zeta(s-z/2) zeta(2s+z) / zeta(s+z/2).                 (6)

Indeed write n=c^2 d j. The Mellin factor is (j/d)^(z/2)
and the Dirichlet series of lambda is zeta(2w)/zeta(w).
Initially use Re s=2. Shift to sigma=1/2+2 eps. RH permits this
shift with only the pole s=1+z/2. On the new line

       |A(s,z)| <<_eps C^(-1/2) (2+|Im s|+|v|)^(4 eps).          (7)

For the c tail, ordinary RH gives
 sum_{c<=V} mu(c)c^(-2i t) <<_eps V^(.5+eps) (2+|t|)^eps
by Mellin inversion of a half-integer smoothed endpoint on
dyadic intervals and shifting to .5+eps/2. Specifically the
log transforms divided by the scale to the real part are
O_j((1+|w|)^(-1)(1+|w|/V)^(-j)); use the RH reciprocal-zeta
bound with exponent eps/4 and sum the intervals. Partial
summation now gives (7) for this factor; the zeta quotient
uses only ordinary RH with both relevant real parts separated
from 1/2, and zeta(2s+z) converges absolutely.

For detail on the taper, replace chi(n) exp(-n/X) by a smooth
A0(n/X), supported on [1/(2L^2),3], with negligible pointwise
error and sup norm O(L^3). Construct it by integrating K(beta)
e(X x beta) on |beta|<=C2 L^3/X and multiplying by a compact
Gevrey-2 envelope equal to one on [1/L^2,2] (enlarge slightly
to include the floor at the lower endpoint). The error at integers
is negligible by the ramp bound of BlueMirrorAssembly. Its j-th
derivatives for j<=floor(L/4) are O(L^3(C3 L^4)^j), by direct
differentiation and the envelope construction. Put
     I_m(s)=int_0^infty A0(x) log(Xx) e(-m x) x^(s-1) dx.
The shifted integral is A(s,z) X^s I_m(s) integrated vertically.
At the residue s=1+z/2 the integral I_m is negligible to any
inverse power by integrating by parts floor(L/4) times against
e(-m x): derivatives of x^(z/2) cost at most (C3 L^5)^j
on this support, and m>>L^12. The other factors at the residue
are polynomially bounded. For |Im s|>T L^12 the same number of
integrations in log x shows negligible total, since logarithmic
derivatives in the integrand after excluding x^(i Im s) cost
at most O(L^C (C4 T L^6)^j) at order j. Bounds with fixed
constants for fixed X justify the preliminary shifts at infinity.

Finally extend the squared m integral of the truncated vertical
integral to the entire real line. Plancherel in m and then log x,
using the support and sup bound of A0, gives at most

    O(X^(2 sigma) L^C)
           integral_{|t|<=T L^12} |A(sigma+i t,z)|^2 dt.

Indeed the remaining multiplier in x after the first Plancherel
is |A0(x) log(Xx)|^2 x^(2 sigma-1) against dx/x. Divide by T
and integrate z by Minkowski. Since C=X^(delta/3), (7) proves
(5), with room for all the stated logarithms.

## 4. Assembly

On the support, f(n)-R(n)=log(n) B(n)-1 plus the higher prime
power contribution. Its latter l1 norm is O(sqrt(X)) by
Chebyshev at each power. Thus by §§2-3 at every shell in (1)
the weighted L2 norm of P_f-P_R for measure d alpha/alpha is
O_delta(sqrt(X)). The corresponding P_f norm is O(sqrt(X) L)
by BlueMirrorAssembly (2) and the dyadic box estimate there.
The signed multiplier has modulus O(1/alpha). Cauchy pays
O_delta(X L) per shell for the replacement in the square, hence
O_delta(X L^2) in total, also with an arbitrary bounded shell
mask. No condition on the sign of R is used. The complementary
frequencies and the correlation of the coefficients (3) on
the support (2) are not bounded by this argument.


## 5. Stronger projection: force a small prime at the physical frequency

Fix a doubled band T<=X alpha<=2T in (1). Choose any fixed
0<rho<delta/4, put K=T X^rho and use a smooth Gevrey cutoff
w(t)=1 for t<=1, w(t)=0 for t>=2. Write
    h(n,k)=lambda(k) 2^omega(gcd(k,n/k))   (k|n),
    A(n)=sum_{k|n} h(n,k) log k w(k/K).
In the same signed estimate the two copies of f can now be
replaced by the following, up to higher prime powers:
   
    R_T(n)=(lambda(n)-1) A(n)   on non-prime-powers,
           0                    on prime powers.                  (8)

It is supported only where
     Omega(n)>=3 is odd, n has two distinct prime divisors,
     Pmin(n)<=2K,  Pmax(n)<=n/K.
Moreover on integers with exactly three prime factors it vanishes
unless some prime factor is <=2K. These statements concern the
taper support. Thus one can discard the entire family all of
whose prime factors exceed 2 T X^rho, even when those integers
are odd composites; no zero-spacing hypothesis is involved.
The formula depends on T, so apply the replacement shell by shell.

First observe the exact identity
    sum_{k|n} h(n,k) log(n/k) = Lambda_odd(n),
where the right side agrees with Lambda on odd prime powers
(p to an odd exponent) and is zero otherwise. Indeed all but
one local factor in each log derivative are the unweighted sums
of §1, hence vanish for two or more prime divisors. At a single
prime p of exponent a, divide by log p: the coefficient is
  a+2 sum_{1<=j<a} (-1)^j (a-j),
equal to 1 if a is odd and zero otherwise.

Split the left side into
    C(n)=sum_{k|n} h(n,k) log(n/k) (1-w((n/k)/K))
and lambda(n) A(n), by replacing k with n/k in the second piece.
We claim BOTH C and A are negligible in the sense of (5), with
delta/5 there replaced by rho/5. Indeed in C the contributing
k satisfy k<=2 X/K; in A they satisfy k<=2 K. For c<=X^(rho/3)
in (4), the physical step is c k and for either piece
   c k alpha << X^(-2rho/3)+X^(-2delta+4rho/3).
For fixed c,k the dependence on n is either constant or the smooth
function log(n/k)(1-w(n/(k K))). Its j-th derivatives have the
same bounds on the support as §2. Thus §2 applies without
any change to the phase or sampling range.

For c>X^(rho/3) use (6)-(7) with eps=rho/1000 and new factors
as follows. In the general expansion n=c^2 d j, k=c d,
n/k=c j. For A Mellin-invert the function log(K x) w(x)
at x=k/K on Re z=eps; for C use log(K x)(1-w(x)) at x=(n/k)/K
on Re z=-eps. Both transforms decay as O_eps(L exp(-c sqrt(|v|)))
because in the log variable the noncompact ends are exponentially
damped on their respective lines and differentiation preserves
the Gevrey bounds. Apart from the common factor
    K^z sum_{c>X^(rho/3)} mu(c)c^(-2s-z)
the two Dirichlet series are respectively
    zeta(s) zeta(2s+2z)/zeta(s+z),     zeta(s+z) zeta(2s)/zeta(s).
Use sigma=1/2+3 eps. Here Re(2s+z)>=1+5 eps and the same twisted
Mobius tail bound applies. The new K^z costs at most X^eps,
and the only poles crossed are s=1 and s=1-z respectively.
Both have negligible residues as in §3 (now omit log(Xx) from
I_m). All the same Plancherel estimates prove the claimed result.

Thus f is replaceable by (lambda(n)-1) A(n), with cumulative
O(X L^2) error by §4: the difference between Lambda and
Lambda_odd is supported on higher powers. Primes in the taper
are larger than 2K, so A vanishes there. On odd powers p^a
with a>=3 the coefficient is O(L) times the divisor count;
there are O(X^(1/3)L) such integers, negligible here even at
the level of l1. This proves (8).

Finally for n=p m with p>n/K we have m<K and p>2K on the taper
for large X. All contributing k divide m, and every k|m occurs
with w=1. Since Omega(m) is even whenever (8) can be nonzero,
the full linear sum on m gives A(n)=lambda(m) Lambda_odd(m)=0.
The smallest-prime restriction is immediate from k<=2K and
log 1=0. The earlier 2 sqrt(n) upper bound is available under
(3), not asserted simultaneously with the new smallest-prime
restriction of (8).
