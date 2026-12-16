# Exact real-shift damping and a harmless signed cross term

Paper lemma under ordinary RH. It is not a solution of the small-gcd
problem. For each fixed 0<a<1 define on positive integers
  J_a(n)=sum_{d|n} mu(d)d^(-a)=prod_{p|n}(1-p^(-a)),
  c_a=1/zeta(1+a),     Q_a(n)=J_a(n)-c_a.
If f(n)=Lambda(n)-1 and b(n)=log(n) Q_a(n), then for the complete
sharp triangle at integer X,
   S(f,f)=S(f-b,f-b)+O_a(X log²(2X)).
No Fourier localization or denominator selection is required. The
new raw arithmetic term Lambda(n)-log(n) J_a(n) is p^(-a) log p on
primes. The accompanying deterministic centering c_a log n-1 must
NOT be removed. Neither taking a=0 in this identity nor differentiating
the bound at zero is justified.

## 1. A line of exact modulus

The Dirichlet series of Q_a is
 C_a(s)=zeta(s)/zeta(s+a)-c_a zeta(s).
It is regular at s=1. Under RH there is no pole from 1/zeta(s+a)
in Re s>=sigma=(1-a)/2. Write zeta(s)=chi(s)zeta(1-s). Since
1-s=conj(s+a) on that line,
 |zeta(s)/zeta(s+a)|=|chi(s)| <<_a (1+|Im s|)^(a/2).
For the other term use only the ordinary mean square to the right
of 1/2 (or the elementary Dirichlet polynomial mean square applied
to the approximate functional equation). Thus
   int_{|t|<=T} |C_a(sigma+it)|² dt <<_a T^(1+a),   T>=1.
The shifted line is crucial: no subpower factor occurs.

## 2. The short windows

For integer h<=Z,
 sum_{0<=x<=Z} |sum_{x<n<=x+h} Q_a(n)|² <<_a Z h^(1-a).      (1)
Here is the detail at sharp endpoints. Let R(v)=sum_{n<=v}Q_a(n).
The inverse Mellin transform of C_a(s)/s on sigma represents R in
weighted L². Indeed the quotient is square integrable on this line
by section 1, as a<1. Test against smooth compactly supported functions
of log v, shift from Re s=2 with their rapidly decaying transforms,
using polynomial growth on the intervening strip under RH, then use
Plancherel and uniqueness of distributions. The values at the integers
are irrelevant; R is constant on each interval [j,j+1), so integer
short-window squares equal integrals on these intervals, not just
samples of an L² function. In particular
  int_0^Z |R(v)|² dv <<_a Z^(2-a).
This handles x<=h in (1). For x~M>=h split the inverse transform at
T=M/h as in MirrorConvolutionEnergy. The high-frequency squared cost
on [M,3M] is O_a(M^(2-a) T^(a-1)) by dyadic Plancherel. For the low
part use the derivative integral over the translation length h, giving
 O_a(h² M^(-a) T^(1+a)).
Both are O_a(M h^(1-a)). Summing geometrically proves (1).

## 3. Taper and assembly

Use the upper ramp u_X and exponential weight of BlueMirrorAssembly.
With v_X(n)=u_X(n) log n on positive integers and zero otherwise,
   ||D_h(v_X Q_a)||_2² <<_a X h^(1-a) log²(2X),  1<=h<=X.     (2)
To justify the log at the lower end take a smooth dyadic partition on
n~Z for 1<=Z<=O(X), with weight sup O(log(2X)) and first differences
O(log(2X)/Z). For h<=Z, (1) and Abel give the square-root bound from
(2) with X replaced by Z; windows starting below 1 use the prefix
integral bound in section 2. For h>=Z apply Q_a=Delta R to the weighted
block. The product-rule term ||weight R||_2 is
 O_a(log(2X) Z^(1-a/2)); the l1 norm of the difference-weight times
shifted R is O_a(log(2X) Z^((1-a)/2)) by Cauchy. Convolving the latter
with the h-box costs sqrt h. These two terms sum geometrically for
Z<=h and cost O_a(log(2X) h^(1-a/2)), acceptable since h<=X.
The dyadic bounds for Z>=h likewise sum geometrically.

On each dyadic frequency shell of scale 1/h (including the central
interval of radius O(1/X) with h comparable to X), the integral of
the tapered b transform squared with measure d alpha/(1/X+|alpha|)
is therefore O_a(X log²(2X) h^(-a)), by the geometric box bound
using a fixed sufficiently small multiple of h. The corresponding
f bound is O(X log²(2X)) by BlueMirrorAssembly (2). Cauchy and
sum_{dyadic h} h^(-a/2)<<_a 1 pay for both new cross terms and the
b square. Fourier coefficient extraction with the exponential
triangle kernel is exact because the upper ramp equals one through X.
This proves the stated sharp signed identity.

## 4. An exact restriction to integers with two distinct prime factors

Fix 1/2<a<b<1. The preceding proof also applies to Q_a without the
log weight. Define for n>=1
  W(n)= (c_b Q_a(n)-c_a Q_b(n))/(c_b-c_a),
  Z(n)= log n W(n)-Q_a(n)/(1-c_a).
Here c_b>c_a, and both denominators are nonzero fixed constants.
On all n with at least two distinct prime factors put
  r(n)=-1-Z(n),
and put r(n)=0 on all other positive integers. Then
   S(f,f)=S(r,r)+O_{a,b}(X log²(2X)).                             (3)
Indeed on primes W(p)=1+O(p^(-a)), Q_a(p)/(1-c_a)=1+O(p^(-a)),
so e=f-Z-r has size O(p^(-a)log(2p)) there. On higher prime powers
it costs O(log(2n)), and at 1 it is bounded. Consequently
 sum_{n<=2X}|e(n)| << sqrt X
by a>1/2 and the elementary Chebyshev prime bound summed over powers.
For the full tapered e, Young's inequality gives
 ||D_h(u_X e)||_2² << X h.
In the cross term with f one should retain the more precise shell bound
X (1+log(X/h))² of BlueMirrorAssembly (2). Summing Cauchy over dyadic h
then costs O(X log²(2X)). The e square costs O(X log(2X)) and its
cross with Z is covered by section 3. This proves (3). The residual
still has signed divisor weights. In particular (3) does not claim
that discarding primes from f without the two compensators is valid.

