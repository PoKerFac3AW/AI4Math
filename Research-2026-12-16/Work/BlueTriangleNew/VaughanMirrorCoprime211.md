# Coprime full determinant window, two real 211 packets at the same center

Paper result under ordinary RH. This uses a different completion
from VaughanMirrorSignedFull and VaughanMirrorSignedEqual. It applies
at g=1, including pairs where BOTH denominators are in a small
fixed exponent neighborhood of T^(4/7). It is not a result for the
unrestricted denominator sets: the two short primes on each side
obey a joint harmonic budget, and the long prime has a smooth
logarithmic profile. There is no remaining cutoff on k or on the
small factors of the cofactor.

## 1. Statement

Use precisely BlueMirrorAssembly, L=ceil(log(2X)), T~X alpha on a
smooth middle shell, X^.91<=T<=X. For squarefree q write q=y p,
with p a prime of log_T exponent in (.283,.288) and y<=T^.30.
Require every prime factor of y to be below T^.16 (hence p is
unique), and y>=T^.28. Use ORIGINAL b_q times
                   ω(y) V(log_T p),                             (1)
where |ω(y)|<=1 and V is smooth compactly supported in the stated
interval, all fixed derivative bounds uniform. Suppose
             sum_y tau(y) |ω(y)|²/φ(y) <= C.                     (2)
One may use different weights on the two sides, independently.
Then the actual signed integral of
           W(alpha)e(X alpha) sum_{(q,q')=1} Zq Zq'
with both masks (1) costs O_C(X L) per shell, hence O_C(X L²)
over the indicated shells. In particular there is no conjugation,
no shift in X and no averaging in X. Both denominators exceed
T^.563, which exceeds sqrt(X L) for large X, and on gcd one
the lcm equals the product and exceeds X. Thus the requested
lcm restriction is exact. The entire determinant window of that
restricted sum is included, with no estimate by a sum of thin
determinant bands.

For the strict 211 example allow ALL 1<=x<=T^.009 at once and
write y=x p1 p2 with distinct primes p1,p2 of exponents between
.141 and .145. For each x independently the two primes are in
two arbitrary doubled intervals inside this range (the intervals
can coincide); arbitrary bounded joint weights on x,p1,p2 are fine.
Indeed x is identified from y by its small primes. On squarefree
y, tau(y)=4 tau(x). Each prime slot has reciprocal mass O(1/L)
by the elementary Chebyshev upper bound; the total cost in (2)
is at most
         O(L^(-2)) sum_{x<=T^.009} tau(x)/φ(x) = O(1).
For the last estimate use the Euler product for squarefree x
with factors 1+2/(p-1), or sum over the two factors of x and
use sum_{n<=Z} 1/φ(n)<<log(2Z). The y length is <=T^.299.
For example, both short intervals can be centered at T^(1/7)
for all x, or they can each move by the factor x^(-1/2) where
the resulting exponents still meet the support (and be clipped
to the allowed range elsewhere). Thus the result includes
genuine equal-scale packets. One can center y at T^(2/7)
across the entire cofactor range by using the slightly wider
allowed short exponents (.138,.145) and requiring y>=T^.28;
this only changes constants in the reciprocal bounds. V can be
one around 2/7. Its log-scale support may be as small as any
fixed neighborhood subject to these inequalities; it is NOT
an arbitrary dyadic indicator on the last prime.

## 2. A simultaneous divisor-vector bound

For every positive d let P_d(alpha) denote the sum of masked
Zq with d|q. Prove the vector estimate
    sum_d int phi(m/T) |P_d(m/X)|² dm/T << X L,                  (3)
where phi is a smooth nonnegative majorant on a slightly larger
doubled shell. Indeed with no cutoff theta in Zq this expression
is taken for the periodic Ramanujan expansion, and on the shell
restoring the cutoff costs a negligible error as in
VaughanMirrorSquare. If the shell is close to the upper
boundary one still has m/X<<L^(-2). One may choose the majorant
supported on [T/2,2T] after the usual fixed shell subdivision.

In the exact original signed product, insert
                1_{(q,q')=1} = sum_{d|q,d|q'} μ(d).
Apply Cauchy on the product space of d and m, with the phase
e(X alpha), the factors μ(d) and the bounded normalized multiplier
W(alpha)/H kept in the bilinear pairing, H=X/T. This proves the
statement from (3). A scalar positive estimate for the sum with
no d would NOT justify this step. In particular no summation over
uncontrolled common divisors is left. The saving is paid for
by (2), not by claiming pointwise phase cancellation in k.

Use the Mellin transfer in VaughanMirrorRough section 1 separately
on each component of this vector. Write s=1/2+it and
   A_d(s)=sum_{d|q} b_q ω(y)V(log_T p) prod_{l|q, l prime}(l^(1-s)-1).
The sum is finite, A_d(1)=0. It suffices to show
  sum_d int_{T/L^4<=|t|<=100T} |ζ(s) A_d(s)|² dt << T L.          (4)
The interpolation error in (3) per d is at most X^o(1) in
amplitude as before; there are <=T^.588 possible d, so these
errors fit after taking the vector norm. Other nonstationary
tails are arbitrarily small. The exponential end taper and the
integer center are unchanged.

## 3. Budget for the short register

The two ingredients here are VaughanMirrorCofactor section 1
and VaughanMirrorRough section 2. Use the same twisted second
moment of Bettin, Chandee and Radziwill, Theorem 1,
https://arxiv.org/pdf/1411.7764, with one bookkeeping change:
for B(s)=sum_{n<=Z} b(n)n^(-s), Z<=T^.31, |b(n)|<=X^o(1),
write F_v=sum_{v|n} b(n)/n and ||B||_G²=sum_v φ(v)|F_v|².
On the band of (4) the estimate is now
          int |ζ(s) B(s)|² dt << T L ||B||_G² + T^.67.            (5)
Indeed .15+.31*1.65=.6615<.67 and 1/3<.67. The original proof
bounding the logarithmic terms of the main quadratic form by
L ||B||_G² is unchanged. The published error estimate applies
on doubled intervals down to T/L^4, absorbing log powers and
the subpower coefficient bound with fixed slack. None of the
polynomial lengths approaches its limiting exponent.

Let P(t+u) be the smooth prime packet with support V as above
and terms p^(-1/2-i(t+u)), |u|<=T/(4 L^4). In the positive
bandlimited majorant from the second application of Guinand-Weil
in VaughanMirrorRough, choose the narrow bandwidth so its prime
power length is <=T^.01. This is possible since log T/log X
is bounded below. That argument gives
           |P(t+u)| << 1+|D(s)|,  |D_n|<< Λ(n)/log X,
where D is supported on prime powers, and multiplying by D
has bounded operator norm on G by VaughanMirrorCofactor (3).
Consequently for length(B)<=T^.30,
    int |ζ(s) B(s)|² (1+|P(t+u)|²) dt
                     << T L ||B||_G² + T^.67.                    (6)
This is a short polynomial input, not an assumption about
a long twisted moment.

## 4. Summing every d with the exact b_q

Use the logarithmic Mellin expansion, with residue z=0 and
new line z=-1/4+i u, of VaughanMirrorRough section 3. At the
residue the product for q=y p separates exactly. On the new
line allocate the real factor
      (3X/q)^(-1/4)=(3X)^(-1/4) y^(1/4) p^(1/4)
between the short and long pieces. Since y<=T^.30,p<=T^.288,
one may take out X^(-.09) and still absorb any fixed derivatives
in log_T p of the resulting profile: for instance keep
 (y/T^.30)^(1/4) with the short piece and
 (p/T^.29)^(1/4) with V, with scalar
          (T^.59/(3X))^(1/4) << X^(-.1025).
Their remaining complex twists are y^(-iu), p^(-iu). At z=0
the scalar and both real factors are 1.

Every nonempty d component is of one of two types:
  d=d0 with only small primes and d0|y; or
  d=d0 p0 with such d0 and a fixed large prime p0=p.
The short piece is the SAME in both cases, namely
   B_d0(s)=sum_{d0|y} c_y prod_{l|y, l prime}(l^(1-s)-1),
   c_y=ω(y) μ(y) y^(-1-iu) prod_{l|y}(1-l^(-1-z))^(-1)
times the allocated real short factor and scalar; here and below
products over l mean primes. For the residue take u=0.
In either case |c_y|<<|ω(y)|/φ(y), since on the new line
the local factors cost only X^o(1), absorbed by the scalar.
Ordinary coefficients of B_d0 are X^o(1) by divisor expansion.
By exact divisor inversion F_v(B_d0)=c_v 1_{d0|v}.
Thus
   sum_{d0} ||B_d0||_G²
      =sum_y tau(y) φ(y)|c_y|² << 1                             (7)
from (2). This is the full cost of the simultaneous Möbius
coprimality sieve.

For the first type of d the remaining large-prime factor is
bounded by O(1+|P(t+u)|), using exactly (4) of VaughanMirrorRough:
the p^(-1) sum over a fixed logarithmic band is bounded, and
the Euler-factor correction is absolutely summable. For the
second type its pointwise magnitude is O(p0^(-1/2)); sum the
squared factor over all p0 at cost O(1). By (5)-(7) and the
bound T^.30 on the number of d0 the right side for either type
in (4), before the vertical integration, is therefore
                 O(T L + T^(.67+.30))=O(T L).
The fixed-prime case is summed with its weight also on the
error term. A separate O(T^.67) error for every d=d0 p0
without this weight would not suffice.

For |u|<=T/(4 L^4) apply Minkowski in the common vector space
of d,t; the vertical scalar 1/(z² ζ(1+z)) is integrable by
ordinary RH as in VaughanMirrorRough. For larger |u| use the
unseparated bound O(X^(.5+o(1))) per d before the vertical
scalar, giving O(X^(.5+o(1)) T^(-1+ν)) per d for the tail.
Even summing its square over <=T^.588 values of d is harmless,
since 1/.91+.588-2<0 and ν is arbitrarily small. The ordinary
ζ second moment then finishes (4). This proves (3) and hence
the signed g=1 assertion.

Limit: for ALL short primes in fixed positive log-exponent
windows, the left of (2) can grow like L². This note does not
sum the above conclusion over those possible windows or
assert that the entire 4/7 square is solved.
