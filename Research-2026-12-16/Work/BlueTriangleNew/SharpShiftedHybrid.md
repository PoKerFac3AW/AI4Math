
# A single-centre mixed prime sieve at the high-shift end

Paper estimate, not Lean. Write dmu, T, psi as in SharpTranslateFourth.
Fix gamma>0. Set L=log(2A), J=log(2L), kappa=10^(-10),
 K=max(1,A/H),   K<=A^kappa,   H<=8A,   A^2.99<=N<=A^3.01.
No averaging in N. For b_r supported on positive r<=A^1.55 all of
whose prime divisors exceed A^(gamma/u), 1<=u<=c_gamma J, we have
  integral |T(chi) sum_r b_r chi(r)|^2 dmu
        <<_gamma A H sum_r tau(r) |b_r|^2.          (M)
For fixed u the divisor weight is bounded. For u>c_gamma J with
A^(gamma/u)>=2 the same estimate holds with extra factor J.
In particular two rough factors each of length N^(.25+o(1))
can now be joined to T in one Cauchy bucket in this range. This
addresses the four-balanced obstruction at the very high-shift end,
not at all shifts.

## 1. A conditioned density

Take A^1.01<=X<=A^1.56. In the radius 1/X additive fraction count
D(theta) of SharpRoughPrimeSieve impose also
                {N/p} in I,    |I|=1/B, B=ceil(16K).
Write D_I for this count. We claim the original bounds hold divided
by B, with the SAME exceptional set E intersected with {D>0} of
SharpRoughPrimeSieve (3),(7):
 D_I << A^2/(X B L) times [1 + J 1_E(theta)].                      (1)
Use the basis of SharpPrimeModulusSieve. One primitive line is
harmless. In the other case p=ci+dj, |i|<=U, |j|<=V, U>=V>=1,
 U V comparable to A^2/X,  |c|U, |d|V << A.
If V>=A^.02, choose the direction with the larger of |c|U, |d|V,
which is >>A if there is any point. If V<A^.02 choose c, so
U>>A^.42. Denote the chosen coefficient by a, length bound by W.
In both cases W>=A^.02, 1<=|a|<<A/W. With the other coordinate
fixed we count p=ai+b in [A,2A), |i|<=W (relabel the coordinates).

We detail the cancellation uniformly on subprogressions modulo
m<=A^(2*10^(-9)), for frequencies 1<=l<=A^(10^(-8)). Set
beta=log_A(A/|a|), w=log_A W, r=floor(2.05/beta)+1.
For large A, 3<=r<=110. The absolute r-th derivative in the
subprogression variable of lN/(ai+b) is comparable to
 lambda=(lN/A)(|a| m/A)^r << A^(-.03).
Also (W/m)^r lambda >> A^.13. Indeed in the first case w=beta+o(1),
while in the second w>=.41 and
 r(beta-w) <= (2.05+beta)(1-.41/beta) <= 1.80
if beta>=w (otherwise trivial). The derivative ratio is bounded.
Theorem 1 of Heath-Brown, https://arxiv.org/pdf/1601.04493 ,
gives a bound O((W/m) A^(-10^(-7))) for the exponential sum:
before an arbitrarily small epsilon loss the relative terms are
 lambda^(1/(r(r-1))), (W/m)^(-1/(r(r-1))),
 ((W/m)^r lambda)^(-2/(r^2(r-1))).
As absolute bounds these are increasing in interval length, so a
shorter intersection is harmless. Erdos-Turan up to A^(10^(-8))
therefore gives count length/B plus O(1+W A^(-9*10^(-9))) on each
progression, with length the number of integers therein.

For (a,b)=1 use the elementary squared sieve of SharpRoughPrimeSieve
section 1 with level D0=A^(10^(-9)), primes not dividing a. Each
pair of weights restricts i to one progression modulo [d,e].
Since sum |lambda_d| << D0^2 the errors above contribute
 o(W/(B L)). The main term is << W/(B G), and
 G >> L phi(|a|)/|a| by factoring each unrestricted squarefree
divisor <=D0 into its part supported on primes dividing a and the
rest. Noncoprime b contributes only O(L) primes per fixed coordinate.
If the other length is >=L^.1, sieve that coordinate for coprimality
to a exactly as in SharpRoughPrimeSieve section 2, canceling the
totient cost; otherwise a=c and the same exceptional arcs and
punctures apply. This proves (1).

## 2. The common bucket polynomial

The Poisson formula for T/sqrt(H) up to a unit factor is
 K^(-1/2) sum_{0<|k|<=4K} w(k/K,p/A) chi(k) e(kN/p)
with smooth uniformly bounded weights and derivatives; the sign
of the phase depends only on the Fourier convention and is immaterial.
Separate the two signs using chi(-1) and Cauchy. On I_i=[i/B,(i+1)/B)
write the phase as e(k i/B) e((k/B)(B{N/p}-i)). Fourier-expand the
second exponential times w in the two variables B{N/p}-i and p/A
on fixed enlarged intervals with smooth cutoffs. The coefficients
decay rapidly in both indices uniformly in k and do not depend
on i or p. By Minkowski it suffices to use one weight |v_k|<=1,
common to every bucket, and polynomial
 F_i(theta)=K^(-1/2) sum_{k<=4K,r} v_k b_r e(k i/B + k r theta).
Here k is positive; the negative sign has the same proof. We will
take X>=4K max r. For the good density term in (1), Gauss expansion
and local Sobolev exactly as in SharpPrimeModulusSieve cost, after
normalization by A, at most a constant times the average over i of
 integral_0^1 (|F_i|^2 + X^(-2)|F_i'|^2) dtheta.
This is << sum |b_r|^2 by DISCRETE ORTHOGONALITY in i first, since
B>4K, then orthogonality in theta. In particular there is no loss
from product multiplicities, even for arbitrary coefficients. With
the J loss the same argument already proves the unrestricted bound
for u>c_gamma J, taking X=max(A^1.01,4K max r).

## 3. Removing the extra J

For u<=c_gamma J and r<=A^.97 use Cauchy, SharpTranslateFourth
(1), and SharpRoughPrimeSieve (10) on the square of the arithmetic
polynomial (length <=A^1.94); its coefficient square mass is at
most (sum tau(r)|b_r|^2)^2 by Cauchy on divisors and submultiplicativity.
Split the remainder into a fixed number of power intervals
R A^(-.04)<=r<=R with A^1.01<=R<=A^1.55 and put X=4K R.
The bad-density cost above is now bounded by
       J/K sum_{k<=4K} integral_E |G(k theta)|^2 dtheta,
 G(t)=sum_r b_r e(rt),
plus the same expression with b_r replaced by (r/R)b_r, by the
same orthogonality over ALL buckets. It suffices to gain 1/J in
each integral.

Write V0=L^.1, and for every exceptional arc a/c+beta set
 g=gcd(k,c), d=c/g, A'=Ag/k.
Under t=k theta the center becomes a reduced fraction mod d, with
at most g preimages mod c for fixed g,d, and the Jacobian is 1/k.
Consequently the integral is at most the sum over g|k with weight
g/k of the sum of integrals over reduced fractions of denominator
 d<<V0 R/A',   |t-a'/d|<<V0/(A'd).
For d<=R/(4A') we have c<=kR/(4A)<=X/(4A), hence the puncture
 |t-a'/d|>=1/(4A'd).
These are precisely the integral bounds from SharpRoughPrimeSieve
sections 4-5 (that proof estimates the SUM over arcs, not just
their union). Take delta=.20: R<=(A')^1.80 and R A^(-.04)>=
R (A')^(-.05) for large A. Since A'<=A, the roughness condition
persists. Thus the cost per g before its weight is
 << exp(C_gamma u) J^2/L sum |b_r|^2
by section 7 of that proof. Summing g/k costs at most O(J) by
Mertens, and choosing c_gamma sufficiently small absorbs the
overall exp(C_gamma u) J^4/L. This proves (M). The divisor weight
is needed in this argument only for r<=A^.97.

The single-centre input is essential: one does not have the
conditioned density (1) by simply assigning arbitrary phases to p.
The small constant kappa marks a real limitation: this proof does
not give uniformity for A/H an arbitrary power of A.


## 4. A consequence for the entire endpoint strip

In the precise setting and notation of SharpRoughBands we may
also take the whole range
  h>=1/3-10^(-11),    A<=sqrt(N/H)/J.
The total of this union with all larger prime scales is O(N L^2)
under ordinary RH, where L=log(2N), J=log(2L) here. This conclusion
uses SharpRoughTerminal and (M). It does not cover the complementary
central range or the intermediate shifts.

As in SharpRoughBands remove A<=sqrt(N/H)/L^C first; in the rest
A=N^a with a=(1-h)/2+o(1). Only H<=8A can occur, giving
h<=1/3+o(1) and hence the hypotheses of (M) since
 (a-h)/a <= 4.6*10^(-11)+o(1).
Use SharpRoughBands sections 1-3 with fixed e=10^(-8) and
gamma<e/100. Keep exactly the same trigger and stopping test
 x1<a+e, x2<a-3e,
but replace the grouping at a successful test by TWO groups.
One can select a group of upper weight in [h+e,.515]. Indeed
if x1>=h+e take it alone. If x1<=.18 take atoms successively
until the lower threshold is reached. Otherwise start with x1
and add all atoms <=.18 until reaching that threshold. Every
successful crossing has weight <=h+e+.18<.515. If unsuccessful
the remaining atoms have total weight >=1-o(1)-h-e=2a-e-o(1),
so there are at least three of them by the x2 constraint.
With x1 these make four weights >.18. Every pair exceeds h+e;
unless some pair works, two disjoint pairs have combined weight
>1.03, contradicting the total upper bound 1+.06e.

The selected group therefore has length <=A^1.55, the other
length <=N^(1-h-.94e)<=A^(2-e). Use Cauchy on T times the first
group against the second. For the first use (M); for the second
use SharpRoughPrimeSieve section 7, or SharpPrimeModulusSieve on
late branches. On those late branches there is no roughness
requirement in the bound with extra J in section 2 above.
The coefficient estimate (3) of SharpRoughBands holds for each
group separately, even with an additional tau(r), since its
prime-power majorant is still polynomial of fixed degree in
the multiplicity. The same coloring works with two colors, and
all outside scalars remain <=1 before coloring. Thus the labeled
estimate in section 4 there now has R_j^* to exponent 1 instead
of 3/4, still absorbed in the tail by the same trigger. This gives
 O(A sqrt(N H) L J)
per critical box for all stopped nonprincipal contributions.
The principal, nonunit, mask and small-prime-power terms are as
in SharpRoughBands since H<=N^(1/3+o(1)). Terminal branches use the
single-variable Poisson argument of its section 5 or the double
completion of SharpRoughTerminal; when H>4A the entire nonprincipal
expression is zero by the exact Poisson support of T. Summing
geometrically in A then over O(L) possible H proves the assertion.

