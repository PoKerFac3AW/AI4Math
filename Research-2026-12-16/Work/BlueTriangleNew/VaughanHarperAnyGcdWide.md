# Signed deletion with arbitrary common-divisor coefficients down to a smooth tail

Paper theorem, ordinary RH. Use VaughanHarperAntiSpokes (VAS),
VaughanHarperWindows (VHW), and the prime-carrier method of
BlueHarperPrimeCharge (BPC). This does NOT need the Suzuki
long-divisor deletion, the moving DI estimate, or any cancellation
of a prescribed sequence of Mobius coefficients.

Let X^rho<=T<=X with fixed .8<rho<1 on a genuine middle shell, L=log(2X), J=log L.
Choose two arbitrary intervals independently within
   sqrt(X L)<q<=T^theta,     sqrt(X L)<q'<=T^theta.
Here 1/2<theta<3/4 is fixed. Fix constants b,c such that
   1-rho < b < rho/4,  max(2b/rho,2theta-1)<c<1/2.
Write P_D=sum_{q in I,D|q} Zq and P'_D analogously, with the
original b_q. Let B_D be their nonconjugate pairing with the
original e(X alpha) W(alpha) shell multiplier. For every fixed
A>0 and C sufficiently large in terms of A,

  sum_{D: Pmax(D)>L^C} tau(D) |B_D| <<_A X L^-A.                (1)

No doubling restriction is needed in (1). Absolute values are
OUTSIDE each integral; Pmax(1)=1. Moreover if each interval
lies in one doubled interval (possibly different), for each
fixed a>0 there exists a fixed K=K(a) such that, with

  Dstar=exp(K J log J / log log J),

  sum_{D>=Dstar} tau(D) |B_D| <<_a X L J^-a.                    (2)

Thus ANY complex multiplier |f(g)|<=1 on g=gcd(q,q') vanishing
below Dstar has cost O_a(X L J^-a) on such a pair. By taking
its phases after integrating, even the sum of absolute individual
EXACT-g pairings for g>=Dstar obeys this bound. These are not
bounds for the remaining very small g or an arbitrary matrix
of individual pair weights. In particular, (2) is not itself
a coprime estimate. For two intervals near T^(4/7) above sqrt(X L), the full
unrestricted product costs O(X L) by VHW, so the entire initial
segment g<Dstar taken TOGETHER also costs O(X L).

## 1. First use the signed displacement to restrict all m p

Prove (1) with arbitrary coefficients |lambda(D)|<=tau(D).
VAS removes D>=X^b at cost O(X^(2-rho-b+o(1))), with no condition
on the prime structure or on the signs. In the rest put
D=m p squarefree with p its largest prime, p>L^C. Split p in
doubled intervals [P,2P), starting at L^C. The inequalities
P<=p, m p<X^b are essential; in particular m P<X^b.
At fixed m absorb all prime tests in a coefficient of modulus
<=1 after factoring out 2 tau(m). We shall estimate each m
separately, and recover the needed harmonic m weight in BOTH
the mean and the supremum.

As in BPC section 1 replace b_q by mu(q)/phi(q) using RH, at
power-saving cost even in the summed vector with weights
tau(D). Indeed sum_{D|q} tau(D)=3^omega(q) on squarefree q,
and its reciprocal-phi sum to X is O(L^3) by the Euler product.
Smooth the two log intervals at width L^-B by convolution,
where B is a large fixed number chosen before C. The edge
squared VHW cost divided by XL is O(L^(3-B)+X^(-.2)).
To verify this, sum first over D<=X^b. Near an endpoint R,
write q=D n; the 1/phi(n) sum is O(L*(L^-B+D/R)) by the
trivial n/phi(n)<<L. Sum tau(D)/phi(D)<<L^2. The same bound
applies to either endpoint and VHW permits a fixed enlargement
of the upper limit. Cauchy against the full vector already makes
these errors negligible after B is large enough. Smooth
interpolation of the physical taper and removal of kernel tails
cost a fixed power as in VHW.

Now use exactly BPC (1) with E=1, r a multiple of m, q=p r.
Keep only the main term with taper a(p n/X) and phase
e(-p n alpha), and remove the exclusion p not dividing r
in that term by extending the smoothed interval rule to p r.
In the VHW squared mean, the discarded part costs
   O(X L^O(1)/(p^2 phi(m)))
per m,p. For the term with coefficient 1/(p-1) this follows
directly at physical length X. For the extra p|r use length
X/p, frequency T, and sum_{mp|r} 1/phi(r)<<L/phi(mp).
The period formula has c_r(n), not c_r(p n), after extension.
All r exceed 1 and are <=2T^theta; fixed length slack holds.
The sum with weight tau(m) is small since
sum tau(m)/phi(m)<<L^2 on this support and sum_{p>L^C}p^-2
is O(L^-C). Cauchy as in BPC suffices with C large. The cost
of the full squared vector used here has only fixed log powers.

## 2. The spacing improvement at fixed m

Write Y=X/P and alpha=T z P/(X p). Separate the smooth factors
in p/P as in BPC section 2: two interval weights for fixed r,
two physical tapers, and the normalized outer weight. The
resulting Fourier series have summable coefficients at total
cost L^O_B(1); factoring out this cost leaves a kernel
 K_m(z)=sum_{P<=p<2P} a_{p,m} e(T z P/p),  |a_{p,m}|<=1
over primes, and two sums of the form
 U_m(z)=sum_{m|r} beta_r mu(r)/phi(r)
                 sum_n a0(n/Y)c_r(n)e(-T z n/Y),
where |beta_r|<=1 and
   sqrt(X L)/(3P)<=r<=3 T^theta/P.
The normalized taper has fixed derivative bounds up to log
powers, support in [c/L^2,C0], and z belongs to a fixed compact
positive interval. These are periodic polynomials, not a new
theta cutoff. VHW at physical length Y gives
   ||U_m||_2 << L^O_B(1) sqrt(Y/m),
using 1/phi(m)<<L/m. Errors of size X^o(1) are harmless since
Y/m>X^(1-b). The same holds for the other sum.

For the supremum, group r~R. All reduced fractions of these
denominators with m|r are separated on the circle by at least
m/(4 R^2): every cross-determinant after an integer translation
is a multiple of m. Thus, by variation of a0 and summation over
the separated translates, this bin contributes at most
   L^O_B(1) (Y/R + R/m).
Relative to sqrt(Y/m) the first term is
 sqrt(mY)/R << sqrt(mP) <= T^(b/(2rho)),
and the second is
 R/sqrt(mY) << T^theta/sqrt(m P X) << T^(theta-.5)/sqrt(P).
Set x=log P/log T <= b/rho and choose a fixed eta>0
such that 2 b/rho and 2theta-1 are both <=c-4eta.
Then b/(2rho) <= (c-x)/2-2eta, and likewise
theta-.5-x/2 <= (c-x)/2-2eta. Summing the bins,
   ||U_m||_infty << L^O_B(1) sqrt(Y/m) T^((c-x)/2-2eta).                   (3)
Crucially there is no factor sqrt(m) in the second contribution.
The first is affordable because of the INITIAL VAS deletion.
No interchange of maximum in m with the prime moment is needed.

## 3. Floor effects at polynomial P and summation

Take k=floor(c log T/log(2P)). Here P<=X^b<=T^(b/rho),
so k>=2 and, uniformly for the indicated P and large X,
   k log P/log T >= c log P/log(2P) - x >= c-x-eta.
Also k<P. The proof of BPC section 3 gives
   ||K_m||_(2k) << sqrt(k P).
Indeed equality of the reciprocal sums forces equal prime
multisets by clearing denominators and reducing modulo p,
and all nonzero differences give frequency >=T^(1-2c).
A fixed smooth majorant and sufficiently many fixed integrations
by parts suffice since (2P)^(2k)<=T^(2c).

Holder with the two other exponents 2/(1-1/(2k)) and (3)
give for fixed m,P, including the coefficient 2 tau(m),
   << L^O_B(1) tau(m) (Y/m) sqrt(k P) T^(((c-x)/2-2eta)/k)
   << X L^O_B(1) (tau(m)/m) P^(-eta).
Indeed ((c-x)/2-2eta)/(c-x-eta) <= 1/2-eta and k<<L.
The P^(-1/2) retained in the second sup estimate is what
absorbs the loss from flooring k. Sum harmonically over m and
over the doubled bins and take C large, proving (1). This
bound is uniform in each chosen phase, justifying the absolute
sum formulation.

## 4. Smooth remainder

On a doubled interval the VHW squared cost for one D<=X^b
is O(X L/phi(D)+X^o(1)), since the reciprocal-phi sum in the
remaining doubled variable is O(1) and phi(Dn)>=phi(D)phi(n).
Apply Cauchy separately for each D. For y=L^C let
   s=log log J/(2 C J).
The remaining weighted cost divided by XL, apart from a
power-saving error, is at most
 Dstar^(-s) prod_{p<=y}(1+2 p^s/(p-1)).
The product is <= J^(2+o(1)), with constants depending on C:
the baseline uses Mertens and
 sum_{p<=y}(p^s-1)/(p-1)
       << s exp(s log y) log y
       << log log J sqrt(log J)=o(log J)
by the elementary prime logarithmic sum. Since
 Dstar^(-s)=J^(-K/(2C)), choose K>2C(a+3). This proves (2).
For the last assertion apply Mobius inversion to f(g):
lambda(D)=sum_{r|D} mu(D/r) f(r) has modulus <=tau(D)
and vanishes for D<Dstar. No positivity assertion about a
signed submatrix is used.

## 5. Full exponent bands

For arbitrary widths in the theorem, replace Dstar by
 Dwide=exp(K1 J^2/log J).
Then the left of (2) with this new threshold is <<_A X L^-A,
as is the sum of absolute exact-g integrals over g>=Dwide.
Indeed the VHW cost per D now has one additional factor L
because sum_{n<=X} 1/phi(n)<<L. Take s=log J/(2 C J).
The product bound in section 4 becomes exp(O(sqrt(J) log J))
=exp(o(J)), whereas Dwide^(-s)=exp(-K1 J/(2 C)).
Choose K1>2 C (A+3). Together with (1) the remaining D may
therefore be confined simultaneously to D<Dwide and primes
<=L^C, uniformly for these two full windows. The same applies
to every pair of independent subintervals; masks inside either
interval need not be smooth at the two endpoints, but arbitrary
arithmetic subsets were not used in the prime-carrier proof.
