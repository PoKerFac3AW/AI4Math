
# The rough-support prime large sieve has no loglog loss

Paper proof strengthening SharpPrimeModulusSieve in precisely the
rough-support situation. Fix delta,gamma>0 (we may shrink them below
1/4), A large, L=log(2A), J=log(2L), and X<=A^(2-delta). Suppose b_n
is supported on positive n<=X with no prime divisor <=A^gamma.
There is no regularity condition on the complex b_n. Then
  sum_{A<=p<2A prime} sum_{chi mod p nonprincipal}
       |sum_n b_n chi(n)|^2 <<_{delta,gamma} A^2/L sum_n |b_n|^2.    (R)
In particular the normalized measure (log p)/(A(p-1)) has bounded
operator norm, not just O(J). Arbitrary inputs do not satisfy this
by the example in SharpPrimeModulusSieve. The gain here uses the
frequency location of the exceptional clusters after lattice
reduction and a second, length-dominant hybrid large sieve.

## 1. Elementary sieve weights

For any subset of primes and parameter B>=2 use squarefree d<=B
supported on these primes, including 1. Put G=sum_d 1/phi(d).
Choose real weights lambda_d from
  sum_{d:r|d} lambda_d/d = mu(r)/(phi(r) G)
on this divisor set. Mobius inversion gives lambda_1=1 and
|lambda_d|<=d by the triangle inequality. The identity
  sum_{d,e} lambda_d lambda_e /[d,e]
  =sum_r phi(r) (sum_{d:r|d} lambda_d/d)^2 = 1/G                  (1)
follows by expanding gcd(d,e). Thus the square of sum_{d|n} lambda_d
majorizes the indicator of integers avoiding the chosen primes.
For all primes, G>>log B by squarefree harmonic summation
(e.g. bound non-squarefree harmonic mass using sum_{k>=2} k^(-2)<1).
For the primes dividing c, a useful lower bound is
 G >> prod_{l|c prime, l<=B^kappa} (1-1/l)^(-1)
for small fixed kappa>0. Indeed in the full product on the right,
the distribution on squarefree r weighted by 1/phi(r) has mean
log r equal to sum_{l|c,l<=B^kappa} (log l)/l <= C kappa log B+O(1)
by Chebyshev. For small enough kappa at least half the mass lies
below B by Markov. All implied constants may be enlarged for
bounded parameters.

## 2. Where can the local density lose J?

As in SharpPrimeModulusSieve it suffices to bound the additive
sampling sum of |F(a/p)|^2, F(t)=sum b_n e(nt).
Intervals n<=100A are immediate by orthogonality on each p.
By splitting [1,X] into a bounded number depending on delta of
POWER intervals, and applying Cauchy over those pieces, we can
assume
    X A^(-delta/4) <= n <= X,    X>100A.
Here X denotes the current upper endpoint. Set T0=A^2/X,
V0=L^(1/10). Let D(theta) count the retained fractions within
1/X of theta. The lattice proof of SharpPrimeModulusSieve gives
 D(theta) << T0 J/L,                                               (2)
with basis first coordinates c,d and coefficient bounds U>=V>=1,
UV comparable to T0. If only one primitive line occurs, the bound
without J holds directly.

If V>=V0 then D(theta)<<T0/L. Indeed the earlier Brun-Titchmarsh
estimate for fixed j is O(U |c|/(phi(|c|) L)). Only (j,c)=1
matter except primes dividing c, whose O(VL) total cost is harmless
since U>>A^(delta/2). For positive j<=V, (1) with B=V^(1/10)
and the prime divisors of c bounds their coprime count by
 V/G + O(B^4) << V phi(|c|)/|c|.
The same holds for negative j; j=0 costs at most one index.
Here the omitted factors for prime divisors of c above B^kappa
multiply to O(1): up to L^2 this follows by Mertens since
B^kappa>=L^(kappa/100), and above L^2 by counting prime divisors
of |c|<=4A. The B^4 error is absorbed as |c|/phi(|c|)<<J.

Otherwise the shortest vector length is O(V0/T0) by the determinant
and reduced basis bounds. Orienting it so c>0 gives a reduced a/c
with
 1<=c<< V0 X/A,       |theta-a/c| << V0/(A c).                     (3)
Indeed the coordinates of this vector are c/(2A) and
X(a-theta c)/(2A). Denote the intersection of the union of these exceptional arcs
with {theta : D(theta)>0} by E. The local Sobolev argument of SharpPrimeModulusSieve, now
integrating with the pointwise multiplicity D(theta), proves (R)
if we show for arbitrary such b
 integral_E |F(theta)|^2 dtheta << (1/J) sum_n |b_n|^2.             (4)
The derivative term uses the same statement for (n/X)b_n, which
has the same support. We will obtain O(J^2/L), which suffices.
Unlike an enumeration of all exceptional arcs, the proof below
does not take an extra log loss from summing the dyadic c ranges.

## 3. A hybrid sieve on the length-dominant side

We record the precise input. Take Q,T>=1 of polynomial size in A,
and 1<=Y0<=Y1<=A^3 with Y0 >= Q^2 T A^sigma for some fixed sigma>0.
For coefficients supported on the same rough integers in [Y0,Y1],
 sum_{q<=Q} sum_{psi mod q primitive} integral_{-T}^T
  |sum_n z_n psi(n) n^(-1/2+it)|^2 dt <<_{sigma,gamma} L^(-1) sum |z_n|^2. (5)
The character of conductor one is included. By duality bound instead
 sum_{n rough} w(n)/n |sum_{q,psi} psi(n) G_psi(log n)|^2,
where G_psi(y)=integral_{-T}^T h_psi(t) exp(ity)dt, the sum on n
is positive, and w is smooth between zero and one, supported on
[Y0/2,2Y1], equal to one on [Y0,Y1], with bounded logarithmic
derivatives of every fixed order (meaning (x d/dx)^j w(x)).
The desired bound is O(1/L) times sum integral |h_psi|^2.

Insert the square majorant (1) with all primes and
B=A^min(gamma/2,sigma/10). For fixed d,e write l=[d,e].
At n divisible by l a character with (q,l)>1 contributes zero;
otherwise psi(lm)=psi(l)psi(m). Expand primitive characters in
reduced additive frequencies a/q by Gauss, including frequency zero
for conductor one. Distinct reduced frequencies are separated mod 1
by >=Q^(-2). Poisson on m with n=lm shows that only equal frequencies
and the zero translate contribute up to O(A^(-C)) for arbitrary C:
on a dyadic n~Y, integration by parts any fixed number j on
w(n)n^(-1+i(t-t')) costs at most a constant times
 l^(-1) (l(1+T)/(Y |frequency difference - integer|))^j.
Here l<=B^2, Y>>Y0, so the ratio for nonzero differences is
O(A^(-4sigma/5)). The tails over integer translates are summable.
The number of dyadic pieces, weights, frequencies and factors
from converting L1 norms of h to L2 are at most polynomial in A;
choose j large after fixing sigma. This justifies the error in the
dual norm.

At equal frequencies character orthogonality in the numerators
gives the diagonal in psi with factor phi(q)/q. The continuous
main integral is
  (1/l) integral w(x) |G_psi(log x)|^2 dx/x.
One must retain the restriction (q,l)=1 when summing the sieve
weights: the resulting factor is
  phi(q)/q sum_{d,e:(de,q)=1} lambda_d lambda_e/[d,e].            (6)
It is <=1/G, as follows. In (1) the truncated inner expression
for (r,q)=1 is
 sum_{d:r|d,(d,q)=1} lambda_d/d
 = sum_{v|q,rv<=B} mu(v) mu(rv)/(phi(rv)G)
 = mu(r)/(phi(r)G) sum_{v|q,rv<=B} mu(v)^2/phi(v).
Squaring and using the full divisor sum q/phi(q) for one copy gives
 (6) <= G^(-2) sum_{r<=B,(r,q)=1} mu(r)^2/phi(r)
                sum_{v|q,rv<=B} mu(v)^2/phi(v) <= 1/G.
The last inequality is unique splitting into prime factors dividing
q and the rest. Plancherel on the whole log line now proves (5)
with no cost for the multiplicative width Y1/Y0.

We use also the hyperbolic version of (5), replacing T by T(q)=B0/q
with B0>=Q, and the length condition by Y0>=Q B0 A^sigma.
Indeed a nonzero difference between reduced fractions with denominators
q,q' is separated mod one by >=1/(q q') if the frequencies are
distinct. For the nonzero translates of equal frequencies the same
lower bound holds. Since
 q q' (1+T(q)+T(q')) <= 3 Q B0,
the off-diagonal proof is unchanged. The diagonal Plancherel argument
does not require identical input intervals.

## 4. The omitted centers of the exceptional arcs

Recall that E in (3) contains only theta with D(theta)>0. If c<=X/(4A)
then necessarily
       1/(4 A c) <= |theta-a/c| <= C V0/(A c).                      (7)
Indeed c<A for sufficiently large A and a/p cannot equal this
fraction (use a different dummy numerator for the sampled point);
the distance between them is at least 1/(2 A c), and the allowed
sampling radius is 1/X. Write I_c for the beta intervals in (7)
and use just the upper bound for X/(4A)<c<=C V0 X/A.
This puncture is essential for summing over induced characters.

Bound the left side of (4) on this refined set by the sum over
c<=C V0 X/A, reduced a mod c of the integrals on I_c of
 |sum_n b_n e(an/c) e(beta n)|^2.
At fixed c group n by g=gcd(n,c), writing c=g d, n=g m. There
are only O_gamma(1) possible rough g since c is polynomial in A,
so Cauchy over g costs a constant. Summing a reduces to the unit
classes modulo d with multiplicity phi(c)/phi(d)<=g. Fourier
expansion on the unit group gives, before integrating, an upper
bound (up to that constant) by
 sum_{g|c, g rough} g/phi(d) sum_{chi mod d} |tau(chi)|^2
                |sum_m b_{g m} chi(m) e(beta g m)|^2,
with d=c/g and the standard character zero extension.
If chi is induced by a primitive psi modulo q|d then |tau(chi)|^2<=q.
Indeed insert the Mobius expansion for coprimality with d in the
Gauss sum: orthogonality of the lifts modulo q leaves only the
divisor d/q, giving mu(d/q)psi(d/q) times the primitive Gauss
sum. This includes conductor one.

Remove the remaining coprimality on m by inclusion-exclusion.
Only rough l|d with (l,q)=1 matter, since m is rough. There are
O_gamma(1) such l, so Cauchy costs a constant. Set m=l u; the
sum now has the form, ignoring the constant unit psi(l),
   B_{g,l,psi}(beta) = sum_u b_{g l u} psi(u) e(beta g l u).
The total weight at fixed g,l,q,psi,beta after summing over d
with c=g d, q l | d and beta in I_c is bounded by
  sum_d g q/phi(d) << g J (1+log V0)/l.                            (8)
To see this, write d=q l k. For the small c range (7) restricts k
to a multiplicative interval of ratio O(V0); the other c range
has the same property irrespective of beta. Sum 1/k and use
d/phi(d)<<J. No additional log A arises. All such beta satisfy
 |beta| <= C V0 /(A g l q),    q<=Q=C V0 X/(A g l).

## 5. Converting the Fourier integrals to a hybrid norm

Set Y0=X A^(-delta/4)/(g l), Y1=X/(g l). For Q>=1 we have
Y0>>A^(1-delta/4)/V0. We claim
 sum_{q<=Q} sum_{psi primitive} integral_{|beta|<=C V0/(A g l q)}
       |B_{g,l,psi}(beta)|^2 dbeta
    << (1/(g l L)) sum_u |b_{g l u}|^2.                            (9)
Use a smooth cutoff w on [Y0/2,2Y1], equal to one on [Y0,Y1],
with bounded log derivatives, and set
 Z_psi(t)=sum_u b_{g l u} psi(u) u^(-1/2+it).
By Mellin inversion, B is the integral in dt/(2 pi) of Z_psi(t)
times
 integral w(x) x^(-1/2-it) e(beta g l x) dx.
Take B0=C' V0 X A^(delta/8)/(A g l), with C' sufficiently large.
For |t|>B0/q the latter integral is rapidly negligible after
integration by parts in log x: |beta|g l Y1<<A^(-delta/8) B0/q
and B0/q>>A^(delta/8). Explicitly j integrations against x^(-it)
cost O_j(sqrt(Y1) ((1+|beta|g l Y1)/|t|)^j), enough even after
integrating the tails and summing over all characters, by choosing
j large and applying Cauchy to Z_psi. For the retained t integrate
the squared absolute value over the WHOLE beta line. Ordinary
Plancherel costs 1/(g l), and then Mellin Plancherel costs at most
an absolute constant in the norm of Z_psi restricted to |t|<=B0/q:
the physical function is w(x) times x^(-1/2) times the inverse
Fourier transform in log x. The variable conductor range therefore
requires exactly the hyperbolic form of (5). Its condition holds:
 Q B0/Y0 << V0^2 X A^(-2+3delta/8)/(g l) << A^(-delta/2)
for large A. This proves (9), including q=1.

Finally multiply (9) by (8). The factors g cancel. The overall cost
is
 << J^2/L sum_{g,l rough} l^(-2) sum_u |b_{g l u}|^2
 <<_gamma J^2/L sum_n |b_n|^2,
since each rough n<=X has O_gamma(1) ordered divisor pairs g,l.
This proves (4) on the required portion and hence (R).
The additive proof also works for all powers of A retained in a
single input: the initial split into power intervals has fixed size.
The short length margin delta and the roughness exponent gamma must
remain fixed. No density claim about the whole non-rough operator
or about the original sharp triangle follows from (R) alone.

## 6. Matching the three arithmetic groups

For SharpRoughWhole, choose a fixed gamma' slightly smaller than the
roughness exponent gamma there. Since A<=N, an integer with all prime
divisors >=N^gamma has none <=A^gamma'; 1 is allowed. This property
is multiplicative and survives each pair convolution. If the upper
product bound of two groups is N^(2a-c) times a fixed constant,
a=log_N A in [.4,.5] and c>0 fixed, the support is <=A^(2-c) for
all sufficiently large N. A pair of normalized Mellin polynomials
therefore has L2 norm O(1) for measure
 (1/A) sum_{p~A} log(p)/(p-1) sum_{chi nonprincipal}.
Indeed each pair coefficient is O(1/sqrt(n)) by bounded rough
factorization and its squared mass is O(1) by the rough harmonic
bound. The three square roots of the three pair products, together
with the translated t-polynomial, then use four fourth norms.
This removes J^(3/4), not the separate J in the reflected cutoff.


## 7. Uniformity when the roughness threshold moves

For fixed delta,gamma>0 replace gamma in the support hypothesis by
gamma/U with 1<=U<=J. The factor multiplying A^2/L in (R) is at most
             C (1+exp(C U) J^3/L)                                 (10)
for a C depending only on delta,gamma. In particular for sufficiently
small fixed c>0 it is O(1) for all U<=c J. Indeed the good-density
estimate is independent of gamma. In (5) the level
B=A^min(gamma/(2U),sigma/10) gives 1/G<<U/L, with all off-diagonal
errors uniform: the integrations by parts depend on fixed sigma
alone, and reducing B only improves the spacing margin. The rough
divisor counts in sections 4 and 5 cost at most exp(C U), because
the total number of prime factors with multiplicity above A^(gamma/U)
in an integer <=A^3 is <=3U/gamma. The exceptional energy in (4)
therefore costs exp(C U) J^2/L. It is multiplied by one further
factor J from (2) in Sobolev, giving (10). The input products'
own coefficient square masses must still be bounded separately;
(10) alone gives no uniformity in those masses.

