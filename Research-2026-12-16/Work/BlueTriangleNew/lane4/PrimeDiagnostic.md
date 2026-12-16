# A simultaneous prime-supported diagnostic for linear tests and band energy

Paper argument under ordinary RH, not Lean. This is NOT a counterexample
for the von Mangoldt function. It shows what cannot follow just from the
linear controls and quadratic energy specified below. It uses artificial
weights on actual primes. Exact prime-factor identities involving the
modified weights are NOT assumed, and in general fail.

## 1. Quantifiers

For each sufficiently large integer N let L=log N, a=1/128, b=1/64,
H_i=2^i in [N^a,N^b], K_i=N/H_i. Fix a nonnegative smooth V supported
inside (1,2) and positive on a nonempty open subinterval. Fix smooth
real U, symmetric about 1/2, nonzero and supported in (1/3,2/3).
Write e(x)=exp(2 pi i x), theta(n)=1_{n prime} log n. Let
 hat z(k)=sum_{n=1}^N z(n)e(kn/(4N)),   D(k)=dist(k,4N Z).
Use real sequences, with zero extension outside [1,N]. Write
 Q_N(z)=sum_{1<=u,v;u+v<=N} z(u)z(v),
 B_i(z)=K_i^(-1) sum_k V(k/K_i)e(-k/4) hat z(k)^2.

There exists a single real perturbation g supported on primes in
(N/3,2N/3) such that |g(n)|<=C L N^(-a/2) theta(n)=o(1) uniformly,
and theta+g and theta-g are both nonnegative and still have exactly
the prime support of theta. It has all the following properties.

* max_{x<=N} |sum_{n<=x} g(n)|=o(sqrt(N)).
* On EVERY dyadic block M<=D(k)<2M of residues modulo 4N, M>=1,
  sum |hat g(k)|^2 << M N L^2. Also |hat g(0)|^2<<N L^2.
  The same holds for energy differences tested by adding g to any
  baseline satisfying this block budget, in the sense that the
  resulting sequence still satisfies the budget up to a constant.
* Simultaneously for all 1<=H<=N^(1/6), T<=N^.46, weights
  |b_t|<=L^2/t and functions G_t on [1,N] with
  sup norm plus variation <=L^2,
  | H sum_{t<=T} b_t sum_{l mod t}* V(4Hl/t)e(-Nl/t)
                     sum_n g(n)G_t(n)e(nl/t) | <= N^.98.               (L)
  The representatives are in [0,t), the star means units.
  This includes the frozen low-denominator linear tests of the form
  used in TwoRough.md and CubedWheel.md. It does NOT include a test
  changing both multiplicative labels at once, a full Euler product,
  or arbitrary nonlinear prime identities.
* For any one prescribed constant phase phi, we can arrange
  B_i(g)=e^(-2 i phi) C_i N L^2 + o(N L^2)
  on ALL selected i, with positive real C_i bounded above and away
  from zero independently of i,N. Here and below i in exp(-2 i phi)
  denotes the imaginary unit. In addition
  Q_N(g)=sin(2 phi) C_N N L^3 + o(N L^3)
  with C_N positive and bounded above and away from zero.
  The same selected frequencies work for every constant phase.
  Thus the per-band real or imaginary part can be locked to the same
  sign. The full real triangle is a separate calculation, not an
  inference from an absolute bound on one band.

In particular choose phi=pi/8 or -pi/8 to align the sign of Q_N(g)
with Q_N(theta-1), arbitrarily at zero. Then
 (Q_N(theta-1+g)+Q_N(theta-1-g))/2 = Q_N(theta-1)+Q_N(g).
One of the two nonnegative prime weights theta +/- g therefore has
centered REAL triangle of magnitude >> N L^3. Both signs satisfy the
same tests above. The finite weights may depend on N. The construction
does not assert any failure for a fixed authentic arithmetic sequence.
It rules out a uniform proof for arbitrary prime weights based only on
the indicated stability conditions. In particular it does not transfer
the true cutoff identities to the new weights.

## 2. A weak cumulative energy bound for the centered prime measure

Write X(k)=sum_n U(n/N)(theta(n)-1)e(kn/(4N)). Under ordinary RH,
 for 1<=M<=2N,   sum_{|k|<=M}|X(k)|^2 << N M L^4.                     (3)
Only this weak logarithmic exponent is needed for the noise estimate.
Here is a derivation to make the RH use explicit. Higher prime powers
up to N have total Mangoldt weight O(sqrt(N) L) by Chebyshev and
dyadic counting, so it suffices to use Lambda in place of theta.
For f_k(x)=U(x)e(kx/4) and its Mellin transform
 F_k(s)=integral_0^infty f_k(x)x^(s-1) dx,
shift the usual Mellin integral of (-zeta'/zeta)(s)N^s F_k(s)
from 2 to sigma=1/2+1/L. Only the pole at 1 is crossed. The residue
N F_k(1) differs from the unweighted integer sum by O_A(N^-A)
by Poisson, since |k|/(4N)<=1/2. On the new line one has
 |zeta'/zeta(s)| << L log(2+|Im s|).
Indeed the local zero count is O(log(2+|Im s|)); each nearby
zero lies horizontally at distance >=1/L by RH, and the logarithmic
derivative remainder is O(log(2+|Im s|)). See Propositions 16 and 19,
https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/ .
The same bounds at large height justify horizontal movement with rapid
Mellin decay. For |Im s|>=20M the phase derivative in log x never
approaches zero on the support, so F_k(s)<<_j(1+|Im s|)^(-j)
uniformly for |k|<=M by integration by parts. The discarded tail is
O(sqrt(N) L^2) per k, sufficient here. For |Im s|<=20M the remaining
integrals are Fourier coefficients at k/4 of
 N^sigma U(x)x^(sigma-1) integral_{-20M}^{20M}
      (-zeta'/zeta)(sigma+it) (Nx)^(it) dt/(2 pi).
Ordinary Parseval on [0,4], followed by Plancherel in log x on the
fixed support, gives the bound O(N M L^4) for their sum of squares.
This proves (3). We do not assert that (3) alone supplies an L^2
rather than L^4 bound for the authentic centered sequence.

## 3. One random frequency vector controls every block and every linear test

Fix a closed interval J of positive length inside (1,2) on which V
is positive. Choose j_i independently and uniformly among integers
in K_i J. Put c_i=L/sqrt(H_i) and
 g(n)=theta(n) U(n/N) sum_i c_i cos(2 pi j_i(n-N/2)/(4N)+phi).
Let g0 be the same expression with theta replaced by 1, and E=g-g0.
The pointwise bound follows by geometric summation of c_i.
Introduce the norm
 ||z||_*^2=sum_{k mod 4N} |hat z(k)|^2/(1+D(k)).
For each frequency sign and i the shifted noise transform, apart
from a unit scalar, is X(k +/- j_i). Its expected square sum on
M<=D(k)<2M is << M N L^4. For M>=K_i this follows directly from
(3) with the radius enlarged by a constant factor, using periodicity
when that radius exceeds 2N. For M<K_i fix k first: averaging over
>>K_i possible j_i and applying (3) on the enlarged radius O(K_i)
gives << N L^4 for each k. This also works at k=0. Thus by Minkowski
in the joint probability/Fourier space,
 E_random ||E||_*^2 << N L^5 (sum_i c_i)^2 << N^(1-a) L^7              (4)
where the same estimate holds for the sum of the two squared norms
for the separate complex signs before multiplication by exp(+/-i phi).
It follows that, with probability tending to 1, simultaneously in phi,
 ||E||_*^2 <= N^(1-a/2).
This is a single global event. No choice of frequencies is repeated
on different target bands.

For the linear tests define
 M_g(alpha)=max_{x<=N}|sum_{n<=x} g(n)e(n alpha)|.
Uniformly in real alpha the expectation of the sup over phi of M_g(alpha)
is << sqrt(N) L^C for an absolute C. Indeed for a fixed i and either
sign before c_i, maximize the transform of theta(n)U(n/N)e(n alpha)
over prefixes. Decompose a prefix into at most one interval of each
dyadic length after padding with zeros to the next power of two.
Cauchy loses O(L), and summing all dyadic interval squares over one
full period of j gives O(N L^2 sum_n |theta(n)U(n/N)|^2) by Parseval.
Divide by the number >>K_i of sampled frequencies, multiply the square
root by c_i, and sum O(L) choices and both signs. Ordinary partial
summation now bounds (L), uniformly over the indicated data, by
 C_V L^4 sum_{t<=N^.46} sum_{1<=l<t}
                      M_g(l/t)/l,
since a nonzero numerator has H/t<=1/(2l). This majorant, taken
with the sup over phi, has expectation << N^.96 L^C. Hence it is
<=N^.98 with probability tending to 1. Intersect this event with
(4) and FIX one vector of frequencies permanently for this N.

## 4. Smooth coherent peaks and the real triangle

The transform of U(n/N) is
 D_U(k)=sum_n U(n/N)e(kn/(4N)),  |D_U(k)|<<_j N(1+D(k))^(-j)
by smooth Poisson summation. Thus hat g0 consists of peaks centered at
+/-j_i with amplitudes c_i/2. On [K_i,2K_i] only the positive j_i
peak is relevant; all other centers have distance >>K_i by the
strict interior choice of J. The negative exponential in the cosine
gives there
 hat g0(k)=(c_i/2) exp(-i phi) e(j_i/8) D_U(k-j_i)+O_A(N^-A).
On any dyadic block there are O(1) centers with magnitude comparable
to its scale M. Each has energy O(c_i^2 N^2)=O(M N L^2) by Parseval;
more distant peaks give negligible tails (their distances are at least
a constant times max(M,min_i K_i)). At k=0 all peaks are negligible.
Consequently ||g0||_*^2 << N L^3, also valid for g by (4).
The block-energy claims for g now follow, including at k=0.
For prefixes of g0 geometric summation with BV weights gives
O(sum_i c_i H_i)=O(L N^(b/2)). For E, finite Fourier inversion and
a geometric sum bound give O(sqrt(L)||E||_*) uniformly on prefixes.
Together these prove the stated prefix bound.

Freeze V at j_i/K_i in the single peak, with error O(c_i^2 N^2/K_i^2)
in B_i by the rapid decay. By orthogonality over one period,
 sum_{l mod 4N} e(-l/4)D_U(l)^2=4N sum_n U(n/N)U(1-n/N).
There is no alias by support. Hence the leading B_i coefficient is
 exp(-2i phi) (c_i^2 N/K_i) V(j_i/K_i) sum_n U(n/N)^2
  = exp(-2i phi) N L^2 [V(j_i/K_i) integral U^2 + o(1)].
Equation (4) and block Cauchy make the difference for E o(N L^2)
simultaneously on all these bands.

For the complete triangle use the finite kernel for 1_{1<=u+v<=N}
modulo 4N. Its normalized Fourier coefficients are <<1/(1+D(k)),
so the bilinear triangle of z and z' has modulus <<||z||_*||z'||_*.
It follows that replacing g by g0 changes Q_N by o(N L^3), including
ALL crossings with other bands. To compute Q_N(g0), fix r=u+v<=N.
Products of distinct carriers and the opposite-exponent terms of
the same carrier are negligible after the u sum: their phases have
frequency numerator |j_i +/- j_l| or 2j_i >>min_i K_i and are far
from multiples of 4N. Smooth Poisson summation is uniform in r, using
the weight U(u/N)U((r-u)/N). The surviving terms are
 (1/2) sum_i c_i^2 Re[exp(2i phi) sum_{r<=N} A(r)e(j_i(r-N)/(4N))],
 A(r)=sum_u U(u/N)U((r-u)/N).
Here A(N)=sum U(n/N)^2 ~ N integral U^2. Extend the left sum down to
minus infinity by support. Put omega_i=2 pi j_i/(4N). Two geometric
summations by parts give
 sum_{r<=N} A(r)e(j_i(r-N)/(4N))
     = A(N)/(1-exp(-i omega_i)) + O(H_i^2).
Indeed the first differences of A are O(1), and the second differences
are O(1/N) on O(N) indices. As (1-exp(-i omega))^(-1)=1/2-i/omega+O(omega),
the leading real contribution is
  sin(2 phi) A(N)/2 sum_i c_i^2/omega_i.
Each c_i^2/omega_i is comparable to L^2 and there are comparable to L
indices. The O(1) real-kernel part and O(H_i^2) errors are o(N L^3).
This proves the stated diagnostic. In particular phi=+/-pi/8 produces
a positive real part in every selected band and either sign in the
actual real triangle. No conjectural independent-prime phase model
was used, and no such modulation is being identified with Lambda.

