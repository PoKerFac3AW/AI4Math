# Hybrid additive prime sieve and a lower genuine large-value threshold

Continue ActualPrimeMajorArcs and ActualConductorAmplification.
Let 0<theta<=2/5, 0<d<.4-.96 theta be fixed, R=X^theta.
On X^(-d)<=alpha<=1/L^2 the whole union
   U: |alpha-a/q|<=2R/(qX), 1<=a<=q<=R, (a,q)=1
costs
                 int_U |P(alpha)|^2 d alpha/alpha << X L^2.    (1)
No RH or GRH is needed here. In particular theta=2/5, d<.016
is allowed, and outside U Vaughan gives |P|<<X^.8 L^4.
For example at theta=.35 the complementary bound is
X^.825 L^4 and d can be any fixed number below .064. The
lower cutoff is on alpha itself, not the modular displacement.
This is a paper estimate for the actual prime signal, not the
whole low-amplitude or near-central contribution.

## 1. An additive-archimedean pre-sieve

Use the F_chi(h) of ActualPrimeMajorArcs, with |h|<=2R/r for
primitive characters mod r<=R. For arbitrary coefficients a_p
on primes in [X/(2 L^2),3X], one has
  sum_{r,chi} int |sum_p a_p chi(p) e(-hp/X)|^2 dh
           << X/L sum_p |a_p|^2.                               (2)
In fact this holds for any fixed theta<1/2.

Here are details of the dual argument. Choose D=X^c, c>0 small
enough that R^2 D^2=o(X). Let S(n)=(sum_{j|n,j<=D} lambda_j)^2
be a nonnegative Selberg weight with lambda_1=1 and complete
mean <=C/log D. To see existence, the mean equals
  sum_{v<=D} phi(v) (sum_{v|j,j<=D} lambda_j/j)^2;
prescribe each inner sum to be mu(v)/(phi(v) G), where
G=sum_{v<=D} mu(v)^2/phi(v)>>log D. Inversion on multiples
gives lambda_1=1 and mean 1/G. The lower bound follows from
positive density of squarefree numbers by partial summation.
Take a nonnegative Schwartz envelope W0>=1 on [0,3] with
compact Fourier support (square the modulus of a bandlimited
Schwartz function nonzero at zero, after dilation and scaling).

Extend the dual squared sum over primes to all integers n
with majorant S(n) W0(n/X); on the specified primes S=1.
For each pair of primitive characters of conductors r,s
and each term of S with indices i,j the arithmetic factor
chi(n) conjugate(psi(n)) 1_{[i,j]|n} is periodic with period
M<=rs D^2. Here [i,j] denotes lcm. Since
   M(1+|h-h'|) << R^2 D^2=o(X),
Poisson against W0(n/X)e((h-h')n/X) keeps exactly the
zero Fourier coefficient of the periodic factor, multiplied
by X times the Fourier transform of W0 at h'-h.
This coefficient vanishes if [i,j] is not coprime to rs.
Otherwise it vanishes for distinct primitive characters by
multiplicative orthogonality after writing n=[i,j]m and
using uniqueness of primitive inducers. For equal characters
the summed coefficient is the mean of S(n)1_{(n,r)=1},
between zero and 1/G. The Fourier transform convolution has
bounded L2 operator norm by its L1 norm, proving (2) by duality.

For a_p=(log p)A(p/X), Chebyshev gives sum |a_p|^2 << X L.
All higher powers cost <<sqrt X pointwise by Chebyshev;
the total measure of character intervals is O(R^2).
Consequently, with all prime powers included,
            sum_{r,chi} ||F_chi||_2^2 << X^2.                    (3)

## 2. Separate the high zeros from the rest

Take Q=X^t for fixed t>theta sufficiently close to theta,
so d<.4-.96t, t<5/12 and d<.5-t. Expand F as in
ActualPrimeMajorArcs section 1 using |gamma|<=Q/r.
Let G_chi comprise the pole and zeros beta>.8; write B_chi
for the entire remainder. With some fixed eta>0 one has
        sum_{r,chi} ||B_chi||_2^2 << X^(2-d-eta).               (4)
Indeed the omitted high ordinates are negligible, and the
formula errors at the trivial zero and left line cost
O(R^2 L^C) in squared norm by their individual bounds.
For each character the sum of the retained zero transforms
with beta<=.8 has squared norm at most
                  L^C sum_{rho} X^(2 beta)
over these zeros. To see this extend the h integral to the
real line and use Plancherel. Each Gram entry after removing
X powers is bounded by L^C (1+|gamma-gamma'|)^(-2) by two
integrations by parts in log x against the product of
tapers times x^(beta+beta'-1). Unit zero counting and Schur
give the assertion including multiplicities. For beta<=.5
the total cost is O(X Q^2 L^C). For .5<beta<=.8 the hybrid
Montgomery-Huxley estimate in ActualConductorAmplification
(4), of size Q^((24/5)(1-sigma)+epsilon), yields, in strips
of width 1/L, total cost
   << L^C X^2 Q^epsilon X^(-(.2)(2-4.8t)).
This proves (4) as .2(2-4.8t)=.4-.96t.
In particular sum ||G_chi||_2^2 << X^2 by (3)-(4).

## 3. Lift characters to the arcs

As before the errors of replacing induced character sums
by primitive ones together with all other non-character
terms cost O(R^2 L^5) in the energy. For a primitive
chi of conductor r inducing modulo q the exact coefficient
is a constant of modulus <=sqrt(r)/phi(q) times a unit
character in the reduced numerator a; the latter are distinct
for distinct primitive inducers at q. Also (q/r,r)=1 is
required. In the range now used a>=q X^(-d)/2 since the
displacement is o(X^(-d)). The measure costs O(q/(aX)) dh.
The arc limits in h may differ with a. Extend the integrals
of each squared sum to the full |h|<=2R/q BEFORE expanding.

For B use complete orthogonality over all reduced a after
bounding q/a by 2X^d. The result is at most
  << X^(d-1) sum_{r,chi} ||B_chi||_2^2
                  sum_{q<=R,r|q} r/phi(q)
  << X^(d-1) L^C sum ||B_chi||_2^2 << X
by (4). The same bound treats all sufficiently small errors.
For G put the sum over all q with
  q<=X^b0,     2d<b0<1-2t,
aside for section 4. For larger q, on expanding the square,
the terms from identical primitive characters have cost
  << X^-1 L^2 sum_{r,chi} ||G_chi||_2^2 << X L^2
by the two coprimality rebates of ActualPrimeMajorArcs (3),
used with a single conductor and the squared norm itself.
For distinct characters the numerator sum satisfies
  |sum_{a>=q X^(-d)/2, a<=q} chi_q(a) conjugate(psi_q(a))/a|
                 << X^d q^(-1/2) L
by the Polya-Vinogradov inequality and partial summation.
Only nonprincipal characters occur here; summation over
nonunits contributes zero. Thus on q~X^b the bound (2) of
ActualConductorAmplification holds for the distinct terms
with the extra factor O(X^(d-b/2) L), by using the absolute
bound above instead of the a sum and paying additional log
powers if needed. The conductor vector in that bound is now
  g_r=X^-1 sum_{chi primitive mod r} ||G_chi||_2,
restricted to r<=2X^b.

## 4. High zeros with short numerator windows

For r<=2X^b the count over all these conductors at beta>=sigma,
sigma>=.8, at height <=Q/r is
             <<_e X^((2(t+b)+e)(1-sigma)).                     (5)
Indeed partition the conductors into a fixed number of
multiplicative exponent intervals of width much smaller
than e and apply Jutila (1.8) as in ActualConductorAmplification.
The fixed r bound is X^((2t+e)(1-sigma)) by his (1.7).
Thus by the same sparse trace proof there, the squared gcd
norm of the vector g from zeros in
   j/L <= 1-beta < (j+1)/L
is O_e(exp((-2+4t+2b+O(e))j)), with the implicit constant
absorbing endpoint shifts. For all q<=X^b0 one uses b=b0,
so 4t+2b0<2 gives a bounded total gcd norm by the triangle
inequality; (2) in that note without any extra factor gives
the required X L^2. The pole at r=1 costs a constant in
the norm throughout.

For the dyadic ranges q>X^b0 the squared norm therefore costs
   <<_e L^2 X^(max(0,.2(4t+2b-2))+O(e)).
Combining this with section 3, the exponent relative to X is
  d-b/2+max(0,.2(4t+2b-2))+O(e).
The part d-b/2 is <=d-b0/2<0. The other possible expression
is d-.4+.8t-.1b<0 since d<.4-.96t. Choosing e sufficiently
small pays every fixed log loss including all dyadic ranges.
This proves (1).

Dirichlet approximation now gives the stated complementary
Vaughan bounds, since alpha>=X^(-d)>>R/X avoids the central
approximant 0/1. The signed integral with the actual W and
carrier over these large values is bounded by (1). In
particular no assertion is made here that ordinary RH alone
gives a square-root bound in every progression.
