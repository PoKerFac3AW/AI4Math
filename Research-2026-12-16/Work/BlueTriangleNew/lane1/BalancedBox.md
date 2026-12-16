# Balanced smooth prime transition: the complete coprime box

Paper theorem under ordinary RH. Use the exact notation, b, h,
A=sqrt K, L=log(2K), K^(.5+beta)<=M<=K^(1-delta), T_i(g,m)
and independently smooth balanced prime masks of BalancedTransition.
Then
 |sum_{g>=1} mu(g) integral h(m)e0(-m) T_1(g,m)T_2(g,m) dm|
    << K L.                                                            (1)
This is the ACTUAL coprime ordered prime sum with these masks,
including p=p'. Since omega(p/P)=1 on both supports and d,e>=2
automatically, subtracting the matched local model of AllPowerLocal
costs only a power saving (use LowProductMatched's Mellin profiles;
that local argument does not need its product inequality). This is
one balanced region of the smooth FREQUENCY packet, not all prime
sizes or all cofactor products, and not a hard physical annulus.

Use dyadic blocks G<=g<2G with partial endpoints allowed. Those
above L^6 sum to O(K L^.6) by BalancedTransition. Below take
sigma=1/2 exactly as in BalancedLineMoment, and put Y=MG/A,
so Y is a positive power of K and Y/A=o(1).

## 1. The fourth moment on the actual dual interval

For E the fixed-length interval around log(MG) in BalancedTransition,
 ||a_i^+||_{L^4(E)}^4 << M^2 (L^3/G + L^2 + G L + G^2).                 (2)
It is important here to improve the crude integrated error in the
functional-equation argument. In §3 of BalancedTransition the O(1/t)
Stirling error after the functional equation contributes in sup norm
 O(M^-1 ||zeta||_2 ||A_i||_2) << L
on the fixed t interval: use the smooth-majorant second moment for
zeta and the same row-sum bound for A_i of length O(A)<<M with squared
coefficient norm O(L). The O(M^-1/2) uniform truncation error for
zeta(1/2+it) contributes O(sqrt(M L)) by Cauchy against A_i.
The latter fourth power is already O(M^2 L^2). All estimates allow
fixed polynomial losses in the separated smooth mode indices.

The remaining contribution is bounded as in BalancedTransition (4),
retaining actual log p:
 (M/sqrt(AY)) sum_{p~A,n~Y} (log p)
        (1+M|xi-log(K n/p)|)^(-B)
up to rapid errors from the outside ranges. In particular n<p.
Use a dyadic upper bound by windows of radius R/M around log(K n/p),
R=1,2,4,..., each with factor O_B(R^-B). Restrict R<=K^(b/2),
b as in PrimeSlopeCluster; larger terms are negligible by taking B
large and trivial counts. For a tuple of four pairs in one window
its xi intersection has length <=2R/M. Every pairwise determinant
has modulus at most C A Y R/M=C G R. Different pairs have distinct
ratios by primality and n<p. In particular a repeated prime with
distinct n is impossible since G R=o(A). Collapse to r distinct
pairs. A repetition of a log weight costs at most O(L), and there
are only boundedly many equality patterns. By PrimeSlopeCluster (1)
the integrated fourth power for this window, before the dyadic weight,
is at most
 C (M/sqrt(AY))^4 (R/M)
       sum_{r=1}^4 L^(4-r) A Y (C G R)^(r-1).
For r=1 use Chebyshev and the O(Y) integer count. Since AY=MG,
this is bounded by a constant times
 M^2 R^4 (L^3/G + L^2 + G L + G^2).
Minkowski and the Schwartz weights sum the fourth roots, proving (2).

## 2. Reciprocal moments and summation from sqrt L

For q=2 and 6 the kernel in BalancedTransition satisfies
 ||Hhat_G||_{L^q(E)} << M^-1 G^(-1/2).                                  (3)
Use the same stationary expansion and integration by parts for
non-equalities there, now with 2 or 6 denominators and G<=L^6.
For completeness, exact equalities between two sums of k reciprocals
of integers in [G,2G] have O_k(G^k) solutions for fixed k. Delete
a matching term on opposite sides and use induction at cost O(G)
if there is such a pair. Otherwise for each prime and exponent a>=1
form the set S of indices whose denominator is divisible by p^a,
multiplying p into an atom x_S for each such nonempty layer. Every
nonempty layer has at least two indices: for the highest layer this
follows on clearing denominators and reducing mod p. Each denominator
is the product of atoms containing its index, so product_S x_S
is at most (2G)^k. Some atom is >=G^c for fixed c=c(k)>0. If its
set has size at least three the product of all atoms is at most
(2G)^k G^(-c/2); the number of such tuples is O_k(G^k) by the
fixed-fold divisor bound. For a two-index large atom the other atoms
have product <=(2G)^k G^-c. Once fixed, the remaining equation is
linear in the reciprocal of that atom with nonzero coefficient:
opposite signs with equal reduced denominators would give a matching
pair. Thus at most one possibility remains. This proves the count,
also consistent with SquarefreeReciprocalEnergy for the mu support.
No divisor loss remains in (3).

For sqrt L<=G<=L^2 use (3) at q=2 and (2) for both sides, after
Fourier inversion as in BalancedTransition. The per-block estimate is
 O(K (L^(3/2)/G + L/sqrt G + sqrt L + sqrt G)).
The first, second and fourth terms sum geometrically to O(K L),
and the third contributes O(K sqrt L log(2L))=O(K L).
For L^2<=G<=L^6 use (3) at q=6 and the two exponents 12/5.
Each interpolates between the L^2 bound sqrt(M)L of BalancedLineMoment
and the L^4 bound sqrt(MG) of (2), with weight 1/3 on the latter.
The resulting cost O(K L^(4/3) G^(-1/6)) sums to O(K L).
All off-E tails are negligible by the nonstationary bound in
BalancedTransition. Mode dependence is absorbed by the rapidly
decaying Fourier coefficients as there.

## 3. The smallest g directly in the prime variables

For G<=sqrt L work before the Mellin shift and take m>0, using the
conjugated masks for the other sign. Write Z_p=K/(gp) comparable
to A/G. Poisson in j gives the exact factor
 Z_p sum_{n in Z} b-hat(n Z_p-m).
Only n comparable to Y contributes, with arbitrary power savings for
the discarded tails on the shell. For distinct pairs (p,n),(p',n')
the absolute overlap after integration against h(m)e0(-m), including
both Z factors but not the log weights, is at most
 C_B (A/G)^2 M^-1 (1+|n Z_p-n' Z_p'|)^(-B)
by Schwartz convolution. The difference has magnitude
 K |n p'-n' p|/(g p p') comparable to |n p'-n' p|/G.
Dyadically split the final decay at R=1,2,4,..., weighting by R^-B.
PrimeSlopeCluster with r=2 counts at most O(A Y G R) in log weight
for the relevant determinant <=C G R; again large R>K^(b/2) are
trivial. This gives O(K) per g after summation. Thus these distinct
pairs cost O(K sqrt L) in total.

For the repeated pair p=p', n=n', do NOT take absolute values first.
Write h(m)=phi(m/M)/M on the chosen half and put v=m-n Z_p.
The exact integral for this pair before prime weights is
 (Z_p^2/M) e0(-n Z_p)
   integral phi((n Z_p+v)/M)e0(-v) b-hat(-v)^2 dv.
There is a square, not an absolute square. Apart from the displayed
phase and the factor (A/G)^2/M, the weight is uniformly smooth in p/A
as n Z_p/M is bounded. Including both prime masks preserves this.
By LowProductAnnulus §2, (2), the sum over p with log^2 p saves a
fixed power relative to A by the reciprocal phase -nK/(gp) of
parameter nK/(gA) comparable to M. There are O(Y) choices of n, so
the cost per g is O((K/G)K^-c) for some fixed c>0. This finishes
(1). At no point are the auxiliary balanced primes identified with
the original prime bases before dilation.
