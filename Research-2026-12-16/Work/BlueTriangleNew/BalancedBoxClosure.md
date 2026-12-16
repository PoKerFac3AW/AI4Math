# The complete balanced prime boxes in a smooth frequency shell

Let beta,delta>0 be fixed, K large, A=sqrt K, L=log(2K) and
K^(.5+beta)<=M<=K^(1-delta). Use the smooth inputs and notation of
BalancedTransition.md, with BOTH auxiliary primes on fixed positive
scales comparable to sqrt K. Under ordinary RH, the ACTUAL coprime
sum over this smooth frequency shell, with each prime weighted by
log p times its own smooth mask, is O(K L). This is uniform in a
fixed K and applies to an arbitrary smooth frequency profile, with
no need for oddness. This is NOT a theorem on unbalanced prime
boxes, other frequency ranges, the original raw prime triangle as
a whole, or a Lean verification.

## Intermediate common divisors: local fourth moment

Let sqrt L <= G <= L^6, dyadic for the Mobius variable g. The
Plancherel bound of BalancedLineMoment.md is ||a_i^+||_2 << sqrt(M)L.
On E=log(MG)+O(1), use the functional equation as in
BalancedTransition.md. Its Stirling error costs O(L) in supremum
after transforming: the factor O(1/M) is integrated against
|zeta(1/2+it) B_i(t)|, whose L1 norm is O(M L) by the weighted
second moment. Now approximate zeta(1/2+it) by sum_{n<=N} n^(-s)
plus the explicit Euler pole N^(1-s)/(s-1), where N is an integer
of size M K^eta for a fixed small eta>0. Endpoint and sawtooth
errors are O(N^(-1/2)+M N^(-3/2)) by the sawtooth argument in
BalancedTransition.md; after integrating against |B_i(t)|<<L they
are O(sqrt(M) K^(-eta/2)L). In the pole term expand B_i into
primes. The t-carrier of each summand is log(KN/p), uniformly
outside E by a polynomial ratio on the underlying multiplicative
scale, since N/Y >> K^c, Y=MG/A. The smooth height weight times
1/(s-1) has derivatives bounded at scale M, so repeated integration
by parts makes the pole term arbitrarily small. The same reasoning
works with the separated Fourier modes, with only polynomial
seminorm losses summable in the mode indices.

The remaining polynomial gives the absolute majorant, on E,
 C_B M/sqrt(MG) sum_{p~A,n~Y} log p
     (1+M|xi-log(Kn/p)|)^(-B)
for any fixed B; n outside a generously enlarged [cY,CY] makes a
negligible contribution by decay and the trivial polynomial-length
sum. For four summands, integration of the product of their kernels
is at most
 C_J M^(-1)(1+max_{i,j}M|log((n_i/p_i)/(n_j/p_j))|)^(-J)
for any fixed J by choosing B sufficiently large. Indeed two
kernels realize the diameter and at least one distance to xi is
at least half of it; retain a separate integrable decay factor.
If the normalized maximum diameter is <=U, then each determinant
|n_i p_j-n_j p_i| is O(G U), by n_i~Y and p_i~A and the
mean-value theorem in log ratio. For r distinct points among the
four factors, PrimeSlopeCluster.md therefore counts a log-weighted
O(MG (GU)^(r-1)) tuples, and repetitions cost L^(4-r).
For r=1 use Chebyshev to get O(MG L^3) directly. Sum the dyadic U
with the arbitrary kernel decay; above the allowed determinant
threshold, U is a fixed power of K as G<=L^6 and the entire tail
is negligible by trivial polynomial cardinality. The errors
already bounded in supremum over bounded-length E are harmless.
This proves
 ||a_i^+||_(L^4(E))^4 << M^2 (L^3/G + L^2 + GL + G^2).       (1)

## Assembly for G >= sqrt L

SquarefreeReciprocalEnergy.md gives ||Hhat_G||_(L^q(E)) <<
M^(-1)G^(-1/2) for 2<=q<=6, including partial dyadic blocks.
For sqrt L<=G<=L^2 use q=2 and the two L^4 bounds (1).
After the factor K, the per-block sum of upper bounds is
 K (L^(3/2)/G + L/sqrt(G) + sqrt(L) + sqrt(G)).
Summing these geometric terms or the O(log L) constant terms
gives O(K L). For L^2<=G<=L^6 one has ||a_i^+||_4 << sqrt(MG).
Interpolate against the L^2 estimate at p=5/2, with weights
3/5 on L^2 and 2/5 on L^4. With q=5 the bound per block is
 K L^(6/5) G^(-1/10),
summable from G>=L^2 at O(K L). The complement of E is
negligible by the nonstationary phase and L^2 in the older note.
The range G>L^6 is already O(K L) by BalancedLineMoment.md,
including the separate large fixed-power g range from
AllPowerCoprime. This uses neither GRH nor averaging in K.

## Small g <= sqrt L: direct Poisson

For each fixed g expand each cofactor sum by Poisson as in
LowProductAnnulus.md, with alias frequencies m_k=Kk/(g p).
On the positive shell only k~Mg/A is needed up to arbitrarily
small errors; for the negative shell use the conjugate signs.
The absolute overlap integral for two aliases is bounded by
 C_B K/(g^2 M) (1+|k p'-k' p|/g)^(-B),
since K/(pp') is bounded above and below and each alias has
Schwartz decay in distance from m_k. Distinct points (p,k) and
(p',k') are counted by the r=2 case of PrimeSlopeCluster.md with
G=g, q=2 prime weights included; for determinant at most R the
weighted count is O(Mg R). Sum in dyadic R~gU and use the decay,
plus the trivial bound beyond the fixed-power threshold. The
per-g cost for these terms is O(K). Thus all such g cost O(K sqrt L).

When determinant zero the two points agree: k,k' are smaller than
their prime denominators. In this case do NOT take absolute values
of each prime contribution. For fixed k the alias integral, after
m=kK/(g p)+v, has phase exp(-2 pi i kK/(g p)) and a uniformly
smooth remaining weight of size O(K/(g^2 M)) as a function of p/A,
as in LowProductAnnulus.md section 4. The reciprocal phase parameter
|k|K/(gA) is comparable to M, a fixed power of A, so the genuine
prime reciprocal estimate in section 2 of that note saves a fixed
power of K, including the two logarithm weights. There are
O(M g/A) relevant k, yielding O((K/g)K^(-c)) per g. Sum over small
g. This proves the claimed bound for the entire balanced box.
