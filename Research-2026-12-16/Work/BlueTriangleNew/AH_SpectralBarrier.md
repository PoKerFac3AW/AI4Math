# A half-grid barrier for holomorphic short-resonator multipliers

Paper proof; unconditional operator theorem, not a disproof of AH.
Motivation: the shifted quotient in Bondarenko–Heap
https://arxiv.org/pdf/2610.26038 (1),(4),(5). This note tests whether
replacing a single half-sized interval by several separated forbidden-gap
windows can force a strict norm violation. It concerns the diagonal
Dirichlet convolution operator, NOT all possible gap methods.

## 1. Statement

Let E be any fixed finite union of disjoint bounded half-open intervals
[a,b), disjoint from all its translates by nonzero multiples of 1/2,
and m=|E|>0 (thus m≤1/2). Let Φ be any fixed holomorphic map
{0<Re z<1} → {|w|≤1}, e.g. tan(π(z−1/2)/2). Set

 c(u)=(−i/π) Σ_[a,b) (exp(−2πibu)−exp(−2πiau)),    L=log T.
 Z_T(s)=m+Σ_{p,k≥1} c(k log p/L) p^(−ks)/k,
 Φ(Z_T(s))=Σ_n d_T(n)n^(−s)   (formal expansion at m).

Here p runs over primes. This is precisely m−(i/π) times the sum
of differences of the shifted log ζ at shifts 2πb/L and 2πa/L.
Fix 0<θ<1. On ordinary ℓ² of integers n≤T^θ put

 (M_T x)_n=Σ_{d|n} d_T(d) x_{n/d}/√d.

Then                        limsup ‖M_T‖ ≤ 1.                  (1)

This uniform bound includes arbitrary complex input and output vectors
and any fixed number of windows. In particular one cannot refute the
half-grid by obtaining a fixed >1 bilinear gain from this diagonal
short-polynomial test. It does not address longer polynomials, new
off-diagonal terms, windows depending on T, or second-order gains o(1).
No local zero convergence rate, RH or random-prime heuristic is used.

## 2. Exact finite reference contraction

Take N points z_j among the 2N-th roots of unity with ordered probability
proportional to |det(z_j^(i−1))|². Repetitions have zero mass.
Let P_k=Σ_j z_j^k and for |w|<1 put

 Z_N(w)=m−Σ_{k≥1} c(k/N) P_k w^k / k.

Then 0<Re Z_N(w)<1. Indeed it equals m plus 1/π times the sum
of differences of arguments of 1−z_j w exp(−2πib/N) and
1−z_j w exp(−2πia/N) over j and [a,b). At the boundary a.e.,
each difference is −π(b−a)/N plus π per crossing of phase zero
in the clockwise shift a→b. Thus the boundary real part counts
points in a translate of E on a circle of circumference N.
All points are on a translated half-grid, so the count is 0 or 1.
The arguments are bounded, hence Poisson extension gives the claim
(the central value m is interior).

For partitions α encoded by multiplicities α_k, write
|α|_w=Σ k α_k. The functions

 e_α=∏_k P_k^α_k / √(k^α_k α_k!)

are orthonormal for |α|_w≤N. In fact the discrete integral agrees
with the continuous Haar-unitary eigenvalue integral: after multiplication
by the Vandermonde and its conjugate each variable has exponent
between −(2N−1) and 2N−1, so there is no alias. Normalizations agree
by the same argument. For completeness the continuous identity follows
from Schur orthonormality (multiply the alternant formulas by the
Vandermonde and integrate monomials) and p_λ=Σ_{ν⊢d} χ^ν(λ)s_ν
for d≤N, by symmetric-group character column orthogonality.
See also Diaconis–Evans https://statistics.berkeley.edu/tech-reports/577.

Multiply Σ x_α e_α w^|α|_w by Φ(Z_N(w)); integrate the square modulus
on |w|=r<1 over angle and configurations. Drop all degrees >N,
then let r↑1. Since P_k/√k multiplies e_α into
√(α_k+1)e_{α+1_k}, this proves the exact operator contraction

 ‖Φ(m + A_N)‖≤1,
 A_N=−Σ_{k≤N} c(k/N) a_k† / √k,         energy Σ (k/N)α_k ≤1,   (2)

where a_k† denotes the normalized creation shift just described.
All functions of strictly raising matrices mean Taylor polynomials
truncated by energy. The extra angle integral avoids any high-degree
alias of Φ. Additional modes not in A_N are harmless: fix their
occupations and compress (2) to the remaining energy.

## 3. Passing from integers to creation shifts

Here are details needed for operator norm rather than a fixed moment.
In any finite set of modes with positive energies u_j, truncate the
occupation basis to Σ u_j α_j≤1. For a creation vector f,

 ‖Σ f_j a_j†‖² ≤ Σ |f_j|²/u_j.                               (3)

Indeed on output α use Cauchy with weights α_j u_j, then sum
Σ_α Σ_{j:α_j>0} |f_j|²|x_{α−1_j}|²/u_j. The same bound holds
for unit shifts or smaller weights. Projection to lower energy
thresholds commutes with all formal products in the sense of
compression, since paths only increase energy.

Identify n with its prime exponents, u_p=log p/L, energy≤θ.
Write B_T for convolution by the nonconstant part of Z_T at 1/2,
i.e. shifts by k copies of p weighted c(ku_p)/(k p^(k/2)).
As |c(u)|≤C u, the terms k≥2 together have norm O(L^(−1/2)):
for output n use Cauchy with weights u_p over (p,k) with p^k|n;
their sum is ≤1 and the resulting squared norm is bounded by
C² Σ_p u_p Σ_{k≥2}p^(−k) ≪1/L.

Delete p with u_p<δ for fixed small δ>0. Their first-power norm is
O(√δ)+o(1) by (3) and Σ_{p≤X}(log p)/p=log X+O(1).
On remaining primes change unit shifts to creation shifts. For output
α the difference is nonzero only if α_p≥2, and each row has at
most 1/δ such entries, of size O_δ(T^(−δ/2)). Each column also
has ≤1/δ entries, since p must already divide the input. Thus
the change is o_δ(1) by the Schur bound. Small primes now act
as spectators. The same deletion below δ in (2) costs O(√δ).

## 4. Why the nonlinear map causes no loss

A bounded norm of the argument does not by itself justify Taylor
approximation. For any positive-energy shift matrix B here replace
entries from energy x to y by exp(−D(y−x)) times the entry. This is
diagonal similarity with condition number ≤exp(D). For the damped
prime and grid creation matrices (3) gives a squared bound
≪ Σ_p u_p exp(−2D u_p)/p or ≪ Σ_{k≤N} exp(−2D k/N)/N,
respectively, both O(1/D)+o(1) by Mertens summation or integration.
The unit shifts obey the same bound; prime powers remain o(1).
Choose D fixed so large that these norms are less than one third
the convergence radius min(m,1−m) guaranteed for Φ at m.
On that smaller disk the convergent Taylor series is operator
Lipschitz by telescoping powers. Undoing the similarity, the preceding
deletions and changes cost O_{E,Φ,D}(√δ)+o_δ(1) for Φ also.
The same argument applies on the full energy≤1 spaces used next.

## 5. Matching the spectra without changing the cutoff

In both creation spaces retain only active frequencies δ≤u≤1;
prime modes up to 1 may be included before compression to θ.
Partition [δ,1] into finitely many intervals of width ≤h and
round the active energies DOWN to their left endpoints v. Keep the
coefficients unchanged. Choose h so small that θ/(1−h/δ)<1.
Let the comparison space use rounded energy ≤θ. It contains the
original prime space of cutoff θ, and its grid version lies inside
the true grid space of cutoff 1. Both compressions preserve the
formal multiplication matrices: every monomial path ending in either
downward-closed set stays there throughout. Spectators can be removed
by taking the largest cutoff θ, which dominates all smaller ones.

Within each bin a unitary coordinate change turns its creation vector
into a single positive coefficient equal to its Euclidean norm; this
is the ordinary tensor-power action on each symmetric occupation sector,
which preserves rounded energy. Orthogonal modes are spectators,
and the norm equals the norm on the active coordinates alone: zero
spectator occupation gives that block and all others are compressions.
For each fixed bin I the squared coefficients on the two sides tend to
the same number:

 Σ_{u_p∈I}|c(u_p)|²/p → ∫_I |c(u)|² du/u
                  ← Σ_{k/N∈I}|c(k/N)|²/k.

This follows from prime Mertens and Riemann summation. At fixed δ,h
the reduced spaces are finite of bounded dimension independent of T,N;
matrix coefficients of the truncated Taylor polynomial are continuous
in these bin norms. Thus the limsup of the truncated prime norm is
at most the limiting grid bound 1+O(√δ) from (2)–(4). Restore the
deleted terms, then let δ↓0. This proves (1).

## 6. What this excludes

A disconnected set E can test gaps around any fixed non-half-integer
distance by taking two tiny intervals there, yet all such fixed masks
still obey (1). The argument does not say real zeta zeros are a
discrete ensemble. It gives an upper bound on a deterministic arithmetic
matrix by embedding its short-frequency action into a half-grid model.
An AH contradiction must use information not captured by this norm
test, or a finer scale than the fixed excess ruled out here.

