# Close unequal dilations: simultaneous removal after smoothing the Selberg weights

Paper theorem under ordinary RH. Use the exact S_m, B, K, R, V, D=8RV, δ and real cutoff 0≤χ≤1 in lane1/ExactWeightDilation and EqualDilationContraction. In particular K^δ≤|m|≤V, V≤R^.01, RV²≤K^{1−δ}, and b is a fixed smooth envelope supported strictly inside (0,1). Require |h(m)|≤C/|m| on that band, as for signed radial shells with bounded overlap. No change of h between dilations is permitted. Write L=log R, comparable to log K for fixed δ.

A single choice of real a_d, independent of m, satisfies the exact signed expansion of ExactWeightDilation (3), the strict contraction
    Σ_{d≥2} a_d²/d < .99,                                                        (1)
and the following estimate. For dyadic X=2,4,…,X≤D, take any integers 0≤H_X≤X with Σ_X H_X≪L. Simultaneously for the pairs 2≤d,e≤D with
    X≤min(d,e)<2X,     1≤|d−e|≤H_X,
one has
    Σ |a_d a_e B(K/d,K/e)| ≪ K L².                                              (2)
In particular the entire unequal band of any fixed width can be removed, or width up to order log R on a bounded number of chosen dyadic blocks. One can do both, and even allow H_X=min(X, C₀+⌊L X/D⌋). The conclusion also applies to every subset of these pairs. The remaining unequal pairs are not estimated here.

## 1. Smooth the arithmetic coefficients without losing the contraction

Use σ=1+4/L, J(r)=r^σ∏_{p|r}(1−p^{−σ}) and G as in EqualDilationContraction. Fix a real C∞ compactly supported H on ℝ, 0≤H≤1, identically 1 on [0,.9999], zero from 1 onwards. Put
    Z=Σ_r μ(r)² H(log r/L)/J(r),   y_r=μ(r)H(log r/L)/(J(r) Z),
    λ_d=d^σ Σ_j μ(j)y_{dj},   z_n=Σ_{d|n} λ_d,   a_n=χ(n/D)z_n.
These are actual allowed coefficients, not a smooth reweighting of the primes in S_m. They vanish in λ_d for d>R, have polynomial size and λ_1=1. ExactWeightDilation therefore applies unchanged. The same Selberg identity as in EqualDilationContraction (6) gives
    Σ_{n≥1} z_n²/n^σ = ζ(σ)Σ_r J(r)y_r² ≤ ζ(σ)G(R)/G(R^.9999)².
By (7) of that note, the crude Rankin bound after removing n=1 is at most
    exp(4.04)[(1−exp(−4))/(1−exp(−3.9996))²−1]+o(1) < 1.0612+o(1).
For p=R^x, .5<x≤.9, direct inversion and p>R/p give
    z_p≥1−[p^σ/(p^σ−1)]G(R/p)/G(R^.9999)
        ≥.999 (exp(4x)−1)/(exp(4)−1)+o(1)
uniformly. For the last inequality use (7) and compare the difference in the two denominators against the minimum at x=.5. The savings from these primes compared with Rankin are at least .999²(.022+.051)+o(1), using exactly the two lower integrals in EqualDilationContraction (the factors in those integrals evaluate to .02295… and .05181…). This proves (1). The smooth choice here is deliberate; the next argument does not claim the same bound for the sharp G truncation.

## 2. The actual weight has a multiplicative Fourier majorant

Interchange the finite d,r sums to obtain
    z_n=Z^{-1} Σ_r μ(r)² H(log r/L) J(r)^{-1} ∏_{p|gcd(n,r)}(1−p^σ).
Fourier invert H with the angular convention H(x)=(2π)^{-1}∫ Ĥ(u) exp(iux) du. For fixed n the resulting series is absolutely convergent since σ>1. For p|n the exact Euler factor after the inversion is
    1 + (1−p^σ)p^{iu/L}/(p^σ−1)=1−p^{iu/L};
for p∤n the absolute value is at most (1−p^{−σ})^{-1}. Since ζ(σ)/Z is bounded, we have
    |z_n| ≪ ∫ |Ĥ(u)| ∏_{p|n} min(2,|u|log p/L) du.                               (3)
The factorization is what links the near-dilation estimate to the contraction weights.

For X≤n≤3X, X≥2 put ℓ=log(3X), U≥max(1,|u|), and
    g_U(n)=∏_{p|n} min(2,U log p/ℓ).
Then the product in (3) is ≤C(1+U)(ℓ/L) g_U(n). Indeed if ℓ≤L all factors are no larger than the corresponding ones in g_U; for any one prime divisor, their ratio is at most (1+U)ℓ/L, considering separately whether its g_U factor is 2. If ℓ>L use g_{2U} instead since ℓ≤2L for large R. Below use g_{2U} throughout, which also covers the first case.

## 3. Two simultaneous small-prime exclusions, without a correlation conjecture

Uniformly for 1≤j≤X and U≥1 we prove, with some fixed numerical exponent C,
    Σ_{X≤n<2X} g_U(n)g_U(n+j) ≪ (1+U)^C X ℓ^{-2} A(j),
    A(j)=∏_{p|j,p>2}(1+1/(p−2)).                                               (4)
All constants may be large. Bounded X is harmless. Choose a sufficiently small fixed c>0, z=X^{c/U}. For 3≤p≤z put ρ_p=U log p/ℓ<1. Outside 2 and the primes dividing j, let the small-prime product be P(n)=∏_{3≤p≤z,p∤j,p|n(n+j)}ρ_p. Removing p|j from this product increases the bound because ρ_p≤1. Primes >X^{1/40} in n(n+j) have bounded total multiplicity since n(n+j)≤6X²; their factors cost an absolute constant. The prime 2 costs at most 4.

For z<p≤X^{1/40}, let r be the number of distinct such primes in n(n+j); their factors cost ≤4^r. Partition these primes into at most 250 groups whose products are ≤X^{1/20}: greedily close a group when the next prime would overflow; then every closed group except possibly the last has product >X^{1/40}. The largest group contains ≥r/250 primes. Its subset expansion yields
    4^r ≤ Σ_{d≤X^{1/20}, d|n(n+j)}^* (4^{250})^{ω(d)},
where * restricts to squarefree d made up of the intermediate primes. Indeed the sum over all subsets of the largest group alone dominates the left side. Thus it suffices to sieve, for each such d, the at most 2^{ω(d)} classes n mod d for which d|n(n+j).

For any one such class the bound is
    Σ_{X≤n<2X in that class} P(n)
      ≪ (X/d)∏_{3≤p≤z,p∤j} (1−2(1−ρ_p)/p) + O(X^{6/20}).                         (5)
To verify (5), include each eligible small prime independently with probability 1−ρ_p. Then P(n) is the probability that n(n+j) avoids the selected primes. For any fixed selected set, n on the given progression has exactly two forbidden classes modulo each selected prime. With Q=X^{1/20} the elementary Selberg upper bound is (X/d)/G_*+O(Q^6), where G_* sums ∏_{p|r}2/(p−2) over squarefree products r≤Q of selected primes. Explicitly put v(r)=2^{ω(r)}/r, h(r)=∏_{p|r}2/(p−2), and take sieve weights λ'_r=μ(r)h(r)/(v(r)G_*) times Σ_{s≤Q/r,(s,r)=1} h(s) over allowed products. Their square majorizes survival; Möbius inversion gives Σ_{r,t} λ'_r λ'_t v([r,t])=1/G_* by expanding 1/v((r,t))=Σ_{a|(r,t)}1/h(a). The rounding error is ≤Σ_{r,t≤Q}|λ'_r λ'_t|2^{ω([r,t])}≪Q^6 since |λ'_r|≤r. At least half the full Euler mass lies at r≤Q: the mean of log r is Σ_selected 2 log p/p≤C₁ log z, so choose c small and use Markov (if z<3 the empty set is immediate). Therefore 1/G_*≤2∏_selected(1−2/p). Averaging gives (5).

The product in (5) is ≪ A(j)(1+U)²/ℓ² by Mertens and Σ_{3≤p≤z} ρ_p/p≪1; if z<3 the same bound holds after enlarging the constant. Summing the main terms in d costs at most
    ∏_{z<p≤X^{1/40}}(1+2·4^{250}/p) ≪ (1+U)^C
by Mertens, also if z<3. The total rounding error is ≪ X^{6/20} X^{1/20} (1+U)^C by the same product and d≤X^{1/20}. This proves (4).

Use (3) twice with U=1+|u|+|v| and apply (4) at 2U. All polynomial moments of Ĥ are finite. The two factors ℓ/L in §2 cancel the ℓ^{-2} in (4). Thus
    Σ_{X≤n<2X}|a_n a_{n+j}| ≪ X A(j)/L²                                      (6)
simultaneously for 1≤j≤X. The diagonal j=0 is not covered.

## 4. Cost for the actual signed B

For X₁=K/d, X₂=K/e we use only the ordinary RH estimate
    |B(X₁,X₂)|≪ √(X₁X₂) log³(2V).
For clarity this follows from ∫_{U≤|m|≤2U}|S_m(X_i)|²dm≪ X_i U log²(2U) by Cauchy and |h|≪1/|m|. The latter local estimate follows as in Zeta23FiniteArc §3, or directly from compact_mellin_explicit: the test b(x/X_i)e(mx/X_i) has compact support on x≈X_i. For |γ|>C U, repeated parts in log x cost O_A(√X_i |γ|^{-A}) per zero; for |γ|≤C U Plancherel in m and the log-coordinate unit-bin estimate give O(X_i U log²(2U)) power. The left line costs O(X_i^{-1/2}√U log(2U)) pointwise by the weighted Plancherel argument in CardinalBeta §2. The integer subtraction is negligible by Poisson since X_i≥K/D≫V K^δ. Hence the stated bound holds with no sign condition or pair independence.

Finally, for min(d,e) on the X block and |d−e|=j, the cost by (6) is ≪ K log³(2V) A(j)/L². The elementary mean Σ_{j≤H} A(j)≪H follows by expanding its divisors and bounding by H∏_{p>2}(1+1/(p(p−2))). Sum over j and X and use Σ H_X≪L and log V≪L. This yields (2), while the unremoved terms retain exactly their original arithmetic signs.