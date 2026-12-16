# Arithmetic dual XII — the full primitive conductor carries the signed hard band

This note uses exactly the smooth weights and hard label range of AH_SemiprimeAudit_HardBand §1 and AH_ArithmeticDual.HardLaw. Assume that all sufficiently high nontrivial ζ zeros lie on the critical line and have successive gaps ≫1/log t. Neither the mirror identity nor the desired AH contradiction is used. No claim of a nonzero lower bound is made.

Write L=log T. With S_q(λ), S(λ), M and N as in HardLaw put
    H_b=Σ_{λ:b|M} S_{M/b}(λ),     H=Σ_λ S(λ).
Then
    |H₁−H| + Σ_{b>1}|H_b| ≪_δ 1/L.                                  (1)
In particular the exact original primitive conductor q=M, not merely the interval q≥M/T^ρ, recovers the whole statistic to o(1), and limsup |H₁|≪δ by HardBand. All remaining conductors grouped by their index M/q admit arbitrary bounded masks on that index. The order of summation is essential: (1) is not an absolute estimate on individual label tuples or arbitrary masks on M. The first assertion is stronger than a direct application of the triangle inequality to the nonnegative complete-sample distribution π_M.

## 1. A divisibility gain from the signed local difference

Use the notation of AH_RoughGap_Ratio §2. For a positive integer d≤T^.08 define
    B(d)=C₀^ω(d) d^(−1/2) log(2d)/L   (d>1),    B(1)=1,
where ω counts distinct prime divisors and C₀ is an absolute sufficiently large constant. With normalized height norm at T^.8≲Y≲T^1.01 and any fixed B₀, for the genuine signed polynomial U_h there,
    ( Σ_{g≤T^B₀ squarefree} ‖U_[g,d]‖₄² )^(1/2) ≪ (2+|ξ|)^C B(d).    (2)
Brackets denote lcm. Fixed smooth compact log_T templates and a common height shift of absolute value ≤T^.2 are allowed as in HardBand. In particular d need not be squarefree.

Indeed at any prime ℓ let X=ℓ^(−s₁), Z=ℓ^(−s₂), where s₁,s₂ are the Mellin variables for μ(c'), k respectively. The local unrestricted series is (1−X)/(1−Z). The part with ℓ^a|c'k, a≥1, is (Z^a−XZ^(a−1))/(1−Z), so the relative correction is exactly
    Z^(a−1)(Z−X)/(1−X).
On the final lines Re s₁=Re s₂=1/2+1/L this has magnitude ≤ C ℓ^(−a/2) min(1,D log ℓ/L), with D=2+|ξ|+|Im z₁|+|Im z₂| as in Ratio. The common height shift cancels from the relative phase. The initial contours, truncation, shift and horizontal bounds in Ratio apply: the new extra powers Z^(a−1) have modulus at most one throughout. Errors can be taken smaller than any fixed inverse power uniformly over d,g. Large independent Fourier parameters |ξ|>T^.05 are covered by increasing the polynomial loss against a trivial finite-sum bound since B(d)≫T^−.05 for large T.

In the squared sum over g, primes not dividing d give the same product ≪D^C as in Ratio (M). Primes dividing d contribute a factor at most
    2 C² ℓ^(−ord_ℓ d) min(1,D log ℓ/L)²
each: the two choices for ℓ|g or ℓ∤g give identical exponent. For d>1 retain the minimum at just one prime, using D log(2d)/L there; drop the other minima. Taking square roots and applying Ratio (R) and Minkowski with the rapidly decreasing Mellin transforms proves (2).

## 2. Reintroducing the actual outer prime

Let P'_h denote the M=r c' k side of HardBand §3 restricted by h|M. For d≤T^.08 all allowed r≈T^.36 are coprime to d. Then
    ( Σ_{g≤T² squarefree} ‖P'_[g,d]‖₂² )^(1/2) ≪ (2+|ξ|)^C B(d)/√L.   (3)
For clarity write V for the short prime polynomial and V_r for its individual term. There is an exact identity
    P'_[g,d] = V U_[g,d] + Σ_{r|g in band} V_r (U_[g/r,d]−U_[g,d]).
The first term uses ‖V‖₄≪1/√L by the short prime fourth moment (r²≪T^.72≪Y), Hölder, and (2). In the correction at most O(1) primes occur for each g. Apply Cauchy there, sum first over g divisible by each r, and use (2) for both g/r and g; the sum of 1/r over this dyadic prime band is O(1/L). This proves (3). It does not assign independent random signs to the actual μ labels.

Let S⁰(d) be the extended equal-last-frequency main term of HardLaw §5 with d|M and (M,N)=1. Exactly as in HardBand §4, complete the j sum by smooth Poisson, use the z coordinate for the first Dδ, separate the other Dδ and the two composite dyadic masks by common height shifts, and separate the remaining smooth log_T factors by ordinary Fourier inversion. These transformations commute with the integer conditions. In particular no narrow independent dyadic mask on k or c' is introduced. The resulting harmonic integral costs O(δ L), and the coprimality inversion over squarefree g followed by joint Cauchy in g,t costs O(B(d)/L) by (3) and HardBand (3) on N. Rapid modulation tails are uniform since d is polynomially bounded. Therefore
    |S⁰(d)| ≪ δ B(d) + O_{A,δ}(T^−A),         d≤T^.08.               (4)
For larger d the weaker estimate |S⁰(d)|≪_{ε,δ}T^ε/√d from HardLaw (5) suffices.

## 3. The conductor convolution

HardLaw (1) and §5 allow replacement in H_b by
    Σ_{a,c≥1} τ(b) μ(a) μ(c)/(bac) · S⁰(bac)
with total ℓ¹ error over b bounded by O_δ(T^−.005) plus the smaller summed stationary errors. Here a,c are dummy divisors, τ is the divisor count, and the coefficient follows from π_M(M/b)=τ(b)φ*(M/b)/M. Replacing H by S⁰(1) incurs only the same stationary error. The term a=b=c=1 therefore cancels in the difference for b=1. All remaining terms have d=bac>1 and their combined absolute coefficient at fixed d is at most τ₄(d)/d, by the ordered four-divisor convolution. Applying (4) yields a bound
    ≪ δ/L · Σ_{d>1} τ₄(d) C₀^ω(d) log(2d)/d^(3/2)
        + O_{ε,δ}(T^ε Σ_{d>T^.08} τ₄(d)/d^(3/2)) + O_δ(T^−.005).
The first series converges by the divisor bound, and the second term is power small for sufficiently small ε. This proves (1).

The mechanism is the zero of Z−X for coincident Mellin variables, which survives every prime power in the actual divisibility restriction. It is not a gain in the complete-sample law at fixed M. This identifies the only possible unsuppressed index on this band, not the value of the remaining primitive statistic elsewhere or a contradiction to AH. Paper proof only.
