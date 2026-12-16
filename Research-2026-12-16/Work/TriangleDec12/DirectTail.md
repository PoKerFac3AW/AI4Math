# Removing the small proper divisors directly

This paper reduction uses the same smooth band F,V as CompletedCross.md, with L=log N,
N^ε ≤ H=N/K ≤ N^(1/6)/L^18, P=floor(√N/(H L^16)), ε fixed positive.
In particular (P+1)^3 > 3N and P≫H. All sums below are localized by F. Denote the band pairing by
  [Y,Z]=Σ_k V(k/K) i^(-k) Y(k) Z(k)/K.
Use the RH block budget Σ_{k~K}|X(k)|²/K ≪ NL² of the handoff for the centered sum X. The conclusion is
  [X,X]=[R,R]_{p≠q}+O_ε(NL)
where R(k)=Σ_{p>P prime} log p Σ_{u≥2} F(pu/N)e(kpu/(4N)).
Here the subscripts in the pairing refer to the labels of the primes on the two sides. This is a reduction for the specified range only.

## Exact identity

Write A for the band polynomial of small(P,n) in TriangleTail.lean, and B for the band polynomial of log n−1−higher(P,n). Then X+A=B−R and X²=R²+B(B−2R)−2XA−A² by signed_square. The parameter U of the symmetric Vaughan split is absent. Each retained prime p divides n properly, so u≥2. By prime_count there are at most two distinct retained prime divisors of a single n. If both are present their complementary factor is ≤n/(P+1)^2 by two_factor_budget.

## Bounding A

On the support n>N/L²>P so every d≤P dividing n is proper. As in BlueCenteredFirstPrime4 §1 Poisson summation gives packets with reduced center a/t, H≤t≤P, and coefficient
  c_t=Σ_{t|d,d≤P} Λ(d)/d.
Only t=p^j occur, and c_t≤2 log p/t. The prime component c_p=log p/p+O(log p/p²). Discard the error and t with j≥2: their weighted energy Σ |Y(k)|²/K is ≪ N L³/√H by the additive large sieve in §2 (P²≤N), using at most t/H numerators and
  Σ_{p^j≥H, j≥2, p^j≤P} 1/p^j ≪ L/√H
by dyadic counting. The entire A has energy ≪NL² by the same estimate and Chebyshev. Cauchy therefore absorbs these discards against A or X. The sign convention here is positive for A.

For the remaining prime packets the cross [X,A] is O(NL) by the calculation in CompletedCross.md with t=p≤P, no cofactor, |c_p|≤L/p. The principal cost is ≪N Σ_{p≤P} log p/(p−1)≪NL. The nonprincipal and freezing bounds there depend only on the coefficient cap, maximum denominator and numerator count. Its proof applies directly with T=P.

## Prime self term

The off-diagonal argument in SignedSelf.md now costs ≪P Σ_{p≤P} log² p≪P²L. The freezing error is ≪PL^9. For the diagonal a<p automatically and the smooth numerator sum is bounded by C min(p/H,1/||N/p||) by geometric summation with partial summation. Thus on a dyadic prime block R₀≤p<2R₀, R₀≥H, it remains after division by N to bound
  L²/R₀ Σ_p min(1, 1/(A₀ ||N/p||)),  A₀=R₀/H.
The distance-zero value is 1. This is O_ε(L(A₀^(-1/2)+N^(-c))) by the following count, using δ=A₀^(-1/2) and Chebyshev outside the exceptional set. Summing blocks costs O_ε(L).

For any δ≤1/2 the number of such primes with ||N/p||≤δ is ≪_ε R₀(δ+N^(-c))/L. Here are details to avoid assuming equidistribution over primes. On multiples of d≤N^(ε/4), apply the fixed-order derivative test and Erdős–Turán as in SignedSelf.md to hN/(dx), x~R₀/d, 1≤h≤N. The j-th derivative scale λ satisfies λ(R₀/d)^j ≍ hN/R₀≥√N and λ≪N^(-1) for fixed j>10/ε+2. This gives 2δ R₀/d+O_ε(R₀ N^(-η)) integers, uniformly for some η>0. Endpoints are covered by discrepancy, with a harmless O(1).

Take z=N^κ, 0<κ<min(ε/8,η/8). Set G=Σ_{l≤z} μ²(l)/φ(l)≫log z by squarefree density and partial summation. Define y_l=μ(l)/(φ(l)G) for l≤z and λ_d=d Σ_{l≤z,d|l} μ(l/d)y_l. Then λ_1=1, |λ_d|≤z, and Σ_{d≤z,j|d} λ_d/d=y_j by inversion. Use the majorant (Σ_{d|n,d≤z} λ_d)² for primes n≥R₀. The main quadratic form Σ_{d,e≤z} λ_d λ_e/[d,e]=Σ_j φ(j)y_j²=1/G by expanding gcd(d,e). The error is O(R₀ N^(-η) z^4). This proves the count after decreasing c. For δ>1/2 use Chebyshev. The derivative estimate used here is the fixed-order bound in https://arxiv.org/abs/2407.02094.

## B and the equal-prime pairs

The smooth log n−1 polynomial is negligible by the q=1 estimate of TypeII.md. For higher(P,n) use 0≤higher≤log n and count multiples of p^j>P, j≥2. Its coefficient square mass is ≪ NL³/√P. Full Parseval gives band energy ≪NHL³/√P ≪ N L^(-16), since H≤N^(1/6)/L^18 and √P ≍ N^(1/4)/(√H L^8). With R=B−X−A this absorbs [B,B−2R] by Cauchy.

For M=pu+pv<3N the number of equal-prime labeled pairs with sum M is at most 2M/(P+1) by diagonal_count. Smooth summation by parts gives |Σ_k V(k/K)e(k(M−N)/(4N))/K|≪(1+|M−N|/H)^(-2), as |M−N|≤2N. Hence their absolute cost is ≪NHL²/P≪NL. This proves the reduction.

## Outstanding estimate

For distinct p,q>P and u,v≥2 the kernel is supported effectively on |pu+qv−N|≲H. For fixed p,q,M the allowed u lie in one residue class modulo q; the number of possibilities is ≤1+M/(pq). Since p,q>P, the 1 term cannot be dropped. Controlling the signed sum over these residue classes, and the bands outside this H range, remains necessary. Only the finite identities and counting lemmas listed in TriangleTail.lean have been checked in Lean here.

## Removing the small product range for different prime labels

In the preceding reduction discard the entire subfamily pq≤N/L^6, p≠q. Indeed each of p and q is then <N/L², so u=1 and v=1 contribute exactly zero by the left cutoff. Extend each multiple sum to all integers. By Poisson, the p signal without its log factor equals
  N/p Σ_{a∈ℤ} F̂(Na/p−k/4).
On the band k∈[K,2K] only 0<a<p matters. More precisely retain |Na/p−k/4|≤L^6. The omitted part is negligible to every power of N by the Gevrey decay in BlueCenteredFirstPrime4 §1, with sample spacing N/p≥1. The same holds for q. Simultaneous retention would give 1≤|aq−bp|≤2L^6 pq/N, excluding pq<N/(2L^6). To cover exactly the range stated, use retention radius L^6/3 instead on both sides; the discarded tails still have size O(exp(−cL²)) and 2L^6 pq/(3N)≤2/3. Polynomial factors and the total number of labels do not affect this conclusion. The frequency separation is checked by disjoint_packets in TriangleTail.lean.

The remaining distinct-prime interactions thus have pq>N/L^6 and uv<9NL^6/4. With M=pu+qv fixed, solution_count bounds the number for each ordered label pair by 1+floor(M/(pq)); in particular for pq>M there is at most one. This bound says nothing about cancellation across M. For example the component u=v=2 already samples p+q near N/2, with an odd kernel in 2(p+q)−N. Its central value vanishes in the imaginary part for real weights. A proof may use cancellation between different cofactors and need not bound this component separately.
