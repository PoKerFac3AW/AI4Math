# Removing higher powers of the Λ-variable from the signed Vaughan Type-II band

**Status: paper estimate, not formalized in Lean.** This removes a subfamily, not the surviving prime-variable contribution. No independence, GRH for characters, or Möbius short-interval hypothesis is used.

## Setup and result

Let L=log N, L²≤H=N/K, K≤k<2K, θ=k/(4N). The same real F(x)=φ(x)χ(L²x) as in the localized Vaughan formula is used throughout: φ supported in [0,3/2), χ=0 below 1 and 1 above 2, smooth fixed Gevrey-2 cutoffs, extended by zero to negative x. Constants may depend on them. Put U=V=⌊√H/2⌋. For the Type-II sum Y_k over d>U, ℓ>V, r≥1 with coefficient μ(d)Λ(ℓ)F(dℓr/N)e(θdℓr), let P_k denote the part with ℓ=p^j, j≥2. This condition concerns the **inner variable**, not whether dℓr is itself a prime power.

For L²≤H≤N^(1/9), uniformly,
  
  (Σ_{k∼K} |P_k|² / (KN))^(1/2) ≪ H^(−1/8) log^C(2H),                      (1)

with an absolute finite C. Here and below the notation means the entire sum is divided by KN. Consequently, if Σ_{k∼K}|Y_k|²≪KN L² as provided by a separate block estimate, then removing P_k in the signed band sum with bounded real W,

  Σ_{k∼K} [W(k/K)/k] Im(i^(−k) {Y_k²−(Y_k−P_k)²}),

costs O(NL) **summed over all dyadic blocks** in this range, by Cauchy and (1). The given block estimate, not a bound on absolute values of all factors, is the only extra input for that conclusion. In fact for this high-frequency range the elementary Parseval estimate on the entire Λ sum alone is not a substitute for that block estimate.

## Exact reversal and exceptional singleton

For each ℓ the identity Σ_{d|s}μ(d)=1_{s=1} gives

 P_k = Σ_{ℓ=p^j>V, j≥2} (log p) F(ℓ/N)e(θℓ)
       − Σ_{ℓ=p^j>V, j≥2} (log p) Σ_{d≤U} μ(d) Σ_{r≥1} F(dℓr/N)e(θdℓr).   (2)

The first term must not be dropped: s=dr=1. On n<3N/2, complete discrete Parseval mod 4N bounds the normalized squared norm of this term by O(H N^(−1/2)L³), since at most O(√N L) powers occur. This is negligible in (1).

## Far tail ℓ>H⁴

For the second term let α(s)=Σ_{d≤U,d|s} μ(d). For x≥1,

  Σ_{s≤x} |α(s)|² ≤ x Σ_{d,e≤U} 1/[d,e] ≪ x log³(2U).

Indeed write d=ga,e=gb with (a,b)=1 and discard coprimality. For T≥2, the absolute counts of all powers in (P,2P] and the corresponding tail satisfy

  #{p^j∈(P,2P], j≥2} ≪ √P log(2P),
  Σ_{ℓ=p^j>T,j≥2} Λ(ℓ)/ℓ ≪ T^(−1/2) log²(2T).

For b(n)=Σ_{ℓ|n, ℓ=p^j>T,j≥2} Λ(ℓ)α(n/ℓ), Cauchy uses Σ_{ℓ|n}Λ(ℓ)=log n to give

  Σ_{n≤3N/2}|b(n)|² ≪ N L log³(2U) T^(−1/2)log²(2T).

Multiplying by bounded F and applying Parseval mod 4N costs O(H L log³(2U) T^(−1/2)log²(2T)) in normalized squared norm. With T=H⁴ and L≤√H this is O(H^(−1/2)log⁵(2H)). No truncated range of d>U was bounded by absolute values here; reversal to d≤U was essential.

## Rational centers, ℓ≤H⁴

Write q=dℓ≤Q=UH⁴≤√N in the baseline range, and a_q=Σ_{dℓ=q, d≤U, V<ℓ≤H⁴, ℓ=p^j,j≥2} μ(d)Λ(ℓ). Then |a_q|≤log q. With Fourier convention e(−ξx), Poisson gives the exact second term on this ℓ-range as

  Σ_{q≤Q} (N a_q/q) Σ_{j∈ℤ} F̂(Nj/q−k/4).

The cutoff is not fixed in N. Uniformly ||F||₁+||F′||₁≪1, ||F″||₁≪L², and ||F^(B)||₁≪_B L^(2B) for fixed B. Hence
  |F̂(x)|≪min(1,|x|^(−1),L²|x|^(−2)).
For j/q outside [K/(8N),K/N], the argument has modulus ≫ K, and for a fixed q≤N the spacing is ≥1. These terms are O_A(N^(−A)) after all q summation using B large and K≥N^(8/9). The same argument below works whenever K≥N^(2/3), q≤N. In particular j=0 is absent from the retained window.

Reduce j/q=a/t in this window, (a,t)=1. The total coefficient at such a center is N c_t with c_t=Σ_{q≤Q,t|q} a_q/q. The number of possible a is at most ⌊tK/N⌋=⌊t/H⌋, since a≥1. Thus only t≥H occur: there is no uncontrolled +1 term. Distinct N a/t are separated by ≥N/Q², whereas the sampled k/4 are separated by 1/4. Summing the displayed Fourier majorant on any set of separation Δ costs ≪(1+Δ^(−1))log(2L) uniformly in translation (split at 1 and L²). Cauchy with the absolute row and column sums of this matrix (Schur) therefore gives

  Σ_{k∼K}|Σ_{a/t} N c_t F̂(Na/t−k/4)|²
    ≪ (1+Q²/N) log²(2L) · N² Σ_{t≤Q} (t/H)|c_t|².

The divisor recombination is
  |c_t|² ≤ (Σ_{t|q≤Q} 1/q)(Σ_{t|q≤Q}|a_q|²/q)
          ≪ log(2Q)/t · Σ_{t|q≤Q}|a_q|²/q,
so Σ_t t|c_t|² ≪ log(2Q) Σ_{q≤Q} τ(q)|a_q|²/q.
Moreover
  Σ_{q:a_q≠0} τ(q)/q ≤ (Σ_{d≤U} τ(d)/d)(Σ_{ℓ=p^j>V,j≥2} τ(ℓ)/ℓ)
                       ≪ log²(2U) V^(−1/2) log²(2V),
since τ(p^j)=j+1≪log(2ℓ) and the same power count applies. As N²/H=KN, log(2L)≪log(2H), Q≤H^(9/2), and V≍√H, this proves (1). For a bound b_H on the left of (1), the error per block is O(N(L b_H+b_H²)); Σ_H b_H+Σ_H b_H²=O(1) over a geometric sequence H≥L², even with the fixed logarithmic powers. This proves the stated total cost.

## Extension by allowing controlled overlap

Keep U=V=⌊√H/2⌋ and fix any η>0. For H≤N^(1/4−η), use T=√N for the far tail, and split V<ℓ≤T into dyadic P<ℓ≤2P (truncate endpoints). For each P put Q=2UP. The same proof without discarding the spacing loss gives a normalized L² norm

  ≪ (1+UP/√N) P^(−1/4) log^C(2HP).

Indeed the power-divisor tail starts at P and log(2L)≪log(2H). Minkowski and geometric summation from the two ends give
  ≪ H^(−1/8) log^C(2H) + H^(1/2)N^(−1/8) log^C(2N).
The Parseval tail costs ≪ H^(1/2)N^(−1/8) log^C(2N) in the same norm, and the singleton is smaller. Thus (1) with this additional term still costs O_η(NL) across blocks since the second term is power-saving.

More generally fix 0<α≤1/2, U=⌊H^α/2⌋, V=⌊H^(1−α)/2⌋, UV≤H/4. With T=√(NH)/U, the same two endpoints and the far tail have joint bound

  ≪_α H^(−(1−α)/4) log^C(2H) + H^(3/8)U^(1/4)N^(−1/8) log^C(2N).

Here Q≤2√(NH)≤N for large N in the stated range. The total removal therefore also holds for H≤N^(1/(3+2α)−η), approaching, not attaining, exponent 1/3 for fixed positive α tending to zero. This uses an asymmetric Vaughan split, so it is not a claim that a previously fixed symmetric residual has this larger range.

**Remaining problem:** these estimates do not control the unsieved ℓ prime terms. The sparse-factor tail estimate fails for the complete prime variable (Σ_{p∈(P,2P]} log p/p has constant order). The argument is a genuine deletion of a Type-II subfamily, not a proof of a logarithmic saving on the surviving main family.


## F. A net deletion for the true prime variable at the high-frequency end

Return to the symmetric U=V=⌊√H/2⌋, and let L²≤H≤exp(√L), T=exp(√L). Let P'_k denote the Type-II part with V<ℓ=p≤T prime. Then, under RH,

  (Σ_{k∼K}|P'_k|²/(KN))^(1/2) ≪ log(2T).                                   (3)

The proof is different from bounding sparse powers. In (2) the singleton vanishes identically as p≤T<N/L². In the rational-center computation Q≤UT≪√N and the smooth tail away from the retained window is negligible. There is **no log log loss** in the matrix norm: for any finite list of frequencies ξ_j=N a/t spaced by ≥1, Parseval on [0,4] gives

  Σ_{k∈ℤ}|Σ_j b_j F̂(ξ_j−k/4)|² = 4∫₀⁴ |F(x)|² |Σ_j b_j e(−ξ_j x)|²dx ≪ Σ_j |b_j|².

Indeed majorize |F|² by a single fixed smooth nonnegative compactly supported function on ℝ, then use its rapidly decaying Fourier transform and spacing ≥1 in the Gram matrix. The bound is independent of derivatives of F.

For t≥H with t|dp, d≤U and p prime, one must have p|t and t=p e with e|d and p≥H/U>U. Such a p is unique for a given t since e≤U. Define B_e=Σ_{r≤U/e,(r,e)=1} μ(r)/r. The coefficient after reducing fractions is exactly c_t=(log p/t) μ(e)B_e, up to the common minus sign. In particular no other p can contribute at that denominator.

By RH partial summation Σ_{r≤x} μ(r)/r≪x^(−1/4) for x≥1. Excluding factors of e via convolution with integers h supported on primes dividing e gives

  B_e=Σ_{h≤U/e, rad(h)|e} (1/h) Σ_{r≤U/(e h)} μ(r)/r,
  |B_e| ≪ (e/U)^(1/4) A(e),    A(e)=∏_{v|e,v prime} (1−v^(−3/4))^(−1).

The average of A(e)² is bounded: expand it as Σ_{f|e, f squarefree} ∏_{v|f}(A(v)²−1), and use ∏_v(1+(A(v)²−1)/v)<∞. Therefore Σ_{e≤U} |B_e|²/e ≪ U^(−1/2)Σ_{e≤U} A(e)²/√e ≪1. Summing the exact coefficients,

  Σ_t t|c_t|² ≤ (Σ_{p≤T}(log p)²/p)(Σ_{e≤U}|B_e|²/e) ≪ log²(2T),

by Chebyshev and partial summation. This gives (3). The target cross and square terms are then O(N(L log T+log² T)) per band by the same block hypothesis as in (1). There are O(√L) blocks in this range, so the entire deletion costs O(N L²). The remaining prime variable p>T is not estimated by (3).

A second scale choice follows by exactly the same proof: for H≤exp(L^(2/3)), remove V<p≤C₀√H for any fixed C₀>2. Now the sum of (log p)²/p over this fixed-ratio interval is O_{C₀}(log(2H)), not O(log² H). The resulting norm is O_{C₀}(√log(2H)); summing N L √log(2H) over log H≤L^(2/3) costs O(N L²). To use both deletions, take the second one only where H>exp(√L). This extends a shorter prime interval to additional blocks, without claiming all large primes or all H.

