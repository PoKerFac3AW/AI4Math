# Signed self term for the enlarged prime layer

Paper derivation extending §6 of BlueCenteredFirstPrime4.md. Use its definitions, smooth band and localization. Fix ε>0. Suppose
N^ε ≤ H, U=floor(√H/2), U<P, T=UP≤N^(1/3)/log^12 N.
For any subset of primes U<p≤P the signed self term
|Σ_k V(k/K) i^(-k) Y(k)^2/K| ≪_ε N log N.
This saves a log over the absolute self budget when P/U is polynomially large. Combined with the full cross estimate in §6 for the interval, it permits removing that whole interval at this cost. The cross estimate is used only for this latter implication.

## Packet isolation

Write L=log N and e(x)=exp(2πix). Centers 4Na/(pe) are separated by ≥4N/T². By §1 truncate each packet at distance L^6 from its center with negligible error (all counts and coefficients are polynomial). The remaining supports are disjoint. Freeze V at each center, then restore its packet tails. The total error is O(L^6/K) times the absolute self estimate O(NL²) of §6, hence o(N). By quarter-spacing Poisson summation applied to the square of the transform, the inner sum is exactly
Σ_k i^(-k) F̂(x-k/4)^2 = 4 e(-x)(F*F)(1)
since supp(F*F) ⊂ [0,3]. Thus after dividing by N it suffices to bound by O_ε(L)
H Σ_{p,e} (log p)^2 |B_e(U/e)|²/(pe)^2 |Σ_{(a,pe)=1} V(4Ha/(pe)) e(-Na/(pe))|.
Here e as integer is the cofactor, 1≤e≤U. On support a<p because e≤U<H. Only (a,e)=1 needs sieving.

## Two mean estimates

For E=U/2^b, E/2<e≤E, b≥0, one has
Σ_e |B_e(U/e)|^4 ≪ E (1+b)^(-8).
Indeed expand B_e as in §6 over integers l with rad(l)|e. By Minkowski, after normalizing counting measure by E, the fourth root is at most
C Σ_l [l rad(l)^(1/4)]^(-1) sup_{x≥2^b} |M₁(x/l)|.
For l≤2^(b/2) use PNT decay of order 3. For the tail use the convergent series after multiplying by (log(2l))^3 (Euler product, or expand the third log moment over prime powers). This even gives exponent 12.

For p in (R,2R], A=RE/H≥1/2 (smaller boxes have no terms), let Z_e denote the absolute numerator sum divided by A. Then Z_e≪1 and, for E≥N^(ε/4),
(1/E) Σ_e Z_e ≪_ε A^(-1/2)+N^(-c_ε).
Indeed inclusion-exclusion over d|e with e=dm and partial summation bound each d-term by
C min(1/d, 1/(A ||N/(pm)||)),
where double bars mean distance to an integer and zero distance uses the first bound. For d>N^(ε/8) use Σ 1/d². For smaller d the sequence N/(pm), E/(2d)<m≤E/d, has discrepancy O_ε(N^(-c_ε)). To see this put M=E/d≥N^(ε/8). For 1≤h≤N, the j-th derivative of hN/(px) is comparable in magnitude to λ=hN/(pM^(j+1)) on this interval. Choose fixed j>24/ε+2. Then λ≪N^(-1), λ M^j≥N/T. Apply the fixed-order van der Corput derivative test (https://arxiv.org/abs/2407.02094) and Erdős–Turán. For distance below √(d/A) use the count O(M(√(d/A)+N^(-c_ε))) and the trivial weight 1/d. Outside use 1/√(Ad). After division by E the sum is bounded by
C Σ_d [A^(-1/2)d^(-3/2)+N^(-c_ε)d^(-2)].
The exceptional-set split is isolated in TrianglePhase.lean.

## Summation

Cauchy and Z_e²≪Z_e bound each box by
C log(2R) (1+b)^(-4) [A^(-1/4)+N^(-c_ε/2)],
using Σ_{p~R} (log p)²/p ≪ log(2R). At fixed b the geometric A-term sums to O(L) before the b weight, and O(L²) times a power saving is bounded. For E<N^(ε/4) use Z_e≪1 directly, giving O(L² Σ_{b≫_ε L}(1+b)^(-4))=o(1). This proves the stated bound.

At H=N^(1/8), for example, the allowed upper prime exponent approaches 13/48 instead of 1/16. The remaining large primes and their signed interactions, and subpolynomial H, still require estimates. No claim here covers the full frozen triangle.

## Extension to T ≤ √N, including close pairs

For the signed self term alone the same estimate holds through T=√N, for H≥N^ε. This replaces packet isolation, which used a power gap. Here is a proof. Retain α=a/t as above, c_α=c_t and x_α=Nα, and write f_α(k)=F̂(x_α−k/4). The points x_α have spacing at least N/T²≥1. Since |F̂(y)|≪min(1,1/|y|) by bounded variation, for every integer k we have Σ_α |f_α(k)|≪L by harmonic summation. Moreover max |c_α|≪L²/H and Σ_α |c_α|≪TL²/H by the numerator count. In the expanded square freeze V on the first index only. The error is bounded by
N²/K² Σ_α |c_α| Σ_k |k−4x_α| |f_α(k)| sup_j Σ_β |c_β f_β(j)| ≪ T L^9 = o(N)
using the moment from §5b. The retained expression holds on supp V, and the frozen sums extend over all k since V vanishes outside its support and the displayed error controls both tails.

Quarter-spacing inversion for each pair gives exactly
Σ_k i^(-k) f_α(k) f_β(k) = 4 e(−Nβ) ∫₀¹ G(u) e(−Nu(α−β)) du,
G(u)=F(u)F(1−u).
The diagonal is the one already treated. For α≠β integrate by parts. Endpoints vanish and ∫|G'|≪1. At fixed u the kernel is 1/(α−β), with separate phases of modulus one on both indices. Apply the real-line weighted Hilbert inequality of Montgomery–Vaughan (Theorem 2, https://personal.science.psu.edu/rcv4/personal/Publications/s2-8-1-73.pdf), in bilinear form by polarization, to weights bounded by C|c_α| and |c_β|. With local spacing δ_α≥1/(tT) the whole off-diagonal after multiplication by N²/K costs at most
O(H Σ_α |c_α|² t T) ≪ T Σ_{p≤P} log² p Σ_{e≤U} |B_e(U/e)|² ≪ T P L U = T² L.
The first inequality used ≤t/H numerators. The second follows from Chebyshev and the fourth moment above. This off-diagonal estimate also holds for subpolynomial H≥L². It includes comparable denominators and natural determinants in the full signed sum, without an absolute bound for arbitrary restrictions on pairs. The full cross against X is still only covered by the previous conductor range. TrianglePhase.hilbert_budget separates the spacing multiplier T from the cofactor mass bound U.

