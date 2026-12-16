# From short rational carriers to every continuous carrier in a broad central range

Use AH_SpectralScatter's two real microboxes (or the same range of x,η,δ), with their actual signed coefficients. For any fixed B,J>0 the following holds **unconditionally**:

 sup_{L^−B≤α≤L^B} | E_w Y(t) conjugate(χ(t)) α^(−it) | ≪_{B,J} L^−J.      (1)

Here L=log T, and α need not be rational. With Dirichlet GRH one may take T^−δ≤α≤T^δ and obtain O(T^−.005) for these boxes. This is a uniform first moment, not a claim that the integral of its square multiplied by T is negligible on the whole real band. We give also a GRH estimate of that latter kind on an explicit set of carriers.

## 1. Uniform stationary transform

As in Scatter §1 the stationary variable is X=α pD/N. The factor after the height average is √α/(TN) times e(−αpD/N)w(X/T) and the original log factors and smooth masks. The O(1/T) Stirling replacement is harmless by the same absolute count, now without a,b. For precision in the GRH power estimates one may use the O(T^−3/2) stationary remainder with the first Stirling correction included as a smooth O(1/T) amplitude; even the crude O(1/T) error alone is O(T^−.45) after summation. Dyadically write N≈R≤T^.020, p≈P≥T^.28, D≈D₀≥T^.59, where endpoints are understood up to constants. Then

           P D₀ ≍ TR/α,       R≥T^(.75η)/2,   δ<η/4≤.0015.

After extracting the size P D₀ the cost per N is O(L^C/√α) times the normalized bilinear average. All smooth weights after scaling have uniformly bounded derivatives up to log powers; Fourier separation on enlarged dyadic boxes is as in Scatter.

For each N approximate α/N by a reduced a_N/q_N with q_N≤T^.96 and error ≤2/(q_N T^.96) by Dirichlet approximation. If q_N>T^.08 the bilinear average is

 ≪ L^C (1/q_N+1/P+1/D₀+q_N/(PD₀))^(1/2).

Indeed put the condition (D,N)=1 into its own coefficient, apply Cauchy in D and the additive large sieve to p on consecutive blocks of length at most q_N/8. On each such block the frequencies αp/N are separated modulo one by ≫1/q_N, and Cauchy across the blocks costs O(1+P/q_N) in the squared estimate. The smooth separation has fixed log costs. Summing over N the last term costs ≪L^C √(R T^−.04), the first ≪L^C R T^−.04/√α; all four are O(T^−.009). This estimate does not require any coprimality of p with q_N.

## 2. All small denominators have a common rational centre

For q_N≤T^.08 the fractions N a_N/q_N differ from α by O(T^−.94), so their reduced values all coincide by rational spacing. Write this value as a/b, (a,b)=1. Then b≤T^.08, a≍α b, and

 h=(a,N),    N=h N′,     q_N=b N′,     λ=α−a/b,     |λ|≪T^−.94.

One may freely keep only those N assigned to this part; there is no regularity assumption on that subset. The residual phase is e(−λpD/N). On the common variable x=αpD/(TN) this is e(−λTx/α). Put H=1+|λ|T/α≪T^.062. Multiply this phase by a fixed smooth compact cutoff in x equal to one on supp w, and Mellin invert. Its transform has sup norm ≪H^−1/2 by the second derivative bound on log x (bounded H is immediate), and decays as O_j((1+|τ|)^−j) for |τ|≥C H by nonstationary integration by parts. In particular there is no cost √H if one uses its supremum *inside* a hybrid large sieve. The remaining smooth weights are separated independently of τ.

Extract l=(D,b), D=l D′; D squarefree implies (D′,bN)=1, (l,N)=1, l squarefree. The reduced denominator of the rational phase in pD′ is M=(b/l)N′≤T^.08; its numerator a/h is a unit. The original k(D)=μ(D)D/φ(D) splits as k(l)k(D′). Expand on units modulo M as in Scatter with primitive conductor q|M, magnitude ≪√q/φ(M) per character. Replace k(D′)1_{(D′,bN)=1} by μ*H_{bN} as in Scatter §2, with D′=w₀ z. This is done with primitive characters on nonunits as well: the full convolution vanishes there. For w₀>T^.20 its absolute weight costs T^−.15+o(1) against the full character cost ≤√M by Parseval, and at worst R/√α times log powers in the original labels. This tail is estimated before residual Mellin inversion; it is O(T^−.08). The long z length Z≍D₀/(lw₀) is at least T^.31 up to constants. The other leaf is p, and both carry the same primitive χ and modulation n^(iτ).

## 3. Hybrid saving and the variable denominator count

With q≈Q, denote the two separated sums divided by their lengths by U_χ(τ),V_χ(τ). The hybrid large sieve gives

 ∑_{q≈Q}∑_{χ primitive} ∫_{−J₀}^{J₀} |U_χ(τ)|² dτ ≪ L^C(1+Q² J₀/Z)

for J₀≥1, and likewise with P for V. To see this directly, average the underlying sequence on moving log intervals of length 1/J₀. The Fourier transform of the interval has modulus ≫1/J₀ for |τ|≤J₀. By Plancherel the left side before normalization is bounded by a constant times J₀² times the integral of the character second moments of these interval sums. Each interval has integer length O(1+Z/J₀); the primitive multiplicative large sieve with arbitrary starting point applies there, and each coefficient occurs on log length 1/J₀. This proves the bound, absorbing 1 in Q². In particular Q²H≪T^.222 is smaller than BOTH leaves. Cauchy with the Mellin supremum bound therefore gives

 ∑_{q≈Q}∑_{χ primitive} ∫ |Mellin(τ) U_χ(τ)V_χ(τ)|dτ ≪ L^C H^−1/2.

For the tails use dyadic J₀≥CH and the rapid bounds of §2 with the same hybrid estimate, not a pointwise truncation at a fixed τ.

At fixed h|a, l|b, w₀, q the number of eligible N is at most
 O((R/h)(q,b/l)/q)
since q/(q,b/l) divides N′. The absolute coefficient cost for one N after normalization is at most
 L^C √q h/(√α b R w₀),
using 1/φ(M)≪L^C l h/(b R), and 1/(l w₀) from the D length. The Mellin phase outside the two leaves has modulus one. Hence a dyadic conductor block costs at most

 L^C H^−1/2 τ(a)τ(b) min(Q,b)/(√α b√Q).                             (2)

For L^−B≤α≤L^B this is ≪L^{C_B}(H^−1/2 Q^−1/8 b^−1/8): use τ(a)τ(b)≪_B L^{C_B} b^.25 and check the two orders of b and Q (the stronger b^−.125 gain has room in either case). If any of H,Q,b is above a sufficiently large fixed log power this proves (1). Otherwise for |τ| below a sufficiently larger log power use the reciprocal Siegel–Walfisz bound for μ(z)χ(z), including q=1, by partial summation. It gives an arbitrary log power after the polynomial modulation losses. The remaining τ tail follows by rapid decay, using the hybrid bound as before. All outer divisor sums are then at most log powers. This proves (1).

## 4. Stronger major-arc deletion with Dirichlet GRH

On the real band T^−δ≤α≤T^δ let 𝔄 be its intersection with the union of |α−a/b|≤4T^−.94, 1≤b≤T^.08, a positive and coprime to b. This time use the SAME rational centre for ALL N on a given arc (even those previously assigned a large denominator). Then M=bN/(lh)≪T^.10, still below p, and H≪T^.062. Under Dirichlet GRH apply the reciprocal bound of LiftTail §4 to the entire k(D′)1_{(D′,bN)=1}χ(D′) leaf without truncating any convolution. Its Dirichlet series is 1/L(s,χ) times an absolutely convergent Euler correction on Re s≥1/2+κ, κ>0, with finitely removed factors costing T^o(1): compare 1−rχ(r)r^−s/(r−1) to 1−χ(r)r^−s. Hence its smooth sum at length D₀/l≥T^.51 up to constants is ≪(D₀/l)^(1/2) T^o(1) for |τ|≤T^.1 by Mellin shift, with the usual meaning of arbitrarily small fixed powers. This includes q=1 because 1/ζ has a zero rather than a pole. Keep the prime leaf trivial (the principal pole precludes the same assertion for it). Combining the full √M character cost and O(√H) Mellin L¹ bound yields at most
 T^o(1) R α^(−1/2) T^(.05+.031−.255) ≪ T^−.15
over all N, with the separated Fourier tails absorbed by fixed derivatives. Outside 𝔄 only the minor estimate is needed. This gives the claimed uniform O(T^−.005) and, in addition,

 T ∫_{𝔄} |E_w Y conjugate(χ) α^(−it)|² dα/α ≪ T^−.07.

Indeed the arcs have log length O(T^(-.94+.16+2δ)) and δ≤.0015. This is a continuum deletion at height resolution, not just an estimate at their rational centres. The estimates do not show vanishing of the complementary energy. The GRH step was used here only for the stronger power and energy bounds; it is not part of (1).
