# Bipartite height-squared identity for the true hard additive cut

Paper proof; no Lean verification. This note does not estimate the entire hard centered Goldbach triangle by O(N log²N). It replaces the two-track oriented residual by a one-track alternating squared height without any periodic complete-cycle assumption.

## Arithmetic normalization

It suffices to treat odd N: the difference S(N)-S(N-1) is one exact boundary of size O(N log(2N)) by Cauchy and Σ_(n<=N)(Λ(n)-1)^2≪N log(2N). Under ordinary RH, higher prime powers and p=2 can be removed at cost O(N log²N) from any hard triangle on a consecutive integer interval invariant under x↦N−x. Indeed V=Λ−P_odd has nonnegative total O(√N), where P_odd(n)=log n on odd primes and 0 otherwise, and every hard-row sum of P_odd−1 is O(√N log²N) by the RH prefix theorem and ΣV≪√N. Both mixed terms involving V are thus O(N log²N); V×V is O(N). This applies to the clipped pure additive triangle from the central wall equivalence, and to the full triangle.

Write f=P_odd−1 on a symmetric consecutive interval I=(x₁,...,x_H), with x₁ even and x_H odd. If a nonempty symmetric interval originally starts odd, remove its first and last integer. At most two rows and two columns change, each of size O(√N log³N) by the pointwise bound on f and the RH prefix bound on its signed row. For odd N, any such symmetric interval has even H. All remaining restrictions are actual integer hard cutoffs; no smoothed mask is used.

For k=1,...,H let e_k=(f(x_k)+f(N−x_k))/2, o_k=(f(x_k)−f(N−x_k))/2, and s_k=(-1)^(x_k+1), so s₁=−1, s_H=+1 and
o_k=s_k (e_k+1).
This uses genuine odd-prime support: in a reflected pair of opposite parity one position contributes no prime weight. Put E_k=Σ_(i<=k)e_i, E_0=0, M=E_H, and Z_k=E_k−M/2. Then E_(H−k)=M−E_k by even reflection of e, and the sum of the odd o is zero.

## Exact alternating energy theorem

Let Q=Σ_(a,b∈I,a+b<=N) f(a)f(b). Right reflection of b turns this into Σ_(i<=j) f(x_i)f(N−x_j). Expanding the signed triangular matrix,
Q= M²/2 +(1/2)Σ_k f(x_k)f(N−x_k) +∑_(i<j)(o_i e_j−o_j e_i).
Discrete integration by parts, with Σo=0, gives the last term as −2Σ_k o_k(E_(k−1)+e_k/2). By the arithmetic color identity, twice this unsigned-sign integral is
2Σ_k o_k(E_(k−1)+e_k/2)
=Σ_k s_k[E_k²−E_(k−1)²]+Σ_k s_k[E_k+E_(k−1)].
The linear sum telescopes to M (since s_H=1). The quadratic sum is M²+2Σ_(k=1)^(H−1)s_k E_k². By reflection Σ s_k Z_k=0, and Σ_(k=1)^(H−1)s_k=−1, so this equals M²/2+2Σ_(k=1)^(H−1)s_k Z_k². The pure mass square in Q cancels exactly, not by a pointwise RH estimate. Therefore
Q = (1/2)Σ_k f(x_k)f(N−x_k) − M − 2Σ_(k=1)^(H−1) s_k Z_k².
The first two terms are O(N log(2N)) by Cauchy and the genuine prime second moment. Thus the sharp target reduces to the alternating second moment of a single reflected cumulative clock at adjacent true integer steps. This is not a cancellation of the alternating energy itself.

A spatial level formulation, valid without the parity simplification, places signed weight o_k uniformly along the line segment from E_(k−1) to E_k (a point mass if equal). The resulting signed measure μ has total zero, satisfies ∫t dμ=Σ o_k(E_(k−1)+e_k/2), and yields
|oriented term|≤2∫_R |μ((−∞,t])| dt
by integration by parts for signed measures. In the actual f, o_k=0 when neither position gives a prime (once powers are removed); hence only genuine prime events enter the signed crossing measure while the background changes height. This is an exact height statistic, not a numerical fitting route.

## A sparse common-endpoint obstruction (not actual primes)

A model satisfying the structural constraints but not actual primality shows these constraints cannot prove the remaining energy bound. Take positive integer W large and L a large multiple of 4W, L≫W; take M₀ macroloops of four consecutive blocks, each block length L, in the first half of an even-length interval starting at an even position. Define uniform background −1 with allowed positive W impulses only at odd positions of the first physical track (even positions of that half may carry the other, reflected color). In a block's microcells of length 4W, designate respectively event counts by (positive-color,negative-color)
(3,3), (4,0), (1,1), (0,4)
in the four blocks of a macroloop. They fit by parity. At a positive-color event e=W/2−1,o=W/2; at a negative-color event e=W/2−1,o=−W/2; at all other steps e=−1,o=0. These satisfy o=s(e+1) exactly. Then the four total block increments of (e,o) are (L/2,0),(0,L/2),(−L/2,0),(0,−L/2). Reflect the second half with e even and o odd to recover a global f=e+o having no positive impulses in the even positions, with f at an odd position either W−1 or −1, as for the broad prime-like template.

Within a block, microcell cross-wedges vanish since the microcell increment vectors are identical; the sum of their within-cell areas is O(LW), from O(W) total variation per cell. Cross-block wedges are the nonzero oriented area of a square of side L/2, magnitude L²/2. Macroloops close at the same endpoint; their cross-wedges vanish. Reflection of the other half reverses both traversal and the o-axis, doubling, not canceling, the signed area. Hence if M₀≈L and W≈log L (one can pick L a multiple of 4W), global interval length H≈L², each of both cumulative coordinates is O(√H), true-like positive events have logarithmic height and sparse frequency, and the mixed term has magnitude ≫H^(3/2). This is not a counterexample with Λ: it proves shared endpoints, background, parity-determined colors, logarithmic jump sizes and RH-sized prefix bounds by themselves cannot bound the alternating height energy. Any successful bound must use arithmetic information about the genuine color-labelled prime events at these heights.

