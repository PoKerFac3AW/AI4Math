# Canonical divisor-orbit cube algebra on live cofactor bucket masks

Paper identities, no approximations and no Lean check. The direct live insertion is f=Λ−1=(A−δ₁)*1 with A(n)=−μ(n)log n. Keep the δ₁ terms separate. All manipulations below act before summing over r+s<=X; they leave the true products r,s unchanged, so handle cumulative additive cutoffs rather than just boundary jumps.

## Primitive move and canonical nonoverlapping selection

Fix actual products r,s. On one axis f(r)=Σ_(nd=r)(A(n)−δ_(n=1)). For the A-part n is squarefree. A prime label p|r is either present once in n or absent there; moving it between n and d gives a binary involution, preserving r even if r contains p^k. Involutions commute for different primes and across axes, including coinciding primes with different axis labels. Sort all available colored labels by (prime,axis), choose the first three or all if fewer, independently of which labels occur in the physical squarefree divisors. Fix all outside-label states. This partitions all pairs of squarefree physical divisors of (r,s) into disjoint cubes. On each axis let n be its fixed physical part, let P be the product of its selected primes, and write r=n w P. The cofactor positions are w t and the physical positions n P/t for t|P; gcd(n,P)=1 even when gcd(w,P)>1. The same holds on the other axis.

The A-weight on each axis is a parity character times an affine function of the binary choices, because log is additive. Any two selected labels on one axis therefore give a four-point complete square of exact A-mass zero. A full three-label joint cube has a repeated axis and collapses. With just one label on each axis, the full mass instead is μ(n)μ(m) log p log q, obtained by summing one prime flip per axis. These are local orbit rules, not a claim that a cut can arbitrarily be completed.

## Two genuinely local cut identities

For a selected pair p<q on one axis, set P=pq and retain cofactors d<=Z. For z=Z/w in [1,p), [p,q), [q,pq), or [pq,∞), the four orbit sums are respectively
−μ(n)log(npq), −μ(n)log p, μ(n)log n, 0.
For z<1 the sum is zero. The middle, signed window is independent of log n in its amplitude and nontrivial on an actual local cut. This exact list follows by checking d/w=1,p,q,pq in ascending order. Because r is unchanged, an arbitrary weight or cutoff depending on final products r,s commutes with the identity.

For any nonempty selected P with an even number of primes, use the reciprocal involution d ↦ P w²/d on the same orbit. Let B(d)=μ(r/d), A(d)=−B(d)log(r/d), C=2log n+log P. Then B is invariant under reciprocity, A+A_ref=−CB, and Atilde=A+(C/2)B is odd. Both A and B have full orbit sum zero. Define F_U^≤(Z)=Σ_(d<=Z) U(d) on this orbit and F_U^<(Z) in the same way for strict cut. Then at the reciprocal cut Z*=P w²/Z,
F_B^≤(Z)=−F_B^<(Z*),
F_Atilde^≤(Z)=F_Atilde^<(Z*),
F_A^≤(Z)−F_A^<(Z*)=C F_B^<(Z*).
The strict mate is necessary to cover the boundary exactly. This eliminates the varying-log odd component in a paired cumulative cut. It also tensors with any complementary coordinate mask and physical cumulative cutoff that respects the same involution. It does not assert that a general moving cut already comes with its reflected mate.

## Exact composition with inverse floor buckets

Let Q_pF(B)=F(floor(B/p)) on nonnegative integer bucket states, and Δ_p=I−Q_p. More generally Q_tQ_j=Q_(tj) because floors compose for positive integer denominators. Given d=w t, the actual inverse bucket satisfies floor(X/d)=floor(B/t) exactly for B=floor(X/w). On one selected P-axis the exact A-weighted sum on bucket masks is the operator
Σ_(t|P) A(nP/t) Q_t
= −(−1)^ω(P) μ(n) [ log(nP) ∏_(p|P)Δ_p + Σ_(p|P) (log p) Q_p ∏_(q|P,q≠p)Δ_q ].
Indeed expand the subset product. The parity character yields ∏Δ; its signed log t sum equals −Σ_p log p Q_p ∏_(q≠p)Δ_q. The two-axis tensor works for any joint mask F(B₁,B₂), even if it is not a product. When either axis enters a region where a complete two-label square sees a single mask value, its A-mass vanishes through the operator formula. Otherwise the only remaining terms are literal bucket differences, not errors from a transferred floor.

The Möbius inverse I=Σ_(j>=1) μ(j)Q_j on states F(0)=0 commutes with these differences, including when applied independently to either axis; for any fixed bucket, this sum is finite. Thus using a fixed physical-cube labeling, inverse then cube sum and cube sum then inverse agree exactly on joint bucket masks. This statement is about the bucket operation at fixed products; applying inversion to a separate mask that changes the physical products must first be represented in its own coordinates.

For a concrete local threshold F_C(B)=1_(B>=C), integer C>=1, Δ_pF_C=1_(C<=B<pC), and for p<q,
Δ_pΔ_qF_C=1_(C<=B<pC)−1_(qC<=B<pqC).
These are two explicit disjoint moving windows. I F_C(B)=M(floor(B/C)) with M the Mertens prefix, so commuting I expresses the surviving two-window contribution as the exact four corresponding signed Mertens prefixes. No size bound on those prefixes or a global matching of physical cuts is asserted.

