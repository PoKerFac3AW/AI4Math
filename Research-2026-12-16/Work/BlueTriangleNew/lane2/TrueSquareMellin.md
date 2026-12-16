# From the true square to one ratio and the remaining zero correlations
Companion to FullSquareMellin.md; paper argument, not Lean.

1. No dyadic loss is needed. Use exactly the hypotheses of
BlueSmoothTarget.triangle_smooth_RH. At each allowed scale take I=(P(k),U]
where U=N−D, and P_I(n)=∑_{q∈I} b_q c_q(n) with the true
b_q=∑_{k≤N/q} μ(kq) log(N/(kq))/(kq).
Use the unaltered i-clipping, common Y average and three M as in §A.
The whole remFreq at this scale, not just its top square, differs by O(Nh log N)
from the common-Y average of
  ∑_{Y<i<M−Y} H_h P_I(i) H_h P_I(M−i).                     (1)
Indeed first restore distant and then localEdge with the original guard as
in §A. At each Y restore q≠r, max(q,r)>Q, qr≤T inside I². This costs
≤2Nh trueWeight(N) by the positive pairwise majorant smallCost(q,r)+smallCost(r,q)
and cost_avg in BlueLowCost (see low_cost; T³≤N²). Then restore exactly q=r>Q
inside I² at cost ≤4Nh trueWeight(N) by packet_energy. Next restore the complete
(P,min(Q,U)]² when nonempty, at cost ≤32Nh trueWeight(N)+12544 exp(6)h Q²
by BlueWideUnion.wide_mid_cost. This used Q²≤N. TrueWeight(N)≤49 exp(6)(1+log N)
by BlueEulerMean; in particular the diagonal needs no RH. These operations
are disjoint and only the initial two touch individual numerators.
For any integer interval I⊆(1,N] the correct version of (B) and (H) uses
  F_I(z)=ζ(z)∑_{q∈I} b_q ∏_{p|q}(p^{1−z}−1).
In particular a uniform (H) for the adaptive single I at each k would suffice
for the RH triangle by Cauchy, (1), the 1/h normalizations and O(log N) scales.
It is not necessary: Cauchy has replaced a reflection by an unsigned variance.
For P=1 and D=0, P_I(n)=Λ(n)−b₁ for 2≤n≤N by §3. Thus restoring the whole
square alone at this endpoint merely recovers the physical Haar problem.
The useful distinction is between a genuine I with nontrivial truncations
and the collapsed integrand in §3, not a new bound for the latter.
For example at D=0 the exact n≤N coefficient series may be replaced by
−ζ'(z)/ζ(z)+log N−ζ(z)∑_{q≤P} b_q∏_{p|q}(p^{1−z}−1),
including the n=1 atom. This representative can have a pole at z=1; its
summatory linear residue does not contribute to a Haar difference.
At D>0 subtract the analogous top polynomial for U<q≤N as well.

2. The epsilon bound in (A) extends to any such interval, not just (N/2,U].
By μ(kq)=μ(k)μ(q) when (k,q)=1, zero otherwise, split off k with weight
μ(k)/k. At fixed k restrict q to I∩[1,N/k] and (q,k)=1, using log((N/k)/q).
Split this interval into O(log N) dyadic pieces V/2<q≤V; V is a power of 2
with V≤2N. Interpolate log((N/k)/(Vx)) at x=q/V on the selected subinterval
and zero elsewhere. Its transform obeys the bounds in §B with V in place of N
and a factor O(1+log N) for the enlarged size. In (C) omit Euler factors at
p|k. For these primes the local R becomes (1−x)/(1−y), where x=p^{-1−s}
and y=p^{-z−s}. Thus the coefficient norm ∑|R[d]|/√d increases by at most
a constant times ∏_{p|k}(1+1/p)/(1−1/√p), since the other local norms were
already absolutely bounded in product. This is ≪η k^η, by bounding each
large prime's factor by p^η. Minkowski, (F), the dyadic count, and the
sum over k with weight 1/k prove (A) after shrinking δ,η. For the coprime
variant apply (G) with two independent cofactors, omitting y and x together
where appropriate. The local first-order cost at the omitted primes is bounded
by a constant times p^{-1/2}; the product loss is ≪η(kℓ)^η. This extension
does not claim that ε is free or that top-square (H) suffices for other squares.

3. Exact pole cancellation with all true coefficients, not separated negative moments.
For n>0, ∑_{q|d} c_q(n) = d·1_{d|n} by full character orthogonality. Hence
  P_[1,N](n)=∑_{d|n,d≤N} μ(d)log(N/d).
Equivalently its Dirichlet series for Re z>1 equals
  (2πi)^{-1} ∫_{(c)} N^s ζ(z)/ζ(z+s) ds/s²,   c>0.        (2)
The double pole comes from log⁺. In the two-cofactor description a prime may
appear in k or q, but not both, and 1−p^{-1−s}+(p^{-1−s}−p^{-z−s})=1−p^{-z−s}.
The residual Euler product is exactly one. This simplification uses the full
divisor set and cannot be applied to (1) without first paying the boundary
rows. For n≤N all divisors are inside and the coefficient identity yields
  P_[1,N](n)=Λ(n)+log N·1_{n=1}.
Indeed ∑_{d|n} μ(d)=1_{n=1} and −∑_{d|n} μ(d) log d=Λ(n).
This is also the residue of the integrand in (2) at s=0, namely
log N−ζ'(z)/ζ(z), taken coefficientwise on n≤N. No shift past all zeros
of ζ(z+s) in the infinite Dirichlet series is being asserted. At clipped
indices i>Y≥2h+1 the n=1 atom is absent; H_h removes the constant −1 too.
Thus for this unrestricted replacement one may use
  F_*(z)=−ζ'(z)/ζ(z)−ζ(z)
in (H) directly, using the coefficients Λ(n)−1 and the same distributional
contour argument as in §B, with a detour around the removable singularity
at 1. RH gives logarithmic growth on fixed right sub-strips by the classical
partial-fraction formula. This test bypasses inverse moments altogether.
To justify replacing (1) by the full model at the level of the original
target, use the already proved BlueWideUnion.wide_survivor_cost and the
triangle_smooth_RH comparison, or simply use the original physical clipped
Haar decomposition directly. Do not infer an unproved per-scale power bound
on the difference of (1) and the unrestricted model from the cofactor identity.

4. What the absolute-value test is missing. On RH the logarithmic derivative
on σ=1/2+1/log N is a sum of simple kernels (σ−1/2+i(t−γ))^{-1} over
|t−γ|≤1 with multiplicities and an O(log(2+|t|)) smooth remainder for |t|≥2.
The uncentered square of the simple kernels has large mean because their
real parts have positive local density. The O(log) remainder cannot just be
squared separately. Even retaining it, a close cluster contributes many
pairs; RH places the real parts of zeros but does not give the necessary
second-moment bound at spacing 1/log N. Test (H) for F_* is the stronger
unsigned variance route, not a demonstration that such a bound is necessary
for the original signed problem. The benefit of (2) is to distinguish the
inverse-moment difficulty of isolated top shells from the log-derivative
difficulty of the completed true coefficients.

