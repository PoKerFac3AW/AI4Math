# Triangle phase rigidity: what the invariant must see (2026-12-14)

Status: exact cycle identities and RH-conditional non-identifiability under prime-supported deformations. Pencil-and-paper, not Lean. No bound for genuine centered Lambda and no novelty claim.

## 1. Which reflection identities see arithmetic?

The pullback R_c f(x)=f(c-x) obeys R_c R_d R_e=R_(c-d+e) and R_c R_d is a translation (of argument by d-c). All such identities apply equally to synthetic sequences; there is no further phase constraint just from composing exact reflections.

For true Lambda, pick integer c_1,c_2,c_3 distinct modulo 3 and any interval I where y_i=c_i-x lies in [1,Y] for all x in I. Exactly one y_i is divisible by 3, so prod_i Lambda(y_i)=0 unless that y_i=3^k, k>=1. Thus sum_I prod_i Lambda(y_i)=O(log^3 Y): at most 3 floor(log_3 Y) exceptional inputs, each term <=(log 3) log^2 Y. Writing f=Lambda-1 expands this into an exact signed identity involving the centered cubic, the three pair terms, the three linear terms, the length of I, and the explicitly localized prime-power remainder. This identity is informative about the true support but does not give a pairwise bound without new control of the cubic. Indeed, **even the actual support** is not sufficient, as below.

## 2. Prime-supported phase transplantation under RH

Assume RH and use its standard consequence theta(t)=sum_(p<=t) log p=t+O(sqrt(t) log^2(t+2)). Choose a fixed 0<delta<1/4, and very sparse positive integers X tending to infinity, successive ratio >100. On each scale use two disjoint integer blocks of length X starting at X and 4X. Put M=floor(X^delta), and take m over powers of two not exceeding M. For coordinates 0<=i<X inside the blocks, choose
a_m=log X sqrt(m/X),
d_left(i)=sum_m a_m cos(2*pi*m*i/X), d_right(i)=−sum_m a_m sin(2*pi*m*i/X).
Off all blocks d=0. Let alpha=log X sqrt(M/X). The supremum norm of d on either block is O(alpha); its variation is O(alpha M) by termwise variation and geometric summation. Both block sums vanish exactly.

Use theta_weight(n)=log n for primes and zero otherwise. On each block B set
mu_B = [sum_B theta_weight(n) d(n)]/[sum_B theta_weight(n)],
D(n)=theta_weight(n) [d(n)−mu_B] (and D=0 off blocks).
Every D-block has zero sum. By partial summation using theta(t)−t and the variation bound, the discrepancy between D and d in a prefix of a block is O(E) where E=M^(3/2) log^3 X; the mean correction is O(E/X) since sum_B theta_weight~X. In fact |D(n)|=O(alpha log X), and |D(n)|/Lambda(n)=O(alpha) on the prime support of D. Set lambda_±=Lambda±D. Taking the first scale sufficiently large, both are nonnegative, have exactly the same support as Lambda, equal Lambda on higher prime powers, and have weights (1+o(1))Lambda on primes. Thus they share *all* zero-pattern congruence and translation/reflection exclusion constraints. In the three-center product above, the right-hand remainder remains supported on the same exceptions and still O(log^3 Y), though its values may change at the other two factors.

Both lambda_± obey the same order of RH prefix envelope as Lambda. In fact the perturbation itself obeys, for all x>=0 and H>=1,
|sum_(x<n<=x+H) D(n)| = O(sqrt(H) log(x+H+2)).
To see this, an interval meets at most two partial blocks (all complete ones sum to zero); for each partial block sum d by geometric series to get O(sqrt(H) log X). The D-d sum for a partial block is O(min(E,H alpha log X)), bounded by O(sqrt(H)*sqrt(E alpha log X)); the latter square root is O(X^(delta-1/4) log^(5/2) X)=o(1). An intersected scale has X<=x+H, so summing the at most two partial estimates is legitimate. This statement concerns the perturbation, not a new short-interval pointwise RH estimate for Lambda.

Let Q_N(F,G)=sum_(a+b<=N) F(a)G(b). At N=6X-1, earlier block pairings are full and vanish by zero block sums, no later blocks are present, and same-scale left-left is full, right-right absent. For Q_N(d,d) the calculation in the quadrature fixture gives exactly (X/2) sum_m a_m^2 cot(pi*m/X), which is bounded below by c_delta X log^3 X. For the error of replacing d by D, write
Q_N(D,D)−Q_N(d,d) = Q_N(D,D−d)+Q_N(d,D−d).
The inner sums of D−d are bounded by O(E) on this scale, so the error is O(X alpha log X E)=O(sqrt(X) M^2 log^5 X)=o(X), using delta<1/4. Thus Q_N(D,D)>=c'_delta X log^3 X along infinitely many N.

Consequently
Q_N(lambda_+−1,lambda_+−1) + Q_N(lambda_−−1,lambda_−−1) − 2 Q_N(Lambda−1,Lambda−1) = 2 Q_N(D,D).
The three weights share actual prime/prime-power support, RH prefix envelope, the same arithmetic exclusion loci, and even asymptotically the same individual prime weights in relative error. Yet they cannot all obey o(N log^3 N). This is a rigorous identifiability test: to prove such a consequence from a list of hypotheses, the list must distinguish at least one of these weights. It does not establish which sequences have the asymptotic or refute the conjecture for Lambda.

## 3. A value-sensitive odd-cycle invariant, and why it is not yet enough

For w(1)=0 that vanishes at products of two distinct primes, put
Delta_w(p,q)=sum_(d|pq)w(d)-log(pq).
Writing r(p)=w(p)-log p, one has Delta_w(p,q)=r(p)+r(q); hence for three distinct primes,
2 r(p)=Delta_w(p,q)+Delta_w(p,r)−Delta_w(q,r).
These defects are exactly zero for Lambda by its divisor identity. Unlike abstract reflection identities or support constraints, they distinguish the transplanted calibration waves: any nonzero r(p) must leave a defect on at least one edge of any triangle that includes p. On a connected edge graph of primes the exact nullspace is the alternating mode when the graph is bipartite, and trivial when it has an odd cycle, just by propagating r(q)=-r(p) along each zero edge. The quantitative triangle inequality follows by squaring and using (a+b+c)^2<=3(a^2+b^2+c^2), then averaging sampled triangles.

This is a structural test, not a proof of cancellation. Taking log(pq) as the raw comparison exactly recovers the already known weight log p; it says nothing about whether the prime locations synchronize in the triangle sums. The required next lemma would replace the pointwise comparison by independently controlled, coarse semiprime observables whose odd-cycle defects quantitatively control relative phase at mirror locations while retaining the needed signs. Until that bridge is proved, the value-sensitive invariant only identifies why the support-based approach is inadequate.

## 4. Prime phase lifting lemma: independent assignment of all low modes

The calibration is not isolated. Under ordinary RH, on a length-X integer block B contained within [X,CX] for constant C, let V_M be the trigonometric polynomials with discrete Fourier support |k|<=M<X/2. Use normalized counting inner product and orthogonal projection P_M onto V_M. Let W be multiplication by theta_weight and G=P_M W restricted to V_M. Then
||G−I||_(2->2) <= C' (M+1) X^(-1/2) log^2 X.

Proof. For P,Q in V_M, sum (theta_weight−1)P conjugate(Q) by parts on B, bounding every partial arithmetic sum by O(sqrt(X) log^2 X). The endpoint of P conjugate(Q) is bounded by (2M+1)||P||_2||Q||_2 via Fourier coefficient Cauchy. Its total discrete variation is at most
X [||Delta P||_2 ||Q||_2 + ||P||_2 ||Delta Q||_2]
with the difference taken cyclically (including one extra harmless wraparound step). The Fourier multiplier for Delta on V_M has size at most 2*pi*M/X, giving the claim after division by X.

If the right-hand bound is epsilon<1, G is invertible and every F in V_M has an exact prime-supported lift W G^(-1) F with P_M W G^(-1) F=F. Its relative multiplier on the primes has supremum at most sqrt(2M+1)||F||_2/(1−epsilon). Real F gives a real lift, since G commutes with conjugation. If F has zero constant coefficient, the lift sums to zero. For multiple disjoint blocks one can prescribe all their low modes independently, applying the lemma separately and taking the sum of their lifts. Small real prescriptions preserve positivity and support when added to Lambda, and higher prime powers are unaltered.

Consequently the actual prime support cannot alone impose a nontrivial relation between these normalized signed phase coordinates, even at many distant locations. This theorem is a linear sampling/lifting argument, not a claim of a novel method relative to existing analysis. Its application here specifies a concrete invariance barrier for continuation arguments: an additional genuine arithmetic input must distinguish lifts that exactly match arbitrary small phase data, not merely approximate calibration oscillations.

## 5. Signed three-center cap and exact leakage transfer

Consider a finite interval I and integer centers c_i such that all c_i-x are in [1,Y] for x in I. Let z_i(x)=a_i(x)Lambda(c_i-x) with complex |a_i|<=1. First take three centers distinct modulo 3. Except at O(log Y) explicit prime-power inputs, at least one z_i is zero. Thus pointwise there,
|z_1+z_2+z_3|^2 <=2(|z_1|^2+|z_2|^2+|z_3|^2).
At exceptional x the excess costs at most O(log^2 Y) each, yielding the same inequality after summation with additive O(log^3 Y). Equivalently the sum of three signed real cross-inner products is at most half the sum of squared norms, up to that exception budget. With individually unit-normalized channels of comparable substantial raw size, the average real pairwise coherence is at most 1/2+O(log^3 Y/min_i ||z_i||^2). For centered rather than uncentered channels on a macroscopic block of comparable arguments, replacement of Lambda by Lambda-1 changes normalized inner products by O(1/sqrt(log Y)) if each original channel has norm at least a constant times sqrt(|I| log Y).

More generally let k centers form a complete set modulo a squarefree q (k=q), and put r=phi(q). At every x, after removing the terms with c_i-x equal to a power of a prime dividing q, at most r channels are nonzero. Hence
||sum_i z_i||^2 <= r sum_i ||z_i||^2 + E,
where E can be the sum of the nonnegative excess [|sum_i z_i(x)|^2-r sum_i |z_i(x)|^2]_+ over only the explicit exceptional inputs. For example E=O(k^3 omega(q) log^3 Y) trivially. For equally normalized channels this implies mean signed real pairwise coherence <=(r-1)/(k-1) plus the normalized exceptional contribution. This estimate is for full-frequency raw channels.

For any common linear contraction K on the channel space (including smooth frequency attenuation or orthogonal band projection), put W=(I-K* K)^(1/2), where K* is the adjoint. Pythagoras in the enlarged space gives the precise signed transfer:
||sum_i K z_i||^2 <= r sum_i ||K z_i||^2
+ [r sum_i ||W z_i||^2 - ||sum_i W z_i||^2] + E.
The bracket is a signed leakage-budget term. Keeping the last, negative term is essential if any cancellation of leakage is to occur. This identity gives a verifiable criterion for a signed filtered bound, not a claim that the criterion is met. For a normalized channel family, to improve the trivial coherence on the selected band it suffices to prove that the bracket plus E is less than (k-r) times the aggregate selected energy by a fixed fraction.

**Why combining mod 3 and mod 5 masks does not remove leakage.** Take the centers in the appropriate distinct congruence classes and far enough apart that their reflected length-X intervals are disjoint and within [X,CX], with C fixed and sufficiently large. Apply the phase-lifting lemma of section 4 in each reflected coordinate, with the same small nonzero real selected mode F on I. Reflections preserve the band |m|<=M. Set a_i to the rescaled lifting multipliers on primes and to zero on higher prime powers. This uses true Lambda pointwise with |a_i|<=1 and satisfies every applicable congruence occupancy condition, including mod 3, mod 5, and any further wheel simultaneously. But for K=P_M one gets Kz_i=F for every i, so
||sum_i Kz_i||^2 = k sum_i ||Kz_i||^2.
There are no exceptional prime powers with these multipliers. In particular the bracket is at least (k-r) times the aggregate selected energy in this example; no algebraic combination of the full-frequency occupancy rules can control it more tightly in general. This is a limitation for methods based only on the masks with freely bounded envelopes, not a counterexample for the fixed envelopes of the Goldbach triangle.

**Size of the missing spectral information.** In a bare unmodulated length-X block within [X,CX], the RH prime prefix estimate and partial summation give a normalized Fourier coefficient of Lambda-1 at integer frequency m of size O((1+|m|) log^2 X/sqrt X). In counting norm, the energy captured in |m|<=M is therefore O((M+1)^3 log^4 X), while the raw energy is asymptotic in order to X log X (by the RH prime count on such a block and the bounded effect of prime powers). For M small enough the complement can contain nearly all energy. Merely knowing these marginal size bounds cannot control the signed bracket: its negative term concerns relative phases of the complementary channels. Until an envelope-specific estimate supplies that signed information, the cycle cap must be considered **full-frequency only** and is not a triangle bound.
