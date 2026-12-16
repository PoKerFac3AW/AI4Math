# Exact four-jet transport across product nodes

Paper-level constructive law for genuine prime weights. It yields a signed ordering across pairings and a low-coherence lag identity; it does not bound the original centered Goldbach triangle.

For a squarefree four-prime node T=x1*x2*x3*x4 with x1<x2<x3<x4, write G_T=prod_i log xi, so R4(T)=24 G_T. A complementary pairing divides the four labels into two unordered pairs. If t and T/t are their product nodes, the earlier two-jet weights obey R2(t)R2(T/t)=4G_T=R4(T)/6, identical for all three pairings. Thus a switch transports the same product of bilinear weights across genuinely different product nodes. This uses the numerical true-weight alignment, not separate Λ reconstruction.

## Exact hard-cutoff transport
Let C=(x1+x2+x3+x4)/2, and let w=x2-x1, v=x3-x2, u=x4-x3. Every complementary pairing has two additive sums C-r,C+r, and the three half-separations are
r_wide=(w+2v+u)/2, r_middle=(w+u)/2, r_narrow=|u-w|/2.
They are strictly decreasing. For H(N;C,r)=1_{C-r<=N}+1_{C+r<=N} and r>r', the signed hard difference H(N;C,r)-H(N;C,r') is +1 on [C-r,C-r'), −1 on [C+r',C+r), and zero otherwise. This includes half-integer C, and both cutoff values C±r are then integers. Positive and negative sides each contain precisely r-r' integer cutoff values. Its integer primitive is nonnegative at every cutoff and vanishes outside the range after both bands have passed. Directly, the primitive is (N+1-C+r)_+ + (N+1-C-r)_+ minus its narrower counterpart, so positivity also follows by convexity.

## Entire ordered-interval family
For any four disjoint ordered prime intervals I1<I2<I3<I4 put M_i=sum_{p in I_i}log p and F_ij(N)=sum_{p in I_i,q in I_j}log p log q (N+1-p-q)_+. For every integer N, exactly
M3 M4 F12 + M1 M2 F34 >= M2 M4 F13 + M1 M3 F24 >= M2 M3 F14 + M1 M4 F23.
Multiply the per-quadruple primitive by its positive common mass G_T and sum; all four-label factors not used by a primitive split as the two M factors. No interval density, arithmetic progression approximation, smoothing or limit is used. For hard cutoffs instead of primitives the corresponding ordering holds in regions wholly on one side of every C (use N<C on the lower side and N>=C on the upper side); more generally per-node two-band support records the exact signs. If intervals contain no primes all the relevant terms vanish; no normalization is needed.

## Exact lag sparsity and same-sum locking
Let G(s)=sum_{p!=q,p+q=s}log p log q. Distinct unordered prime pairs at exactly the same sum are disjoint (a shared prime would imply the other prime is equal). Of the complementary pairings of one four-prime product node, only the narrow (14|23) pairing can have equal sums, and this happens precisely when u=w. Consequently
sum_{s<=N}(G(s)^2 - 4 sum_{p<q,p+q=s}(log p log q)^2)
 = (1/3) sum_{T squarefree, omega(T)=4} R4(T) 1_{x1+x4=x2+x3<=N}.
The coefficient is 8G_T on the left for one unordered collision, including both orders of the pair-node multiplication.

For each fixed positive lag h the disjoint-pair part of sum_{s<=N}G(s)G(s+h) has at most one pairing per T: the three possible differences w+2v+u, w+u, |u-w| are all distinct. A pairing contributes R4(T)/6 exactly if its difference equals h and its smaller sum is <=N. The shared-prime part is exactly sum_{p,q,r distinct, r-q=h, p+q<=N}4(log p)^2 log q log r. These equalities permit arbitrary signed finite lag tests by linearity; they retain the hard cutoff and do not identify disjoint and shared-prime terms.

