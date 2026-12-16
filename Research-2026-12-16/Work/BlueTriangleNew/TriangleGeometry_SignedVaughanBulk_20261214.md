# Common-interior signed Vaughan bulk

Paper proof under ordinary RH; not Lean checked. This supplements the mixed-insertion note without changing it. Set a=μ_(<=U)*Λ_(<=V). For n,m∈[M,2M] assume 2M<=min(U,V), so a(n)=(μ*Λ)(n)=−μ(n)log n (differentiate 1/ζ). Take integer-ended cofactor bands I,J such that (X−nd)/m lies in J for every d∈I and every n,m in the physical block; endpoints of J may be included without affecting the cumulative error. For example I⊂[0,X/(2M)] and J=(0,ceil(X/M)] meet the common-interior condition. Use L=length(I)<=X/M.

By the exact complete-orbit identity, with g=gcd(n,m), K_(n,m)=L h_X(g)/m+E_(n,m), where h_X(g)=g(1/2−{X/g}) and |E_(n,m)|≪M. This error includes the two incomplete segments and the bounded correction from floor(L/(m/g)). In particular its summed magnitude is O(M³ log²(2M)). Unlike the generic clipped block, the length L is common and can be taken outside the signed sum.

Define β_X(d)=Σ_(j|d) μ(d/j)h_X(j). Then h_X(g)=Σ_(d|g)β_X(d), and |β_X(d)|≤σ(d)/2, uniformly in the true cutoff X. Thus before absolute values the bulk telescopes to
L Σ_d β_X(d) A_d B_d,
A_d=Σ_(n∈[M,2M],d|n)a(n), B_d=Σ_(m∈[M,2M],d|m)a(m)/m.

Fix α=1/2+ε with 0<ε<1/2. Ordinary RH implies Mertens bound |Σ_(k<=x) μ(k)|≪_ε x^α. The Dirichlet convolution for μ(k)1_(k,d)=1 is μ convolved with the indicator of integers supported on primes dividing d. Hence the analogous sum is ≪_ε x^α C(d), C(d)=∏_(p|d)(1−p^(-α))^−1. If d is not squarefree, A_d=B_d=0; otherwise μ(dk)=μ(d)μ(k)1_(k,d)=1. Partial summation yields |A_d|≪ log(2M)(M/d)^α C(d) and |B_d|≪ M^(-1)log(2M)(M/d)^α C(d).

The nonnegative multiplicative weight W(d)=(σ(d)/d) C(d)^2 has Σ_(d<=x)W(d)≪_ε x. To see this, W=1*v where v(p^j)=W(p^j)−W(p^(j−1))>=0, and Σ v(d)/d converges by Euler product: v(p)=O(p^(-α)) while v(p^j)≪p^(−j) for j>=2. Therefore Σ_(d<=2M) d^(1−2α)W(d)≪_ε M^(2−2α) by partial summation. Combining gives bulk O_ε(L M log²(2M)).

Total signed mixed defect O_ε(X log²(2M)+M³ log²(2M)). In particular M<=exp(sqrt(log X)) gives O_ε(X log X), increasing the previous proven exponent range from cube-root to square-root of log X in this common-interior, fully untruncated case. No bound for changing interior lengths, for truncated μ/Λ coefficients, or for the other Vaughan components follows. This localized untruncated term can cancel with other pieces of the Vaughan expansion, so the estimate is an interface for a block, not an independent lower bound on the importance of that piece.

