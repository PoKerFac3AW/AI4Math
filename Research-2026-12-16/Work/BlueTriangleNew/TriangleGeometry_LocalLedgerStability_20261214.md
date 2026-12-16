# Local cofactor ledger stability for the true signed von Mangoldt input

Paper proof; no Lean check. Write γ for Euler's constant and set u(n)=Λ(n)−1+2γ 1_(n=1), F(t)=Σ_(n<=t)u(n). The one-atom correction is not a theorem assumption: it makes Σ_(n>=1)u(n)/n=0. Indeed for s>1 the series is −ζ'(s)/ζ(s)−ζ(s)+2γ, whose limit as s↓1 is zero by the Laurent expansion. Under ordinary RH the series at 1 converges by F(t)=O(√t log²(2t)); summation by parts and dominated convergence justify taking that limit. An elementary summatory divisor bound gives
H(X)=Σ_d F(X/d)=log(⌊X⌋!)−Σ_(d<=X)⌊X/d⌋+2γ⌊X⌋=O(√X).
The cancellation follows by Stirling and the main terms X log X+(2γ−1)X of the divisor sum. More generally any valid power θ for the divisor error (with logarithms absorbed) gives H(X)=O(X^θ) for θ>0. For 0<X<1 set H=F=0.

Let Q be squarefree, ρ_Q=φ(Q)/Q, C_Q(v)=#{d<=v:gcd(d,Q)=1}, r_Q(v)=C_Q(v)−ρ_Q v, and H_Q(X)=Σ_(gcd(d,Q)=1)F(X/d). Define truncated mass T_Q(X,Z)=Σ_(d<=Z,gcd(d,Q)=1)F(X/d). Then put Y=X/Z, and for Y>=1 and Z>0 use the exact identity
T_Q(X,Z)=H_Q(X)+ρ_Q X∫_(Y)^∞ F(t)t^(-2)dt+R_Q(X,Z),
where R_Q(X,Z)=Σ_(n<=Y)u(n)[r_Q(Z)−r_Q(X/n)].

Proof: split H_Q into d<=Z and d>Z. The latter equals Σ_(n<=Y)u(n)[C_Q(X/n)−C_Q(Z)] (terms at equality vanish). Insert C_Q(v)=ρ_Q v+r_Q(v). Abel summation and the zero harmonic mass give Σ_(n<=Y)u(n)/n=F(Y)/Y−∫_Y^∞ F(t)t^(-2)dt. The F(Y) terms cancel since X/Y=Z. This proves the identity including real X,Z and finite endpoint conventions. As |r_Q|<=2^ω(Q) by inclusion-exclusion and Σ_(n<=Y)|u(n)|≪Y (Chebyshev), the exact R_Q satisfies |R_Q|≪2^ω(Q)Y. Also H_Q=∏_(p|Q)(I−D_p)H, where D_p h(X)=h(X/p), so |H_Q(X)|≪X^θ∏_(p|Q)(1+p^(-θ)). All constants are independent of Q. No sign of F is assumed.

## Local composition and stability

For p∤Q, refine the admissible cofactor state by removing d divisible by p. This acts by the exact shared-boundary deletion:
T_(Qp)(X,Z)=T_Q(X,Z)−T_Q(X/p,Z/p).
The ratio Y stays fixed and the continuous reference mass transforms by ρ_(Qp)=ρ_Q(1−1/p). The signed residual obeys R_(Qp)(X,Z)=R_Q(X,Z)−R_Q(X/p,Z/p) on the identical physical boundary Y; this also follows from r_(Qp)(v)=r_Q(v)−r_Q(v/p). Distinct prime deletions commute and can be merged. The operator after composition still sums over selected integer cofactors with nonnegative 0/1 weights; it does not take termwise absolute values of the signed input.

For 0<Z₁<Z₂≤X, subtraction eliminates the shared H_Q completely:
Σ_(Z₁<d<=Z₂,gcd(d,Q)=1) F(X/d)
=ρ_Q X∫_(X/Z₂)^(X/Z₁) F(t)t^(-2)dt + O(2^ω(Q) X/Z₁).
This permits growing Q and a moving band, with an error independent of X except through the physical height X/Z₁. E.g. for Q fixed, X=Y², Z₁=Y/2, Z₂=Y, a signed sample of about Y points on the physical interval [Y,2Y] equals the continuous signed reference within O(Y); the elementary RH pointwise bound alone would allow O(Y^(3/2)log²Y) on each main expression. This is genuine stability of the discretization, not a bound on the reference term itself.

A scope boundary: for arbitrary signed input the band identity is a hyperbola quadrature (it does not by itself characterize true Λ). The additional arithmetic input here is the exact signed harmonic normalization and the explicit factorial-minus-divisor source, which control the single-cutoff ledger even after composing deletions. Neither estimate controls two interacting phase families, nor yields O(N log²N) for the physical triangle. A future nontrivial use needs an independent bound on an overlapping-band continuous reference, or a signed two-coordinate cancellation not implied by the one-coordinate quadrature.

