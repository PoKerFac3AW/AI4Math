# Central product-wall separation and sublinear equivalence to the sharp Goldbach triangle

Paper proof under ordinary RH; no Lean claim. Let f(n)=Λ(n)−1,
S(N)=Σ_(a+b<=N) f(a)f(b),
and C(N,K)=Σ_(a+b<=N, ab>K) f(a)f(b).
For any fixed 0<δ<1 and K=N^(2−δ), we prove
S(N)−C(N,K)=O_(δ,ε)(N^(1−δ/2+ε)).
In particular the actual cut K=N^(5/3) has error O_ε(N^(5/6+ε)). This proves smallness of the signed two-wall edit, not the requested O(N log²N) for the surviving central additive sum. The latter is equivalent to the full sharp triangle target.

## Exact wall geometry and integer convention

For sufficiently large N, K<N²/4. Let ρ=(N−sqrt(N²−4K))/2 and R=N−ρ. Then ρ∈[K/N,2K/N], and write I=(ρ,R)∩Z. If a+b<=N and ab>K, then a(N−a)>K and b(N−b)>K, so both are in I. Conversely for a∈I the root inequality a(N−a)>K gives a+K/a<N. Therefore for a,b∈I every ab<=K point automatically lies strictly below the additive wall. Exactly,
C(N,K)=S_clip(N;ρ)−H_I(K),
S_clip=Σ_(a,b>ρ,a+b<=N) f(a)f(b),
H_I(K)=Σ_(a,b∈I,ab<=K) f(a)f(b).
Inside S_clip, both a,b<R automatically, so there is no implicit loss at R. The lower clipped integer endpoint is y=floor(ρ), meaning a,b>=y+1; if ρ or R happens to be integral, their strict exclusion is required by ab>K, and all equalities above preserve it. For the discrete product cutoff ab<=K use the half-integer K*=floor(K)+1/2; no integer product changes membership.

## Signed pure product wall

Under RH, H(s)=−ζ'(s)/ζ(s)−ζ(s)=Σ f(n)n^(−s) in Re s>1, and extends holomorphically to Re s>1/2: the two residues at 1 cancel exactly and there are no zeros to the right of 1/2. For any fixed η>0, fixed bounded vertical strip σ>=1/2+η, and γ>0, H(σ+it)≪_(η,γ)(2+|t|)^γ. Here RH implies Lindelöf for ζ; the local partial-fraction expansion for ζ'/ζ and O(log(2+|t|)) zeros with ordinate within one give a fixed-distance logarithmic bound away from the removable combined pole. See Titchmarsh, Consequences of RH (https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf).

For fixed C and |t|<=N^C, shifted Perron gives uniformly on 1<=x<=N:
Σ_(n<=x) f(n)n^(−it) ≪_(η,γ,C) x^(1/2+η) N^γ.
Details: use x*=floor(x)+1/2, c=1+1/log(2N), truncation U=N^(C+10), and shift the line of H(s+it)(x*)^s/s to 1/2+η. There is no pole crossed. Near n=x*, the usual truncation error is bounded by O(x log²(2N)/U) using |f(n)|<=1+log n and |log(x*/n)|≫|x*−n|/x*; the far terms give the same bound via absolute convergence at c. Horizontal contributions are negligible since |s|~U and vertical integral is bounded by (x*)^(1/2+η) N^γ after choosing the growth exponent small in terms of C and absorbing logs. For partial summation take σ=1/2+2η; then F_I(σ+it)=Σ_(n∈I) f(n)n^(−σ−it)≪N^γ, via the preceding prefix estimate on endpoints and the integral with exponent 1/2+η−σ−1<−1.

Apply finite-series Perron on that same σ for F_I(s)^2 at K*, with height T=N^8 and C=8. Its coefficients are bounded in absolute value by d(n)(1+log N)^2 and supported on n<=N². For n near K*, |log(K*/n)|≫|n−K*|/K* and |n−K*|>=1/2, so summing the standard truncation error gives O(K*^(1+o(1))/T). Far poles are absent, and the remaining error is O(K*^σ N^(2+o(1))/T) by the number of pairs. The integral is O(K*^(1/2+2η)N^(2γ)log(2N)). Choosing η,γ sufficiently small yields H_I(K)≪_ε √K N^ε, with sharp endpoints and arbitrary interval I⊂[1,N].

## Two small additive corners and their overlap

For integer x>=2 let P_x(α)=Σ_(n<=x) f(n)e(nα). Under RH, for 0<ξ<=1/2,
∫_(−ξ)^ξ |P_x(α)|² dα ≪ x ξ log⁴(2x).
If ξ<=1/(2x), pointwise RH prefix F(t)=Σ_(n<=t)f(n)≪√t log²(2t), followed by Abel summation, gives |P_x(α)|≪√x log²(2x) on the arc. Otherwise h=1/(2ξ) lies in [1,x]. Gallagher's inequality bounds the left side by h^(-2)∫ |Σ_(u<n<=u+h,n<=x,n>=1) f(n)|² du. For intervals wholly inside [0,x], use the RH Selberg bound J(x,h)≪ h x log²(2x/h), with an O(1) discrepancy from using floor counts as the −1 centering. At either edge (u<0<u+h or u<x<u+h), the integration region has length at most h; the truncated interval is a difference of at most two RH prefixes within [0,x], giving O(h x log⁴(2x)) for both edges together. Values outside the support vanish. This proves the estimate uniformly, including h≈x. References: Goldston–Yang, https://arxiv.org/pdf/1601.06902, Gallagher (4.3), Selberg estimate (6.4). The coarser log⁴ is intentional: no averaging of the actual short-cut endpoint is needed.

Let D_N(α)=Σ_(1<=k<=N)e(−kα), with |D_N|≪min(N,||α||^(-1)). The one-edge mixed term
B(y,N)=Σ_(a<=y,a+b<=N) f(a)f(b)
equals ∫ P_y(α)P_N(α)D_N(α)dα over one period. On the core ξ=1/N and each dyadic annulus between 1/N and 1/2, Cauchy and the uniform local L² bound give O(√(yN)log⁴(2N)) after multiplying by the corresponding Dirichlet kernel bound. Summing O(log(2N)) annuli gives |B(y,N)|≪√(yN)log⁵(2N). By exact symmetry the other edge has the same B. Since y≈K/N=o(N), 2y<N eventually and the overlap is the full small-by-small square, exactly (Σ_(n<=y)f(n))²≪y log⁴(2y). Thus S−S_clip=2B(y,N)−F(y)^2. Cases y<2 at finite N can be incorporated into the constants.

Now √(yN)≪√K and y≤√K, so the exact geometric identity and both estimates yield the claimed equivalence. Known ordinary-RH O(Nlog³N) for the full sharp centered sum (Goldston–Yang, Theorem 1 and (7.2)) then carries over to the central region, but not the sought O(Nlog²N). No smoothing, extrapolation, synthetic model, or numerical verification substitutes for either of these exact-cut results.

