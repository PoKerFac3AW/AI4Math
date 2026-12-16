# All-denominator rational separation of the middle band

Analytic continuation of TypeII.md; not an additional hypothesis or a Lean submission. Work with the endpoint-trimmed signal YF(k) defined there, M=4N, L=log N, and K₀<k<K₁. Here ϕ(q) means Euler's totient, not the smooth cutoff.

## Exact grouping

Since Λ=μ*log, the indicator of d|n may be Fourier-expanded over residues modulo d. Reduce each frequency to a/q and put d=qb. Non-squarefree q drops out, and μ(qb)=μ(q)μ(b) when (q,b)=1. Write
S_j(t)=Σ_{n≥1} F(n/N)(log(n/N))^j e(nt), j=0,1;
B=3N/(2q), M_q=Σ_{b≤B,(b,q)=1} μ(b)/b,
D_q=Σ_{b≤B,(b,q)=1} μ(b)log(N/(qb))/b.
Then exactly
YF(k)=−S_0(k/M)+Σ_{q≤3N/2} Σ_{0≤a<q,(a,q)=1} P_{a/q}(k),
P_{a/q}(k)=μ(q)/q·[D_q S_0(k/M−a/q)+M_q S_1(k/M−a/q)].

Uniform bounds do not require Mertens conjectures. For real X≥1 the identities
Σ_{b≤X}μ(b)⌊X/b⌋=1 and Σ_{b≤X} μ(b)H_{⌊X/b⌋}/b=1
give |Σ μ(b)/b|≤2 and |Σ μ(b)log(X/b)/b|≪1. Indeed H_{⌊X/b⌋}=log(X/b)+γ+O(b/X) uniformly even for the last term. To restrict b coprime to q, convolve μ with the indicator of integers supported on the primes of q, and bound the extra reciprocal sum by ∏_{p|q}(1−1/p)⁻¹=q/ϕ(q). Apply this at X=B and use log(N/(qb))=log(B/b)−log(3/2). Hence |M_q|+|D_q|≪q/ϕ(q), with no extra log.

## Complete same-frequency bound

The Gevrey argument in TypeII.md with r=⌈L⌉ gives O_A(N^(−A)) for S_j(t) if M‖t‖≥L⁵, since Cr²/(δL⁵)≪1/L. This handles the centering and q=1 terms in the middle band. There are O(N²) packets, so truncating each of them to |k−Ma/q|≤L⁵ has negligible total cost. The ordinary rather than circular distance applies since k≫L⁵ and k=o(M). There k≍Na/q. Parseval with the same period M gives
Σ_{k mod M}|S_j(k/M−a/q)|²=M Σ_{n≤3N/2}|F(n/N)(log(n/N))^j|²≪N²,
using integrability of log² near zero (or a dyadic sum). Thus
Σ_{a/q} Σ_{K₀<k<K₁}|P_{a/q}(k)|²/k ≪ N Σ_{q≤3N/2} q log(2q)/ϕ(q)² ≪ N L².
The last inequality follows by expanding (q/ϕ(q))² over squarefree divisors with multiplicative increments (1−1/p)⁻²−1=O(1/p), then summing the convergent reciprocal-divisor Euler product. This controls self products for every denominator, not just small q.

## Distinct rational neighbours and scale obstruction

Off-diagonal packet overlap requires 0<|Δ|=|a q′−a′q|≤qq′ L⁵/(2N). Write q=gu, q′=gv, (u,v)=1, Δ=gh. Then a=a₀+ju with a₀≡h v⁻¹ mod u, 0≤a₀<u (a₀=0 if u=1), and a′=(a₀v−h)/u+jv. Run 0≤j<g retaining the original reduced-fraction constraints. The phase i^(−k) equals e(−Na/q)e(−(k−Ma/q)/4). Thus an inverse residue phase is present. The second factor and packet shapes are still weights, not independent free variables.

At q,q′ comparable with N and on a fixed-width core, each k admits O(1) numerators for each q. Crude absolute summation has N²K possible contributions of size about 1/K on a dyadic k-band. Saving a single square root of N still leaves N^(3/2), not N times a power of log. Even idealized separated coefficients face a problem: in https://arxiv.org/html/2611.34917v1 Theorem 4.7 (4.10) the squared bound already contains |ϑ| A². For g=1 and natural determinant length A≈qq′/N, multiplier |ϑ|≈N makes this ≈qq′A, the trivial squared scale after extracting the norm factors. Smaller determinants could be treated separately, not the full range by this argument.

## Exact dual check

For any denominator block Q, summing the reduced frequencies first via the Ramanujan identity gives exactly
Σ_{q∈Q}Σ_{r|q} μ(q)μ(r)/r Σ_{u≥1} F(qu/(rN))[D_q+M_q log(qu/(rN))]e(kqu/(rM)).
This is for the full packets, before negligible truncation. For smooth compact k-band weight w(k/K), put W_K(t)=Σ_{k≥1}w(k/K)e(kt)/k. A pair of these terms receives Im W_K((qu/r+q′v/r′−N)/M). Discrete partial summation gives arbitrary polynomial decay in 1+K‖t‖; here only the centre N can be resonant. For small r,r′ and q,q′≈N the variables u,v are short, but r>1 cannot be dropped. Summing all q, fixing d=q/r, the Möbius cancellation over rb recovers μ(d)log u exactly: write l=rb, use the original unsplit coefficient μ(dbr), and Σ_{r|l}μ(r)=1_{l=1}. More explicitly the coefficient of F(du/N) is Σ_{l≤3N/(2d)} μ(dl) log(u/l)/l Σ_{r|l}μ(r)=μ(d)log u.

For instance u=v=2 gives
(log 2)² Σ_{d,d′} μ(d) μ(d′) F(2d/N) F(2d′/N) Im W_K((2d+2d′−N)/M).
This is a signed additive Möbius correlation with shifts near N/2. The imaginary weight vanishes on the exact diagonal, not throughout the neighbouring window. This component need not be small separately: cancellation with other u,v is possible, and the exact dual identity does not prove an equivalence to any particular conjecture. In particular, a dual reindexing alone does not solve the remaining signed off-diagonal bound.

