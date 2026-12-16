# Centered Goldbach triangle — signed smooth-band reductions

Paper derivations, not Lean. No assertion of a proof of the original problem. Throughout e(u)=exp(2πiu), N large integer, φ real smooth on [0,∞), identically one on [0,1], compactly supported in [0,3/2), θ=k/(4N). Let X_k=Σ_{n≥1}(Λ(n)−1)φ(n/N)e(θn). Write K<k≤2K, 1≤K≤N/log N, H=N/K; let W be a fixed real C_c^∞((1,2)) weight. Constants can depend on W, φ and any fixed exponents. The kernel reductions below concern

    ∑_k W(k/K) Im(i^(−k) X_k²)/k.

## A. The precise small μ-divisor cut

Assume RH, so M(v)=Σ_{d≤v} μ(d)≪ε v^(1/2+ε). Write D=N/(2K) as a real cutoff. Define

    R_d = Σ_{m≥1} log m φ(dm/N)e(θdm) − J_d,
    J_d = ∫₀^∞ log u φ(du/N)e(θdu)du.

For 1≤d≤D, |R_d|+|d∂_d R_d|≪1 uniformly. Indeed θd≤1/4, L=N/d≥2. Insert a smooth χ vanishing on u≤1/2 and equal to 1 on u≥1; the omitted integrals and their logarithmic d-derivatives are bounded since ∫₀¹ |log u| du=1. Poisson summation leaves nonzero integer modes j with phase (θd−j)u. For the original amplitudes χ log u φ(u/L) and differentiated amplitudes χ log u [(u/L)φ′(u/L)+2πiθd u φ(u/L)] the third derivatives in u have bounded L¹ norms, by integrating O(u^(-2)) on [1,L], and O((1+log L)/L²) on [L,3L/2]. Three integrations by parts give an absolutely summable O(|j|^(−3)) majorant. Thus for any real B≤D, B≥1,

    Σ_{d≤B} μ(d)R_d ≪ε B^(1/2+ε).                                  (A1)

Substituting x=du in J_d shows J_d=(J_log−log d · J_0)/d, where J_0=∫₀^∞ φ(x/N)e(θx)dx and J_log has the extra factor log x. RH partial summation at s=1 gives Σ μ(d)/d=0 and Σ μ(d)log d/d=−1. Consequently Σ μ(d)J_d=J_0. Also Σ_{d>B}μ(d)/d≪ε B^(−1/2+ε) and the logarithmic variant costs an additional log(2B). One integration by parts (split J_log at H) gives J_0≪H and J_log≪H log(2N). The elementary constant lattice discrepancy J_0−Σ_{n≥1}φ(n/N)e(θn) is O(1) by the same nonaliasing argument with χ, omitting log u. Therefore

    X_k= Σ_{d>D} μ(d) Σ_{2≤m<3K} log m φ(dm/N)e(θdm) + Oε(D^(1/2+ε) log(2N)).       (A2)

The inner cutoff is strict: dm<3N/2 and d>N/(2K) imply m<3K. If K≥N^δ for any fixed 0<δ<1, ε=δ/4 gives (1−δ)(1/2+δ/4)≤1/2−δ/4, including equality K=N^δ at the range endpoint. Thus errors in the signed quadratic band are negligible *using the standard block bound* Σ_{k∼K}|X_k|²≪KN log² N (or a polylogarithmic relaxation); Cauchy gives Oδ(N^(1−δ/4)log² N) per block. For K<N^δ one can remove only the R_d terms for d≤min(D,N^(1−δ)) by (A1), retaining the continuous correction; do not claim an unconditional pure rectangle for these lower K.

## B. Signed localization, independent of the particular factorization

Write n=dm and n′=d′m′. The same argument applies to any real coefficients with |c(n)|, |c′(n)|≪ε N^ε supported on 1≤n<3N/2. The product after the quarter-turn has kernel

    B_K(r)=Σ_k W(k/K) sin(2πkr/(4N))/k,   r=n+n′−N.

This replacement uses the imaginary part and real W, not the modulus of the complex generating function. It is odd and B_K(0)=0. Since −N<r<2N, Poisson summation (or iterated finite differences) gives B_K(r)≪_A(1+|r|/H)^(−A); also |B_K(r)|≪|r|/H. There is no periodic wrap-around in this interval.

For K≥N^δ put U=K N^(−δ/3), G=H N^(δ/3). Each of the following ranges separately costs Oδ(N^(1−δ/4)) in the weighted sum even if its nonzero kernel terms are bounded in modulus:
* n≤U or n′≤U or |n−n′|≤U. There are O(1+U) pairs per r, and Σ_r |B_K(r)|≪H.
* gcd(n,n′)≥G. For fixed r, g divides N+r; for each g≥G at most (N+r)/g positive pairs have both entries divisible by g. Apply τ(N+r)≪ε N^ε and choose ε<δ/40. This also covers gcd(d,d′), gcd(m,m′), or a shared cross factor exceeding G.
* |r|>H N^η for any fixed η>0 by arbitrary smooth decay (take A large relative to η). The exact diagonal r=0 vanishes term by term.
These bounds also hold for signed Vaughan pieces whose absolute multiplicity at each n is bounded by a fixed divisor power times logarithms.

## C. Fixed m: what Mellin L² does and does not supply

This section concerns the uncombined μ*log cut, not a claim about a surviving Vaughan piece. For fixed m≥2 the missing d≤D in (A2) can be added to that m-slice at O_{m,ε}(D^(1/2+ε)) by partial summation (variation O_m(1)). Write Y_m(k)=Σ_d μ(d)φ(dm/N)e(kdm/(4N)). Set σ=1/2+1/log N. For K≥N^δ, RH contour shifting in the Mellin inversion of φ(x)e(kx/4) gives, for a common good height T∈[10K,10K+1] (increasing the factor 10 if necessary),

    Y_m(k) = (N/m)^σ ∫₀^{3/2} φ(x)x^(σ−1) e(kx/4)
            · (1/(2π)) ∫_{−T}^T (Nx/m)^{it}/ζ(σ+it) dt dx + O_A(N^(−A)).

Here one starts on Re s=2; the Mellin transform decays to arbitrary order for |t|≥10K by integration by parts in log x using the full phase t log x + 2πkx/4. Its logarithmic derivative has magnitude ≫|t|; all higher phase derivatives are O(K) and amplitude derivatives integrable uniformly for σ∈[1/2,2]. At a good height the reciprocal is polynomially bounded along the horizontal segments: the standard local partial fraction formula for ζ′/ζ integrated horizontally bounds log⁺|1/ζ| by O(log T) plus a constant times the sum of log⁺(1/|t−γ|) over nearby zeros. Averaging this last sum on a unit interval costs O(log T) by the local zero count, giving a common height by conjugation. RH excludes poles of 1/ζ in the shifted strip.

Fourier series Parseval on [0,4] followed by ordinary Plancherel in log x yields

    Σ_{k∼K}|Y_m(k)|² ≪ (N/m) ∫_{−T}^T |1/ζ(σ+it)|²dt + O_A(N^(−A)),

as x^(2σ−1)≪1. A reciprocal second moment ≪K log N would suffice for the *fixed m,m′ self-pair* per-block O(N log N), not automatically for its cross term with the complete X. No such sharp moment has been established here. Working at a fixed σ=1/2+ε instead gives only a power-loss N^(1+2ε) with the usual interior reciprocal bounds, not the needed logarithm. A uniform claim ∫_{−T}^T |1/ζ(1/2+1/log N+it)|²dt≪T log N even for **fixed** T and all N would force simple zeros: a zero of multiplicity r gives a local contribution of order (log N)^(2r−1). This fixed-T argument does not prove any obstruction to a bound restricted to T≥N^δ.

For equal m=m′=2 the kernel after grouping by l=d+d′ is B_K(2l−N) times the smoothed additive correlation

    Σ_d μ(d)μ(l−d) φ(2d/N)φ(2(l−d)/N).

For H≫log²N it is an odd, weighted average of many shifts, not one conjecture asserting cancellation at every shift. For the isolated pair a sufficient budget is O(N log N) for this signed sum over l per dyadic block. A bound in absolute value before averaging would require average size O(N log N/H) in the principal window, not supplied by the RH Mertens bound. This is an additive correlation of a reflected sequence, not a classical lower-bound sieve obstruction. No assertion that the full frozen conjecture logically implies any individual m-slice estimate is justified.

## D. Exact test showing insufficiency of generic partial sums and block L²

Take 4|N, w real nonnegative even C_c^∞(−1/8,1/8) with positive integral. For integer x=d−N/4 define

    a_d=w(x/N) Σ_{j: N^(1/4)≤k_j=4^j≤N^(1/2)}
             √(k_j/N) log N cos(π k_j x/N−π/4).

For large N these are real, |a_d|≤1, supported on N/8<d<3N/8, where φ(2d/N)=1 and d>D for the indicated scales. Summation by parts of each geometric progression gives every partial sum O(Σ_j √(N/k_j) log N)=O(N^(3/8)log N), in particular a uniform O(√t) bound up to t. Define Y_k=Σ_d a_d e(k·2d/(4N)), L(v)=Σ_{x∈ℤ}w(x/N)e(vx/(2N)). Then L is real even, L(0)≍N and |L(v)|≪_A N(1+|v|)^(−A) for |v|≤N by Poisson summation. With α_j=√(k_j/N) log N,

    A_k=Σ_j α_j L(k−k_j),   B_k=Σ_j α_j L(k+k_j),
    Im(i^(−k)Y_k²)=(A_k²−B_k²)/4.

Indeed the Fourier shift by d=N/4 yields e(k/8), and squaring cancels i^(−k) exactly. For positive k≤N/log N, B_k decays faster than any power of N by k_j≥N^(1/4). For K<k≤2K only O(1) centers in [K/2,4K] contribute significantly, with ∑|L(k−k_j)|²≪N²; all other centers are polynomially separated in N or k_j and negligible. Thus ∑_{k∼K}|Y_k|²≪KN log²N. Yet at each k=k_j, A_k=α_j L(0)+O_A(N^(−A)), and hence

    ∑_{√log N<k<N/log N} Im(i^(−k)Y_k²)/k ≫ N log³ N.

The example is not Möbius, not multiplicative, and not a counterexample to the problem. It establishes that the ordinary Mertens-style partial-sum bound, bounded coefficients, dyadic mean square control at the log² level, and the signed phase alone are insufficient. A genuine arithmetic input or cancellation between factors is required.


## E. Presieving on the actual Vaughan residual

Now work in the sharper smooth setup supplied by the Vaughan reduction. Write L=log N. Suppose exp(L^(2/3))≤K≤N/L², K≤k<2K, and F(x)=φ(x)χ(x L²), where χ=0 on [0,1], χ=1 on [2,∞), and the smooth cutoffs are Gevrey of order 2. This section concerns the already localized X^F_k=∑_{n≥1}(Λ(n)−1)F(n/N)e(θn); the cost of replacing φ by F is separate. Fix 0<η<1. Choose y=cη log H for sufficiently small absolute c, so P=∏_{p≤y}p≤H^η by Chebyshev. Take U=V=⌊H^((1−η)/2)/2⌋; for large N these are ≥1 and U V P≤H/4. Then

    X^F_k =
      Σ_{d>U, l>V, r≥1, (dlr,P)=1} μ(d)Λ(l) F(dlr/N)e(θdlr)
      + O_F(π(y) log(2N)) + O_{F,A}(N^(−A)).

Proof: prime powers p^v with p≤y contribute in absolute value at most ||F||∞ ∑_{p≤y}⌊log(2N)/log p⌋ log p. The constant piece is negligible by the Poisson argument below, with or without presieving. Multiply Vaughan's exact identity
  Λ=Λ_{≤V}+ μ_{≤U}*log − μ_{≤U}*Λ_{≤V}*1 + μ_{>U}*Λ_{>V}*1
by the indicator (n,P)=1. The first term vanishes on the support n>N/L². For the two Type-I pieces expand the indicator by inclusion-exclusion over q|P. Inner progressions then have step s=[d,q] or [dl,q] ≤ UVP, and weight F(n/N) with or without log(n/d). The presieved constant similarly has s=q. Since θs≤1/8, all nonzero Poisson modes satisfy |N(θ−j/s)| ≥ (7/8)N|j|/s ≥ (7/2)K|j|; mode zero has frequency Nθ≥K/4. Applied to the scaled amplitude its jth derivative is bounded by O(L)(C L²)^j(j!)² uniformly, using x≥1/L² on support and d≤N. Taking ⌈L⌉ integrations by parts gives arbitrary power saving, including after summation over modes and the polynomial number of divisors and indices. The P factor does not affect the large mode-zero lower bound. This proves the formula.

The displayed elementary error is O(L²); hence in a quadratic band with mean square O(KN L^B) it costs only O(√N L^(B/2+2)+L^4), even after summing O(L) dyadic bands negligible relative to N L². If one needs a fixed choice, take η=1/3. The remaining terms have d,l,r individually devoid of primes p≤y. Their raw absolute multiplicity per n is ≤τ(n) log n, and the elementary deletions from §B apply. The m=2 obstruction from §D is not literally a surviving slice here: l r>V. Presieving does not imply sign cancellation or independence. Outside the deleted regions one still needs an improvement for the odd matched sum of μ(d)Λ(l)μ(d′)Λ(l′), with dlr+d′l′r′ within O(H) (or a smoothly decaying multiple) of N. This step establishes no net logarithmic saving for that sum.

