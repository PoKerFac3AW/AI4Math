# Exactly what the modulus on Re s = 1 gives for the true chirped packets

Paper transfer under RH, not a bound for the final signed energy. The scale K below is defined by the actual derivative of the carrier; it is not an independent cutoff on the zero heights. This note uses lane5/Zeta23FiniteArc's test idea and the locally checked GoldbachShortInterval.compact_mellin_explicit, plus GaborSignedTransfer (1)–(2). It does not assume simple or separated zeros.

## 1. Exact recovery from the modulus, not the argument

Use angular Fourier transform ŵ(y)=∫w(r)exp(−iry)dr. For any W∈C∞_c((0,∞)), write w for its inverse transform. Then
    2∫_ℝ w(r) log|ζ(1+i(t+r))| dr
      = Σ_{n≥2} Λ(n) W(log n)/(n^{1+it} log n).                           (1)
Indeed first use σ>1: twice the log modulus is the absolutely convergent log Euler expansion and its conjugate. Integration against w kills the conjugate, since W(−log n)=0. Then send σ down to 1. For completeness, under RH the bound |log|ζ(σ+iu)||≪log(2+|u|)+log⁺(1/|u|), uniform for 1≤σ≤2, suffices by dominated convergence. At bounded u use the simple pole and nonvanishing on this strip. For |u|≥4 take the analytic logarithm on the disk radius 5/4 centered at 2+iu, fixed by the Euler series at the center. It is zero-free and pole-free under RH. Its real part is O(log(2+|u|)) from above by ordinary polynomial growth there (the one-term Euler summation formula ζ(s)=s/(s−1)−s∫₁^∞{x}x^{-s−1}dx suffices). Borel–Carathéodory on radius 1 gives the stated bound. The single logarithmic singularity in (1) is integrable.

In particular for K>e⁴, L=log K, and a real even smooth cutoff φ supported within (−2,2), take
    W_K(y)= y exp(y/2) φ(y−L),   w_K=Fourier inverse of W_K,
    P_K(t)=2∫ w_K(r) log|ζ(1+i(t+r))| dr.
Thus
    P_K(t)=Σ_{n≥2} Λ(n)n^{−1/2−it} φ(log(n/K)).                            (2)
All terms satisfy n>e^{-2}K>√K. Restricting to actual primes only changes this by O(1), uniformly in t: squares cost O(K^{-1/2}Σ_{p≤e√K}log p)=O(1) and powers of exponent ≥3 cost O(K^{-1/6}log K). Crucially,
    w_K(r)=√K exp(irL)[L w₀(r)+w₁(r)],
where w₀,w₁ are the fixed inverse transforms of exp(y/2)φ(y), y exp(y/2)φ(y). All polynomial moments of w_K vanish. It is an oscillatory average of the modulus logarithm at nearby heights, NOT the value at a single height. Replacing that log by a constant contributes exactly zero; using an absolute supremum costs a factor ≍√K L for nonzero φ.

## 2. Match to actual packets at every interior ordinate

Use λ=1+log N, exp((log N)^{2/3})≤V≤N/λ², l=log(2V), J=[V/λ²,4πV], and
    p(x)=exp(ix[1+log(2π)−log(Nx/V)]),  τ_k=πk/2,
    A_k=Σ_{γ∈J}p(γ)∫ φ(ξ) exp(i(γ−τ_k)ξ)dξ.
Take φ=1 on [−1,1], chosen Gevrey-2. This choice is permitted in GaborSignedTransfer. For example convolve 1_{[−3/2,3/2]} with a normalized even nonnegative bump of radius 1/4 obtained by scaling exp(−1/(1−x²)) on |x|<1, zero otherwise. The jth derivatives are bounded by C^{j+1}(j!)²: Cauchy's estimate on a disk of sufficiently small radius c(1−|x|) gives j!(C/(1−|x|))^j exp(−c′/(1−|x|)); optimize in the distance to the boundary. This remains true after multiplication by exp(±x/2) or exp(−x). Consequently the corresponding Fourier transforms are O(exp(−c√|t|)) by integrating j≈c′√|t| times by parts.

Let τ=τ_k be interior, at distance ≥V^{1/4} from either endpoint of J and inside J. Put
    K=Nτ/(2πV),   so N/(2πλ²)≤K≤2N.
Then uniformly
    A_k=−p(τ) conjugate(P_K(τ)) + O(l/τ + l/K + V^{−3}).                    (3)
To see this, the phase derivative at τ is −log K and its second derivative at x is −1/x. For |γ−τ|≤τ/2 the error of replacing p(γ) by p(τ) exp(−i(γ−τ)log K) is O((γ−τ)²/τ). Summation against the rapidly decaying φ transform and the RH unit count costs O(l/τ); all farther terms and the extension from J to both signs of every ordinate cost O(V^{−3}) by the endpoint clearance and arbitrary Schwartz decay. The linearized sum divided by p(τ) is exactly the conjugate of Σ_ρ M f(ρ), for
    f(x)=x^{−1/2−iτ} φ(log(x/K)) on x>0, zero otherwise.
Indeed M f(ρ)=K^{i(γ−τ)}∫φ(ξ)exp(i(γ−τ)ξ)dξ. The conjugate leaves the φ transform unchanged because φ is real even. The zero sum converges absolutely for every test by the unit count. The local Lean explicit formula therefore gives
    Σ_ρ M f(ρ) = M f(1) − P_K(τ) + (2π)⁻¹∫ (−ζ′/ζ)(−1/2+iv) M f(−1/2+iv)dv.
Here |M f(1)|≪√K exp(−c√τ)≪V^{−3}. Mere fixed polynomial decay in τ would not suffice at the bottom height. On the left |M f(−1/2+iv)|≪K^{-1}(1+|v−τ|)^{-3}, so the integral costs O(l/K) by the official left log derivative bound. This proves (3), including the sign and unit phase.

## 3. The quantitative hurdle

Define the prime-only packet P*_K by (2) restricted to primes. On all interior k, |P*_K(τ_k)|≪l by (3), the O(1) higher powers, and the unit zero count. In particular these true packets are much smaller than the elementary absolute size O(√K), but the latter is not the benchmark needed for the triangle. The following sufficient test uses only the oscillatory modulus data in (1), or only the true primes exceeding √K:
    Σ_{V dyadic} V^{-1} Σ_{k interior} |P*_{Nτ_k/(2πV)}(τ_k)|² ≪ λ².        (4)
Indeed the O(1) difference per coefficient costs O(1) per V in normalized squared norm. Among |τ_k|≤16V the discarded endpoint neighborhoods have O(V^{1/4}) terms of size O(l), and the exterior remainder is O(V^{-3}) per term by Schwartz decay. Thus (4) implies the corresponding bound for A_k and hence the whole signed shell bound via GaborSignedTransfer. A pointwise O(√l) estimate would suffice for (4), whereas O(l) gives only O(λ³). This criterion is sufficient, not necessary: it still discards the signs between different Gabor coefficients.

Equivalently, a sufficient uniform bound on the integral of exp(irL)[L w₀(r)+w₁(r)] against the modulus logarithm would be O(√(l/K)). The exact transfer above currently gives O(l/√K); the missing √l is not removed by the large gap from O(√K). No assertion about random phases or the impossibility of such a bound is made. The permissible heights are tied to K; for a fixed finite prime set and unrestricted heights, simultaneous Diophantine approximation lets all phases approach 1.