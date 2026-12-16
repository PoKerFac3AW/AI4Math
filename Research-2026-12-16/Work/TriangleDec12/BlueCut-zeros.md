# Centered Goldbach triangle: removing both spectral ends under RH

**Status:** analytic reduction, not the requested theorem. Only the finite sharp-cutoff step has also been checked in Lean (BlueCut.lean). All zeros are counted with multiplicity. Natural logs except for explicitly indicated base 2. Work at large integer N; bounded N can always be absorbed.

## 1. Exact arithmetic and explicit formula

Write z(a)=Λ(a)−1, T(n)=Σ_{a,b≥1,a+b≤n} z(a)z(b), R(X)=Σ_{0≤n<X}T(n), H=⌊log N⌋+1, X=N+1, and D P=[P(X)−P(X−H)]/H. BlueCut.cutoff proves |T(N)−DR|≤9N log² N unconditionally. Put f(t)=ψ(t)−t, E(j)=ψ(j)−j for integer j and use additive convolution on the positive half-line. For t=j+u, 0<u<1, the integrand f(t)f(X−t) is (E(j)−u)(E(X−j−1)−(1−u)). Hence exactly
  (f*f)(X) = R(X)−Σ_{0≤j<X}E(j)+X/6
at every positive integer X, since Σ_j E(j)E(X−1−j) counts each pair a,b with multiplicity (X−a−b)₊. Chebyshev gives D(f*f)=DR+O(N). No differentiation of a pointwise error is used.

Under RH, group nontrivial zeros ρ=1/2+iγ by sign and dyadic height T=2^j (j≥0), T≤|γ|<2T; fold the finite set |γ|<1 into j=0. There is no real zero in (0,1), e.g. by the alternating eta series. Set Z_T^±(t)=Σ t^ρ/ρ on each finite block and Z=Σ Z_T^±. The von Mangoldt explicit formula gives a.e. on t>1
  f(t)=−Z(t)−log(2π)−(1/2)log(1−t⁻²).
The symmetric dyadic sequence agrees a.e. with the L² limit by the norm estimate below and the classical symmetric-height explicit formula. Thus on the *whole* positive half-line f=−Z+c+r, c=−log(2π), ∥r∥₂=O(1): the log singularity at 1 is square-integrable, the other tail is O(t⁻²), and on (0,1) use the L² bound for Z. As ∥Z∥₂,(0,X)≪X, convolutions of r with r or Z cost O(X) even at each endpoint, while D(c*Z) is bounded by |c| X/√H by Cauchy on an interval of length H. Also D(c*c)=c² and D(c*r)=O(1). Consequently
  T(N)=D(Z*Z)+O(N log² N).
Absolute convergence in *block* norms justifies expanding the convolution at both endpoints. This step does not use a pair-correlation conjecture.

## 2. Per-block estimates and the mixed term

For either sign write L_T=1+log T. For every Y>0,
  ∥Z_T∥₂,(0,Y) ≪ Y L_T/√T,      ∥Z'_T∥₂,(Y,2Y) ≪ √T L_T.
Indeed with t=Y exp v over one octave, majorize the v-integral by a smooth compactly supported nonnegative cutoff equal to ≥1 on [0,log 2]. Its Fourier transform is O((1+|γ−γ'|)⁻²). The Riemann–von Mangoldt unit-interval count ≪L_T bounds each row sum by O(L_T); the sum of coefficient squares is O(L_T/T) for Z_T, O(T L_T) for the derivative. Sum geometric octaves for the first inequality. These counts are unconditional; the exponents in the norms use RH.

Let U=2^k≤T=2^j, A=Z_U, B=Z_T, P=A*B, arbitrary signs. Cauchy gives |P(x)|≪x²L_U L_T/√(UT). For P'(x), split at δx with δ=min(1/2,U/T). Using P'=∫ A(t)B'(x−t)dt, retain this expression up to a point s∈[δx/2,δx] then integrate by parts on [s,x]. The boundary at x vanishes since B(0)=0. Choose s by averaging:
  |A(s)B(x−s)| ≤ (2/(δx)) ∥A∥₂,(0,δx) ∥B∥₂,(0,x) ≪ x L_U L_T/√(UT).
The first interval costs ≪δx √(T/U) L_U L_T since x−t≥x/2. The second interval costs ≪x√(U/T)√(1+log(T/U)) L_U L_T by applying the derivative estimate on O(1+log(T/U)) octaves for A' and Cauchy once. The derivative is legitimate since both finite sums are continuous down to zero, vanish there and have locally integrable derivative; equivalently differentiate the finite beta evaluation. This avoids applying a global L² estimate to t⁻¹ᐟ² at zero.

Combining the integrated derivative with the undifferentiated endpoint bound, for L=log₂(N/H) and d=j−k≥0,
  |DP|/N ≪ (1+j)(1+k)√(1+d)·2^(−d/2)·min(1,2^(L−k)).      (*)
Indeed the second bound gives 2^(L−k) without the square-root loss, and X≤2N. This is the bound for *mixed* low/high blocks too.

## 3. Explicit discarded sets

Let J=⌊(log₂ N)^(2/3)⌋, D₀=⌈3log₂(log₂ N)⌉. Every sum below is absolutely majorized at block level by O(N log² N).
- k≤J, all j≥k: summing d gives O((1+k)²) in (*), hence O((1+J)³).
- j>L≥k: fixed d leaves at most d choices of k; the geometric d-tail gives O((1+L)²), **not** a count proportional to L at each d.
- j≥k>L: first sum d, then sum (1+k)²2^(L−k), costing O((1+L)²).
- J<k≤j≤L and d>D₀: majorize by (1+L)³Σ_{d>D₀}√(1+d)2^(−d/2) ≪ (1+L)³√(1+D₀)2^(−D₀/2) ≪ log² N.

Opposite signs can be discarded entirely. For each pair the beta evaluation is
  P_pair(x) = Γ(ρ)Γ(ρ') x^(1+ρ+ρ') / Γ(2+ρ+ρ').
Stirling bounds its derivative in absolute value by
  C x exp(−π min(|γ|,|γ'|)) / (1+|γ+γ'|)^(3/2)
for opposite signs. If T≥4U, the absolute block cost divided by x is ≪ U L_U L_T exp(−π U)/√T (change the constant on the bottom block); if T<4U it is ≪ U T L_U L_T exp(−π U). The two series converge. Thus their sharp differences total O(N).

## 4. Precise remaining problem

For sign +, let P_{k,j}=Z_{2^k}^+*Z_{2^j}^+. Then under RH
  T(N) = 2 Re Σ_{J<k≤j≤L, j−k≤D₀} (2−1_{k=j}) D P_{k,j} + O(N log²N).
The remaining estimate is cancellation of this *signed* sum. Merely summing (*) gives O(N log³N). No proof of the extra logarithm is claimed. A stronger sufficient hypothesis would be Goldston–Suriajaya Theorem 5(B)'s additional pair-correlation bound, not implied by the RH-only calculation above.

Reference points: Goldston–Yang arXiv:1601.06902 (1.6), Theorems 1–2 distinguish sharp and Cesàro weights. Goldston–Suriajaya arXiv:2110.14250 (25), (29), Theorem 5(B) distinguish trivial and conjectural correlation bounds. The derivation here instead uses the classical von Mangoldt explicit formula, the classical Riemann–von Mangoldt local count, and beta/Stirling.

## 5. The near-scale phase; a single averaged sufficient condition

At x∈[X−H,X], write s=γ+γ' with γ,γ'>0. The exact kernel differentiated in x is
  x^(1+is) Γ(1/2+iγ)Γ(1/2+iγ')/Γ(2+is).
Its phase derivatives in the two ordinates are log x + Re(Γ'/Γ)(1/2+iγ_i) − Re(Γ'/Γ)(2+is). Stirling gives the main phase
  Φ=s log x + γ log γ + γ' log γ' − s log s − 3π/4,
with errors O(1/U) in phase and O(1/U²) in each derivative. The leading amplitude is √(2π)x s^(−3/2). Replacing the exact kernel by this leading term costs O(N) over all middle blocks: the relative error ≪1/U gives a block majorant ≪N(1+k)(1+j)/√T. The gradient of Φ has components log x_i, x_i=xγ_i/s. Its Hessian is rank one, matrix [γ'/γ,−1;−1,γ/γ']/s. Since x_i/γ_i=x/s ≫ H, both effective bases exceed the heights in this band. In particular for U≈T≈N^θ, 0<θ<1 fixed, both exponents log x_i/log γ_i tend to 1/θ>1. A tangent linearization on √T windows in a comparable band requires order √T different slopes, not one fixed exponential sum. The normalized uniform Landau–Gonek estimate (Gonek, “A Formula of Landau and Mean Values of ζ(s)”, Theorem 1) includes an error √x_i log(2T) already larger than this window length.

Here is a sufficient condition that only asks for one weighted average of zero-pair energies, not a uniform pair-correlation conjecture. Set
  S_j(v)=Σ_{T≤γ<2T}(N exp v)^(iγ),   
  A_j=T⁻¹∫_ℝ exp(−|v|/2)|S_j(v)|² dv
     =T⁻¹Σ_{γ,γ' in block} N^(i(γ−γ'))/(1/4+(γ−γ')²).
For positive ordinates only, suppose that Σ_{J<j≤L} A_j ≪ log² N. Then the desired sharp estimate follows under RH.

To verify this, choose a fixed smooth cutoff χ supported in (1/2,3), equal to 1 on [1,2]. The Fourier multiplier m_T(ξ)=χ(ξ/T)/(1/(2T)+iξ/T) maps S_j to the same sum with coefficients T/ρ. Its kernel satisfies |K_T(v)|≤C_A T(1+T|v|)^(−A) by scaling and integration by parts, uniformly T≥1. On |v|≤1 translations have bounded norm in L²(exp(−|v|/2)dv), so Minkowski controls this part by O(√(T A_j)). The other part is bounded pointwise by O(T^(1−A)T log(2T)) using the local zero count. Consequently the weighted L² norm of the transformed sum is O(√(T(A_j+1))). With t=N exp v and 0<δ≤1, x comparable to N, this implies
  ∥Z_T∥₂,(0,δx) ≪ Nδ^(3/4)√((A_j+1)/T),
  ∥Z'_T∥₂,(δx,x) ≪ δ^(−1/4)√(T A_j).
Indeed exp(2v)≤Cδ^(3/2)exp(−|v|/2) on the first interval and 1≤Cδ^(−1/2)exp(−|v|/2) on the second. Repeat the split of §2 with δ≈U/T. The first cost factor is δ^(3/4)√(T/U), the second δ^(−1/4)√(U/T), and the boundary δ^(−1/4)/√(UT), all O((U/T)^(1/4)). Thus
  |D P_{k,j}| ≪ N 2^(−(j−k)/4)√((A_j+1)(A_k+1)).
Now use 2√(ab)≤a+b and sum the geometric weights. The crude unit-interval count only gives A_j≪(1+j)², losing one logarithm in the sum. The sufficient averaged bound above has not been proved. This is a sufficient condition; proving it necessary would be a different claim.

