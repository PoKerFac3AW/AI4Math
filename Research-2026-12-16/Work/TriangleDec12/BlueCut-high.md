# Positive sum-height high pass in the centered Goldbach triangle

Analytic proof under RH, not a Lean verification and not a proof of the full target. Uses §1–2 of BlueCut-zeros.md (in particular their bounded normalized convolution and block norms); the arithmetic sieve step is detailed below.

## Claim
Use X=N+1, H=⌊log N⌋+1 and D P=(P(X)−P(X−H))/H as in BlueCut-zeros.md. For χ real, even, smooth, identically one on [−1,1] and zero outside [−2,2], put T₀=N/(log N)². With ρ=1/2+iγ and s=γ+γ′, define
  B_{ρ,ρ′}(x)=Γ(ρ)Γ(ρ′) x^(2+is)/Γ(2+ρ+ρ′).
Then, multiplicities understood, as N→∞,
  | Σ_{γ,γ′>0} [1−χ(s/T₀)] D B_{ρ,ρ′} | ≪ N log²N.             (A)

This is a smooth cutoff in the **total** ordinate, not individual filters. It bounds the complex positive-frequency sum, not just its real part. Transition weights for T₀<s<2T₀ must be retained. It brings the upper spectral scale from N/log N down to N/log²N. The remaining positive sum with χ(s/T₀) is not estimated by (A).

## 1. Arithmetic local jump bound (unconditional)

Let r₂(m)=Σ_{a+b=m}Λ(a)Λ(b) for positive integers a,b, and S(m)=∏_{p|m,p>2}(p−1)/(p−2). Then
  r₂(m) ≪ m S(m),       Σ_{m∈I} S(m) ≪ |I| + log(2N)               (1)
for every interval I of positive integers in [1,10N]; here |I| is its length, with the +1 absorbed in the log.

Here is a direct Selberg sieve justification of the first estimate. Take m large, z=m^(1/12), and D_z the odd squarefree d≤z. For odd p, ν(p) is the number of residue classes with p|a(m−a), equal to 1 for p|m and 2 otherwise. Extend ν multiplicatively on squarefrees, g(p)=ν(p)/p and h(p)=g(p)/(1−g(p)) likewise. Counting 1≤a<m in these classes costs m g(d)+O(ν(d)) by CRT. Put G=Σ_{d∈D_z}h(d). Choose weights λ_d via
  y_r=Σ_{r|d,d∈D_z} λ_d g(d)=μ(r)h(r)/G,   r∈D_z.
Möbius inversion gives λ₁=1 and |λ_d|≤h(d)/g(d)=∏_{p|d}(1−g(p))⁻¹≤d. Expanding the square of Σ_{d|a(m−a),d∈D_z} λ_d bounds the sifted count by m/G+O(z⁶), since
  Σ_{d,e} λ_d λ_e g([d,e])=Σ_r y_r²/h(r)=1/G
by 1/g((d,e))=Σ_{r|(d,e)}1/h(r), and ν([d,e])≤de.
To see G≫log² z/S(m), restrict to odd p≤y=z^c, c a small fixed positive constant. The Euler expansion of ∏(1+h(p)) on these primes has total log d weighted mean Σ g(p)log p ≪ log y by Chebyshev and partial summation, so d>z contributes at most half for small c. The product is at least ∏_{2<p≤y}(1−1/p)⁻² divided by S(m). The latter uncorrected product is ≫log²y by including the odd harmonic sum. Thus the weighted prime-pair count is O(m S(m)), after adding O(z) pairs with a small prime and multiplying by log²m. Pairs with a higher prime power are O(√m log³m) in weight and are absorbed.
For the second estimate expand S(m)=Σ_{d|m, d odd sqfree} w(d) where w(p)=1/(p−2). The main term is O(|I|) since Σ w(d)/d is finite. For the endpoint error, Σ_{d≤10N} w(d) ≪ log(2N) by writing w(d)=d⁻¹∏_{p|d}(1+2/(p−2)), expanding again and using convergence of ∏_{p>2}(1+2/(p(p−2))). This argument needs no uniform conjecture on prime pairs.

## 2. Exact normalization and local action of one positive band

Write f(t)=ψ(t)−t, F=f*f, P=Z*Z where Z includes both signs as in BlueCut-zeros.md. For any such G write q_G(u)=e^(−2u)G(e^u) and p_G=(2+∂_u)q_G, hence G′(x)=x p_G(log x) a.e. The series for q_P has frequency s and coefficient Γ(ρ)Γ(ρ′)/Γ(2+ρ+ρ′). It converges absolutely: Stirling gives for like signs O((1+|s|)^(−5/2)), and opposite signs additionally have exp(−π min(|γ|,|γ′|)) in that bound; use the local count. Alternatively, the dyadic block sup norms are summable.

For φ∈C∞_c((0,∞)) fixed let K(v)=(2π)⁻¹∫φ(ξ)exp(iξv)dξ, K_T(v)=T K(Tv). Thus convolution on the log variable multiplies by φ(s/T). We have ∫ K_T=0, ∥K_T∥₁=O(1), ∫|v K_T(v)|dv=O(1/T), and ∥K_T′∥₁=O(T); outside |v|≤1/2 all these tails are O_A(T^(−A)) for any fixed A. Let P_T(x)=x²(K_T*q_P)(log x). We claim, for T₀≤T≤2N and X−H≤x≤X,
  |P_T′(x)| ≪ N(N/T+log N).                                     (2)
There is no H amplification: D P_T = H⁻¹ ∫_{X−H}^X P_T′(x) dx.

**Localization.** Choose smooth η supported on |v|≤1 and equal to one on |v|≤1/2. Applying (2+∂_u) to ((1−η)K_T)*q_P costs O_A(T^(−A)) in sup norm, since q_P is globally bounded by §2 of BlueCut-zeros.md. Do not globally convolve an exponentially growing arithmetic function with a merely Schwartz kernel. On the support of η the argument y=xe^(−v) is comparable to N. Put L_T=η K_T. Here ∫L_T=O_A(T^(−A)), and ∥L_T′∥₁=O(T).

**Centered arithmetic term.** With t_+=max(t,0), exact convolution gives
  F(y)=Σ_m r₂(m)(y−m)_+ −Σ_a Λ(a)(y−a)_+² + y³/6.
Consequently F′(y)=Σ_{m<y}r₂(m)−2Σ_aΛ(a)(y−a)_+ + y²/2 at nonintegers, with the left-continuous representative at integers, and ∣p_F(log y)∣≪y by Chebyshev. In distributions
  p_F′(u)=Σ_m [r₂(m)/m]δ_{log m}−2ψ(e^u)+e^u−p_F(u).
The continuous part is O(N) in the local window. The jump contribution between u=log x and u−v is O(N|v|+log N) by (1), since the actual endpoints are x and xe^(−v) with |x−xe^(−v)|≤e x |v|. No linearization or rounding is needed. Hence
  |(2+∂_u)(L_T*q_F)(u)|=|L_T*p_F(u)|
     ≪ ∫|L_T(v)|(N|v|+log N)dv + N|∫L_T| ≪ N/T+log N.
This treats Λ, the centering factors, and the constant term together.

**Explicit formula remainder.** Write f=−Z+c+r with c=−log(2π) and ∥r∥₂,(0,∞)≪1 as in §1 of BlueCut-zeros.md. Then P=F+B+R where
  B(y)=c²y−2c∫₀ʸ f(t)dt+2c∫₀ʸ r(t)dt,   R=r*r−2f*r.
On y≈N, p_B(log y)=B′(y)/y≪1 a.e. by Chebyshev and the explicit local formula for r(y). Thus L_T*p_B is O(1). For the other term Cauchy and ∥f∥₂,(0,y)≪y give R(y)≪N, so q_R(log y)≪1/N. Place the derivative on the kernel: |(2+∂_u)(L_T*q_R)(u)|≪(1+T)/N≪1. This proves (2) after multiplying by x. No pointwise derivative estimate on r was assumed.

## 3. Telescoping and the infinite tail

Take φ(ξ)=χ(ξ/2)−χ(ξ) for ξ>0 and zero otherwise; φ is smooth supported on [1,4]. Take M minimal such that B=2^M T₀≥N. Summing (2) for T=2^l T₀, 0≤l<M, costs
  ≪ N(N/T₀ + M log N) ≪ N log² N.
This multiplies the positive s frequencies by χ(s/B)−χ(s/T₀) and removes all s≤0. Opposite-sign ordinate pairs contributing to these positive frequencies cost only O(N) by §3 of BlueCut-zeros.md, since the combined multiplier is bounded. Thus we have the desired bound for the positive-positive portion of this difference.

It remains to include 1−χ(s/B) on positive-positive pairs. For the dyadic pair P_{k,j} with j≥k of BlueCut-zeros.md use the full even multiplier 1−χ(s/B), since all its frequencies are positive. The normalized functions q_{k,j} and (2+∂)q_{k,j} have uniform sup bounds given by dividing the endpoint and derivative estimates in §2 there by x² and x respectively. Applying identity minus the rescaled convolution kernel of χ preserves both bounds up to a fixed constant by its uniform L¹ norm, and commutes with 2+∂. Therefore bound (*) there is unchanged up to constants. This multiplier is zero for 4·2^j≤B, so only j>log₂(N/H) occur for sufficiently large N. The high and mixed-block sums of §3 there give O(N log² N). Combining the two parts proves (A). No pair-correlation hypothesis is used.

The restriction T₀=N/log²N is substantive: (2) alone for smaller T pays N²/T. A smooth cutoff at individual heights or a sharp restriction to an arbitrary angle sector is not justified by this argument.
