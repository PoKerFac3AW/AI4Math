# Hard angular intervals in the actual balanced sum

Supplement to AngularStrips.md. Analytic proof under RH. This removes a genuine sharp ratio condition, with its endpoints included or excluded arbitrarily; the dyadic ordinate-sum cutoff ψ of AdditiveSaddle is still smooth.

Use λ,T,V,γ,γ′,s,Φ as in AngularStrips. Write x=(γ−γ′)/s. For each dyadic
  N^(2/3) λ⁴ ≤ V ≤ N/λ²
let I_V be **any interval** in [−1/2,1/2] of length at most 2 V λ/N. Then
  |∑_{γ,γ′≥V/λ²} ψ(s/(2πV)) s^(−3/2) exp(iΦ) 1_{x∈I_V}| ≪ λ.            (1)
Thus the sum of these moduli over all such shells is O(λ²), and the corresponding actual triangle contribution is O(N λ²). In particular one may take the entire sharp near-diagonal band |γ−γ′|≤s V λ/N. The band is not a fixed fraction of all angles, and no bound is asserted on the whole remaining sum. No sharp cutoff in s is being introduced.

## 1. Smooth test in the ratio and narrow-width loss

For |c|≤1/2, √V/λ≤D≤V λ/N and fixed smooth compactly supported φ on [−1,1], let B* be the same complex sum with weight φ((x−c)V/D) instead of the indicator. Then
  |B*| ≪ (N D/V²)(1+V/D²)^4 + log³(2V)/√V.                              (2)

Here are the exact changes to AngularStrips. In the tilted integral (3) of that note replace the combined factor φ̂(v)ψ(y/V) by ψ_v(y/V), where
  ψ_v(t)=ψ(t) (2πt) φ̂(2πt v).
For every fixed j,A all derivatives through order j in t and v are O_{j,A}((1+|v|)^(−A)) on the support, since t lies in a fixed compact subset of (1/2,2). Thus the same saddle substitution errors can be integrated absolutely in v with unchanged constants. At the second saddle 2πt=s/V, the v integral, after restoring its Schwartz tail, is exactly
  ∫(s/V) φ̂((s/V)v) exp(iv(γ−γ′−cs)/D) dv
    = φ((x−c)V/D).
The η flatness and Fourier tail bounds used there with j=8 cost O(√V log²(2V) D^(−4)) after normalization, still absorbed by log³(2V)/√V because D≥√V/λ and V≫λ⁴. The recovered support obeys |x|≤1/2+1/λ and hence automatically omits the small-side ordinates. All frequencies through the tilt have the same support and nondegeneracy checks as before.

In the variables t=y/V, w=tv, the mixed derivatives of the residual phase of each fixed order are now O((V/D²)(1+|w|)²), not necessarily O((1+|w|)²). Differentiating its exponential at most four times costs at most (1+V/D²)^4 times a fixed polynomial in |w|. The uniform Schwartz estimates of ψ_v absorb that polynomial, including after differentiating the substitution v=w/t. Hence (4) of AngularStrips holds with j=4 and the additional factor (1+V/D²)^4. The arithmetic argument there had W=N D/V≥√N λ. In the present range W may be only √N. This requires one refinement, given next.

For any interval of length X≥√N inside [1,2N] the total weight of genuine higher prime powers therein is O(X) by the global Chebyshev estimate, but the proof of (5) there needs O(X/log N) when using the trivial log bound on the other shifted factor. This stronger local estimate is elementary. For each fixed exponent r≥2 the number of integers m with m^r in a real interval of length X is at most X^(1/r)+1 by concavity. There are O(log N) relevant exponents. Consequently the sum of the weights of all higher prime powers in the interval is O(√X log²(2N)), which is O(X/log(2N)) uniformly for X≥√N and large N. Each off-diagonal shift still costs O(X) for these terms. For prime-prime pairs the same shifted-prime sieve works since log X≫log N. All other estimates of (5) remain valid. Now ∑_{R dyadic≥1} R² R^(−4) converges, proving (2). No triangle inequality in individual zeros was used to estimate the interior of the smooth strips.

## 2. Making the endpoints genuinely sharp

A window in x of length O(1/(√V λ)) costs O(λ) even in absolute values of the individual zero terms. In fact there are O(V log(2V)) choices of γ, and for each fixed γ the ordinates γ′ lie in an interval of length O(√V/λ), using γ′=γ(1−x)/(1+x) and |x|≤3/4. The unit zero count with multiplicities gives O((1+√V/λ)log(2V)) possibilities. Multiply by O(V^(−3/2)) per pair. Thus the assertion also covers exact coincidences and any endpoints with positive multiplicity.

Let I=[a,b], ℓ=b−a. If ℓ≤4/(√V λ) the preceding estimate suffices. Otherwise start at δ₀=ℓ/2, and halve δ until 1/(√V λ)≤δ<2/(√V λ). Fix a smooth nonnegative unit-mass mollifier ρ supported on [−1,1] and set F_δ=1_I*ρ_δ with ρ_δ(t)=δ^(−1)ρ(t/δ). The initial F_{δ₀} is a fixed smooth profile at center (a+b)/2 and width 2δ₀ (in x). To stay within the stated upper D in (2), use the same width parameter δ₀ with a fixed profile supported in [−2,2]: the proof of (2) is unchanged, since |x|≤1/2+2/λ still separates the two small sides. The initial cost is O(λ), as is clear for D=δ₀ V≥√V from (2); if D<√V use the thin-strip estimate below.

Each difference F_{δ/2}−F_δ is the difference of two fixed smooth profiles at centers a and b, each with width δ: the profile is P(2t)−P(t) where P(t)=∫_{−∞}^t ρ(s) ds. Apply (2) at D=δ V. For D≥√V, the geometric sum of the leading terms is O(N δ₀/V)≪λ. For D<√V, the geometric sum is dominated by the smallest width, giving
  O(N V² (√V/λ)^(−7)) = O(N λ⁷/V^(3/2)) ≪ λ
by the lower threshold on V. The accumulated second errors in (2) are O(λ log³(2V)/√V)≪1. Finally 1_I−F_δ at the last width is supported on the two windows already covered by direct absolute counting, with modulus at most one. This proves (1), with no unaccounted discontinuous mask.
