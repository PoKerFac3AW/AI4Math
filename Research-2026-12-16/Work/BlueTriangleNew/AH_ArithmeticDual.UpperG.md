# Arithmetic dual XVI — the signed upper g part of the same-direction Xu witness

This is a partition of AH_SpectralShortBias (1), **after** its exact common cutoff and divisor collapse. It is not a pointwise identity in g, and not a calculation of the full marked moment. We use ordinary RH and the high zero separation ≫1/log t for the independent upper estimates; the evaluation in §4 additionally assumes the strong half-gap hypothesis. Take w as in AH_SpectralSameDirection, real nonnegative, smooth, supported compactly in (1,2), integral one. Put L=log T, u_m=log m/L, f(x)=(1−3x)₊ on x≥0, θ=1/3. The proof works for any continuous piecewise smooth taper supported on [0,θ], θ<1/2, with finitely many corners and bounded slopes.

Let G=G_ε be the original Nyquist witness on positive frequencies. Write b_f(g)=Σ_{h|g} μ(h)f(u_h), and take a fixed real smooth mask K compactly supported in (1,2). Consider exactly
    S_K = Re L^−3 Σ_{g,p,d≤T³} K(u_g)b_f(g)(log p)G(u_p)
                        Λ(d) log d · ŵ(T(gp/d−1))/d,                 (1)
where p is prime, g,d positive integers. Restricting g≤T³ costs nothing here. The original d cutoff is retained.

For real t put
    U_K(t)=Σ_g K(u_g)b_f(g)g^(−1/2−it),    E_w=∫ w(t/(2πT)) dt/(2πT).
Then independently of the half-gap assertion,
    lim E_w |U_K|² = ∫₀^θ |f′(x)|² ∫₀^x |K(1+x−v)|² dv dx.           (2)
In particular the entire upper sector has squared norm 1/2 for this linear f. There is a finite C depending on separation and the fixed height range but independent of K,G (|G|≤1, fixed support below 1) such that
    limsup |S_K| ≤ C [∫₀¹ u|G(u)|²du]^{1/2} [right side of (2)]^{1/2}.
This is **not** claimed numerically sufficient to distinguish the Nyquist value.

Under the additional strong AH put b*(v)=f(0+1)−f(1−v)=−f(1−v), and
    b*(u,v)=f(1−u−v)−f(1−u)−f(1−v).
Then
    lim S_K = 2∫₀¹ G(u) K(2−u) b*(u) du
            − ∫_{u,v>0, u+v<1} G(u)(2−v) K(2−u−v) b*(u,v) du dv.   (3)
For bounded masks K approaching one pointwise in (1,2), and ε↓0, **after T→∞**, this tends to
    −7I/2+4I₁+I₂ = −41/81,       I_j=∫ x^j f(x)dx,   I=I₀.         (4)
The genuine full target is −13/27=−39/81. Thus the complementary statistic defined by subtracting (1) from the full sum has required iterated value +2/81; after also subtracting the original exact hits +1/3 its required value is −25/81. This statement uses a smooth exhaustion, not an unproved sharp boundary convention at u_g=1 or 2.

## 1. The independent rational norm

Write s=1/2+it, M=Σ_h μ(h) f(u_h) h^−s. Smooth log-frequency testing of ζ(s)M gives U_K. On the functional-equation side it gives, uniformly at fixed proportional heights,
    U_K = χ(t) Σ_{D,N≥1,(D,N)=1} B_D (D/N)^−it /√(DN)
                  · K(λ+u_D−u_N) + o(1),                           (5)
    B_D= μ(D) Σ_{k≥1,(k,D)=1} μ(k) f(u_D+u_k)/k,   λ=log_T(t/(2π)).
Here χ(t) is the modulus-one functional equation multiplier on the line. This is the short calculation of InnerProjection §2 with shift zero; in detail convolve in t by h/L against the Schwartz inverse test. Move the direct ζ translation contour down to absolute convergence to get the finite polynomial U_K. On the other hand use the functional equation on the real interval |h|≤T^.05; Stirling contributes χ(t)exp(−ihλ) with error O((1+h²)/T). Even convexity and Σ_{h≤T^θ} 1/√h≪T^{θ/2} suffice. Move the conjugate ζ contour up to absolute convergence. Both contour side costs are negligible by rapid test decay and bounded polynomial growth at heights ≍T. Reducing the resulting ratio of two integers gives (5). Only N<D≤T^θ occur for large T because the support is strictly above one. Distinct reduced logarithmic frequencies are separated by ≫T^−2θ. Off-diagonal terms thus vanish by repeated smooth height integration by parts, including the smooth λ dependence of K.

For clarity we give the precise Abel estimate. Set A(v)=Σ_{m≤exp v} μ(m)/m for v≥0, zero otherwise. The classical prime number theorem with zero-free-region remainder gives A(v)≪exp(−c√v) up to adjustment of constants. Also ∫₀^∞ A(v) dv=1 by the limit of 1/(sζ(1+s)) at s=0. Removing the primes dividing D from the series convolves A with Σ_{l:p|l⇒p|D} l^−1 δ_{log l}. This positive measure has mass D/φ(D) and first moment (D/φ(D)) Σ_{p|D} log p/(p−1)=o(L) D/φ(D) uniformly for D≤T^θ (split at √L). Hence partial summation gives
    |B_D|≤ C_f |μ(D)|D/(L φ(D)),
    B_D=−μ(D) D [f′(u_D)+o(1)]/(L φ(D))
uniformly off fixed neighbourhoods of the finitely many corners. Indeed the derivative averages against the above convolution with argument u_D+v/L, with uniformly negligible mass for v>ηL for each fixed η. No assertion is made about arbitrary hard discontinuities of f itself.

In (5) sum 1/N over (D,N)=1 by inclusion-exclusion. The result with the squared mask is
    (φ(D)/D)L∫₀^{u_D}|K(1+u_D−v)|²dv + O_K(Σ_{k|D}(1+log k)/k)
uniformly, including the harmless λ−1=O(1/L). The total weighted error is o(1) by InnerProjection §1. Finally L^−1 Σ_D μ(D)² δ_{u_D}/φ(D) converges locally to Lebesgue measure there. This also removes the neighbourhoods of corners by taking their length to zero after T→∞. These facts prove (2) and continuity in the L² norm of f′ on the indicated bounded support. They are independent of the half-grid.

## 2. The same height average as in (1)

Since K is fixed interior and G supported below one, insert a smooth cutoff C(u_d), equal to one on a neighbourhood of supp K+[0,1−ε], compactly supported in (1,3). The error is negligible to arbitrary powers by decay of ŵ and polynomial counts. For
    P_G=Σ_p u_p G(u_p)p^−s,        D_C=Σ_d Λ(d)u_d C(u_d)d^−s/L,
we have
    S_K = Re E_w [ U_K P_G conjugate(D_C) ] + o(1).                (6)
Indeed with v=log(gp/d) the precise multiplier is e^{v/2}ŵ(T(e^v−1)) after taking out 1/√(gpd). Insert a smooth cutoff near v=0. Its inverse Fourier transform for the convention exp(−itv) is
    w(t/(2πT))/(2πT) + O_A(T^−2 (1+|t|/T)^−A).
This follows by Taylor expansion in the Schwartz topology after scaling v by T. Outside a fixed larger proportional height interval the entire transform is negligible to arbitrary powers by nonstationarity as in SameDirection §5. Within the interval the error costs o(1): (2) controls U_K with a fixed smooth majorant, the ordinary prime mean square controls P_G, and D_C is uniformly bounded by separation and the smoothed explicit formula. This proves (6), retaining the actual real sign and no extra factor 2. The cutoff C for the stated upper bound can be chosen independent of K,G on [1,3] by allowing an upper extension beyond 3 in (6) and using the gap to 3 for each fixed pair; choose its lower endpoint positive. This gives the upper bound from (2) by Cauchy. For (3) we use the interior choice supported in (1,3).

## 3. Upper g is a reflected signed divisor test under AH

For smooth f the joint local limit of U_K is that of
    −Φ_T(t) conjugate(Σ_n K(2−u_n) b̃_f(n) n^−s),
    b̃_f(n)=Σ_{h|n} μ(h) f(1−u_h).                                  (7)
The approximation is in L² on fixed proportional height intervals. This is a transfer of the whole tested polynomial, not an identity on individual integers. To prove it first take f(x)=exp(−2ax), a>0, on the relevant compact nonnegative interval only (no original height taper on h is needed in this auxiliary test). The direct test in Inner §2, allowing a test supported in (1,2) for the contour identity rather than the short mean value, expresses U_K as E_a with frequency multiplier K(u) exp(a(1−u)): the ratio ζ(s)/ζ(s+2a/L) equals the uncompleted ratio translated down by a in the scaled variable. Equivalently multiply the coefficients of (3) of Inner, plus sign, by exp(a(1−u_n)); this gives exactly ∏_{p|n}(1−p^−2a/L). The contour tails remain negligible for a fixed compact test; the shift length only changes the fixed polynomial cost. Use Inner (5) with this multiplier. For the reciprocal polynomial the coefficient becomes
    exp(a(1−(2−u_n))) exp(−a) exp(−au_n) ∏_{p|n}(1−p^{2a/L})
       = exp(−2a) ∏_{p|n}(1−p^{2a/L}),
as required for b̃_f.

A finite linear combination suffices to approximate a fixed smooth f in any fixed finite C^m norm on [0,2], by polynomial approximation in exp(−x) after factoring one exp(−x). One may approximate on a slightly larger interval and multiply errors by a fixed compact cutoff. AH_RoughGap_Ratio (M), g=1, applied to the two-variable smooth templates f(u_h)K(u_h+u_l) and f(1−u_h)K(2−u_h−u_l), bounds the two L² errors by a fixed finite number of derivative seminorms. The relevant labels only see the approximated interval; care is taken not to insert a non-smooth cutoff at u_h=0. This proves (7) for smooth f, including smooth restrictions nonzero at the origin. For piecewise smooth f we need only (6) and its evaluation: approximate f by smooth tapers supported below a common θ′<1/2 with uniform convergence and L² derivative convergence. The difference on the left of (6) is bounded by §1–2 with norm tending to zero. On the explicit final right side of (3) uniform convergence suffices. In particular no uniform bound on high derivatives of the linear taper is required.

## 4. Matching the resulting short integers

First use smooth f. In (6) the prime powers in D_C may be removed in L² as in Stage102 (3). To justify products, initially trim P_G smoothly away from u_p=0 so it is uniformly bounded by the explicit formula; the discarded part costs O(η) if trimmed below 2η by the short prime mean square, (2), and the bound for D_C. For smooth f the tested U_K has bounded L²; its replacement (7) does too. Reflect D_C by Stage102 (4) and the zero-frequency explicit formula, obtaining
    D_C=Φ_T [−2 C(2)+ conjugate(P_−)+P_+] + o_{L²}(1),
    P_±=Σ_{q prime} u_q (2±u_q) C(2±u_q) q^−s.
The combination in brackets may be used directly, without individual sup bounds at zero. Alternatively use the L² replacement for D_C after replacing U_K in the original product, with the same bounded trimmed P_G. All common phases now cancel.

In the term from C(2), only n=p survives. In the term from conjugate(P_−), the matching is n=pq, and the term from P_+ has p=nq, impossible since n>1. To justify that integer matching is exact up to o(1), the single side opposite a product is always below T^{1−c} for some fixed c>0 by the supports of K(2−·) and G; comparable products thus have log gap ≫T^{−1+c} unless equal. Apply smooth height decay, paying polynomial label counts. In n=pq the repeated case p=q contributes o(1) by absolute summation on the trimmed bands. The values of b̃_f at p and pq are exactly b*(u_p) and b*(u_p,u_q). In every surviving term C equals one by the original support condition. The prime harmonic measure du/u cancels the factors u_p,u_q. Remove the trim and use the approximation in §3 to get (3).

Finally exhaust the open interval with bounded K and take ε to zero by dominated convergence. The first integral is −2I. For the second, writing x=1−u−v gives the coefficient of f(x) equal to 2(1−x)−(1−x)²/2 before the two subtractions. They subtract respectively 2x−x²/2 and x+x², leaving 3/2−4x−x². Thus the total is (4), using I=1/6, I₁=1/54, I₂=1/324. The term d=gp of the full sum is not part of this nontrivial upper sector except for a negligible repeated-prime tail. The decomposition keeps the same physical weight as SameDirection; it has not independently proved a contradiction.

