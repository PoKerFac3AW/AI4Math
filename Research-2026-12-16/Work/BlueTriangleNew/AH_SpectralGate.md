# Why the missing upper gate costs exactly two under the half-grid

Assume RH plus strong AH in the sense of AH_SpectralNyquist. Use the unit-mass spline f supported in [.20,.30] of AH_SpectralPhysical, and the FULL Λ witness on the p variable. Use fixed smooth scaled transitions G_ε as in Nyquist. Let S(A,C) denote the real part of (1) of Physical with G=A and ψ=C, with the same d≤T³. Write C_hi for a smooth rise from 0 to 1 on [2−ε/2,2−ε/4] in u_d (fixed scaled profile), C_lo=1−C_hi. Take T→∞ first, then ε↓0. In this order

 S(1−G_ε,C_lo) → 0,    S(G_ε,C_hi) → −2,
 S(1,C_hi) → 0,        S(1,1) → 5/4.

The last two statements are independent of AH (Complete, Unconditional, Physical). Indeed d below T^.99 permits only the exact hit up to Schwartz tails and f(0)=0 removes prime hits; proper powers cost o(1) by harmonic summation above T^.20/2 with divisor bounds. Physical handles a smooth neighbourhood of 1. Above 1+η use Complete with the unconditional upgrade; the dilation log d=1+v in L units has density (1+v)f(v). Above 1.30+c the Taylor-Poisson argument of Complete §1 gives no m≥1, w and all its derivatives vanish at zero as well, and the remainder estimate there holds with the hard d≤T³ retained. Thus no upper boundary was discarded.

## 1. Below the 2-axis

In S(1−G_ε,C_lo), localize to gp/d near one as in ShortBias. As u_g≥.20 wherever b(g)≠0, we may smoothly restrict 1−2ε≤u_p<1.85, 1.15<u_d<2−ε/4 and .15<u_g<1.1 for sufficiently small ε (upper d endpoint understood as the closed support edge). Use cutoffs equal to one on the actual relevant sets. Denote by U_K,P,D the b-polynomial with the g cutoff, the Λ polynomial with the p cutoff and factor Λ(p)/L, and the d polynomial with coefficient Λ(d)u_d/L times the d test, all at 1/2+it. UpperG §2 changes the real kernel into Re E_w[U_K P conjugate D]+o(1); d is safely inside the global physical cutoff.

Here U_K has bounded mean square uniformly for a FIXED g cutoff chosen as above. Split K into a short portion below .98 (with overlap), and one above .9. On the short portion the ordinary polynomial mean is bounded by the harmonic coefficient square sum: Fourier invert f, use Minkowski, and for each modulation ξ bound the squared sum by
 ∏_{r prime≤T}(1+|1−exp(iξu_r)|²/(r−1)) ≪ (2+|ξ|)^4
as in ShortBias §2; the spline transform decays at least as (1+|ξ|)^−4. On the portion above .9, UpperG (5) remains valid: D₀≤T^.30 and N≤T^.41 in its reduced rational labels D₀/N, so distinct frequencies have separation ≫T^−.71. The same smooth integration by parts and bound |B_{D₀}|≪D₀/(Lφ(D₀)) give bounded mean square, since ∑_{D₀≤T^.30}(D₀/φ(D₀))²/D₀≪L by Euler product, and ∑_{N≤T^.41}1/N≪L. These estimates hold on any fixed proportional height interval.

The d polynomial has sup norm O(1+log(1/ε)) as T→∞: use the explicit formula and separation (Stage102 §2), with the inverse test bounded by a constant times min(1,1/|x|,1/(ε x²)) by two integrations by parts. Split P smoothly into a piece on [1−2ε,1+2ε] and one above 1+ε. Stage102 (6), including its no-atom proof at 1, bounds the first piece in mean square by O(ε), including proper powers by (3). Its contribution is O(√ε (1+log(1/ε))).

For the remaining piece we may now insert a new g cutoff compactly below one (u_g≤1−ε for relevant labels), since the kernel is localized before taking the height average. Reflect P and D via Stage102 (3)–(4); their common phase cancels. For fixed ε each reflected polynomial has support in a compact subinterval of (0,1), is prime-only and bounded, so the L² errors are harmless by Cauchy. The only possible integer equality is g·d*=p* for reflected primes d*,p*, impossible since g>1. The single p* side has length below T^(1−c_ε), giving arbitrary saving off equality by smooth height integration. This proves the first claim.

## 2. The 2-axis must be retained

In S(G_ε,C_hi), u_p≤1−ε forces u_g≥1+ε/2 up to the harmless near-ratio slack. The hard cutoff at d≤T³ causes no difficulty. Before masking g, open b and sum the full j comb at g=jh; adding nonpositive j costs arbitrary powers. Its physical m satisfies md/(Thp)∈(1,2), so d≤2T^2.30. Insert a smooth upper d cutoff at 2.4, equal to one through 2.35. Now insert K on g compactly above 1+ε/4 and below 2.5, equal to one on the relevant range. The portion above 1.4 contributes o(1) by UpperG (5), since λ+u_D−u_N≤1.30+o(1). For the remaining K supported below 1.5, UpperG §§2–4 apply with the high d mask retained. The full Λ version of P works as well: at fixed ε its proper powers have o(1) mean square, while D is bounded and U_K has bounded mean square. The reflected C(2) term gives
 −2∫ G_ε(u) K(2−u) f(1−u) du = −2
for sufficiently small ε, because all the required K and G values are one. The reflected negative-frequency integral in UpperG (3) has the extra factor C_hi(2−v), restricting 0≤v≤ε/2. Its integrand is bounded independently of ε so it costs O(ε). The positive arm has no matching integers. Thus the second claim follows.

In conclusion the gated limit is 5/4−2=−3/4, exactly the Nyquist prediction. The missing high-p tail is +2, not zero. This is a consistency check using strong AH, not independent evaluation of the gated arithmetic axis, and not a refutation.
