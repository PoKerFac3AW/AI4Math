# Precision of the full t contraction after the two-arm collapse

Use AH_SpectralLiftCollapse (5), with both complete conductor branches and **no** a-dependent gate. This note computes the primitive t multiplier before summing r, including the exceptional prime 2. It then pays for the replacement in the actual oscillatory first arm, not by absolute values of the original integer sum. Fixed ε as in GateConductor. No Dirichlet GRH is used. Throughout, L=log T and u_j=log j/L.

## 1. Local factor and the boundary

For B≤T² and 0≤x≤.30 define
   D_B(x)=Σ_{(t,B)=1} μ(t) f(x+u_t)/φ(t).
Uniformly
   D_B(x)=−C(B) f′(x)/L + O_f((1+log L)^C/L²),                     (1)
   C(B)=∏_{ℓ prime} (1−1/ℓ)^−1 (1−1_{ℓ∤B}/(ℓ−1)).
In particular C(B)=0 when B is odd. Otherwise it equals
   2 ∏_{ℓ>2}(1−1/(ℓ−1)²) ∏_{ℓ|B, ℓ>2}(ℓ−1)/(ℓ−2).
The t=1 term was not dropped.

Indeed the Dirichlet series is H_B(s)/ζ(1+s), where
   H_B(s)=∏_ℓ (1−ℓ^(−1−s))^−1 (1−1_{ℓ∤B} ℓ^−s/(ℓ−1)).
On Re s≥0 each unremoved local factor equals 1+O(ℓ^−2) by subtraction, with derivative O((log ℓ)/ℓ²). The prime 2 is treated as written without logarithmic differentiation of its numerator. Removed factors have total size at most B/φ(B) and logarithmic derivative bounded by Σ_{ℓ|B} log ℓ/(ℓ−1)≪1+log L (split at L²). Thus H_B,H_B′ are ≪(1+log L)^C uniformly. Fourier-invert e^y f(x+y) after a compact C⁴ extension with uniform derivative bounds on the translates. At s=(1−iξ)/L the multiplier differs from C(B)s by ≪(1+log L)^C |s|² on |s|≤c, by the ordinary Laurent series. For |s|>c use the absolute bound ≪ L (1+log L)^C for the multiplier. Integrating with (1+|ξ|)^−4 decay gives the stated remainder, including the tail ≫L in frequency. The multiplier 1−iξ evaluates minus the derivative of f at x after the compensating exponential, proving (1).

## 2. Summing the r label restores exactly the missing factor

In SpectralLiftCollapse open the original u into rt again, after (2) of that note has forced r|n. Delete the d nonunits as permitted there, retaining (v,b)=1; v<p automatically. For fixed b the multiplier of μ(b) apart from 1/(pb) is
   Z_b = Σ_{(r,b)=1} μ²(r)/(r φ(r)) D_{br}(u_b+u_r)
       = Σ_{(u,b)=1} μ(u) f(u_b+u_u)/u.
Both identities are finite on support. Then
   Z_b = − b f′(u_b)/(L φ(b)) + O_f((1+log L)^C/L²).               (2)

To see why the apparent zero in (1) is not a global gain, note
   Σ_{(r,b)=1} μ²(r) C(br)/(r φ(r)) = b/φ(b).                       (3)
At ℓ∤b the factor after summing r is
   (1−1/ℓ)^−1 [1−1/(ℓ−1)+1/(ℓ(ℓ−1))] = 1,
including ℓ=2. At ℓ|b it is (1−1/ℓ)^−1. This is an absolutely convergent nonnegative expansion, with no division by C(b). Inserting (1) and replacing f′(u_b+u_r) by f′(u_b) costs the stated error by the bounded second derivative and Σ_r (1+log r)/(rφ(r))<∞ with room for factors (log(2r))^C. More explicitly C(br)≤(b/φ(b))(r/φ(r)); the error estimate (1) is only needed when br≤T^.30, and f′ vanishes beyond that support. Thus (2) includes the boundary b near T^.30 uniformly.

## 3. Cost in the genuine sum

Assume ordinary RH and high zero separation ≫1/log t, not the half-grid itself. The first phase in SpectralLiftCollapse (3), after removal of d nonunits, admits the stationary inversion of AH_SpectralPhysicalGCD §2 with D,N there equal to b,v here. Both μ(b) Z_b and its replacement
   B_b^0 = − μ(b)b f′(u_b)/(L φ(b))
are bounded by a log power, enough for that absolute second-order remainder. The error in the reduced rational polynomial has normalized squared mean on a fixed enlarged proportional height block
   ≪ [(1+log L)^C/L²]² Σ_{b≤T^.30} b^−1 Σ_{v<b} v^−1 + O(T^−1)
   ≪ (1+log L)^(2C)/L².
Indeed the reduced rational frequencies have gaps ≫T^−.60, and smooth integration by parts pays for all unequal pairs. One can use v<b without further restriction: the physical w, the p upper gate and the d lower gate force v/b≤2T^(−ε/2). The p factor has bounded normalized second moment by short length, and the smooth d polynomial is bounded for fixed ε by the explicit formula and high zero separation (UpperG §2). Hence the substitution costs o_ε(1). This argument does not claim a saving for a sharply cut subset of the rational polynomial.

For the second phase one can simply keep the exact independent GateConductor evaluation: it is minus the whole p-omitting projection, with limiting value
   +∫ f(b)G_ε(y)(1+b+y) C(1+b+y) db dy
where here C denotes the d test. Thus no number-theoretic error estimate on the second arm needs to be charged against the first. In particular the physical first arm tested against C_mid, with coefficient B_b^0 in place of every μ(b)Z_b, would still have to give −2 under strong AH. Formula (3) shows exactly why the exceptional factor at 2 and the Möbius derivative cannot be treated as two independent savings.

