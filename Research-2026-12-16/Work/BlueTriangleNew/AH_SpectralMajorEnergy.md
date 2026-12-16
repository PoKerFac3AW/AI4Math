# Near-square-root rational arcs in the real height spectrum

Assume Dirichlet GRH. Use the notation and actual Y of AH_SpectralContinuous; .59≤x≤.72, η≤.006, δ<η/4 all fixed as there. Let
    S(α)=E_w Y(t) conjugate(χ(t)) α^(−it)
with χ(t) the unit functional-equation phase. For any fixed 0≤γ≤.10 put
    B_* = T^(1/2−4η−γ/2−δ),
    𝒜 = {T^−δ≤α≤T^δ : |α−a/b|≤T^(−1+γ)
           for some positive coprime a,b with b≤B_*}.
Then

                   T ∫_𝒜 |S(α)|² dα/α ≪ T^(−η).                       (1)

This improves the denominator range substantially over Continuous §4. Width T^−1 is allowed (γ=0). First fix the box; one may take η arbitrarily small in the box design, not as a moving parameter inside the proof. Neither this estimate nor a union over fixed γ is a bound on the full complementary energy.

## 1. Stationary phase and common-arc averaging

Use the signed stationary transform of Continuous §1; at the ENERGY scale use Stirling's leading term and its first smooth 1/T correction inside stationary phase, not a crude O(1/T) bound before oscillation. Equivalently Stirling to two orders and uniform stationary phase through the main term give O(T^−3/2) per coefficient for the error, as all phases have X/T in a fixed compact neighbourhood of support or are nonstationary. Their absolute sum costs O(T^(.5+.020+δ/2+o(1))), giving negligible energy even on the entire log band. The stationary main term has coefficient
    √α/(TN) · k(D) · e(−αpD/N)
times the original smooth weights and log factors. All log losses are allowed in T^o(1).

Work in dyadic boxes b≈B, α≈U, N≈R, p≈P, D≈D₀. Then a≈BU and
    T^−δ≪U≪T^δ,  R≪T^(13η/4),   T^.28≪P≪T^.41,
    D₀≫T^.59,   PD₀≍TR/U.
Sum the energy over arcs, an upper bound regardless of overlaps. For each arc set
    α=a/b+U v/T,   |v|≤H=max(1,T^γ/U).
The energy measure T dα/α is comparable to dv. The additive phase splits into
    e(−a pD/(bN)) e(−v y),       y=U pD/(TN)≍1.

Fix h=(a,N), l=(D,b), D=l d, M=bN/(lh), z=a/h. Thus z is a unit modulo M, and (d,bN)=1 with k(D)=k(l)k(d), as in Continuous. Retain all other exterior restrictions. The first exponential is e(−z p d/M). The d length is Z=D₀/l≫T^.09. The prefactor after extracting PZ is ≪T^o(1)/(l√U). All sums below are normalized by the corresponding lengths, not by the number of surviving integers.

Separate smooth weights in scaled p,d coordinates on their dyadic boxes, retaining a fixed compact smooth cutoff F(y) equal to one on the enlarged boxes in the oscillating factor F(y)e(−vy). The Fourier series coefficients for the other weights may depend on a,N,l,b,v, but have a uniform rapidly summable majorant: both α/U and X/T=αpD/(TN) are bounded on the contributing boxes, and no v derivative of the other weights is needed. Hence for each Fourier index these coefficients can be bounded OUTSIDE the character sum, before squaring and applying orthogonality. The remaining leaf sequences are independent of a at given b,N,h,l and v. Smooth leaf cutoffs may be chosen on fixed enlargements; the arithmetic masks are retained exactly. All dyadic and Fourier summations cost only T^o(1).

## 2. Plancherel in the real residual

For any character ψ modulo M let the normalized separated product at real Mellin frequency τ be
    A_ψ(τ)= (P^−1 ∑_p ψ(p) w_p(p/P) p^(iτ))
           (Z^−1 ∑_{(d,bN)=1} k(d) ψ(d) w_d(d/Z) d^(iτ)),
where w_p includes the logarithmic prime test. At |τ|≤H T^ν with arbitrarily small fixed ν>0, the d factor is ≪Z^−1/2 T^o(1) by the reciprocal Euler calculation of Continuous §4. For a nonprincipal ψ the prime factor is ≪P^−1/2 T^o(1) by GRH and the smooth −L′/L estimate, removing proper powers at that same scale. For the principal character use the trivial T^o(1) bound. These assertions include imprimitive characters; deleting prime divisors of the modulus costs at most fixed log powers on the prime leaf. The L-function estimates are those of LiftTail §4. Dependence on the Fourier indices of the separated smooth cutoffs is polynomial.

Write S_ψ(v) for the normalized twisted product with the factor F(y)e(−vy) inserted. Then

 ∫_{−H}^H |S_ψ(v)|² dv ≪ T^o(1) H/Z × {1/P if ψ nonprincipal, 1 otherwise}.     (2)

Indeed Mellin-invert F(y)e(−vy) against the product above with the unit phase for the constant scaling in y. For |τ|>HT^ν, repeated integration by parts in log y gives arbitrary power savings uniformly in |v|≤H. On the truncated τ range the operator with kernel ∫F(y)e(−vy)y^(−iτ)dy/y is bounded from L²(dτ) to L²(dv) by ordinary Plancherel first in log y and then in y, since F is fixed compactly supported away from zero. This costs H T^ν in squared norm, not H². Choose ν arbitrarily small. The same bound H/Z applies with the prime replaced by a single fixed p, omitting its normalization 1/P. Throughout, T^o(1) means a bound by any prescribed positive power with corresponding constants.

## 3. The nonprincipal contribution

For p∤M expand e(−zpd/M) on the units pd modulo M, with coefficients g_ψ satisfying ∑|g_ψ|²=1 by normalized finite Parseval and z-dependence a character of z. Orthogonality as a varies (h fixed, z=a/h) gives
    ∑_a |∑_{ψ≠1} g_ψ ψ(z) S_ψ(v)|²
         ≤ (M+O(BU/h)) ∑_{ψ≠1}|g_ψ|² |S_ψ(v)|²
up to an absolute factor; conjugating ψ(z) makes no difference. Indeed extend to all units in the encountered periods and count at most 1+O(BU/(hM)) periods. No substitution of a mean density for fixed moduli occurs.

For a fixed b,N,h,l this and (2), including the outside normalization, give
    ≪ T^o(1) (M+BU/h) H/(l² U P Z)
    ≪ T^o(1) HB/T · (1/(h l²)+U/(h l R)).
The h,l choices are divisor-bounded. Triangle over N before squaring costs at most R² relative to this uniform bound. Summing b and using U≤T^δ and H≪T^(γ+δ) gives

          ≪ T^o(1) B² R² T^(−1+γ+2δ) ≪ T^(−1.5η+o(1)).              (3)

Only the positive energy upper bound uses triangle; arithmetic signs were retained through the a average.

## 4. Two exceptional terms

For the principal character the coefficient is μ(M)/φ(M), bounded by T^o(1)/M. At fixed a,b, first take L² in v using (2). Per N,l this costs at most
    T^o(1) √(H P/(T R)) · √l h/(B R).
For each h|a there are O(R/h) choices of N divisible by h in the dyadic interval. Sum h|a and l|b, using √l≪√B. The norm is ≪T^o(1)√(HP/(TRB)). Squaring and summing the O(B²U) arcs gives ≪T^o(1) B P T^(−1+γ+δ)/R, which saves at least .03 in the exponent since P≪T^.41 and γ≤.10.

If p|M then p|b since R<P. For each fixed b there are only boundedly many such p. Reduce the phase modulus to M/p; d is still a unit. Expanding on this smaller unit group costs at most √(M/p) in absolute coefficient sum. The single-prime version of (2) with the extra 1/P normalization gives for each N,l an L² norm
    ≪ T^o(1) √(M/p) √(H/Z)/(l√U P)
    ≪ T^o(1) √(BH/T)/P.
Sum N,l trivially, square and sum over the arcs. The result is
    ≪ T^o(1) B³R² T^(−1+γ+δ)/P²,
saving at least .05 by P≫T^.28 and the bound for B. These two estimates and (3) prove (1). Note that retaining the prime pole and the p|b arm is essential once B exceeds the prime scale.

The test is the genuine real-height Fourier transform of w(t/(2πT))Y(t) conjugate(χ(t)), up to normalization. Under the additional strong AH, Microbox forces nonvanishing total energy in the successive limits whereas (1) excludes the displayed arcs. The arcs are not a covering of the band by Dirichlet approximation; their total width relative to a proportional interval may shrink. This leaves a genuine minor-frequency problem rather than a contradiction.
