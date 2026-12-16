# One integer increment per shell suffices: exact deconvolution to the required tolerance

Supplement to PhysicalPackets.md, same RH input, supports, smooth partition and notation. This argument goes beyond merely bounding all continuous sublengths. It leaves only one genuine integer increment per height T in the main bilinear form. No extra pair-correlation estimate is assumed.

For a tile define λ=(c+d)/N, h=floor(N/(16T)), W=NM/T and
 m_λ=(1/h)∫_0^h exp(iλv)dv.
Here 0<λh<1/2 throughout for N large, since c+d≤(4+o(1))T. Hence |m_λ|≥cos(1/2)>0. In PhysicalPackets (3), replace each transformed zero sum Z_c(x,v) by
 Z_c^*(x,v)=− a exp(icv/a)/(sqrt x m_λ h)
             sum_{n≥0} (ψ(n+h)−ψ(n)−h) ∫_n^{n+1} φ(t)dt.                  (A)
Use the analogous b,y,d formula for the other side, with the **same** λ and h. Keep the original Fourier coefficients of the demodulated gamma multiplier. As in PhysicalPackets the integrals are restricted to |v|,|v'|≤M/200. Denote the resulting bilinear box by B_z^*. Then
 sum_{T,U,z} |B_z−B_z^*| ≪ 1                                               (B)
over the whole retained middle range. Thus replacing these terms in the actual triangle costs only O(N), *in addition to* the original O(N log² N) Mellin reduction error. This does not assert that B_z^* itself is small.

## Proof of the replacement

Almost everywhere on [n,n+1), Δ_h E(t) equals the increment in (A), since h is an integer. Fubini on the compact test therefore gives
 h^{-1}∫φ(t)Δ_h E(t)dt = ∫(A_hφ)(s)dE(s),
 A_hφ(s)=h^{-1}∫_0^h φ(s−v)dv.
Write φ(s)=exp(−iλs) p(s), and note that
 r(s)=A_hφ(s)−m_λ φ(s)
     = exp(−iλs) h^{-1}∫_0^h exp(iλv) [p(s−v)−p(s)]dv.
The sign is essential: the phase in the scalar m_λ is positive. For each l≤3, the l-th derivative of the new demodulated envelope is
 O((1+|v₀|)^C (h/W) W^(−l)),
where v₀ denotes the original test shift, not the integration variable. This follows by the mean value theorem and the smooth derivative bounds for p through order four used in PhysicalPackets §3. Its support is enlarged by at most h≪W; all previous ranges still hold with room. The same bounds through order two apply to the demodulated h r', since hλ is bounded. Dividing by sqrt Ω costs only another fixed polynomial in 1+|v₀|, also after the support enlargement.

Consequently the identity (4) and Gram estimate of PhysicalPackets, applied to r in place of φ, give
 (sum_{cells of z}|Z_c−Z_c^*|²)^(1/2)
    ≪ (1+|v₀|)^C (h/W) sqrt(a A_z/h) + negligible,
and the analogous estimate with b,C_z. Here the explicit smooth correction in (3) can be made negligible to any power of T as there. The same product expansion and Fourier integration as before give
 |B_z−B_z^*| ≪ (h/W) sqrt(A_z C_z)/N + O(T^(-4)).
From (5) there, h/W≪1/sqrt U, so the sum over z is
 ≪ log²(2T)/sqrt T + O(M T^(-4)).
There are O(log(2T)) possible dyadic U even without the lower ratio cut. The remaining sum over dyadic T converges. This proves (B) including all cross terms.

## Discrete location rule

Define
 A_z^*=(1/h) sum_{N/200≤n≤11N} (1+((n−(N−zW))/W)²)^(-2) (ψ(n+h)−ψ(n)−h)²
and C_z^* by replacing the summation bounds with Y₀/200≤n≤11Y₀ and the center with zW. All indices are integers. The Bessel argument for φ alone, applied to the piecewise constant Δ_h E and using comparability of the weights across a unit cell, proves
 |B_z^*| ≪ sqrt(A_z^* C_z^*)/N.
Accordingly the actual boxes B_z with sqrt(A_z^* C_z^*)≤W L sqrt(T/U) are removable at the required total tolerance, by (B). Now both total energy bounds follow directly from the stage-2 BlueGrid.RH_all_D at the single integer h, with no intermediate lengths in the test. The sqrt overlap of the heavier boxes is not controlled more sharply by this argument. In particular (A) is a weighted transform of all prime powers in a window, not a pointwise evaluation at the arithmetic center.

