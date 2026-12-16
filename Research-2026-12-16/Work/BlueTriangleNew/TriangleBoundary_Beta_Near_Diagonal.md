# Hard Beta representation: independently controlled same-sign near-diagonal slice

Paper-level supplement to TriangleBoundary_HardBetaFormula.md. This estimates a subset of that exact kernel, not one taken from a different hard Fourier representation. It uses ordinary RH plus standard zeta unit-height zero counts. No result for separated comparable shells is claimed.

On RH put rho=1/2+i gamma. The hard formula in question uses t=N+theta and H comparable to N, with zero-pair terms
t^(rho+rho') Gamma(rho) Gamma(rho') / Gamma(1+rho+rho') times w(gamma/H) w(gamma'/H).
The cutoff weights are bounded and compactly supported as in the base formula. Suppose gamma,gamma' have the same sign and set B to the dyadic size of max(|gamma|,|gamma'|), B>=2. Restrict to
||gamma|-|gamma'|| <= sqrt(B)/log(2B).
On this slice, gamma and gamma' are comparable and |gamma+gamma'| comparable to B; Stirling gives absolute term O(N B^(-3/2)) since the Gamma exponential factors cancel for equal signs. There are O(B log B) choices of the first zero with multiplicity. For each that lies in the shell, at most O((1+sqrt(B)/log(2B))*log(2B)) choices of the other zero occur, using the local unit-length zero count. Thus the absolute contribution in a dyadic shell is
O(N (1+sqrt(B)/log(2B)) B^(-1/2) log²(2B)) = O(N log(2B)).
Summation over shells B<<H gives O(N log²N), including both same-sign orientations; bounded zero heights are harmless. More generally replace the width by any sequence Δ_B with sum_B ((1+Δ_B)/sqrt(B))log²(2B)<<log²N, even for small intervals centered at other comparable ratios.

Connection to the exact discrete fibers is only geometric, not a claimed equality of subsets. In the continuous Beta integrand the logarithmic-phase saddle is at u=gamma/(gamma+gamma') and hence the continuous difference of the two additive labels is t*(gamma-gamma')/(gamma+gamma'). This mirrors the integer common discriminant label d=x-(N-y), so near-equal zero heights focus toward near-equal additive labels. However the stationary-point width and the hard arithmetic fibers differ; this zero-domain estimate does NOT imply an independent bound for an arbitrary hard d-window, nor cancellation among the remaining comparable zero shells.

