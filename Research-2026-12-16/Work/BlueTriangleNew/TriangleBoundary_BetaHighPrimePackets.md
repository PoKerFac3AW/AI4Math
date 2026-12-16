# Unconditional prime-sieve control of the highest comparable Beta blocks (RH reduction)

Keep the hypotheses and hard cutoff of TriangleBoundary_HardBetaFormula.md, with H comparable to N. For any fixed 0<κ<2, the sum of all same-sign dyadic Beta blocks with maximum height shell B≥N/log^κ(2N) is O_κ(N log²(2N)). This is a genuine signed subset of the comparable-height remainder; the numerous lower shells are not estimated here. No full-range Montgomery conjecture is used.

## 1. Plane-frequency energy near and far

Use the flat-phase energy of TriangleBoundary_BetaPairEnergyBudget.md, which is equivalent to the Gamma-chirped energy by the bounded Lipschitz multiplier argument. Write L=log(2N) and initially N/L^κ≤B≤C N for a fixed C. Set
\[
 Z_B^{\rm sh}(\xi)=\sum_{B\le\gamma<2B}w(\gamma/H)e^{i\gamma(\log t+\xi)}.
\]
For any j real,
\[
 \int_j^{j+1}|Z_B^{\rm sh}(\xi)|^2\,d\xi\ll B\log^2(2B),
\]
uniformly in j, not deduced by restricting the Lorentzian norm. Indeed majorize the interval by a constant times the Gaussian exp(-(ξ-j-1/2)²). Its inverse transform at δ has modulus ≪exp(-cδ²), independently of the center. Schur with O(log(2B)) zeros per unit interval and the coefficient square sum O(B log(2B)) proves the bound. Consequently the Lorentzian integral on |ξ|>R is O(B log²(2B)/(1+R)), by covering in unit intervals.

For the core it is useful to use a smooth mother packet. Fix χ∈C_c^∞((1/2,3)), χ=1 on [1,2], and set
\[
 Z_B^\chi(\xi)=\sum_{\gamma}\chi(\gamma/B)w(\gamma/H)e^{i\gamma(\log t+\xi)}.
\]
In the full Lorentzian energy, the cross term between inside [B,2B) and its complement inside the mother shell is O(log²(2B)). Fourier inversion gives the kernel πe^{-|γ-γ'|}; for cross pairs at either edge the distance is bounded below by the sum of their distances from the edge. Sum geometric tails in unit bins using the unit density in each, giving O(log²(2B)). The outside-outside energy is nonnegative. Thus it suffices to bound the full mother energy; the same uniform translated unit-window bound just proved applies to it. In particular its Lorentzian tail has the same bound.

## 2. Transfer the core to genuine short prime windows

Let V(v)=e^{-v/2}U(e^v) be the primitive from the hard Beta note. In distributions, Z=(∂_v+1/2)V=Σγ e^{iγv}. With multiplier χ(γ/B)w(γ/H), let K_B be the inverse Fourier transform on v. For B≤CN and H comparable to N, all derivatives of y↦χ(y)w(By/H) are bounded uniformly, so
\[
 |K_B^{(j)}(v)|\ll_{j,M} B^{j+1}(1+B|v|)^{-M}.
\]
The mother packet is Z*K_B at v=log X, X=t e^ξ. To avoid a false absolute summation of the prime expression at large |v|, first split by a smooth physical cutoff equal to one on |v-log X|≤1/2, supported at distance ≤1. In the far part use Z=(∂+1/2)V, derivative of the cutoff and kernel, and V(v)=O(1+v²) away from v=0 with only a locally integrable log near 0; the far part is O_M(B^{-M}(1+log²X)) after increasing the derivative-decay exponent. In the central part v is positive for X large, and
\[
 Z(v)\,dv= e^{-v/2}dU(e^v).
\]
The von Mangoldt explicit formula therefore gives genuine atoms of weight -Λ(n)/sqrt(n) at v=log n, plus a continuous density of size O(sqrt X) on the support; since the kernel has bounded L¹ norm, this continuous contribution is O(sqrt X).

Here is the arithmetic mean-square bound required. For X restricted to [X0,eX0], and for h at most a fixed logarithmic power of X0,
\[
 \int_{X_0}^{eX_0}
   \left(\sum_{|n-X|\le h}\Lambda(n)\right)^2 dX
   \ll X_0(h\log(2X_0)+h^2).
\]
The diagonal is O(X0 h log(2X0)) by Chebyshev and Λ(n)²≤Λ(n)log(4X0). For distinct prime pairs the overlap length of their windows is ≤2h and their gap is ≤2h. Use the Selberg upper bound in a fixed logarithmic small cube (Gallagher, https://doi.org/10.1112/S0025579300016442 , (4)) to bound the Λ-weighted count at a gap d by O(X0 S(d)), where S is the prime-pair singular series. Its total over 1≤d≤2h is O(h) for h≥1/2, by the two-prime case of Gallagher (3), or its elementary Euler product expansion. For h<1/2 there are no distinct pairs. Higher prime powers can be separated from the primes before squaring using (A+B)²≤2A²+2B². Their X-integrated mass is O(h sqrt(X0)) by Chebyshev, and maximum mass O((h+1)log(2X0)) trivially; their square contribution is within the displayed bound. These estimates use only upper sieve bounds, no Hardy–Littlewood asymptotic.

Put h0=X0/B. Decompose the localized log kernel into enlarged additive windows |n-X|≤C 2^j h0, j≥0, with pointwise majorants B*2^(-jM)/sqrt(X0) for the coefficients Λ(n). Minkowski and the preceding short-window bound (with measure dX/X comparable to dX/X0) give a squared L² bound O(B log(2X0)+X0) after summing the geometric factors. To justify tails, for the core below h0 is bounded by a fixed logarithmic power of X0; enlarge the cutoff on h by one further logarithmic factor. For all later dyadic windows use the crude mass O((h+1) log(2X0)) and arbitrary large M; since then 2^j exceeds log(2X0) by a fixed positive power, their entire L² sum is negligible. This gives
\[
 \int_{\log X_0-\log t}^{1+\log X_0-\log t}|Z_B^\chi(\xi)|^2\,d\xi
 \ll B\log(2X_0)+X_0.
\]

## 3. Sum the actual signed upper blocks

Choose 0<c<2−κ and R=c log L. In the core |ξ|≤R, X0∼t e^j≤C N L^c and X0/B≤C L^(κ+c), so the previous estimate holds uniformly. The Lorentzian weights across unit core windows have bounded sum. Combine core and tail:
\[
 E_B/B \ll L+L^{\kappa+c}+\frac{L^2}{1+\log L}+(\log B)^2/B .
\]
There are O(log L) shells from N/L^κ to C N. Since κ+c<2, their total energy divided by B is O(L²). Shells above C N are harmless by Schwartz decay and the earlier unit-density bound. The log-free dyadic gluing bound of the budget note now controls all signed Beta blocks with both heights in the top range.

For blocks straddling the threshold, with one shell below and one above, use the generic block estimate in the budget note, including the geometric factor in their dyadic separation. If the indices of the two shells are j,k≥0 steps from the threshold on opposite sides, the resulting weight is at most C(1+j+k)2^{-(j+k)/2}. The double sum is finite; logarithms for shells bounded by C N cost O(log²(2N)), and larger heights again have the Schwartz tail. Hence these signed blocks also give O(Nlog²(2N)), as asserted.

The useful effect is real but limited: a logarithmically growing number of the highest comparable-height shells is removed using the true prime input. The positive-energy method below N/log^κ N would require cancellation in centered prime intervals longer than the range where this nonnegative prime-pair sieve suffices.
