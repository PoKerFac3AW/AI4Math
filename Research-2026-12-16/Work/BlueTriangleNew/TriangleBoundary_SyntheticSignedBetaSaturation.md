# Internal test: real signed Beta saturation under a zero-density-only model

This is a limitation theorem for spectral arguments, NOT a construction of zeta zeros, NOT a lower bound for the actual centered Goldbach triangle, and NOT a claim of progress on the true arithmetic cancellation. In particular it improves the earlier synthetic test in one precise way: it saturates the **full real signed Gamma/Beta sum**, not merely the positive pair-energy surrogate. Its mixed Gamma phase is the exact Gamma phase through Stirling with controlled error.

Let K,w be as in the hard Beta note and H comparable to t. For every sufficiently large t there is a conjugation-symmetric synthetic set of heights, with positive counting function
\[
 {\cal N}(x) = M(x)+O(\log(2x)),\qquad
 M(x)=\frac{x}{2\pi}\log\!\left(\frac{x}{2\pi e}\right)
\]
at all sufficiently large x (the O constant uniform in t), for which the real signed sum
\[
 \sum_{\gamma,\gamma'} w(\gamma/H)w(\gamma'/H)
 \frac{\Gamma(1/2+i\gamma)\Gamma(1/2+i\gamma')}
 {\Gamma(2+i(\gamma+\gamma'))}t^{1+i(\gamma+\gamma')}
 \gg t\log^3 t.
\]
All symbols γ here refer to the synthetic set. The construction may depend on t. The same absolute height decay as in the companion note makes this sum well defined.

## The randomized construction with deterministic counting

Fix constants 0<c1<c2<1, and choose a nonnegative smooth cutoff χ(x) supported on t^c1≤x≤t^c2, equal to 1 on a smaller logarithmic band of positive length proportional to log t. It can be taken smooth as a function of (log x)/log t. Fix α=log(t/2), Δ=2π/α and the lattice αx ∈ π/4+2πZ. In each integer unit bin [j,j+1) above a fixed large basepoint put exactly
\[
 m_j=\lfloor M(j+1)\rfloor-\lfloor M(j)\rfloor
\]
points; bins are independent. With probability χ(j), choose m_j uniformly without replacement from the lattice points there. The available number K_j=Δ^{-1}+O(1) exceeds m_j, because on that band M'(j)≤(c2+o(1))α/(2π). With complementary probability use m_j independent uniform points in the unit bin. For finitely many bins below the basepoint one may put no points. Reflect the positive heights to the negative ones. The counting law follows immediately at unit endpoints and inside bins from m_j=O(log(2+j)), regardless of the random choice.

Let ρ(x)=M'(x), extended to be zero below the fixed basepoint and smoothed over O(1) there if convenient. The expected positive height measure agrees up to an error of bounded absolute mass per unit bin with the following sum of smooth components:
\[
 d\mu(x)=\Delta\chi(x)\rho(x)\sum_{\alpha \ell\in\pi/4+2\pi\mathbb Z}\delta_\ell(dx)
          +(1-\chi(x))\rho(x)\,dx.
\]
Indeed the comb occupancy at any site is χ(j)m_j/K_j; it differs from χ(x)Δρ(x) by O(1/log t) uniformly on the band, and there are O(log t) sites per bin. The continuous density differs by O(1) per bin pointwise, since m_j=ρ(j)+O(1); replacing χ(j) by χ(x) is harmless by its uniform slow derivative.

For distinct bins, the expected quadratic sum is exactly the product of the expected measures. The discrepancy between this product and the quadratic sum from same-bin pairs is O(t∑_j (1+j)^(-3/2)log²(2+j))=O(t) in absolute value, by the Gamma modulus and m_j bounds. Opposite-sign contributions are also O(t), by the exponential factor in the companion note. Thus only the positive-positive quadratic form of μ plus its conjugate are needed.

For the replacement error just used, the signed Hankel block bound extends verbatim to signed measures with total variation per unit interval ≤D_A in the shell of size A (whether atomic or continuous), because the weighted Fourier L² Schur step uses only this bound and the total mass O(A D_A). For sizes A≤B the bound becomes
\(O(t\sqrt{A/B} D_A D_B)\), with Schwartz decay at sizes above H. For one error measure, take D_A=O(1) rather than O(log(2A)); summing dyadic shells is O(t log² t). Hence the smooth replacements are valid for the real signed total with this error, not just for an energy estimate.

## The true complex phase and why the lattice offset is essential

For positive x,y above the basepoint put v=x+y. Uniform Stirling, with differentiable amplitudes on dyadic rectangles, gives the kernel as
\[
 t\sqrt{2\pi}\,v^{-3/2} w(x/H)w(y/H)
  \exp\!\left(-3\pi i/4+i v\alpha+i\Psi(x,y)\right)
  \{1+O(x^{-1}+y^{-1})\},
\quad
 \Psi=x\log(2x/v)+y\log(2y/v).
\]
Derivatives of the symbol remainder follow from differentiated Stirling. For a comb-comb pair, exp(ivα)=i exactly. The ordinary unshifted lattice would instead give 1, making the leading same-sign term imaginary after stationary phase; that term would disappear when conjugate heights are included. This offset is required to saturate the real signed statistic.

## Continuous cross terms and nonzero comb aliases

For continuous × continuous, insert a smooth dyadic tensor partition in x,y and integrate in the larger variable. Its phase derivative is log(tx/v) or log(ty/v), whichever uses the larger coordinate; these have modulus at least log(t/2)-O(1), and higher derivatives are controlled by that variable's scale. Rescaling the larger dyadic box to unit length and repeated integrations by parts give an arbitrary inverse power of its length times log t. Summing the differentiated product of densities and amplitudes gives O(t).

For comb × continuous, the comb coordinate is ≤t^c2. In the continuous variable y the derivative log(ty/(x+y)) is at least (1-c2)log t-O(1) for y≥the fixed basepoint, and higher derivatives cost inverse powers of its y-scale. Repeated integration by parts in y gives O(t) after dyadic counting of the comb. In detail, before that saving the count/size of the dyadic rectangle is O(t A B max(A,B)^(-3/2)log(2A)log(2B)) when x has size A, y has size B. Multiplication by B^(-3) suffices: for B≤A the B-sum is bounded after the logarithmic factor and the A-sum costs A^(-1/2)log(2A); for B≥A it decays still faster. Gamma remainders can be kept in the differentiated amplitudes for both cross terms.

For comb × comb, apply two-variable Poisson summation on the shifted lattice with mesh Δ. On the full comb support,
\[
 \partial_x\Psi=\log(2x/(x+y)),\quad
 \partial_y\Psi=\log(2y/(x+y)),
\]
whose absolute values are at most (c2-c1)log t+O(1). In a nonzero alias coordinate k the derivative after subtracting kα is therefore ≫(1+|k|)log t. Smooth dyadic localization gives derivatives at each coordinate's own scale. Repeated integrations by parts in each nonzero alias coordinate yield arbitrary inverse powers of its scale times (1+|k|)log t; derivatives with respect to the other coordinate satisfy the same symbol scaling on dyadic rectangles. This bounds the absolute sum of all nonzero aliases by o(t), since both scales are ≥t^c1 up to fixed constants. The lattice shift can add unit factors to these aliases, which do not affect the bound. The full continuous zero alias, not merely isolated diagonal rectangles, remains.

## Real positive stationary main term

In the zero alias use v=x+y, u=(x-y)/v; the Jacobian is v/2 and
\[
 \Psi=v\,\Phi(u),\qquad
 \Phi(u)=\tfrac12[(1+u)\log(1+u)+(1-u)\log(1-u)] .
\]
The only stationary point in u is 0 with Φ''(0)=1. Away from a fixed neighborhood of u=0, integrate by parts in the smaller of x,y (there its phase derivative has absolute value bounded below); dyadic symbol bounds and x,y≥t^c1 give a negligible term. On a fixed compact u-neighborhood of 0, the smooth amplitude and its derivatives grow at most O(log² v), so uniform stationary phase gives the leading factor exp(iπ/4)sqrt(2π/v) and error O(v^(-3/2)log² v) before the prefactor. The Gamma symbol may be replaced by 1 here, the O(1/min(x,y)) error being negligible by the absolute dyadic estimate (even on the whole comb support). The exp(iπ/4) cancels the remaining phase exp(-iπ/4), which included the factor i from the shifted comb. The positive-positive main term is consequently
\[
 \pi t\int_0^\infty
       \chi(v/2)^2 w(v/(2H))^2 \rho(v/2)^2\,\frac{dv}{v}.
\]
It is real positive, and ≍t log³ t: along the chosen band w→1, ρ is ≍log t, and its length in log v is ≍log t. Errors from the stationary expansion integrated over v≥t^c1 are o(t) with logarithmic factors. Both signs of zero heights therefore reinforce the main real term. This calculation treated cross-shell contributions via the full continuous integral; no truncation to independent same-shell squares was used.

Counting, replacement, and gamma errors total O(t log² t). Thus the real expectation is bounded below by c t log³ t, so at least one deterministic outcome attains the claimed order. This excludes any uniform theorem of order t log² t that uses only the usual Riemann–von Mangoldt density, conjugation, the critical-line real part, and the explicit Gamma phase, without a genuinely zeta-specific constraint on height positions. It does not constrain the actual zeta zero configuration beyond identifying what such an argument would miss.

