# Prime-power phase error in the actual signed triangle

**Status:** Paper-level. Applies to smooth window components and to a specified mesoscopic frequency sector of the real Goldbach triangle; not a full proof or a Lean result. Builds on TriangleInverse_SignedDilation_20261214.md.

Let \(w\in C^\infty_c((0,1))\), with support in a fixed \([a,b]\subset(0,1)\). Let \(X^\varepsilon\le H\le X^{1/3}\), with a fixed \(0<\varepsilon<1/3\); work on \(I=[H/X,2H/X]\) (or any subinterval) and \(Y=X/(4H)\). Define
\[
 F_w(\theta)=\sum_n(\Lambda(n)-1)w(n/X)e(n\theta),\qquad
 Q_w(\theta)=\sum_{m\ge2,\ p>Y}\log p\,w(mp/X)e(mp\theta).
\]
For large \(X\) the support of \(F_w\) is above \(Y\). The exact divisor identity and Poisson estimate from the signed dilation note imply
\[
 R_w:=F_w+Q_w=-\sum_{m\ge2}\sum_{k\ge2,\ p^k>Y}
       \log p\,w(mp^k/X)e(mp^k\theta)
       +O_{A,w}\!\left(X\log(2X)(1+H)^{-A}\right).
\]
The \(m=1\) powers cancel against those already in \(F_w\); \(-1\) contributes only rapid Poisson error here. All thresholds are exact, including on primes and prime powers. The support of \(Q_w\) is disjoint from that of the displayed power sum: if distinct prime bases divide a number through factors \(>Y\), its size exceeds \(Y^2>X\); the same-base case would require \(p^2\le X\) for \(p>Y>\sqrt X\). This orthogonality is in the full-circle conjugated product only, not the signed triangle.

## 1. Initial estimate on powers

For fixed \(m,k\ge2\), ordered frequencies \(mp^k\) appearing in the window have spacing \(\gg_a X^{1-1/k}m^{1/k}\) by the mean value theorem, and the squared coefficients sum to \(\ll_w (X/m)^{1/k}\log X/k\) by Chebyshev. A smooth majorant for \(I\), expanded as a double sum, has Schur row bound \(\ll H/X+1/\mathrm{spacing}\), because the majorant Fourier coefficients have decay \((H/X)(1+(H/X)|n-n'|)^{-2}\). Minkowski over \(m\ll H\) gives, for the exponent-\(k\) contribution \(E_k\),
\[
 \|E_k\|_2^2\ll_w \frac{\log X}{k}
 [X^{-1+1/k}H^{3-1/k}+X^{-1+2/k}H^{2-2/k}].
\]
The constants can be uniform in \(k\); the lower derivative bound from the fixed support is uniform. Relative to the \(k=2\) expressions, both expressions for \(k\ge3\) are smaller by at least \((H/X)^{1/6}\). Since there are at most \(O(\log X)\) exponents, Minkowski gives \(\|\sum_{k\ge3}E_k\|_2^2\ll_w H(\log X)^3(H/X)^{1/6}\) in this sector.

## 2. Sharper bound for squares by changing coordinates

Put \(M=\sqrt H\). Squares with \(p>\sqrt{X/M}\) have \(m\ll M\), so section 1 but summing only these \(m\) gives
\[
 \|E_{2,\mathrm{large}\ p}\|_2^2\ll_w \log X\,[M+H X^{-1/2}M^{3/2}]
 \ll_w \sqrt H\log X.
\]
For the other primes use dyadic blocks \(p\asymp P\) with \(P\) between constant multiples of \(\sqrt{X/H}\) and \(\sqrt{X/M}\). For large \(X\), \(p^2<X/M<aX\), so \(m=1\) does not occur, and Poisson in all \(m\) writes this block as a sum of bumps centered at \(k/p^2\), with absolute envelope
\[
 C_{w,B}\frac{X\log P}{P^2}
 \sum_{p\asymp P}\sum_{k\in\mathbb Z}(1+X|\theta-k/p^2|)^{-B}.
\]
All sums restrict to the actual selected primes; enlarging for counts preserves inequalities.

Write \(U_P\) for the nonnegative double sum in the display. For every \(r\ge1\) and \(\theta\in I\), the number of centers \(k/p^2\) within \(r/X\) is \(O(rP^3/X)\). If \(r\le H/2\), then \(k=O(HP^2/X)\), and for each \(k\), differentiating \(k/p^2\) gives \(O(1+rP/H)\) integers \(p\). Here \(HP^2/X\gg1\) and \(P/H\gg1\) since \(H\le X^{1/3}\). If \(r>H/2\), simply count \(O(1+rP^2/X)\) integers \(k\) per \(p\), and \(rP^2/X\gg1\). Summing over dyadic \(r\) shows \(\sup_I U_P\ll P^3/X\).

For fixed \(p\), centers of spacing \(1/p^2\) within distance \(r/X\) of \(I\) number \(O(1+(H+r)P^2/X)\). The integral of each bump on \(I\) is \(\ll_B X^{-1}(1+X\operatorname{dist}(k/p^2,I))^{-B+1}\). Summing the distance tails and using \(\#\{p\asymp P\}\ll P/\log P\) gives \(\int_I U_P\ll HP^3/(X^2\log P)\). Therefore
\[
 \|E_{2,P}\|_2^2\ll
 \left(\frac{X\log P}{P^2}\right)^2
 \left(\sup_I U_P\right)\int_I U_P
 \ll_w HP^2\log P/X.
\]
Minkowski over dyadic \(P\) is a geometric sum dominated by \(P\asymp\sqrt{X/M}\), giving \(\|E_{2,\mathrm{small}\ p}\|_2^2\ll_w H\log X/M\).
Thus the two square ranges together cost \(O_w(\sqrt H\log X)\).

## 3. The signed triangle gain, and what remains

Combining the estimates and taking \(A\) large depending on \(\varepsilon\), we have
\[
 \|R_w\|_2^2\ll_{w,\varepsilon} H\log X
       [H^{-1/2}+(\log X)^2(H/X)^{1/6}].
\]
For two fixed windows \(w_i\), the ordinary-RH classical local quadratic estimate gives \(\|F_{w_i}\|_2^2\ll H\log^2X\), hence also \(\|Q_{w_i}\|_2^2\ll H\log^2X\). The smooth variant follows by convolving the hard-truncated transform with the Fourier transform of the window, whose \(L^1\) norm is bounded and whose tails outside distances \(\gg H/X\) are rapidly decaying. The actual signed triangle kernel is \(K_N(\theta)=\sum_{s\le N}e(-s\theta)\), which satisfies \(|K_N|\ll X/H\) on \(I\). In the exact substitution
\[
 F_{w_1}F_{w_2}=Q_{w_1}Q_{w_2}
       -Q_{w_1}R_{w_2}-Q_{w_2}R_{w_1}+R_{w_1}R_{w_2},
\]
the two true cross terms on a shell cost
\[
 O_{w_i,\varepsilon}\!\left(X(\log X)^{3/2}
       [H^{-1/4}+\log X\,(H/X)^{1/12}]\right)
\]
by Cauchy–Schwarz; the error-square product is bounded by \(O(X/H)\) times the product of the two error norms. Summing all dyadic shells in \(X^\varepsilon\le H\le X^{1/3}\) makes the cross and square terms together \(O_{w_i,\varepsilon}(X\log^2 X)\) (in fact polynomially smaller than \(X\) up to logs). Negative frequency shells follow by conjugation for real windows. This statement applies to each fixed smooth-windowed signed triangle component, uniformly in its \(N\); no absolute value was put on the principal product.

The term \(\int_I K_N Q_{w_1}Q_{w_2}\) remains entirely present. It is not a conjugate Gram product; disjoint support with the error gives no exact cancellation of the signed sum. This argument does not cover \(H>X^{1/3}\), windows approaching the endpoints with \(X\)-dependent derivatives, or the hard cutoff reconstruction. Those issues and signed cancellation in the product of the two prime transfer channels are necessary for any theorem on the frozen original statement.

**Removing the continuous term of the principal channels.** One may replace the sharp long cutoff by \(\eta(d/Y)\), with a fixed smooth \(\eta\) vanishing up to \(1/2\) and equal to \(1\) above \(1\). Everything removed is still at \(d\le Y\); the power and overlap bounds above are unchanged since \(m\ll H\), \(p^k\gg X/H\), and the factor \(\eta(p^k/Y)\) does not depend on \(m\). The continuous counterpart of the \(m\)-th prime channel is then
\[
 C_m(\theta)=\int_0^\infty w(mt/X)\eta(t/Y)e(mt\theta)\,dt
 =\frac Xm\int_0^\infty w(u)\eta(Xu/(mY))e(Xu\theta)\,du.
\]
Whenever the \(\eta\) factor is in transition on \(\operatorname{supp}w\), \(mY/X\) is bounded above and below by positive constants depending only on the window. The \(u\)-derivative norms are therefore uniformly bounded. Integration by parts and \(m\ll H\) yield \(\sum_m C_m=O_{w,A}(X\log(2H)(1+H)^{-A})\). Consequently the principal transfer product can be centered continuously without adding any hard-cutoff boundary term. This is only a normalization: the signed correlation of the two centered transfer sums is still unknown.

