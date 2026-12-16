# Sharp logarithmic distribution for exact-weight dilations

Unconditional paper proof for the coefficients in lane1/ExactWeightDilation.md. This bounds all common rescalings while removing an entire range of mixed terms algebraically at fixed K. It does not bound the surviving off-diagonal signed form. In particular the coefficient estimate here is not an induction in the triangle cutoff.

Let \(R\to\infty,\ l=\log R\), and let F be fixed real smooth on the nonnegative line, one on \([0,\delta]\), zero from 1 onward, \(0<\delta<1\). Put
\[
 \lambda_d=\mu(d)F(\log d/l),\quad z_n=\sum_{d\mid n}\lambda_d,\quad
 a_n=\chi(n/D)z_n,\qquad 0\le\chi\le1
\]
with the same smooth cutoff as in ExactWeightDilation. In particular \(z_1=1\), and \(z_n=0\) whenever \(1<n\) and \(\operatorname{rad}(n)\le R^\delta\). The following **hard cutoff** formula holds for every fixed \(y\ge0\):
\[
 \lim_{R\to\infty}\sum_{2\le n\le R^y}\frac{z_n^2}{n}
   =\int_0^1 (y-x)_+ |F'(x)|^2\,dx .                               \tag{1}
\]
The convergence is uniform for y on compact intervals, by monotonicity and continuity of the limit. By polarization the corresponding bilinear formula replaces \(|F'|^2\) by \(F'G'\) for two real profiles with the same constant 1 near zero. Thus, for disjoint derivative intervals, the signed inner products tend to zero on **every** fixed logarithmic interval. The latter statement concerns the coefficients, not their pairing against arbitrary oscillatory arithmetic inputs.

## 1. Selberg transform at the actual scale

Fix \(c>0\), put \(\sigma=1+c/l\), \(J(r)=r^\sigma\prod_{p\mid r}(1-p^{-\sigma})\), and \(y_r=\sum_{r\mid d}\lambda_d d^{-\sigma}\). By absolute convergence and \(\sum_{r\mid n}J(r)=n^\sigma\),
\[
 \sum_{n\ge1} z_n^2 n^{-\sigma}=\zeta(\sigma)\sum_{r\le R}J(r)y_r^2.
\]
For nonsquarefree r, \(y_r=0\). For squarefree \(r\le R\) and \(x=\log r/l\), uniformly,
\[
 lJ(r)y_r/\mu(r)= cF(x)-F'(x)+o(1).                                \tag{2}
\]
Indeed extend F smoothly and compactly to the real line, and use the convention \(F(u)=(2\pi)^{-1}\int\widehat F(t)e^{itu}dt\). Inverting F in the sum over \(d=rj\), with \((j,r)=1\), gives the left side as the inverse Fourier integral at x with multiplier
\[
 \frac{l}{\zeta(\sigma-it/l)}
 \prod_{p\mid r}\frac{1-p^{-\sigma}}{1-p^{-\sigma+it/l}} .
\]
The product has modulus at most one. For t in a fixed compact set it tends uniformly to one: the sum of the deviations of the factors from one is bounded by
\((|t|/l)\sum_{p\mid r}\log p/(p-1)=o(1)\),
by bounding \(p\le l\) by the full integer sum \(O(\log^2(2l))\), and larger primes using \(\sum_{p\mid r}\log p\le l\). The zeta multiplier tends to \(c-it\) by the simple pole at 1. For \(|t|\le c_0 l\) with a sufficiently small fixed \(c_0\), the same Laurent expansion bounds it by \(O_c(1+|t|)\); elsewhere the absolutely convergent reciprocal series bounds it by \(l\zeta(\sigma)=O_c(l^2)\), harmless against the Schwartz tail. This proves (2) without an estimate on a critical-line reciprocal moment.

Under the probability law \(n^{-\sigma}/\zeta(\sigma)\), the radical has law \(\mu(r)^2/(\zeta(\sigma)J(r))\) by geometric summation. Integral comparison gives \(\log n/l\) converging in distribution to the density \(ce^{-cx}\) on \(x\ge0\), and
\[
 \mathbb E\log(n/\operatorname{rad}n)
  =\sum_p (\log p)\,p^{-2\sigma}/(1-p^{-\sigma})=O(1).
\]
Thus \(\log(\operatorname{rad}n)/l\) has the same limit. Substituting (2) and using \(\zeta(\sigma)/l\to1/c\), we get
\[
 \lim\sum_n z_n^2 n^{-1-c/l}
   =\frac1c\int_0^1e^{-cx}(cF-F')^2 dx
   = 1+\frac1c\int_0^1e^{-cx}|F'|^2dx .
\]
The 1 is exactly the boundary term \(F(0)^2\), also the contribution of \(n=1\).

## 2. Recovering the hard cutoff

The positive measures \(\nu_R=\sum_{n\ge2} z_n^2 n^{-1}\delta_{\log n/l}\) therefore have Laplace transforms converging for every \(c>0\) to those of the density \(u\mapsto\int_0^u |F'(x)|^2dx\). For an elementary justification, weight the measures by \(e^{-u}\) and push forward by \(e^{-u}\) to \([0,1]\). All moments including degree zero converge by taking \(c=1,2,\dots\); polynomial approximation and bounded total mass give weak convergence. Undoing the bounded weight on \([0,y]\) is legitimate because the limiting density has no atom at either endpoint. This proves (1).

## 3. Consequences on the true mixed product

Assume the original frequency hypotheses with an independent fixed \(\epsilon>0\):
\(K^\epsilon\le |m|\le V,\ RV^2\le K^{1-\epsilon},\ D=8RV\).
Suppose \(V\le R^\beta\), \(\beta>0\) fixed. The cost in the diagonal estimate (5) of EqualDilationContraction is at most
\[
 \int_\delta^1 (1+\beta-x)|F'(x)|^2dx+o(1).
\]
Its infimum within the stated profiles is \(1/\log((1+\beta-\delta)/\beta)\). Indeed Cauchy gives a lower bound for this integral using \(\int_\delta^1-F'=1\); conversely take \(-F'\) proportional to \(1/(1+\beta-x)\) times a smooth cutoff compactly inside \((\delta,1)\) tending to one there, normalized to integral one. Choose a single sufficiently close profile **before** letting K tend to infinity.

For example \(\delta=1/2,\ \beta=.01\) give \(1/\log 51<.255\). A fixed profile yields
\[
 \sum_{n\ge2} a_n^2/n < .26
\]
for all large K. In the exact fixed-K identity for \(B(K,K)\), only \(d,e\) with **both** radicals above \(\sqrt R\) remain (after solving away \(d=1,e=1\) in the two linear identities). Every term having either smaller radical has coefficient exactly zero. The normalized diagonal contribution is at most .26 times the largest \(|B(K/d,K/d)|/(K/d)\) among the surviving indices, with the same b and h. This is already valid with \(R=K^{.9},\ V=K^{.009},\ \epsilon=.001\). There is no claim that those smaller inputs satisfy the starting frequency restriction.

A further fixed-K cancellation is available with headroom: replace D by \(8RPV\) where \(P\ge1,\ RPV^2\le K^{1-\epsilon},\ PV\le R^\beta\). The same cost bound applies. For each \(2\le u\le P\), uniformly,
\[
 \sum_{u\mid d}a_d S_m(K/d)
 =\sum_{r\le R}\lambda_r\sum_{[u,r]\mid d}\chi(d/D) S_m(K/d)
 =O_A(K^{-A})
\]
by the source identity with level RP, since the least common multiple is at most RP. Therefore for any \(W\le P\) one may also impose \((de,W)=1\) in the double sum by inclusion-exclusion on each side, changing it by \(O_A(K^{-A})\) for polynomially bounded frequency-profile mass. This bound on the discarded mixed terms is joint with their own equal-dilation terms: the removed off-diagonal is the negative of the removed diagonal up to that error. The remaining independent large, rough dilations are not a single common-modulus cofactor problem.

## 4. Wider power range

For every \(0<\delta<1\), strict contraction is available whenever
\[
 0<\beta<\frac{1-\delta}{e-1}.
\]
Indeed the derived infimum is then strictly below one. For a desired exponent \(0<\nu<1/(e+1)\), choose \(\delta>0\) sufficiently small and then \(\nu/(1-2\nu)<\beta<(1-\delta)/(e-1)\). Take \(V=K^\nu,\ R=K^r\) where \(\nu/\beta<r<1-2\nu\). Choosing \(0<\epsilon<\min(\nu,1-r-2\nu)\) verifies every frequency and truncation inequality. Constants and the chosen fixed profile can depend on \(\nu\); no endpoint or uniformity as \(\nu\uparrow1/(e+1)\) is claimed.

For concrete parameters take \(\delta=.1,\ \beta=.4,\ R=K^{.55},\ V=K^{.22},\ \epsilon=.005\). Then \(RV^2=K^{.99}\), and \(1/\log(1.3/.4)=1/\log(3.25)<.849\). A sufficiently close fixed smooth taper gives cost below .86 for all sufficiently large K; only pairs with both radicals exceeding \(K^{.055}\) survive. Frequencies as high as \(K^{.22}\) are included. In the headroom version, one can instead take \(P=K^{.004},\ V=K^{.216}\) with the same R and \(\epsilon\), since \(PV=K^{.22}\) and \(RPV^2=K^{.986}\). This extends the contraction estimate, not the scope of a proof of the off-diagonal bound.
