# Legendre hyperbola: an explicit finite two-zero reduction for the hard centered triangle

Analytic proof assuming only ordinary RH, not a Lean verification. Unlike a continuous frequency saddle approximation, the recurrences below are exact on the integers. The estimate at the end is for the **complement** of a thin band, not a bound on the signed sum left in that band.

Let \(N\ge 10\) be integral, \(R=N+1/2,\ L=\log(2N),\ J=N/L,\ T=N^5\).
The triangle is \(A(N)=\sum_{a,b\ge1,\ a+b\le N}(\Lambda(a)-1)(\Lambda(b)-1)\).
Let \(P_j\) be the Legendre polynomial with \(P_j(1)=1\), \(p_j(x)=P_j(2x/R-1)\).
Use fixed real smooth cutoffs \(w,\theta\) in [0,1], with \(w=1\) on [0,1] and 0 from 2 onwards, and \(\theta=1\) for \(|t|\le1/4\), 0 for \(|t|\ge1/2\). For dyadic \(H=1,2,4,\ldots\) let \(b(s)=w(s)-w(2s)\), so \(\sum_H b(m/H)=1\) for integers \(m\ge1\).

For each nontrivial zero \(\rho=1/2+i\gamma\), counted with multiplicity, put
\[
 a_j(\rho)=\frac{R^\rho}{\rho}\prod_{k=1}^j\frac{\rho-k}{\rho+k},
 \qquad D_m(\rho)=\frac{2m}{\rho+m}a_{m-1}(\rho).
\]
For \(\sigma=1/2+i\gamma'\) define
\[
 C=\frac{(H+|\gamma|)(H+|\gamma'|)}{H^2+|\gamma\gamma'|},\quad
 \tau=H^{-3/8}\sqrt C,\quad
 r(m)=\frac{m^2-\gamma\gamma'}{m^2+|\gamma\gamma'|}.
\]
Then
\[
 A(N)=\frac12\sum_H \sum_{\substack{|\gamma|,|\gamma'|\le T\\C< H^{3/4}}}
 \sum_{m\ge1} (-1)^{m-1} b(m/H)w(m/J)
 \theta(r(m)/\tau)D_m(\rho)D_m(\sigma)+O(NL^2). \tag{1}
\]
Only \(H<4J\) matter. Opposite signs are absent, since \(r=1\) and \(\tau<1\). For balanced ordinates of order H the retained band has relative width \(O(H^{-3/8})\). Keeping the sign **inside** the m-sum matters. No claim about zero spacing beyond the usual unit-interval count is used.

## 1. Exact lift and a squared difference

Take any nonnegative smooth bump of integral one supported on \((-1/8,1/8)\) and translate it to integers \(1\le n\le N\) with masses \(\Lambda(n)-1\), producing f. Every pair of translated bumps lies entirely inside or outside \(x+y\le R\) according to \(a+b\le N\). Let \(c_j=\int_0^R f p_j\); then \(\sum (2j+1)c_j^2=R\int f^2\ll N^2 L\) by Chebyshev and Bessel/Parseval. For \(Vh(x)=\int_0^{R-x}h\),
\[
 Vp_0=R(1-p_1)/2,\quad
 Vp_j=\frac{R(-1)^{j+1}}{2(2j+1)}(p_{j+1}-p_{j-1})\quad(j\ge1).
\]
The second identity follows from the Legendre antiderivative and reflection. Applying this bounded operator to the orthogonal expansion of f proves
\[
 A(N)=\tfrac12 c_0^2-\sum_{j\ge0}(-1)^j c_jc_{j+1}
 =\tfrac12\sum_{m\ge1}(-1)^{m-1}(c_{m-1}-c_m)^2 .
\]
Absolute convergence follows from the stated square sum. Inserting \(w(m/J)\) costs \(O(N^2 L/J)=O(NL^2)\). The difference of polynomials vanishes at R: this kills the otherwise uncontrolled endpoint term of the explicit formula.

## 2. Transfer to zeros without estimating high derivatives pointwise

Write \(F(x)=\int_0^x f\), \(U(x)=\sum_\rho x^\rho/\rho\) in symmetric height order. This series converges in \(L^2(dx/x)\) on \((0,R]\) for each R. Indeed on each unit interval of \(\log x\) the squared integral of a finite subsum of \(\sum e^{i\gamma\log x}/\rho\) is at most
\[
 C_0\sum_{k\in\mathbb Z}\left(\sum_{\gamma\text{ in subsum}\cap[k,k+1)}|\rho|^{-1}\right)^2
\]
by majorizing with a translated smooth bump and using the summable Fourier kernel \(O((1+|k-k'|)^{-2})\) between bins. The classical unit count \(O(\log(2+|k|))\) makes this a Cauchy bound. Multiplication by \(\sqrt{x}\) and geometric summation prove the assertion, in particular \(\int_0^1|U|^2dx/x\ll1\).

For a.e. \(x>1\) the classical von Mangoldt explicit formula gives
\(U(x)=x-\psi(x)-\log(2\pi)-\tfrac12\log(1-x^{-2})\);
see e.g. [Strömbergsson, §13](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=200). The a.e. formula and the above L² limit agree by subsequences. Put \(E=F+U\) and \(E_0=E-E(R)x/R\), using the continuous representative near R. We have \(E(R)=1/2-\log(2\pi)-\tfrac12\log(1-R^{-2})=O(1)\), since \(F(R)=\psi(N)-N\). On \([R-1/4,R]\) the bump support has ended, \(\psi\) is constant and \(E_0=O(R-x)\). On \([2,R-1/4]\), \(E_0=O(L)\) by the bounded number of partial bumps and \(\Lambda(n)\le\log n\); the logarithmic singularity at 1 is square integrable on \((1,2]\). The preceding L² bound handles \((0,1]\). Consequently
\[
 \int_0^R |E_0|^2\frac{dx}{x(R-x)}\ll L^3/R. \tag{2}
\]
The shifted Legendre equation gives
\(\int_0^R x(R-x)p'_j p'_k=\delta_{jk}Rj(j+1)/(2j+1)\).
For \(e_j=-\int E p'_j\), Bessel applies to (2) after the linear correction. In fact, for \(j\ge1\), \(\int (x/R)p'_j=1\) by orthogonality. Therefore the unrestricted estimate is
\[
 \sum_{j\ge1}|e_j+E(R)|^2/j\ll L^3,
 \qquad
 \sum_{m\ge1}|e_{m-1}-e_m|^2/m\ll L^3, \tag{3}
\]
where \(e_0=0\). Only the second assertion is used.

The moment \(\int_0^R x^{\rho-1}p_j(x)dx=a_j(\rho)\) follows by Rodrigues and beta integration (first for \(\Re\rho>j\), then analytic continuation to \(\Re\rho>0\)). Integrating by parts against \(p_{m-1}-p_m\) yields
\[
 c_{m-1}-c_m=-\sum_\rho D_m(\rho)+e_{m-1}-e_m.
\]
Indeed the tests vanish at R, \(x^\rho\to0\) at 0, and the integral against U is justified by the L² convergence above. Under RH the modulus telescopes:
\[
 |a_j(\rho)|=\sqrt R/|\rho+j|,\qquad |D_m(\rho)|\ll \sqrt N\,m/(m+|\gamma|)^2.
\]
Hence the series is absolutely convergent, sum of moduli \(O(\sqrt N\log(2m))\). For \(m\le2J\) truncating to \(|\gamma|\le T\) costs \(O(\sqrt N\,m\log T/T)\) per coefficient, negligible even in the sum of squares. Before truncation, the cross error against \(c_{m-1}-c_m\) is at most \(O((N^2L)^{1/2}(L^3)^{1/2})\) by weighted Cauchy and (3), and the error squared is \(O(J L^3)\). Both are \(O(NL^2)\). This proves (1) before the C and \(\theta\) restrictions.

## 3. Deleting imbalance and nonstationary pairs

On \(m\asymp H\) put \(G=|\gamma|,\ G'=|\gamma'|\) and use the weights
\(v_H(G)=H/(H+G)^2\).
The zero count gives \(\sum_\gamma v_H(G)\ll\log(2H)\). For \(B=H^{3/4}\) sufficiently large, \(C\ge B\) implies, up to exchanging the two indices, \(G/H\ge B/4\) and \(G'/H\le4/B\). In fact \(C=1+(G/H+G'/H)/(1+GG'/H^2)\). The corresponding v-masses are \(\ll \log(2H)/B\) separately by the unit count; \(H/B\ge1\). Thus deleting these pairs costs \(O(NH^{-1/2}\log^2(2H))\) absolutely per H, allowing a larger constant at bounded H.

Fix now a pair with \(C<H^{3/4}\). Set \(z_m=(-1)^{m-1}a_{m-1}(\rho)a_{m-1}(\sigma)\). Then
\[
 z_m-z_{m+1}=z_m\frac{2(\rho\sigma+m^2)}{(\rho+m)(\sigma+m)}
   =z_m/q(m).
\]
The discarded summand is \(z_m A(m)\), where
\[
 A(s)=b(s/H)w(s/J)(1-\theta(r(s)/\tau))
 \frac{4s^2}{(\rho+s)(\sigma+s)}.
\]
On its support and a fixed six-step enlargement for large H, \(|s^2-\gamma\gamma'|\gg\tau(H^2+GG')\) because the undilated threshold is \(1/4\), \(s\asymp H\), and \(H\tau\ge H^{5/8}\). The real part of \(\rho\sigma+s^2\) adds just \(1/4\). For any fixed derivative order k up to six,
\[
 |q^{(k)}(s)|\ll_k(C/\tau)(H\tau)^{-k},\qquad
 |A^{(k)}(s)|\ll_k\frac{H^2}{(H+G)(H+G')}(H\tau)^{-k}.
\]
These follow by differentiating the rational functions, since each derivative of \(r\) on the dyadic interval costs \(O_k(H^{-k})\) for order k and \(H\le4J\). Use the exact summation by parts
\(\sum z_m A(m)=\sum z_m[q(m)A(m)-q(m-1)A(m-1)]\)
on the compactly supported sequences, extending products by zero away from the enlarged support. One step reduces the derivative budget by one and multiplies the displayed amplitude bound by \(O(C/(H\tau^2))=O(H^{-1/4})\), by the fundamental theorem of calculus over a unit shift and the product rule. Six steps give \(O(H^{-3/2})\) times the initial bound. Since \(|z_m|\ll N/((H+G)(H+G'))\), summing over m and the two ordinates costs \(O(NH^{-1/2}\log^2(2H))\) per dyadic H. Bounded H are harmless by the absolute v-mass bound. The dyadic total is \(O(N)\), proving (1).

The remaining strip includes the genuine same-sign stationary pairs. Neither its cardinality nor a separate absolute bound for every retained m-term yields the desired theorem.
