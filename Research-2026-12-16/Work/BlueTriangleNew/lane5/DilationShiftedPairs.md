# A logarithm of distinct shifted dilation diagonals for the true signed product

Paper proof, ordinary RH only in §3. Uses DilationFullDiagonal.md and the same flat smooth profile coefficients. Put \(L=\log(2K),\,l=\log R\), with \(R\ge K^\epsilon\) and \(D\ll K^{1-\epsilon}/V\). Fix any \(C_0>1\). Then for **every nonzero integer k**
\[
 \sum_{\substack{2\le d,e\le D,\ e=d+k\\ C_0^{-1}\le e/d\le C_0}}
 |a_da_e|\int_{K^\epsilon\le |m|\le V}|S_m(K/d) S_m(K/e)|\,\frac{dm}{|m|}
 \ll K L \frac{|k|}{\phi(|k|)}.                                      \tag{1}
\]
Constants depend on the fixed profiles and exponents but not k. Thus the entire near-diagonal \(0<|e-d|\le L\) costs \(O(KL^2)\) **absolutely**, since \(\sum_{1\le k\le H}k/\phi(k)\ll H\). More generally any chosen difference set with total totient weight \(O(L)\) is allowed, with the displayed comparability. The result is specific to the smooth flat coefficient choice; the original input remains the exact von Mangoldt function.

## 1. A unit logarithmic shell of the shifted coefficient product

Put \(X<d\le 2X\) and retain the restrictions of (1). All nonzero terms have \(d,e>R^\delta\), so \(\log X\asymp L\) for large K. We prove
\[
 \sum_{d\ {\rm in\ this\ shell}} |a_da_{d+k}|
 \ll \frac{X}{L^2}\frac{|k|}{\phi(|k|)}.                                  \tag{2}
\]
From Fourier inversion of F as in DilationFullDiagonal, it suffices to prove (2) for the product
\(\prod_{p\mid d}|1-p^{it/l}|\prod_{p\mid e}|1-p^{iu/l}|\)
with an extra fixed polynomial in \(B=1+|t|+|u|\). The two Fourier transforms are Schwartz. Choose a small fixed \(c>0\), depending on \(\epsilon\), and put \(Z=\max(2,\exp(c\log X/B))\).
For \(3\le p\le Z\) each local factor when p divides one input is at most \(\alpha_p=B\log p/l\le1/2\). This upper bound still works when both are divisible by p. The prime 2 costs at most four. Thus the small factors are bounded by
\(\prod_{3\le p\le Z,\ p\mid d(d+k)}\alpha_p\).

For primes above Z, the product on either n=d or e is at most \(2^{\omega_{>Z}(n)}\). It is bounded by a constant times
\[
 \sum_{\substack{a\mid n,\ a\le X^{1/10}\\a\ {\rm squarefree},\ p\mid a\Rightarrow p>Z}} C^{\omega(a)}
\]
with \(C=2^{20}\). Indeed take the smallest \(\lfloor\omega_{>Z}(n)/20\rfloor\) of these prime divisors. Their product is at most \(n^{1/20}\le X^{1/10}\) since \(n\le2C_0 X\), and rounding costs a factor at most \(2^{20}\). Use divisors a and b on the two sides. The simultaneous congruences \(a\mid d,\ b\mid d+k\) give at most one class modulo \(q=[a,b]\le X^{1/5}\), prime to every small factor. In this class, writing \(d=d_0+qj\) gives an interval of j of length \(M=X/q\ge X^{4/5}\). We may drop the other restrictions on this interval since the small-factor majorant is nonnegative.

For each small prime independently, with probability \(1-\alpha_p\) forbid the classes \(d=0,-k\bmod p\); otherwise forbid nothing. The probability that j survives is exactly the small-factor majorant. By §2 the expected survivor count is
\[
 \ll M\prod_{3\le p\le Z}\left(1-\frac{(2-1_{p\mid k})(1-\alpha_p)}p\right)
 \ll M(\log Z)^{-2}|k|/\phi(|k|).
\]
For the second inequality use \(\sum_{3\le p\le Z}\alpha_p/p\ll1\) by Chebyshev, 
\(1-2/p\le(1-1/p)^2\), and when \(p\mid k\) compare \(1-1/p\) to that square. Mertens and \((\log Z)^{-2}\ll B^2/L^2\) finish this step. The remaining divisor cost is
\[
 \sum_{a,b}\frac{C^{\omega(a)+\omega(b)}}{[a,b]}
 \le\prod_{Z<p\le X}\left(1+\frac{2C+C^2}{p}\right)
 \ll_c (1+B)^{2C+C^2}.
\]
This is a fixed polynomial, however inefficient; no optimization is needed for fixed smooth profiles. This proves (2).

## 2. Uniform upper sieve used in §1

For each realization let \(\nu(p)\le2\) be the number of forbidden classes at p; omit primes with no prohibition. For squarefree products of the active primes set \(g(p)=\nu(p)/p,\ h(p)=g(p)/(1-g(p))\) and extend multiplicatively. Put \(Y=X^{1/10},\ G=\sum_{r\le Y} h(r)\) over those products. On the survivors the square of the sum of real weights \(\lambda_d\) over products \(d\le Y\) all of whose prime tests are failed equals 1 if \(\lambda_1=1\), since only the empty product is present. Summing the square over the interval of j gives main term \(M\sum_{a,b}\lambda_a\lambda_b g([a,b])\) plus an error bounded by \(\sum_{a,b}|\lambda_a\lambda_b|\nu([a,b])\), where \(\nu\) is extended multiplicatively. This follows by CRT even for a nonintegral interval length M.

For \(y_r=\mu(r)h(r)/G\), define \(\lambda_d g(d)=\sum_{d\mid r,\ r\le Y}\mu(r/d)y_r\). Then \(\lambda_1=1\) and the quadratic form is \(\sum_{r\le Y} y_r^2/h(r)=1/G\), by \(1/g(n)=\sum_{r\mid n}1/h(r)\) and inversion. Moreover
\[
 |\lambda_d|=\prod_{p\mid d}(1+h(p))\,G_d(Y/d)/G\le1,
\]
where \(G_d\) restricts to integers coprime to d. Indeed multiply each such integer by all divisors of d. The total error is at most \(Y^4\), since \(\nu([a,b])\le ab\).

Under the probability weights proportional to h over all products, the expectation of \(\log r\) is \(\sum g(p)\log p\ll\log Z\) (zero for \(Z=2\)). Choosing c sufficiently small ensures this is at most \(\frac12\log Y\). Thus \(G\ge\frac12\prod_p(1+h(p))\) by Markov. The error \(Y^4\) is absorbed by \(M\prod_p(1-g(p))\gg M/\log^2(2X)\), by Mertens and convergence of the quadratic Euler-factor corrections for \(p\ge3\). This proves the claimed uniform sieve for every realization, without appealing to any independence of the actual prime inputs.

## 3. Applying the gain to the arithmetic packets

Use the simultaneous Plancherel estimate of §2 of DilationFullDiagonal. On a frequency shell \(M\le |m|\le2M\), after dividing the two packets by \(\sqrt{K/d}\), \(\sqrt{K/e}\), respectively, the integral of their absolute product in \(dm\) is bounded by half the sum of their power integrals. These are controlled by the same positive local integrals of \(|P_M|^2\) about \(\log(K/d)\) and \(\log(K/e)\), with negligible truncation errors. For either center the weight \(|a_da_e|/\sqrt{de}\) summed over points within fixed distance of a given real argument is
\(\ll L^{-2}|k|/\phi(|k|)\)
by (2) and the comparability condition (only a bounded number of dyadic X occur). The full translated power integral is \(O(L M\log(2M))\) by Montgomery's proved short-gap estimate as before. Restoring \(K/M\) gives cost \(O(K \log(2M)|k|/(L\phi(|k|)))\) on the shell. Summing proves (1). In the range \(0<|k|\le L\) the ratio restriction with \(C_0=2\) holds automatically for all sufficiently large K since nonzero weights require \(d,e>R^\delta\). No dense off-diagonal estimate follows.
