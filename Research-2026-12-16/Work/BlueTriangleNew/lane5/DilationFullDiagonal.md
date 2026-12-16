# The true equal-dilation contribution is within budget without induction

Paper theorem on ordinary RH. Use the packet \(S_m(X)=\sum_{n\ge1}(\Lambda(n)-1)b(n/X)e(mn/X)\), \(e(v)=\exp(2\pi i v)\), where b is smooth supported compactly in \((0,1)\). Let \(L=\log(2K)\), \(\epsilon>0\) fixed, \(K^\epsilon\le V\), and \(R\ge K^\epsilon,\ D\le K^{1-\epsilon}/V\); fixed absolute factors in the latter constraint are harmless. Take \(\lambda_r=\mu(r)F(\log r/\log R)\) as in DilationDistribution with fixed flat cutoff \(\delta>0\) and put \(a_d=\chi(d/D)\sum_{r\mid d}\lambda_r\), with \(|\chi|\le1\).

Then
\[
 \sum_{2\le d\le D}|a_d|^2
  \int_{K^\epsilon\le |m|\le V}|S_m(K/d)|^2\frac{dm}{|m|}
           \ll_{\epsilon,F,b,\delta} K L^2 .                           \tag{1}
\]
In particular **all** equal dilations in the signed double expansion can be discarded at target cost for \(|h(m)|\ll 1/|m|\). Even arbitrary masks of modulus at most one inside the diagonal integral are allowed. No records, induction on the smaller center, or small spectral multiplier are needed. This is not the off-diagonal estimate.

### 1. Uniform mass in a unit logarithmic interval

Put \(l=\log R,\ z_d=\sum_{r\mid d}\lambda_r\). Uniformly for every real w,
\[
 \sum_{\substack{2\le d\le D\\w\le\log d<w+1}}\frac{|a_d|^2}{d}\ll L^{-1}.       \tag{2}
\]
In fact \(z_d=0\) for \(1<d\le R^\delta\). Extend F smoothly with compact support on the real line. With angular Fourier normalization,
\[
 z_d=\frac1{2\pi}\int \widehat F(t)\prod_{p\mid d}(1-p^{it/l})\,dt.
\]
By Cauchy it suffices to prove (2) with the nonnegative multiplicative weight \(g_t(d)=\prod_{p\mid d}|1-p^{it/l}|^2\) in place of \(|a_d|^2\), **restricting** to \(d>R^\delta\), and allowing any fixed polynomial cost in t. Indeed
\[
 \sum_{n\le D}g_t(n)/n\le \prod_{p\le D}(1+g_t(p)/(p-1))\ll_\epsilon(1+|t|)^4 .
\]
For primes \(\log p\le l/(1+|t|)\) bound \(g_t(p)\le (|t|\log p/l)^2\), using \(\sum_{p\le Y}\log^2 p/(p-1)\ll(\log Y)^2\) for \(Y\ge2\) by Chebyshev. For the rest \(g_t(p)\le4\); Mertens gives a contribution to the logarithm of the product at most \(4\log(1+|t|)+O_\epsilon(1)\) since \(\log D\ll_\epsilon l\). This also covers \(l/(1+|t|)<\log 2\) by using the full prime sum.
For \(Y\le D\), expand \(\log n\) by exact prime powers \(p^k\parallel n\), then drop the coprimality condition on the remaining factor j after using multiplicativity:
\[
 \sum_{n\le Y}g_t(n)\log n
 \le4\sum_{j\le Y}g_t(j)\sum_{p^k\le Y/j} k\log p
 \ll Y(1+|t|)^4.
\]
The inner sum is \(O(Y/j)\) by Chebyshev for k=1 and the elementary prime-power tail bound for \(k\ge2\). On a nonempty interval in (2) with \(d>R^\delta\), take \(Y=\min(D,e^{w+1})\). We have \(d\ge Y/e,\ \log d\ge\delta l\), proving the needed estimate and hence (2) by rapid decay of \(\widehat F\).

### 2. An interval of log-translations, not one worst-case sample

Take \(M\le |m|\le2M\) inside the prescribed band (or truncate at V). Uniformly for \(X=K/d,\ d\le D\) on this shell,
\[
 \frac{S_m(X)}{\sqrt X}
 =-\int b(v)v^{-1/2}e(mv)\,P_M(\log X+\log v)\,dv+O_A(K^{-A}),
 \quad P_M(u)=\sum_{|\gamma|\le 10\pi M}e^{i\gamma u}.
\]
Here ordinates of nontrivial zeta zeros are counted with multiplicity. This is the smooth explicit formula as in lane2/DilationSymbol §2. Indeed \(X\gg VK^\epsilon\), so the unweighted Poisson nonzero harmonics are negligible. The pole cancels the zero harmonic; the smooth trivial-zero correction has arbitrary decay in m. For \(|\gamma|>10\pi M\), the log derivative of the phase is \(\gamma+2\pi mv\), away from zero by a constant times \(|\gamma|\), and repeated integration by parts and the unit count suffice. Only \(M\gg K^\epsilon\) and the fixed support are used.

Ordinary Plancherel in m, extending *only the displayed main term* to the full real line, bounds the shell integral of \(|S_m(X)|^2/X\) against \(dm\) by
\[
 C_b\int_{\log X-C_b}^{\log X+C_b}|P_M(u)|^2du+O_A(K^{-A}).
\]
Thus summing with weights \(|a_d|^2/d\) costs, by (2), at most
\[
 \frac{C}{L}\int_{-C_b}^{L+C_b}|P_M(u)|^2du+O_A(K^{-A}).                    \tag{3}
\]
Crucially the long integral is taken *once*. Its value is \(O(L M\log(2M))\). To see this, majorize the interval by a fixed nonnegative Schwartz bump dilated by a constant times L. Its Fourier transform is \(O(L(1+L|\gamma-\gamma'|)^{-2})\). Group the ordinates into bins of length \(1/L\) with populations \(n_i\); Cauchy or discrete convolution bounds the integral by \(O(L\sum n_i^2)\). Since \(M\le K\), [Montgomery 1973, Corollary 1 (6)](https://www-personal.umich.edu/~hlm/paircor1.pdf) gives \(\sum n_i^2\ll M\log(2M)\): apply the positive squared sinc estimate separately on each sign, with height \(10\pi M\) and e.g. \(\alpha=1/2\), so differences \(1/L\) or smaller have kernel bounded below uniformly. This theorem under RH does count repeated ordinates. There is no pair-correlation conjecture here.

Restoring \(K/|m|\le K/M\) in (3) gives \(O(K\log(2M))\) per shell and (1) after the dyadic sum.

### 3. A mixed consequence with no sign assumption

The same proof applies to a second coefficient sequence \(a'_e\) and envelope \(b'\) meeting the same bounds, even with different powers in the cutoffs. For any set of ordered index pairs \(d,e\ge2\) with at most J entries in each row and column, the total
\[
 \sum_{(d,e)} |a_d a'_e| \int |S_m(K/d)S'_m(K/e)|\,\frac{dm}{|m|}
 \ll J K L^2
\]
by Cauchy on the product of counting measure with \(dm/|m|\). In particular a bounded number of arbitrary matchings or fixed exact ratios \(e/d\) costs the target even if selected after the data are given. This does not add up to a bound for a dense mixed matrix.
