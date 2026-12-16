# Smooth asymmetric prime bridge: coprime dilations of lengths M and M²

Ordinary RH. This is for an actual signed interior packet, not a uniform bound on the remaining cross-correlation. Let \(b\in C_c^\infty((0,1))\), \(h(m)=\varphi(m/M)/M\), with the smooth fixed profile supported on \(1\le |m|/M\le2\) in the sense that \(\varphi\) is supported on \(1\le|v|\le2\). Let \(S_m(K)=\sum_n(\Lambda(n)-1)b(n/K)e(mn/K)\), with \(e(x)=e^{2\pi ix}\), and \(K^\delta\le M\le K^{1/5-\delta}\) for a fixed \(\delta>0\). Set \(D=CM,\ P'=K/(4D^2)\), \(C\ge64\) fixed. Let \(\theta=1\) on \([0,1]\), zero from 2, and \(\eta=0\) through 1, one from 2, both smooth and real on the nonnegative axis. Define the genuine prime inputs
\[
 U_d(m)=\theta(d/D)\!\sum_p\log p\,b(dp/K)e(mdp/K),
 \quad
 V_e(m)=\sum_p\log p\,\eta(p/P')b(ep/K)e(mep/K).
\]
Then, with \(L=\log(2K)\),
\[
 \int h(m)e(-m)S_m(K)^2dm
 =\int h(m)e(-m)
       \sum_{\substack{d,e\ge2\\(d,e)=1}} U_d(m)V_e(m)\,dm
    +O(K^{3/4}M^{5/4}L^2).
\]
In particular the supporting ranges are \(d\le2D, e\le4D^2\); the longer-prime side has \(p\gg_b K/M\) on each occupied coefficient, the shorter side \(p'>P'\). The weights of actual primes are not changed except by the displayed cutoff on the right. This removes all common-factor terms with power saving at the specified frequencies, before a prime-pair estimate.

## A. RH shell estimate used here

Write \(\|A\|_M^2=M^{-1}\int_{M\le|m|\le2M}|A(m)|^2dm\). For a test envelope \(u\) supported on a fixed compact subinterval of \((0,\infty)\) with uniformly bounded derivatives of every fixed order, \(X\) in a fixed polynomial range \(1\ll X\ll K\) bounded below by a fixed power of K, and fixed \(j=1,2,3\), we use
\[
 \left\|\sum_p\log p\ u(p^j/X)e(mp^j/X)\right\|_M
 \ll X^{1/(2j)}L .
\]
Indeed write \(Y=X^{1/j}\) and use the smooth ordinary RH explicit formula in \(p/Y\). The pole and trivial-zero correction decay to arbitrary order in M. Zero heights beyond \(C_bM\) are nonstationary in \(\log(p/Y)\) and similarly negligible. For the remaining sum, Plancherel in m (extend only the main expression to the full line, with coordinate \(v=(p/Y)^j\)) bounds its squared shell integral by \(O(Y)\) times the integral of the squared zero polynomial on an interval of **fixed** log length. A smooth majorant of this interval has Fourier decay \(O((1+|\gamma-\gamma'|)^{-2})\). Summing by unit bins and the RH unit zero count costs \(O(ML^2)\). The replacement of auxiliary \(\Lambda\) by primes costs \(O(\sqrt Y)\). Summing original powers of order \(j\ge4\) is \(O(X^{1/4}L)\) pointwise by Chebyshev, so original prime powers of all orders \(j\ge2\) together have shell norm \(O(X^{1/4}L)\). This is a shell-integrated estimate, not pointwise stationary phase applied at an endpoint.

## B. One short left arm

For the full \(\Lambda\) input, sum over d first using \(\Lambda*1=\log\). The resulting smooth log-weighted exponential sum is negligible by Poisson, as \(M\) grows by a fixed power and \(M\ll K\). Inserting \(\theta(d/D)\) costs a similarly negligible term: in \(1-\theta(d/D)\) only \(n\le K/D\) can appear. For each such n, use Poisson in d at spacing \(n/K\); the test \(b(v)(1-\theta(Kv/(nD)))\) has uniformly bounded derivatives (the transition only occurs at a bounded value of \(K/(nD)\) on b's support). All harmonics except zero are separated, since \(K/n\ge CM\). Polynomial summation preserves arbitrary decay. By A, removal of \(p^j\) for \(j\ge2\) from d up to \(2D\) has total shell norm at most \(O(K^{1/4}M^{3/4}L)\). Therefore
\[
 L^U_1:=\sum_{d\ge1}U_d=O_{\|\cdot\|_M}(K^{1/4}M^{3/4}L).
\]
Also \(\|U_d\|_M\ll\sqrt{K/d}L\).

## C. Right arm cancellation for every divisor of a surviving left index

For any \(1\le s\le2D\), define \(L^{V}_s=\sum_{s\mid e} V_e\), including \(e=1\) only for \(s=1\). First sum the full \(\Lambda\) input on the progression \(e=sj'\) using \(\Lambda*1=\log\) with spacing \(s/K\). It is negligible. Cutting away \(1-\eta(n/P')\) adds only \(n\le 2P'\), and \(s n\le K/D\), so Poisson in \(j'\) yields arbitrary decay for each n. The remaining higher powers use a smooth cutoff at \(X_s=K/(8Ms)\), with a lower portion supported in \(n\le2X_s\). Applying Poisson for each n there is valid since \(K/(s n)\ge4M\) and \(|m|\le2M\). In the upper portion \(n\gg X_s\) the active \(j'\) are \(O(M)\); all smooth transitions (including \(\eta\)) obey the uniform scaled derivative bounds needed for A. Therefore
\[
 \|L^V_s\|_M\ll (K/s)^{1/4}M^{3/4}L
\]
by summing \(j'^{-1/4}\). No Dirichlet GRH, AP estimate, or equality between two differing prime measures is used.

## D. Coprime selection before bounding a shell

For every \(m\), by finite inclusion-exclusion,
\[
 \sum_{\substack{d,e\ge2\\(d,e)=1}}U_d V_e
 =U_1V_1-L^U_1 V_1
       +\sum_{d\ge2}U_d\sum_{s\mid d}\mu(s)L^V_s .
\]
The identity retains the signs and the lack of conjugation. By shell Cauchy, the last term in the integrated packet is bounded by
\[
 K^{3/4}M^{3/4}L^2
 \sum_{d\le2D}d^{-1/2}\sum_{s\mid d}s^{-1/4}
 \ll K^{3/4}M^{5/4}L^2
\]
since the arithmetic sum is \(O(\sqrt D\sum_{s\ge1}s^{-5/4})\). The preceding term costs \(O(K^{3/4}M^{3/4}L^2)\). On the \(d=e=1\) supports the cutoffs are exactly one for large K; the difference between prime-only and \(S_m(K)\) costs a further \(O(K^{3/4}L^2)\) by A and ordinary Poisson for the unweighted input. Thus there is no endpoint truncation in the proof; all subsequent short-window correlation or singular-series comparisons must use these **asymmetric** smooth cutoffs.

The primary input is the classical smooth explicit formula and the RH Riemann--von Mangoldt count (see, for their formalized versions, https://github.com/anthropics/formal-math/tree/main/zeta23). This note is analytic, not a Lean formalization.

