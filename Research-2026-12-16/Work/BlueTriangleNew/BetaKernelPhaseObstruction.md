# Stage 27: sharpness of coefficient-uniform bounds for the Goldbach beta kernel

Status: analytic lemma for a rotated-coefficient family on the actual zeta-zero multiset. Not a counterexample to, a proof of, or a Lean check of the frozen problem. No assumption about pair correlation.

## Statement

Write \(\rho_t=\frac12+it\). Take \(t>0\) from the ordinates of the actual nontrivial zeta zeros under RH, with multiplicity. For \(N>0\) and a height cutoff \(H\) let
\[
 K_N(s,t)=\frac{\Gamma(\rho_s)\Gamma(\rho_t)}
 {\Gamma(1+\rho_s+\rho_t)}N^{i(s+t)} .
\]
This is the normalized double-Mellin kernel of the unit sharp triangle: integration of \(x^{\rho_s-1}y^{\rho_t-1}\) over \(x,y>0,\ x+y\le N\) is \(N K_N(s,t)\). This identity is for each pair, not an assertion that the sharp infinite double sum converges or that it equals the arithmetic residual.

There is an absolute \(c_*>0\) such that, for every large \(H\) and every \(N>0\), one can choose unit complex numbers \(a_t\), equal for coincident ordinates, with
\[
 \Re\sum_{0<s,t\le H} a_s a_t K_N(s,t) \ge c_* (\log H)^3.
\]
Only the real parts \(1/2\), Riemann--von Mangoldt counts on complete dyadic shells, and standard Gamma estimates are used. Thus an estimate of this order cannot be improved to \(O((\log H)^2)\) uniformly in such coefficients even with the actual zero geometry. Choosing units dependent on \(H,N\) is essential to the statement; the actual coefficients are not free.

## Proof

For each complete dyadic block \([T,2T)\subset[1,H]\) above an absolute threshold, form \(M\asymp \sqrt{T}\) disjoint consecutive packets of length at most \(\varepsilon\sqrt{T}\); hold \(\varepsilon>0\) fixed and small. Let \(u\) be the center of a packet, \(k_u\) the count in it, including multiplicity. Treat all positive ordinates below the threshold and any leftover incomplete last block as one-element packets indexed by *distinct* ordinate. The last incomplete block is not needed for the lower bound.

Let \(h(v)=\arg(1/\Gamma(2+iv))\) with continuous argument on \(v>0\), and let \(g(t)\) be any continuous argument of \(\Gamma(1/2+it)\) there. A continuous branch exists on a line without zeros or poles. On \(v\ge1\),
\[
 |h''(v)|\le|\psi'(2+iv)|
 \le\sum_{n=0}^{\infty}\frac{1}{(n+2)^2+v^2}\ll \frac1v.
\]
Thus for \(s,t\) in the same packet,
\[
 |h(s+t)-h(2u)-h'(2u)(s+t-2u)|\ll\varepsilon^2.
\]
On each packet choose
\[
 a_t=\epsilon_u\exp\{-i[g(t)+t\log N+h(2u)/2+h'(2u)(t-u)]\}
\]
where the \(\epsilon_u\)'s are independent random signs. Use the same formula with \(u=t\) on the packets of one distinct ordinate. Within a packet the sign product is one and the phase of each summand has absolute value at most (say) \(\pi/4\) modulo \(2\pi\), so the real part is positive. By Stirling's formula (or exact identities for these Gamma lines), \(|K_N(s,t)|\asymp T^{-3/2}\) for \(T\le s,t<2T\); the exponentials cancel for the same sign. All terms between different packets have expectation zero, including between different height ranges. On each complete dyadic block, the expected real contribution is therefore
\[
 \gg T^{-3/2}\sum_u k_u^2
 \ge T^{-3/2}\frac{(\sum_u k_u)^2}{M}
 \gg \log^2T
\]
by Riemann--von Mangoldt, even if some packets are empty. The singleton terms have nonnegative real part. Summing over the complete blocks gives \(\gg(\log H)^3\); some realization of the signs attains at least the expectation.

Optional conjugate symmetry. Define \(a_{-t}=\overline{a_t}\) in the finite table, and extend the obvious definition of \(K_N\) to negative ordinates. The negative-negative block is the conjugate of the positive-positive block. Mixed signs cost \(O(1)\) independently of \(H,N\), since
\[
 |K_N(s,-t)|\ll e^{-\pi\min(s,t)}(1+|s-t|)^{-3/2}\qquad(s,t>0).
\]
For \(t\ge s\) sum first over \(t\) in unit intervals \(s+[j,j+1)\) using \(O(\log(2+s+j))\) per interval; the resulting \(O(\log(2+s))\) is summable against \(e^{-\pi s}\) and the same unit counts in \(s\). The other order is symmetric. So the same obstruction survives both signs and the reality constraint.

## Implication and next test

Anthropic's zeta23 formalizes two useful structures: a no-aliasing Gabor/Poisson identity and a generalized Hilbert bound. Those can give exact transforms and coefficient-uniform norm estimates, not the missing cancellation on their own. This lemma is stronger than a synthetic equally-spaced example: testing only the actual spacing and still discarding the fixed coefficient phases cannot suffice for this kernel. It does not rule out estimates exploiting the actual phases or arithmetic.

The derivative of the *actual* phase at same-sign ordinates \((s,t)\) of size \(T\) is approximately \((\log(Ns/(s+t)),\log(Nt/(s+t)))\), with error \(O(1/T)\) by the digamma asymptotic; these two arguments are logs of complementary \(x,y>0\) with \(x+y=N\). This identifies the packets to send through the explicit formula if a phase-sensitive frame is used: pair the prime-side profiles at the two complementary positions, instead of bounding each by its maximum. An estimate for this paired quantity is not proved here. This is not the addition of a new hypothesis to the frozen statement.

Sources:
- Anthropic zeta23 formalization https://github.com/anthropics/formal-math/tree/main/zeta23
- Alpöge--Furman, §2, https://arxiv.org/html/2608.13637v1
- Languasco--Zaccagnini, Cesàro beta kernels (smoothed; not a sharp interchange), https://arxiv.org/abs/1206.0251
- DLMF, Gamma and polygamma, https://dlmf.nist.gov/5.15 and https://dlmf.nist.gov/5.11

