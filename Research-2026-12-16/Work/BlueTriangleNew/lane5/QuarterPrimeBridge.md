# A smooth prime threshold up to the quarter-power frequency, with exact coprime cofactors

Paper theorem using ordinary RH. No GRH, pair correlation, or assumption on twisted estimates beyond RH. This strengthens the frequency range of the *true product bridge* in UnweightedCoprimeBridge.md by smoothing the transition in the prime threshold. It does not estimate the remaining coprime product, and does not assert a subtraction of its singular series.

Take \(K^\delta\le M\le K^{1/4-\delta}\), \(0<\delta<1/8\), \(h(m)=\varphi(m/M)/M\) for a fixed smooth function supported on \(1\le |v|\le2\), and \(b\) fixed smooth supported compactly in \((0,1)\). Put \(e(t)=\exp(2\pi i t)\), \(S_m(K)=\sum_{n\ge1}(\Lambda(n)-1)b(n/K)e(mn/K)\). Let \(\omega\) be smooth on the positive line, zero through 1 and one from 2 onward. Set \(P=\sqrt K\) and
\[
 T_d(m)=\sum_{p\ {\rm prime}}(\log p)\omega(p/P)b(dp/K)e(mdp/K),\qquad
 L_g(m)=\sum_{g\mid d}T_d(m).
\]
The transition affects primes between P and 2P, not the cofactor weights. Then
\[
 \int h(m)e(-m)S_m(K)^2dm
  =\sum_{d,e\ge2,\ (d,e)=1}\int h(m)e(-m)T_d(m)T_e(m)\,dm
         +O_{\epsilon,\delta}(K^{3/4+\epsilon}M).                    \tag{1}
\]
The constants may depend on the fixed profiles. All d,e are below \(K/P\). The real power saving holds by taking \(\epsilon<\delta\). In fact for \(P\) any fixed power of K with \(K^\delta\le P\) and \(PM\le K^{1-\delta}\), the same argument gives the error
\[
 \ll_{\epsilon,\delta}K^\epsilon\left(KM/\sqrt P + \sqrt{KP}\,M
                  + K^{3/4} M^{3/4}\right).                       \tag{2}
\]
In particular \(P=K^{.95},\ M\le K^{.02}\) allows \(d,e<K^{.05}\) and costs \(O_\epsilon(K^{.995+\epsilon})\). No choice transfers (1) to a sharp P without further work.

## 1. Short common moduli by mean square in the frequency

Set \(C=64,\ Y=K/(CMP)\), and write \(\|f\|_M^2=M^{-1}\int_{M\le|m|\le 2M}|f(m)|^2dm\). For \(1\le g\le Y\) we claim
\[
 \|L_g\|_M\ll (K/g)^{1/4}M^{3/4}\log(2K).                              \tag{3}
\]
Indeed the unrestricted \(\Lambda*1=\log\) sum is rapidly small by Poisson in the product variable. Removing \((1-\omega(n/P))\Lambda(n)\) costs arbitrary power savings by Poisson in \(d/g\), since \(K/(gn)\ge CM/2\) when \(n\le2P\). It remains to remove higher powers on the \(\omega\)-weighted side. Put \(X_g=K/(CMg)\ge P\) and split them with a smooth cutoff one through \(X_g\), vanishing from \(2X_g\). The low part is again negligible by the same Poisson argument. The upper part restricts \(j=d/g\le CM\) and \(X=K/(gj)\ge P\). Its smooth physical envelope \(b_0(u)\) is b times the two appropriate factors at \(Xu/P\) and \(Xu/X_g\); the derivatives of every fixed order are uniformly bounded since u stays in a fixed compact subinterval of \((0,1)\).

For \(a=1,2,3\) and such an X we have
\[
 \left\|\sum_n\Lambda(n)b_0((n/Z)^a)e(m(n/Z)^a)\right\|_M
      \ll \sqrt Z\log(2K),\qquad Z=X^{1/a}.                            \tag{4}
\]
Use the smooth RH explicit formula, retaining ordinates \(|\gamma|\le C_b M\) with multiplicity. The pole integral is negligible by oscillation, the trivial correction is bounded, and the higher tail is rapidly small since \(2\pi a m u^a+\gamma\) stays away from zero by a constant times \(|\gamma|\) for \(u=n/Z\) in the support of the scaled test. For the remaining terms take Plancherel in m on the full line after the substitution \(v=u^a\) in the integral of \(u^{-1/2+i\gamma}b_0(u^a)e(mu^a)\). The resulting squared integral is bounded by
\[
 O\left(Z\int_{I}\left|\sum_{|\gamma|\le C_b M}e^{i\gamma t}\right|^2dt\right)
 \ll ZM\log^2(2K),
\]
where I is an interval of fixed length near \(\log Z\); all Jacobians are bounded on the fixed support. The last estimate follows by a translated smooth majorant of I and the unit-interval zero count. Divide by M for (4). Prime-only inputs satisfy (4) as well by the absolute \(O(\sqrt Z)\) bound for removed powers. Thus the square and cube terms cost \(O(X^{1/4}\log(2K))\) in norm, and the higher exponents cost this much even absolutely. Summing \(j^{-1/4}\) proves (3).

In particular \(\sum_{2\le g\le Y}\|L_g\|_M^2\ll KM P^{-1/2}\log^2(2K)\). Moreover \(\|T_1\|_M\ll\sqrt K\log(2K)\) and \(\|S_m(K)-T_1\|_M\ll K^{1/4}\log(2K)\) by (4), the same power argument and Poisson on the unweighted lattice. The d=1 support lies above \(2P\) for large K. Hence replacing \((L_1-T_1)^2\) by \(S_m(K)^2\) in the signed integral costs \(O((K^{3/4}M^{3/4}+KM/\sqrt P)\log^2(2K))\).

## 2. Large common moduli: a joint Mellin shift

For \(Y<g\le K/P\) put
\[
 A(s)=\sum_{p}\omega(p/P)\xi(p/(CMP))(\log p)p^{-s},\qquad
 B_m(s)=\int_0^\infty b(x)e(mx)x^{s-1}dx,
\]
where \(\xi\) is one through 1, smooth, zero from 2. Since the product variable n in \(L_g\) has \(n<K/g<CMP\), the extra cutoff changes nothing. The Dirichlet series of the prime-divisor weight is \(\zeta(s)A(s)\). Mellin inversion starts on \(\Re s=2\); shift to \(\sigma=1/2+\eta\), with \(\eta>0\) fixed arbitrarily small. Only the zeta pole is crossed, costing \(O_B(K^{-B})\) for every fixed B since \(B_m(1)\) decays rapidly in M and A is polynomially bounded. Thus
\[
 L_g(m)=\frac1{2\pi}\int_{\mathbb R}(K/g)^{\sigma+it}
           \zeta(\sigma+it)A(\sigma+it)B_m(\sigma+it)\,dt+O_B(K^{-B}).
\]
In the stationary region \(c_b M\le |t|\le C_b M\),
\(|\zeta(\sigma+it)A(\sigma+it)|\ll_{\epsilon,\eta,\delta} K^\epsilon\).
For zeta use the RH subpower bound away from the critical line (as justified via three circles in JointCofactor). For A use a smooth dyadic partition of the prime variable at \(X\asymp P,\ldots,CMP\). On each block the pole integral is \(O_j(X^{1-\sigma}(1+|t|)^{-j})\), while the nontrivial zeros contribute
\[
 \ll X^{1/2-\sigma}\sum_\gamma (1+|t-\gamma|)^{-2}
 \ll X^{1/2-\sigma}\log(2+|t|).
\]
Here the compact smooth explicit formula has uniformly bounded scaled profiles; the trivial correction is smaller, and higher powers are deleted at cost \(O(X^{1/2-\sigma})\). The block count is logarithmic. Outside the stationary region, including the wrong sign of t relative to m, the log derivative of the phase of \(B_m\) has size \(\gg M+|t|\), provided \(c_b\) is sufficiently small and \(C_b\) sufficiently large. Repeated integration by parts absorbs any polynomial losses. These statements also justify the contour shift and all Fubini interchanges, since b is smooth and compact and A is a finite polynomial.

We use the uniform RH estimate for \(|u|\ll M\)
\[
 \left|\sum_{Y<g\le K/P}\mu(g)g^{-2\sigma-iu}\right|
       \ll_{\eta,\epsilon} K^\epsilon Y^{-1/2-2\eta}.                 \tag{5}
\]
Indeed for \(Z\le K\) the twisted prefix \(\sum_{g\le Z}\mu(g)g^{-iu}\) costs \(O_{\epsilon}(K^\epsilon \sqrt Z)\): use Perron on \(\Re s=1+1/\log K\) with endpoint \(\lfloor Z\rfloor+1/2\) and height \(K^{10}\), shifting \(1/\zeta(s+iu)\) to \(1/2+\epsilon/4\). No pole is crossed under RH. The truncated error is \(O(K^{-6})\) by the half-integer spacing and absolute convergence; horizontal edges are negligible and the vertical integral uses the reciprocal subpower bound with the intermediate exponent sufficiently small. The extra logarithm is absorbed by decreasing that exponent. Partial summation then proves (5).

Separate m by sign. In the retained region t and \(t'\) have the same sign opposite to m. Uniformly there,
\[
 \left|\int h(m)e(-m)B_m(\sigma+it)B_m(\sigma+it')dm\right|\ll M^{-3/2}. \tag{6}
\]
Indeed write \(m=\pm Mv\). The first stationary expansion in x has critical point \(x=-t/(2\pi m)\), curvature of size M there, leading amplitude \(O(M^{-1/2})\) times a uniformly smooth v-profile, and phase \(-t\log v+\text{constant}\). The remainder is \(O(M^{-3/2})\) uniformly by smooth zero extension across support endpoints (the potential critical points lie in a fixed compact subset of the positive line). The second phase \(-(t+t')\log v\mp2\pi Mv\) has curvature comparable to M; the second derivative test gives (6), since the first remainders contribute \(O(M^{-2})\). Nothing here is a pointwise decay claim for a sharp endpoint.

Insert the two Mellin integrals, summing over g with \(\mu(g)\) **before** taking absolute values. Applying (5), (6) and the bounds for \(\zeta A\) on a region of area \(O(M^2)\) yields
\[
 \left|\sum_{Y<g\le K/P}\mu(g)\int h(m)e(-m)L_g(m)^2dm\right|
 \ll_{\eta,\epsilon} K^{1+2\eta+\epsilon}Y^{-1/2-2\eta}\sqrt M
 \ll_{\epsilon'} K^{1/2+\epsilon'}M\sqrt P
\]
by choosing \(\eta,\epsilon\) sufficiently small. The final equality of exponents uses \(Y=K/(CMP)\), not \(K/P\).

Möbius inversion gives the coprime sum as the g=1 term with \((L_1-T_1)^2\) plus the signed \(\mu(g)L_g^2\) terms for \(g\ge2\). Combining both ranges proves (2) and hence (1). The conclusion covers smooth signed shells and their dyadic sums after allowing additional logarithms, not arbitrary sharp spectral masks.
