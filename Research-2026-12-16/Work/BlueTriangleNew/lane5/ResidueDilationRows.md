# Fixed-K cancellation of residue-weighted prime discrepancies in separated dilations

Paper proof. Use lane1/SeparatedPrimeResidual.md with its exact smooth left coefficients \(a_d\), right coefficients \(c_e\), and
\[
 R=K^{.05},\ D_1=8RK^{.02},\ U=K^{.09},\
 R_2=K^{.12},\ D_2=8K^{.02}R_2D_1,\quad V=K^{.02}.
\]
Write \(\mathcal D=\{(d,e):2\le d\le D_1,\ U<e\le D_2,\ (d,e)=1\}\). Use its \(b,h,P_{de},\mathfrak S_{de}\), and set
\[
 \mathcal E_{de}(r)=P_{de}(r)-\mathfrak S_{de}(r)
      \frac K{de}(b*b)(r/K),\qquad
 J(r)=\int h(m)e(m(r/K-1))\,dm .
\]
For any d choose independently an arbitrary d-periodic complex function \(\theta_d\) bounded by one, including zero. Define the raw prime sum
\(T_{m,\theta}(X)=\sum_p(\log p)\theta(p)b(p/X)e(mp/X)\).
On Dirichlet GRH one has
\[
 \sum_{(d,e)\in\mathcal D}a_dc_e\sum_r\theta_d(r)\mathcal E_{de}(r)J(r)
 =-\int h(m)e(-m)\sum_{2\le d\le D_1}a_d
       S_m(K/d) T_{m,\theta_d}(K)\,dm+O(K^{.999}),                     \tag{1}
\]
where \(S_m\) is the original centered von Mangoldt packet. The sign is negative and neither side is conjugated.

In particular let \(2\le q\) and restrict h to the admitted bands with \(|m|\le V/q\) throughout. For **every** q-periodic \(|\theta|\le1\),
\[
 \sum_{\substack{(d,e)\in\mathcal D\\q\mid d}}a_dc_e
      \sum_r\theta(r)\mathcal E_{de}(r)J(r)=O(K^{.999}).               \tag{2}
\]
Thus the signed sums in **all** residue classes modulo q on those rows even have \(\ell^1\) norm \(O(K^{.999})\), by choosing their phases after evaluation. This controls the actual forward product for a substantial family of arithmetic tests, not just the local prediction or a model. It is not a sum over all q, and (2) does not include \(q=1\). The restriction \(|m|\le V/q\) is essential with the stated D1. The packet identities below precede GRH; GRH is used only for passing to prime-only coefficients with this strength of uniformity.

## 1. Exact row cancellation with a periodic weight

Let \(\Lambda^\theta_{m,e}=\sum_{n\ge1}\Lambda(n)\theta_d(en)b(en/K)e(men/K)\), where \(e(t)\) denotes the cyclic exponential and e as an index is an integer. Uniformly for each \(d\le D_1\),
\[
 \sum_{\substack{e>U\\ (e,d)=1}} c_e\Lambda^\theta_{m,e}
       =-\Lambda^\theta_{m,1}+O_A(K^{-A}).                            \tag{3}
\]
Indeed use the divisor expansion for \(c_e\) and inclusion-exclusion for \((d,e)=1\). Before removing \(e=1\), the needed sums are over multiples of \(a=[g,r_0]\) with \(g\mid d,\ r_0\le R_2\), weighted by \(\chi(e/D_2)\). Put \(X=K/a,\ Y_0=D_2/a,\ Q=d/(d,a)\). Notice
\(aQ\le R_2 D_1\), so \(Y_0\ge8VQ\). With no cutoff, von Mangoldt convolution gives exactly
\[
 \sum_k (\log k)\theta_d(ak)b(k/X)e(mk/X).
\]
Its Q-periodic multiplier has at most Q Fourier coefficients of modulus at most one. Poisson summation on each gives rapid decay since any nonzero shifted harmonic has frequency distance at least \(X/Q-|m|\gg X/Q\) on the rescaled line, and the zero harmonic still has \(|m|\ge K^{.001}\). For the discarded tail at fixed n, put \(Y=X/n\). Nonempty support forces \(Y\ge Y_0/2\ge4VQ\). In the sum on \(e=aj\) the multiplier \(\theta_d(ajn)\) has period dividing Q. Use Poisson with the same argument, now with \(Y/Q\ge4V\) and profile \(b(v)(1-\chi(Yv/Y_0))\) with uniformly bounded derivatives. The harmonic tails are summable after two or more integrations and any polynomial losses from summing n, Q, g and \(r_0\) are absorbed by choosing the order sufficiently large. This proves (3), since \(c_1=1\) and \(c_e=0\) for \(2\le e\le U\).

Because \(r=dp+ep'\), \(\theta_d(r)=\theta_d(ep')\) identically, independent of p. Multiply (3) by \(a_dS_m(K/d)\), sum and integrate to get the row identity with \(\Lambda\) on the right leg. For the special masks \(\theta_d=1_{q\mid d}\theta\), the right leg at e=1 is common on the selected d. The sum \(\sum_{q\mid d}a_d S_m(K/d)\) is rapidly small by ExactWeightDilation §1: use level \(qR\), frequency bound \(V/q\), and cut \(8(qR)(V/q)=D_1\). Indeed \([q,r_0]\le qR\) and \(qR(V/q)^2\le RV^2\). There is no d=1 contribution when \(q>1\). This is the source of the cancellation in (2).

## 2. Transferring prime powers with the periodic phase

With \(X=K/e\) or K on the right, Dirichlet GRH gives
\[
 |\Lambda^\theta_{m,e}|\ll \sqrt{dX|m|}\,L,\qquad
 |\Lambda^\theta_{m,e}-\text{its prime-only sum}|
   \ll \sqrt d\, X^{1/4}\sqrt{|m|}\,L,\qquad L=\log(2K).
\]
Here the prime-only sum uses \(\theta_d(ep)\). To check the first estimate and the prime-power deletion, apply the smooth explicit formula to the auxiliary von Mangoldt sums with \(Y=X^{1/j}\), weight \(b((n/Y)^j)e(m(n/Y)^j)\), \(j=1,2,3\). On units modulo d expand \(\theta_d(en^j)\) into characters, with sum of absolute coefficients at most \(\sqrt{\phi(d)}\) by Parseval and Cauchy. Nonunit prime powers have weight \(O(L^2)\); the same is true per character for inducing to a primitive one. For each primitive character the pole integral, if present, is rapidly small by smoothness. The nontrivial zero contribution uses the GRH unit count \(O(\log(2d(2+|\gamma|)))\) and the second-derivative test in \(\log(n/Y)\) for \(|\gamma|\ll_b|m|\), with bound \(O(\sqrt{Y/|m|})\) per ordinate; higher tails decay rapidly by integration by parts. Trivial zeros contribute \(O(1)\) away from the origin of the physical variable. This is the same explicit formula argument as lane2/OptionalGRHArcs §1. For \(j=2,3\) remove auxiliary higher powers at cost \(O(\sqrt Y)\) absolutely; the original exponents at least four cost \(O(X^{1/4}L)\). The unweighted lattice term on the left leg is rapidly small by Poisson, so its estimates are the same without \(\sqrt d\).

For either vector \(w\) with bounded \(\sum|w_n|^2/n\), one has \(\sum_{n\le D}|w_n|n^{-s}\ll D^{1-s}\) for fixed \(s<1\). Thus, as \(\int|mh(m)|dm\ll V\), replacing the two legs in the double sum costs at most
\[
 \ll K^{3/4}VL^2\big(D_1^{5/4}D_2^{1/2}+D_1D_2^{3/4}\big)
 \ll K^{.9975}L^2.
\]
Here \(D_1=8K^{.07},\ D_2=64K^{.21}\), without rounding their powers upward. The e=1 replacement on the single-sum side costs less by the same argument with \(D_2=1\). These are \(O(K^{.999})\) for large K.

## 3. True local comparison, with the period retained

We claim uniformly in the pairs and masks that
\[
 \sum_r\theta_d(r)\mathfrak S_{de}(r)G(r/K)\ll_\varepsilon K^{-.009+\varepsilon},
 \quad G(r/K)=(b*b)(r/K)J(r).
\]
Use the exact factorization of SeparatedPrimeResidual §3 and change its divisor threshold to \(Z=K^{.696}\). On \(l\le2Z\) smooth-cut the l sum as there; after enforcing coprimality and parity, each progression has step H dividing \(2del\). Incorporating \(\theta_d\) by splitting into classes modulo \([H,d]\) still gives step \(\le2del\ll K^{.976}\); the constant harmonic of G and every shifted harmonic are rapidly small since \(K/[H,d]\gg K^{.024}\gg V\). Polynomial losses are negligible.

For \(r=kl,\ l>Z\), let \(P=2de\) and \(g_P=1*v_P\) be the divisor weight from that proof. Uniformly,
\[
 \sum_{l\le Y}g_P(l)\theta_d(kl)
 =C_{P,k,d,\theta} Y+O_\varepsilon(P^\varepsilon Y^{1/2+\varepsilon}\sqrt d),\qquad
 C_{P,k,d,\theta}=\sum_{v\ge1}\frac{v_P(v)}v
       \left(\frac1d\sum_{z\bmod d}\theta_d(kvz)\right).
\]
The factor v inside the periodic average matters since \(v_P\) can have factors at primes dividing P. Expanding the convolution, partial-period error at fixed v is \(O(\min(d,Y/v))\), also for the missing tail. Sum using \(\sum_v |v_P(v)|v^{-1/2-\varepsilon}\ll_\varepsilon P^\varepsilon\). This proves the display by \(\min(d,Y/v)\le d^{1/2}(Y/v)^{1/2}\) for small v and the direct \(Y/v\) bound for \(v>Y\), or by splitting at \(Y/d\). When \(Y<d\) use the trivial \(Y/v\) bound throughout.

On the support of \(g_P\), the parity and coprimality conditions are still determined by k alone. Partial summation against \((1-\vartheta(l/Z))G(kl/K)/l\), where \(\vartheta\) is the fixed threshold cutoff, now costs \(O_\varepsilon(K^\varepsilon\sqrt d(K/k)^{-1/2})\) for each k; the continuous term is negligible by integration by parts since the new coefficient is constant in l. Summing \(k\le 2K/Z\) costs \(O_\varepsilon(K^\varepsilon\sqrt d\, K/Z^{3/2})\), with exponent \(1+.035-1.044=-.009\). Multiplication by \(K|a_dc_e|/(de)\) and summation cost at most another \(O(KL)\), as in SeparatedPrimeResidual. This completes (1) and (2).

The common multiplier \(\theta_d=1\) on **all** rows is not removed by (2). GRH controls the transfer error, not the sum of correlations in (1) for arbitrary rows.
