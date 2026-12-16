# The joint smooth coprime local prediction on all power-separated frequencies

Paper proof. On the high range below this argument is unconditional. On the lower range one may simply use the ordinary RH result of lane1/JointSmoothLocalHalf.md. We use the reciprocal Möbius estimate proved in lane4/FarCofactor.md §3 with the elementary lower-end adjustment in AllPowerCoprime.md §3. This is an estimate of the **entire local prediction**, not a Hardy–Littlewood approximation for the real prime pairs.

Keep the smooth product envelopes of JointSmoothLocalHalf:
\[
 F_{de}(u)=\int b(v)b(u-v)\omega_1(D_1v/d)\omega_2(D_2(u-v)/e)\,dv,\qquad
 W(u)=\int\varphi(t)e(Mt(u-1))dt
\]
with \(e(v)=\exp(2\pi i v)\), \(b\) smooth compactly supported in \((0,1)\), \(\varphi\) smooth supported in \(1\le |t|\le2\), \(\omega_i\) smooth zero near 0 and one near infinity. For \(1\le D_i\le K\), \(K^\delta\le M\le K^{1-\delta}\), fixed \(0<\delta<1/2\), we have for some \(c=c(\delta)>0\)
\[
 \left|K\sum_{\substack{d,e\ge2\\(d,e)=1}}\frac1{de}
       \sum_{r\ge1}\mathfrak S_{de}(r) F_{de}(r/K)W(r/K)\right|
 \ll K^{1-c}.                                                          \tag{1}
\]
Here \(\mathfrak S_{de}\) is exactly the Ramanujan series of SmoothLocalFifth. The bound leaves the signs in the two cofactor sums intact. In particular choose \(D_1=D_2=CMK^\nu\) as in lane4/AllPowerCoprime (\(\nu<\delta/4\)); the true product there can now be replaced by its signed discrepancy from this model on the entire stated range. This does not bound the resulting discrepancy.

For \(M\le K^{.49}\), JointSmoothLocalHalf gives (1) on taking its parameter less than \(\min(\delta,.01)\). In the rest let \(M\ge K^{.49}\) and \(H=K/M\), so \(K^\delta\le H\le K^{.51}\).

## 1. Expand the arithmetic cofactor series before summing r

Mellin invert both cutoffs along \(\Re\alpha=\Re\beta=\eta>0\), with \(\eta\) arbitrarily small and fixed. Their transforms \(C_i(\alpha)=\int_0^\infty\omega_i(x)x^{-\alpha}dx/x\) are rapidly decreasing. The remaining envelope is
\[
 B_{\alpha,\beta}(u)=\int b(v)b(u-v)v^\alpha(u-v)^\beta\,dv,\qquad G(u)=B_{\alpha,\beta}(u)W(u).
\]
It has fixed compact support inside \((0,2)\); all derivatives of B of fixed order cost at most a fixed polynomial in \(T=2+|\Im\alpha|+|\Im\beta|\). The factor \(D_1^\alpha D_2^\beta\) costs at most \(K^{2\eta}\). The cofactor weights are \(d^{-1-\alpha}e^{-1-\beta}\). These inversions may be used on the small positive lines from the start: the singular series at fixed r is bounded by \(O_\epsilon((der)^\epsilon)\) by the elementary local factors, and absolute sums converge by choosing \(\epsilon<\eta\).

Allow both indices from 1 and subtract the two one-index and the constant cases by inclusion-exclusion. For each case let \(I\) be the subset of free directions among the two indices, labelled by \(\alpha,\beta\) (keep both labels when their values coincide). For \(\Re s>1\), with \(z=1+s\), the r-series after the cofactor sum is
\[
 \zeta(s)\zeta(z)\prod_{\lambda\in I}\zeta(z+\lambda)^{-1}
                \sum_{\ell\ge1} r_\ell\,\ell^{-z},\qquad
 \sum_{\ell\ge1}|r_\ell|\ell^{-3/4}\ll_\eta1 .                             \tag{2}
\]
To verify the absolute coefficient estimate, put \(x=p^{-z}\),
\(J_p=\sum_{\lambda\in I}p^{-1-\lambda}/(1-p^{-1-\lambda})\). From the local series of JointSmoothLocalHalf the factor of the last series in (2) is
\[
 \frac{(1-x^2)(U_p+V_p J_p)}{\prod_{\lambda\in I}(1-p^{-\lambda}x)},
\quad U_p=(1-1/(p-1)^2)(1+p x/(p-2))/(1+x),\quad
 V_p=\frac p{p-1}\frac{1-px}{1+x}
\]
for \(p>2\); at 2 take \(U_2=4x/(1+x),\,V_2=2(1-2x)/(1+x)\). No inversion of the possibly zero constant term at 2 is needed. For odd p the constant coefficient differs from 1 by \(O(p^{-1-\eta}+p^{-2})\); the linear coefficient is \(O(1/p)\), since \(pJ_p=\sum_{\lambda\in I}p^{-\lambda}+O(1/p)\). All higher coefficients are \(O((j+1)^2)\) in degree j by geometric expansion, uniformly in the imaginary parts. This proves (2) by multiplying absolute local norms, including the bounded factor at 2.

Define
\[
 c_j=\sum_{\ell n\prod_{\lambda\in I}a_\lambda=j}
           r_\ell\prod_{\lambda\in I}\mu(a_\lambda)a_\lambda^{-\lambda}.
\]
Ordinary coefficient comparison in (2) reduces (1), before the Mellin weights and \(K^{2\eta}\), to bounding
\[
 K\sum_{j\le 2K}\frac{c_j}{j}\sum_{k\ge1}G(jk/K).                          \tag{3}
\]
One has \(|c_j|\ll_\epsilon j^\epsilon\) uniformly in the heights, for fixed \(\eta\): the absolute constant coefficients at primes not dividing j have bounded product, and the others have polynomial growth in the local exponents with absolute constants, giving the elementary divisor bound after convolution.

## 2. Only a narrow range of j needs oscillation

Choose \(0<\tau<.01\) fixed. For \(j>H K^\tau\), collect \(r=jk\) in (3). Since \(\sum_{r\ge1}|W(r/K)|\ll H\) by Schwartz decay, the absolute cost is
\[
 \ll_\epsilon K^{1+\epsilon}H/(HK^\tau)=K^{1-\tau+\epsilon}
\]
by the divisor bound. For \(j\le H K^\tau\) apply Poisson in k:
\[
 K^2\sum_j\frac{c_j}{j^2}\sum_{k\in\mathbb Z}\widehat G(kK/j)
\]
with cyclic Fourier convention. For \(|s|\le M/2\) or \(|s|\ge4M\), \(\widehat G(s)\ll_B T^{O_B(1)}(M+|s|)^{-B}\), by the convolution with the transform of the smooth envelope and the gap of \(\varphi\). All such terms are negligible, since \(M\ge K^{.49}\) and there are only polynomially many j; equivalently insert a smooth cutoff supported in \(1/4<|s|/M<8\), one on the indicated retained band \([1/2,4]\) in modulus. In particular one keeps only
\(H/8\le j\le H K^\tau,\ 1\le |k|\le 8K^\tau\).
For the remaining transform write exactly
\[
 \widehat G(s)=M^{-1}e(-s)\,\Phi_M(s/M).
\]
The smooth amplitude including the just inserted cutoff has uniformly bounded derivatives of any fixed order up to \(T^{O(1)}\) per fixed order; this follows by the change \(u=1+v/M\), since the transform of \(\varphi\) is Schwartz. No stationarity approximation is needed. On a dyadic interval \(j\asymp J\) the number of relevant k is \(O(J/H)\), allowing the lower constant \(J/H\gg1\). Here and below partial endpoint intervals are permitted.

## 3. Uniform reciprocal cancellation in the coefficient

For each k with \(|k|K/J\asymp M\), uniformly on all subintervals of \(j\asymp J\),
\[
 \left|\sum_j c_j e(-kK/j)\right|
       \ll_{\eta,\delta} T^{O(1)}J^{1-\kappa}                              \tag{4}
\]
for some \(\kappa>0\) independent of \(\eta\). First remove \(\ell>J^{.01}\) in the convolution by absolute values: its cost is
\(O_\epsilon(J^{1+\epsilon}\sum_{\ell>J^{.01}}|r_\ell|/\ell)
 \ll_{\epsilon,\eta} J^{1-.0025+\epsilon}\).
For the rest choose the largest of the at most three variables \(n,a_\alpha,a_\beta\), breaking ties by a fixed rule. Its size \(Z\) is at least a constant times \(J^{.33}\). Freeze the remaining variables and split this largest variable into dyadic blocks \(\asymp Z\); ties and endpoint restrictions give intervals. The phase in that variable has the form \(e(\pm FZ/y)\), \(F\asymp M\). Since \(Z\ll J\ll K^{.52}\), \(M\ge K^{.49}\), and \(J\gg K^\delta\), we have
\(Z^{3/4}\ll F\ll Z^{C_\delta}\).
Apply the ordinary reciprocal estimate or its Möbius version from FarCofactor §3 with the extension to \(F\gg Z^{3/4}\) in AllPowerCoprime §3. Explicitly the Möbius proof uses the decomposition
\(\mu=2a-a*a*1+(\mu-a)*(\mu-a)*1\), with \(a=\mu\,1_{n\le Z^{.1}}\); in the bilinear term the discarded separation \(<Y Z^{-.025}\) costs a power, and the resulting reciprocal parameter for the remaining pairs exceeds \(Z^{.7}\). Thus the finite-order derivative tests apply uniformly. If the selected variable carries \(y^{-\lambda}\), partial summation costs at most \(O(T)\). Each inner sum therefore saves a fixed power of J over its dyadic length. Summing the other variables costs no more than the corresponding harmonic sums times \(J/\ell\) (the selected dyadic length is comparable to J divided by the frozen product). Summing \(|r_\ell|/\ell\) via (2) and absorbing logarithms proves (4).

Partial summation with \(j^{-2}\Phi_M(kK/(jM))\), whose supremum plus total variation is \(O(T^{O(1)}J^{-2})\), costs per dyadic J at most
\[
 \ll_{\eta,\delta} T^{O(1)}\frac{K^2}{M}\frac{J}{H}J^{-1-\kappa}
      =T^{O(1)}KJ^{-\kappa}.
\]
Since \(J\gg K^\delta\), this is a power saving. Sum over the logarithmically many blocks and the four inclusion-exclusion cases. The polynomial losses in T are absorbed by the rapidly decreasing Mellin transforms. Taking \(\eta,\epsilon\) sufficiently small depending on \(\delta,\kappa,\tau\) absorbs the \(K^{2\eta}\) and completes (1). The exponents need not be uniform as \(\delta\to0\).

The proof uses reciprocal cancellation only in the local-density model. It does not transfer the same independent long variable into a given actual prime-pair correlation.
