# Both coprime prime bridges up to every fixed power below one half

Paper theorem under ordinary RH. This improves the small-g part of QuarterPrimeBridge.md and, independently, proves an asymmetric variant with no oscillatory summation in g and no smoothness requirement on the frequency mask. Smooth transition in the prime variable is retained. This does not estimate the resulting coprime prime-pair discrepancy.

Keep \(b\in C_c^\infty((0,1)),\ e(v)=\exp(2\pi i v)\), \(S_m(K)=\sum_{n\ge1}(\Lambda(n)-1)b(n/K)e(mn/K)\). Fix \(0<\delta<1/4\) and
\[
 K^\delta\le M\le K^{1/2-\delta}.
\]
Use a fixed smooth \(\omega\) on the positive line equal to zero through 1, one from 2, and define
\[
 T_{P,d}(m)=\sum_{p\ {\rm prime}}\omega(p/P)(\log p)b(dp/K)e(mdp/K),
 \quad L_{P,g}(m)=\sum_{g\mid d} T_{P,d}(m),\quad
 \|f\|_M^2=\frac1M\int_{M\le |m|\le2M}|f(m)|^2dm .
\]
For any fixed \(C\ge64\), set \(D=CM,\ P_1=K/D,\ P_2=K/D^2\). Then
\[
 \frac1M\int_{M\le|m|\le2M}
 \left|S_m(K)^2-
   \sum_{\substack{d,e\ge2\\(d,e)=1}}T_{P_1,d}(m)T_{P_2,e}(m)
 \right|dm
 \ll_{\epsilon,\delta} K^{3/4+\epsilon}M^{1/2}.                         \tag{1}
\]
The upper support is \(d<D,\ e<D^2\), with **unit cofactor weights**. Hence (1) permits any shell mask bounded by \(1/M\), including the forward signed factor. At the endpoint \(K^{1/2-\delta}\), choosing \(\epsilon<\delta/2\) gives a power saving.

For completeness a *common* threshold also works for \(h(m)=\varphi(m/M)/M\) with a fixed smooth profile supported in \(1\le|v|\le2\):
\[
 \left|\int h(m)e(-m)\left[S_m(K)^2-
  \sum_{\substack{d,e\ge2\\(d,e)=1}}T_{P,d}(m)T_{P,e}(m)\right]dm\right|
 \ll_{\epsilon,\delta}K^\epsilon\left(\frac K{\sqrt P}+\sqrt{KP}\,M+
                       K^{3/4}M^{1/4}\right).                           \tag{2}
\]
Take \(P=\sqrt K/M\) to obtain the order in (1). This second version uses the large-g part of QuarterPrimeBridge and does **not** put absolute values inside the m integral. In both statements factors intrinsic to the fixed profiles are implicit.

## 1. Two Mellin–Plancherel estimates

For the stated thresholds, one has
\[
 \|L_{P,g}\|_M\ll_\epsilon K^\epsilon (K/g)^{1/2}
             \quad (1\le g\le K/P),                                      \tag{3}
\]
\[
 \|L_{P,g}\|_M\ll_\epsilon K^\epsilon (K/g)^{1/4}M^{1/4}
             \quad (1\le g\le K/(CMP)).                                 \tag{4}
\]
Indeed all thresholds are bounded below by a fixed positive power of K and \(2P=o(K)\). For (4), as in UnweightedCoprimeBridge, apply \(\Lambda*1=\log\) with \(X=K/g\) and subtract the low part \((1-\omega(n/P))\Lambda(n)\). Poisson in the product variable is rapidly small since \(X\ge CMP\), and for each \(n\le2P\) Poisson in the cofactor is rapidly small since \(X/n\ge CM/2\). This gives
\[
 L_{P,g}(m)=-\sum_{a\ge1}\sum_{p,\ j\ge2}(\log p)\omega(p^j/P)
           b(ap^j/X)e(map^j/X)+O_B(K^{-B}).                              \tag{5}
\]
Here p is prime, and the m in \(e(map^j/X)\) is multiplied by a. The low-part deletion is valid before taking norms. For (3) use the defining prime sum over a directly with \(j=1\).

Take \(\xi\) smooth, one through 1 and zero from 2. Write
\[
 A_J(s)=\sum_{p,\ j\in J}(\log p)\omega(p^j/P)\xi(p^j/K)p^{-js},
 \qquad B_m(s)=\int b(x)e(mx)x^{s-1}dx ,
\]
where \(J=\{1\}\) in (3) and \(J=\{2,3,\ldots\}\) in (4). The extra cutoff is exact as \(p^j\le X\le K\) in each nonzero term. The series in a produces \(\zeta(s)\). Mellin inversion on \(\Re s=2\) thus gives, up to sign and the negligible error of (5),
\[
 (2\pi i)^{-1}\int_{(2)} X^s\zeta(s)A_J(s)B_m(s)\,ds .
\]
Shift to \(\sigma=1/2+\eta\) in (3), \(1/4+\eta\) in (4), with fixed \(0<\eta<1/8\) chosen sufficiently small. The polynomial \(A_J\) is entire. The pole at 1 costs \(O_B(K^{-B})\) by rapid decay of \(B_m(1)\) in M. On the new line retain only
\(I=\{t:c_bM\le |t|\le C_bM\}\)
for sufficiently small and large fixed constants respectively. This interval is **independent of m**. Outside it the logarithmic derivative of the phase of \(B_m(\sigma+it)\) has modulus \(\gg |t|+M\), so repeated integration by parts absorbs all polynomial losses. The same decay at high t justifies the shift.

Uniformly for \(t\in I\),
\[
 |A_J(\sigma+it)|\ll_{\eta,b,\delta}\log^2(2K).
\]
For \(j=1\) in (3) and \(j=2,3\) in (4) we have \(j\sigma>1/2\). On every smooth dyadic prime block \(p\asymp Z\) the RH explicit formula for the full von Mangoldt sum gives a pole term \(O_B(Z^{1-j\sigma}(1+|jt|)^{-B})\) and a zero sum
\[
 \ll Z^{1/2-j\sigma}\sum_\gamma(1+|\gamma-jt|)^{-2}
 \ll Z^{1/2-j\sigma}\log(2+|jt|).
\]
This follows by log-coordinate integration by parts and the unit zero count. The smooth cutoff derivatives in scaled coordinates are uniform since \(j\le3\) and the transitions are on their own dyadic scales. The trivial correction is smaller and higher powers in this auxiliary sum cost \(O(Z^{1/2-j\sigma})\) by Chebyshev. Sum over \(O(\log K)\) blocks, all away from the origin for large K. In (4) the whole part \(j\ge4\) is bounded by the absolutely convergent \(\sum_p(\log p)p^{-4\sigma}/(1-p^{-\sigma})\). Under RH, \(\zeta(\sigma+it)\ll_{\eta,\epsilon} K^\epsilon\) in (3) and \(\ll_{\eta,\epsilon} M^{1/4}K^\epsilon\) in (4) by the functional equation and the RH subpower bound to the right of \(1/2\).

Write \(D_X(t)=1_I(t)X^{it}\zeta(\sigma+it)A_J(\sigma+it)\). By Plancherel in m followed by Plancherel in \(\log x\),
\[
 \int_{\mathbb R}\left|\int D_X(t)B_m(\sigma+it)\,dt\right|^2dm
 =\int |b(x)x^{\sigma-1}|^2\left|\int D_X(t)e^{it\log x}dt\right|^2 dx
 \ll_b\int_I |D_X(t)|^2dt.
\]
Only the truncated main expression is extended to the full m-line; the earlier errors are estimated just on the shell. Since \(|I|=O(M)\), restoring \(X^\sigma\), dividing the square by M and taking square roots proves (3)–(4), rechoosing the small exponents. In particular no factor \(\sqrt M\) for summing over cofactors is introduced.

## 2. The two bridges

For both thresholds the d=1 term equals the full prime-only packet on the shell for large K. As in QuarterPrimeBridge (4), Plancherel on the explicit formula for the first three exponents and Chebyshev for the rest give
\(\|T_{P,1}\|_M\ll\sqrt K\log(2K)\) and
\(\|S_m(K)-T_{P,1}\|_M\ll K^{1/4}\log(2K)\).
The unweighted lattice is negligible since \(M=o(K)\).

In (1), the g=1 term in Möbius inversion is
\((L_{P_1,1}-T_{P_1,1})(L_{P_2,1}-T_{P_2,1})\).
Both L terms satisfy (4) and hence the replacement by \(S_m(K)^2\) costs \(O_\epsilon(K^{3/4+\epsilon} M^{1/4})\) in the normalized absolute integral. For \(g\ge2\) any nonzero term has \(g<D\) by the left support. Crucially \(K/(CMP_2)=D\), so (4) holds on the **right** throughout. Using (3) on the left,
\[
 \sum_{2\le g<D}\|L_{P_1,g}\|_M\|L_{P_2,g}\|_M
 \ll_\epsilon K^{3/4+\epsilon} M^{1/4}\sum_{g<D}g^{-3/4}
 \ll K^{3/4+\epsilon}M^{1/2}.
\]
Each g is charged separately by Cauchy. This proves (1), and even allows any bounded weights on the g terms of the Möbius expansion as long as g=1 is unchanged.

For (2) take \(P=\sqrt K/M\) (more generally \(P\) and \(K/(CMP)\) both growing at fixed positive power rates). The same g=1 argument applies. Squaring (4) through \(Y=K/(CMP)\) costs
\(O_\epsilon(K^{1/2+\epsilon}\sqrt M\sqrt Y)=O_\epsilon(K^{1+\epsilon}/\sqrt P)\).
The large-g estimate of QuarterPrimeBridge §2 is \(O_\epsilon(\sqrt{KP}M K^\epsilon)\); its proof needs only that M and Y grow at fixed power rates, \(P\ge K^\delta\) up to a fixed exponent adjustment, \(2P=o(K)\), and the smooth frequency cutoff. No quarter-power restriction occurs in that estimate. This proves (2). Neither case claims a power saving at the exact endpoint \(M=K^{1/2}\).
