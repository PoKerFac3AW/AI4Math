# Dirichlet GRH: simultaneous residue masks on small-divisor rows through the half-power range

Paper theorem on the **true prime-pair discrepancy**. This extends ResidueDilationRows to the wider smooth asymmetric bridge, using HalfPrimeBridge and lane1/JointSmoothLocalHalf. Dirichlet GRH (including ordinary RH) is used here. No assumption on pairs of zeros. Let
\[
 K^\delta\le M\le K^{1/2-\delta},\quad 0<\delta<1/4,\quad
 Q=K^{\delta/4},\quad D=CM,\quad C\ge64,\quad A=DQ,\quad
 P_1=K/A,\quad P_2=K/A^2 .
\]
For large K, \(P_2\gg K^{3\delta/2}\) exceeds Q. The threshold function \(\omega\), b, e and the shell norm are as in HalfPrimeBridge, and \(h(m)=\varphi(m/M)/M\) is a smooth shell, \(W(u)=\int h(m)e(m(u-1))dm\).

For \((d,e)=1,\ d,e\ge2\) define the real-prime input and local model
\[
 T_{de}(r)=\sum_{dp+ep'=r}(\log p)(\log p')\,b(dp/K)b(ep'/K)
                   \omega(p/P_1)\omega(p'/P_2),\qquad
 R_{de}(r)=T_{de}(r)-\frac K{de}\mathfrak S_{de}(r) F_{de}(r/K),
\]
where the sum runs over ordered primes, \(\mathfrak S_{de}\) is the full singular series of SmoothLocalFifth, and
\[
 F_{de}(u)=\int b(v)b(u-v)\omega(Av/d)\omega(A^2(u-v)/e)\,dv.
\]
Always \(d<A,e<A^2\) on nonzero support. Then
\[
 \boxed{\displaystyle
 \sum_{2\le q\le Q}\sum_{a\bmod q}\left|
   \sum_{\substack{d,e\ge2,\ (d,e)=1\\q\mid d}}
   \sum_{r\equiv a\bmod q} W(r/K)R_{de}(r)
             \right|\ll_{\epsilon,\delta} K^{1-3\delta/16+\epsilon}.}       \tag{1}
\]
The same bound holds for the prime part alone or the local term alone. Independently chosen masks of modulus at most one on the output residues are allowed. The estimate is not an assertion for q=1. In particular, for any \(2\le J\le Q\) one can remove all rows with \((d,J)>1\) by inclusion-exclusion; this last **unmasked** special case already follows under ordinary RH. The extra reach of Dirichlet GRH is simultaneous arbitrary periodic masks of the actual total \(dp+ep'\).

The signed sum without restrictions on d beyond coprimality and \(d,e\ge2\) still equals the original packet up to a power saving: the proof of HalfPrimeBridge (1) applies with D replaced by A, since \(P_2=K/A^2\) and \(A\ge CM\). The factor \(M^{1/4}A^{1/4}\) replaces \(O(M^{1/2})\) there. The unmasked local model satisfies JointSmoothLocalHalf. Hence (1) concerns actual rows in a valid representation of the full packet.

## 1. Twisted right-hand arithmetic input

Let \(\chi\) be any character modulo \(q\le Q\), and put
\[
 T^\chi_{P,e}=\sum_p \chi(ep)(\log p)\omega(p/P)b(ep/K)e(mep/K),
 \qquad L^\chi_{P,g}=\sum_{g\mid e} T^\chi_{P,e}.
\]
Write \(e(t)\) for the cyclic exponential, distinct from the integer index. If \((g,q)>1\), the latter sum is zero. Otherwise, when \(K/(gP)\ge CMq\), Dirichlet GRH gives
\[
 \|L^\chi_{P,g}\|_M\ll_\epsilon
       K^\epsilon (K/g)^{1/4}(qM)^{1/4}.                                \tag{2}
\]
Indeed put \(X=K/g\). The complete von Mangoldt convolution has weight \(\chi(g)\chi(n)\log n\) at product n. Its smooth modulated sum is rapidly small by Poisson: expand the period q, noting \(X/q\ge CMP\). For the low part \((1-\omega(n/P))\Lambda(n)\), Poisson in the remaining factor works since \(X/(nq)\ge CM/2\) and there are at most q periodic harmonics. Thus the only remaining input is minus the prime powers of exponent at least two with the exact character \(\chi(gap^j)\) at cofactor a. Its Mellin series is
\[
 \chi(g)L(s,\chi)\sum_{p,j\ge2}\chi^j(p)(\log p)\omega(p^j/P)\xi(p^j/K)p^{-js},
\]
where \(\xi=1\) through 1 and is zero from 2. Shift to \(\sigma=1/4+\eta\), \(0<\eta<1/8\), as in HalfPrimeBridge §1. A possible pole at 1 contributes negligibly. At \(|t|\asymp M\) the prime polynomial costs \(K^\epsilon\): for \(j=2,3\), apply the smooth explicit formula to the primitive inducer of \(\chi^j\) on each dyadic prime block, since \(j\sigma>1/2\). The pole if present decays rapidly in M, and a block \(p\asymp Z\) contributes at most \(O(Z^{1/2-j\sigma}\log(2qM))\) from zeros by the unit count and two integrations by parts. Auxiliary higher powers cost \(O(Z^{1/2-j\sigma})\); imprimitive exceptions cost at most \(O(\log^2(2K))\). For \(j\ge4\) use absolute convergence. Dirichlet GRH implies \(L(\sigma+it,\chi)\ll_\epsilon(qM)^{1/4}K^\epsilon\) by the primitive functional equation and subpower growth to the right of \(1/2\); missing local factors cost \(K^{o(1)}\) at fixed positive real part. The subpower estimate follows as for zeta by a zero-free disk centered at \(2+it\) extending a fixed distance short of \(1/2\), polynomial growth in conductor and height, Borel–Carathéodory and three circles. The common t truncation and two Plancherel steps of HalfPrimeBridge §1 now prove (2), choosing \(\eta\) sufficiently small.

Also \(\|T^\chi_{P_2,1}\|_M\ll\sqrt K\log(2K)\) by the explicit formula with the ordinary prime variable and Plancherel in m as in QuarterPrimeBridge (4), using the Dirichlet unit count. All profile supports are away from zero and smooth. No pole estimate at m=0 is needed.

## 2. The saving on actual primes

For each q one may test against an arbitrary q-periodic \(|\theta|\le1\), then optimize the phases to obtain the sum of absolute values over residues. On these rows \(q\mid d\), so \(r\equiv ep'\pmod q\), a unit since \((d,e)=1,\ p'>P_2>Q\). Expand \(\theta\) on the unit group; the absolute sum of its normalized character coefficients is at most \(\sqrt{\phi(q)}\). For a fixed character, Möbius inversion of the coprimality restriction gives at each m
\[
 \sum_{\substack{g\le A/q\\(g,q)=1}}\mu(g)L_{P_1,gq}
          \big(L^\chi_{P_2,g}-1_{g=1}T^\chi_{P_2,1}\big).
\]
Indeed \(g\mid e\) implies \((g,q)=1\) on the character support, and \(g\mid d,\ q\mid d\) is then \(gq\mid d\). The left d=1 term is absent. In particular the special g=1 term contains the small \(L_{P_1,q}\), not the unrestricted prime packet \(T_{P_1,1}\).

Use (2) on the right throughout, since \(A^2/g\ge Aq\ge CMq\); apply HalfPrimeBridge (3) on the left. By Cauchy in m their products contribute at most
\[
 \ll K^{3/4+\epsilon} M^{1/4} q^{-1/4}
                 \sum_{g\le A/q}g^{-3/4}
 \ll K^{3/4+\epsilon} M^{1/4} A^{1/4} q^{-1/2}.
\]
For the subtracted term use HalfPrimeBridge (4) on the left since \(A/q\ge CM\); it costs \(O(K^{3/4+\epsilon} M^{1/4} q^{-1/4})\). Multiplying both by \(\sqrt q\) and summing over q bounds the total by
\[
 O_\epsilon(K^{3/4+\epsilon} M^{1/2} Q^{5/4})
      \ll K^{1-3\delta/16+\epsilon}.
\]

## 3. The full singular series on these rows

Here one must retain the signed sum in d,e. For a character \(\chi\bmod q\), twist the local Dirichlet series in r by \(\chi(r)\). Nonunit residues already vanish by the local factor for \(q\mid d\). The factorization in JointSmoothLocalHalf applies with common factor
\[
 L(s,\chi)L(1+s,\chi)/L(2+2s,\chi^2)
\]
and its local variables \(x=\chi(p)p^{-1-s}\), \(p^{-s}\) replaced by \(\chi(p)p^{-s}\). At 2 the unramified factor is \(2\chi(2)2^{-s}/(1+x)\) when \(2\nmid de\); the ramified factor is \(2(1-\chi(2)2^{-s})/(1+x)\). This follows directly by summing the divisibility conditions of the real coprime singular series, not by imposing an independent unit constraint twice.

Move s first for each finite pair to \(\Re s=-1/2+\eta\). Possible principal poles at 0 and 1 are negligible by the frequency gap. The reciprocal L-factor is absolutely convergent at \(2+2\Re s>1\). At each \(p^a\parallel q\), the required \(p^a\mid d,\ p\nmid e\) inserts precisely
\[
 \frac{p}{p-1}\frac{p^{-aw}}{1-p^{-w}}
\]
in the cofactor series with variables \(d^{-w}e^{-z}\), because \(\chi(p)=0\). On \(\Re w,\Re z\ge1+\eta\) all these factors together cost \(O_\epsilon(q^{-1}K^\epsilon)\). For \(p\nmid q\) the same first-order expansion as JointSmoothLocalHalf extracts \(1/(L(w+s,\chi)L(z+s,\chi))\), leaving \(1+O_\eta(p^{-1-\eta})\). Subtracting the e=1 series works with just the first inverse L; there is no d=1 series. Dirichlet GRH gives the same subpower bounds for these inverse L-factors in \(\Re(w+s),\Re(z+s)\ge1/2+2\eta\), with the conductor included. For bounded heights this follows by the same zero-free disk for nonprincipal primitive characters, and the regular reciprocal at 1 for the principal one.

Use the double Mellin inversion of the two cutoffs as in JointSmoothLocalHalf, now on \(\Re w=\Re z=1+\eta\) for the cofactor series. The cofactor sum and all fixed u-derivatives of its physical envelope cost \(\ll_{\epsilon,\eta}q^{-1}K^{2\eta+\epsilon}(2+|\Im s|)^\epsilon\). Outside \(c_b M\le|\Im s|\le C_b M\) integrate by parts against the phase \(2\pi m(u-1)+\Im s\log u\) before m integration; the derivative on the fixed support is separated from zero there. On this retained interval the common L-factor costs at most
\(O_{\eta,\epsilon}(qM)^{1+\epsilon}\) by the functional equation and GRH. For imprimitive L at negative real part the missing factors can grow, but if the primitive conductor is f, their cost is \(\ll_\epsilon(q/f)^{1/2+\epsilon}\), absorbed by replacing f with q in the primitive functional-equation bound. The u integral against W costs \(O(M^{-1})\) times the profile bound by Schwartz localization. Hence the local term, including \(K^{1+s}\), costs \(O_\epsilon(K^{1/2+\epsilon} M)\) per character after choosing \(\eta\) small. Summing with the \(\sqrt q\) Fourier cost gives \(O_\epsilon(K^{1/2+\epsilon}M Q^{3/2})\), smaller than (1). This completes the stated estimate.

No bound for all unmasked rows has been inferred. In particular even allowing Dirichlet GRH does not estimate the common principal-principal product at q=1 here.
