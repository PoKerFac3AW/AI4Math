# An unweighted bridge to coprime true-prime pairs

Ordinary RH suffices. This proves that the common-factor part of a raw, **unweighted** prime-pair expansion of a fixed forward packet costs a power saving. It does not control the signed paired discrepancy on the coprime part, nor the full range of frequencies of the original theorem.

Fix \(b\in C_c^\infty((0,1))\), a smooth compact profile \(\varphi\) in \(1\le |v|\le2\), and \(h(m)=\varphi(m/M)/M\). Suppose \(K^\delta\le M\le K^{.02}\) for a fixed positive \(\delta<.02\); take \(P=K^{.2}\), and \(C\ge32\) fixed. Put \(e(v)=\exp(2\pi i v)\),
\[
 T_d(m)=\sum_{\substack{p>P\\ p\ {\rm prime}}}
  (\log p)b(dp/K)e(mdp/K),\quad
 L_g(m)=\sum_{g\mid d}T_d(m),\quad
 \mathcal B_{de}=\int h(m)e(-m)T_d(m)T_e(m)\,dm .
\]
All variables are finite, effectively \(d<K/P\). The two orientations are identical, without complex conjugation. Then
\[
 \int h(m)e(-m)S_m(K)^2dm
   =\sum_{\substack{d,e\ge2\\(d,e)=1}}\mathcal B_{de}
        +O_{\epsilon,b,\varphi,\delta}(K^{.94+\epsilon})
\]
for every fixed \(\epsilon>0\). In particular this exact packet uses no Selberg cofactor weights.

### Small common moduli

Set \(Y=K/(C M P)\). For \(1\le g\le Y\), applying \(\Lambda*1=\log\) first, the full prime-power multiples sum is
\[
 \sum_{p^j,d':\,j,d'\ge1}(\log p)b(gd'p^j/K)e(mgd'p^j/K)
  =\sum_{n\ge1}\log n\,b(gn/K)e(mgn/K)=O_A(K^{-A}).
\]
This is Poisson at spacing \(g/K\), where the zero harmonic has \(|m|\ge M\gg K^\delta\) and all other harmonics are separated because \(K/g\gg MP\). Similarly each removed \(p^j\le P\) contributes \(O_A(K^{-A})\) after summation in \(d'\), since \(K/(g p^j)\ge C M\).

For the remaining removed powers \(p^j>P,j\ge2\) split smoothly at \(X_g=K/(C M g)\ge P\) with a cutoff one through \(X_g\) and zero from \(2X_g\). The low part is again negligible by the same Poisson in \(d'\) for each actual value \(p^j\), because \(K/(g p^j)\ge CM/2\). For the high part the cutoff \(p^j>P\) is vacuous. On the support, \(1\le d'\le CM\). For \(X=K/(gd')\) the remaining integral envelope in the physical \(p^j/X\) coordinate has bounded derivatives to any fixed order, since its transition only occurs when \(X/X_g\) is in a fixed compact range; it otherwise is flat on b's support. For \(j=2,3\), the ordinary RH explicit formula for the smooth test in the prime variable at scale \(X^{1/j}\), van der Corput in its log coordinate and the unit zero count give \(O(X^{1/(2j)}\sqrt M\log(2K))\), just as in SeparatedPrimeResidual §2. The same bound is valid after removal of powers in the *auxiliary* prime variable, since their mass is \(O(X^{1/(2j)})\). For \(j\ge4\) the total is \(O(X^{1/4}\log(2K))\) by Chebyshev. Consequently,
\[
 |L_g(m)|\ll (K/g)^{1/4}M^{5/4}\log(2K)
\]
for the entire shell, by summing \(d'^{-1/4}\) up to \(CM\). In particular the sum of the integrals of \(|L_g(m)|^2 |h(m)|\) for \(2\le g\le Y\) is
\[
 \ll \sqrt K M^{5/2}\sqrt Y\log^2(2K)
 \ll K M^2 P^{-1/2}\log^2(2K).
\]

### Large common moduli

For \(g>Y\) write
\[
 L_g(m)=\sum_{n\le K/Y} A(n)\,b(gn/K)e(mgn/K),\qquad
 A(n)=\sum_{\substack{p\mid n\\p>P}}\log p\le\log n.
\]
The integrated signed double packet has kernel
\[
 b(gn/K)b(gn'/K)\cdot w(g(n+n')/K-1),\qquad
 w(v)=\int h(m)e(mv)\,dm .
\]
In the g variable this product is bounded, of uniformly bounded total variation and supported in \(g\ll K/(n+n')\): each bump is tested after a linear change of scale, and \(w\) is a fixed Schwartz function tested at \(Mv\). A hard cutoff \(g>Y\) adds at most one bounded jump. On ordinary RH the Mertens bound \(\sum_{n\le t}\mu(n)\ll_\epsilon t^{1/2+\epsilon}\) (e.g. the introduction of https://arxiv.org/abs/1406.7326) therefore bounds the g sum with weight \(\mu(g)\) by \(O_\epsilon(K^\epsilon\sqrt{K/(n+n')})\). Summing over \(n,n'\ll MP\) yields \(O_\epsilon(K^{1/2+\epsilon}(MP)^{3/2})\), as logarithms can be absorbed. No termwise assumption on prime-pair correlations appears.

### Assembly and scope

Möbius inversion for \((d,e)=1\) gives the g=1 contribution \(\int h(m)e(-m)(L_1-T_1)^2dm\), plus \(\sum_{g\ge2}\mu(g)\int h(m)e(-m)L_g(m)^2dm\). The latter is bounded by the preceding two ranges (with exponents .94 and .83 at \(M=K^{.02}\)). For the first term the bound for \(L_1\), and \(|T_1|\ll\sqrt{KM}\log(2K)\), permit the replacement by \(T_1^2\) at cost \(O(K^{.75}M^{7/4}\log^2(2K)+\sqrt K M^{5/2}\log^2(2K))\); these are smaller. Since \(P=o(K)\) and b has compact support away from zero, \(T_1\) is the ordinary prime-only input here. Replacing it by \(S_m(K)\) also costs less than the displayed error by the prime-power bound and Poisson for the unweighted lattice.

The bridge applies directly to the real prime weights and the signed integrated shell at a fixed K; it does not assert any new equidistribution of the surviving coprime prime pairs. In addition it does not enforce widely separated d and e in this particular **unweighted** representation. That separation belongs to a different exact representation with two different weights.


### The usable frequency interval is wider than the illustrative numbers

Nothing above requires \(P=K^{.2}\) or the upper bound \(K^{.02}\) specifically, provided \(P\) and \(M\) grow by fixed powers, \(CMP=o(K)\), and the powers are chosen to make the errors useful. On one shell choose \(P=(KM)^{1/4}\). Then the two majorant errors balance at
\[
 K^{7/8+\epsilon} M^{15/8}.
\]
The g=1 error terms are smaller on this range. Thus the raw coprime representation has a power saving for every fixed \(\delta,\nu>0\) with \(K^\delta\le M\le K^{1/15-\nu}\), with the cutoff chosen separately on the actual fixed shell. This does not assert the same cutoff on all shells simultaneously or remove the signed coprime part.

