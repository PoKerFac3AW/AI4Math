# The all-power fixed-centre signed discrepancy, with both bridges aligned

Analytic summary, not the completed theorem and not a Lean check of the analytic claims. Fix \(b\in C_c^\infty((0,1))\), a smooth \(\varphi\) supported in \(1\le |v|\le2\), \(0<\delta<1/2\), \(0<\nu<\delta/4\) and constant \(C\ge64\). Work at a fixed integer \(K\) and \(K^\delta\le M\le K^{1-\delta}\). Set \(P=K/(CMK^\nu)\), \(D_*=K/P\), and let \(\omega\) be smooth zero through 1 and one from 2. Write \(e(t)=e^{2\pi it}\). Use
\[
 W(u)=\int\varphi(v)e(Mv(u-1))\,dv,\quad
 b_d(v)=b(v)\omega(D_*v/d),\quad F_{de}=b_d*b_e.
\]
Define the actual weighted pair count
\[
 T_{de}(r)=\sum_{\substack{p,p'\ {\rm prime}\\dp+ep'=r}}
 (\log p)(\log p')\,\omega(p/P)\omega(p'/P)b(dp/K)b(ep'/K).
\]
For coprime \(d,e\), the usual actual local prediction is \(\mathfrak S_{de}(r)\,K F_{de}(r/K)/(de)\), where \(\mathfrak S_{de}(r)=\sum_q c_q(r)c_q(d)c_q(e)/\phi(q)^2\) and \(c_q\) is the Ramanujan sum. These are not claims of prime-pair asymptotics.

On ordinary RH the two audited bridges \( \texttt{AllPowerCoprime}\) and \( \texttt{AllPowerLocal}\) give, for some \(c>0\),
\[
 \int_{\mathbb R}\frac{\varphi(m/M)}M e(-m)
    S_m(K)^2\,dm
 =
 \sum_{\substack{d,e\ge2\\(d,e)=1}}\sum_{r\ge1}
 W(r/K)\left[T_{de}(r)-\frac K{de}\mathfrak S_{de}(r)F_{de}(r/K)\right]
       +O(K^{1-c}).
\]
The definition of \(S_m(K)\) is the same throughout: \(\sum_n(\Lambda(n)-1)b(n/K)e(mn/K)\). Actual product and local model use the **same** prime windows, fixed center, cutoff \(P\), and ordered-pair convention. Only \(d,e<D_*\) matter. The arithmetic term removed in this comparison is the *entire signed local model*, not the absolute discrepancy at a single sum. Choose an imaginary odd \(\varphi\) for a real odd \(W\), as in the reflected signed component; nothing in the two bridges requires taking its absolute value.

The price left to prove is a bound for the displayed signed summed discrepancy uniformly in K and M. For instance \(O(K\log(2K))\) per dyadic smooth packet would suffice to sum this interior frequency range into \(O(K\log^2(2K))\). This is a sufficient requirement, not proved here and not a statement that frequencies outside all fixed-power bands are already handled.

Audited Lean support from Stage 35 (finite coprime packet, variance polarization, Abel step) has no additional axioms. In particular the proof of the displayed analytic reductions is not a claim that the original Lean theorem has compiled.

