# Signed dilation cancellation for true prime weights

Paper-level lemma; not Lean-verified. This is an arithmetic constraint on spikes, not a bound on the complete triangle.

Let \(w\in C^\infty_c((0,1))\), \(e(t)=e^{2\pi it}\), \(X\ge2\), \(H=X|\theta|\), and \(1\le Y\le X\) with \(Y|\theta|\le 1/2\). For every \(A>1\),
\[
\sum_{m\ge1}\sum_{d>Y}\Lambda(d)w(md/X)e(md\theta)
=O_{w,A}\!\left(X\log(2X)(1+H)^{-A}\right).
\]
This is a complex cancellation identity, not an estimate obtained by taking the absolute values of the individual long-prime transforms indexed by \(m\).

**Proof.** The exact divisor identity \(\sum_{d\mid n}\Lambda(d)=\log n\) replaces the sum before the cutoff by \(\sum_n \log n\,w(n/X)e(n\theta)\). This is \(O_{w,A}(X\log(2X)(1+H)^{-A})\) by Poisson summation applied to the smooth function \(t\mapsto w(t)(\log X+\log t)\); the supports avoid \(t=0\), and \(|\theta|\le 1/2\). For every removed \(1\le d\le Y\), use
\[
\sum_m w(dm/X)e(dm\theta)=\frac{X}{d}
\sum_{k\in\mathbb Z}\widehat w\!\left(\frac{X}{d}(k-d\theta)\right).
\]
The sum over integers \(m\) equals the positive-\(m\) sum because of support. Since \(|d\theta|\le1/2\), the \(k=0\) term is \(O((1+H)^{-A})\), and the others sum to \(O((1+X/d)^{-A})\), also \(O((1+H)^{-A})\). Chebyshev and partial summation give \(\sum_{d\le Y}\Lambda(d)/d\ll\log(2Y)\). Combining the bounds proves the claim.

**Tail length and powers.** If \(1\le H\le X/2\), choose \(Y=X/(2H)\). Then the long side uses only \(m<2H\). Replacing \(\Lambda(d)\) on that side by \((\log d)1_{d\text{ prime}}\) costs \(O_w(X/\sqrt Y)=O_w(\sqrt{XH})\), by counting multiples with the trivial interval bound \(X/d\) and using \(\sum_{p^k>Y,k\ge2}(\log p)p^{-k}\ll Y^{-1/2}\). The latter follows by dyadic summation from \(\sum_{p^k\le U,k\ge2}\log p\ll\sqrt U\).

**Interpretation.** If the \(m=1\) contribution is large, the true signed transforms with frequency \(m\theta\) and length \(X/m\) must add nearly to its negative (up to the explicitly retained prime-power error when working just with primes). Poisson on the long side localizes its possible aliases near \(d=k/\theta\), of characteristic width \(d/H\). This couples additive phases and multiplicative lengths; exact prime support alone cannot give it because the log weights enter the divisor identity.

**No shortcut from positivity.** Replacing \(w\) by an even smooth positive-definite window and pairing positive and negative \(m\) introduces the zero term \(\tfrac12w(0)\sum_{d\le X}\Lambda(d)\), of order \(X\) for fixed nonzero \(w\). A nonzero positive-definite window cannot vanish at zero. This attempted unsigned budget thus loses the feature that made the original identity useful. The missing estimate is an obstruction to a coherent cancellation by the \(m>1\) terms at the true signed-triangle scale. No statement here establishes that obstruction.

**Joint residue-alphabet extension.** For \(q\ge1\) and \(qY|\theta|\le1/2\), the same estimate in \(H=X|\theta|\) holds with \(\theta+a/q\) in the exponential, uniformly over \(a\bmod q\). For every \(d\le Y\), \(da/q\) is either integral, giving nearest-alias distance \(d|\theta|\), or has distance at least \(1/q\) from the integers. In the latter case, \(d|\theta|\le1/(2q)\), so the perturbed distance is still at least \(d|\theta|\). Non-nearest aliases contribute the same \(O((1+X/d)^{-A})\) budget as above, allowing two nearest aliases in case of ties. The log source at \(d=1\) satisfies the same observation. Taking the finite Fourier combination \(q^{-1}\sum_{a\bmod q} e(-ra/q)\) proves the bound for the long-factor transform restricted to \(md\equiv r\pmod q\), with no extra factor of \(q\). For \(q\) prime and \(q\le Y\), the long-prime portion of the \(r=0\) constraint picks out \(q\mid m\) exactly. The cost is the cutoff \(Y\le X/(2qH)\); thus it does not isolate \(m=1\) without introducing additional transfers.

