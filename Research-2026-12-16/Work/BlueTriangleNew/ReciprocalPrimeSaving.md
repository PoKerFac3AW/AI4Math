# Reciprocal oscillation for genuine prime weights

Unconditional paper lemma; the proof uses the same elementary differencing and Type I/II geometry as Section 3 of FarCofactor.md, with a different Vaughan decomposition. This is not an assumption of prime randomness or a proof of the full triangle.

For fixed \(\kappa>0,C>1\), \(P\) sufficiently large, and
\(P^\kappa\le |F|/P\le P^C\), there exists \(c>0\) depending only on \(\kappa,C\) such that
\[
  \sup_{I\subset[P,2P]}
  \left|\sum_{p\in I}(\log p)e(F/p)\right|\ll_{\kappa,C} P^{1-c},
 \qquad e(v)=\exp(2\pi i v).
\]
The same holds with \((\log p)^2\) after slightly decreasing c, and with a smooth weight of bounded supremum and variation (or a stated polynomial derivative cost via partial summation).

## The unweighted reciprocal bound

For dyadic summation points \(n\asymp Z,\ P^{.09}\ll Z\ll P\), and any interval within that block, let the normalized amplitude \(A=|F'|/Z\) of \(e(F'/n)\) satisfy \(P^{\kappa'}\le A\le P^{C'}\) for fixed \(\kappa'>0,C'<\infty\). This has a fixed power saving relative to Z. If \(A\le Z^{3/2}\) the second derivative test gives \(O(\sqrt A+Z/\sqrt A)\), which saves a power. Otherwise take \(k=\lceil 2\log A/\log Z\rceil\), bounded in terms of \(C'\), and difference \(k\) times with shifts up to \(B=\lfloor Z(Z/A)^{1/k}\rfloor\). For fixed k, \(Z^{.49}\ll B=o(Z)\) with a fixed power in the upper saving. The fraction of tuples with some shift \(<BZ^{-1/(4k)}\) is \(O_k(Z^{-1/(4k)})\). For the other tuples, the difference phase has second derivative between constants times \(Z^{-5/4}\) and \(Z^{-1}\), because the \((k+2)\)-th derivative of a reciprocal has constant sign and size \(\asymp_k A/Z^{k+2}\) throughout the enlarged interval. Use the second derivative test there. Repeated normalized differencing and Jensen then give a power saving on the original interval. This argument is uniform for intersections of shifted intervals, including empty ones.

## Vaughan decomposition and the signs

Let \(U=P^{1/10}\), with \(a=\mu\,1_{[1,U]}\), \(b_1=\mu-a\), \(l=\Lambda\,1_{[1,U]}\), \(j=\Lambda-l\). The Dirichlet-convolution identity is
\[
 \Lambda=a*\log+l-a*1*l+b_1*1*j.
\]
It follows immediately by writing \(b_1*1=\varepsilon-a*1\) and \(\Lambda=\mu*\log\), with \(\varepsilon\) the convolution unit; see also the Vaughan framework in https://arxiv.org/abs/1501.05438. The standalone \(l\) vanishes on \([P,2P]\).

* In \(a*\log\) and \(a*l*1\), the product of the short variables is at most \(U^2\). For each such product \(d\), the remaining variable has size \(Z\asymp P/d\), and normalized phase \(|F|/(dZ)\asymp |F|/P\). The previous bound and partial summation for \(\log\) give a saving on each inner interval. Summing the short variables costs logarithms because each inner length is \(O(P/d)\) and the coefficient majorants are \(1\) for \(a\) and \(\log\) for \(l\).
* In \(b_1*(1*j)\), both factors exceed \(U\) and are \(\ll P/U\); the coefficient bounds are 1 and \(\log n\), the latter because \(\sum_{q\mid n}\Lambda(q)=\log n\). In blocks \(ab\asymp P\) of lengths \(A,B\), Cauchy in the a-variable produces the phase \(F(1/b-1/b')/a\). The fraction with \(|b-b'|\le B P^{-\kappa/2}\) is \(O(P^{-\kappa/2}+1/B)\). Otherwise its normalized amplitude for \(a\asymp A\) is \(\asymp (|F|/P)|b-b'|/B\gg P^{\kappa/2}\); the unweighted reciprocal bound again applies. The product restrictions give intersections of intervals in a, so the bound with arbitrary interval endpoints is enough. The square root and block sums preserve a positive saving.

Finally the non-prime powers in the initial \(\Lambda\) sum have total \(O(\sqrt P\log^2 P)\), by Chebyshev and dyadic counting. Partial summation gives the extra logarithm or smooth amplitude variant. This supplies the true prime-weight version required when two Poisson aliases force \(p=p'\); it does not bound the distinct-alias off-diagonal.

