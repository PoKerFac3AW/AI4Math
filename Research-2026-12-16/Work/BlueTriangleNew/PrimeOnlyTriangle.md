# Stage 27: prime bases above sqrt(K) in the exact centered triangle

Set \(K=N\) provisionally, i.e. K is the frozen sum cutoff, not the zero-height cutoff. All sums are ordered and include \(a+b=N\). RH is the only hypothesis. The following is a paper proof, not Lean-checked in this stage.

Write \(f(n)=\Lambda(n)-1\) and, for \(n\le N\), let \(h(n)=\log p\) if \(n=p^k\) with \(p\le\sqrt N\), and \(0\) otherwise. Put \(g=f-h\). For \(n\le N\), \(g(n)=1_{n\text{ prime},\,n>\sqrt N}\log n-1\) exactly, since every prime power of exponent at least two has base at most \(\sqrt N\). In particular the uniform \(-1\) is retained at every integer.

Let \(Q_N(u,v)=\sum_{a,b\ge1,\ a+b\le N}u(a)v(b)\). Symmetry gives the exact identity
\[
 Q_N(f,f)-Q_N(g,g)
 =2\sum_{1\le a\le N}h(a)\sum_{1\le b\le N-a}(\Lambda(b)-1)-Q_N(h,h).
\]
By the Chebyshev bound the mass of \(h\) is
\[
 \vartheta(\sqrt N)+\sum_{2\le j\le\log_2 N}\vartheta(N^{1/j})
 \ll \sqrt N+N^{1/3}\log(2N)\ll\sqrt N .
\]
The RH prime-number error bounds every inner partial sum by \(C\sqrt N\log^2(2N)\) (and it is zero for an empty sum). Positivity bounds \(Q_N(h,h)\le(\sum h)^2\ll N\). Therefore
\[
 Q_N(f,f)=Q_N(g,g)+O(N\log^2(2N)).
\]
The target is equivalent, in both directions, to the estimate with precisely these large prime bases. This result is independent of any frequency argument or smoothing.

## What the line Re(s)=1 proves, and what it does not (see LineOneExtractor.md)

For \(\sqrt K<p\le K\), with weight \(1/p\), the phase defect relative to the best common angle is \(\sum_p p^{-1}-|\sum_p p^{-1-it}|\). Uniformly at each \(1\le |t|\le K^A\) for every fixed \(A\), it is \(\log 2+O_A(1/\log K)\) under RH. The exact positive-frequency projection of the magnitude \(\log|\zeta(1+it)|\), checked with smooth test weights, recovers the complex prime polynomial. A single pointwise value or bound on the magnitude is not that projection.

Two separate cautions. For fixed \(K\) and unbounded heights the finite prime polynomial does re-align arbitrarily well (simultaneous approximation), so uniform exclusion is only for a quantified height range. And the frequency recovered from height \(t\) is \(t\log p\), not the additive phase \(2\pi\alpha p\) in the triangle. In zero coordinates, the Re(s)=1 estimate puts a damped weight at \(\log p\) (Poisson multiplier \(p^{-1/2}\)), so an exact universal linear inverse on \(p>\sqrt K\) amplifies sup-norm errors by at least \(K^{1/4}\). This does not rule out arithmetic cancellation with the actual sign or a correlated two-sided estimate. It does rule out substituting a fixed percentage phase gap or a uniform size bound for the needed signed triangle estimate. No claim that the frozen target follows.

Primary sources:
- Anthropic Zeta23 https://github.com/anthropics/formal-math/tree/main/zeta23
- Chirre--Molero Ravines, Lemmas 4--5, line-one Poisson formula https://arxiv.org/html/2602.06199v1

