# Triangle inverse lane: simultaneous rational-translate certificate

Paper-level elementary statements. Not Lean-verified; not a claimed improvement of the open triangle bound.

**Valid arithmetic normalization.** Put \(g(n)=\log n\) for primes \(\sqrt N<n\le N\), and zero otherwise. The nonnegative sequence \(r=\Lambda-g\) has mass \(O(\sqrt N)\): by Chebyshev small primes and squares cost \(O(\sqrt N)\), while powers of exponent at least 3 cost \(O(N^{1/3}\log N)\). The difference between the centered triangle for \(\Lambda\) and that for \(g\) is twice the triangular bilinear form of \(r\) with \(\Lambda-1\), minus the form of \(r\) with \(r\). The uniform RH prefix bound \(O(\sqrt N\log^2 N)\) for \(\Lambda-1\) proves the difference is \(O(N\log^2 N)\).

For squarefree \(W\) whose factors are at most \(\sqrt N\), use \(b_W(n)=W1_{(n,W)=1}/\varphi(W)\). By inclusion-exclusion the prefix sums of \(b_W-1\) have absolute value at most \(D_W=(W/\varphi(W))2^{\omega(W)}\). Replacing \(g-1\) by \(c=g-b_W\) costs \(O(ND_W)\) when \(D_W\le N\): the difference is the bilinear form of \(b_W-1\) with \(2g-b_W-1\), which has \(\ell^1\) norm \(O(N)\). If \(W\) is the product of primes up to \(\log\log N\), then \(D_W=\log^{o(1)}N\) by the elementary Chebyshev bound for prime counting and \(W/\varphi(W)\le 2^{\omega(W)}\). Now \(c\) is exactly zero on nonunits mod \(W\). For \(F(\alpha)=\sum c(n)e(n\alpha)\), discrete Parseval over residues and Cauchy–Schwarz imply
\[
\sum_{j\bmod W}|F(\alpha+j/W)|^2\ge (W/\varphi(W))\,|F(\alpha)|^2.
\]
On an interval \(I\) of length at most \(1/W\), its translated copies are disjoint up to endpoints. Thus \(\int_I|F|^2\le (\varphi(W)/W)\sum |c(n)|^2\).

**Simultaneous rational-translate certificate.** For the long-prime polynomial \(P=\sum g(n)e(n\alpha)\), squarefree \(q\le Q\le\sqrt N\), and \(e(t)=\exp(2\pi it)\), the Ramanujan sum evaluated on units gives
\[
\sum_{a\bmod q,\ (a,q)=1}P(\alpha+a/q)=\mu(q)P(\alpha).
\]
Thus the squared norm across the primitive shifts is at least \(|P(\alpha)|^2/\varphi(q)\). All distinct reduced fractions with denominators at most \(Q\) have circular separation at least \(Q^{-2}\). Integrating and adding the inequalities over squarefree \(q\le Q\) therefore gives, for \(|I|\le Q^{-2}\),
\[
\int_I|P|^2\ll {N\log N\over\log(2Q)}.
\]
Indeed \(\sum_{q\le Q}\mu^2(q)/\varphi(q)\gg\log(2Q)\) by positive density of squarefree integers and partial summation, and \(\sum g(n)^2\ll N\log N\). Away from integer frequencies the centered polynomial has the same bound plus \(O(|I|/\operatorname{dist}(I,\mathbb Z)^2)\), by the geometric progression formula and the squared triangle inequality.

**Use and limitation.** A single narrow packet forces energy over a set of reduced rational translates. But the existing RH-critical scale estimates use a budget proportional to interval length, and the global Parseval budget does not have this property. The next target is to control the translated local energy or its signed Ramanujan-aligned component. The estimates here do not establish a logarithmic saving for the full triangle, and novelty priority has not been checked.

