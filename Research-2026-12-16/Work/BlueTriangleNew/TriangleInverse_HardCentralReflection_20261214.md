# Exact hard central reflection: the symmetric coefficients can be removed, but the wings survive

**Scope.** Ordinary RH. This is an exact-mask reduction on the *actual sequence* \(f(n)=\Lambda(n)-1\), using the already proved sharp product-sector bound in TriangleBoundary_SharpProductSector.md. It does not use or presume a hard bridge to the composite transfer. It proves no new bound for the surviving wing determinant and is not a solution or a Lean result.

Let \(F(x)=\sum_{n\le x}f(n)\), \(P=N^{5/3}\), \(M=\lfloor(N-1)/2\rfloor\). Choose an integer \(X\in[N/3,N/2-1]\) with both \(|F(X)|,|F(N-X)|\ll\sqrt N\). Existence follows by applying the RH mean square \(\int_{N/3}^{2N/3}|F(x)|^2 dx\ll N^2\) at both \(x\) and \(N-x\), then rounding (one jump costs \(O(\log N)\)). For completeness, on a fixed logarithmic interval the RH explicit formula is \(F(e^u)=-e^{u/2}\sum_\rho e^{i\gamma u}/\rho+O(1)\) a.e. The squared norm of a dyadic zero shell \(T<|\gamma|\le2T\) is \(O(\log^3(2T)/T)\) before the \(e^{u/2}\) factor: integrate the hard exponentials, use the bound \(\min(O(1),2/|\gamma-\gamma'|)\), and the Riemann–von Mangoldt unit-bin count \(O(\log T)\) to give Schur row norm \(O(\log^2T)\); the coefficient squares sum to \(O(\log T/T)\). Minkowski across shells gives a bounded squared norm. The change of variable to \(x\) supplies \(O(N^2)\). The proof is internal to the endpoint choice; neither summation cutoff is smoothed.

## 1. Hard partition of the central region

Partition the original \(a+b\le N\) into:
1. the union of the two rectangles \([1,X]\times[1,N-X]\) and its transpose;
2. the two wings, e.g. \(b>N-X\), with the original inequalities retained;
3. the middle \(a,b>X\), with \(a+b\le N\).

The union of the two rectangles contributes \(O(N\log^2 N)\) to \(ab>P\): before deleting \(ab\le P\), its contribution is \(2F(X)F(N-X)-F(X)^2\); the deleted pieces (including overlap) are sharp rectangular-product sums controlled by the dual product-sector lemma.

The small-product part of each wing separately also costs \(O(N\log^2N)\). On one wing, all pairs lie in the sharp rectangle \(1\le a\le X-1,\ N-X+1\le b\le N-1\). Its unrestricted \(ab\le P\) sum is a rectangular-product sum. Its excess \(a+b>N\) is exactly the corresponding one-sided outer notch from the dual product-sector proof, except for omission of the \(b=N\) row. Indeed the excess forces \(b>N/2\), \(a<2N^{2/3}\), and \(b>N-a\), so the wing rectangle's other limits are automatic for large \(N\). The omitted row costs \(|f(N)F(P/N)|\ll N^{1/3}\log^3N\) by RH. In the middle \(a,b>X\) already implies \(ab>P\). Thus the central region may use full additive wings and full additive middle at the stated error, with their exact hard boundaries.

## 2. The two exact determinants

For an interval of integer labels \(J\subset[1,M]\), put \(v_N(x)=(f(x),f(N-x))\), and
\[
  D_N(J)=\sum_{x<y,\ x,y\in J}\det(v_N(x),v_N(y)),\qquad
  L(J)=\sum_{x\in J} f(x),\quad G(J)=\sum_{x\in J}f(N-x).
\]
In one wing set \(x=a,y=N-b\), so the hard additive condition is exactly \(x\le y\) with \(x,y\in J=[1,X-1]\). Pairing that inequality with its reflection gives the identity
\[
 W=\tfrac12L(J)G(J)+\tfrac12\sum_{x\in J}f(x)f(N-x)+\tfrac12 D_N(J).
\]
The other wing is \(W\), not \(-W\), by coordinate exchange. Both prefix factors here are \(O(\sqrt N)\) and \(O(\sqrt N\log^2N)\), respectively, so their product is \(O(N\log^2N)\).

For the middle put \(J'=[X+1,M]\). Its low-low part is \(L(J')^2\); its low-high part is twice the triangular sum on \(J'\), by the same reflection. If \(N\) is even the unpaired midpoint row and column cost \(O(N\log N)\) from \(|f(N/2)|\ll\log N\) and \(\sum|f|\ll N\). Thus the middle equals
\[
 L(J')\bigl(L(J')+G(J')\bigr)+\sum_{x\in J'}f(x)f(N-x)+D_N(J')+O(N\log N).
\]
Here \(L(J')=O(\sqrt N\log^2N)\) and \(L(J')+G(J')=F(N-X-1)-F(X)\), minus at most the midpoint if present, which is \(O(\sqrt N)\) by the paired cut. Both displayed diagonal sums are \(O(N\log N)\) by Cauchy–Schwarz and \(\sum_{n\le N}f(n)^2\ll N\log N\).

We obtain the genuine signed central reduction
\[
 \sum_{a+b\le N,\ ab>N^{5/3}} f(a)f(b)
 =D_N([1,X-1])+D_N([X+1,M])+O(N\log^2N).
\]
This reduction does not control either determinant. Within any fixed gap \(h\) its summand compares centered Goldbach products at \(N-h\) and \(N+h\) on translated intervals, not the same endpoint. The reflection eliminates the symmetric rectangles and diagonal pieces but neither reverses the second wing's orientation nor pairs it with the opposite sign of the first.

## 3. Exact adjacent-label fusion does not remove the remaining interaction

For any partition of an interval into successive blocks of labels, bilinearity gives \(D_N=\sum D_N(\text{block})+\sum_{i<j}\det(\sum_{i}v_N,\sum_j v_N)\) exactly. For blocks of length at most \(Q\), the within-block sum is \(O(QN\log N)\) by \(2|uv|\le u^2+v^2\) and the same global second moment. The oriented off-block determinant is still present.

For blocks \((2i-1,2i)\), even prime powers can be removed from the two input coordinates at total determinant cost \(O(\sqrt N\log^3N)\): their total weight is \(O(\log N)\) and the other coordinate's signed prefix on any subinterval is \(O(\sqrt N\log^2 N)\). Then the vector sum is exactly
\[
 (\Lambda(2i-1)-2,\ \Lambda(2(M_0-i+1)-1)-2),\qquad M_0=\lfloor N/2\rfloor,
\]
for either parity of \(N\). This is another genuinely centered and reflected prime sequence, not cancellation of the large-scale determinant. The unresolved estimate is on this type of actual inter-block alternating interaction, not on the small-product sector or on a missing boundary correction.

