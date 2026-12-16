# A deterministic lacunary control model for the odd triangle

This is a mathematical test of the available proof inputs, **not** a counterexample about actual primes or actual zeta zeros. It shows that the usual separate discrepancy, local Fourier energy, and complete symmetric tent bounds are compatible with a bad signed value even for a sparse nonnegative "prime-like" measure. The exact von Mangoldt arithmetic is not imposed. No hypothesis about prime-pair correlation is used.

Write \(L=\log(2N)\). Choose \(j=2^m\) over the complete range \(L^2\le j\le N/L^2\), \(j\ge 2\), and define on \([0,N]\)
\[
 f(x)=\sum_j a_j\cos\bigl(\pi(j+\tfrac12)x/N\bigr),\qquad
 a_j=cL\sqrt{j/N},
\]
extended by zero elsewhere; \(c>0\) is a sufficiently small absolute constant. The dyadic geometric sum of the amplitudes is \(O(c)\), so \(|f|\le1/2\) and \(1+f\) is a nonnegative density on the interval. Set \(F(x)=\int_0^x f\) there. By orthogonality of the half-integer sine basis and summing the geometric sequence \(1/\sqrt{j}\),
\[
 \|F\|_\infty\ll \sqrt N,\qquad
 \int_0^N F(x)^2\,dx\ll N^2.
\]
All the occupied cosine modes have even \(j\). By the exact Volterra diagonalization,
\[
 \int_0^N\int_0^{N-x} f(x)f(y)\,dy\,dx
 =\frac{N^2}{2\pi}\sum_j\frac{a_j^2}{j+\tfrac12}
 \gg N L^3
\]
for all sufficiently large \(N\). Each dyadic mode gives \(\asymp NL^2\) and no negative mode is occupied.

Use the angular convention \(\widehat f(t)=\int f(x)e^{itx}dx\). For every \(V>0\),
\[
 \int_{|t|\le V/N}|\widehat f(t)|^2dt\ll L^2 V.
\]
Indeed the modes \(j\le C V\) give global Fourier power \(O(N\sum_{j\le CV} a_j^2)\ll L^2 V\) by orthogonality and Plancherel. For modes \(j>CV\), with a fixed sufficiently large \(C\), elementary integration bounds each cosine transform by \(O(N/j)\) uniformly on the stated interval. Their sum is \(O(L\sqrt N/\sqrt{\max(1,V)})\), so its integrated power is at most \(O(L^2 V)\). Consequently any complete even tent in the sum coordinate, centered anywhere and of any width \(H>0\), has signed output \(O(NL^2)\): the transform of \((1-|s|/H)_+\) is \(O(H(1+H|t|)^{-2})\), and integrating against \(|\widehat f|^2\) by the local bound proves this. This also makes a smooth even Cramér-controlled piece a wholly inadequate test for the missing odd term.

## Integer rounding to a sparse positive spike measure

For large \(N\) put \(P(x)=\int_0^x(1+f)\) for \(0\le x\le N\), let \(b_n=\lfloor P(n)/L\rfloor-\lfloor P(n-1)/L\rfloor\in\{0,1\}\), and put \(f'_n=Lb_n-1\). Let \(g(x)=f'_n\) on \(n-1<x\le n\), \(1\le n\le N\). The realized positive counting measure is weights \(L\) at only \(O(N/L)\) sites, with consecutive occupied sites separated by \(\gg L\) (since \(P\) rises by at most \(3/2\) per unit interval). For \(E(x)=\int_0^x(g-f)\), the exact floor discrepancy at integer endpoints and the interpolation between adjacent integer endpoints show \(\|E\|_\infty\ll L\). Both \(\|g\|_1\) and \(\|f\|_1\) are \(O(N)\); \(g\) inherits the Cramér and prefix bounds. Its \(L^2\) power is \(O(NL)\).

For the local Fourier power, integration by parts and Plancherel on the error give
\[
 \int_{|t|\le V/N}|\widehat g(t)-\widehat f(t)|^2dt
 \ll L^2(V/N+V^2/N)\ll L^2 V\quad(0<V\le N).
\]
Here the first term is the endpoint \(E(N)e^{itN}\); the second is \((V/N)^2\int_{\mathbb R}|\widehat E(t)|^2dt\) and \(\|E\|_2^2\ll NL^2\). For \(V>N\) the direct global \(O(NL)\) bound for \(g\) suffices. The same even tent conclusion follows.

By the prefix bound for \(g-f\), changing either input of the hard continuous triangle from \(f\) to \(g\) costs \(O(NL)\) (integrate the other input of total variation \(O(N)\)). For the integer rounded sequence the difference between its sharp triangle \(\sum_{a+b\le N}f'_af'_b\) and the continuous cell triangle comes from at most two boundary diagonals. Each diagonal costs \(O(NL)\) from \(\max|f'_n|\le L\) and \(\sum|f'_n|\ll N\). Thus even this integer sparse model retains \(\gg NL^3\). The tested inequalities alone cannot produce the missing cancellation. This example does not assert the exact Euler-product identities, real prime locations, or correct prime-pair main term for the model.

