# A deterministic high-height estimate for the genuine line-one extraction

This uses original primes in the centered triangle, not the auxiliary prime variable after a dilation. It is an analytic estimate, not a proof of the entire triangle or a Lean check.

Set \(L=\log(2X)\). For a fixed \(w\in C_c^\infty((1/2,2))\), define the genuine centered multiplicative packet
\[
 P_X(t)=\sum_p w(p/X)\log p\;p^{-1-it}
           -\int w(x/X)x^{-1-it}\,dx .
\]
If \(X\ge4\sqrt K\), this block uses only primes \(p>\sqrt K\). The short edge near \(\sqrt K\) can be included in the error of the original triangle by increasing the small-prime cutoff by a fixed constant factor. Indeed let \(f(n)=\Lambda(n)-1\) and \(h(n)=\log p\) for \(n=p^j\le K\) with \(p\le C\sqrt K\), zero otherwise. Chebyshev gives \(\sum h=O_C(\sqrt K)\). The exact difference \(Q(f,f)-Q(f-h,f-h)=2Q(h,f)-Q(h,h)\), with ordered triangle \(Q\), is \(O_C(K\log^2 K)\) by the RH prefix error, keeping the constant \(-1\) on every integer. This cutoff mistake must be avoided: auxiliary primes in \(dp+ep'\) after exact scale dilation need not also exceed \(\sqrt K\).

From LineOneExtractor and ZetaOneAdditive (Stage 27), a one-sided Fourier projection of \(\log|\zeta(1+it)|\) recovers the above packet after subtracting the known continuous term and the explicit higher powers. This extraction uses magnitudes on a real neighborhood, not the scalar magnitude at one height. The same RH explicit formula gives
\[
 |P_X(t)|\ll_w X^{-1/2}\log(2+|t|) \quad(t\in\mathbb R)
\]
using only unit zero counts and the smooth log-weighted window. One cannot replace its logarithm by \(\sqrt{\log}\) merely from the absence of full alignment in a \(1/p\)-weighted finite prime band.

## High heights without a prime-pair asymptotic

For every \(T\ge1\) and **every real center** \(a\),
\[
 \int_{a-T}^{a+T}|P_X(t)|^2dt
      \ll_w \frac{T L}{X}+1.                                     \tag{A}
\]
No RH is used in (A). Majorize the interval by a fixed nonnegative integrable squared sinc in \((t-a)/T\), scaled so it is bounded below there and its angular Fourier transform has bounded compact support. Expand the squared prime polynomial. Each off-diagonal pair has \(|\log(p/q)|\ll1/T\), thus \(|p-q|\ll X/T\); the phase from \(a\) has modulus one. The diagonal contributes \(O(TL/X)\) by Chebyshev. For each nonzero \(h\) with \(|h|\ll X/T\), the ordinary Selberg upper bound for two primes gives
\[
 \#\{p,p+h\asymp X:\ p,p+h\ \mathrm{prime}\}
  \ll \frac{X}{L^2}\prod_{\ell\mid h,\ \ell>2}\left(1+\frac1{\ell-2}\right).
\]
Odd h can be omitted for sufficiently large X. The displayed factors sum to \(O(Y)\) over \(1\le |h|\le Y\) by expanding the product over squarefree divisors and using convergence of the Euler product with an extra factor \(1/d\). Each pair has coefficient product \(O(L^2/X^2)\), and the transform contributes a factor \(O(T)\). The total is \(O(TL/X+1)\). The continuous density term costs \(O(1)\) in squared norm on the entire line by smooth Fourier decay. Use \(|a-b|^2\le2|a|^2+2|b|^2\).
Source for the sieve input: James Maynard, Selberg sieve chapter, application to pairs \((n,n+h)\), https://wiki.epfl.ch/tan-tnt/documents/TNT%202014-2015/Maynard_Chap_4.pdf .

In particular for \(1\le U\le CX\), with \(C\) fixed, dyadic summation of (A) gives
\[
 \int_{U\le|t|\le CX}|P_X(t)|^2\,\frac{dt}{|t|}
 \ll_{w,C} \frac{L}{X}\log(2CX/U)+\frac1U.
\]
Taking \(U=X/L^2\) removes the **entire high-height end** at the required \(O(L^2/X)\). At the other end \(1\le |t|\le \exp(L^{2/3})\), the ordinary RH bound above gives \(O(L^2/X)\) by integrating \(\log^2(2+|t|)/|t|\). Thus in the Stage 27 sufficient weighted Mellin criterion the unresolved part is the intermediate-height region. This bound is a deterministic interval-energy estimate, not a statement that there is no spike at an individual t. The signs for the original triangle are still required; a positive-norm estimate of this precision throughout would suffice but is not proved here.

