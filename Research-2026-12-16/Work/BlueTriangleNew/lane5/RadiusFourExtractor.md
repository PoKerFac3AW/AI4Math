# A fixed radius four on Re s = 1 suffices for the compensated triangle test

Paper implication under ordinary RH. This refines lane1/LineOneTriangle
and LineOneExtractor: neither a full vertical integral nor a growing
height window is needed. The observation used is a **signed, complex
filter** of log magnitude, not merely an upper bound for the magnitude.
The final mean-square estimate remains unproved.

Let \(N\) be large, \(L=\log N,\ K=\lceil N^{7/5}\rceil\), and
\(x=\lceil N/2^j\rceil,\ 0\le j\le 2\log_2 L\). The prime cutoff K
is distinguished from the original triangle centre N. Use angular
Fourier transforms \(\widehat f(v)=\int f(u)e^{-ivu}du\). Let w be
the inverse Fourier integral \(\int e^{i\lambda h}d\pi(\lambda)\)
of a fixed even smooth probability density supported on
\([-.03,.03]\). It is Schwartz and \(w(h)\ge\cos(.3)\) on \([-10,10]\).
Put
\[
 W_L(h)=w(h)\exp(-5h^2/L),\qquad
 G_x(u)=u\exp(u/2)W_L(u-\log x),\qquad
 B_x(t)=\int_{\mathbb R}\exp((1/2-it)u)W_L(u-\log x)du.
\]
Define two observations
\[
 Z_x(t)=\frac1\pi\int_{-4}^4\widehat G_x(v)
            \log|\zeta(1+i(t-v))|dv - B_x(t),
\quad
 P_x(t)=\sum_{\sqrt K<p\le K}\frac{\log p}{p^{1/2+it}}
             W_L(\log(p/x))-B_x(t).
\]
The singularity at \(v=t\) is integrable. The polar subtraction is an
explicit elementary integral and is essential. Uniformly for \(|t|\le 3N\),
\[
 Z_x(t)=P_x(t)+O(1)
       =-\sum_\gamma e^{i(\gamma-t)\log x}\widehat W_L(t-\gamma)+O(1). \tag{1}
\]
Here and below ordinates are true and repeated with multiplicity.
The \(O(1)\) in the prime comparison is only needed for higher powers.
In particular observations at t involve **only** primes in
\((\sqrt K,K]\) in the prime version or line-one magnitudes within
distance 4 in the zeta version, up to the indicated bounded error.
This is an analytic statement, not a claim of numerical conditioning.

## 1. Both tails and compensation

Put \(u_0=\log x=L+O(\log L)\). On the lower and upper discarded ranges
\(u\le \frac12\log K+1\) and \(u\ge\log K-1\), respectively,
\[
 u/2-5(u-u_0)^2/L
 \le (-.10+o(1))L.
\]
Indeed at the two edges the leading constants are
\(.35-5(.30)^2\) and \(.70-5(.40)^2\), both \(-.10\), and
the exponent decreases at a rate bounded below away from zero as
one moves further out. Multiply \(W_L(u-u_0)\) by a smooth cutoff
\(\chi(u)\) supported strictly between the two prime endpoints,
equal to one outside their inner strips of width 1 in this interval,
with all derivatives bounded uniformly. The replacement \(G_x\to\chi G_x\)
costs \(O(N^{-.08})\) in each fixed \(W^{j,1}\) norm (polynomials in
L are harmless). Thus their Fourier transforms differ by
\(O_j(N^{-.08}(1+|v|)^{-j})\). The corresponding polar integral and
prime edge terms have error \(O(N^{-.08})\) as well, by summing over
unit log intervals even with the elementary bound
\(\sum_{e^k\le n\le e^{k+1}}\Lambda(n)\ll (1+k)e^k\) for \(k\ge0\).

For the uncut \(G_x\) use the exact Gaussian transform. Before the
linear factor u, each \(\lambda\) in the probability integral contributes
\[
 \sqrt{\pi L/5}\ e^{(1/2-iv)u_0}
       \exp\big((L/20)(1/2-i(v-\lambda))^2\big).
\]
The factor u adds at most \(O(L(1+|v|))\). For \(|v|\ge4\) the leading
logarithmic exponent in modulus is at most
\(1/2+1/80-(4-.03)^2/20<-.27\) at the boundary, decreasing quadratically.
Consequently the Fourier tail costs \(O(N^{-.20})\) even against
\(\log|\zeta(1+i(t-v))|\): the bound
\(O(\log(2+|t-v|)+|\log |t-v||\,1_{|t-v|\le1})\)
follows as in LineOneExtractor §1. The cutoff replacement costs
\(O(N^{-.07})\) against the same input on the entire line.

The positive-support Euler projector of LineOneExtractor §1 applied
to \(\chi G_x\) is therefore exactly the line observation plus its
polar term up to \(O(N^{-.07})\); the Euler side has weights
\(\log p\,p^{-j(1/2+it)}\chi(j\log p)W_L(j\log p-u_0)\).
Squares cost \(O(1)\) by Chebyshev on unit log intervals and uniform
Schwartz decay of w; higher powers cost \(O(1)\) even by absolute
convergence of \(\sum_p(\log p)\sum_{j\ge3}p^{-j/2}\).
This proves the first comparison in (1). Applying the positive-support
explicit formula of Zeta23FiniteArc §2 to
\(\chi(\log y)y^{-1/2-it}W_L(\log y-u_0)\) gives the polar term,
the negative zero sum, and a negligible trivial correction. To remove
\(\chi\) in the zero sum, the unweighted discarded profile has first
three derivatives of L1 norm \(O(N^{-.4})\) by the Gaussian tails.
Hence the total error by the unit zero count is \(O(N^{-.4}\log(2+|t|))\).
This proves (1), including signs.

## 2. The same sharp triangle, with only these windows

Use \(A(N)=\sum_{a,b\ge1,\ a+b\le N}(\Lambda(a)-1)(\Lambda(b)-1)\).
For either observation \(U=Z\) or \(P\), set
\[
 H_N(x)=1+\int_1^{2x/(\log x)^2}|U_x(t)|^2\,dt/t .
\]
Then
\[
 |A(N)|/N\ll L^2+\sum_{0\le j\le 2\log_2 L}
       2^{-j/2}\sqrt{H_N(N)H_N(\lceil N/2^j\rceil)} .                \tag{2}
\]
To verify the change of tests in LineOneTriangle §§2–3, all fixed
Schwartz seminorms of \(W_L\) are bounded uniformly; on \([-10,10]\)
its modulus is at least \(1/2\) for all sufficiently large N. Thus
Plancherel for \(W_L(w)\sum_{T\le\gamma<2T}e^{i\gamma(\log x+w)}\)
controls the unweighted integral on that compact interval with only
a constant factor. The difference from using the complete zero sum
inside \([T,2T)\) and zero outside has squared norm \(O(\log^2(2T))\)
by the same two-edge Schwartz estimate there. Equation (1) is only
needed **inside** this interval, contained in \([-3N,3N]\).
Thus the block integral is \(O(T+\log^2(2T)+\int_T^{2T}|U_x(t)|^2dt)\).
The sign-preserving MellinPairs/GammaResonances bounds and geometric
summation of LineOneTriangle now give (2) unchanged; (1) also gives
\(|U_x(t)|\ll\log(2+|t|)\) in the required range.

In particular a large value \(|A(N)|\ge BNL^2\) for sufficiently
large B forces one indicated x and t with
\(|Z_x(t)|\gg\sqrt{BL}\), \(\log(2+t)\gg\sqrt{BL}\), and the same
for \(P_x(t)\) up to a bounded error. Uniform \(H_N(x)\ll L^2\)
would suffice. The compensated line filter can have large norm:
one cannot insert the upper bound on unfiltered line magnitudes
and claim this missing estimate. This argument shortens the required
height observations and preserves the target; it does not close it.

