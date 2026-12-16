# Stage 28: exact alternating spectrum of the original unsmoothed triangle

Only the optional GRH side notes use Dirichlet GRH. The identities here are unconditional and the RH cost assertions below use only ordinary RH. This is an analytic note, not a Lean verification of the frozen theorem.

## 1. Lift to cells without smoothing the prime coefficients

For an integer \(N\ge 3\), let \(f_n=\Lambda(n)-1\) and put \(f(x)= f_n\) on \(n-\tfrac12\le x<n+\tfrac12\), \(1\le n\le N-1\), and zero elsewhere on \([0,N]\). Set
\[
 B(u,v)=\int_0^N\int_0^{N-x}u(x)v(y)\,dy\,dx.
\]
Then \(B(f,f)=\sum_{a+b<N} f_af_b+\tfrac12\sum_{a+b=N} f_af_b\). Indeed each unit square is entirely included, bisected, or excluded. Its boundary line has measure zero; the half weight at exact equality is the area, not an arbitrary convention. Chebyshev and the trivial pointwise \(\Lambda(n)\le\log N\) give \(\sum_{a+b=N}|f_af_b|\ll N\log(2N)\). Thus the original \(A(N)\) equals \(B(f,f)+O(N\log(2N))\).

## 2. Exact cosine series

The symmetric Hilbert--Schmidt operator \(T v(x)=\int_0^{N-x}v(y)\,dy\) has the orthonormal basis \(\sqrt{2/N}\cos(\omega_j x)\), \(\omega_j=\pi(j+\tfrac12)/N,\ j=0,1,\ldots\), with eigenvalue \((-1)^j/\omega_j\). The relation follows by integrating the cosine; completeness follows e.g. by even extension at 0 and odd reflection at \(N\) in the usual Fourier basis on the interval of length \(4N\). Hence
\[
 B(f,f)=\frac2\pi\sum_{j\ge0}\frac{(-1)^j}{j+\tfrac12}c_j^2,\qquad
 c_j=\frac{2\sin(\omega_j/2)}{\omega_j}\sum_{n=1}^{N-1}f_n\cos(\omega_j n).
\]
It converges absolutely, by Parseval for the cosine basis and boundedness of the weights. This puts the signs on exact adjacent integer modes without invoking a principal-value integral or losing complex phase in a pointwise upper bound.

For clarity, even without RH the part \(j\ge\lceil N/\log(2N)\rceil\) costs \(O(N\log^2(2N))\) absolutely. Set \(F_j=\sum f_ne^{i\omega_j n}\), periodic in \(j\) modulo \(2N\). Finite orthogonality gives \(\sum_{j<2N}|F_j|^2=2N\sum f_n^2\ll N^2\log(2N)\). From the cutoff to \(2N\), use the weight bound \(\log(2N)/N\) and \(\left|2\sin(\omega_j/2)/\omega_j\right|\le1\). In each batch \(2Nk\le j<2N(k+1)\), \(k\ge1\), the combined weight is \(O((Nk^3)^{-1})\). Summation is \(O(N\log(2N))\) for these batches. This uses the actual f and treats all tail aliases.

## 3. Remove both half-masses without generating a squared RH error

Ordinary RH gives \(\|F\|_{\infty}\ll\sqrt N\log^2(2N)\), and the Cramér mean square gives \(\|F\|_{L^2[0,N]}\ll N\), where \(F(x)=\int_0^x f\). Both pass from \(\psi(x)-x\) to the cell lift, whose pointwise discrepancy is \(O(\log(2N))\) (the last partial cell is harmless).

Use \(u=1\) on the lower half, \(-1\) on the upper half. Let \(v=0\) on the lower half and \(v(x)=1-3(N-x)/N\) on the upper half. Then \(B(u,u)=B(u,v)=B(v,v)=0\): the tent \(Tu(x)=\min(x,N-x)\), so \(\int v Tu= \int_0^{N/2}r(1-3r/N)\,dr=0\), and a strictly upper pair is outside the triangle. Put
\[
 \tilde f=f-\frac{2F(N/2)}N u-\frac{8F(N)}N v.
\]
Both half integrals vanish exactly (the total integral of \(v\) is \(N/8\)). For \(w=u,v\), \(Tw(N)=0\) and \((Tw)'(x)=-w(N-x)\) a.e.; integration by parts shows
\[
 |B(f,w)|\le \|F\|_2\sqrt N\|w\|_\infty\ll N^{3/2}.
\]
The quadratic correction is zero, so \(B(f,f)=B(\tilde f,\tilde f)+O(N\log^2(2N))\). Now the lower-lower block is exactly the square of the zero half mass and the upper-upper block is identically zero. This leaves twice the low/high block, with both pieces having transform zero at frequency 0. It does not say that the Cramér bound for the corrected primitive holds without a logarithmic loss; the Cramér estimate in this computation is only for the original \(F\).

## What still needs proving

Neither the spectral identity nor the two-dimensional cancellation bounds the actual middle signed modes. The live quantity is the weighted alternating sum of neighboring squared cosine transforms (or the two-half bilinear version), not the unsigned energy. Optional Dirichlet GRH supplies stronger absolute bounds for certain nonzero rational arcs, not the center cancellation. No numerical check below is a proof of a zeta estimate.

