# Reflected alternating carrier: rank-two part, exact signed commutator

Uses the actual smoothed Euler statistic \(J\) and \(F,\mu,\nu,M=K/2\) of Stage 28, VolterraPair.md. Ordinary RH supplies \(\|F\|_{L^2(0,K)}\ll K\), not a stronger bound on a modified primitive. No official status or Lean proof is claimed.

Let \(\rho\) be the pushforward of the upper measure \(\nu\) under \(y\mapsto K-y\). In the reflected measure subtract \(F(K)\delta_0\) and write \(\rho_0=\rho-F(K)\delta_0\). This does not change any original half-integer cosine coefficient of \(\nu\), because the corresponding original atom is at \(K\), where every cosine vanishes. Both \(\mu,\rho_0\) have total mass zero. Their primitives on \(0<x<M\) are exactly \(U(x)=F(x)\) and \(V(x)=-F(K-x)\), even when \(F(M)\) or \(F(K)\) is individually large.

## Adjacent pair calculation

Put \(\delta=\pi/(2K)\), \(\omega=(2k+1)\pi/K\). The exact unweighted numerator of a pair in (4) of VolterraPair.md, after the reflection, has kernel
\[
 \tfrac12\big[\sin(\omega(z+x))\cos(\delta(z+x))
              +\sin(\omega(z-x))\cos(\delta(z-x))\big],
 \qquad 0\le x,z\le M .
\]
Indeed \(\cos(\omega(K-z))=-\cos(\omega z)\), \(\sin(\omega(K-z))=\sin(\omega z)\), and the half-angle factors are exchanged at the reflected position. Applying this calculation over all \(k\ge0\) is valid: the denominator replacement by \(2k+1\) costs \(O(K)\) by (3) of VolterraPair.md, and the sine-harmonic partial sums are uniformly bounded. For \(r\in(-K,K)\) the odd sine series \(\sum_{k\ge0}\sin((2k+1)\pi r/K)/(2k+1)\) has value \((\pi/4)\operatorname{sgn} r\); use zero at \(r=0,\pm K\). These partial sums may be integrated against the two finite signed measures by dominated convergence.

In the \(z+x\) branch the sign is positive. The corner \(x=z=M\) has \(\cos(\delta K)=0\), and the corner \(x=z=0\) has zero product mass, since \(\mu\) has no atom there. Thus the branch is exactly a rank-two kernel, \(\cos(\delta z)\cos(\delta x)-\sin(\delta z)\sin(\delta x)\). Both primitives have size \(O(K)\) in \(L^2\); integration by parts bounds each moment against cosine or sine at \(\delta\) by \(O(\sqrt K)\). Through the fixed series normalization the branch costs \(O(K)\).

In the \(z-x\) branch one may replace \(\cos(\delta(z-x))\) by 1 at cost \(O(K)\). In fact \(\varphi(r)=\operatorname{sgn}(r)(\cos(\delta r)-1)\) is \(C^1\) with second derivative bounded by \(\delta^2\) a.e. and no Dirac term in that derivative. Integrate by parts in both variables for the difference; it is bounded by \(\delta^2\|U\|_1\|V\|_1\ll K\). Together these calculations give an explicit pure odd kernel for the remaining part:
\[
 I(\mu,\rho_0)=\int\!\!\int_{[0,M]^2}\operatorname{sgn}(z-x)\,d\mu(x)d\rho_0(z).
\]
In fact \(J=I(\mu,\rho_0)\) exactly with the half-boundary convention (the half self terms cancel and \(\delta_0\) couples to zero mass); the spectral calculation identifies how smooth terms cancel and assigns them their correct sizes without bounding \(F(M)^2\).

## One exact model class that can now be removed

For any real Lipschitz \(a\) on \([0,M]\),
\[
 I(\mu,a\mu)=-\int_0^M a'(x)U(x)^2\,dx .
\]
For a smooth \(a\), symmetry replaces the kernel by \(\tfrac12\operatorname{sgn}(z-x)(a(z)-a(x))\). Its distributional mixed derivative is \(-a'(x)\delta_{z=x}\): the first derivative has no diagonal atom because the divided difference vanishes on equality; the second derivative gives the displayed measure. Integrate by parts against the two primitives extended by zero outside the interval. One can justify the diagonal evaluation with a smooth even approximate identity: \(U\in L^2\), and translations are continuous in that norm, while the bounded kernel converges pointwise with the diagonal value fixed. A uniformly Lipschitz smooth approximation (with a.e. convergence of \(a'\)) extends the equality to Lipschitz \(a\). Endpoint atoms are included by this argument. In particular a constant multiple vanishes exactly, and any slowly varying multiple with \(\|a'\|_\infty\ll K^{-1}\) costs \(O(K)\) with no bound on the total variation of \(\mu\).

The unproved step is to control \(I(\mu,\rho_0-a\mu)\) for the actual reflected prime error, without turning it into the separate upper/lower positive energies. This note does not assert that the two real prime errors are approximate scalar multiples.

