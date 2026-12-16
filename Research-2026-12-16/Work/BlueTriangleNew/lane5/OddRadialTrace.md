# A uniform estimate on the odd radial functional: curvature and transverse moments

Paper estimate for the **actual forward product**, ordinary RH only. It uses the near measure of RadialWindowCollapse / RatioMatched,
\[
 dD(x)=\rho(x/Z)\eta(x/K)
 \bigg(\sum_{p>\sqrt K,j\ge1}\log p\,\delta_{p^j}(dx)-dx\bigg),
 \qquad L=1+\log K,\quad Z=K/L^2 .
\]
All smooth factors here have the conventions of those notes, so \(Z\le x\le2K\). Write \(S=x+y,\ z=S/K,\ h=z^{-1}\). For a real even test a define
\[
 O_a(z)=\frac1{2\pi} z^{-2}\int a(r)\frac{r\sin(r\log(1/z))}{4+r^2}\,dr,\qquad
 P_a(z)=\frac1{2\pi}\int a(r)\frac{\sin(r(1-z))}{r}\,dr.
\]
For a kernel H write \([H]=\int H\,dD(x)dD(y)\). For every dyadic \(V\ge L\), let \(a_V(r)=b_V(r/V)\) be supported on \(1/2\le|r|/V\le2\), with uniformly bounded smooth profiles. Let \(A_V(X,Y)\) be any uniformly smooth masks on a fixed neighborhood of \([0,2]^2\). Put \(A_V^s=(A_V(X,Y)+A_V(Y,X))/2\), and \(B_V(X)=A_V^s(X,1-X)\) for \(0\le X\le1\), with any uniformly smooth extension to all necessary X. Then
\[
 \sum_{V\ge L}\left|\left[A_V(x/K,y/K)\,O_{a_V}(z)
       -B_V(x/K)\,P_{a_V}(z)\right]\right|\ll K.                  \tag{1}
\]
The estimate allows independent profiles and signs, including a further common smooth cutoff \(w(r/T)\), flat near zero. In particular it bounds the entire original odd contribution for every such sequence of masks with zero symmetric trace. Examples are \(A_V=(1-X-Y)Q_V(X,Y)\) for arbitrary bounded-degree polynomials of bounded coefficients. In the unmasked case the complete curvature, amplitude and denominator corrections in odd radial bands together cost only \(O(K)\), even summing absolute band errors. The same conclusion for the single full window \(a=w(r/T)\), \(T\ge 4L\), with a fixed mask A, holds by §3. This does **not** give an \(O(K)\) estimate for the surviving nonzero trace multiplied by the additive odd kernel.

## 1. An additive power estimate including the smooth lower cutoff

For \(\widehat D(t)=\int e^{itx}dD(x)\), uniformly for \(W\ge1\),
\[
 \int_{|t|\le W/K}|\widehat D(t)|^2\,dt\ll W\log^2(2W).           \tag{2}
\]
For \(W\le K/8\), write the smooth multiplier as \(\eta(x/K)-(1-\rho(x/Z))\); for large K these are exactly the same on the positive axis in combination as the product above. Apply lane2/MicrolocalRH (3) to the two centered sums over all integers with the two fixed profiles and sizes K and Z. In the latter use \(\max(1,WZ/K)\) as local parameter, accounting for angular versus cyclic frequency. Replacing the unit lattice part by dx costs \(O(1)\) pointwise on this interval by bounded variation and the uniformly bounded discrepancy of \(\sum_{n\le u}e^{itn}\) from \(\int_0^u e^{itx}dx\) for \(|t|\le1\) (geometric series). Since \(Z>\sqrt K\) for large K, omitted prime powers in the combined profile have exponent at least 2 and total mass \(O(\sqrt K)\) by Chebyshev. Their integrated square therefore costs \(O(W)\). For larger W use periodic Parseval on the discrete part (\(O(KL)\) per period) and ordinary Plancherel on the density. This proves (2); no uniformity in the profile of a sharp lower cutoff is used.

The same estimate for \(\widehat D(t+u/K)\) costs at most an extra factor \(O((1+|u|)^3)\) by enlarging W. Consequently, if \(G_V(X,Y,s)\) has uniformly compact support in X,Y, is smooth there and uniformly Schwartz in s with all derivatives, then
\[
 \left|[G_V(x/K,y/K,V(1-z))]\right|\ll K\log^2(2V).               \tag{3}
\]
Indeed Fourier invert in all three variables; at dual variables \(u,v,\xi\) the transforms are evaluated at \((u-V\xi)/K,(v-V\xi)/K\). Over \(|\xi|\le R,\ R\ge1\), Cauchy and (2) bound their integrated product by
\(O(KR\log^2(2VR)(1+|u|)^2(1+|v|)^2)\).
Rapid decay of the transformed profile permits summing dyadic R and integrating u,v. Only fixed finite derivative bounds of sufficiently high order are needed.

## 2. Estimate on the boundary tube and its complement

Symmetrize A before applying any bounds. Localize z to a smooth fixed neighborhood of 1 inside \((1/2,3/2)\). There \(A_V^s(X,Y)-B_V(X)=(z-1)C_V(X,Y)\) with smooth uniformly bounded derivatives by the fundamental theorem of calculus. Extensions are chosen so the identity also holds just beyond the ends of the line, or use a fixed smooth extension of A first and define B by that extension. Any difference between two extensions of B is flat at 1 for \(X>1\) and satisfies the same bound on \(X,Y\ge0\) by Taylor expansion, or may be estimated by the endpoint argument below.

With \(s=V(1-z)\) one has \(V\log(1/z)=s\kappa(z)\), where \(\kappa>0\) is smooth, \(\kappa(1)=1\). After \(r=Vt\), the radial profile is a sine transform of \(b_V(t)t/(t^2+4/V^2)\) evaluated at \(s\kappa(z)\), times \(z^{-2}\) and the common normalization. Its difference from the additive profile is \(V^{-1}\) times a uniformly Schwartz profile in s with smooth z dependence: changing the denominator costs \(O(V^{-2})\) in every fixed profile norm, and changing either \(z^{-2}\) or \(\kappa\) gives a factor \(z-1=-s/V\) by Taylor's formula. Insert fixed cutoffs equal to one on the coordinate support. With (3) the total difference on the tube costs \(O(K\log^2(2V)/V)\) per V.

Off the tube the additive profile and all its fixed z derivatives are \(O_A(V^{-A})\). The radial profile and its first two z derivatives are \(O_A(L^8 V^{-A})\) on \(2/L^2\le z\le4\), by repeated integration by parts in t (increasing the number of integrations for each derivative). The primitive \(F(x)=D([0,x])\) has \(\|F\|_2\ll K,\ |F(2K)|\ll\sqrt K\) by Cramér and the argument in RadialWindowCollapse. Thus any kernel bounded with its derivatives \(\partial_X,\partial_Y,\partial_X\partial_Y\) by M on \([1/L^2,2]^2\) costs \(O(KM)\) by integrating by parts in both variables. This gives \(O(K L^8 V^{-12})\), summable for \(V\ge L\). For an arbitrary smooth extension of B, subtract the canonical one; the difference vanishes to all orders at \(X=1\) and is zero below. On \(X>1,\ Y\ge0\), \(0<X-1\le z-1\), so Taylor to order six against the Schwartz additive profile bounds the same three derivatives and the function by \(O(V^{-3})\), sufficient by the same argument. This proves (1).

## 3. Full window (no artificial singularity for small S)

With no window, interpreted by symmetric convergence, the odd kernels are
\[
 O_\infty(z)=\tfrac12\operatorname{sgn}(1-z)\min(1,z^{-4}),
 \qquad P_\infty(z)=\tfrac12\operatorname{sgn}(1-z).
\]
This follows by Fourier inversion of \(r/(4+r^2)\) and the sine integral; both values at z=1 are zero. For fixed A, \(A^s O_\infty-B P_\infty\) is continuous across \(X+Y=1\), smooth with bounded first and second derivatives on each side and has at most a bounded first-derivative jump. By the same double integration by parts its regular part costs \(O(K)\), and the singular part costs at most
\(O(K^{-1}\int_0^K |F(x)F(K-x)|dx)=O(K)\). One can mollify the continuous kernel and use Cauchy uniformly on the translated lines before taking the limit; this also handles atoms. Removing \(1-w(r/T)\) from the full kernel costs \(O(K)\) by (1), since its smooth annuli begin at \(V\asymp_w T\), with the lower constant harmless. To justify this last limit, take partial telescoping smooth low passes: for fixed K and \(z\in[2/L^2,4]\) the truncated sine integral is bounded uniformly in cutoff by Dirichlet's test (the radial factor adds at most \(O(L^4)\)), and tends to its symmetric value, also on the diagonal. Dominated convergence for the finite measures suffices. Thus the whole comparison costs \(O(K)\), not a loss per scale.

In particular smooth normal polynomial moments with vanishing trace cannot furnish the missing cancellation or create a peak. The constant trace remains, and (1) leaves intact its signed odd radial imbalance.
