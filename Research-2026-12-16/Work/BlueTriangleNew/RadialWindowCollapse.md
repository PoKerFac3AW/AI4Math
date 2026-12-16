# Radial cutoff: exact angle collapse and harmless logarithmic weights

This supplies the fixed-total-frequency reduction for the actual two forward prime errors. Ordinary RH. It is a paper computation, not a proof of their remaining signed correlation and not Lean-checked.

Use the finite signed measure \(d\mathcal M(x)=\rho(x/Z)\eta(x/K)dM(x)\) of RatioMatched, \(Z=K/(1+\log K)^2\), where \(dM\) is the prime-power minus \(dx\) measure of EulerModulus. Its total variation is \(O(K)\), with support in \([Z,2K]\). Define \(d\omega=d\mathcal M/(x\log x)\), \(B(t)=\int x^{-it}d\omega(x)\), \(L=1+\log K\), \(T=K/L^2\). Use a smooth even real \(w\), supported in \([-1,1]\), equal to one near zero.

In the simplex kernel \(W(t,s)=\int_{x',y'>0,\ x'+y'\le K}(x')^{it}(y')^{is}\log x'\log y'\,dx'dy'\), replace the product frequency window by \(w((t+s)/T)\). Denote this forward statistic by \(J_{\text{rad}}\), with the normalization \((2\pi)^{-2}\) against \(B(t)B(s) W(t,s)\). The forward statistic with the original product window uses the same normalization. Both agree with the sharp signed simplex integral against \(d\mathcal M(x)d\mathcal M(y)\) to \(O(KL^2)\): see the details below. Thus this replacement is at the original target tolerance, not a pointwise replacement of the complex kernels.

## Exact angle collapse

For \(r=t+s\), \(S=x+y\), \(h=K/S\), the inner \(t\)-integral is exactly
\[
 \frac{1}{2\pi}\int_{\mathbb R}
 W(t,r-t)x^{-it}y^{-i(r-t)}\,dt
 =xy\int_0^{h} z^{1+ir}\log(zx)\log(zy)\,dz.
\]
To verify, change the simplex variables to \(\log(x'/x)\) and \(\log(y'/y)\). The \(t\)-Fourier inversion fixes their difference at zero. The one-dimensional slice obtained by integrating in the common log coordinate is continuous in the difference; its Fourier transform is absolutely integrable by the Gamma ratio and the exponential in opposite large signs for fixed \(r\). This justifies classical Fourier inversion without integrating a formal delta. In particular all pairs with an identical sum \(S\) have the same carrier \(h^{ir}\); individual ratios change only the two real log weights. There is no cancellation from the phase between pairs on the same sum.

## Move log weights to the window

The elementary antiderivative, after division by \(\log x\log y\), is
\[
 R(r,h)+ \frac{1}{i}\Big(\frac1{\log x}+\frac1{\log y}\Big)\partial_rR(r,h)
       -\frac{1}{\log x\log y}\partial_r^2 R(r,h),
 \qquad R(r,h)=\frac{h^{2+ir}}{2+ir}.
\]
Indeed the derivatives insert \(\log z\) in the integral from 0 to h. In \(\int w(r/T)dr\) move the derivatives onto \(w\); for \(k=1,2\) each kernel correction is
\[
 \ll_{A} \frac{h^2}{(TL)^k}(1+T|\log h|)^{-A}.
\]
The support of the differentiated \(w\) is a fixed annulus in \(r/T\), and repeated integration by parts there gives the decay. On \(S\in[K/2,3K/2]\) use the true additive strip bound from EulerModulus (6) and sum dyadic distances from the boundary (width \(K/T=L^2\)); the total integral of the weight against \(|d\mathcal M|^2\) is \(O(KL^2)\). Off that range \(h^2\ll L^4\), the decay is \(O_A(T^{-A})\), and the total variation is \(O(K^2)\). This puts all derivative corrections at \(O(L^3)\).

## The window and the remaining integral

The inverse transform of \((2+ir)^{-1}\) is \(\mathbf 1_{v>0}e^{-2v}\) in the convention \((2\pi)^{-1}\int e^{irv}dr\). Consequently the main radial kernel is
\[
 (2\pi)^{-1}\int w(r/T)R(r,h)\,dr
  = \int_{\mathbb R}\phi_T(u)e^{2u}\,\mathbf 1_{\log h>u}\,du ,
\]
where \(\phi_T\) is the even Schwartz inverse window. This displayed integral is convergent on its upper cutoff; for estimates restrict \(|u|\le1/20\). The lower tail has \(e^{2u}\) decay; the truncated upper tail at \(\log h\) costs \(O_A(T^{-A}L^4)\) since \(h^2\ll L^4\). For bounded shifts the weight changes by \(O(|u|)\) and the indicator only changes in \(|S-K|\ll K|u|\). The same full tent strip estimate gives \(O(KL^2)\). In the product-window version there are independent shifts in each coordinate; the same strip estimate and \(O(|u_1|+|u_2|)\) smooth weights give \(O(KL^2)\), as in EulerModulus. The one sided/full boundary atom is covered by the strip, not omitted.

Thus, at the required tolerance, the only unresolved contribution can be evaluated as
\[
 \frac{1}{2\pi}\int_{\mathbb R} w(r/T)
       \int\!\!\int\frac{(K/(x+y))^{2+ir}}{2+ir}\,d\mathcal M(x)d\mathcal M(y)\,dr .
\]
No positivity replacement, no new axiom, and no assumption that the sharp signed sum is already bounded. This computation tests why angular oscillation fails and leaves the actual radial signed imbalance, not a bound for it.


## The even radial part costs \(O(K)\), leaving only the odd part

In the real integrand the even term is \(h^2\cdot 2\cos(r\log h)/(4+r^2)\). Without the window its inverse Fourier kernel is
\[
 \tfrac12 h^2 e^{-2|\log h|}
 =\tfrac12\min(1,(K/(x+y))^4).
\]
With the window this is the common log-shift average of the same kernel with \(K'=Ke^{-u}\), multiplied by \(\phi_T(u)e^{2u}\). For \(|u|\le 1/20\) the kernel as a function of \(S=x+y\) is continuous, with bounded derivative \(O(1/K)\), ordinary second derivative \(O(1/K^2)\), and one derivative jump of size \(O(1/K)\) at \(S=K'\). This is a bound on its distributional second derivative, not a pointwise estimate across the derivative jump. Tails are negligible by the same cutoff argument.

Write \(G(x)=\mathcal M([0,x])\) on \([0,2K]\). Cramér gives \(\|G\|_2\ll K\) and the smooth support gives \(|G(2K)|\ll\sqrt K\). To check the latter two for this measure, integrate the dyadic support multiplier against the ordinary cumulative prime error \(\psi(x)-x\), and subtract the removed prime powers of total mass \(O(\sqrt K)\). The multiplier derivative is \(O(1/Z)\) on an interval of size \(O(Z)\) and \(O(1/K)\) on an interval of size \(O(K)\). Cauchy using the corresponding Cramér norms \(O(Z)\), \(O(K)\) bounds the total integral of the primitive times this derivative by \(O(\sqrt Z+\sqrt K)\). The undifferentiated multiplier times the original primitive costs \(O(K)\) in \(L^2\). After integrating by parts in both variables, the smooth second derivative contributes \(O(\|G\|_1^2/K^2)=O(K)\), the derivative jump gives \(O(K^{-1}\int |G(x)G(K'-x)|dx)=O(K)\), and the two kinds of upper boundary terms give \(O(|G(2K)|^2+|G(2K)|\|G\|_1/K)=O(K)\). This proves the even bound for the entire window. The remaining real radial term is the one with \(r\sin(r\log(K/(x+y)))/(4+r^2)\); it vanishes exactly at \(x+y=K\) but estimates on only one side or only average centers do not bound its signed imbalance uniformly.

