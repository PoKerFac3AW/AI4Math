# Fixed-sum exclusion inside the surviving Legendre hyperbola

This is a bound on an actual part of (1) of LegendreHyperbola.md, under ordinary RH. Let V run over dyadic powers with
\[
 V\le\max(|\gamma|,|\gamma'|)<2V,\qquad \ell_V=\log(2V).
\]
Only same-sign pairs occur in (1). For each V choose **any** at most \(C_0\sqrt V\) real centers s, even after seeing the zeros and N. Delete all ordered pairs satisfying
\[
 |\gamma+\gamma'-s|\le1/\ell_V
\]
for at least one of those centers. Their total cost is \(O_{C_0}(N\log^2(2N))\). More generally one may choose any set of \(O(V^{3/2}\ell_V)\) pairs per V with any weights of modulus at most one, as long as the weights are independent of m within a given H block. Thus exact total-height fibers, a single tight cluster, or even a union of this many such neighborhoods cannot by themselves carry an unbounded multiple of the target.

## 1. Uniform signed m-cancellation for each actual pair

Write \(G=\max(|\gamma|,|\gamma'|)\), \(U=\min(|\gamma|,|\gamma'|)\). Nonempty support requires \(m\asymp H,\ H^2\asymp GU\), because \(|r(m)|\le1/2\). Hence O(1) H occur per pair. By conjugation consider positive ordinates. With \(z_m\) from §3 of the parent note, let \(u_m=z_m/|z_m|\). Its consecutive phase advance has continuous determination
\[
 \Theta(s)=\pi+\arg(\rho-s)-\arg(\rho+s)+\arg(\sigma-s)-\arg(\sigma+s)
\]
at \(s=m\), with all arguments in \((0,\pi)\). On \(H/2\le s\le2H\), for large H,
\[
 \Theta'(s)=\sum_{g\in\{G,U\}\ {\rm with\ repetitions}}
 \left[\frac{g}{(s-1/2)^2+g^2}+\frac{g}{(s+1/2)^2+g^2}\right]\asymp 1/V.
\]
Indeed the G terms have size \(1/G\), while \(U/(H^2+U^2)\asymp1/G\). This also handles highly unequal pairs without applying a balanced-height approximation. For any subinterval the sum of \(u_m\) is \(O(\sqrt V)\): there are O(1) possible multiples of \(2\pi\), and advances within \(V^{-1/2}\) of them occupy \(O(\sqrt V)\) indices by the derivative bound. On each complementary interval telescope \(u_m=(u_m-u_{m+1})/(1-e^{i\Theta(m)})\); the supremum and variation of the reciprocal are \(O(\sqrt V)\) by monotonicity and the cotangent formula. Bounded H are harmless.

The remaining multiplier of \(u_m\) in (1) is
\[
 |z_m|\,b(m/H)w(m/J)\theta(r(m)/\tau)\frac{4m^2}{(\rho+m)(\sigma+m)}.
\]
Its supremum plus total variation is \(O(NH^2/[(H+G)^2(H+U)^2])=O(N/V^2)\). Indeed \(|z_m|=R/(|\rho+m-1||\sigma+m-1|)\); the rational factors have derivatives at most the corresponding scale bound divided by H, and \(\theta(r/\tau)\) has bounded variation independently of \(\tau\), since r is monotone. Partial summation proves the asserted \(O(N/V^{3/2})\) per pair, **after** m-summation and before any averaging in N. This immediately proves the general pair-count version by summing \(\sum_{V\le N^5}\ell_V\ll\log^2(2N)\).

## 2. Counting actual reflected short neighborhoods

Partition \([0,2V]\) into bins of length \(1/\ell_V\) and let \(n_i\) count positive ordinates therein with multiplicity. On RH,
\(\sum_i n_i^2\ll V\ell_V\), by [Montgomery 1973, Corollary 1, (6)](https://www-personal.umich.edu/~hlm/paircor1.pdf) with a fixed sufficiently small sinc bandwidth so the squared sinc and the weight are bounded below for differences at most \(1/\ell_V\). This uses the proved short-distance estimate, not the full pair-correlation conjecture. For each s the corresponding reflected count is bounded by a sum of \(n_i n_j\) over \(i+j=s\ell_V+O(1)\); each of the boundedly many anti-diagonals costs at most \(\sum n_i^2\) by Cauchy. Reflection gives the same estimate for negative pairs. Taking unions proves the assertion without disjointness or generic-spacing hypotheses.

This does not show that all relevant sums lie in such a sparse set. No control of an unrestricted superposition of the remaining fibers is claimed.
