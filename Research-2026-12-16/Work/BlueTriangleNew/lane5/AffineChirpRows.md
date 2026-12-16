# Chirp conjugation on all long positive affine rows, including DE below M

Paper theorem under ordinary RH. Companion to TrueAnnularDiagonals,
not a positivity estimate or an assumption on prime pairs. The saving
below applies even when both cofactor lengths are small powers of M,
outside the square-root range of lane4/PositiveRows.
Use exactly the definitions through the bracket in TrueAnnularDiagonals:
in particular the physical annulus profile is odd Schwartz, the prime
threshold is common, and \(K^\delta\le M\le K^{1-\delta}\).

Fix \(0<\theta<1\), \(1\le D,E\le K/P\), integers \(1\le a,b_0\le K^2\)
with \((a,b_0)=1\), and a nonzero integer h. Sum over any subinterval
of the row
\[
 D\le d\le 2D,\quad E\le e\le 2E,\quad b_0 e-a d=h,\quad(d,e)=1.
\]
Both indices must be at least two. Set \(R=\min(D/b_0,E/a)\ge M^\theta\).
There is \(c=c(\delta,\theta)>0\) such that uniformly in these parameters,
\[
 \left|\sum_{\rm row}[R_d,R_e]\right|
 \ll K^{1-c}\frac{R}{\sqrt{DE}}.                                      \tag{1}
\]
If \(\psi\) has vanishing moments of orders 0 through \(l-1\), then
\[
 \left|\sum_{\rm row}(T_{de}-I_{de})\right|
 \ll K^{1-c}\frac{R}{\sqrt{DE}}+
 C_\epsilon K^{3/2+\epsilon}\frac{R}{\sqrt{DE}}
  (D^{-1/2}+E^{-1/2})M^{-1-l}.                                       \tag{2}
\]
In particular this saves a power relative to \(KR/\sqrt{DE}\)
for the original smooth shell (all moments vanish), and also for
any fixed smooth odd physical annulus if \(M\ge K^{1/4}\) because
\(D,E\ge M^\theta\). The local model is retained in (2).

## 1. Operator reduction

We may exchange coordinates and coefficients to ensure \(h<0\).
This is essential to avoid a zero modulation frequency. By §1 of
TrueAnnularDiagonals the mixed terms cost precisely the second
budget of (2), and the discrepancy of the sampled local term from
the continuous one costs \(O_\epsilon(K^{1+\epsilon} R/(DE))\),
absorbed by reducing c. Thus it suffices to prove (1).

Use the centered Mellin formula, Fourier dyadic weights \(w_T\)
and stationary reduction in §2 of that note. The number of row
points is \(O(R)\). Each product now carries the prefactor
\(K^{2\sigma}(DE)^{-\sigma}\), up to a uniformly bounded cofactor
weight \(u_d=(d/D)^{-\sigma}(e/E)^{-\sigma}\) of bounded variation.
For \(T< M^{1/2}\), use the elementary single-pair operator bound
\(O_\epsilon(K^{1+\epsilon}w_T/\sqrt{DE})\): the separated linear
phases have modulus one and the common Hankel kernel has Fourier
supremum \(O(T^{-1})\) by the single saddle there, while each input
norm is \(O_\epsilon(K^\epsilon \sqrt T)\). The same bound holds
at bounded m by the test bound with weight \(M^{-2}\). These ranges
save \(M^{-1}\) after summing. The tail \(T>M^2\) is negligible by
Schwartz decay; errors from the Mellin restriction obey the
single-pair bound times \(T^{-1}\) for \(T>1\), by the same proof.
For \(M^{1/2}\le T\le M^2\) remove the separable amplitudes with
absolutely summable cost \(O(w_T)\), reflecting negative m as before.
It remains to estimate the norm on \(L^2(dt')\to L^2(dt)\) of
\[
 \mathcal B f(t)=\int H_T(t+t')\sum_{\rm row}u_d\,
    e^{i(t+t')\log d+i t'\lambda_d} f(t')\,dt',\qquad
 \lambda_d=\log\frac{b_0 e}{a d}=\log(1+h/(ad)),
\]
\[
 H_T(r)=T^{-3/2}\chi(r/T)\exp(i[r\log(r/(2\pi))-r]).
\]
Here \(\chi\) is smooth compact inside the positive axis, f supported
on the positive interval \(I=[c_b T,C_b T]\). The removed phase
\(\exp(it'\log(a/b_0))\) has been absorbed in f, not in its support.

Fourier transform in t with angular convention \(\exp(-i\xi t)\).
Writing \(F(\xi)=\int f(t')e^{i\xi t'}dt'\), obtain exactly
\[
 \widehat{\mathcal B f}(\xi)=
 \sum_{\rm row}u_d\widehat H_T(\xi-\log d)F(\xi+\lambda_d).             \tag{3}
\]
In particular the translation is **plus**, not minus. Single saddle
expansion as in TrueAnnularDiagonals gives
\[
 \widehat H_T(\xi-\log d)=T^{-1}
 A(\xi-\log(TD),d/D)\exp(-2\pi i\exp(\xi)/d)+O(T^{-2})
\]
uniformly in all \(\xi\), with smooth bounded seminorms and compact
support in the first argument. Indeed the saddle is \(2\pi\exp(\xi)/d\);
outside a fixed enlarged box integrate by parts. Errors cost
\(O(R T^{-2})\|F\|_2\) by the translation isometry. Expand A in separated
smooth Fourier factors on a fixed enlarged box, retaining compact output
support and with summable costs even after one scaled d derivative.
It suffices to handle any resulting weight \(v_d\) of bounded supremum
and total variation, normalized to one.

## 2. Exact conjugation and frequency localization

Let \(Q=aD/|h|\), bounded below by \(1/2\) since \(0<|h|<ad\).
All shifts \(\lambda_d\) differ from \(\lambda_*=\log(b_0E/(aD))\)
by at most \(\log 2\). Use a smooth cutoff \(\chi_0\) equal to one on
the required translated support, as a function of
\(y=\xi-\log(TD)-\lambda_*\), with fixed compact support. Put
\[
 G(\xi)=\chi_0(y)\exp(-2\pi i a\exp(\xi)/h)F(\xi).
\]
The elementary identity
\[
 \frac a h(\exp(\xi+\lambda_d)-\exp(\xi))=\exp(\xi)/d
\]
shows the remaining operator, apart from the output cutoff, unit
modulation and \(T^{-1}\), is precisely
\(\sum_{\rm row}v_d G(\xi+\lambda_d)\).
This is a translation multiplier, not an estimate of the individual
terms by absolute values.

On the support of \(\chi_0\), the derivative of the phase in G for
one input height \(t'\in I\) is
\(t'+2\pi a\exp(\xi)/|h|\asymp T(1+b_0 E/|h|)\asymp TQ\);
use \(ad=b_0e+|h|\) on a nonempty row. Higher derivatives are \(O(TQ)\).
Thus outside \([c_1 TQ,C_1 TQ]\) with fixed generous margins,
\[
 |\widehat G(\tau)|\ll_B\sqrt T\,\|f\|_2(TQ+|\tau|)^{-B}
\]
by repeated integration by parts followed by Cauchy. This tail is
negligible in L2 even with the trivial multiplier \(O(R)\). On the
retained band it remains to show
\[
 \left|\sum_{\rm row}v_d\exp(i\tau\lambda_d)\right|
 \ll R K^{-c'}.                                                       \tag{4}
\]

## 3. All derivative orders and the coprimality condition

Write \(d=d_0+b_0 z,\ e=e_0+a z\) with integer z in an interval
of length \(O(R)\). For every \(j\ge1\),
\[
 |\lambda^{(j)}(z)|=(j-1)!\big((a/e)^j-(b_0/d)^j\big)
 \asymp_j R^{-j}/Q.
\]
Indeed \(a/e>b_0/d\), their maximum is comparable to \(1/R\), and
\(1-b_0e/(ad)=|h|/(ad)\asymp 1/Q\). Each derivative has fixed sign.
Expand \((d,e)=1\) by divisors \(s\mid |h|\); both congruences are
a single residue class of z modulo s since \((a,b_0)=1\).
For \(s>R^{1/4}\) use the trivial count \(O(R^{3/4})\) per divisor.
There are only \(K^{o(1)}\) divisors since \(|h|\ll K^3\).
For smaller s write \(z=z_s+s j\), \(L=R/s\ge R^{3/4}\).
The phase \(\tau\lambda(z_s+s j)\) has derivatives of each fixed
order k of magnitude \(\asymp_k T L^{-k}\) and fixed sign throughout
the interval. Here \(L^{1/4}\ll T\le L^{C(\delta,\theta)}\), since
\(R\le K/P=CMK^\nu\ll M^{5/4}\) and \(R\ge M^\theta\).

For clarity, on any subinterval of length \(O(L)\) these derivative
bounds imply \(O(L^{1-\kappa})\) for the unweighted sum. For
\(L^{1/4}\ll T\le L^{3/2}\) the second derivative test gives
\(O(\sqrt T+L/\sqrt T)\). Otherwise apply van der Corput differencing
with shifts through \(L^{1/2}\). Shifts below \(L^{.45}\) cost only
\(O(L^{-.05})\) in the normalized squared bound, by trivial estimation.
For every larger shift j the differenced phase has the same derivative
conditions with parameter \(Tj/L\), by integrating the next derivative
of fixed sign. This is at least \(L^{.95}\) and the upper exponent
drops by at least \(1/2\). Induction in a fixed number of steps proves
the assertion, allowing interval intersections and arbitrary endpoints.
Partial summation absorbs \(v_d\). Summing over s and reducing the saving
to absorb the divisor count proves (4).

Plancherel now bounds the operator in (3) by
\(O((R/T)(K^{-c'}+T^{-1}))\). Multiplying by the two input norms,
restoring the prefactor with \(\eta,\epsilon\) sufficiently small
and summing \(w_T\) proves (1).

For a fixed slope and dyadic box, distinct h give disjoint rows, so any
\(K^{c/2}\) of them with bounded scalar weights are allowed. For a list
of different slopes with at most \(K^{c/4}\) distinct lines in total,
assign intersections to the earliest line: any two distinct lines meet
in at most one point, each costing \(O_\epsilon(K^{1+\epsilon}/\sqrt{DE})\)
for the centered term by the single-pair bound above. Reduce c below
\(\delta\theta/4\) if necessary. The mixed and local bounds are absolute
over points, so the same assignment works without a double count.
This does not control an arbitrary dense family of rows.

