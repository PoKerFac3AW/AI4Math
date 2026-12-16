# A dyadic pair-correlation criterion for the sharp centered triangle

Paper reduction under RH. The new input below is sufficient, not assumed in
the frozen theorem. Unlike the smooth shell route, the reduction ends directly
at the sharp triangle. Compare [Goldston–Suriajaya, Theorem 5(B) and (23)](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/7377441/7377441.pdf)
and the earlier local criterion [WholeZeroArcCondition](lane2/WholeZeroArcCondition.md).
The point of using the physical window inequality is to avoid a frequency
cutoff at a small power of the center.

## 1. Two alternative sufficient hypotheses

Use unnormalized $F(X,T)$ from (22) of the cited paper, counting zeros with
multiplicity. Write $X=2^j$, $T=2^t$, $L_X=\log(2X)$. One sufficient input is
\[
 \sum_{0\le t\le j} F(X,2^t)/2^t\ll L_X^2
 \qquad\text{for every dyadic } X\ge2.                         \tag{A}
\]
It would follow from the stronger uniform bound $F(X,T)\ll T\log X$ on
$2\le T\le X$ (for the smallest heights use the trivial bound).
Ordinary limiting pair correlation against fixed tests is not used as a
substitute for (A). The height layers in (A) may share an error budget.

Here is a second sufficient input using only gaps below one. Set
$J_T=\{\gamma:T<\gamma\le2T\}$, $\rho_\gamma=1/2+i\gamma$. It suffices that
\[
 \sum_{\substack{T\ {\rm dyadic}\\ \exp(L_X^{2/3})<T\le X}}
 \frac1T \sum_{\substack{\gamma,\gamma'\in J_T\\
 1/\log(2T)<|\Delta|<1}}
 (1-|\Delta|)\cos(\Delta\log X)\ \ll_{\rm upper}\ L_X^2,
 \qquad \Delta=\gamma-\gamma'.                                  \tag{B}
\]
Only a one-sided upper bound is required. There is no absolute value inside
the sums. The weights and gap range in (B) differ from (A).

## 2. From either hypothesis to local zero energy

Put $P_{X,T}(v)=\sum_{\gamma\in J_T} e^{i\gamma(\log X+v)}$ and
$D_{X,T}=\int_{-2}^2|P_{X,T}(v)|^2dv$. We claim
\[
 \sum_{t=0}^{j}D_{X,2^t}/2^t\ll L_X^2.                           \tag{C}
\]
Under (A), $F(X,T)$ is the squared norm of the partial sum up to T in
$e^{-2|v|}dv$. Difference two partial sums and use $e^{-2|v|}\ge e^{-4}$
on the required interval. The extra top endpoint $2X$ costs $O(L_X^2)$
after normalization, by the standard unit-interval zero count and the
summable Lorentzian kernel. The same argument gives
$D_{X,T}\ll T\log^2(2T)$ for every X,T.

Under (B), the nonnegative triangular-gap form over all pairs in $J_T$ is
\[
 \frac1{2\pi}\int_{\mathbb R}|P_{X,T}(v)|^2
       \left(\frac{\sin(v/2)}{v/2}\right)^2\,dv .
\]
It dominates a constant times $D_{X,T}$. For $\log T\le L_X^{2/3}$
use the preceding trivial bound for D, costing $O(L_X^2)$ in total.
For larger T, pairs with $|\Delta|\le1/\log(2T)$ number
$O(T\log(2T))$, including repeated ordinates. Indeed integrate
$F((2T)^{|\alpha|},2T)$ against $(1-|\alpha|)_+$ over $[-1,1]$.
On expansion the sinc-squared transform and Lorentzian are nonnegative
and bounded below by positive constants on the selected gaps. The upper
bound follows from Montgomery's proved range (23), since the integral
of $(2T)^{-2|\alpha|}\log^2(2T)$ is $O(\log(2T))$. These pairs therefore
cost $O(L_X^2)$ summed with weights $1/T$. This proves (C).

## 3. The local window estimate

Write $E(x)=\psi(x)-x$ for $x\ge0$. On RH the explicit formula for $x>1$
away from prime powers is
\[
 E(x)=-2\Re\sum_{T\ {\rm dyadic},\,T\ge1}E_T(x)
       -\log(2\pi)-\tfrac12\log(1-x^{-2}),\quad
 E_T(x)=\sum_{\gamma\in J_T}x^{\rho_\gamma}/\rho_\gamma .
\]
Use the usual symmetric height limit (endpoints can be avoided by taking
nearby heights yielding the same finite lists). Any fixed low zeros could
equally be included in the smooth remainder. For $X\ge4$ let
$I_X=[X/2,2X]$. Direct differentiation and $v=\log(x/X)$ give
\[
 \|E_T'\|_{L^2(I_X)}\le\sqrt{D_{X,T}},\qquad
 \|E_T\|_{L^2(I_X)}\ll (X/T)(\sqrt{D_{X,T}}+1).                 \tag{1}
\]
For the second bound use a smooth multiplier
$\chi(\gamma/T)/(1/2+i\gamma)$ with $\chi=1$ on $[1,2]$ and compact in
$(1/2,3)$. Its inverse angular Fourier transform is
$O_A((1+T|v|)^{-A})$ by scaling and integration by parts.
Convolve with P on $|v|\le\log 2$. The part of P on $[-2,2]$ costs
$O(T^{-1}\sqrt D)$ in local norm by Young's inequality. The rest is
separated by a fixed distance and bounded pointwise by $O(T\log(2T))$,
so the tail costs $O(T^{-1})$ on taking A large. Multiplication by
$x^{1/2}$ and conversion to dx cost $O(X)$. This justifies localization
without using a global supremum of F at nearby centers.
The dyadic series converges absolutely in local $L^2$ by the trivial D bound,
and the explicit formula identifies the limit almost everywhere. It also gives
$\int_0^{2X}|E(x)|^2dx\ll X^2$ by geometric summation of dyadic x intervals
and a direct bound on the initial compact interval.

For integer $h=2^k\le X/2$, Minkowski and (1) give
\[
 h^{-1/2}\|E_T(x)-E_T(x-h)\|_{L^2([X,2X])}
 \ll \sqrt X\,2^{-|k+t-j|/2}
       \left(\sqrt{D_{X,T}/T}+1/\sqrt T\right).                 \tag{2}
\]
Indeed the two bounds before division by $\sqrt h$ are h times the derivative
norm and twice the original norm. The smooth remainder contributes $O(1)$
after division, which is covered by $\sqrt X\,2^{-(j-k)/2}$.
For $t>j$ use the trivial D bound in (2) and sum the geometric tail:
the total is $O(\sqrt X\,2^{-k/2}L_X)$.

## 4. Sharp arithmetic endpoints and the Lean interface

Let $L=\lceil\log_2 N\rceil$ and $z(n)=\Lambda(n)-1$.
For $i\le N$ the existing Lean window is
$W_h(i)=\sum_{1\le a\le i,\ i<a+h}z(a)$.
When $i\ge h$ it equals $E(x)-E(x-h)$ for almost every $i\le x<i+1$,
since both fractional parts agree. For $i<h$ it is $E(x)+\{x\}$.
The term $i=0$ vanishes. Group $i$ into $X\le i<2X$ with $X=2^j$,
$0\le j\le L$, retaining only $i\le N$.
If $h\ge X$, use the full integral bound on E from §3 on both endpoints,
with the second evaluated only when $i\ge h$. This gives a bound
$O(X/\sqrt h)$ for the normalized block norm.
For $X=1,2$ the small remaining cases are absorbed by increasing constants.

Define $w(k,n)=(3/4)^{|k-n|}$. For $0\le n\le j$ set $T=2^{j-n}$ and take
\[
 A_{jn}=C_0\sqrt X\left(\sqrt{D_{X,T}/T}+1/\sqrt T+
                  1_{n=0}L_X+1_{n=j}\right)
\]
with absolute $C_0$ large enough, and zero for $n>j$. The last two
summands cover heights above X and the prefix or smooth-remainder costs.
Since $2^{-1/2}<3/4$, the preceding estimates prove
\[
 \frac1h\sum_{i=0}^N W_h(i)^2
 \le\sum_{j=0}^L\left(\sum_{n=0}^L w(k,n) A_{jn}\right)^2 .
\]
By (C), $\sum_{j,n}A_{jn}^2\ll\sum_{j=0}^L 2^j\log^2(2^{j+1})
\ll N\log^2 N$ for $N\ge2$.
These are exactly the hypotheses of BluePair.Majorant. Each row and column
of w sums to at most 8. The Lean theorem BluePair.schur bounds its squared
operator norm by 64. BluePair.triangle then uses BlueCenteredPhysical.bound,
including the full boundary $a+b=N$, to give
\[
 \left|\sum_{a,b\ge1,\ a+b\le N} z(a)z(b)\right|\ll N\log^2 N .
\]

## 5. What is still missing

Sections 1–4 are a conditional paper derivation; the last matrix and
triangle inequalities have Lean proofs. The actual missing cancellation
can be isolated in the one-sided signed sum (B). Neither RH alone nor a
fixed-test limiting pair correlation law has been shown here to give (B).
The classical F upper bound in the proved range was used only for microscopic
pairs. Inserting absolute values for the remaining pairs would in general
reintroduce an extra logarithm in this method. The current Lean conclusion
has an explicit Majorant input. It has not been submitted as the frozen
theorem.

