# Removing the mixed Vaughan term by primitive conductor

Paper argument. Use [DirectVaughan](DirectVaughan.md) §1 with integer K,
$K^\delta\le H=K/M\le K^{h_0}$ for fixed $0<\delta\le h_0<1/20$.
Fix $\sigma>0$ with $h_0+\sigma\le1/20$ and set
$Y=K^{1/2-h_0-\sigma}$. For $UV\le Y$ we obtain for some $\kappa>0$
\[
 B(f,I)\ll K^{1-\kappa},\qquad
 B(f,f)=B(T,T)+O(K^{1-\kappa}).
\]
Indeed $B(f,f)-B(T,T)=2B(f,I)-B(I,I)$ and DirectVaughan §6 handles the last
term. This uses neither RH nor the alternative hypothesis. The price relative
to Stage 43 is a shorter Type I cutoff. The same argument permits different
eligible cutoffs on the two sides. All implied exponents may depend on the
fixed gaps. No uniformity as those gaps vanish is claimed.

## 1. Physical shift

The constant inputs are negligible by Poisson. Write the I side as free
multiples of d with coefficients $\alpha_d=u(d)$ or $(u*v)(d)$ times,
where appropriate, $\log(K/d)$, absorbing $\log(n/K)$ into a smooth
profile as in DirectVaughan. Put $W(x)=\int\phi(t)e(tx)\,dt$. For the
other side write n for the argument of $\Lambda$. The free multiple
is $K+s-n$ with $s\equiv n-K\bmod d$. Replace its smooth profile by its
value at $1-n/K$. This costs $\ll K^\epsilon H^2$ by the first absolute
moment of W and the divisor bound on $K+s-n$, truncating $|s|\le HK^\epsilon$
with rapid tails. The support keeps this integer positive. Restore the full
shift sum after freezing. We must bound
\[
 \sum_{d\le Y}\alpha_d\sum_n\Lambda(n)F(n/K)
 \sum_{s\equiv n-K\ (d)}W(s/H),
\]
with fixed smooth compact F inside $(0,1)$. Terms with $(n,d)>1$ cost
$\ll K^\epsilon(Y+H)$ since n is a power of a prime dividing d and a
single progression costs $O(1+H/d)$.

Use character orthogonality on the units modulo d and group by primitive
inducing character $\chi$ modulo $q\mid d$, including conductor 1. Use
$\overline\chi$ on n, $\chi$ on $K+s$. The n sum can be extended to
\[
 P(\chi)=\sum_n\Lambda(n)F(n/K)\overline\chi(n)
\]
at cost $\ll K^\epsilon YH$ in total, since only primes dividing d and
their powers change, the shift weight has absolute mass $O(H)$ and the
number of characters cancels the orthogonality denominator.
What remains is
\[
 \sum_q\sum_{\chi\bmod q}^{*}P(\chi)
 \sum_{q\mid d,\ d\le Y}\frac{\alpha_d}{\varphi(d)}
 \sum_{\substack{v\mid d\\(v,q)=1}}\mu(v)\chi(v)
 \sum_j\chi(j)W((vj-K)/H).                                      \tag{1}
\]
Here v is a fresh integer, unrelated to the truncated Lambda in Stage 43.
The last two sums implement the missing unit conditions by inclusion-exclusion.

## 2. Large primitive conductors

For primitive $\chi$ the j sum equals
\[
 \frac{H\tau(\chi)}{vq}\sum_{\ell\in\mathbb Z}
 \overline\chi(\ell)\phi(\ell H/(vq))e(-K\ell/(vq)),              \tag{2}
\]
by Poisson, with $|\tau(\chi)|=\sqrt q$ and the usual trivial convention
at $q=1$. In particular it vanishes for $vq<H/2$ and is always
$O(\sqrt q)$, also $O(H)$ by absolute summation. As
$\sum_{q\mid d,\ d\le Y}1/\varphi(d)\ll K^\epsilon/q$,
a dyadic conductor block $q\asymp Q$ costs
\[
 \ll K^\epsilon\min(H,\sqrt Q)
       (K/Q+K^{19/20}+Q\sqrt K),                                 \tag{3}
\]
for $Q\ge K^\gamma$ with a small fixed positive $\gamma$.

For completeness the bracket bounds $Q^{-1}\sum_{q\asymp Q}\sum^*|P(\chi)|$
up to $K^\epsilon$. Apply the Vaughan decomposition of
[InverseTransition](InverseTransition.md) last section at $K^{1/10}$
to the n sum. All these primitive characters are nonprincipal.
Pólya–Vinogradov and partial summation give
$O(K^\epsilon Q^{3/2}K^{1/5})$ for Type I after division by Q,
absorbed by $Q\sqrt K$ since $Q\ll\sqrt K$.
For a Type II rectangle of lengths $L,N\gg K^{1/10}$, $LN\asymp K$,
separate F by Mellin inversion. Cauchy and the multiplicative large sieve
for primitive characters give
$K^\epsilon\sqrt{K(L+Q^2)(N+Q^2)}/Q$, as required.
Thus the three terms of (3) save respectively $\gamma/2,\sigma,\sigma$
before arbitrary epsilon losses. The first saving uses $\sqrt Q$, the last
two use H. This leaves small conductors, including any exceptional real
character, without a need for zero-free regions.

## 3. Reciprocal input for small conductors

For $Z\ge K^\lambda$, $\lambda>0$ fixed, $Z\le K$, and
$F_0\asymp K/H$, sums of $e(\pm F_0 Z/n)$ on arbitrary subintervals
of $n\asymp Z$ save a fixed power of K relative to Z. This holds for
ordinary integers or primes weighted with $\log p$, also twisted by a
character modulo $q\le K^\gamma$ for sufficiently small $\gamma$ depending
on $\lambda,\delta,h_0$. The saving can be chosen independently of all
smaller $\gamma$.

Here are details of the extension of [LowProductAnnulus §2](lane1/LowProductAnnulus.md).
In the ordinary sum split into progressions modulo q. In the variable
$n=qj+a$ the phase is a reciprocal with a bounded real shift and length
scale $Z/q\gg K^{\lambda/2}$. The same derivative and differencing bounds
apply verbatim since derivatives use $j+a/q$. Sum the q estimates, whose
length scales add to Z. For primes apply Vaughan at $Z^{1/10}$ to Lambda
and use complete multiplicativity of the twist. In Type I the progression
argument applies to the free variable of length $\gg Z^{4/5}$.
In Type II absorb both twists into the bounded-by-divisor coefficients.
After Cauchy enlarge the squared inner sum to all outer integers, so the
differenced reciprocal sum is untwisted, exactly as in the cited proof.
Higher powers cost $O(Z^{1/2}\log^2 Z)$. We will also use the ordinary
twisted estimate with an extra $\mu^2(n)1_{(n,N)=1}$, $N\le K^{O(1)}$.
Expand square divisors and divisors of N as in DirectVaughan §4 case B
with threshold $K^{\lambda/10}$. The surviving progressions of multiples
have length $\gg K^{7\lambda/10}$, and the character splits off the multiple.

An extra factor $n/\varphi(n)$ is harmless in this last estimate.
Use $\sum_{a\mid n}\mu^2(a)/\varphi(a)$, truncating $a>K^{\lambda/10}$
at cost $\ll Z K^{-\lambda/10+\epsilon}$ by counting multiples.
For smaller a first restrict to multiples of a, then perform the preceding
square and coprimality expansion. In detail the square tail $l>K^{\lambda/10}$
costs $\ll Z K^{-\lambda/10+\epsilon}$ even after the a sum by summing
$1/\varphi(a)$. For $l\le K^{\lambda/10}$ discard combined lcm
$[a,l^2,v]>K^{3\lambda/10}$, $v\mid N$, at cost
$\ll Z K^{-2\lambda/10+\epsilon}$ by the same weights.
The remaining lengths sum to $\ll ZK^\epsilon$ using $[a,l^2,v]\ge l^2$.

## 4. Small primitive conductors, including q=1

Fix $q<K^\gamma$, $\gamma<\delta/10$, and a primitive character.
Insert (2) into (1), write $d=qmv$, localize $v\asymp Z$.
Only $Z\gg H/q\gg K^{4\delta/5}$ and $|\ell|\asymp Zq/H$ occur.
For fixed m and $\ell$ the phase in v has reciprocal parameter
$K|\ell|/(qZ)\asymp K/H$. Factor out $1/(qmZ)$ from $1/\varphi(d)$ and
$H/(Z\sqrt q)$ from (2). The remaining smooth weights on v have bounded
scaled variation up to logarithms. We show the v sum saves a fixed power
relative to Z, uniformly for all sufficiently small $\gamma$.

Write $R=qm$. If $\alpha$ uses $u*v$ in Stage 43 notation, expand the
Lambda variable as $r=p^a\mid Rv$, $r\le V$. Otherwise take $r=1$.
The relevant arithmetic product is
\[
 \mu(v)\chi(v)1_{(v,q)=1}\,\mu(Rv/r)\,(Rv)/\varphi(Rv),
 \qquad Rv/r\le U .
\]
Only squarefree v occurs. For $r=1$ or $p\mid R$, there are
$O(K^\epsilon)$ possibilities for r since $a\le 1+\mathrm{ord}_p R$.
If $r\mid R$, the Möbius product is
$\mu(R/r)\mu^2(v)1_{(v,R/r)=1}$. Thus only p can overlap R when r is
nontrivial. Split according to whether p divides v. For the overlap
correct the factor $(R/\varphi(R))(v/\varphi(v))$ by $1-1/p$.
A divisibility test $p\mid v$ can be written as one minus a coprimality
test. Apply §3 with the resulting coprimality restrictions.
If $r\nmid R$ then $r=p^{1+\mathrm{ord}_p R}$ and $v=pw$,
$(w,p)=1$. The product of the two Möbius factors is now
$-\mu(R/p^{a-1})\mu^2(w)1_{(w,R/p^{a-1})=1}$.
If $p>K^{\delta/5}$ count multiples trivially, otherwise apply §3 in w.
In both cases all cutoffs are interval restrictions at fixed r.

Finally if $p\nmid R$ then $r=p$, $v=pw$,
$(p,Rw)=1$, and the Möbius product is
$-\mu(R)\mu^2(w)1_{(w,R)=1}$. The totient factor splits over $R,p,w$.
On dyadic rectangles $P_1W_1\asymp Z$ at least one length exceeds
$K^{\delta/3}$ for large K. If w is long apply §3 to w with p fixed.
Otherwise apply the twisted prime estimate to p for fixed w, absorbing
$p/(p-1)$ by partial summation and deleting prime divisors of Rw
individually. The variable cutoff $Rw\le U$ does not restrict p.
In either order the remaining length times the estimated length is
$O(Z)$ per rectangle. These arguments give a common saving $\xi>0$
by taking the lower length exponent in §3 to be $\delta/4$.

Restoring the factors, summing over $\ell$ and m, the coefficient of
$P(\chi)$ in (1) for each block is
\[
 \ll K^{-\xi+\epsilon}\sum_{m\le Y}
 \frac{1}{qmZ}\frac{H}{Z\sqrt q}\frac{Zq}{H}Z
 \ll K^{-\xi+2\epsilon}/\sqrt q.
\]
Choose $\gamma$ smaller than $\xi/4$ as well as the preceding thresholds.
Using $|P(\chi)|\ll K\log K$ and at most q characters per q gives
$O(K^{1-\xi+3\gamma/2+3\epsilon})$. Decrease epsilon in terms of all
fixed savings. This proves the mixed estimate and the claimed reduction.

## Scope

This is an estimate for a signed smooth frequency shell. It retains the
entire square of the long bilinear remainder T. For example $h_0=0.02$,
$\sigma=0.01$ allow $U=V=K^{0.235}$. This is a different tradeoff from
Stage 43, not a removal of its mixed term at every cutoff. BlueMixed.lean
checks the bilinear identity on a commutative ring, the large conductor
exponents and the scalar normalization. External and analytic arguments
are paper inputs.

