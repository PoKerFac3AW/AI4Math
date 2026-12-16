# A direct Vaughan reduction on the original centered shell

This argument is independent of the earlier RH cofactor bridge. It uses the
classical reciprocal sum argument in [LowProductAnnulus §2](lane1/LowProductAnnulus.md)
and [Bettin–Chandee, Theorem 1](https://arxiv.org/pdf/1502.00769).
It is a paper proof, with three algebraic checks in BlueVaughan.lean.

## 1. Statement and exact remainder

Let $K$ be large, $H=K/M$, $K^\delta\le H\le K^{h_0}$ with fixed
$\delta>0$, $\theta\ge0$ and
\[
 h_0+33\theta/20<1/40,\qquad Y=K^{1/2+\theta}.
\]
Use $e(x)=\exp(2\pi i x)$, fixed $b\in C_c^\infty(0,1)$ and smooth
$\phi$ supported in $1\le |t|\le2$. Write
\[
 S_f(m)=\sum_n f(n)b(n/K)e(mn/K),\quad
 B(f,l)=\int \phi(m/M)e(-m)S_f(m)S_l(m)\,dm/M .
\]
For any $U,V\ge1$, $UV\le Y$, let $u=\mu 1_{n\le U}$,
$v=\Lambda 1_{n\le V}$, $\mathbf1(n)=1$ and use Dirichlet convolution.
Define
\[
 I=u*\log-u*v*\mathbf1-\mathbf1,\qquad
 T=(\mu-u)*((\Lambda-v)*\mathbf1),\qquad f=\Lambda-\mathbf1.
\]
Then for some fixed $\kappa>0$, uniformly in the cutoffs,
\[
 B(I,I)=O(K^{1-\kappa}),\qquad
 B(f,f)=B(T,2f-T)+O(K^{1-\kappa}).                         \tag{1}
\]
No RH input is needed for (1). Indeed $\mu*\mathbf1$ is the convolution unit
and $\Lambda*\mathbf1=\log$, so $I+T=f-v$ and $v$ vanishes on the support.
The remainder is exactly $2B(T,I)+B(T,T)$, retaining the mixed term.
For $U=V=\sqrt Y$ the first input in this remainder has the explicit form
\[
 S_T(m)=\sum_{x>U,\ y>V}\mu(x)
   \left(\sum_{r\mid y,\ r>V}\Lambda(r)\right)b(xy/K)e(mxy/K).
\]
Both factors lie between $K^{1/4+\theta/2}$ and $K^{3/4-\theta/2}$ on its
support. The second coefficient is at most $\log y$.
The proof also bounds $B(I_1,I_2)$ for different eligible cutoffs.
This eliminates a class of terms in a different expansion from Stage 42.
It does not estimate the whole Stage 42 remainder.

## 2. Poisson on both free variables

By linearity treat the inputs $u*\log$ and $u*v*\mathbf1$ separately.
The constant sequence has negligible transform by Poisson since $M=o(K)$
and $M$ grows by a fixed power. Each other input sums over $d\le Y$
with coefficient $\alpha_d=u(d)$ or $(u*v)(d)$, then over a free multiple
$dn$. In the first case write $\log n=\log(K/d)+\log(dn/K)$, absorbing
the second term into the profile. Allow the resulting two smooth profiles
$b_1,b_2$ and exterior factors $1$ or $\log(K/d)$. All arithmetic
coefficients are $O_\epsilon(K^\epsilon)$.

Work with positive m, using conjugation of the weights for the other sign.
Localize $d\asymp A$, $e'\asymp B_0$ by smooth dyadic masks, $A\le B_0$
up to interchange. Use scales with upper exponent at most $1/2+\theta$
(e.g. intervals $[A/2,2A]$ anchored at Y). Write
$d=g i,e'=g j,(i,j)=1$. Poisson gives peaks
$(K/d)\widehat b_1(kK/d-m)$ and $(K/e')\widehat b_2(lK/e'-m)$
with Fourier transform using negative sign. Insert a smooth cutoff
$\chi(kH/d)$ compactly supported in the positive axis, one on a neighborhood
of the positive support of $\phi$. For a fixed small $c>0$ with
$h_0+33\theta/20+10c<1/40$ keep only
\[
 D=kj-li,\qquad |D|\le A B_0 K^c/(Kg).
\]
The spacing is at least $K/Y$ and the center difference is
$\Delta=KgD/(de')$. By Schwartz tails both operations cost arbitrary
power savings after polynomial summations. The l sum is otherwise unrestricted.
The factor after integration is $KH/(de')$ times
\[
 e(-Kk/d)\chi(z)\int\phi(z+v/M)e(-v)
 \widehat b_1(-v)\widehat b_2(-v-\Delta)\,dv,\qquad z=kH/d .       \tag{2}
\]
Apart from the displayed exponential this has uniform scaled derivatives
in $d/A,e'/B_0,z$ at fixed g,D, by rapid decay in $\Delta$.

## 3. Distinct peaks, arbitrary coefficients

For $D\ne0$ the full k progression is $k\equiv D\bar j\bmod i$.
Separate $d/A,e'/B_0$ by a smooth Fourier series as in JointDeterminants,
including $AB_0/(de')$ in the amplitude. At each mode periodize the
remaining $\psi_D(g^{-1}H x)e(-Kx/g)$ by summing over all integer translates.
This is exact even when $g>H$ and several translates contribute.
At $x=D\bar j/i$ the Fourier terms are
\[
 (g/H)\widehat\psi_D((g\ell+K)/H)e(\ell D\bar j/i).
\]
The sum over $\ell$ of the supremum over D of the absolute coefficient
is $O(1+g/H)$ by Schwartz decay. Here **the large g factor must be kept**.
Up to rapid tails $|g\ell+K|\le HK^c$, so $|\ell|\asymp K/g$.
Group $g\asymp G$, $|D|\asymp X$ by sign. Use Bettin–Chandee with
lengths comparable to $A/G,B_0/G,X$, multiplier $\pm\ell$.
The multiplier correction is $O(K^c)$ since $|\ell|X\ll AB_0K^c/G^2$.
For each g the product of the three norms is bounded by
$K^\epsilon\sqrt{AB_0 X}/G$ times the supremum of the Fourier coefficient.
Summing over g and frequencies, relative to K, gives at most
\[
 K^{c+\epsilon}\frac{H+G}{G}
 \left[X^{17/20}(AB_0/G^2)^{-3/20}(B_0/G)^{1/4}
       +X(A/G)^{-1/8}\right].                                  \tag{3}
\]
All mode seminorms are summable. The factor $1/G$ counts G choices
against $G^{-2}$ from the two shortened lengths.

Use $(H+G)/G\le 2H$. With $a,b_0,w,h$ the base K logarithms of
$A,B_0,G,H$, put $d_*=a+b_0-1-w+c\ge0$, so $X\ll K^{d_*}$.
Up to fixed constants the exponents in (3) apart from $\epsilon$ are at most
\[
 h+17d_*/20+c-3(a+b_0-2w)/20+(b_0-w)/4,\quad
 h+d_*+c-(a-w)/8 .
\]
Both are below $-c$, and $a-w>1/3$, by BlueVaughan.margins.
One can use the lower dyadic endpoints for G and X to make the inequalities
exact. Summing logarithmically many blocks preserves a power saving.

## 4. Coincident peaks, using the Vaughan coefficients

Here $k=ni,l=nj$ by coprimality. Formula (2) now has phase $e(-Kn/g)$
and smooth profile in $nH/g$ only. Localize $g\asymp G$.
Then $G\gg H$, $n\asymp G/H$ and the fully absolute bound is
$K^{1+\epsilon}$ per block since
\[
 \frac{KH}{AB_0}\cdot G\cdot(A/G)(B_0/G)(G/H)=K .
\]
It suffices to save a fixed power in one of these sums. Take
$\rho=\delta/10$. In the coefficient of $d=gi$ expand the possible
$\Lambda$ variable as $r_1=p_1^{a_1}\mid gi$ or set $r_1=1$ for the
single Möbius case. Similarly use $r_2\mid gj$. A nontrivial $r_s$ carries
$\log p_s$ and a cutoff $r_s\le V_s$. The remaining two factors are
$\mu(gi/r_1),\mu(gj/r_2)$ with their respective upper cutoffs.

**Case A.** A prime $p\ge K^\rho$ from a nontrivial $r_s$ divides g.
Discard tuples with $p^2\mid g$ or $p\mid g$ and $p\mid ij$.
Indeed summing over all such integers $p\ge K^\rho$ costs a fraction
$O(\sum_{m\ge K^\rho}m^{-2})$ up to divisor losses, using counts of
multiples from 1 to fixed upper bounds on each variable.
Select the first qualifying side. Write $g=pz$ and fix which sides
have base p. Their $r_s$ equal p exactly. Other $r_s$ divide $zi$ or $zj$
respectively and have at most $K^\epsilon$ choices at fixed $z,i,j$.
For $p\nmid zij$ the two Möbius factors are constant up to a fixed sign,
since each side either removes p or keeps one copy of p.
Selection of the first side is fixed by this pattern and z for all
eligible p. The cutoff constraints give intervals in p, and the smooth
weights have bounded scaled variation up to logs. Excluding primes dividing
$zij$ removes $O(\log K)$ values. On a dyadic p scale Q, the phase is
$e(-Kn/(zp))$ with parameter $Kn/(zQ)\asymp M$. Since $Q\ge K^\rho/2$,
LowProductAnnulus §2 and partial summation for one or two logs give
$O(QK^{-\kappa_1})$ up to divisor losses. Sum over $z\ll G/Q$, $i,j,n$
and Q, giving the desired saving.

**Case B.** Every base prime of an $r_s$ dividing g is below $K^\rho$.
Write $g=x y$ with x the entire part of g on the base primes of $r_1,r_2$.
Except on a power-saving set, $x\le K^{4\rho}$. Indeed otherwise a prime
power $p^a\mid g$ with $p<K^\rho$ exceeds $K^{2\rho}$, and summing the
reciprocals of these prime powers over p costs $O(K^{-\rho})$ by geometric
summation. For fixed $x,i,j$ both $r_s$ divide $xi,xj$ respectively,
with only divisor-many choices. Require that x is supported on the chosen
bases, that the bases occurring in x are small, and $(y,r_1r_2)=1$.
Put $m_1=xi/r_1,m_2=xj/r_2$. The exact Möbius product becomes
\[
 \mu(m_1)\mu(m_2)\mu^2(y)1_{(y,m_1m_2)=1}.
\]
Thus the y sum is over $y\asymp Z=G/x\gg K^{6\rho}$, with weight
$\mu^2(y)1_{(y,N)=1}$ for $N=r_1r_2m_1m_2$ polynomially bounded,
smooth factors and interval cuts. The phase $e(-Kn/(xy))$ has parameter
$\asymp M$. To see cancellation expand both indicators as
$\sum_{l^2\mid y}\mu(l)$ and $\sum_{v\mid (N,y)}\mu(v)$.
The tail $l>K^\rho$ costs $O(K^\epsilon Z K^{-\rho})$ by counting
multiples of $l^2$. For $l\le K^\rho$ and $[l^2,v]>K^{3\rho}$ the cost
is $O(K^\epsilon Z K^{-2\rho})$ by the divisor bound on N.
Otherwise put $y=[l^2,v]t$. The length scale is $\gg K^{3\rho}$,
with unchanged reciprocal parameter. The ordinary interval estimate
of LowProductAnnulus §2 and partial summation save a fixed power.
The lengths sum to $O(K^\epsilon Z)$ since $[l^2,v]\ge l^2$.
Finally $\sum_{x\le K^{4\rho}}G/x\ll G\log K$.
This proves the diagonal saving and (1).

## 5. Relation to the cofactor approach

On a small-cofactor box $d,e'$ the Poisson determinant parametrization
uses inverse residues. Fourier inversion in that determinant alone can
return the original congruence, which gives no automatic reduction of
the product range. Here the replacement is made before introducing
auxiliary primes. The bounded moduli in §3 come from the free multiples
in Vaughan's identity. The remaining T variable is a product of two
long variables with coefficients, so the free Poisson step does not
yet apply to it. No bound for $B(T,2f-T)$ is asserted.


## 6. All fixed-power shells at shorter cutoff

A second consequence needs no trilinear estimate. Fix $0<\delta<1/2$
and $0<\tau<1/2$. Take $K^\delta\le H\le K^{1-\delta}$ and
$UV\le Y=K^{1/2-\tau}$. Then (1) still holds with a saving depending
on $\delta,\tau$. Indeed choose $0<c<\min(\delta,\tau)/10$ in §2.
The determinant cutoff is at most $K^{-2\tau+c}$, so §3 is empty.
Section 4 uses only $G\gg H$, $H\ge K^\delta$, $M\ge K^\delta$ and
polynomial upper bounds, which still hold. When the cutoff is smaller
than H by a fixed power, even the coincident peaks are absent.
In particular, for arbitrarily small fixed $\epsilon>0$ below $1/4$,
the remaining T input can be put on $x,y>K^{1/4-\epsilon}$ in the
whole power-separated frequency range by taking $\tau=2\epsilon$.
