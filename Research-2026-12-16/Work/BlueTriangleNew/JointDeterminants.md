# Joint determinant estimate

This extends [InverseTransition](InverseTransition.md) under its RH and paper inputs.
Retain its $H=K/M$, $h=\log_K H$, $P=H/(CK^\nu)$, masks, and $S_{A,B}$.
Fix $0<\delta\le h\le1/45-\beta$, $0<\nu<\delta/4$, $\eta>0$ and
\[
 0<r<45\beta/38,\qquad
 c=\min(\delta,\eta,r,\beta-38r/45)/100 .
\]
Then for some $\kappa>0$,
\[
 \sum_{AB\le K^{1+r},\ \max(A,B)\le K^{1-\eta}}
 |S_{A,B}|\ll K^{1-\kappa}.
\]
The same estimate holds with matching local model subtracted. In particular the
maximum restriction can be dropped when $r<\delta-\nu$, by choosing
$\eta=(\delta-\nu-r)/2$ since active $A,B\gg K^{\delta-\nu}$.
At $H=K^{1/83}$ any fixed $r<1/83$ with $r>0$ is possible for full boxes,
by taking $\delta=1/83$, $\beta=1/45-1/83$ and $\nu$ sufficiently small.
This optimizes the two sufficient conditions $r<h$, $45h+38r<1$.

## Imported steps and normalization

Take $A\le B$, write $a=\log_K A,b_0=\log_K B,t=a+b_0$.
Below $t=1-r$ use LowProductAnnulus. In $1-r\le t\le1+r$ use
InverseTransition through the determinant formula with the new c.
The large g proof only needs a positive fixed exponent. Small g satisfies
$g\le K^c$, $R=K/U\gg K^{\delta-c}$, $\lambda=\min(1,(U/M)^2)$,
$\lambda R\le H$, $\lambda\sqrt R\le\sqrt H$. Nonzero determinants satisfy
\[
 1\le |D|\le gAB K^c/K\le K^d,\qquad d=t-1+2c<a.
\]
When there are none, only the previously bounded diagonal remains.
The shell multiplier is $\lambda KR/(g^2 AB)$. All exponents below
are measured relative to $K/g^2$ except the previously treated means
and diagonal, which are compared with $K/g$. Losses $K^\epsilon$ may be
arbitrarily small. The cutoff $B\le K^{1-\eta}$ ensures the Poisson
spacings still grow and excludes cofactor 1. In the small range $a<1/4$
use the prime modulus estimate and summed mean of InverseTransition unchanged.
Indeed $r<1/38$ and $d+2c<\min(a,b_0/20,b_0/2-a)$.

For $a\ge1/4$ retain the D average. Separate the amplitude in x,y by
Fourier expansion on a larger rectangle exactly as before, with smooth
outer masks. For each mode the coefficient $\psi_D(z)$ has bounded smooth
norms uniformly in D, with rapid decay in the two mode indices. No smoothness
in D is needed. Periodization in $n/p$ gives
\[
 c_{D,\ell}=(g/R)\widehat\psi_D((g\ell+K)/R),\qquad
 |\ell|\asymp K/g,\quad |g\ell+K|\le RK^c .
\]
The omitted tails are rapid. The coefficients are independent of both primes,
bounded by $O(g/R)$, and $\sum_\ell\sup_D|c_{D,\ell}|\ll1$ per mode
with summable mode constants. The phase is $e(\ell D\bar q/p)$.
Split at $z_*=(1-h)/2-5c$.

## Part I. Trilinear form when $a\ge z_*$

For fixed $\ell$ group $|D|\asymp X$ separately by sign, using the D
sequence as the third sequence of [Bettin–Chandee, Theorem 1](https://arxiv.org/pdf/1502.00769).
Its norm is at most $O(\sqrt X\sup_D|c_{D,\ell}|)$.
The multiplier is $\pm\ell$, so $|\ell|X/(AB)\ll K^c$.
After dividing by AB, summing over $\ell$ and absorbing logarithms,
each dyadic group costs
\[
 \ll K^{\epsilon+c}\left(
 X^{17/20}(AB)^{-3/20}B^{1/4}+X A^{-1/8}\right).
\]
The first exponent of X is $1/2+7/20$, the second $1/2+3/8+1/8$.
Including $\lambda R$ yields exponents
$h+17d/20+c-3t/20+b_0/4$ and $h+d+c-a/8$, both below $-c$.
In the first one the worst expression apart from $O(c)$ equals
$9h/8-1/40+19r/20$, explaining the coefficient 38.

For comparison [Pascadi, Theorem 3.10](https://arxiv.org/pdf/2611.34917)
contains an additive term $|\ell|X/(AB)$ inside the square root, potentially
of order one at the natural determinant length. Its small multiplier
improvements are not used.

## Part II. Joint variance when $1/4\le a< z_*$

For each residue $u\ne0\bmod p$, define
\[
 F_p(u)=\sum_{D,\ell} c_{D,\ell}e(\ell D\bar u/p),\qquad F_p(0)=0.
\]
As always separate signs of D. The q sum is over prime weights $\gamma_q$
including its smooth mask and Fourier mode. Subtract $(\sum_q\gamma_q)/p$
in each residue. The restored mean, summed over modes and signs, is precisely
the $l(p)=p$ mean of InverseTransition up to rapid Fourier tails. Indeed
$u\mapsto D\bar u$ permutes the nonzero residues, and the periodized function
vanishes at zero. Thus its sum over u is the original n sum with the cutoff.
The earlier Poisson argument for the mean applies before taking absolute values.

Here is the additional saving. Put $X=K^d$ and $L=R/g$. We claim
\[
 \mathcal E=\sum_{p\asymp A}p^{-1}\sum_{u\bmod p}|F_p(u)|^2
 \ll K^\epsilon(AX/L+X^2).
\]
Replace $\bar u$ by a free nonzero residue and enlarge to all residues in
the squared norm. Orthogonality leaves only pairs with
$p\mid\ell D-\ell'D'$. Partition the frequencies by
$|g\ell+K|/R$ into the core at most one and dyadic groups of size parameter
$J\ge1$ above it. Within one group there are $O(XLJ)$ indices, each with
weight $O_N(L^{-1}J^{-N})$. For a fixed index there are at most
$K^\epsilon$ partners of exactly equal product by the divisor bound on
$|\ell D|$, since both factors are nonzero and polynomially bounded.
Each such pair can hit $O(A)$ primes. For every other pair its nonzero
difference is polynomially bounded and has $O(\log K)$ distinct prime
divisors. Thus the group energy is at most
\[
 \ll K^\epsilon L^{-2}J^{-2N}\left(AXLJ+(XLJ)^2\right).
\]
Sum the square roots by the triangle inequality and square back. This proves
the claim. The summable Fourier mode constants absorb any fixed mode losses.
This argument also includes primes dividing $\ell$.

By Cauchy with weights $1/p,p$ and the prime variance large sieve
(BlueInverseSieve.lean), the centered error before the common prefactor is
\[
 \ll K^\epsilon\sqrt{(AXg/R+X^2)(B+A^2)B}.
\]
Indeed $\sum|\gamma_q|^2\ll K^\epsilon B$, and prime p weights cost only
logarithms. Multiplying by $\lambda R/(AB)$ gives four exponents
\[
 (h+c+d-a)/2,\quad (h+c+d+a-b_0)/2,\quad h+d-a,\quad h+d-b_0/2.
\]
Each is below $-c$. In particular the second simplifies to
$(h+3c+2a-1)/2$, independent of the product exponent.
Taking $\epsilon$ sufficiently small gives the saving after summing over
g, boxes and shells as in InverseTransition.

## Consequence for the original shell

Insert the same smooth prime partition on both sides of
[AllPowerActualDiscrepancy](AllPowerActualDiscrepancy.md).
For $r<\min(\delta-\nu,45\beta/38)$ the remaining sum can be confined to
boxes $AB>K^{1+r}$, hence to $de'\ll K^{1-r}$ on both the actual and local
supports. This is a support statement with the original partition retained.
It does not replace that partition by a sharp cofactor cutoff. The larger
products, other frequency regimes and passage to the sharp triangle remain open.

