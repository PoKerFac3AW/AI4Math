# Crossing the auxiliary prime product K on high shells

Paper argument under ordinary RH. Dependencies are specified below. The two Lean
files check finite sieve and exponent steps only.

## Statement

Use the masks and notation of [LowProductAnnulus](lane1/LowProductAnnulus.md) §1.
Write $e(x)=\exp(2\pi i x)$, $\widehat f(y)=\int f(x)e(-xy)\,dx$. Fix
$\delta,\beta>0$, $K^\delta\le H=K/M\le K^{1/45-\beta}$,
$P=H/(CK^\nu)$, $C\ge64$, $0<\nu<\delta/4$. Set
\[
 0<r\le4\beta/5,\qquad \eta>0,\qquad c=\min(r,\eta,\delta)/100.
\]
Let $S_{A,B}$ denote the sum over coprime $d,e'\ge2$ and ordered primes $p,q$ of
\[
 (\log p)(\log q)\,\Omega_A(p)\Omega_B(q)
 b(dp/K)b(e'q/K)W((dp+e'q-K)/H),
 \qquad \Omega_A(p)=\omega(p/P)w_A(p/A).
\]
Here $b\in C_c^\infty(0,1)$, $\omega$ is the previous smooth high pass and
$w_A,w_B$ are uniformly smooth on scale one, supported in $[1/2,2]$.
Take either a fixed Schwartz $W$ of integral zero (including the odd annulus)
or equivalently for the shell application $\widehat W=\varphi$ smooth supported
in $1\le |t|\le2$. Then for some fixed $\kappa>0$
\[
 \sum_{A B\le K^{1+r},\ \max(A,B)\le K^{1-\eta}}\left|S_{A,B}\right|\ll K^{1-\kappa}
\]
over dyadic boxes. In particular for $r=\min(\delta/4,4\beta/5)$ and
$\eta=\delta/4$ the second restriction follows automatically from the first
since every active scale exceeds $K^{\delta/2}$. The same holds after subtracting the matching local model
of [LowProductMatched](lane1/LowProductMatched.md), by its proof using
[AllPowerLocal](lane5/AllPowerLocal.md), which uses only $1\le K/A,K/B\le K$
here. All parameters are fixed before $K$ tends to infinity. No average over K.

## Frequency and common divisor

By symmetry take $A\le B$. Active scales satisfy $A\ge K^{\delta/2}$ and
$B\le K^{1-\eta}$, so the two cofactor exclusions at 1 are automatic.
Write $a=\log_K A,\ b_0=\log_K B,\ t=a+b_0,\ h=\log_K H$.
There are $O(\log^2 K)$ boxes. Products below $K^{1-r}$ are already covered
by LowProductAnnulus, so take $1-r\le t\le1+r$.

Fourier inversion gives weight $M^{-1}\widehat W(m/M)e(-m)$.
The part $|m|\le 2K^\delta$ costs $O(K^2\log^2 K(K^\delta/M)^2)$
using the zero integral, and $|m|>MK^c$ is negligible to every power.
Use smooth dyadic pieces of height $U$ between these limits up to constants.
For $m>0$ the weight on each is
\[
 \lambda_U U^{-1}\phi(m/U)e(-m),\quad
 \lambda_U=\min(1,(U/M)^2),\quad R=K/U .
\]
The profiles have uniformly bounded smooth seminorms by Taylor at zero and
Schwartz decay. Negative frequencies follow by conjugating all weights.
In particular $\lambda_U R\le H,\ \lambda_U\sqrt R\le\sqrt H$.

Expand $d=gj,e'=gj'$ with weight $\mu(g)$. For $g>K^c$ apply
LowProductAnnulus §5 with its cutoff exponent set to $c$ (take its lower
frequency exponent $\delta/2$). This uses RH and the signed reciprocal
multiplier of [AllPowerCoprime](lane4/AllPowerCoprime.md) §§2–3. That part
requires no product gap. In particular the prime blocks are smooth and
$G^{\delta/3}\le U\le G^{2/c}$ on the large divisor blocks up to harmless
constant adjustments. The resulting saving can be much smaller than $c$.

## Determinants for small g

Let $g\le K^c$, $Z_p=K/(gp)$, so both $Z_p,Z_q$ grow by a fixed power.
Poisson in $j$ gives $Z_p\sum_n\widehat b(nZ_p-m)$ and likewise for $q$.
Keep a smooth cutoff $\chi(nZ_p/U)$ equal to one on a fixed neighborhood
of the support of $\phi$, compactly supported in the positive axis.
Write $v=m-nZ_p$, $D=nq-n'p$, $\Delta=KD/(gpq)$.
The pair of transforms is $\widehat b(-v)\widehat b(-v-\Delta)$.
Discard $|D|>gABK^c/K$. The error here and from inserting $\chi$ is
$O_N(K^{-N})$ for every N by Schwartz decay, spacing of both peak families
and $U\gg K^\delta$. Indeed outside the determinant cutoff at least one
argument has size $\gg K^c$, and the remaining inverse powers sum uniformly
for each m. Write $d_*=t-1+2c$. There are at most $2K^{d_*}$ nonzero D,
all smaller in absolute value than $p,q$. On the cutoff
$n\asymp gA/R$, $1\le n<p$ since $g/R\ll K^{2c-\delta}$.
For $D=0$ we get $p=q,n=n'$. LowProductAnnulus §§2,4 give
$O((K/g)K^{-\kappa_0})$ for this part, omitting $\lambda_U\le1$.
Indeed the prime reciprocal phase has parameter $nK/(gA)\asymp U$,
between fixed positive powers of A, and overlapping scales satisfy $A\asymp B$.

For nonzero D, $p\ne q$ and there is exactly one possible n in $[1,p-1]$,
namely $D\bar q\bmod p$, subject to the smooth cutoff. Conversely for each
such n the condition is $q\equiv D\bar n\bmod p$ and $n'=(nq-D)/p$.
Poisson originally permits every integer $n'$. The common prefactor is
\[
 \lambda_U K R/(g^2 AB).
\]
What remains is the prime log weights, the phase $e(-Kn/(gp))$ and
\[
 V_D(x,y,z)=\frac{\Omega_A(Ax)\Omega_B(By)}{xy}\chi(z)
 \int_{\mathbb R}\phi(z+v/U)e(-v)\widehat b(-v)
 \widehat b(-v-KD/(gABxy))\,dv ,
\quad (x,y,z)=(p/A,q/B,Rn/(gp)).
\]
Every fixed derivative is $O_{j,N}((1+|KD/(gAB)|)^{-N})$ for any N,
by convolution of Schwartz majorants. For estimates at fixed D use a
Fourier series in x,y on a larger rectangle with separate smooth outer
cutoffs. The coefficients $\psi(z)$ decay faster than any power of the two
mode indices in every fixed smooth norm. Costs from partial summation in
x,y are therefore summable. Keep the original amplitude when summing means.

## Near balance, $a\ge22/45$

Periodize $\psi(Rx/g)e(-Kx/g)$ from $0<x<1$. Its support is strictly
interior. The Fourier coefficients are exactly
$(g/R)\widehat\psi((g\ell+K)/R)$, with bounded absolute sum. Outside
$|g\ell+K|\le RK^c$ the tail saves every power. Hence $|\ell|\asymp K/g$,
and $|\ell D|\ll AB K^c$. This step avoids rounding $K/g$.
Evaluating at the residue $n/p$ produces $e(\ell D\bar q/p)$.

Apply [Bettin–Chandee, Theorem 1](https://arxiv.org/pdf/1502.00769)
with third variable supported at 1 and integer parameter $\ell D$.
The prime sequences have product of Euclidean norms $\ll (AB)^{1/2}K^\epsilon$.
Splitting the fixed supports into a bounded number of dyadic intervals,
the bound divided by AB is
\[
 \ll K^{\epsilon+c}\left((AB)^{-3/20}B^{1/4}+A^{-1/8}\right).
\]
Here and below $\epsilon$ can be arbitrarily small. Including all nonzero D
and the prefactor, relative to $K/g^2$, the exponents apart from $\epsilon$
are $h+d_*+c-3t/20+b_0/4$ and $h+d_*+c-a/8$. Both are below $-c$.

## Unequal scales, $a<22/45$

Use the residue condition on q before periodization. For each p and n
subtract the unrestricted q sum divided by $l(p)$, using $l(p)=p$ for
$a\ge1/4$ and $l(p)=p-1$ otherwise. The following mean argument applies
to both choices, including q equal to p in the unrestricted sum.

**Summing the means first.** Restore all nonzero integer D in the mean,
with rapid error by the derivative bound above. This extension is only
of the smooth mean expression. At fixed $p,q,n,v$ write $s=K/(gpq)$.
Poisson gives
\[
 \sum_{D\in\mathbb Z}\widehat b(-v-sD)
 =s^{-1}\sum_{j\in\mathbb Z} b(j/s)e(vj/s).
\]
For $gpq\ge K$ this is zero by the support of b. Thus when $gAB/K>4$
the sum over nonzero D is exactly the negative of the D zero expression.
When $gAB/K\le4$ the original nonzero D sum has bounded scaled derivatives
by the same Schwartz estimate. In either case the summed amplitude has
uniformly bounded derivatives in x,y,z. At fixed q and n apply the prime
reciprocal estimate of LowProductAnnulus §2 in p with partial summation,
including $A/l(p)$ and removing one log by partial summation.
The mean before the prefactor costs
$\ll K^{\epsilon-\kappa_0} B(gA/R)$, since there are $O(gA/R)$ possible n
and the factor $1/l(p)$ absorbs the p length. This gives
$\ll (K/g)K^{\epsilon-\kappa_0}$ after the prefactor. In particular r need
not depend on the small saving in the reciprocal estimate.

**Middle range, $1/4\le a<22/45$.** For fixed D the residues $D\bar n$
are distinct within each p. Use the separated amplitude and denote the
q coefficients by $\gamma_q$ and the p,n weights, including the phase,
by $w_{pn}$. The prime variance large sieve and Cauchy give error
\[
 \ll \left(\sum_{p,n}|w_{pn}|^2/p\right)^{1/2}
 \left((B+A^2)\sum_q|\gamma_q|^2\right)^{1/2}
 \ll K^\epsilon ((gA/R)(B+A^2)B)^{1/2}.
\]
See BlueInverseSieve.lean for real inputs, applied to real and imaginary
parts, with empty rows at unused primes, and the
[large sieve library](https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/main/AnalyticNumberTheory/SieveMethods/LargeSieve.lean).
After dividing by AB the bound is
$K^\epsilon\sqrt{g/R}(A^{-1/2}+\sqrt{A/B})$.
Including the determinant count and prefactor relative to $K/g^2$ gives
$d_*+(h+c-a)/2$ and $d_*+(h+c+a-b_0)/2$, each below $-c$.

**Small range, $a<1/4$.** For each fixed $X\asymp B$ use
\[
 \sum_{p\asymp A}\max_{u\ne0\bmod p}
 |\theta(X;p,u)-\theta(X)/(p-1)|
 \ll K^\epsilon(B/A+B^{19/20}+A\sqrt B).
\]
The p sum is over primes. Compare the explicit prime modulus theorem in
[DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/BombieriVinogradov.lean).
A derivation is given below. Partial summation of the separated smooth q
weight integrates this inequality at common X after summing over p.
No maximum over X inside the p sum is needed. There are $O(gA/R)$ n per p.
Thus the error divided by AB is at most
$K^\epsilon(g/R)(1/A+B^{-1/20}+A/\sqrt B)$.
The three final exponents relative to $K/g^2$ are $d_*+c$ minus respectively
$a,b_0/20,b_0/2-a$, each below $-c$.

All exponent inequalities above are in BlueTransitionExponents.lean.
Choose $\epsilon$ sufficiently small, sum $1/g$ or $1/g^2$ as appropriate
and absorb the logarithmically many shells and boxes by reducing the saving.
This proves the stated estimate subject to the cited analytic inputs.

## Proof of the prime modulus estimate used above

Here $A\ll B^{0.35}$ since $t\ge1-r$. Replacing primes by von Mangoldt
costs $O(K^\epsilon A\sqrt B)$ for prime powers. Orthogonality costs
$O(K^\epsilon)$ for the principal correction at powers of p, leaving
$O(1/A)$ times the sum of absolute character sums over all nonprincipal
characters at these primes. They are primitive. Put $Y=B^{1/10}$,
$u=\mu 1_{[1,Y]},v=\Lambda 1_{[1,Y]}$. With Dirichlet convolution use
\[
 \Lambda=u*\log+v-u*v*1+(\mu-u)*((\Lambda-v)*1).
\]
The first three terms cost $\ll K^\epsilon A(Y^2\sqrt A+Y)$ by
Pólya–Vinogradov and partial summation, within the claimed bound.
For the last term use dyadic lengths L,T with $L,T\gg Y$, $LT\ll B$,
coefficients $O(K^\epsilon)$. Separate $mn\le X$ at logarithmic cost.
Explicitly use a smooth function of $\log(mn/(\lfloor X\rfloor+1/2))$
equal to the negative half-line indicator outside a transition of radius
$1/(20B)$ near zero (reduce this constant for larger fixed support),
cut off below $-3\log B$. Its transform has integral norm $O(\log B)$
by the bounds $O(\min(\log B,1/|\xi|,B/|\xi|^2))$.
The twists thus have modulus one. Cauchy and the classical multiplicative
large sieve for primitive characters give per rectangle
\[
 \ll K^\epsilon A^{-1}\sqrt{LT(L+A^2)(T+A^2)}
 \ll K^\epsilon(B/A+B^{19/20}+A\sqrt B)
\]
since $\max(L,T)\ll B^{9/10}$. This proves the required version independently
of any local compilation of the external repository.

