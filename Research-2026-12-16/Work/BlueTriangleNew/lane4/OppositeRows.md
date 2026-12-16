# Opposite-slope affine rows: the fold and the genuine short prime intervals

Paper theorem under ordinary RH, with the notation and smooth full-scale
signed shell of PositiveRows.md. Now take the opposite sign
\[
 b_0d+a e=n,\qquad a,b_0\ge1,\quad(a,b_0)=1,\quad 1\le n\ll K^3.
\]
All dyadic scales, profiles and coprimality conventions are unchanged.
Put $Y=K/D,\ Z=K/E$, and $Q(Y)=\min(1,(1+Y/M)/\sqrt Y)$.
For the same actual-minus-model sum on this row the bound is
\[
 \ll_\epsilon K^{1+\epsilon}
  \left(\frac{M^{2/3}}{\sqrt{DE}}+
              \frac R{\sqrt{DE}} Q(Y)Q(Z)\right).                    \tag{1}
\]
Thus for $D=E=M$, $K^{1/3+\eta}\le M\le K^{1-\delta}$, fixed
$\eta,\delta>0$, every such row has a power saving, including
$d+e=n$ with $n\asymp M$. The second term is essential to this proof.
No conclusion on the sum over every n follows.

## 1. Nonzero modes

Use (2) and (3) of PositiveRows with $j(z)=e'_0/E-B_0 z$ and the new
residue condition (now the step vector is $(a,-b_0)$). In contrast
to a positive-slope row, all $|k|\ll sM/R$ must be retained, including
zero. Tail bounds and reduction to (4) there are unchanged. Write
$c=A_0/f(z_*),\,d'=B_0/j(z_*),\,\mathcal D=xc^2+y(d')^2$ and
$\lambda=2\pi k R/(sM)$. On the enlarged stationary support,
$\mathcal D\asymp1$, $xc-yd'=\lambda$, and the new phase satisfies
\[
 \Psi_{xy}=\frac1{x+y}-\frac{cd'}{\mathcal D}
   =\frac{(c-d')\lambda}{(x+y)\mathcal D}.                           \tag{2}
\]
All fixed derivatives of the fraction multiplying $\lambda$ are bounded.

For $k\ne0$ the scaled operator norm is
$O(\min(1,(M|\lambda|)^{-1/3}))$. To check this near the fold
$w=c-d'=0$, both $c,d'$ are bounded below because the larger
normalized slope equals one. There
$w_z=-c^2-(d')^2$,
$z_{*,x}=c/\mathcal D,\ z_{*,y}=-d'/\mathcal D$.
Consequently $w$ has both coordinate derivatives bounded away from
zero and monotone restrictions to each coordinate on small rectangles.
If $M|\lambda|\gg1$, put $u_0=(M|\lambda|)^{-1/3}$; the portion
$|w|\lesssim u_0$ costs $O(u_0)$ by the row and column integral bound.
Cut the rest smoothly according to $w\asymp\pm u$ with $u$ dyadic
from $u_0$ to a constant. The kernel of the product with the adjoint
is
\[
 O\big(u(1+M|\lambda|u^2|x-x'|)^{-2}\big).
\]
Indeed the overlap in y has length $O(u)$ and the y derivatives of
order j of the amplitude are $O_j(u^{-j})$. Between x and $x'$ the
value of w stays comparable and of the same sign by monotonicity.
Thus the y derivative of the phase difference before multiplication
by M has modulus $\gg|\lambda|u|x-x'|$, higher y derivatives
$O(|\lambda||x-x'|)$. Rescale y by u and integrate by parts twice.
This gives operator norm $O((M|\lambda|u)^{-1/2})$ and summing
geometrically gives the assertion. Away from the fold use fixed
rectangles, the same proof with $u=1$; if $M|\lambda|\lesssim1$ use
the trivial norm throughout.

After restoring the original variables the common coefficient
$M^{-2}$ in (2)–(4) of PositiveRows cancels the height operator scaling
M and the input norm product $O(M\log^4 K)$ up to the logarithms.
Thus before the scale $K^{2\sigma}/(DE)^\sigma$ and logarithms, nonzero
modes together for each s cost at most
\[
 \frac Rs \sum_{1\le |k|\ll sM/R}
   \left(\frac{M|k|R}{sM}\right)^{-1/3}
 \ll M^{2/3}.
\]
The local model bound from PositiveRows is absorbed.

## 2. The zero mode evaluates near the actual prime centres

At $k=0$ the stationary coordinates are exactly
$d=nx/(b_0(x+y)),\,e=ny/(a(x+y))$ as real points. Undo all separable
phases in (2) of PositiveRows before doing the height integrals.
Specifically, from AllPowerCoprime (5) the joint phase before the row
saddle is
\[
 (t+t')\log(t+t')-t\log t-t'\log t'
   +t\log(d/K)+t'\log(e/K).
\]
At the saddle it is exactly
$t\log(n/(b_0K))+t'\log(n/(a K))$.
This degeneracy is real; the nonzero-mode argument cannot be used.
If the saddle intersects even the enlarged support, $b_0K/n\asymp Y$
and $a K/n\asymp Z$. Otherwise the corresponding localized term is
negligible as in PositiveRows §2.

Use smooth compact height cutoffs instead of the indicator of I,
equal to one on the whole stationary range, with the transition in
the nonstationary margins of the original Mellin inversion. Thus the
remaining smooth compact amplitude in $x,y$ has uniformly bounded
seminorms, including through any saddle exits. Divide the two height
integrals by $M^2$ as provided by the kernel. A coordinate with
centre $U=b_0 K/n\asymp Y$ now contributes at most
$O_\epsilon(K^\epsilon Q(Y))$; the other coordinate is identical
with $Z$. To see this, the input $A(\sigma-it)$ is uniformly
$O_\rho(\log^2 K)$ under RH. Alternatively expand this finite prime
polynomial and integrate against the smooth test in x with phase
$Mx\log(p/U)$. Integration by parts gives the absolute cost
\[
 \sum_{P<p\le 2K}(\log p)p^{-\sigma}
     (1+M|\log(p/U)|)^{-J}
 \ll_J (\log K)Y^{-1/2}(1+Y/M)+O(K^{-10}),
\]
for J sufficiently large depending on $\delta$. Indeed on $[U/2,2U]$
count even all integers in intervals of length $Y/M$; outside this
range use arbitrary decay in M. Choose the better estimate independently
for each coordinate; if expanding both, mixed derivative bounds give
the product of the two decays. Restoring $R/s$ and summing the divisors
proves the second term of (1). This argument uses real prime masses,
not a density prediction or an average in the centre.

