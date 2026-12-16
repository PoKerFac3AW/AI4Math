# Positive-slope affine rows of the actual coprime discrepancy

Paper theorem under ordinary RH. This estimates a subset of the **real**
prime-pair residual itself at the full smooth displacement scale. It does
not estimate its unrestricted sum, sharp radial cuts, or the Lean goal.

Use AllPowerActualDiscrepancy.md with $H=K/M$, $D_*=K/P$, $K^\delta\le M
\le K^{1-\delta}$. The radial test is $W(r/K)$ there, including an odd
shell if desired, with no additional small-strip assumption. Take smooth
dyadic profiles $u(d/D),v(e/E)$ compact inside $(1/2,2)$, $D,E\ge1$ and
$D,E\le2D_*$. Take any coprime positive integers $a,b_0\le K^2$ and
nonzero integer $n$ and impose
\[
  b_0 d-a e=n,\quad d,e\ge2,\quad (d,e)=1,\qquad
  R=\min(D/a,E/b_0).
\]
Then the signed sum of actual minus local terms over this row satisfies
\[
 \left|\sum_{d,e\ {\rm on\ row}}u(d/D)v(e/E)\sum_r W(r/K)
 [T_{de}(r)-K\mathfrak S_{de}(r)F_{de}(r/K)/(de)]\right|
 \ll_\epsilon K^{1+\epsilon}
 \frac{\sqrt M}{\sqrt{DE}}.                              \tag{1}
\]
The estimate is uniform in the coefficients, determinant and scales.
The implied constant uses fixed profile seminorms. The ordinary RH
hypothesis enters only through the prime polynomial on the two sides.

For example, $a=b_0=1$, $D=E$ between $M^{1/2+2\eta}$ and $M$, $\eta>0$
fixed, allows **any** selection of at most $D/M^{1/2+\eta}$ nonzero
differences, or any bounded weights on them, at total cost
$O(K^{1-c})$, $c=c(\eta,\delta)>0$. At $D=M$ this pays for differences
up to $M^{1/2-\eta}$, including true displacements of size $H$. The
absolute main mass scale per row would be $KH/D$ here, larger than
$K\sqrt M/D$ when $H\gg\sqrt M$. Dyadic rows do not include the bulk of
all differences. No claim of pair independence is used.

## 1. Reduction to a two-height integral

Use $e_0(y)=\exp(2\pi i y)$. The actual part equals the integral of
$T_d(m)T_e(m)$ against $\varphi(m/M)e_0(-m)/M$ in AllPowerCoprime.md.
Restrict to $m>0$ by conjugating the negative shell and its profiles.
For $s=\sigma-it$, $\sigma=1/2+\rho$ with arbitrarily small fixed
$\rho>0$, use the actual smooth prime polynomial $A(s)$ and test
$B_m(t)$ of AllPowerCoprime §2. Direct Mellin inversion gives
\[
 T_d(m)=\frac1{2\pi}\int_{t\in I}(K/d)^s A(s) B_m(t)\,dt+O_J(K^{-J}),
 \qquad I=[cM,C'M].
\]
There is **no zeta factor** because the cofactor is fixed. The upper
cutoff on primes is exact, the Mellin tail negligible by nonstationary
phase with polynomial trivial bounds, and $|A(s)|\ll_\rho\log^2 K$ by
the smooth RH formula in that section. The same holds for $e,t'$.
By AllPowerCoprime (5), after extracting phases and factors of modulus
one separately in $t,t'$, and extracting $K^{2\sigma}(DE)^{-\sigma}$,
the bilinear kernel acting on the two height inputs is
\[
 M^{-3/2}F(t/M,t'/M)
 \exp(i[r_0\log(r_0/(2\pi))-r_0])
 \sum_{\rm row} U(d/D)V(e/E)\exp(i[t\log(d/D)+t'\log(e/E)]),          \tag{2}
\]
where $r_0=t+t'$, $U(x)=u(x)x^{-\sigma}$ and likewise for $V$.
These profiles can also enforce $d,e\ge2$ smoothly, by a smooth factor
zero through 1 and one from 2 in the unscaled argument: only bounded
scales see its transition. All the scaled amplitudes have uniformly
bounded seminorms. We can insert smooth extra height cutoffs one on
$I/M$ in a slightly larger compact positive interval. Each input has
$L^2(dt)$ norm $O(\sqrt M\log^2 K)$.

## 2. Poisson along the row and the sign of the new curvature

Parametrize the integer row by $(d,e)=(d_0+a l,e_0'+b_0 l)$, choosing an
origin in the dyadic support if it contains any integer point. Expand
coprimality by $\sum_{s\mid d,e}\mu(s)$. Necessarily $s\mid n$, and
there is a unique residue $l=l_s\bmod s$ making both coordinates zero
modulo $s$: take an integral linear combination of $a,b_0$ equal to one
and use $b_0d_0-ae_0'=n\equiv0\bmod s$. There are $O_\epsilon(K^\epsilon)$
such divisors since a nonempty row has $0<|n|\ll K^3$.

Put $z=l/R$, $x=t/M$, $y=t'/M$ and
\[
  f(z)=d_0/D+A_0 z,\quad j(z)=e_0'/E+B_0 z,\qquad
  A_0=aR/D,\quad B_0=b_0 R/E.
\]
Both slopes are positive, at most one in magnitude, with maximum one.
On profile support $z$ is bounded and $f,j$ stay in a fixed positive
compact interval. Poisson in $l$ for this residue class gives the sum
over $k\in\mathbb Z$ of
\[
 \frac Rs e_0(k l_s/s)\int U(f(z))V(j(z))
 \exp(i M\Phi(x,y,z))\,dz,\quad
 \Phi=x\log f(z)+y\log j(z)-\frac{2\pi kR}{sM}z .                   \tag{3}
\]
Only $k>0$ with $k\asymp sM/R$ can have a stationary point. Outside a
sufficiently enlarged such band integrations by parts bound the integral
by $O_J((M+|k|R/s)^{-J})$. Even summing all this after the factor $R/s$
and applying the trivial integral bound in (2) is negligible by taking
$J$ large depending on $\delta$.

For the retained band $\lambda=2\pi kR/(sM)$ varies in a fixed compact
positive interval. The phase in (3) has curvature
$-\mathcal D= -x(A_0/f)^2-y(B_0/j)^2\asymp-1$
on a fixed small enlargement of the support. Hence for each retained
mode the integral, locally near stationarity, is
\[
  M^{-1/2}\exp(iM\Phi(x,y,z_*))\,G(x,y),\qquad \Phi_z(x,y,z_*)=0,     \tag{4}
\]
with $G$ having uniformly bounded derivatives of each fixed order.
This is the exact uniform smooth-amplitude version: use a finite smooth
partition in $(x,y,z)$ and the compact parameters, the implicit function
theorem and the signed square-root coordinate for
$\Phi(z_*)-\Phi(z)$. After removing the phase every parameter derivative
hits only the new smooth amplitude; the quadratic integral costs
$O(M^{-1/2})$ also for those derivatives. The complementary nonstationary
pieces cost arbitrary inverse powers. This also handles saddles outside
the original support and permits either normalized slope to approach zero.

The phase in (2) after scaling, modulo separable terms, now becomes
$M\Psi(x,y)$ with
\[
  \Psi=(x+y)\log(x+y)+\Phi(x,y,z_*),\qquad
  \Psi_{xy}=\frac{1}{x+y}+\frac{(A_0/f)(B_0/j)}{\mathcal D}
       \gg 1 .                                                       \tag{5}
\]
Indeed $z_{*,y}=(B_0/j)/\mathcal D$. Both curvatures **add**, rather
than cancel. This does not apply without change to opposite slopes.

## 3. Cost per mode and per row

On each sufficiently small fixed rectangle of the height support,
a smooth kernel $G_1(x,y)\exp(i M\Psi(x,y))$ has $L^2$ operator norm
$O(M^{-1/2})$ in scaled variables. For clarity the kernel of the
product with its adjoint is bounded by $C(1+M|x-x'|)^{-2}$:
the derivative in $y$ of the phase difference before multiplication by
$M$ has size $\gg|x-x'|$ by (5), its higher derivatives are
$O(|x-x'|)$, and two integrations by parts suffice. Apply the row and
column integral bound and take a square root. In original $dt,dt'$
coordinates the norm is $O(\sqrt M)$.

Thus (2) per retained mode has operator norm
$O((R/s)M^{-3/2}M^{-1/2}\sqrt M)=O((R/s)M^{-3/2})$.
Multiplying by the two input norms, and summing $O(1+sM/R)$ modes,
costs $O((\sqrt M+R/(s\sqrt M))\log^4 K)$ before restoring the
$K^{2\sigma}/(DE)^\sigma$ scale. Sum over $s\mid n$, choosing $\rho$
and the divisor-loss exponent sufficiently small. This proves (1)
for the actual part. In fact, since only positive modes contribute and
their count is $O(sM/R)$ including when the band is empty, one may
omit $R/\sqrt M$ in that part.

Finally the primitive local formula, as proved in SignedCentralStrip.md
§3 in lane1, gives interval sums of $\mathfrak S_{de}(r)-1$ of size
$O_\epsilon(K^\epsilon)$ on the compact positive support at scale $K$.
The same divisor expansion applies on any such interval. The product
$F_{de}(r/K)W(r/K)$ has bounded supremum and total variation there
by the uniform smooth envelopes and the Schwartz profile in $(r-K)/H$.
Its integral in $r$ is negligible by the frequency gap and smooth
envelope (integrate by parts in $r/K$). Hence the local part per row
costs $O_\epsilon(K^{1+\epsilon}(1+R)/(DE))$, since at most $O(1+R)$
points occur. This is absorbed in (1) as $R\le\min(D,E)\le\sqrt{DE}$.
This argument estimates the **two** signed sums separately. It does
not identify each prime pair with its prediction.

