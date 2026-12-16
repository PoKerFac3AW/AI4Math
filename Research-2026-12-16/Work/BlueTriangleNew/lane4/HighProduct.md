# Full high-product boxes of the real coprime prime residual

Paper theorem, ordinary RH. This is not a consequence of summing losses
over the affine rows. It uses both Poisson coordinates at once, then a
second reciprocal sum over the actual equal prime.

Fix the assumptions, common threshold and profiles of
AllPowerActualDiscrepancy.md, and $\beta>0$ fixed. For smooth dyadic
windows $u(d/D),v(e/E)$ supported in $(1/2,2)$, suppose
\[
 D,E\le 2CMK^\nu,\qquad DE\ge K^{1+\beta}.
\]
There is $c=c(\delta,\nu,\beta)>0$ for which
\[
 \sum_{\substack{d,e\ge2\\ (d,e)=1}} u(d/D)v(e/E)
 \sum_r W(r/K)[T_{de}(r)-K\mathfrak S_{de}(r) F_{de}(r/K)/(de)]
       \ll K^{1-c}.                                                   \tag{1}
\]
The **actual term alone** satisfies this estimate. One can sum all
dyadic boxes meeting the stated inequality, with uniformly smooth
profiles. This does not impose a hard cutoff on the product inside
an intersected box. It is useful on the high-frequency side. In
particular $p q\ll K^{1-\beta}$ here: the primes in this argument
are AUXILIARY primes from the cofactor bridge, not two original primes
above $\sqrt K$.

## 1. Large common divisors

Expand coprimality by $\mu(s)$, $s\mid d,e$; both cofactor sizes are
$\gg K^{\beta+\delta-\nu}$, so the lower cutoff of 2 is immaterial.
Fix $0<\tau<\min(\beta,\delta-\nu)/10$. The sum over $s>K^\tau$
is $O(K^{1-c})$ by the following modification of AllPowerCoprime §§2–3.
Fourier invert $u,v$ in logarithmic coordinates into
$(d/D)^{iw},(e/E)^{iw'}$ with Schwartz coefficients. The portion
$|w|+|w'|>K$ is negligible by absolute polynomial bounds (without
the windows, $d,e\le K/P$ still). In its formula (3), for the first
side put $g=s$ and replace $\zeta(z)$ at $z=\sigma-it$ by
$(s/D)^{iw}\zeta(z-iw)$, and likewise on the other side.

There is a contour subtlety: the pole at $z=1+iw$ no longer has small
test transform if $|w|\asymp M$. Thus truncate already at
$|w|+|w'|\le K^{\delta/2}$ by Schwartz decay, before shifting. Now
the pole is nonstationary as in that proof. The two zeta factors remain
subpower under RH on $\sigma=1/2+\rho$ for fixed small $\rho>0$.
In its (6) the only extra s factor is $s^{i(w+w')}$, increasing the
partial summation budget by $O(1+|w|+|w'|)$, integrable against the
two Schwartz weights. The reciprocal lemma there applies with the
lower size $K^\tau$ instead of $K^\nu$ (increase the fixed upper
power for the phase to $1/\tau+1$), and the same upper size
$CMK^\nu$. Taking $\rho$ and the RH loss small proves the assertion.
This is a signed estimate over s, not a pointwise bound on its terms.

## 2. Small common divisors force the exact same prime

Take $s\le K^\tau$. Write $Y=K/D,\ Z=K/E$. For $p\asymp Y$ on the
first side, Poisson in $d/s$ gives
\[
 \sum_{s\mid d} u(d/D)b(dp/K)e_0(mdp/K)
 =\frac Ds\sum_{j\in\mathbb Z}
     \widehat{U_p}\big((D/s)(j-msp/K)\big),
 \quad U_p(x)=u(x)b(px/Y),
\]
where $e_0(x)=\exp(2\pi i x)$ and the Fourier transform uses the
negative cyclic sign. The functions have bounded smooth seminorms.
Use the identical formula for $q\asymp Z$ on the other side with
integer mode k. Tails outside
\[
 |j-msp/K|\le sK^\tau/D,\qquad |k-msq/K|\le sK^\tau/E
\]
cost arbitrary powers of K by Schwartz bounds, even after all
polynomially many summations and normalized integration. Since
$|m|\asymp M\ge K^\delta$, neither mode is zero. Moreover
\[
 |jq-kp|\ll s K^\tau K/(DE)=o(1).
\]
Consequently $jq=kp$. If distinct primes occur then $p\mid j$, but
$0<|j|/p\ll sM/K=o(1)$. This contradiction removes all unequal
prime terms, with arbitrary power savings. No primality correlation
estimate has been assumed.

## 3. The common prime is also small by reciprocal cancellation

Only comparable $D,E$ can support $p=q$. For fixed p first sum over
$d+e=sl$. Poisson in $d/s$ without oscillation (the phase now depends
only on l) gives
\[
 \sum_{s\mid d}u(d/D)b(dp/K)v((sl-d)/E)b((sl-d)p/K)
    =(D/s)B(p/Y,slp/K)+O_J(K^{-J}),
\]
\[
 B(y,z)=\int u(x)b(xy)v((D/E)(z/y-x))b(z-xy)\,dx .
\]
Here $y$ stays in a compact positive interval and $z$ in a fixed
compact interval. The seminorms are uniform, since $D/E\asymp1$,
$D/s$ is a fixed power or larger, and fixed smooth enlargements of
the support may be inserted. Multiply by $W(slp/K)$ and apply Poisson
in l. Its result including the preceding $D/s$ factor is
\[
 \frac Ds\frac H{sp}
   \sum_{k\in\mathbb Z} e_0(-kK/(sp))
      \Phi_M(p/Y,kH/(sp)),
 \quad
 \Phi_M(y,w)=\int B(y,1+z/M)\widehat\varphi(-z)e_0(-wz)\,dz.
\]
The signs follow by $z=M(slp/K-1)$. All derivatives are uniformly
bounded and the transform is Schwartz in w. Because $\varphi$ is
supported away from zero, $\Phi_M$ outside $1/2\le|w|\le4$ is
$O_J((M+M|w|)^{-J})$ with any fixed derivatives: use convolution
with the scaled Fourier transform of B. Thus one can include a smooth
enlargement of this band and keep only $0<|k|\asymp sY/H$. The number
of modes is $O(sY/H)$ even if this is small. Every resulting p weight
apart from $\log^2p$ has bounded scaled derivatives after extracting
$H/(sY)$, including $\omega(p/P)^2$.

Uniformly for those k on all subintervals of $p\asymp Y$,
\[
 \sum_p \log^2 p\, e_0(-kK/(sp))\ll Y^{1-\kappa}                       \tag{2}
\]
for some fixed $\kappa>0$. Here $Y\gg K^{\delta-\nu}$, and
$D\asymp E\gg K^{(1+\beta)/2}$ implies $Y\ll K^{(1-\beta)/2}$ and
$M\gg K^{(1+\beta)/2-\nu}$. Thus the phase parameter
$|k|K/(sY)\asymp M$ lies between $Y^{3/4}$ and $Y^{C_\delta}$ up to
fixed constants (use $\nu<\delta/4<1/8$).

For clarity (2) uses the same elementary reciprocal proof as
FarCofactor §3 with a different convolution identity. Let
$U=Y^{.1}$, $a=\mu\,1_{\le U}, b_1=\mu-a, c_1=\Lambda\,1_{\le U}$.
With $*$ denoting Dirichlet convolution,
\[
 \Lambda=a*\log+c_1-a*1*c_1+b_1*1*(\Lambda-c_1).
\]
This follows by $\mu*1$ being the convolution unit and
$1*\Lambda=\log$. The $c_1$ term vanishes. The first and third
terms have an unweighted or log-weighted inner variable of size
$\gg Y^{.8}$, so the ordinary reciprocal derivative test there and
partial summation save a power after the harmonic outer sums.
In the last term both factors $b_1$ and $1*(\Lambda-c_1)$ vanish
through U and are bounded by $1$ and $\log n$, respectively.
Apply the Type II argument of AllPowerCoprime §3: after Cauchy on
one variable and expanding the other on its dyadic block of length
L, separations $< L Y^{-.025}$ cost a power by counting, and on
the complement the reciprocal parameter is $\gg Y^{.75-.025}$,
enough for the fixed-order derivative estimates. This proves a power
saving for $\Lambda$; discard prime powers at cost
$O(\sqrt Y\log^2Y)$ and insert one logarithm by partial summation.
Shrinking the saving gives (2).

Consequently the absolute cost after the signed prime sum per s is
\[
 \ll (D/s)(H/(sY))(sY/H) Y^{1-\kappa}=(K/s)Y^{-\kappa}.
\]
Summing over $s\le K^\tau$ proves the claimed actual estimate.

## 4. Local model and scope

Apply the Euler product and reciprocal proof of lane5/AllPowerLocal.md
§§1–3, with two extra log-Fourier inversions as in §1 above. In its (2)
the cofactor shifts $\alpha,\beta'$ in the arithmetic Euler product
become $\alpha-iw,\beta'-iw'$; the continuous $B_{\alpha,\beta'}$
is unchanged. The shifted imaginary parts cost only polynomial factors
and the real parts do not change. The constant phases from D,E have
modulus one. The coefficient norm and longest-variable argument are
unchanged except for the following check covering also $M<K^{.49}$.

Indeed here $M\gg K^{1/2-\nu}\gg K^{.375}$, so the auxiliary variable
j there satisfies $J\ll H K^{.01}\ll K^{.635}$ and $J\gg K^\delta$.
For the longest variable of size $Z_0\ll J$ the reciprocal parameter
is $\asymp M\gg Z_0^{.56}$ and at most a fixed power of $Z_0$, since
$Z_0\gg J^{.33}$. The reciprocal proof for ordinary sums and Möbius
sums in FarCofactor §3 works unchanged with initial lower power .56:
discard Type II separations below the relative threshold $Z_0^{-.025}$,
leaving parameter $\gg Z_0^{.535}\ge Z_0^{.52}$ for large $Z_0$. The
ordinary inner derivative lemma there remains valid with lower power
.52 instead of .7: its low branch $F_1\le Z^{1.5}$ directly gives
$O(\sqrt {F_1}+Z/\sqrt {F_1})$ with $Z\gg Z_0^{.09}$, and its high
branch is unchanged. Thus the local model also saves a power.
This proves (1). The low-product boxes, in particular those carrying
two original large primes, remain outside this argument.

