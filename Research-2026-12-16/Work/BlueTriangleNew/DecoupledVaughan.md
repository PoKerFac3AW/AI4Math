# Two decouplings of the Vaughan remainder

## 1. A second Vaughan identity inside T

Use Dirichlet convolution $*$, the constant sequence $\mathbf1$, and the
unit $\varepsilon$. Set $u_R=\mu 1_{n\le R}$, $m_R=\mu-u_R$,
$L_V=\Lambda 1_{n>V}$. For the precise T of Stage 43
\[
 T=m_U*L_V*\mathbf1,\qquad
 S_T(m)=\sum_{x>U,r>V,j\ge1}\mu(x)\Lambda(r)b(xrj/K)e(mxrj/K).
\]
This is the substitution $y=rj$ in the question. At fixed x,r the j
variable is free. The length $K/(xr)$ can be close to one.

For any R,S, expand the product and use $\mu*\mathbf1=\varepsilon$:
\[
 \mu=u_R+u_S+(m_R*m_S-u_R*u_S)*\mathbf1.
\]
Set $G_U=m_U*m_U-u_U*u_U$. It follows **exactly** that
\[
 T=u_U*L_V*\mathbf1+G_U*L_V*\mathbf1*\mathbf1.                  \tag{1}
\]
The first term must be kept. In particular the two terms may cancel on
inputs below the original cutoff. The second term at n is
\[
 \sum_{abrjk=n,\ r>V}\mu(a)\mu(b)\Lambda(r)\,
 \left[1_{a>U,b>U}-1_{a\le U,b\le U}\right].
\]
There are two free variables j,k. Mixed short-long pairs vanish in this
coefficient, before estimating the sum. This does not cancel mixed products
arising later from squaring the remaining sums. On the long-long part
$jk<K/(U^2 V)$ on the support. On the short-short part one may choose
the longer of j,k, whose length is at least $\sqrt{n/(abr)}$ in size.
If one imposes a hyperbola split, the split weights must also be tracked.

## 2. A divisor kernel with no Lambda coefficients

One can instead apply the identity directly to $\Lambda=\mu*\log$.
Write $D=\mathbf1*\log$, so by pairing complementary divisors
$D(t)=\tau(t)\log(t)/2$. Define
\[
 I_U=u_U*\log-\mathbf1,\quad C_U=G_U*D+\mathbf1,\qquad
 f=\Lambda-\mathbf1=2I_U+C_U.                                  \tag{2}
\]
This is valid at every positive integer. In particular the following
identity holds for the exact unsmoothed triangle of the original problem:
\[
 \operatorname{tri}_N(f,f)=\operatorname{tri}_N(C_U,C_U)
 +2\operatorname{tri}_N(I_U,f)+2\operatorname{tri}_N(f,I_U)
 -4\operatorname{tri}_N(I_U,I_U).
\]
The correction terms here are exact, without an estimate for the sharp sum.

For the smooth shell use [AllShellMixed](AllShellMixed.md) with $V=1$.
Its first term is precisely $I_U$. Thus for eligible U on that shell,
\[
 B(f,f)=B(C_U,C_U)+O(K^{1-\kappa}).
\]
The constant in $C_U$ has rapidly small transform by Poisson. The other
term has kernel
\[
 \sum_{abjk=n}\mu(a)\mu(b)
 \left[1_{a>U,b>U}-1_{a\le U,b\le U}\right]\log k.
\]
For example at $h=0.01,\delta=0.01,\sigma=0.002$, take
$U=\lfloor K^{0.488}\rfloor$. The long-long part has $jk<K^{0.024}$,
while $ab\le K^{0.976}$ on the short-short part. This suggests different
treatments for the two parts. No bound for their full signed square follows
from the identity alone.

## 3. Different factorizations on opposite sides

Let $R_Y(n)=\sum_{d\mid n,\ Y<d<n}\Lambda(d)$ and $M_Z=m_Z*\log$.
By BlueProper and BlueDecouple,
$T_{1,Y}=-R_Y,\ T_{Z,1}=M_Z$. The two-cutoff version of Stage 45 gives
\[
 B(f,f)=-B(R_Y,M_Z)+O(K^{1-\kappa})                              \tag{3}
\]
for eligible Y,Z. The exact formula before estimates, with the short
correction included in the first terms, is BlueDecouple.cross_packet.
One may use independent averages of the two cutoffs. The free variables
now occur in $pd$ with $d\ge2$ and $xj$ with $j\ge1$, the latter
carrying $\log j$. Here p initially ranges over prime powers weighted by
Lambda. Unlike (1), this is a change of both inputs using the mixed bound.

## 4. Removing noncoprime pairs in (3) on a high shell

Assume $3h+\sigma<1/2$ with a fixed margin, where $H=K^h$ and
$y=1/2-h-\sigma$. Take Y,Z comparable to $K^y$ and at most $K^y$.
Proper higher powers can be removed from (3) at cost
$O_\epsilon(K^{1+\epsilon}H/\sqrt Y)$, as in Stage 45 since
$|M_Z(n)|\le\tau(n)\log n$ on the support. Now p is prime.
We prove that the pairs $p\mid x$ in this new mixed form contribute
$O(K^{1-\kappa'})$ for some fixed positive exponent.

Write $x=ps$ so the coefficient is $-\mu(s)\log p$ if $p\nmid s$
and zero otherwise. Localize $p\asymp A$, $s\asymp S$, $AS\ll K$.
Apply Poisson to both free variables d,j. To enforce $d\ge2$ insert
$\rho(Kz/p)$ in the first profile at $z=pd/K$, with $\rho$ zero through
one and one from two. This gives uniform smoothness in z and scaled p
since the support of b stays away from zero. The second profile at
$z=psj/K$ includes $\log(Kz/(ps))$ with at most logarithmic losses.
The two peak centers are $kK/p$ and $lK/(ps)$, with spacings bounded
below by a constant. For positive frequency take a smooth cutoff to
$k\asymp A/H$ with generous margins and put $l=sk+t$. Their difference
has magnitude $|t|K/(ps)$. As in [DirectVaughan §2](DirectVaughan.md)
the integrated contribution per pair has prefactor $KH/(sp^2)$,
phase $e(-Kk/p)$, and a smooth amplitude with scaled p derivatives
$\ll_{j,N} K^\epsilon(1+|t|K/(AS))^{-N}$. Indeed translate the integration
variable by the first center and use Schwartz decay of both transforms.
The discarded frequency tails are rapid, and negative frequencies follow
by reflection.

At fixed s,k,t the hard thresholds on p and ps are interval cuts.
The reciprocal parameter $Kk/A\asymp M$ is between fixed positive
powers of A. The prime estimate of [LowProductAnnulus §2](lane1/LowProductAnnulus.md)
and partial summation save a fixed power relative to A. Excluding the
prime divisors of s costs only $O(\log K)$ terms. Summing t by decay,
the total per box is bounded by
\[
 K^\epsilon\,\frac{KH}{SA^2}\, S\frac A H\, A K^{-\kappa_0}
 =K^{1-\kappa_0+\epsilon}.
\]
Consequently in (3) the remaining moduli p and x can be taken coprime.
The determinant $kx-lp$ cannot vanish at a retained peak, since $0<k<p$.
The hard part is now a distinct-peak sum with weight $\log p\,\mu(x)$.
This conclusion concerns a new mixed representation, not a claim that
all off-diagonal contributions have been bounded.

## 5. Trust boundary

BlueDecouple.lean checks the finite identities, the sharp triangle
formulas and the cross integral identity under integrability. The power
savings in §§2–4 are paper arguments. The target with RH as its sole
mathematical premise still requires the remaining analytic bounds and
their formalization.


## 6. A distinct-peak range for the mixed form

Take $H=K^{0.01}$, $\delta=0.01,\sigma=0.002$,
$Y=Z=\lfloor K^{0.488}\rfloor$. Use dyadic p,x intervals with lower
endpoints $2^j K^{0.488}$, $j\ge0$, open on the left, and denote their
sorted lengths by $A\le B_0$. The coprime mixed contribution of all
boxes $AB_0\le K^{1.012}$ saves a fixed power even after absolute values
per box. Here is the verification.

Poisson as in §4 on d,j gives $D=kx-lp$ with center separation
$KD/(px)$. Take $c=10^{-4}$. Discard $|D|> AB_0 K^c/K$ by rapid decay,
and $D=0$ is impossible. For every other D there is one residue
$k\equiv D\bar x\bmod p$. Periodize the k weight as in
[JointDeterminants §I](JointDeterminants.md), now with g=1 and R=H.
The smooth masks in the p and x coordinates include the exclusion of d=1
and the logarithm on j as in §4. The hard interval cuts go into the two
sequences. The Fourier coefficients after separation in these coordinates
are $H^{-1}\widehat\psi_D((\ell+K)/H)$, with bounded sum over $\ell$
of their D suprema up to logarithms and summable mode constants.
Only $|\ell|\asymp K$ matters, and the phase is $e(\ell D\bar x/p)$.
The two sequences may contain $\log p$ and $\mu(x)$ respectively because
[Bettin–Chandee Theorem 1](https://arxiv.org/pdf/1502.00769) allows
arbitrary coefficients and explicitly restricts to coprime pairs.
For $|D|\asymp X$ separated by sign the parameter correction is
$O(K^c)$. After including the prefactor $KH/(AB_0)$ the result relative
to K is at most
\[
 K^{c+\epsilon} H
 \left(X^{17/20}(AB_0)^{-3/20} B_0^{1/4}+X A^{-1/8}\right).
\]
For $a=\log_K A,b=\log_K B_0$ we have $X\ll K^{a+b-1+c}$.
Both exponents before epsilon are at most $-1/3000$ by
BlueMixedRange.lean. Summation over the logarithmically many boxes and
D groups preserves a saving. The remaining boxes have $AB_0>K^{1.012}$,
hence $dj\ll K^{0.988}$. This is a restriction on the new mixed
prime–Möbius sum, distinct from the prime–prime sum of Stage 45.
