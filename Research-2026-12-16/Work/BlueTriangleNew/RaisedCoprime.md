# Both auxiliary prime thresholds raised on the coprime side

Paper corollary under ordinary RH, using [AllShellMixed](AllShellMixed.md)
and the earlier Mellin estimates specified below. Retain its K, M, h,
$\delta,\sigma,y$ and fixed profiles. Take $P=K^y/4$ and a smooth
nondecreasing cutoff $\omega$ zero through one and one from two.
Define
\[
 A_d(m)=\sum_{p\ {\rm prime}}\log p\,\omega(p/P)b(dp/K)e(mdp/K).
\]
Then for some fixed $\kappa>0$
\[
 B(f,f)=\int \phi(m/M)e(-m)
     \sum_{d,e'\ge2,\ (d,e')=1}A_d(m)A_{e'}(m)\,dm/M
       +O(K^{1-\kappa}).                                            \tag{1}
\]
In particular both cofactors are $O(K^{1-y})$. This is an alternative
to the lower threshold in [AllPowerCoprime](lane4/AllPowerCoprime.md).
The old result alone would not justify raising the threshold.

## 1. Removing higher powers on the proper-divisor side

Integrate the two independent cutoff versions of AllShellMixed against
$\omega'(s)ds$ on $[1,2]$, with $V=\lfloor sP\rfloor$ on each side
and U equal to one. This produces the smooth proper-divisor model
with $\omega(a/P)$, since equality at a single s has measure zero.
The full sum of higher powers $a=p^j$, $j\ge2$, over all multiples
including cofactor one, at scale $X=K/g$, has normalized shell norm
\[
 \ll K^\epsilon X^{1/4}M^{1/4}.                                   \tag{2}
\]
Here and below the norm squared is the integral of the modulus squared
over the two shells divided by M. To justify (2) use only the estimate
for the higher-power expression on the right of (5) in
[HalfPrimeBridge §1](lane5/HalfPrimeBridge.md), **not** the equality
(5), which itself requires a scale restriction. In detail, insert the
smooth upper cutoff $\xi(p^j/K)$ and Mellin invert the test. The symbol
is $\zeta(s)\sum_{p,j\ge2}\log p\,\omega(p^j/P)\xi(p^j/K)p^{-js}$.
On $\Re s=1/4+\eta$ at height comparable to M, its polynomial is
$O_\eta(\log^2 K)$ by the smooth RH explicit formula for $j=2,3$
and absolute convergence for $j\ge4$. The zeta factor costs
$M^{1/4}K^\epsilon$ by RH and reflection. The pole term is rapid
by oscillation. The same two Plancherel steps give (2) with eta absorbed
in epsilon. The cofactor-one higher powers alone satisfy the same bound
at $g=1$ by omitting zeta in this argument. The prime sum over all
multiples has norm $\ll K^\epsilon X^{1/2}$ by the same proof at
$1/2+\eta$ with $j=1$. Again one may omit zeta for cofactor one.
All cutoffs have uniformly bounded scaled derivatives since P and K/P
grow by fixed powers. Thus at $g=1$ Cauchy removes the higher powers
from the proper model with error $\ll K^{1+\epsilon}H^{-1/4}$.

## 2. Small common divisors

Put $L_g=\sum_{g\mid d}A_d$, $\mathcal J(Z)=\int\phi(m/M)e(-m)Z(m)\,dm/M$.
The coprime integral equals the unrestricted proper prime integral plus
$\sum_{g\ge2}\mu(g)\mathcal J(L_g^2)$. Fix
$0<\lambda<\min(\delta,\sigma)/10$. For $2\le g\le K^\lambda$,
replace $L_g$ by its all-power version using (2). The total error is
\[
 \ll K^{1+\epsilon}\left(H^{-1/4}K^{\lambda/4}
                  + H^{-1/2} K^{\lambda/2}\right).
\]
For the all-power version the identity $\Lambda*\mathbf1=\log$
and Poisson for the smooth log sum at scale $X=K/g\gg MK^{\delta-\lambda}$
leave the negative of the low prime-power sum with weight
$1-\omega(a/P)$, to rapid accuracy.

For $h\ge1/3$ every low $a\le2P$ satisfies $ga/H\ll K^{\lambda-\sigma}$,
so Poisson in the free multiple kills every peak. Otherwise
$2y+\lambda\le1-2\sigma+\lambda$. For positive frequency a peak
has index $k\asymp ga/H$ and center $kX/a$. Two distinct rational
centers from $a,a'\le2P$ differ by at least $X/(aa')\gg K^{2\sigma-\lambda}$,
so their integrated overlap is rapid by Schwartz decay. Negative
frequencies are identical after reflection. On a coincidence
$k/a=l/a'$ we have $0<k<a$ and $0<l<a'$, since $g/H=o(1)$.
Thus $a=p^j,a'=q^i$ require $p=q$ by coprimality for distinct primes.
See BluePeak.same_base.

For equal bases order $a\le a'$. There are $O(ga/H)$ common peaks,
each costing $O(X^2/(aa'M))$ before logs and masks. Hence for
$a'=p^i$, $i\ge2$, we pay $O(K/(ga'))$ per pair up to logs.
Only $a'\gg H/g$ can occur. The sum of $1/a'$ over those higher
powers is $\ll K^\epsilon(g/H)^{1/2}$ by elementary counting,
including log losses for the possible smaller powers. This saves a power
after summing over g.

For $a=a'=p$ use [LowProductAnnulus §§2,4](lane1/LowProductAnnulus.md).
On a prime block of scale A and fixed k the phase is $e(-kX/p)$
with reciprocal parameter $kX/A\asymp M$. The prime scales are
$\gg H/g$ and the masks have bounded variation in scaled coordinates.
The reciprocal estimate saves a uniform power against the prime length,
including the two logs. Counting $O(gA/H)$ indices gives
$O((K/g)K^{-\kappa_0})$ per block as there. This proves the small-g claim.

## 3. Large common divisors

For $g>K^\lambda$ apply [LowProductAnnulus §5](lane1/LowProductAnnulus.md)
with height M and cutoff exponent $\lambda$ to the prime polynomials of
$L_g$, decomposed into smooth dyadic blocks between P and K.
The larger or smaller choice of P changes only the number and location
of the blocks. Indeed $g\le K/P\le K$, and on every joint g block
$G\gg K^\lambda$ one has $G^{\delta/2}\le M\le G^{2/\lambda}$.
The RH estimate on the prime polynomials on the shifted line is uniform
on every such block. The signed Möbius multiplier gives a power saving
before summation over blocks. No small-g size assumption from the old
prime bridge is used. This completes (1) subject to the indicated inputs.

## 4. Simultaneous support reduction

For fixed $h\le 1/45-\beta$ replace the smooth prime weights on both
sides by their dyadic partition. Choose $0<r<45\beta/38$. On every active
box with $AB\le K^{1+r}$, both scales are $O(K^{1+r-y})$ and
$y\ge 1/2-1/45-1/24>r$. Thus there is a fixed positive gap to K.
Apply [JointDeterminants](JointDeterminants.md) with this gap.
To match its threshold literally, insert its old lower cutoff, identically
one on our support, absorbing the new cutoff into each dyadic mask.
The scaled derivatives are uniformly bounded since a transition requires
that the block scale be comparable to P. This argument uses its actual
prime-pair estimate without requiring a local model. Only boxes with
$AB>K^{1+r}$ remain, with both constraints
\[
 d,e'\ll K^{1-y},\qquad de'\ll K^{1-r}.
\]
Keep the partition weights. There is no sharp replacement of the prime
boxes by cofactor cutoffs.

For instance take $h=\delta=0.02$, $\sigma=0.004$, $y=0.476$,
$\beta=1/45-0.02$, $r=0.0025<1/380$. The cofactor bounds are
$d,e'\ll K^{0.524}$ and $de'\ll K^{0.9975}$. At $h=\delta=0.01$,
$\sigma=0.002$, $r=0.014$ one gets $d,e'\ll K^{0.512}$ and
$de'\ll K^{0.986}$. The remaining integral still needs an estimate.
