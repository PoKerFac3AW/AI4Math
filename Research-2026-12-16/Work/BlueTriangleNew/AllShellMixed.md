# A uniform mixed-term reduction and proper-divisor model

## Statement

Use the signed bilinear shell B, fixed profiles, integer K, and Vaughan
decomposition of [DirectVaughan](DirectVaughan.md). Put
$H=K/M=K^h$, $\delta\le h\le1-\delta$, with fixed $0<\delta<1/2$,
$0<\sigma<\min(\delta/4,1/24)$, and
\[
 y=\max(h,1/3,1/2-h)-\sigma,\qquad Y=K^y.
\]
For $UV\le Y$ the following estimates hold on paper for some fixed $\kappa>0$,
uniformly on these shells:
\[
 B(f,I)\ll K^{1-\kappa},\qquad
 B(f,f)=B(T,T)+O(K^{1-\kappa}).                                   \tag{1}
\]
They also hold for different eligible cutoffs on the two sides in the
second formula, by the same expansion. Here f is the centered von Mangoldt
sequence. No RH input enters (1). This is a statement for smooth interior
weights, not a bound for the remaining square.

The new ingredients are smooth completion inside a second, independent
Vaughan decomposition and optimizing its length jointly with the conductor.
For the large-sieve step compare the rectangular primitive-character theorem
in [DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean).
We use the mathematical large sieve, not a compiled import of PaperLib.

## 1. Three frequency regimes

When $h\ge1/3$, $Y=H K^{-\sigma}$. Each Type I free multiple has
spacing $K/d\ge MK^\sigma$ between Fourier peaks. The zero peak is
separated by $\gg M$, the others by $\gg |k|K/d$. Poisson with the smooth
test, including the log profile, makes $S_I$ rapidly small, uniformly on
the shell. The short correction $\Lambda_{\le V}$ in BlueExact vanishes
on the support as $Y=o(K)$. Thus (1) follows directly even for $Y>\sqrt K$.

Otherwise $y=\max(1/3,1/2-h)-\sigma$. The Type I square is covered by
DirectVaughan §6 since $y\le1/2-\sigma$. It remains to prove the mixed bound.
Use [MixedConductor](MixedConductor.md) §1 including its notation, in
particular its formula (1). Freezing the profile, the prime powers sharing
a divisor with the modulus, and extension to primitive characters cost
\[
 \ll K^\epsilon(H^2+Y+H+YH).
\]
All are power saving since $h\le1/3$ and $y\le1/2$.
The small conductor proof in §§3–4 there works unchanged: the only scale
requirements in the reciprocal estimates are $H\ge K^\delta$,
$M\ge K^\delta$, $Y\le K$ and polynomially bounded auxiliary integers.
In particular $Z\gg H/q$ and the reciprocal parameter remains comparable
to M even when $h$ approaches $1/3$. Choose the small conductor exponent
$\gamma>0$ as there, independent of h.

## 2. Improved primitive character estimate

Write $Q=K^z$ for a dyadic lower endpoint, $K^\gamma\le Q\le Y$, and
$w=\min(h,z/2)$. For the smoothed primitive sum
$P(\chi)=\sum_n\Lambda(n)F(n/K)\bar\chi(n)$, choose
\[
 u=(1-y)/2-\sigma/4,\qquad L_0=K^u.
\]
Here u is an exponent, unrelated to the outer truncation U or the truncated
Möbius function. Then $1-2u=y+\sigma/2$ and $0<u<1/2$.
Apply Vaughan at $L_0$ for both inner cutoffs. The short isolated Lambda
term vanishes. For a free variable with multiplier $a\le L_0^2$, characters
with $(a,q)>1$ vanish. Otherwise the length $X=K/a$ is at least
$K^{y+\sigma/2}\gg qK^{\sigma/2}$.
For any fixed smooth compact G on the positive axis, completion gives
\[
 \left|\sum_j\bar\chi(j)G(j/X)\right|
 \ll_J X\sum_{k\ne0}(1+|k|X/q)^{-J}
 \ll_J X(q/X)^J .
\]
Indeed split j modulo q and apply Poisson in each class. The zero frequency
vanishes since primitive characters with $q>1$ are nonprincipal. The same
estimate with a logarithmic factor treats $\log j=\log X+\log(j/X)$.
Taking J sufficiently large absorbs the polynomial number of terms.
This is why smoothness of F after freezing matters. A sharp interval in
the n sum would require a different argument.

The remaining Type II rectangles have lengths $L,N\gg K^u$, $LN\asymp K$.
Mellin separation, divisor bounds and the multiplicative large sieve for
primitive characters as in MixedConductor give
\[
 \frac1Q\sum_{q\asymp Q}\sum_{\chi\bmod q}^* |P(\chi)|
 \ll K^\epsilon(K/Q+K^{1-u/2}+Q\sqrt K).
\]
In fact the bound per rectangle before expansion is
$K^\epsilon\sqrt{K(L+Q^2)(N+Q^2)}/Q$. The remaining shifted character
weight costs $\ll K^\epsilon\min(H,\sqrt Q)$ as in MixedConductor §2.
The final exponents obey
\[
 w+1-z\le1-\gamma/2,\qquad
 w+1-u/2\le1-3\sigma/8,\qquad
 w+1/2+z\le1-\sigma.
\]
These inequalities, including the free-variable spacing, are proved in
BlueAllShells.range_gain. Choose epsilon below all fixed margins and sum.
This proves (1) using the cited analytic inputs.

## 3. A different remaining square

Take $U=1$, $V=\lfloor Y\rfloor$. For every positive n one has exactly
\[
 T(n)=-R_V(n),\qquad R_V(n)=\sum_{a\mid n,\ V<a<n}\Lambda(a).
\]
Indeed $\mu_{\le1}$ is the convolution unit and
$\mu*\mathbf1$ is also the unit. Expanding the definition of T cancels
the divisor $a=n$. See BlueProper.tail_apply. Consequently
\[
 B(f,f)=B(R_V,R_V)+O(K^{1-\kappa}).
\]
All remaining terms have a proper prime-power divisor above V, with
cofactor $2\le d\ll K^{1-y}$. This choice and $U=V=\lfloor\sqrt Y\rfloor$
are alternative decompositions. Their support restrictions cannot be
imposed simultaneously on a single input.

For $3h+\sigma<1/2$ with a fixed gap, replace $R_V$ by the corresponding
proper prime sum alone. Indeed the total higher-power weight is
$\ll K^{1+\epsilon}/\sqrt Y$ by partial summation of the elementary count
of prime powers of exponent at least two. Any opposing coefficient is
$O(\log K)$ since the sum of Lambda over divisors of n is $\log n$.
The absolute displacement weight has mass $O(H)$ at each fixed argument.
The difference is therefore $O(K^{1+\epsilon}H/\sqrt Y)$, power saving
because $y\ge1/2-h-\sigma$. This last deletion has a narrower range than
(1). No coprimality of the two cofactors is asserted.

## 4. Formal scope

BlueAllShells.remove_first estimates a difference of actual complex integrals
given the two input bounds and integrability. BlueProper.proper_triangle
is the exact sharp-triangle identity with its mixed correction retained.
The analytic estimates above have not been formalized. In particular
bounds on a smooth shell do not discharge the sharp mixed term in Lean.

