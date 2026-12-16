# Exact one-sided divisor collapse and a genuine short-displacement saving

Use AH_SpectralSameDirection with L=log T, a fixed nonnegative smooth
w supported in (1,2) of integral one, and a real smooth prime witness G on
[0,1] bounded by one, vanishing beyond 1−ε for some fixed ε>0.
The arithmetic estimates below are unconditional for the displayed
finite sum. Interpretation as a marked zero moment uses the hypotheses
of SameDirection. The explicit forced values use BOTH RH and strong AH.

## 1. One common physical cutoff before splitting the comb

Use f a real finite linear combination of polynomial tapers supported
on [0,θ_i], θ_i<1/2, vanishing at θ_i as in Xu. Define

    b(g)=Σ_{h|g} μ(h) f(log h/L),    ŵ(v)=∫ w(x) exp(−2πivx) dx.

The real mean of SameDirection §6 up to o(1) equals

  (1/L³) Re Σ_{g≥1,p prime, 2≤d≤T³}
      b(g) (log p) G(u_p) Λ(d) log d / d · ŵ(T(gp/d−1)).             (1)

Here the d cutoff is common to all labels. In the physical integer
sum (2) there, d>2Thp implies no m≥1 on support. Since 2Thp<T³,
we can insert d≤T³ BEFORE Poisson. For each triple (h,p,d) added
this way the entire transformed frequency sum is exactly zero;
individual added frequencies need not be zero. Negative and zero
frequencies are rapidly negligible in aggregate by Schwartz decay,
even when summing d≤T³: the spacing T hp/d is at least T^−2 and
the nonpositive arguments have magnitude at least T. All positive
frequencies are absolutely summable at each T. Combine them by
g=jh with no prior j cutoff. This yields exactly b(g). In particular
no spurious restriction j≤3T may now be applied inside the divisor
coefficient. Also T/N_w L² = (1+O(1/L))/L³ where the left expression
means T/(N_w L²); replacing the normalization incurs o(1) for the
full signed sum by the zero-moment Cauchy bound on RH. Alternatively
retain T/(N_w L²) throughout.

The portion gp/d outside [1/2,2] is rapidly negligible even with
absolute values, by the polynomial label counts, |b(g)|≪τ(g) and
the Schwartz tail (for gp>2d sum a sufficiently high inverse
power of gp/d). So g≤2T³ may be assumed. This paper estimates
the slice AFTER this exact common-cutoff operation. It does not
claim its numerical value is identical to cutting the comb for
each separate old cutoff before summing the frequencies.

## 2. Harmonic total variation of the actual signed divisor weights

For f admitting a compact C⁴ extension off the nonnegative axis,

    Σ_{g≤2T³}|b(g)|/g ≪_f 1.                                       (2)

Indeed Fourier inversion and the exact squarefree divisor expansion
give the integrand ∏_{l|g}(1−exp(it log l/L)), over distinct primes l.
Taking absolute values only AFTER this collapse, the harmonic sum
is bounded by

    ∫ |f̂(t)| ∏_{l≤2T³} (1+|1−exp(it log l/L)|/(l−1)) dt,            (3)

with Fourier normalization absorbed in f̂. The product is O((2+|t|)²):
split at log l/L=1/(1+|t|), use |t|log l/L on the small primes
and 2 elsewhere, and apply Mertens. This also works if that
threshold is below log 2/L. Thus (2) follows.

For the original f(x)=(1−3x)₊ on x≥0 the compact continuous
piecewise smooth extension has Fourier decay O((1+|t|)^−2).
For this case

    Σ_{g≤2T³}|b(g)|/g ≪ L^(4/π−1+o(1)).                            (4)

For completeness, |t|>L² in (3) costs O(1) by the crude O(L²)
bound on the product. For |t|≤L² remove log l≤(log L)^4 at
cost exp(O(log log L)). In the logarithm of the remaining
product use log(1+x)≤x. Replacing the prime sum by its integral
in y=log l costs O(1) uniformly: the classical PNT error
O(x exp(−c√log x)) and partial summation apply to
|1−exp(ity/L)|, a Lipschitz weight with derivative a.e. ≤L.
The resulting upper bound apart from the removed primes is

    ∫₀^{4L} |1−exp(ity/L)| dy/y ≤ (4/π)log(2+|t|)+O(1),

by the mean 4/π of the periodic numerator and bounded primitive
of the mean-zero remainder. It is also ≤(4/π) log L+O(log log L)
on the ACTUAL truncated interval for |t|≥L: there the bottom
phase is at least (log L)^4, and the ratio of the endpoints
is ≤4L. This second bound is needed at large t. Integration
against (1+|t|)^−2 gives (4).

## 3. Uniform two-form sieve, with its exceptional primes

Set k=d−gp. For fixed k≠0 with |k|≤L and g≤2T³, restrict
1/2≤gp/d≤2. For a dyadic p≈P≥10 with d=gp+k prime, both
p,d≥P/2. At every prime l≤P^.25 not dividing 2gk, the admissible
integers p avoid the two distinct classes 0 and −k/g.
The elementary large sieve yields

    #{p≈P: p,d prime, comparability} ≪
       P/(log P)² · ∏_{l|2gk} (1−1/l)^−C.                           (5)

Here are details making the uniformity clear. Put z=P^.25 and
let S be the set counted. For each good l the function
f_l=1−(l/2)1_{two forbidden classes} has constant coefficient
zero and squared Fourier norm (l−2)/2 with normalized residues.
For a squarefree product q≤z of such primes, multiply the f_l.
Its additive frequencies are all primitive modulo q by CRT.
Its sum on S is |S|, so Cauchy gives a contribution at reduced
fractions with denominator q of at least
|S|² ∏_{l|q} 2/(l−2). Include q=1. The ordinary additive large
sieve bounds their sum by O((P+z²)|S|). For the denominator
lower bound retain products of good l≤z^.1. Under independent
product weights 1,2/(l−2) the expected log q is at most
Σ_{l≤z^.1}2log l/l ≤.2 log z+O(1), so a fixed positive proportion
of the product weight has q≤z, for large z. Mertens gives the
lower bound ≫(log z)² ∏_{l|2gk}(1−1/l)^C. Small P are harmless.
The displayed exceptional factor is at most (log L)^O(1), by
the usual bound on n/φ(n) for n≤4T³L, or by splitting primes
at log(4T³L) and applying Mertens below that point.
This uses no assumed prime-factor pattern in g or k.

## 4. The removed real displacements

For the prime d contribution at fixed k≠0 use log² d≪L² and
1/d≤2/(gp), with (5). The total p sum of (log p)/p is
O((log L)^C) on the sifted set, since summing 1/log P over
dyadic P≤T costs O(log L). No lower cutoff on p or on h is
necessary, bounded primes being handled trivially. Thus for any
1≤B≤L the total absolute contribution of 0<|k|≤B in (1) AFTER
the b(g) grouping is

    ≪ B (log L)^C / L · Σ_{g≤2T³} |b(g)|/g + O(B/L³).               (6)

The last term accounts for d a proper prime power: at fixed d,k,
gp=d−k is positive and comparable to d, so the number of p choices
and |b(g)| together are O_η(d^η). Summing log³ d · d^(−1+η)
over proper prime powers converges for any fixed 0<η<1/2.
For k=0, d=gp a prime power forces g=p^v; the proper powers cost
O(L^−3), and d=p contributes exactly

    f(0) ŵ(0) ∫₀¹ u² G(u) du + o(1)

by the PNT. In particular that term is not counted again as a
nonzero offset. For G=G_ε of Nyquist it tends to f(0)/3.

Consequently every fixed η>0 with positive exponent below allows
the following total removals:
* C⁴ tapers in (2): 0<|d−gp|≤L^(1−η);
* f=(1−3x)₊: 0<|d−gp|≤L^(2−4/π−η).

This is a strict physical off-diagonal result, not just a diagonal
evaluation or a per-modulus estimate. It does not bound the region
of larger offsets. In particular even if hp≈T the natural width
jhp/T can greatly exceed B. Larger offsets are not discarded.

## 5. Explicit narrow admissible tapers and the outstanding target

To avoid any uniform extension of Xu's theorem choose α,v with
0<α−v<α+v<1/2. Let f be the density of α plus the sum of six
independent uniforms on [−v/6,v/6]. It is nonnegative, C⁴, of
integral one and first moment α. In particular f(0)=0. It is the
finite sum

    1/(5! a⁶) Σ_{i=0}^6 (−1)^i binom(6,i) (α+v−ia−x)₊^5,
    a=v/3,

by reflecting the usual inclusion-exclusion formula for sums of
uniforms about α. Every summand is an allowed polynomial taper
at the fixed endpoint α+v−ia. Apply Xu to the finitely many
terms and combine by linearity; no variable support or limit in
v is needed. The AH+RH target in Nyquist is now α−1, versus
−1/2 for the continuous marked model. The signed discrepancy
is α−1/2. For example α=1/4,v=1/20 gives required value −3/4,
model value −1/2. Thus in (1) the k=0 term vanishes and all
|k|≤L^(1−η) together give o(1); the needed −3/4 must come
from the larger-offset signed sum. This is an arithmetic necessary
condition for the stated combination of hypotheses, not its refutation.
For the original triangle taper the required larger-offset value
is −13/27−1/3=−22/27 in the successive limits.

