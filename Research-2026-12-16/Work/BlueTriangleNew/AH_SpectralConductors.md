# Arithmetic large sieve on the genuine off-axis inverse phase

Paper result for the full averaged smooth U×U observable. Use
AH_ArithmeticDual.LowConductors §1–2 (Axes convention): M=kB/g is
the modulus, N=lA/g is inverted, g=(kB,lA), phase e(−hv N⁻¹/M)
at positive height. Thus M,N are interchanged relative to the d/g,e/g
order in NearBC. A hypothesis on the zero set is NOT needed here;
the scalar transfer to actual prime colours in NearFull uses high-zero RH.

## 1. Range

For every fixed 0<η<1/4, all nonprincipal conductor components

  1<q≤T^(1/2−η),                  N≤T^(1−η)                     (1)

together have size O_η,δ(T^(−η/3)), for arbitrary polynomial-sized M
in the expansion. One may restrict to any subset of those conductors
and impose separate cutoffs on M or N. The axes h=0 or v=0 are
identically absent for these characters. No claim is made after
an arbitrary joint restriction on the integer four-frequency labels.
Take the same Poisson interpolation and same height cutoffs throughout.

More generally take a dyadic height τ, M≈P, N≈Q, q≈K. A smooth
dyadic block of conductor projections with g fixed costs at most

  T^ε w_τ/g · √((K²+Q)/τ) √(1+Q/(Kτ)),                           (2)

where w_τ=(τ/T) min((τ/T)^12,(τ/T)^−20). The constant depends on
fixed ε>0, δ and the original fixed smooth masks. The divisibility
amplification of imprimitive characters is included, not omitted.
For example P,Q≈T^.90 allow all q≤T^.49 even when |hv|≈T^.80.
These are actual conductor components of the sum, not a statement of
pointwise cancellation at each modulus.

## 2. A finite coefficient model

By LowConductors (1), smooth dyadic blocks with h,v nonzero may
be cut at |h|≤T^κ H, |v|≤T^κ V for any fixed κ>0. The error has
arbitrary power decay since all arithmetic sizes are polynomial;
even a selected character sum introduces only a polynomial loss.
Here H=NY/τ, V=M/Y (using dyadic representatives). On a pair of
signed dyadic intervals combine a=|hv|≈R; thus R≪T^(2κ) PQ/τ.

The kernel, divided by w_τ/(g P Q), has absolutely summable Fourier
coefficients in all scaled variables with bounded total norm, by (1)
of LowConductors and a fixed compact dyadic partition. The arithmetic
constraints are kept outside this separation. For fixed g the outer
labels for M factor kB=gM, those for N factor lA=gN; there are at
most τ₄(gM) and τ₄(gN) ordered choices, respectively (here τ₄ is the
four-fold divisor function). For each fixed sign pair and separated
term the number of h,v representations is ≤τ₂(a). Consequently each
term reduces to coefficients α_N, β_M, ν_a of size ≪T^o(1), independent
of the conductor. Only (M,N)=1 couples the two outer labels. A dyadic
interval for a can be split a bounded number of times. Smooth log
masks in the separate outer labels and g are harmless, but general
postselection involving both sides need not have this form.

Expand the kernel e(±a N⁻¹/M) on the unit group. For M=qb and
a primitive χ mod q the expansion coefficient multiplying χ(N) is

 τ(χ)/φ(qb) · Σ_{t|b} μ(b/t) χ(b/t) t 1_{t|a} conjugate(χ(±a/t)).

This follows by expanding coprimality with b and summing lifts modulo
q, as in LowConductors (2); |τ(χ)|=√q. Enforce (N,b)=1 separately
since χ(N) enforces only (N,q)=1. There is no assumption (q,b)=1.
Combining a BEFORE removing t|a avoids treating h,v as independent
divisibility events.

## 3. The two large sieves

Fix b≈P/K and t|b, t≪R. The outside arithmetic weight in this
block, after removing w_τ/(g P Q), is bounded by T^o(1) √K t/P.
Apply Cauchy over the primitive characters of moduli q≈K, to

  Σ_N α_N 1_{(N,b)=1} χ(N),             Σ_z ν_{tz} conjugate(χ(z)).

Other factors including β_{qb}, the Gauss phase and χ(b/t) have
already been majorized; extending the positive sum to all primitive
characters is valid. These two sequences no longer depend on q.
The primitive multiplicative large sieve gives a product bound

 T^o(1) √((K²+Q) Q (K²+R/t) R/t).

For the exact local GitHub reference see google-deepmind/formal-papers,
PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean,
rectBilinear_largeSieve_le. On [K,2K] its reciprocal totient weight
can be removed at cost ≤2K, canceling the displayed 1/K; conjugate
the second coefficient sequence under the absolute value. This is
the applicable variable-modulus inequality, not a fixed-modulus
Kloosterman bound.

Summing over b costs O(P/K), and t costs at most a divisor factor
after taking the maximum of the full expression including t. Thus
for any upper bound B on the retained t, the cost including all
normalizations is

 T^o(1) w_τ/(g P Q √K) · √(Q R (K²+Q)(K² B+R)).                (3)

In particular B≪P/K always. Substitution of R≪T^(2κ) P Q/τ
and B≪P/K gives (2) with κ sufficiently small. The dyadic sum in τ
is bounded by its scale-T expression up to a constant: after multiplying
by w_τ the two square-root terms lose at most T/τ for τ≤T.
The g sum is harmonic, all block counts are at most fixed powers of
log T, and (1) follows by taking ε sufficiently small. For the
cutoff N≤T^(1−η) dyadic endpoints may be kept sharp on α_N.

## 4. A higher band on part of the imprimitive expansion

Formula (3) also handles larger conductors when t is small. For
P,Q≈T^.90, R≪T^(.80+2κ) at τ≈T, the portion t≤T^.05 and
T^.49≤K≤T^.60 is O(T^(−.025+ε) w_τ/g) at this height. Indeed the
largest exponent is −1.80−.30 + (.90+.80+1.20+1.25)/2=−.025.
The same conclusion with the w_τ decay summed holds over other
heights by monotonicity of R in 1/τ in the bound. This is a bound
on the t-subsum of the exact Gauss expansion; unless P/K itself is
small enough it does NOT estimate the entire conductor projection.
No full-modulus conclusion for the remaining large conductors follows.

