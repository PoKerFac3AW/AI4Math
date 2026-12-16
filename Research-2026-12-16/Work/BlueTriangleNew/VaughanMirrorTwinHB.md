# Two-sided HB: a finite list of shapes immediately past 4/7

Paper reduction, not an extension of the unconditional coverage
statement in VaughanMirrorFourSevenths. Use a smooth upper denominator
mask, one through T^((4+δ)/7) and zero past twice that, with fixed
scaled derivatives, and lower threshold Q (smoothed at Q as detailed below). Here δ>0 is a
sufficiently small fixed constant. The mask may be replaced by any
smooth dyadic sum with the same uniform scaled derivatives. In units
B0=T^(1/7), the Hermitian cost from (4) of VaughanMirrorSquare,
OTHER THAN the following shapes in the two-sided expansion, already
fits O(X log X) per shell:

 * one side 3 and short spectators of total size 1, the other 1111;
 * each side independently chosen from 22, 211, 1111.

A digit c denotes ONE smooth free variable of length B0^(c+O(δ)),
with the remaining unlisted factors of total exponent O(δ), except
for the explicit total 1 in the first item. The displayed list is
unordered. Both reduced index lengths have exponent 4+O(δ);
the common divisor g and each q/d coefficient extension m have size
B0^O(δ). This is a localization of the obstruction, not a proof that
these terms really have large values. No integrality of the length
exponents or statistical model is assumed.

## 1. Simultaneous factor selection

Use sections 1,2 of VaughanMirrorFourSevenths, applying (c) on
BOTH sides, with smooth doubled partitions on all free variables.
The upper mask is as above. The short Mobius cutoffs can stay sharp.
For a doubled interval take its lower support size as reference for
exponents. Constant factors in lengths cost o(1) in exponents and
we take X sufficiently large relative to δ. Write i,j of exponents
z,z', both <=4+δ+o(1), both >=3-2δ after the nonzero product
restriction (take all s in X^s sufficiently small relative to δ).
The product u of the Poisson variables has upper exponent
z+z'-7+o(δ), where o(δ) here and below means at most δ/100 by
choosing s small. The D=0 and l=0 axes have exactly the previous
proofs, since the smooth denominator mask has bounded variation.

If necessary swap sides by the exact reciprocity
 e_j(u inv(i))=e_i(-u inv(j)) e(u/(ij)).
The last smooth factor has bounded scaled derivatives since
u/(ij)<<X^(2s)/T, and is separated with the other smooth weights.
All supports in i and j here may be made smooth by separate
partitions before the expansion, not hard joint cuts.

With v the exponent of a subproduct of the first side, w=z-v,
the three exponents in the DI bracket of the preceding proof are
 z'+w,  2m+z'+w+max(z',2v),   m+(z+z'-7)+2v+2w,                    (1)
where m=max(v,z+z'-7); errors are o(δ). We need strict margins
below 7,14,14 respectively. Every v in [1+3δ,2-5δ] works:
m=v, and the second exponent is <=3(4+δ)+v+o(δ).
The third is <12. Alternatively if a single free factor leaves
complement <1-2δ, Weil completion works since the relative
exponent of its second term is 1.5 z'+complement-7+o(δ)<0.
These arguments are valid for arbitrary restrictions individual
to each original factor, except that the long free factor needs
the BV and divisor tests in the preceding proof.

Suppose neither test works. Call a factor small if its exponent
is <1+3δ and large if >2-5δ. All large factors are free. If the
sum of small factors is at least 1+3δ, greedily cross this level;
the sum then exceeds 2-5δ, so the last added factor has size
>1-8δ. Adding any other small factor to this one shows the other
is either <=11δ or >1-8δ. In fact all those <=11δ have total
<=11δ: otherwise accumulate just past 11δ and add to the factor
>1-8δ to hit the forbidden interval. At least two near-one
factors are needed in this case, since a single such factor
with the tiny remainder has sum <2-5δ. If the small total is
<1+3δ and there is just one large factor, the small total
is >=1-2δ by the Weil test. If there are two large factors,
they are each in [2-5δ,2+6δ+o(1)] and their remainder is
<=11δ+o(1). Three large factors are impossible.

Consequently each side has a subproduct either in
[1-8δ,1+3δ] or in [2-5δ,2+7δ]. If z'<4-100δ apply (1) to
this subproduct of i. In the first case m<=1+3δ+o(δ),
z'+w<=7-91δ+o(δ), and the other two bounds have fixed slack.
In the second case the first and third bounds have fixed slack;
the second is at most
      (2+7δ)+(4-100δ)+(4+δ)+(4+14δ)+o(δ)<14.
The same holds on reversal. Thus both z,z' lie in
[4-100δ,4+δ+o(1)]. The preceding classification now leaves
exactly 3 with a complement totaling 1, 22, 211 or 1111 on
each side up to O(δ). For example a single large factor plus
two near-one factors forces the large one to be near 2.
Since g i m and g j m' are at most twice the denominator cutoff,
g,m,m' each have exponent <=102δ.

## 2. Saving on the 3 against 3 or 2 subcase

Let d,c be one smooth free variable on each side with exponents
D,C, respectively, choosing the 3 as d. Thus D=3+O(δ) and
C=2+O(δ) or 3+O(δ). The remaining indices r,s have exponents
R=4-D+O(δ), S=4-C+O(δ), and the product variable n=|l D_old|
has upper exponent N=1+O(δ). Here D_old is the integer frequency
of (4), not a size exponent. For a smaller n support extend the
coefficients by zero. We use Theorem 2.3 of Assing, Blomer and Li,
https://arxiv.org/pdf/2005.13915 pp.4–5 with a=q=1 and phase
                  e_sc(± n inv(rd)).
For reference its squared bound after inserting unit-size
coefficients on n,r,s has the following size terms
 [ C0 S0 (R0 S0+N0)(C0+R0 D0) + S0 N0 R0
   + C0^2 D0 S0 sqrt(R0(R0 S0+N0)) + D0^2 N0 R0 ] N0 R0 S0,        (2)
apart from arbitrarily small power losses and the derivative loss.
Subscript 0 denotes lengths, e.g. D0=B0^D. At the limiting exponents
R+S>=2>N, C<=R+D. The first, third and fourth summands including
the final norm in (2) have exponents respectively
        25-2(D+C),      19-D-C/2,       14-C
up to O(δ); the second is smaller. For (3,3) and (3,2) all are
strictly below 16, whereas the square of the desired scale
(I J)^2 has exponent 16+O(δ). Thus sufficiently small fixed
perturbations, including small derivative costs, are permitted.
This does not work directly for (2,2): the first exponent is 17.

## 3. Smoothness and small divisors in (2)

We detail these points since the theorem cannot simply be applied
to sharp or arithmetically restricted free variables. Use two
fixed auxiliary parameters, a sufficiently small ξ>0 first and
then δ much smaller relative to ξ. All lengths referred to in
this paragraph are powers of B0. The partial-summation proof of
(1) in either of the 3 cases, with v chosen to be the complement
of the 3, costs at most B0^(O(δ)) relative to I J EVEN WHEN
there is no saving. This follows by continuity from exponents
7,13,10 at v=1, z=z'=4 (the last two values are upper bounds).
It works with arbitrary unit Mellin twists of either full index
and arbitrary bounded individual weights on all factors. Use
this observation to make the following truncations.

The product interval at the lower limit Q is absent if g i m
is far above Q, but can otherwise have a sharp cut even for an
active dyadic block. In the present application it is always
absent for the 3-case when T^(4/7-100δ)>2Q. To include shells
where that inequality fails, **take a smooth lower cutoff**
zero at q<=Q and one at q>=2Q on both sides for the calculation.
The complementary interval (Q,2Q) has O(X L) Hermitian energy
per shell by the ordinary additive large sieve and the estimates
of BlueMirrorAssembly (or can simply be left separate). This is
an energy reduction: use Cauchy for the sum of the two parts;
no mixed signed term is inferred from a one-sided estimate.
More explicitly the spacing on (Q,2Q) alone costs O(X L).
After averaging in the shell, the direct rational bound is
O(X L) as well: reduced points a/q in the shell satisfy
a<=O(T Q/X) and there are O(T Q^2/X) such points, each of weight
O(1/phi(q)); summing squared weights uses the bounded mean of
(q/phi(q))^2. Integrating the kernel square via the usual dual
large sieve gives (X/T)(X+Q^2) O(T/X)=O(X L).
Off-shell tails are negligible by the kernel cutoff.

For the inner divisor p of b_q (here p is not necessarily prime),
the only remaining nonsmooth analytic cutoff is log_+(3X/(q p)).
As a function of log(q p) on the relevant polynomial domain,
extend it compactly with bounded variation of its first derivative
up to log powers, including a smooth extension at the far left.
Its Fourier l1 tail past B0^ξ is O(B0^(-ξ) log^O(1) X), by two
integrations by parts in the sense of measures. The preceding
near-critical DI bound pays this tail if δ is small relative to ξ.
The smooth denominator profiles and the scaled Poisson weights
may likewise be Fourier-separated in log coordinates with
arbitrarily rapid harmonic tails. The retained modes produce
scaled derivatives in c,d costing at most B0^(2ξ) per derivative,
including harmless constants and logs. Twists of the remaining
variables belong in the coefficients.

The coprimality of the free d with g m p can be inverted over
h|g m p. For h>B0^(2ξ) use the near-critical DI bound with h|d
as an individual coefficient restriction. In the exterior harmonic
sum over p<=3X and m, g m<=B0^(102δ), the total cost is
    sum_{p<=3X} (1/p) sum_{h|g m p, h>B0^(2ξ)} 1
        << B0^(-ξ+o(1)).
Indeed h/(h,g m)|p is >B0^ξ; sum first over this divisor of p
and use its harmonic density and the divisor count of g m.
The same applies to c. Other individual restrictions remain on
the spectator coefficients. For h<=B0^(2ξ) put d=h d1, moving h
into r; similarly for c. The lengths in (2) now change by O(ξ)
in exponents, and the aggregate divisor cost for these small
divisors at fixed g,m,p is subpower. Smooth partitions in r,s,n
can be inserted equal to 1 on the actual supports, with n split
dyadically if needed. The derivative condition in Theorem 2.3
holds with ε0=O(ξ) since C,D are bounded away from zero;
the other variables are smooth dummy cutoffs. Thus (2) still
saves a fixed power by choosing ξ small first. This completes
the asserted reduction. It gives no saving on the listed residual
shapes and does not replace the 4/7 theorem in their presence.
