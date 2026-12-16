# Seven-twelfths sampled upper-band corollary

Paper under ordinary RH. Use the sharp S, tapered P, L,t and
sampling conventions of MirrorThreeFifths. By ActualWeylPeakTest
section 4 and MirrorWeylFourth section 2, for every fixed eps>0
on the entire original middle support,
   int_{|P|>X^(19/24+eps)} |P(alpha)|^2/|alpha| <<_eps X L^2.        (1)
Include the reflected arc by conjugation. This uses the recent
Maynard-Pandey-Radziwill estimate arXiv:2608.14777 and the
fixed-modulus estimate arXiv:2507.08296 as in that interface.

Then EVERY conclusion of MirrorThreeFifths holds for
                              7/12 < r < 1.
In detail: for A=X^(r-1), let
 V(N)=exp(N/X) int_{|alpha|<A} P(alpha)^2 e(N alpha)/(1-t e(-alpha)).
For U>=exp(C L^(2/3)(log L)^(1/3)), u integer in (U,2U],
N_u=floor(XU/u), the RMS of S(N_u)-V(N_u) is O_r(X L^2).
The same bound holds individually outside a proportion O_{r,B}(L^-B)
for any fixed B>0, choosing C sufficiently large in terms of r,B.
For U>=X^eta with fixed eta>0, or for the entire integer interval
[X/2,X] instead of reciprocal sampling, the exceptional proportion
can be taken O(X^-c) for some c>0. No conclusion about the
remaining V at a prescribed center is asserted.

Proof. Keep the deterministic taper and |alpha|>=1/L^2 bounds.
On A<=|alpha|<=1/L^2 first discard the large values by (1).
On the rest let G=P^2/(1-t e(-alpha)), extended by zero elsewhere.
By the RH energy estimate ||G||_1<<X L^3, while
 ||G||_2^2 << X^(19/12+2eps) A^(-1) X L^3
           = X^(3-(r-7/12)+2eps) L^3.
Take 2eps<r-7/12, use MirrorThreeFifths (2), round once, and
apply Markov exactly as in that file's section 4. This argument
works for any measurable subset of the discarded upper band fixed
independently of the sampled center, with uniform constants; the
exceptional set may depend on that subset. More generally any
peak exponent c in place of 19/24 gives r>2c-1.

