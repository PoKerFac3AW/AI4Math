# Local CRT: removing the common-colour branch without a ratio conjecture

Paper theorem. Use AH_NewObservable.LocalCRT (1) with the ordinary
smooth averaged Vaughan factors of NearFull, the actual two colour
profiles, and the common extension of FullEquality. Assume that at
high ordinates all zeros are on the line and their consecutive gaps
are ≫1/log t, as in AH_RoughGap_Ratio. No GRH is needed.

The entire FIRST term of LocalCRT (1), summed with the actual
r∤ka'c'lA restrictions and both signs of height, satisfies

    limsup_{T→∞} |C_first| ≪ δ.                                    (A)

Moreover the piece r|y artificially included if the SECOND term is
extended to all y, and the principal-character term of LocalCRT (2),
are o_δ(1). The order of limits is T→∞ first. The second term with
unrestricted y and the nonprincipal part of (2) are NOT estimated
by (A). In particular this is not an estimate for the whole high
conductor contribution.

## 1. Undoing the outer transforms, including their exclusions

Keep the common smooth height truncation T^.8≲|t|≲T^1.01. As in
LocalCRT §2 the stationary cutoffs on the two outer transformed
indices k,l can be withdrawn at arbitrary power accuracy, also for
the displayed divisibility filters: the absolute integration by parts
bounds are summable before imposing those filters. Restore signed
integer frequencies. At fixed r the filter r∤k takes the x comb to

     Σ_{u≥1} δ_u − r^−1 Σ_{u≥1} δ_{u/r},

and likewise for l on x'. Positivity here is from the original
extension. Put x=u/r^i, x'=w/r^j, i,j∈{0,1}, with corresponding
coefficients (−1)^(i+j)r^−i−j. The factor r∤a'c'A is retained.

In the first term put y=rn, y'=b. Write
    U=pac u n,   V=a'c'w b.
Then the two original full products are r^(1−i)U and r^(1−j)V.
After separating their square roots and phases, the measure on r is
    (−1)^(i+j) r^(−1−(i+j)/2) r^(it(i−j)).
What remains is (UV)^−1/2 (U/V)^−it, the two μ pairs and the original
smooth log weights, including the short prime p. There is no extra
power of r from sampling the y multiples.

Here and throughout, at each fixed r and fixed δ, all residual smooth
amplitudes have bounded derivatives on a fixed compact box in the log
coordinates, uniformly in r. Individual compact extensions equal to one
on the possible supports may be attached to each integer leaf. This
includes the scale-shifted arguments of the original smooth cutoffs.
The two t-polynomials before multiplying the r measure have bounded
normalized L² norms on each height block after separation into individual
modulations. Indeed pair μ(a) with u and μ(c) with n, and on the other
side pair μ(a') with w and μ(c') with b. Each is a genuine ratio block
AH_RoughGap_Ratio (M) at g=1. Use Hölder with sixth moments and the
sixth moment of p from ordinary mean values (cubing has length ≤T^.45
and bounded ordering multiplicity; the p reciprocal mass is bounded).
For the side with two pairs fourth moments suffice. Independent log
modulation costs at most a fixed polynomial absorbed by smooth Fourier
decay. The height weights have summable dyadic costs.
Requiring r not to divide one of a,c,a',c' changes its ratio formula
by multiplying by (1−r^−s)^−1, with s the shifted μ variable in
Ratio §2. Along the whole shift Re s≥1/2, this is bounded and differs
from one by O(r^−1/2). The use of high heights and contour truncation
is just as there; r is much larger than p. Consequently all terms
i+j≥1 and the cost of removing r∤a'c'A from the i=j=0 term are
O_δ(Σ_r r^−3/2)+o_δ(1)=o_δ(1).

## 2. Common shift gives a full factor δ

In the remaining term set s=log_T U−2, d=log_T(V/U), β=log_T r.
All other log coordinates are denoted collectively by z. The smooth
test has the exact factor

    Σ_{r prime} r^−1 G(z,β) Dδ(s+β) Dδ(s+d+β),                      (B)

with G compact smooth, supported strictly in .35<β<.40 and with
derivatives independent of δ. In particular the normalized log y
in G equals β+log_T n. There is no r-dependent phase.
For each fixed δ, replace (B) by the integral in β against dβ/β.
The PNT and partial summation give o_δ(1) in every fixed C^m norm
in the ordinary log variables, including after substituting the
linear functions s,d. Such an error indeed costs o_δ(1) in the
signed average by the polynomial multiplier bounds of §1, not by
summing absolute coefficients of the long Dirichlet polynomials.

Write Dδ(x)=D(x/δ) as in the original smooth masks. Changing β to
−s+δv gives the integral as

    δ Fδ(z,s,d/δ),
    Fδ(z,s,h) = ∫ [G(z,−s+δv)/(−s+δv)] D(v) D(v+h) dv.

The quotient has smooth zero extension. The entire family Fδ on
these coordinates has fixed compact support and uniform bounds
for every derivative. For the Fourier mode exp(iω d/δ) the oscillation
(U/V)^−it simply changes to (U/V)^−i(t+ω/(δ log T)).
Thus there is no relative-modulation penalty growing like δ^−1.
The other Fourier modes in z,s cost fixed polynomials as before.
At fixed δ, for |ω|≤T^.1 the common translation preserves the
allowed enlarged height intervals in Ratio and in the p moment;
larger |ω| cost o_δ(1) by Schwartz decay against a crude polynomial
bound on all finite sums. Hence after taking the height limit one
retains the full prefactor δ with a uniform constant. This proves (A).

## 3. Two small corrections

In the second term with y=rn and y'=z'/r, the two products are
r^(1−i)pac u n and r^(−j)a'c'w z'. The comb weights and (r−1)^−1
give total absolute r weight O(r^(−3/2−(i+j)/2)). The phase in r
has modulus one and is common at each fixed t,r. The same ratio
blocks apply. Thus extending y to all integers here costs o_δ(1).
For the principal character of (2) the products instead have r
powers −i and −j, but (r−1)^−2 remains. The r weight is therefore
O(r^(−2−(i+j)/2)); the additional conditions r∤y z' now remove
Euler factors on the free leaves, multipliers 1−r^−s, also bounded.
This proves the two correction estimates.

For the unrestricted second term the two leading products are
pac u y and a'c'w z'. Neither contains the common β shift. It
would be incorrect to pull out δ there by the argument of §2.

