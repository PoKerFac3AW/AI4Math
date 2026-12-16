# A fourth moment for the short carrier

Paper extension of MirrorShortCarrier retaining all second-side
interval restrictions as in MirrorDirectFirst. Let F=XY/(GU) as in
MirrorShortCarrier, and assume 1<=a<u. A power saving holds if
  F>=U² X^delta,    Y³>=U X^delta,    G² Y³>=F U X^delta.       (1)
For example take G=.285,U=.245,Y=.112,F=.582 in exponent notation:
.906>.827, .224<.245, .509<.582, .285+3*.245=1.020. These are first-side
scales; no special second denominator factorization is needed.

Use the proof of MirrorShortCarrier up to (2), retaining the coprime
samples. We instead have
 E² << X^o(1)/h² sqrt{(1+F l/(YT))(h²/D²+1/F)}.                 (2)
Here X^o(1) means an arbitrarily small fixed power with its own
constant. As before expand (d,tpa)=1 by b|d,tpa, pay tau(tpa)
by Cauchy, drop b|tpa, and set w=lcm(b,h). For each b bound the
second moment by the square root of the normalized fourth moment,
since the number of samples is O(YT/l). Pass the maximum over d
to dyadic tree nodes by Holder, at polylog cost.

On a node let S(x)=sum_{w|d} c_d e(X x/d), d~D, |c_d|<=1.
Write I for the enlarged sampling interval of length O(Y/T).
Then, summed over all nodes of each level,
  int_I |S(x)|^4 dx << X^o(1) (Y/T) [(D/w)²+(D/w)^4/F].        (3)
Indeed after expansion the integral per quadruple is at most
 C(Y/T) min(1, 1/(F |D/d1+D/d2-D/d3-D/d4|)).
The positive majorant allows joint summation over the nodes, since
each quadruple belongs to at most one node per level. Apply
Robert and Sargos, Three-dimensional exponential sums with monomials,
https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf
Theorem 2, (5.2), exponent -1, to the integers d_i/w comparable to
D/w. Dyadically sum the gap starting at 1/F. If the transformed
endpoints are not integers, use d in (D,2D] so the integer range
is (floor(D/w),2 floor(D/w)] with at most one additional endpoint.
Equivalently, separate the extra singleton from S by the elementary
fourth power inequality; bounded D/w is trivial. The same bound
for S' holds with factor O((X/D)^4) by rescaling its coefficients.
The sampling proof for (3) uses no sign condition on c_d.

Apply the sampling inequality to |S|^4 as in MirrorShortCarrier:
spacing >>l/T² contributes T²/l times (3); the derivative integral
is bounded by Holder with factor O(X/D), also after summing the
nodes. Multiply by l/(YT D^4) and take the square root.
Summing over b now gives (2), since sum_b 1/w << X^o(1)/h and
sum_b 1/w² << X^o(1)/h². In particular no maximum was taken over
a shifted high-frequency Mellin twist inside the sample integral.

Put H=X/(G U²)=FU^(-1)/Y, so H>=(U/Y)X^delta.
Before using (2), R>H is disposed of by the large-r bound of
MirrorLargeSpacing without replacing H:
   X^(1+o(1)) sqrt(1+R/H) sqrt(1+RU/Y)/R
    << X^(1+o(1)) sqrt(U/(YH)).
It is valid for the direct opening by using l|b,t, fixing d, using
the full m polynomial (not the reduced n1), absorbing r|t, and
taking b interval maxima by the tree as in MirrorDirectLater.
In detail, the polynomial norm after the large sieve is at most
 X^(1+o(1))/(D sqrt l) sqrt((1+R/H)(1+Y/T));
the sample count is O(YT/l), giving the stated result by Cauchy.
For R<=H use the long-repetition argument of MirrorDirectFirst when
J>=X^epsilon, epsilon=delta/10. In the remaining case insert (2)
in MirrorFirstMean (4). After factoring out X^(1+o(1))/(h l),
the square of what remains is at most
 C X^epsilon U/(R Y l)
   * (R/G+1/sqrt F) * (1+sqrt(F l/(Y R U))).
This follows using h>=1. Expanding and dropping helpful denominators
bounds it by
 C X^epsilon [ U/(GY) + U/(Y sqrt F)
                  + sqrt(F U)/(G Y^(3/2)) + sqrt(U)/Y^(3/2) ].
Each term in brackets is O(X^(-delta/2)) by (1), using Y<<U for
the first term. Harmonic summation of h,l completes the proof.

