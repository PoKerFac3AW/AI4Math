# Four-bin fractional moments for the mixed first cell

This is a paper refinement of BlueMirrorHybrid, retaining all the
hypotheses on the actual masks and dyadic cuts in that note, but
replacing its (1) by
     
     Y >= X^epsilon,   G U^3 <= X^(1-epsilon) Y^(1/4).           (1)

Here 0<epsilon<1/20 is fixed. In particular a<u is retained.
The contribution is O_{epsilon,H0}(X/log^H0 X) for every fixed H0.
This notation denotes a bound on signed sums, not on individual
absolute summands. It is not the complete triangle.

## 1. Reduction

Take kappa=epsilon/100, and retain the large s and low conductor
arguments of BlueMirrorHybrid §§1,3, unchanged: they need only
GU^3 <= XY X^(-epsilon), Y<=2U, U>=X^epsilon up to constants.
Thus s0<=X^kappa and R=lambda Z/D0>X^(4 kappa), where lambda|s0,
Z=U/h. Set M=W0 T1 as there. In particular
     
     M >> s0 X/(Gh log^2 X),
     M Y^(1/4) >> R^3 X^(epsilon-2 kappa)/log^2 X.               (2)

Use the same bounded finite Mobius expansion, coprimality tests
and separated sharp endpoint integrals as in §4 of that note.
If Y>=sqrt(R), its §4 applies directly: H^2<=R X^(2 kappa)
for H=X^kappa max(1,R/Y). If a free slot has length >=H, the
same proof works regardless of Y as it does not require H^2<<R
in this case. Hence assume Y<sqrt(R) and no such slot. All slots
have length at most R: the truncated slots have length <=X^(kappa/2)
and H<=R. Dyadic parameters are taken >=1, absorbing fixed factors.

## 2. Moment budget

Use base-R logarithms y=log_R Y, S=log_R M, m=floor(1/y)>=2.
Then m=O_epsilon(1), 1/m<=3y/2 and Y^m<=R. For the first numerator
polynomial divided by Y the normalized 2m norm is
     
     << X^o(1) /sqrt(Y).

Indeed for each d and r the numerator coefficients, including
the genuine reciprocal phase and local intervals, are fixed
independently of the character. Extend the nonnegative moment to
all characters modulo r. Orthogonality counts equal products modulo
r of m indices in the range O(Y), with multiplicity X^o(1) for
each product and only O_m(1) translates since Y^m<=R and r~R.
Normalization of the measure is by R^2 in the sum over r and
characters, and by dyadic averages in the Mellin variables. The
measure has mass O(1). This argument does not untwist the first
numerator and makes no character-phase independence assumption.

For a subproduct of arithmetic slots of combined length R^b,
allowing bounded repetitions, the normalized second norm of the
polynomial divided by its length is at most

     X^o(1) R^(-b/2) R^((b-2)_+/2).

This is just the ordinary primitive multiplicative large sieve at
each fixed pair of Mellin frequencies, with divisor-bounded
convolution coefficients. As in §4 the imprimitive exclusions left
after fixing d are independent of z1, and z1-coprimality is included
in the character. Use one common character orientation for w and
the second frequency index (both occur multiplicatively in the
same Gauss phase). Neither the phase of the first numerator nor
the z-dependent endpoints are inserted into the arithmetic slots.

Thus use a collection of subproducts indexed by j, each with
nonnegative weight w_j, such that every slot occurs with weighted
multiplicity 1 and sum w_j=2-1/m. Holder with reciprocal exponents
1/(2m), w_j/2, and the outer factor <=1/sqrt(R) after summing d
as in BlueMirrorHybrid (5), gives the bound

     X^o(1) [R^(3+E)/(M Y)]^(1/2),
     E=sum_j w_j (b_j-2)_+.                                    (3)

## 3. Packing

Merge any two groups whose exponents add up to at most 1 until
no such pair remains. All groups now have exponents in [0,1].

If at most four groups remain, pad with empty groups to four. Use
all six pairs with equal weight (2-3/m)/6 and the four triples
with equal weight (2/m)/4. Each group occurs with total weight
1. Pairs incur no excess. For S>=3 the four triple excesses sum
to 3S-8, since each omitted group has exponent at most 1. For
S<=3 increase exponents to sum 3 while retaining the cap 1;
monotonicity gives total excess at most 1. Hence

     E <= 1/(2m) + (S-3)_+.

If at least five remain, take the two smallest groups together as
B of exponent b, and the rest as C of exponent c=S-b. Then
1<b<=2S/5 and b<=2. Use C with weight 1, B with weight 1-2/m
and B squared with weight 1/m. Consequently

     E=(c-2)_+ + (2b-2)/m.

For c>=2 this is at most S-3 since m>=2. For c<2 it is at most
(.8 S-2)/m, again at most 1/(2m)+(S-3)_+.

In both cases E<=3y/4+(S-3)_+. If S>=3, (3) saves Y^(1/8)
before subpower losses. If S<3, (2) pays the bound through
R^(3+E)/(M Y)<=R^3/(M Y^(1/4)). This proves the asserted
power saving in the large conductor sum; the harmonic and fixed
divisor costs are absorbed as in BlueMirrorHybrid. The remaining
low conductor estimate is logarithmic as stated there.

