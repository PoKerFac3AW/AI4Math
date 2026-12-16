# The complete signed determinant window against a 211 (or arbitrary) side

Paper theorem. Use the actual continuous reflected integral and
notation of BlueMirrorAssembly, not an averaged ratio or an
assumption on a positive energy. This extends VaughanMirrorSigned211
by paying simultaneously for ALL determinant indices and ALL gcds
in a new, asymmetric range. There is no sum over thin determinant
sets. The argument in this note after the original representation
does not require RH.

Fix T>=X^.91 on a doubled middle shell, H=X/T. Use intervals of
denominators q~A=T^a and q'~B=T^b with
     .4<=a<=b<=.61,   m=a+b-1>=0,
     11a+4b<8,   7a+4b<6,   3a+4b<4,   a+(5/2)b<2.                   (1)
All strict inequalities have a fixed positive margin. On q use
the original b_q restricted to any interval; on q' allow ANY
additional bounded weight, including the exact indicator of an
arithmetic shape. Take lcm(q,q')>X, or >X L^.05. Then the full
signed contribution of this box to (1) of BlueMirrorAssembly has
modulus O(X^(1-ρ)) for some ρ>0 depending only on the margins.
One may impose q<q' or q>q' as well. Fixed constant factors in
the lengths do not matter, including when AB is slightly above X
and the joint lcm cutoff is active. The same proof permits m=0
with such constant factors; empty boxes need no estimate.

For b=4/7 the first condition says a<40/77=.519480..., and the
other three strict inequalities have slack there. Thus all the way
up to that fixed-margin threshold the first side need not have
any shape restriction. At b=.573 one can still take a=.518.
In particular the second side may be a genuine balanced 211
or 22 plus a small cofactor pushing its size beyond 4/7, while
the first side may range from below to ABOVE T^.5. At T=X^.98
both can be well above sqrt(X L). This is not a result for two
simultaneously equal 4/7 sides. The key saving is for the actual
cross term; enlarging a positive-energy square would not justify it.

## 1. Exact common-residue transformation for all g

Write q=g i, q'=g j, (i,j)=1. Only squarefree g coprime to i j
is needed. Put I=A/g, J=B/g. Since lcm=g i j>X,
      g << AB/X <= T^m,    I,J >> T^(.4-m).
With numerator representatives u,u' set k=u j-u' i. Distinct
primitive fractions give k!=0, and the support forces
        1<=|k|<=K=C L³ AB/(g X)                                 (2)
for an absolute C. In particular |k|<min(i,j). This implies that
once u is in 1,...,g i-1, the integral representative u' is
automatically in 1,...,g j-1. Primitivity away from g is exactly
(k,i j)=1.

As in VaughanMirrorSigned211, put t=X(alpha-u/(g i)), so
|t|<<L³ and the second kernel is evaluated at
(t+X k/(g i j))/X. Expand the periodized weight
H W0(H(u/(g i)+t/X)) into h Fourier modes. Its coefficients
are What0(h/H) e(h t/X); take |h|<=H X^s at negligible cost,
where s>0 is sufficiently small. The phase including the original
mirror factor is now e_(g i)((X+h)u). At this point all g lifts
of a residue modulo i are present in the Fourier expression.

Expand the two remaining primitive tests by d|g,d|u and e|g,e|u'
with weights μ(d)μ(e). Write
      r=(d,e),  d0=d/r,  e0=e/r,  c=g/[d,e],
      k=r κ,    u=d z,   u'=e z'.
Unless r|k the term is empty. Now d0 j z-e0 i z'=κ and
(d0 j,e0 i)=1. The variable z runs exactly over one class
modulo e0 i, lifted c times modulo c e0 i, since (κ,i)=1
and i>1 exclude the zero class. Thus the lift sum vanishes
unless c|X+h. When it does not vanish its value is
             c e_(e0 i)( M inv(d0 j) ),
             M=((X+h)/c) κ.                                    (3)
All restrictions on i,j are the original (g,i j)=(i,j)=1
and (κ,i j)=1. There is no assumption of uniformity of X
modulo g. In particular we may simply bound c by g after this
exact transformation.

After d alpha=dt/X, the two kernels and b weights have prefactor
X/(A B), up to subpower factors. Their remaining smooth
weights have log-power scaled derivatives in i/I and j/J,
uniformly in k,h,t, as explained in VaughanMirrorSigned211.
The number of h,k pairs is bounded by
             Z << X^(2s) T^m/g                                  (4)
on nonempty boxes (increase X for fixed s). The weights are
bounded independently up to subpower costs; any missing h,k
may have zero coefficient. In particular M is a nonzero integer.
The weight c, outer divisors and t integration can be restored
at the end. We aim at a power saving relative to I J for the
sum on i,j,h,k for fixed g,d,e, with (3) stripped of c.

## 2. Split the first Mobius weight only

Open b_(g i) by its defining harmonic sum, keeping its inner
variable n fixed at cost 1/n. After constants and the normalization
the dependence on i is
        μ(i) 1_{(i,g n)=1} (I/i) log_+(3X/(g i n)).
The original restriction (g,n)=1 is fixed. Choose small λ>0
in terms of all margins, then s sufficiently small in terms of λ.
Put γ=log_T g and z0=m-γ+λ, so z0>=λ/2 for large X. Expand
μ(i) by the exact short-factor identity of VaughanMirrorFourSevenths
section 1, with short cutoff T^(λ/10) and sufficiently many
fixed factors (for instance ceil(20/λ)). Split each variable
into doubled intervals. Each subproduct has subpower representation
multiplicity, and the total number of boxes is subpower. The
interval at 1 can be made a singleton. Use lower lengths for
exponents, up to fixed factors. Either

 * a subproduct v~V has T^z0<=V<=T^((a-γ)/2); or
 * a free variable has complementary product t0<<T^z0.

Indeed 2 z0<(a-γ)/2 with fixed slack by 3a+4b<4. If a variable
exceeds the square root of I it is free, and its complement has
size at most sqrt(I) up to constants. Use that complement if it
reaches T^z0; otherwise use the second alternative. If every
variable is at most sqrt(I) either one works or we greedily
accumulate up to T^z0, ending at most at T^(2 z0). The total
product is comparable to I, so this is always possible.

## 3. Common j second moment in the factored case

Write i=v w, w~W=I/V. No squarefreeness of v w is assumed after
the expansion. The multiplicity and coefficients of v,w are
bounded by X^o(1). Cauchy in w,j costs W J times subpower in the
square. The arbitrary j weight has been removed. In the expanded
square, two triples (v,k,h), (v',k',h') have
  p=(v,v'), v1=v/p, v2=v'/p,
  Q0=e0 w p v1 v2,    D=M v2-M' v1.
The j sum is an interval sum of e_(Q0)(D inv(d0 j)) on units
with the additional exclusions (j,g κ κ')=1. Indeed d0 is
coprime to Q0, by squarefreeness of g, (g,i)=1 and (d0,e0)=1.
The joint lcm and ordering tests intersect into an interval on j
once w,v,v' are fixed. The smooth factors above are removed by
partial summation in j at log-power cost, using interval-uniform
bounds. There is no need to Fourier-separate a hard cutoff.

D=0 forces k v'=k' v, h=h', since
   |h| K V << X^(2s) T^(m+(a-γ)/2)/g = o(X).
The number of pairs of triples here is O(X^o(1) V Z) with Z
taken as the upper bound in (4): as in VaughanMirrorSigned211,
at fixed k,v there are O((k,v)) possible v', each forcing k',
and the gcd averages over v at divisor cost.

For D!=0 open the extra exclusions by divisors, suppressing
nonunits. The complete periods and the incomplete remainder
of the inverse sum respectively cost, up to subpower factors,
              J (D,Q0)/Q0,    sqrt(Q0 (D,Q0)).
This is the usual Ramanujan sum and the Weil bound with interval
completion (VaughanMirrorSigned211 section 2). For the former
use (D,Q0)/Q0<=(D,w)/w. For the latter use
  sqrt(Q0 (D,Q0)) << e0 sqrt(W) V
                       sqrt((D,w)(M,v)(M',v')).
This follows by splitting off e0,p,w and using (v1,v2)=1.
Average over w first (D!=0), then separately over v and v'
at fixed h,k,h',k' with M,M' nonzero. Each gcd has bounded
mean up to a divisor factor, since each integer being tested
is of polynomial size. Consequently the squared bound relative
to (I J)^2, after the outer Cauchy, is
          X^o(1) ( Z/V + Z²/W + Z² e0 sqrt(I V)/J ).              (5)
It pays to retain g through this estimate. With z=log_T V,
the three exponents apart from the arbitrarily small s costs
are at most
   m-γ-z <= -λ,
   2m-γ-a+z <= 2m-a/2-3γ/2,
   2m-γ/2+(a+z)/2-b <= 2m+3a/4-b-3γ/4,
using e0<=g. The last two are strictly negative by
3a+4b<4 and 11a+4b<8. This proves the needed power saving.

## 4. A long free slot, and assembly

Write i=t0 n0 with n0 the free integer and t0<<T^z0. Reciprocity
in (3) gives the inverse phase
             e_(d0 j)(-M inv(e0 t0 n0))
times e(M/(d0 j e0 i)). The latter argument equals
      (X+h) k/(g i j),
of size O(L³), so has only log-power variation in n0 on the
box. All other smooth factors and the logarithm have the same
property, and interval, ordering and lcm cutoffs stay intervals.
The exclusions from g,n,κ on n0 can be expanded in divisors,
costing X^o(1); leave (n0,d0 j)=1 inside the inverse sum.
The complete and incomplete periods in n0 cost at most
   X^o(1) [ (I/t0) (M,j)/j + d0 sqrt(j (M,j)) ].
Indeed (M,d0 j)/(d0 j)<=(M,j)/j, and the incomplete bound
uses (M,d0 j)<=d0 (M,j). Restriction to an additional multiple
only shortens the interval and preserves the gcd bounds when
the multiplier is invertible, otherwise it contributes nothing.
Average over j using M!=0, then sum the complementary tuples
with their subpower multiplicity. The relative bound is
            X^o(1) Z (1/J+T^z0 g sqrt(J)/I).
Apart from s costs the exponents are
          a-1,      2m+λ+b/2-a-γ/2
respectively. The latter is a+(5/2)b-2+λ-γ/2, strictly negative
by (1). This completes the second case.

Finally the normalization X/(A B), c<=g and I J=A B/g²
give X/g before the power saving. Summing the harmonic cost in
g, divisor choices, inner harmonic variable, Fourier tails and
dyadic boxes preserves a power saving. The higher smoothness
required by the |h|<=H X^s truncation is fixed after the margins
are chosen. All estimates sum the genuine k window at once.

For clarity the 7a+4b<6 test in (1) is redundant in the displayed
domain: 11a+4b<8 and 3a+4b<4 imply it by averaging. It is shown
to distinguish the two-small-factor greedy test from the more
restrictive equal-free-pair test; the former alone is insufficient.
