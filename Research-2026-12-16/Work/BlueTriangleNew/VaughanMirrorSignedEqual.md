# Equal-length denominators: use the lift congruence before the gcd sum

Paper supplement to VaughanMirrorSignedFull. Keep its exact signed
setup, T>=X^.91, ALL k, both lcm cut choices, and split g~G=T^γ.
Here the inequalities (1) of that note are replaced, not assumed.
At a=b=4/7 we obtain:

  * With both denominators in arbitrary intervals at that scale,
    every G>=T^(4/91+δ) is covered with a fixed power saving.
  * With an arbitrary bounded mask on the second denominator,
    the same holds for G>=T^(4/77+δ).
  * If after removing g the first i has a divisor V~T^(1/7),
    arbitrary bounded masks on both sides may be used on this
    set for G>=T^(1/35+δ). This is a condition on i, not on g i.

Here δ>0 is arbitrary fixed. The conclusions persist in small
fixed neighborhoods of a=b=4/7 depending on δ by the strict
inequalities below. No restriction on the size of the Fourier
lift variable relative to G is needed. This is NOT a solution
for g=1, or for two literal three-prime products whose prime
factors are all larger than every allowed g>1: such a family
can entirely miss this gcd sector. For a nonempty example take
T=X^.98, G~T^.05, i and j of size T^(4/7-.05), with i,j and g
pairwise coprime squarefree. We then have g i j>X and .05>4/91.
This equal-scale claim concerns the actual unmasked interval
of denominators, not a single formal Heath-Brown component.

## 1. Average the surviving lifts

Retain (2)-(5) of VaughanMirrorSignedFull, with γ denoting
log_T G instead of log_T g, immaterial up to absolute constants.
Let B0=ceil(H X^s), K=C L³ AB/(G X) with a sufficiently large
constant, and Z0=(2B0+1) K. At fixed g,d,e recall
       r=(d,e),  d0=d/r,  e0=e/r,  c=g/[d,e],
       g=r c d0 e0,   c|X+h.
Use Z_c=K count{ |h|<=B0 : c|X+h } in (5) instead of Z.
It is an upper bound on the actual pair count even if not all
k are multiples of r. The exceptional-triple count there is
also O(X^o(1) V Z_c), since h=h' and only the surviving h
are counted. In particular Z_c<=Z0<<X^(2s) T^m/G.

The prefactor after restoring c is X/g times c/g, not merely
X/g. For the first and second squared terms of (5) and the
long free case one can ignore this gain and use Z0 as before.
For the last term AFTER the square root, the extra factor to
average (relative to setting e0=1,c/g=1,Z=Z0) is
                 (c/g) sqrt(e0) Z_c/Z0.                          (6)
For arbitrary masks e0<=g, so its average over g~G, including
all d,e choices, is <=X^o(1) G^(-1/2). Indeed,
 (1/G) sum_{g~G} sum_{d,e|g} c Z_c/Z0
   << X^o(1)/(G (2B0+1)) sum_{|h|<=B0}
               sum_{c|X+h,c<=2G} c (2G/c)
   << X^o(1).
For each c|g there are only subpower many pairs, and X+h is
nonzero of size O(X). No pointwise replacement of the lift
count by B0/c was made. Dyadic and divisor costs and the
remaining h-independent bounds are uniform in this average.

For equal-size interval weights on both sides one can do better.
Orient EACH d,e term so that e0<=d0, whence e0<=sqrt(g).
This uses no conjectural symmetry of a mask. In the original
Fourier expression before collapse,
      e_(g i)((X+h)u)
        =e_(g j)((X+h)u') e((X+h)k/(g i j)).
The additional factor has only logarithmic scaled derivatives
and is harmless for every partial summation in that note. The
remaining tests are unchanged on interchanging sides, d and e
are swapped, and the determinant changes sign. Now perform the
same lift collapse on the chosen side. Both original denominator
intervals admit the required short-factor expansion, with the
roles chosen after d,e. Accordingly (6) averages to at most
X^o(1) G^(-3/4). The decision does not depend on i,j or the
Heath-Brown variables.

## 2. Exponents at the equal point

Here m=1/7. All strict tests use a small fixed λ compared to δ
and then s sufficiently small compared to λ. If the box is
nonempty, γ<=m+o(1) by g i j>X, so z0=m-γ+λ>=λ/2.
The greedy requirement 2z0<(a-γ)/2 is strict since its gap
is 3γ/2-2λ. For any selected z=log_T V in [z0,(a-γ)/2]
up to constant length factors, the first two exponents in (5)
are bounded by -λ and -3γ/2. The long free exponents in
section 4 of that note are a-1 and λ-γ/2. All save a power.

For the last term of (5) use the amplitude average (6) before
squaring its bound. Before this gain, omitting e0, the exponent
of the squared relative bound is
    2m-3γ/2+(a+z)/2-b <= 1/7-7γ/4.
With the general average this becomes 1/7-11γ/4 and with the
two-interval orientation 1/7-13γ/4. These give exactly the
first two assertions. For intervals at slightly different
exponents test both orientations separately; continuity gives
the claimed open neighborhood.

Finally, if V~T^(1/7) is present in i after g is removed,
choose one such divisor and keep the choice inside an arbitrary
(v,w) coefficient as in VaughanMirrorSigned211. There is no
need for the Mobius expansion or the greedy or long free tests.
One may even take separate bounded masks depending on g on each
side. The first two exponents in (5) are -γ and -1/7-γ.
The last is now 1/14-3γ/2 before the general amplitude average,
and 1/14-5γ/2 after squaring that gain. This proves the last
assertion. The saving in each case survives all harmonic and
dyadic costs in the original integral.
