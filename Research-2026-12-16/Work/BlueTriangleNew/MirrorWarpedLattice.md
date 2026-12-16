# RMS obstruction for the signed Gamma sum on an entire interval of integer centers

Paper extension of MirrorSignedLattice (MSL) and MovingLatticeFormFactor
(MLF). The objects below are general simple point sets, not zeta zeros.
In particular we do NOT estimate the arithmetic triangle from below.
The aim is to distinguish a pointwise spike from a square-mean one.

There is one simple positive set A with MLF properties 1-4 and the
global linear cancellation (1) of MSL for which, writing A*=A union -A
and B_X as in MSL, the actual full signed Gamma square
  R(X)=sum_{t,u in A*, |t|,|u|<=X} B_X(t,u)
satisfies, along infinitely many integers Y,
  ( (1/Y) sum_{X integer, Y<=X<=2Y} |R(X)|^2 )^(1/2)
      >> (log Y/loglog Y)^(5/2).                                  (1)
The same construction can retain the pointwise conclusion of MSL,
using alternate selected groups for the two conclusions. Thus even
an RMS improvement by a fixed power of log below exponent 5/2 on
this square requires more than these statistics. The upper theorem
in MirrorSparseMoments concerns the different, genuine arithmetic
sum, not R. No fixed-prime terms of Landau's formula are asserted.

## Warped grid

Use the same n, j and selected shells T=2^k of MSL, k in [n,2n],
Y=2^j. Then T^10=o(Y) and the next group starts above 2Y. For a
fine block of length H comparable to k^12 with midpoint b put
  phi(t)=t log(t Y/(2T))-t,     h_b=2 pi/phi'(b).
The mesh is comparable to 1/(k log k) and
  phi'(b)=j log 2 + log(b/(2T)).
In each block choose consecutive sites on the grid
  phi(b)+phi'(b)(t-b) = 0 mod 2 pi
leaving room for a displacement of h_b/2 to the right, as in MSL.
The number of sites remains H/h_b+O(1). Sample a fixed-size
circular projection subset exactly as there. A subsequent choice of
sign sigma=+1 or -1 leaves the entire subset fixed or shifts it
by h_b/2 respectively. Uniformly on its sites,
  exp(i phi(t)) = sigma + O(k^24/T).                              (2)
This is Taylor's theorem with phi''(t)=1/t.

All estimates of MLF for properties 1-3 are per fine block and
use only the mesh size comparison, the divergence of 1/(k h_b),
and the fixed endpoint counts. Thus they hold simultaneously
for every choice of the signs, exactly as in MSL. For property 4,
within a selected fine block at frequency j log 2, the cosine
on gaps at most one is at least cos(log 2)>0 by the linear grid
identity. Cross-block small gaps still have the negligible boundary
cost in MLF; its triangular argument applies unchanged.

## Global linear cancellation for the allowed signs

Divide the selected shell at its fine-block boundary nearest 3T/2.
Only one common sign per half-shell will be used. For every one of
the four sign choices, and every prefix of complete blocks, the
expected linear sum at 1<=s<=k^2 is O(T/k^4), uniformly. Indeed
its expected contribution on a block is bounded by the modulus of
a geometric sum, hence O(k^7) if
    dist(s/phi'(b), integers) >= k^(-7).
These good blocks together cost O(T/k^5). At the other midpoints
the nearest integer m is positive since s>=1. Necessarily m=O(k),
and |s-m phi'(b)| << k^(-6) log k. Since the derivative of m phi'(b)
is m/b, the exceptional midpoints for this m are in an interval
of length O(T k^(-6) log k/m). Adding one fine block at either
edge, summing over m, and using O(k) points per unit on average
on whole blocks, yields O(T k^(-5) log^2 k + k^14)=O(T/k^4).

For each of the four fixed sign choices use independence of the
subsets on different blocks and the bounded-variable estimate
and T^(-2) grid of MLF's last section. A finite union bound suffices:
almost surely the linear estimate holds for all large shells
regardless of how the two signs are chosen afterwards. Unselected
shells use the independent random translation convention of MSL.
This proves its global linear estimate for the whole set. Fix a
realization with all these properties.

## Sign projection

At one selected group independently choose uniform signs for both
halves of each shell. For each integer X in [Y,2Y] every selected
ordinate of the group is below X, and all other ordinates entering
R(X) are already fixed. Let C_T(X) be the expectation of R(X)
times the product of the two signs belonging to shell T. These
products are orthonormal, so
               E |R(X)|^2 >= sum_T |C_T(X)|^2.                    (3)
Only pairs with one absolute ordinate in each half of shell T
enter C_T. We show that every such shell gives
           (1/Y) sum_{Y<=X<=2Y} |C_T(X)|^2 >> k^4.                (4)

Let w be nonnegative smooth compactly supported in (1,2), identically
one on [1.3,1.7]. Test C_T by w(X/Y) exp(-2i T X/Y) in the normalized
average over integer X. For t,u positive in opposite halves write
v=t+u, so 2T<=v<=4T. The factor X^(iv) gives the oscillatory average
  Y^(iv) int w(x) exp(i[v log x-2T x]) dx + O(T/Y)
by the elementary Riemann sum estimate. The integral equals
  w(v/(2T)) sqrt(2 pi v)/(2T)
     exp(i[v log(v/(2T))-v-pi/4]) + O(T^(-3/2)).
This standard one-dimensional stationary phase is uniform in v/T
in [2,4]: with z=v/(2T), make the smooth increasing change
  y=sign(x-z) sqrt(2[x/z-1-log(x/z)]).
Then dx/dy=z at zero, the phase is a constant minus v y^2/2,
and the transformed smooth amplitudes have uniformly bounded
compact support and derivatives. Fourier inversion of the Gaussian
(with a positive damping tending to zero) gives the displayed
error by |exp(i xi^2/(2v))-1|<=xi^2/(2v) integrated against the
rapidly decaying Fourier transform of that amplitude.

Thus by Stirling the entire positive-positive tested kernel is
  - pi/(T v) w(v/(2T)) exp(i[phi(t)+phi(u)])
       + O(T^(-3)+T^(-1/2)/Y).                                  (5)
Indeed its phase before the test, apart from X^(iv), is
t log t+u log u-v log v-3 pi/4 and its amplitude sqrt(2 pi)v^(-3/2).
The negative-negative pairs have no stationary point in this test,
so cost O(T^(-5/2)+T^(-1/2)/Y) each by one integration by parts.
The opposite signs cost exponentially little by Stirling.

Multiply (5) by the two signs. Equation (2) makes the leading
phase equal to 1 up to O(k^24/T); the real leading terms are all
nonpositive after the overall minus sign. For t in [1.25T,1.4T]
and u in [1.6T,1.75T] the weight is one. There are >>T^2 k^2
such ordered pairs uniformly in the shifts by the count law.
The stated errors on all O(T^2 k^2) pairs are o(k^2). Consequently
the tested coefficient has absolute value >> k^2, proving (4)
by Cauchy-Schwarz, with no supposition about other shells.

Average (3) over integer X and sum (4) over k to obtain an
expectation >> n^5. Choose a realization of the finitely many signs
attaining at least that value. Later groups cannot change these
truncated sums. Repeat to obtain (1) with a single set. Alternating
groups with MSL's independent packet construction is legitimate:
the selected-group argument in either proof conditions on arbitrary
earlier choices, and the required almost sure block properties hold
simultaneously on the two subsequences.

