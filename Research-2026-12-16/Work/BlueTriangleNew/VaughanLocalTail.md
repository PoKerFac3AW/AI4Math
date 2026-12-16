# Every dyadic y block below the sampling length

This strengthens the complementary-divisor estimate of VaughanExtremeTail.
For y=n/r, z=lambda*1 as there, K fixed, L=log K, any Y>=1,
one has unconditionally
  sum_{Y<y<=2Y} |z(y)|^2 / y << 1/L.                                   (1)
When 2Y<=U0^2 the sharper right side (1+log_+(2Y/U0))/L^2 works.
Always exclude y=1. In particular by sections 2-3 of VaughanExtremeTail,
under ordinary RH every individual y block up to M of the actual term
 -sum_{ry=n, y>1} c(y) z(y) Lambda(r),   |c(y)|<=1,
has E<<K L, even for multipliers varying arbitrarily inside its block.
The same applies to a truncated final block y<=M. To identify it with a
block of T take V small enough that r>V on the chosen block, for example
V<inf(supp b) K/M. These statements are for b supported strictly inside
(0,1); cutting the support at 2 changes the threshold K/X to 2K/X.

## 1. Uniform Selberg weight moment including its seam

For W=U0 or U1 put
 Z_W(y)=sum_{d|y} mu(d) log_+(W/d).
Then D z=Z_U1-Z_U0, D=log(U1/U0) comparable to L.
For Y>=W^2, opening the square and replacing counts by their lengths
gives sum_{Y<y<=2Y} Z_W(y)^2 << Y log(2W)+W^2.
Indeed sum_{d<=W} log(W/d)<<W, and the quadratic form of these
signed coefficients is O(log(2W)) by the proof of VaughanSharpEnergy
section 3, using one unnormalized endpoint instead of the difference.

For Y<=W^2 and y>1 use instead
 Z_W(y)=Lambda(y)+A_W(y),
 A_W(y)=sum_{m|y} mu(y/m) log_+(y/(W m)).
The Lambda term costs O(L) in squared reciprocal norm over the interval
by Chebyshev (and cancels from D z when both endpoints use this formula).
We claim
  sum_{Y<y<=2Y} A_W(y)^2/y << 1+log_+(2Y/W).                            (2)
For R=2Y/W<=1 it vanishes. Otherwise repeat section 1 of
VaughanExtremeTail with m=g a,m'=g b,(a,b)=1,y=gabd, but restricting
to Y<y<=2Y. The density integral has the same integrand, with U0
replaced by W and t now restricted to [log(Y/W),log(2Y/W)] intersected
with [0,infinity). The uniform bound for H(exp(t)/g) proved there
shows that it costs O(1+log R).

The important change at Y comparable with W^2 is the sharper error.
For q>=1 put h(q)=sum_{k|q} k^(-1/2). The error in the squarefree
density formula at Z is O(sqrt(Z) h(q)): in the expansion first fix
the inclusion-exclusion divisor k|q, then sum the square divisors
l^2 with (l,q)=1 up to Z/k, estimating summed floor errors and the
infinite-series tail by O(sqrt(Z/k)) each, also valid for k>Z.
Partial summation on d in (Y/(gab),2Y/(gab)] bounds the integrated
reciprocal-weight error by
 O(sqrt(gab/Y) h(ab) log(R/(ga)) log(R/(gb)))
when ga,gb<=R. Both logarithms are positive parts before taking
their endpoint maxima, and their product is nondecreasing.
Multiply by 1/(gab), use h(ab)<=h(a)h(b), and sum. The bound
 sum_{a<=Z} h(a) log(Z/a)/sqrt(a) << sqrt(Z)
follows by expanding h and summing k^(-3/2). Thus the full error is
 O(Y^(-1/2) sum_{g<=R} g^(-1/2) (R/g)) = O(sqrt(Y)/W) = O(1).
This proves (2) without any unaccounted log losses at Y=W^2.
Combining both endpoint bounds gives (1) and its stronger version.

## 2. What is and is not left for neighboring blocks

For Y<=M the normalized physical energy of a single block is at most
 K L^2 sum_{Y<y<=min(2Y,M)} |z(y)|^2/y << K L
by (1) and the zero sampling and transfer in VaughanExtremeTail.
For the whole collection of dyadic y blocks up to M that same argument
gives O(K L^2), not O(K L), since the sum of the squared reciprocal
norms is O(1). Thus multiplying two specified blocks costs O(K L)
by Cauchy, but this is NOT an estimate for all such pairs combined.
An improvement has to retain cross-scale or zero-phase information.
No Lean verification of the analytic estimates is claimed.
