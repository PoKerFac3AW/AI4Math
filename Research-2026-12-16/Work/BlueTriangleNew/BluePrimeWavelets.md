# A prime-supported sharpness test using reflected moment-canceling cells

Paper theorem under ordinary RH. This combines the Euler product
and left-line tests of BlueNearPrimeEuler and BlueLeftSharp.
It is NOT a counterexample for the real primes with their exact
von Mangoldt weights. The prime locations do not change.

Fix 0<delta<1/2 and ANY epsilon>0. There is a single Euler product
Z over the usual primes with positive Dirichlet coefficients and
Lambda_Z=Lambda+a, a supported only at primes, |a(p)|<<p^(-c) for some c>0,
having all of the following properties:

1. Z/zeta is holomorphic and nowhere zero in Re s>0, with both
   quotient and reciprocal of subpower growth on 1/2<=Re s<=2.
   In particular the zeros in the open right half-plane agree
   including multiplicities. We impose no functional equation.
2. F=-(log(Z/zeta))' is polynomially bounded in 0<=Re s<=2, and
   at sigma=1/2-delta satisfies
    int_{T<=|t|<=2T}|F(sigma+it)|^2 dt << T^(1+2 delta+epsilon).
   Thus arbitrarily small power relaxation of the stability norm
   in BlueEulerStability can fail even for prime perturbations,
   not just general Dirichlet coefficients.
3. For I in [1,M] of length 1<=b<=M,
      |sum_{n in I} a(n)| << sqrt(b) (1+log(M/b)).              (1)
4. For infinitely many X, with L=log X, l=log L, f=Lambda-1,
   both |S_{f+a}(X)| and |S_{f+a}(X)-S_f(X)| are
                     >> X L^3/l^2,                              (2)
   using the original sharp inclusive triangle of BlueEulerStability.

## 1. Physical cells and exact moment projection

Take 0<beta<1/4 so small that (1-beta)(2 delta+epsilon)>2 delta.
Use a sequence of integer X with X_next>=exp X, starting sufficiently
large. At each power of two h between X^(beta/2) and X^beta, take
disjoint consecutive integer cells I=[u,u+h) contained in
[.30X,.40X], with u a multiple of h. Pair each with the reflected
cell X-I. Write x_p=(p-u)/h for p in I and y_p=(X-p-u)/h for p
in X-I. On either side put mass log(p)/h at the indicated coordinate
for each prime in that cell. Retain the pair if both these
measures have cumulative distribution within O(L^-3) of Lebesgue
measure, with a fixed absolute constant in the retention test.

We verify that a proportion 1-o(1) of the pairs is retained,
uniformly in h. For each of O(L^4) grid prefixes of relative
mesh <=L^-4 use the ordinary RH window bound from
BlueMirrorAssembly (2) for an interval of its fixed integer
length w<=h at every starting point in the box. The total squared
error of the log-prime count relative to w is O(X h L^2):
for Lambda this is immediate, and removing higher prime powers costs
O(sqrt X h^2 L^3) by their count, overlap at most h and the
trivial bound h L per window. The latter is admissible since
h<=X^beta. The estimate holds for reversed windows by translation.
One cannot simply sample this bound every h points. Instead an
error >=h/L^3 at a cell boundary persists at size >=h/(2L^3)
over at least c h/L^4 adjacent starting integers by the pointwise
bound log X per endpoint. These neighborhoods are disjoint for
a fixed prefix. Hence at most O(X L^12/h^2) cells fail that test,
which remains o(X/h) after summing grid prefixes. Monotonicity
fills in the gaps, including rounding errors of order 1/h.
This proves the assertion.

On I take U(x)=6x^2-6x+1, on X-I take V(y)=20y^3-30y^2+12y-1.
Both have their zeroth and first moments zero on [0,1].
Subtract from each an affine function making these two moments
exactly zero in its own prime measure. The coefficients subtracted
are O(L^-3) by partial summation and the invertibility of the
limiting Gram matrix of 1,x. Write U0,V0 for the corrected functions.
For each pair make one packet b_I supported on these primes, with
  b_I(p)=L log(p)/(l sqrt h) times U0(x_p) or V0(y_p).
The sums of b_I(p) and p b_I(p) on EACH separate cell vanish exactly.
The total variation in the sense of sum of absolute coefficients
on a cell is O(L sqrt h/l).

The normalized cross energy of the pair, after dividing by
h L^2/l^2 in one orientation, is
  int_{x<=y} U0(x)V0(y) dmu_I(x) dmu_{X-I}(y)
      = int_0^1 (2y^3-3y^2+y) V(y) dy + O(L^-3)
      = 1/70 + O(L^-3).
Indeed partial summation on [0,y] is uniform even at an endpoint;
the displayed polynomial is the exact primitive of U. The true
inclusion p+p'<=X is exactly x_p<=y_p'. The I-I part of the
triangle vanishes by the zeroth moment, and the other self part
is empty. This is a fixed positive output on each reflected pair.

## 2. Selecting signs and preserving the windows

Choose independent symmetric signs for the packets across all
h and all cells within this block, and write b_X for their signed
sum. The expected quadratic contribution S_{b_X}(X) is the sum
of the individual contributions, hence >> X L^3/l^2. The trivial
upper bound is O(X^2 L^4). In section 4 we impose an additional
condition with failure probability O(X^-10), so there is still a
realization giving the asserted positive quadratic lower bound.
Choose a scalar r_X in {1/5,2/5,3/5,4/5,1} and set a=sum_X r_X b_X.
As in BlueEulerStability section 4, at most two of these points
can have absolute value below 1/100 of the quadratic coefficient
for each of the two triangles in (2), by interpolation. Both
conditions can thus be met at once. Later blocks cannot alter them.

The pointwise perturbation is O(L^2 X^(-beta/4)) by geometric
summation. For an interval of length b>=1 only boundary cells
matter at each h, by exact cancellation. For h<=b they cost
O(L sqrt h). For h>b the cumulative accuracy gives cost
  O(L (b/sqrt h + sqrt h/L^3))
if b>=h/L^2, hence O(L b/sqrt h); for h>b L^2 use the trivial
O(L^2 b/sqrt h). Summed geometrically this costs O(L sqrt b)
when b<=X^beta, which is admissible in (1). For b>X^beta the
cost is O(L X^(beta/2)); up to b=X^(.5+.5 beta) use log(X/b)
and beyond it use sqrt b alone. All complete blocks sum to zero,
and the same bounds at the two possible partially cut blocks
give (1) since X<=4M there.

## 3. Analytic continuation and the left-line mean square

Use precisely Z=zeta exp D of BlueNearPrimeEuler, now with
 D(s)=sum_p a(p) p^-s/log p,  F(s)=sum_p a(p)p^-s.
All Dirichlet coefficients of Z are positive by that note,
and the logarithmic derivative has the asserted coefficients.
On each cell expand p^-s, or p^-s/log p, to first order about
its left endpoint. The exact two cancellations give for a whole
scale h, 0<=u=Re s<=2,
  O(L X^(1-u) h^(-1/2) (1+|s|)^2 (h/X)^2).                     (3)
The scales sum uniformly on compact sets and give polynomial
growth even down to u=0, since beta<1/4. Thus D and F are
holomorphic on Re s>0 by blocks, and F=-D' there.

We give the precise mean-square estimate for one scale h at
sigma=1/2-delta, writing P=X/h. For T>=2 the norm squared of
its F contribution on T<=|t|<=2T is
   << L^3 X^(2 delta) *
       { T                     if T>=P,
         P (T/P)^4             if T<P.                           (4)
For T>=P the Dirichlet polynomial mean-value bound gives
  O((T+X) X^(2 delta) L^3/h)
since the squared coefficients before p^-sigma sum to
O(X L^3/h), by the per-cell maximum and absolute mass.
This implies the first case. For T<P expand on each cell about
its left integer endpoint v (on the reflected side also take
the actual left integer endpoint). The m-th power in the
binomial series, m>=2, gives
 binom(-s,m) sum_v v^-s sum_{p in cell v} b(p)((p-v)/v)^m,
where b(p) includes the chosen signs at this scale. The inner
sum is bounded by C L sqrt h (4/P)^m. The log v are spaced
by at least c/P, so the mean-value estimate for separated
frequencies (Hilbert inequality) bounds the L2 norm without
the binomial by
       C sqrt(P) X^delta L (4/P)^m.
Use |binom(-s,m)| <= (2T+2)...(2T+m+1)/m!.
The weighted sum for m>=2 with factors (4/P)^m is
O((T/P)^2) by the power series of (1-z)^(-2T-2), since
T/P<=1. This proves (4).

For clarity in summing (4), split blocks at X0=T^(1/(1-beta)).
Smaller blocks cost at most sqrt(T) X^delta L^3 per block in
norm, including O(L) scales. Larger ones have P>T and cost
at most sqrt(T) X^delta L^3 (T/X^(1-beta))^(3/2).
Both sum to O(sqrt(T) X0^delta log^3(2X0)) by geometric
spacing. The strict choice of beta proves property 2.

## 4. Controlling the exponential itself on the right

For every t and 1/2<=u<=2 the contribution of one unsigned
packet to D(u+it) is O(sqrt(h/X)/l) by the absolute mass.
The sum of squares of these bounds over all packets of this
block is O(L/l^2). The usual independent-sign exponential
inequality for real and imaginary parts therefore gives, with
failure probability O(X^-10), simultaneously throughout this strip,
   |D_X(u+it)| <= C sqrt(L (L+log(3+|t|)))/l.                   (5)
Here D_X denotes the block before the scalar r_X. To see uniformity
take a mesh of size X^-3 in both coordinates on each unit box
in t; use the trivial derivative O(X^2), at most O(X^6) mesh
points per box, and sum the failures by making C large.

Put V=log(3+|t|). Blocks X>(3+|t|)^6 have total O(1) by (3)
at u>=1/2. For the rest, sum (5) using geometric increase of L:
after discarding any fixed finite initial set, the sum is at most
C' V times the supremum of 1/l on the remaining blocks. The
fixed initial blocks are uniformly bounded. Thus D=o(V) on
the strip. This proves property 1 and completes the countermodel.

