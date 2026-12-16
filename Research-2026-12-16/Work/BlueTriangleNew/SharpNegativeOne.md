
# A short exact negative-side projection and one cofactor in the hot norm

Paper progress on the complement in SharpPositiveSpread, not a full
bound on the five-slot problem. Keep that note's normalizations,
original Mellin mask, correction vector m_i and joint sieve frequency
t, and write l=log_A and L=log A, J=log(2L). All moment statements
below are on dmu/A. We take the original sieve support small enough
that N^gamma<=A^.01, as allowed in the original construction.

## 1. Exact shortened projection

In a given slot r, write z(n)=n^(it/log N). Before imposing the
redundant cutoff theta on d in VaughanJointSieve, split the sum
over d|r at a small exponent delta via the smooth mask
             1-g(l(d)/delta),
where g is one near zero and supported on a bounded interval.
Set
 Z_t(v)=prod_{p|v}(1-z(p)),
 Q_delta(q)=z(q) sum_{d|q} mu(d)(1-g(l(d)/delta)).
Then exactly
 sum_{d|r} mu(d) z(d) (1-g(l(d)/delta))
             = sum_{qv=r} Q_delta(q) Z_t(v).                      (1)
Indeed Z_t=(mu z)*1, and the inverse of mu z is z. The same
identity applies if g depends smoothly on the location of r in
its original log box. Retain the outside r mask while doing this.
In every expanded term the total exponent of the joint phase
in t comes from an integer at least q: all other powers of z
are nonnegative, including those in the correction m_i. Therefore
the q restriction q<=N^gamma is EXACT AFTER the original t integral.
For several slots simultaneously the product of all exposed q's
is <=N^gamma. The equality without restriction is pointwise;
one must not impose the latter cap pointwise without that integral.

For the actual complement in SharpPositiveSpread take g so that
g(l(d)/delta) is the old positive mask on the free variable r/d,
using the already fixed r box and its center. Here g is one
on [0,.4] and zero above 4, with uniformly smooth scaled derivatives.
Hence l(q)>=.4 delta whenever Q_delta is nonzero. For q>1 its
coefficient is just -z(q) times the smooth short Mobius cutoff
with mask g. Thus Q_delta has the weak majorant in VaughanThinEnergy
at scale delta. In using it, first separate the smooth dependence
of g on (l(r)-center)/delta by Fourier expansion with a redundant
compact cutoff, retaining the original support on r=qv. In this
manner the remaining g profiles have uniformly summable seminorms
and the extra twists apply to the product r, not to d. The strong
Z_t coefficient has the usual small-angle bound on its whole range.
This avoids any repeated negative-side inverse expansion.

## 2. Statement of the new component

Work at the original spread delta>=C0 J/L and one of the original
boxes with all five exponents within [z-.03delta,z+3.2delta].
Use (1) in its singled-out largest slot i. Divide l(q) into
ranges [u,1.1u) on a geometric progression. We estimate the
following part of the complement:
 * u>=100 delta;
 * in a fixed DIFFERENT free slot j multiply the little divisor
   weight by a smooth cutoff equal to one for l(d')<=.04u and
   zero for l(d')>=.06u (a fixed rescaled smooth mask).
The three other slots retain their original strong direct weights.
This component over all boxes, u and delta costs
                    O(A sqrt(NH) L J)
with the same fourth-moment transition convention as
SharpPositiveSpread. There is no assertion that other slots
automatically meet the second condition. If desired, choose
the indicated j deterministically from the other four labels.

## 3. Transformed and direct variables

For each chosen q range write V for the v variable and retain
its range
              z-1.2u <= l(v) <= z-.96u.
The j-th free variable r_j/d' has lower exponent >=z-.07u.
Poisson and conjugation inside absolute values as in
VaughanJointSieve and SharpPositiveSpread give a weak polynomial
D from d' times the dual mode, with
      1-z-.2u <= l(index of D) <= 1-z+.17u .
Indeed retain dual frequencies up to 1-z+.10u by a smooth
cutoff on scale .01u, allowing an additional .01u for its outer
support; d' costs .06u. At the lower end use frequencies down to
1-z-.2u, with the low Taylor estimate of VaughanThinEnergy
section 3. These margins are larger than the required log tails
by increasing C0. Use the original physical profile before
Poisson, and separate it only in the retained transform;
its log width delta, though smaller than u, is harmless.
In fact after conjugating the entire dual polynomial as in (4)
of VaughanJointSieve the frequency from the original r_j mask
twists the product of d' and the dual mode. It is not a narrow
extra frequency on d' alone. The extra divisor phases used for
the weak majorant come from the d' and mode cutoffs of width
comparable to u, so D is weak at scale u. The high tail is
rapid by the same Gevrey integrations, and on the low tail the
fixed divisor moment estimates cost only fixed log powers.
All outside Mellin and joint corrections are as before.

At fixed parameters denote the coupled direct sum in (1) by P;
its coefficients include the original narrow mask l(qv) in an
interval of width O(delta). Let C be the product of three other
strong slots and the spectator factors. Use the following pointwise
factorization in absolute value:
             |D P C|^2 <= integral |D^2 P V| |Q C| |C| dnu                       (2)
inside an integral majorant, with the following precise convention.
In the SECOND copy of P only, Fourier-separate the original qv
mask on its scale delta at bounded total cost. This gives
 |P| <= integral |Q| |V| dnu
where the finite positive measure dnu has uniformly bounded mass,
and the Q and V polynomials have the same independent ranges and
unit twists. Retain in the FIRST copy of P the coupled mask.
Thus the right side in (2) is integrated against dnu and is an
upper bound, not a claim that a coupled polynomial is a product.
One can perform this Fourier expansion before Holder by taking
square roots with care: the correct way is instead to use
Cauchy in dnu on the relevant cold and hot square functions,
as detailed below.

The hot polynomial D^2 P V has exponent
  <=2(1-z+.17u) + (z+.032u) + (z-.96u) < 2-.58u .
The cold products Q C and C have exponent at most
 .01 + 3(.51) + .22 < 1.8. In particular only ONE q copy can
be absorbed without spending the full length margin.

## 4. Mass and summation

The hot coefficient square mass is O(u), up to the usual
integrable Fourier factors. Here are the details of the extra
cell compared with VaughanThinEnergy. Use the factor matrix of
that note with two weak D rows and columns at scale u, two strong
V rows and columns of width O(u), and one Q row and column at
scale delta. The Q row is paired with one of the V rows by the
constraint l(qv) of width O(delta); use its column analogue or
discard the latter. As in that note, all shared-prime parts are
fixed first with a bounded total charge; the negligible large
shared parts can be ignored by the same tail bound.

First sum the Q-Q cell after all other cells are fixed.
The retained row constraint l(qv) confines its log to an interval
of width O(delta) with arbitrary center. The local weak estimate
(3) of VaughanThinEnergy costs O(1), even when this cell equals
one. The Q-D and D-Q cells have unrestricted cost O(1): their
upper exponent is <=1.1u and their local weight has the D
small-angle restriction through a constant times u. The Euler
argument up to exponent 1.1u thus costs only a polynomial in the
Fourier parameters. The cells meeting V have strong costs.
For the D-D matrix its three spanning-tree cells use the weak
width-u constraints and the remaining cell costs O(1/u).
There are two distinct strong V rows, each with a large entry
and width O(u), giving O(u^2) as in VaughanThinEnergy. No V row
relies on the Q-Q cell or the D-D spanning tree. This proves
the hot bound O(u). Losing the coupled mask would have cost u/delta
in the Q-Q cell.

Similarly Q C has squared coefficient mass O(delta^3 u/delta):
the three strong narrow rows gain delta each, and the single
weak Q-Q cell of exponent <=1.1u costs O(u/delta) by Mertens.
The other cold product costs O(delta^3). The spectator slots
remain strong. These arguments also allow the high-Omega tail
bound of SharpSparsePrimeSieve by crude Euler products costing
fixed powers of 1/delta, since u>=delta.

By (W) in SharpSparsePrimeSieve, at delta>=J^(-20) the hot
operator costs O(1/u) and the cold operators O(1) on these
mass bounds. Below that delta, (4) of SharpFourEdge costs at
most J times those bounds per operator. Pointwise Cauchy in
dnu in (2) yields
 |D P C| <= (integral |D^2 P V|^2 dnu)^(1/4)
             (integral |Q C|^2 dnu)^(1/4) |C|^(1/2).
Holder with T in fourth norm and Fubini therefore cost per box,
apart from the original normalization and transition convention,
 O(delta^(5/4) u^(1/4) (1+J^(3/4) 1_{delta<J^(-20)})).
This is summable over geometric u<=.01, the O(1/delta) box
centers and then geometric delta down to C0 J/L. Restoring the
original common factors proves the stated component bound.


## 5. Order of the hot summations and a union over partner choices

In section 4 the order after fixing all shared-prime parts can
be taken exactly as follows. Sum out the Q-Q cell using the first
qv constraint and discard that constraint thereafter. Fix all
edges except a D-D spanning tree, solve its three translated log
intervals using the weak row/column conditions, then discard those
conditions. The two V large entries now use only their respective
row conditions; their positions do not involve any removed edge.
Their lower bound follows from the full V row products and the
small shared-prime parts. Then the remaining entries are free.

For
                       u>=max(100 delta, delta^(1/18)),             (3)
we can replace the single partner in section 2 by the smooth
UNION among all four other slots:
                1 - prod_{j!=i} (1-h(l(d_j)/u)),
where h is the short mask specified there. Thus on (3) the
remaining terms have all four l(d_j)>.04u. In particular if
1.16u>log_A(N^gamma), the remaining part vanishes after joint
integration: every nonzero term has joint integer at least
q prod_{j!=i} d_j. The union bound is an estimate of the signed
masked sum, not a pointwise majorization of cancellation.

Expand the union by inclusion-exclusion and pick one of the
selected slots as the dual partner. The remaining r<=3 selected
slots in C are weak at scale u instead of strong; their physical
widths are still O(delta). The HOT estimate is unchanged. We
claim the cold square masses are now bounded by the former
bounds times O(u^(-9)), with integrable polynomial dependence
on the mode parameters. This includes C alone and C times Q.

Use the same factor matrix, with the shared parts fixed. Each of
the three narrow physical rows has a large cell: non-shared
part at least A^c for a fixed small c>0 by the fixed slot count
and row lower bounds. Given the other row entries, sum the
large cell in the translated log interval of width O(delta).
For any of the single-cell multiplicative majorants this costs
at most a constant times delta times its unrestricted harmonic
bound, by inserting log(cell)/log(A) as in SharpFourEdge (2).
Indeed powers of primes have locally bounded weight, and
1/L<<delta. This argument does not require the large-cell index
to be rough. It gives delta^3 for the three rows before their
unrestricted harmonic factors. No column constraints are needed.

Every cell with a strong slot has bounded harmonic cost up to
polynomial dependence on the Fourier variables. A cell incident
to Q and to a scale-u weak slot has exponent <=1.1u and hence
bounded cost as in section 4. The Q-Q cell, if present, costs
O(u/delta). Each remaining weak-weak cell has unrestricted
harmonic cost O(1/u) by VaughanThinEnergy section 1, because
at primes above the upper cutoff of both slots the local
coefficient bound is ONE. There are at most nine such cells.
This establishes the claim. The higher-Omega tail is treated
exactly as in section 4 by its coarse fixed powers of 1/delta.

The extra loss after Holder is at most u^(-9/2), so the normalized
bound after summing centers and before the low-delta surcharge is
             O(delta^(1/4) u^(-17/4)).
Summing over the indicated geometric u gives O(delta^(1/72)).
For this small exponent use SharpSparsePrimeSieve with D=100
rather than 20: for delta>=J^(-100) there is no extra surcharge,
and below this threshold J^(3/4) is absorbed by the geometric
sum because 100/72>3/4. This proves the asserted union.

