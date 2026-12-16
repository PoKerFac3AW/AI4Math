# Simultaneous control of the whole sharp low-pass on sparse grids

Paper theorem under ordinary RH. This combines AdaptiveSpectralPeak.md
with lane1/AdaptiveGridRMS.md (alias part only) and lane2/OddLogRMS.md.
The estimate is for the ENTIRE sharp low-pass including its half-atom
and the low-frequency part. It measures the union of whole exceptional
cells across scales, NOT the maximum over all centers at one scale.

Use lambda=1+log X, R_j=ceil(lambda^2) 2^j, D_j=ceil(lambda^2) 4^j,
j=1,2,4,... as in AdaptiveSpectralPeak. Let j>=J>=1. Use the range
of the alias theorem, in particular D_j<=X^(1/4-epsilon) in its
initial version. More generally the conclusion holds for any permitted
subfamily D_j<=X/16 on which its alias-only estimate (3) below holds.
The same E_X, L_R and true centered A(n) as in AdaptiveSpectralPeak
are used. Centers m in [X/2,5X/2] lie in one fixed residue class
modulo D_j, possibly different for each j or X. Take residue zero
for the actual test. Give each m the half-open cell
 I(m,j) = {x integer : m-D_j/2<=x<m+D_j/2}.
Define the simultaneous grid function
 P_X(x) = sup_{j>=J, x in I(m,j)} |L_{R_j}(m)|/(j X lambda^2)
and take the empty supremum to be zero. The choices in the supremum
may depend on x. For each fixed eta>0,
  (1/X) sum_x P_X(x)^2 << lambda/J^2 + lambda^(-1+eta).                (1)
There is a stronger weighted result across dyadic boxes. For large Z,
put L=log Z and P(x)=sup_{X dyadic in [sqrt Z,Z]} P_X(x). Then
  (1/L) sum_{x>=1} P(x)^2/x << 1/J^2 + L^(-1+eta).                     (2)
Constants may depend on eta and the constants in the alias theorem.
In (2), J may grow arbitrarily slowly. In (1) take J/sqrt(lambda)
tending to infinity. For each fixed positive threshold the union of
ALL cells attached to centers over this threshold has vanishing
relative measure in the respective regime. In particular (1) holds
uniformly on any permitted box with j>=lambda^(1/2+delta), delta>0
fixed, with squared cost O(lambda^(-2delta)+lambda^(-1+eta)).
This is not an exceptional-set-free bound.

## 1. Fold only the band between the two resolutions

Write exactly L_{R_j}(m)=L_{D_j}(m)+B_j(m), where B_j is the signed
Fourier coefficient on 1/D_j<|t|<=1/R_j. The common principal value
and the half-atom cancel in B_j. The sole alias input needed here is
  (D_j/X) sum_m |B_j(m)|^2
         << X^2 log^2(2lambda) (1+j)^2 lambda^2 tau(D_j).              (3)
This is the alias-only case of AdaptiveGridRMS (1), where the grid
cardinality is comparable to X/D_j. A harmless extra X^2 lambda^3
log^2(2lambda) in (3) would give the same (1),(2). This use requires
the actual alias estimate, not merely an RMS over all integers, which
would pay D_j/R_j.

For fixed j the cells are disjoint and have exactly D_j integer
points. Bound the squared maximum of the normalized B_j over j by
the sum of squares, now with the correct cell lengths. Its total
divided by X is at most
  C log^2(2lambda) lambda^(-2) sum_j tau(D_j)
  <<_eta lambda^(-1+eta),
since tau(D_j)<= (2j+1) tau(ceil(lambda^2)), the elementary divisor
bound gives tau(ceil(lambda^2))<<_eta lambda^(eta/2), and sum j over
DYADIC j<=C lambda is O(lambda). There is no fixed threshold chosen
before taking this maximum.

## 2. All lower frequencies, with no exceptional cutoff choice

Define a_X(n)=|A(n)| on the positive integers in [X/4,3X] and zero
elsewhere, and let M be the centered discrete maximal operator over
integer radii, including radius zero. For every x in the cell of m,
AdaptiveSpectralPeak (1) at radius D_j gives
 |L_{D_j}(m)| <= C X lambda^2 + avg_{|r|<=D_j} |A(m+r)|
              <= C X lambda^2 + 2 M a_X(x).
Indeed the entire average lies in [X/4,3X] and inside the radius-2D_j
interval about x. Thus the full normalized maximum of this part is
bounded by C/J times 1+M a_X(x)/(X lambda^2) on the union of cells.
This is a single maximal function, not a separate one for each j.

For completeness, the discrete bound sum (M a)^2 << sum a^2 follows
from the disjoint interval covering argument. For a finitely supported
nonnegative sequence, the centers with M a>t are covered by intervals
with average >t. Greedily choose the longest remaining intervals
discarding intersections. The triples of the disjoint selected
intervals cover the centers, so the count is at most 3 sum a/t.
Apply this to a 1_{a>t/2} at t/2 and integrate the distribution
function against 2t dt to obtain the stated square bound.

Combining the two parts gives the more informative estimate
  (1/X) sum_x P_X(x)^2
    <<_eta lambda^(-1+eta)
       + J^(-2) [1+lambda^(-4) sum_{X/4<=n<=3X} |A(n)|^2/n^3].        (4)
For (1), the last sum is O(lambda^5) by OddLogRMS applied at 3X.
For (2), each cell lies where x is comparable to X. Use the sum over
X as an upper bound for the squared maximum over X. The intervals
[X/4,3X] have bounded dyadic overlap, and OddLogRMS on
[(3Z)^(1/3),3Z] gives
  sum_X sum_{X/4<=n<=3X} |A(n)|^2/n^3 << L^5,
not L^6. The number of boxes is O(L); dividing (4) summed over X
by L proves (2).

## 3. Relation to a peak

In the actual residue-zero grid the nearest m to any n in [X,2X]
has n in its cell, choosing the correct tie. Hence these estimates
bound the union of the cells used by the adaptive peak test itself.
They control averages of the signed low-pass, not a positive spectral
substitute, and they allow choosing a different offending scale at
each point after all values have been seen. They leave open a pointwise
bound at any particular exceptional center. The implication from a
persistent peak to an offending sample in AdaptiveSpectralPeak must
not be reversed into a claim that the sharp triangle is large on
every point of an exceptional cell.

