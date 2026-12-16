# Addendum: a sublinear alias gap removes the entire folded band pointwise

Paper corollary under ordinary RH, using ActualPeakTree (1)–(5),
AdaptiveSpectralPeak (1) and TruePersistence (5). Keep W=Xλ²,
λ=1+log X, E=E_X, L_R as before. For j=1,2,4,8,… define integers
  R_j=⌈λ²⌉ 2^j,   b_j=⌈√j⌉,   D_j=R_j 2^{b_j}.
Retain D_j≤X/16; the grid is m∈D_j ℤ ∩ [X/2,5X/2].
This is a different grid from the old D_j=R_j 2^j. It has more centers
but still only O(X/(R_j 2^{√j})) of them at each depth.

## 1. Three equivalent tests, with no uncontrolled folded frequencies

The bound |A(n)|≪n(1+log n)² for every n is equivalent to each of
  sup_{X,m allowed at j} |L_{R_j}(m)|/(j W) → 0,
  sup_{X,m allowed at j} |L_{D_j}(m)|/(j W) → 0,
  sup_{X,m allowed at j} |M_{k_j}(m)|/j → 0,                               (A)
where k_j=⌈log₂(M/D_j)⌉, M is the power of two of ActualPeakTree and
M_k is the dimensionless cell mean there. Convergence is along dyadic j.
Indeed each of the b_j shells in 1/D_j<|t|≤1/R_j costs O(W) absolutely
by the local RH energy. Therefore
  |L_{R_j}(m)−L_{D_j}(m)| ≤ C W ⌈√j⌉ = o(jW)                           (B)
uniformly for every m, not merely on average. Even if one insists on a
strict Nyquist cutoff 1/(2D_j), one more shell costs O(W); the remaining
frequencies do not overlap after folding except at measure-zero endpoints.
No claim about exact sampling of the half-atom is needed. The second
and third tests agree up to O(1/j) by ActualPeakTree (2), since
d_{k_j}≤D_j<2d_{k_j}. All such cells lie inside [0,3X].

If the pointwise bound holds, the averages over m−R_j,…,m+R_j are O(W),
so AdaptiveSpectralPeak (1) gives the first test. Conversely if it fails,
there are peaks |A(n)|≥BW with X≤n≤2X and B tending to infinity.
By (1) of ActualPeakTree, B≤C₀λ. Write
  r=min(⌊X/16⌋,⌊⌈λ²⌉ exp(c B)⌋)
for the persistence radius. Choose a fixed c₀>0 with
2c₀ log 2<c and 2c₀ C₀ log 2<1/2, and a dyadic j satisfying
c₀B/2<j≤c₀B. For these integers b_j≤j, hence
D_j≤⌈λ²⌉2^{2j}≤r for all sufficiently large peaks; the strict margins
absorb both floors. Round n to a nearest multiple m of D_j, breaking
ties arbitrarily. Then m is on the stated grid and
  |m−n|+R_j ≤ D_j/2+R_j ≤ D_j ≤ r.
Every integer in this averaging window has the sign of A(n) and magnitude
at least BW/2. By AdaptiveSpectralPeak (1), |L_{R_j}(m)|≥(B/2−C)W,
contradicting the first limit. This completes the equivalence.

## 2. Joint tail over all new grid cells

For fixed a>0 let U_J be the union over retained j≥J of the integer
cells [m−D_j/2,m+D_j/2) whose centers satisfy |L_{R_j}(m)|≥a j W.
For J sufficiently large depending only on a,
  #U_J / X ≪ exp(−c_a J² λ⁴/(1+log(M/D_min))⁵)
             ≤ C exp(−c'_a J²/λ),                                       (C)
where D_min is the smallest retained spacing with j≥J. An empty family
gives the zero count. Indeed (B) gives |L_{D_j}(m)|≥(a/2)jW. For every
integer x in its cell, |m−x|≤D_j/2≤d_{k_j}. Thus (2) of ActualPeakTree
applied at n=x,y=m gives |M_{k_j}(x)|≥(a/3)j. All these levels are
≤⌈log₂(M/D_min)⌉. The single maximal estimate (4) of ActualPeakTree,
with h=0 and its deterministic variance bound, now proves (C). This
does not union-bound separate probabilities for each j and does not
require a modulus restriction D_j≤X^{1/3−ε} or a sieve for rational aliases.

This removes the folded band in a modified equivalent test, not on the
original coarser grid with b_j=j. The argument does not preclude one
exceptional low-frequency ancestor, particularly for j≪√λ.
