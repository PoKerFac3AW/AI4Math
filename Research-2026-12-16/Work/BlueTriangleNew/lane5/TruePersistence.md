# What the logarithmic RMS buys pointwise: true two-sided persistence

Paper consequence under RH. Write f(n)=Λ(n)−1 for positive integers and zero otherwise, a(k)=∑_{u+v=k} f(u)f(v)=R(k)−[2Ψ(k−1)−(k−1)] for k≥1, A(n)=∑_{k≤n}a(k). This is the actual unsmoothed ordered triangle. We use OddLogRMS.md (1), the verified RH increment estimate, and the prime-pair upper sieve. The exact identity below avoids changing an exponential weight by partial summation in the Languasco–Zaccagnini theorem.

## 1. All centers, no endpoint ambiguity

Fix X large, L=log X. For integer M in [X/2,3X] and 1≤h≤X/8 put B_h(i)=∑_{0≤j<h} f(i−j). Then
  h⁻¹ ∑_{j=0}^{h−1} [A(M+j)−A(M−1−j)]
   = ∑_{k≥1} (1−|k−M|/h)_+ a(k)
   = h⁻¹ ∑_i B_h(i) B_h(M+h−1−i).                                      (1)
The first equality counts j≥|k−M| and the second counts pairs of offsets of sum M+h−1−k. In particular the coefficient of a(M) is exactly one; A(M−1) rather than A(M) occurs at the left endpoint. The last expression is the same box correlation as in the physical reduction, with its argument shifted by h−1.

All nonzero indices of that product lie between 1 and 4X. The bound RH_all_D of GlobalAdd.lean gives ∑_{h≤i≤4X} B_h(i)²≪Xh(1+log(4X/h))². For i<h use the prefix Cramér estimate RH_discrete_cramer, at cost O(h²). Cauchy thus bounds **every pair of adjacent means of length h** by
  C X (1+log(4X/h))²                                                     (2)
in absolute difference. This controls the arithmetic sequence without any replacement of the sharp endpoints or of the linear prime fluctuations.

For integers x≤y in [X/2,3X], the crude short-move estimate is
  |A(y)−A(x)| ≪ X (y−x+L).                                               (3)
Indeed the one-sided inequality A(y)≥A(x)−O(X(y−x)) uses R≥0 and Chebyshev. For the other direction bound R(k) by O(X S(k)) on even k, using the full pair sieve BluePair.lean and adding O(√X log X) from higher powers, and use R(k)≪log² X on odd k. The positive singular-series mean on any such interval is at most y−x+O(L) by SeriesResidual §2. Only the order bound, not any lower Goldbach estimate, is used. In particular a positive peak persists forward and a negative peak backward by monotonicity alone; (3) gives the two-sided version.

## 2. Sharp integer lengths and exponential persistence

Take n∈[X,2X], m≥1, m≤X/16 integral, and either n′=n+m or n′=n−m. Let m₀=ceil(L²). For an integer starting point t let P(t,r) be the mean of A on t,...,t+r−1. For r≥2, compare P(t,r) to P(t,floor(r/2)). When r=2h, (2) costs at most half its right side, with M=t+h. For r=2h+1 first drop the last point. The extra cost is bounded by the oscillation on this block divided by r, at most O(X(1+L/r)) by (3). Repeat until the length is ≤m₀, where (3) costs O(XL²). This proves for m≥m₀
  |A(t)−P(t,m)| ≪ X L² (1+log(m/m₀)).
Apply at both starting points n,n′, comparing P(n,m) and P(n′,m) **once** by (2), since they are consecutive. All indices are in the stated range even for the negative direction. For m<m₀ use (3) directly. Consequently
  |A(n′)−A(n)| ≪ X L² [1+log⁺(m/m₀)].                                    (4)
No sum of unrelated shell errors or variable-window assumption occurs. If desired, the comparison before simplification charges (1+log(4X/h))² at each halving rather than L² everywhere.

Choose a sufficiently small absolute c>0. For every B≥B₀ sufficiently large, if |A(n)|≥B X L², then
  sign(A(n)) A(n′) ≥ (B/2) X L²
for **every** integer |n′−n|≤r_B=min(floor(X/16),floor(m₀ exp(cB))).        (5)
This follows from (4) on choosing c small and then B₀ large. The same assertion up to constant changes holds for the exact corrected odd residual D of SeriesResidual, since |A(t)−D(t)|≪X L² uniformly on these indices. In particular the abrupt change of the list of dyadic shells at an endpoint does not invalidate this conclusion.

## 3. Packing, and the remaining obstacle

OddLogRMS implies ∑_{X/2≤m≤3X} |A(m)|²/m³≪L⁵ by applying its statement at 3X. For any disjoint collection of the integer neighborhoods in (5), even with varying heights B_j on this block,
  ∑_j B_j² (2r_{B_j}+1)/X ≪ L.                                          (6)
More generally on [√Z,Z] the same estimate with ∑ B_j²(2r_j+1)/n_j≪log Z holds over all disjoint neighborhoods in the range, using local normalization X≈n_j (intersect with the range, or apply OddLogRMS on the slightly enlarged range with fixed lower power 1/3). This is a restriction on actual exceptional peaks, not a pointwise bound. A single peak with B growing slowly still consumes very little of this budget. Even the exponential improvement in radius from (5) therefore does not close the logarithmic gap.

A precise sufficient local estimate is the following. For every large X, B≥B₀, n∈[X,2X] and r_B as above, it would suffice to prove
  (2r_B+1)⁻¹ ∑_{|m−n|≤r_B}|A(m)|² ≤ C B^(2−ε) X² L⁴                     (7)
with some fixed ε>0. Indeed (5) would force B^ε≤4C at a peak. More sparsely, only radii corresponding to dyadic B≥B₀ need be tested, and one may test only intervals of a disjoint fixed grid of length r_B contained in [X/2,3X]: every neighborhood contains one such full cell. An improved local theorem on one available radius r≥m₀ with normalized RMS ≤K instead yields
  |A(n)| ≪ X L² (K+1+log(r/m₀))
by choosing a good point within that radius and using (4). These are **transfer criteria**, not a claim that (7) is easier than the pointwise target or that the proved long logarithmic RMS implies it.
