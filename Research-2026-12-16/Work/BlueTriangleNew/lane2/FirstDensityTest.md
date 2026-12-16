# What the first counting law alone cannot prove
Separate diagnostic for AdditiveSaddle (3). This is a synthetic construction,
not a claim about the actual zeros of ζ and not a counterexample under RH.

Fix the same nonnegative smooth dyadic partition bump ψ. For each sufficiently
large N one can build a locally finite set of distinct positive numbers with
  # {g≤t} = (t/(2π))log(t/(2π))−t/(2π)+O(1), t≥10,
with absolute implied constant, such that replacing the ordinates by these
numbers in AdditiveSaddle yields
  Re[exp(3πi/4) ∑_{T≤V≤N/λ² dyadic} B_V] ≫ log³ N.          (A)
One list suffices simultaneously for the signed total at that N; no single
list independent of N is asserted.

Let ω=log(N/2), b(g)=log(g/(2π))/(2π). On 10≤g≤20N take the density
  ρ(g)=b(g)[1+c cos(ωg−π/4)],           c=1/2.
Above 20N keep b alone; below 10 use zero. Integration by parts gives
∫₁₀^t b(g)cos(ωg−π/4)dg ≪ log(2t)/ω=O(1) for 10≤t≤20N. Thus the
integrated density satisfies the claimed first counting law.
All retained pairs lie strictly inside the modulated range for large N.

First evaluate B_V using ρ(g)ρ(g') dg dg'. Set s=g+g', x=g/s, with Jacobian
s. On supp ψ, s≈V, x ranges from a=V/(λ²s) to 1−a. Write
H(x)=−x log x−(1−x)log(1−x). Expanding the two cosines gives nine modes
j,k∈{−1,0,1}. With c₀=1 and c₁=c₋₁=c/2, each mode contributes
  c_j c_k exp(−i(j+k)π/4) ∫ ψ(s/(2πV)) s^{-1/2}
        ∫_a^{1−a} b(sx)b(s(1−x))
          exp(is[H(x)−log N+ω(jx+k(1−x))]) dx ds.
For j≠k the derivative in x of the bracket is monotone and of magnitude
≫ω, since |H'|≤2 log λ+O(1). The amplitude has sup norm and total variation
O(log² V) on the interval, by the product variation inequality and monotonicity
of b. The first derivative test bounds this mode by O(log² V/(√V ω)).
For j=k the only stationary point in x is 1/2 with H''=−4. Uniformly,
  ∫_a^{1−a} b(sx)b(s(1−x)) exp(is H(x)) dx
   = exp(is log 2−iπ/4) √(π/(2s)) b(s/2)² + O(log² V/s).
Indeed on a fixed smooth neighborhood of 1/2 stationary phase gives even
O(log² V/s^{3/2}) error; outside apply the first derivative test with the
same variation bound, keeping both hard endpoints. The remaining s phase
is exp(is(j−1)ω). For j=0,−1 integration by parts bounds the main term by
O(log² V/(Vω)); the preceding error costs O(log² V/√V).
For j=1 the s oscillation disappears. After rotation by exp(3πi/4) its
constant phase cancels exactly. The real part is
  (c²/4)√(π/2) ∫ ψ(s/(2πV)) b(s/2)² ds/s + O(log² V/√V) ≫ log² V.
Summing dyadic shells proves (A) in the continuous model.

To discretize, split the half-line from 10 onwards into consecutive intervals
of ρ-mass one, sampling one point per interval with this density independently.
Every realization has counting discrepancy at most one relative to the
integrated density. The expectation on ordered pairs from distinct intervals
agrees exactly with the double integral on their cells. The same-cell integrals
and sampled diagonal both have total absolute cost O(V^{-1/2} log V) per shell:
only O(V log V) unit-mass intervals meet [10,4πV], and the kernel in modulus
is O(V^{-3/2}) throughout its support. Thus the expectation of the rotated
real total is ≫ log³ N. Some realization satisfies (A); coincidences at
endpoints have probability zero. Only finitely many random choices through
20N matter; beyond that one may take deterministic mass midpoints.

The construction does not reproduce the prime explicit formula. It shows
that first counts, even with bounded discrepancy and all ordinates placed
on the critical line with their conjugates, cannot alone give the required
logarithmic saving in this signed kernel.

