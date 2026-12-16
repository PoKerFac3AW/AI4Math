# Two-coordinate mixed cofactor defect: exact signed complete orbits

Paper-level proof, not Lean checked. For bounded half-open I let ν_(Q,I)=Σ_(d∈I∩Z,gcd(d,Q)=1)δ_d−ρ_Q 1_I dt, ρ_Q=φ(Q)/Q. Define A_(Q,J)(z)=ν_(Q,J)((−∞,z]). For fixed X,n,m, the coefficient after applying sampling-minus-integration in BOTH cofactor coordinates to 1_(nd+me<=X) is exactly
K_(Q,R;n,m)(X)=∫_I A_(R,J)((X−nd)/m) dν_(Q,I)(d).
For finite signed physical weights u,v the actual remainder is Σ_(n,m)u(n)v(m)K_(Q,R;n,m)(X), retaining signs of the true u=Λ−1+2γδ₁. This statement is an exact bilinear identity, not successive applications of one-dimensional absolute error estimates.

## Integer unfiltered orbit

Take Q=R=1, J=(L₂,U₂] with integer endpoints. The clipped cumulative defect is −{z} on L₂<=z<=U₂ and zero outside. Call I₀=(D,D+P] a complete interior orbit if D is integer, P=m/g, g=gcd(n,m), and (X−nd)/m stays in [L₂,U₂] throughout I₀. Then
K over I₀ = 1/2−{X/g}.
Indeed the continuous term sees n/g complete sawtooth oscillations and mean 1/2. The P discrete arguments have fractional parts (j+{X/g})/P for 0<=j<P, possibly permuted, via coprimality of n/g and P. Their mean is (P−1)/(2P)+{X/g}/P. Subtracting with the negative sawtooth proves the formula. There is no independent absolute-value cost per sample. For g=1 and integer X each orbit contributes exactly +1/2 before applying the signed factors u(n)v(m).

## CRT refinement and the common interior

Finite Möbius inclusion-exclusion gives
ν_(Q,I)=Σ_(s|Q) μ(s)[Σ_(sk∈I)δ_(sk)−1_I dt/s].
Apply the same to J with t|R. If endpoints of J are multiples of R, each branch's negative sawtooth in the common interior is −{(X−nd)/(mt)}. Its d-period in physical length is P_(s,t)=smt/g_(s,t), g_(s,t)=gcd(ns,mt). Therefore on an interior interval I₀ whose left endpoint is a multiple of Q and whose integer length L is a common multiple of all P_(s,t), the mixed coefficient equals
L Σ_(s|Q,t|R) μ(s)μ(t) [g_(s,t)/(smt)] [1/2−{X/g_(s,t)}].
This respects CRT nesting via the same signed branch masks. Arbitrary I can be clipped to the common interior and split branchwise into maximal complete periods plus two incomplete end pieces. For each branch s,t, an exact signed end piece is
−Σ_(d≡0 mod s over the piece) {(X−nd)/(mt)} + (1/s)∫_(piece){(X−nd)/(mt)}dd.
Outside the interior, if J endpoints are multiples of R, the cumulative defect is identically zero. The exact remainder above includes all incomplete phases; it is not replaced by O(P_(s,t)) inside the true signed sum.

## Limits

The bulk depends only on gcds and a residue phase of X, reducing one alias mechanism to arithmetic factors. Complete orbit lengths are unsuitable when the cofactor bands are much shorter than m/g. Under the original all-N triangle scales, the incomplete-orbit signed sum is therefore essential, and its bound is still missing. No assertion of novelty over classical floor-sum/Dedekind-sum identities; the intended contribution is the exact incorporation into the two-coordinate signed ledger and its CRT refinements.

