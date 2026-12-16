# Odd numerator progressions in the alternating spectrum

Supplement to CellTriangleAlternation. Only this supplement uses **Dirichlet GRH**. It gives actual deterministic removal in the cosine sum by a shared modulus. It does not treat the remaining coprime modes. Let N be large, L=1+log N, η real smooth on [0,∞), 1 through 1 and zero from 2. Use an integer shift A∈[N,2N], M=N+2A and coefficients f(n)=(Λ(n)−1)η(n/N) for n≥1.

## 1. Change the interval before taking coefficients

Lift f to unit cells centered at n+A inside [0,M], zero elsewhere. A pair of such points lies under the triangle line exactly according to the original threshold N in unshifted coordinates. Consequently the cell integral is the original triangle up to the usual half-boundary correction O(NL), for every A. The point is that the smooth extension above N never appears in this integral, yet it appears in each individual coefficient. In the notation of CellTriangleAlternation,
   θ_j=(2j+1)/(4M),   E(θ)=Σ_{n≥1} f(n)e(nθ),   e(u)=exp(2πiu),
   c_j=sinc(πθ_j) Re[e(Aθ_j)E(θ_j)],   sinc(v)=sin(v)/v,
   tri(N)=(2/π) Σ_{j≥0}(−1)^j c_j²/(j+1/2) + O(NL).
The modes j≥N/L cost O(NL²) by finite Parseval and the sinc decay, exactly as in the unshifted formula.

## 2. Odd numerators, including nonunits

For every q≤4M divisible by 4 one has
   Σ_{1≤a<q, a odd} |E(a/q)|² ≪ q N L².                                  (1)
First, GRH for Dirichlet L-functions gives the uniform estimate for every nonprincipal character modulo q,
   |Σ_n Λ(n)η(n/N)χ(n)| ≪ √N L.
This is the zero-additive-frequency case of the primitive argument in GRHAdaptiveArcs §1: break into smooth dyadic pieces near X≤2N; the compact explicit formula bounds each nonprincipal primitive piece by O(√X log(2q)) using rapid Mellin decay at nontrivial zeros and the Dirichlet unit count, plus the bounded trivial and origin terms. Equivalently move only to −1/2, use the functional equation and absolute convergence at 3/2, costing O(X^{-1/2}log(2q)) plus O(log(2q)) at zero per piece. The latter origin term is the order-zero or order-one residue of the log derivative with an analytic Mellin test. Bounded X is trivial. Sum geometrically, absorbing O(L²) and the O(L²) imprimitive prime powers over all p|q.

On unit residues r put U(r)=Σ_{n≡r mod q}Λ(n)η(n/N) and subtract its mean over the units. Multiplicative Parseval gives Σ_r|U(r)−mean|²≪NL². Extend by zero off the units and apply additive Parseval, paying q. Reinserting the mean contributes exactly zero at every odd a: the translation r↦r+q/2 preserves the units (including parity) and negates e(ar/q). This also works for odd a not coprime to q. The nonunit Λ terms cost O(L²) pointwise, since only powers of p|q remain. Finally the subtracted constant sequence has Fourier size O(1/‖a/q‖) by summation by parts, whose squared sum is O(q²)≤O(qN) since M≤5N. This proves (1).

## 3. What is removed

Fix any odd divisor d of M; do not reduce the fraction. The sum over **any** subset of
   d | 2j+1,        2j+1 ≥ N/d,      0≤j<N/L
costs O(NL²), even in absolute value. Indeed take q=4M/d, a=(2j+1)/d. These a are distinct odd positive integers below q, and 1/(j+1/2)≤2d/N. Apply (1). For any prescribed odd d≤N one can arrange M≡0 mod d with A∈[N,2N], since the step is 2. All conclusions on subsets refer to that same chosen grid. They may not be summed over different shifts as though all coefficients belonged to a single grid.

More generally fix one M and positive weights β_d over its odd divisors with Σ β_d≤1. One may omit simultaneously the union of all the sets
   d | 2j+1,         2j+1 ≥ N/(dβ_d),     0≤j<N/L,
at the same cost, by bounding each by O(β_d NL²). Equal weights eliminate everything with (2j+1)gcd(2j+1,M_odd) ≥ N τ(M_odd), where M_odd is the largest odd divisor. A single prescribed d does not need this divisor loss. For instance choosing d≈N^{1/3} removes the entire odd numerator progression of that divisibility from 2j+1≈N^{2/3} onwards. This argument extends the cut beyond its large-j Parseval range but does not establish any bound of the required order for all remaining odd numerators.