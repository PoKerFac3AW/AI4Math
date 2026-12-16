# Centered Goldbach triangle: a small-divisor Type-I estimate
**Status. Mathematical derivation only, not checked in Lean.** This is not a proof of the frozen triangle estimate. Natural logarithms throughout; constants absolute unless subscripted.

Write z(b)=Λ(b)−1, P(t)=∑_{1≤a≤t}z(a) for integer t≥0. The target sum is
T(N)=∑_{1≤b≤N}z(b)P(N−b). Put
F(x)=log(⌊x⌋!), G(x)=x(log x−1), E(x)=F(x)−G(x) for x>0 and F(0)=G(0)=E(0)=0.
Then Λ=μ*log gives P(t)=∑_{d≤t}μ(d)F(t/d)−t. The subtraction G is essential; below the smooth term is accounted for exactly, not discarded.

## 1. Bound on the lattice error

There is an absolute c>0 such that for 1≤D≤exp(c√log N) and all N≥2,
  
  ∑_{d≤D} |∑_{b≤N} z(b) E((N−b)/d)| ≪ N log N · log²(2D) ≪ N log² N.             (1)

Only the small-divisor lattice term is estimated. This argument uses the classical prime number theorem in progressions with one possible exceptional character, not GRH.

Precisely the standard input required is the following fixed-height form: write L=log N. For suitable absolute c₀,c₁>0, uniformly for d≤exp(c₀√L), (a,d)=1 and 0≤X≤N,

  ∑_{n≤X, n≡a (mod d)} Λ(n)
    = X/φ(d) − 1_{q|d} χ(a)X^β/(βφ(d)) + O(N exp(−c₁√L)).                (2)

The second term is absent unless there is an exceptional primitive real nonprincipal Dirichlet character χ of conductor 3≤q≤exp(c₀√L), with real zero 1/2<β<1 of its L-function. One common possible conductor and zero for the whole range suffice. This is the ordinary zero-free-region explicit-formula estimate with cutoff T=exp(√L), retaining the Landau–Page exceptional zero for the entire conductor range. For X≥√N the same cutoff and exceptional choice work, shrinking c₁ to absorb logarithms; smaller X follow trivially. Choose c<min(c₀,c₁/4). No quantitative lower bound on 1−β is invoked. An easier version for D≤log^A N uses only Siegel–Walfisz with error O_A(N log^(−2A−3) N).

Let B(x)=1/2−{x}, including B(m)=1/2 at integers. Stirling with bounded remainder gives, uniformly for x≥1,

  E(x)=(1/2)log(2π)+B(x) log x + O(1/x).

Indeed F(x)=(u+1/2)log u−u+(1/2)log(2π)+O(1/u) with u=⌊x⌋; Taylor expansion for x≥2 and a bounded adjustment on [1,2) suffice. For 0≤x<1, |E(x)|≤1. Thus t=N−b<d and the Stirling remainder together cost O(d L²) per modulus using |z(b)|≤1+log N; the constant term costs O(N exp(−c₁√L)+1) by (2) with d=1.

For 0≤X≤N put S_d(X)=∑_{b≤X} z(b) B((N−b)/d). The −1 part contributes −X/(2d)+O(d+1), since the sum of B on all residue classes is 1/2. Terms of Λ on nonunits contribute O(ω(d)L), since these are powers of primes dividing d. In (2), the ordinary coefficient is
  A_d=∑_{a mod d,(a,d)=1} B((N−a)/d)=∑_{e|d} μ(e)B(N/e),
by inclusion-exclusion and ∑_{j mod m} B((x−j)/m)=B(x). Hence |A_d|≤τ(d)/2.

If d=qk, the exceptional coefficient is exactly
  X_d=∑_{e|k,(e,q)=1} μ(e)χ(e) ∑_{s mod q} χ(s) B((N/e−s)/q).
Indeed χ vanishes on nonunits modulo q; in the remaining coprimality test write a=e(s+qj), then sum over all k/e lifts by the same Bernoulli multiplication formula. Each inner sum is O(√q log(2q)) by Pólya–Vinogradov and partial summation (one jump and bounded total variation). Consequently

  sup_X |S_d(X)| ≪ N τ(d)/φ(d)
    + 1_{d=qk} N √q log(2q) τ(k)/φ(d)
    + d N exp(−c₁√L) + d + 1 + ω(d)L.

Multiplication by log((N−b)/d) on b≤N−d costs at most L by monotone partial summation. To sum the bound use
  ∑_{n≤D} τ(n)/φ(n) ≤ (∑_{n≤D} 1/φ(n))² ≪ log²(2D),
since φ(uv)≥φ(u)φ(v), and n/φ(n)=∑_{m|n}μ²(m)/φ(m) with ∑ 1/(m φ(m))<∞. For the exceptional term use φ(qk)≥φ(q)φ(k) and √q log(2q)/φ(q)≪1 (e.g. φ(q)≫q^(3/4), from the elementary Euler product). Finally D² exp(−c₁√L)≪1 and D²L²≪N L. This proves (1).

## 2. Exact hyperbola complement and obstruction

Take D an integer and put M(v)=∑_{d≤v}μ(d), A=∑_{d≤D}μ(d)/d, B₀=∑_{d≤D}μ(d)log d/d. For t≥1 the exact remainder after removing the part in (1) is

  R_D(t)=P(t)−∑_{d≤D}μ(d)E(t/d)
        = t[(log t−1)A−B₀−1]
          + ∑_{m≤t/D} log m [M(t/m)−M(D)].                                (3)

Indeed d>D is equivalent to D<d≤t/m in the inner sum. This identity also holds for t=0 under the zero conventions. No term of size t, t log t, or M(D) has been silently omitted.

Under RH, M(x)≪_ε x^(1/2+ε) for every 0<ε<1/2. Therefore ∑μ(d)/d=0 and ∑μ(d)log d/d=−1 by differentiating 1/ζ at 1 (partial summation gives locally uniform convergence for Re s>1/2). In particular the continuous term and the large-divisor sum recombine as one exact discrepancy:

  R_D(t) = ∑_{1≤m≤t/D} log m [M(t/m)−M(D)]
          − ∫_{0}^{t/D} log u [M(t/u)−M(D)] du.                           (4)

For justification, integrate each M(t/u)−M(D)=∑_{D<d≤t/u} μ(d) first with a finite d cutoff and pass to the limit by the RH majorant O_ε((t/u)^(1/2+ε)|log u|) on this interval. The integral equals ∑_{d>D} μ(d)G(t/d). Equivalently, the combined tail is ∑_{d>D} μ(d)E(t/d) with convergence, not absolute convergence.

This is not closed by RH pointwise bounds. Applying M(x)≪_ε x^(1/2+ε) separately to the sum and integral gives O_ε(t D^(−1/2+ε) log(2t/D)) when t≥D, and for t<D use (3) with the convergent tails for A,B₀+1. After absolute summation in b, even the former bound alone has scale N² D^(−1/2+ε) log(2N), far above N log²N. In fact RH directly gives P(t)≪√t log²(2t), hence by (1) the weaker total O(N^(3/2)log² N). The needed new result is cancellation of ∑_{b≤N}z(b)R_D(N−b), which couples the signed prime sequence to the Mertens discrepancy at moving arguments. A single hyperbola interchange removes the large deterministic terms but does not provide that correlation. Nothing here shows the frozen statement is false.

