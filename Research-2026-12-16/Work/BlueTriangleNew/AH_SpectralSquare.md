# High conductor band: prime squares via a progression square sieve

Paper theorem. Use the full twisted representation and labels of
AH_ArithmeticDual.Rebalanced, (1)–(3). No zero assumption for U×U.
Let r denote the actual second colour prime, T^.35≤r≤T^.40.
The entire component

    r² | q,                 q ≤ T^.73

of the primitive conductor sum is O_δ(T^−.001). This permits every N
and every sublattice J,R,S,E. It does NOT bound r∥q or r∤q.
There is no assumption that all moduli or their cofactors are squarefree.
The proof allows arbitrary further selection in the q-side labels after
fixing g,J,R,S,E, not selectors involving the separated N,m,n leaves.

## 1. Which family benefits from a shared factor?

Write q≈K, r≈P, b=q/r²≈B=K/P²; thus K≫T^.70,
P≥cT^.35 and B is at most a fixed multiple of T^.03.
Here b and r are coprime since r³>K times any fixed constant.
The local r used to select the family is part of the gM factorization,
not any prime chosen from the two Dirichlet polynomials.
After taking an absolute majorant on the q-side coefficients we can
extend the set of q to all such r²b without any other restrictions.

For coefficients supported on a positive dyadic interval of length scale X,
we have the primitive character inequality

  Σ_{b≈B,r≈P prime,(r,b)=1} Σ^*_{χ mod r²b} |Σ a_n χ(n)|²
    ≪ T^ε [K²/P + (K^(3/2)/P)√X + (K/P²)X] Σ |a_n|².              (I)

Proof. Fix b, use CRT, relax the primitive b factor to all characters
and use orthogonality. This costs φ(b) on the sum of squares along
classes n=c+bi with (c,b)=1. The remaining primitive χ_r modulo r²
gives a Gauss expansion with absolute prefactor 1/r. Orthogonality
after extending the characters in the Gauss expansion to all characters
mod r² bounds the primitive sum of squares by the sum over unit numerators
u mod r² of |Σ_i a_{c+bi} e(iu/r²)|²: the constant phase disappears and
multiplication by b permutes units. The factor φ(r²)/r² is ≤1.
Now sum in r using [Baier–Zhao, Theorem 1 (1.7)](https://arxiv.org/pdf/math/0512271#page=2)
with denominator parameter 2P and interval length O(1+X/B).
This costs T^ε(P³+P²√(X/B)+X/B); extending to composite square
denominators at this additive step is valid. Sum over c and b, paying
O(B²) including φ(b). This gives (I).

In contrast fixing r and applying the ordinary additive sieve to the
remaining modulus on each progression modulo r² costs
K²/P + P X after adding the primes (up to T^ε).
That bound has a P²/K term below, not small at K≈P². For r∥q the
same fixed-r argument would cost K²+P X; sharing one r only saves in
the fixed-r estimate before adding those primes. This is genuinely
a restriction of such a general L² estimate: the single coefficient
at 1 counts all primitive characters. For example r and b distinct
primes in separated power-sized bands give ≫K²/log² T characters
for q=rb with K≈P B. Thus no uniform K²/P+X bound is possible
on the aggregated first-power family for arbitrary coefficients.

## 2. Main claim

The absolute count of possible conductors is O(K/P), not O(K), since
b≍K/P². A fixed q has only boundedly many permitted primes.
Thus Rebalanced §1's stationary error is ≪T^ε K^(3/2)/(P τ)
at dyadic height τ≥cT^.8, at most T^(−.055+ε).
The greedy g assignment and the exact finite μ expansion are unchanged.
Retain the dyadic leaves of Z=Nmn with volume Z₀≍τ K E/J.
If a leaf has scale ≥D₀=T^1.12 use Rebalanced §3:
it is free, and Pólya–Vinogradov with the fixed coprimalities gives
T^ε K²/(P D₀)≪T^(−.01+ε) after normalization and absolute summation.
The stationary error and this step precede all applications of (I).

Otherwise use Rebalanced §4 to partition the leaves into two groups
of product scales X,Y with XY=Z₀ and
min(X,Y)≥min(Z₀^(1/3),Z₀/D₀).
In particular writing H=max(1,T/τ), we have
Z₀≫T^1.70/(HJ), min(X,Y)≫T^.56/(HJ).
The reciprocal coefficient square sums are ≪T^ε/X and ≪T^ε/Y.
All q dependence including the r label is in the bounded outer Fourier
coefficients or the characters; the grouped polynomials are independent
of the conductor before twisting. Apply Cauchy and (I) as in Rebalanced
(4). Omitting the same summable divisor weights, T^ε, and height
weight w_τ, the square of the resulting bound is

  [F(X) F(Y)]/(K J²),   F(X)=K²/(PX)+K^(3/2)/(P√X)+K/P².

For clarity, in that order, the following are bounds for the exponents
of T in the six unordered products, with H and J treated separately:

  11: 3(.73)−.70−1.70              = −.21
  12: 2.5(.73)−.70−.85−.28         = −.005
  13: 2(.73)−1.05−.56              = −.15
  22: 2(.73)−.70−.85               = −.09
  23: 1.5(.73)−1.05−.28            = −.235
  33: .73−1.40                     = −.67.

In 12 use 1/(X√Y)=1/√(XZ₀), and interchange as needed.
All products cost at most H J before J^−2; w_τ absorbs √H.
The remaining harmonic sums and the number of dyadic pieces cost log
powers, proving the result with ε small. This is an actual high-conductor
slice, not an unconditional claim for the full zero statistic or AH.
The conversion to true prime colours still has the input in NearFull.

