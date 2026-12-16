# P854: a superlinear interval of anchored lengths

**Verified on paper, not yet formalized in Lean.** There is an absolute constant c > 0 such that, for every sufficiently large k, *every even g in [4, c k log k]* is anchored using the first k primes. Consequently, for any fixed C > 0, P854's density conclusion holds uniformly for G ≤ C k log k, without the loose-witness hypothesis. This improves the checked O(k) interval. It does not prove P854 when G/(k log k) is unbounded.

## Endpoint-safe covering

Write Q_k for the first k primes. Put y = floor(sqrt(k)) and M = floor(c k log k). For sufficiently large k, M ≥ y and log M ≥ (log k)/2. The elementary Chebyshev bound π(z) ≤ C_π z/log z for z ≥ 2 ensures π(M) ≤ 2 C_π c k. Choose c ≤ 1/(8 C_π), so every prime ≤ y belongs to Q_k and at least 3k/4 of Q_k exceed M.

For an even g in [4,M], independently choose for every p≤y a uniform covering residue b_p modulo p excluding 0 and g mod p. The choice is nonempty: for p=2 both excluded values coincide, and for p≥3 at most two values are forbidden. Set B={p primes:p≤y} and choose r(p)≡−b_p (mod p), so the endpoints are uncovered. For 0<x<g, whenever p∤x(g−x), the probability of covering x at p is at least 1/p. Hence
```text
Pr[x uncovered] ≤ ∏_{p≤y}(1−1/p) ∏_{p∣x(g−x)} (1−1/p)^−1
                 ≤ f(x) f(g−x) / log(y+1),
f(n) = ∏_{p∣n}(1−1/p)^−1 .
```
The Euler product comparison here is elementary: ∏_{p≤y}(1−1/p)^−1 is at least ∑_{1≤n≤y} 1/n, which is at least log(y+1).

The second moment of f is uniformly bounded after division by the interval length. Set a_p=(1−1/p)^−2−1 ≤ 6/p. Expanding f(n)^2 over squarefree d∣n and summing over n≤X gives
```text
∑_{n≤X}f(n)^2 ≤ X ∏_p(1+a_p/p) ≤ X exp(6∑_{m≥2}1/m²) ≤ e^6 X.
```
Thus Cauchy–Schwarz gives ∑_{0<x<g} f(x)f(g−x) ≤ e^6(g−1). Since y+1>sqrt(k), the expected number of uncovered points is ≤ 2 e^6 g/log k, at most k/4 for c ≤ 1/(8 e^6). Fix choices realizing at most that expectation. Assign each uncovered x injectively to distinct unused p>M. Such p divide neither x nor g−x, and hence do not divide their product.

## Efficiency without losing the Hall certificate

Given any partial covering B with endpoint-safe residues and an injection from U(g,B,r) to Q_k \ B matching only compatible primes, repeatedly remove an inefficient prime p, meaning the removal creates at most one newly uncovered point. U only grows. If a new point x appears, assign it to p: it was covered by p before, so x≡b_p, which excludes both endpoints; hence p∤x(g−x) since p is prime. Previously assigned primes are outside the old B and thus distinct from p. If no point appears, retain the existing assignment. Endpoints remain safe, the process terminates by strict cardinal descent, and the resulting B is efficient. P854HallBridge.lean proves this resulting matching implies fits for all S⊆Q_k \ B.

## Density

For large k, the even lengths 4≤g≤M number at least (c/4)k log k. Taking L to contain these even lengths therefore proves the frozen density conclusion in the stated regime with any integer A≥4C/c.

## General residue reserve beyond the first superlinear interval

The assignment by primes p>g can be relaxed. Suppose r unused primes satisfy p>sqrt(g). For each point x, at most one such prime divides x, and at most one divides g−x; thus at most two are incompatible with x. If r≥|U|+2, the unused-prime Hall condition follows by greedy matching (enumerate |U| distinct points). Therefore, to get anchored lengths beyond c k log k, suffices to improve the endpoint-safe cover so that it leaves |U|≤r−2 with such a reserve; prime size >g is not the barrier. Independent uniform residues only yield O(g/log k) here and do not supply the required bound for g/(k log k) growing.
