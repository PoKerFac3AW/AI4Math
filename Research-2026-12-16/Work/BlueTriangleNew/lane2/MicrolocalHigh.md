# High-frequency improvement on the same true interval
Paper supplement to MicrolocalRH.md. No additional hypotheses.

Replace 1/λ in §5 by 1/λ². We prove the same O(N log²N) cost, including
the same interval I(h)=(P(h),N−D] there. The low-frequency theorem remains
unchanged. In particular it suffices to control the signed integral in the
last display there with upper endpoint 1/λ².

## 1. Elementary uniform pair sieve
For 1≤d≤4λ² put
  A(d)=∏_{p|d} (1−1/p)^{-2}.
We claim ∑_{n≤2N} Λ(n)Λ(n+d) ≪ N A(d). Terms involving a higher prime power
cost O(√N log³N) by counting the possible powers up to 3N. It suffices to
count pairs of primes. Here is a direct finite Selberg sieve to make the
uniformity explicit.

Set z=N^{1/12}, P the product of odd primes ≤z not dividing d. Squarefree
indices below divide P. At a prime dividing P forbid 0, −d, two distinct
classes; g(p)=2/p, h(p)=g(p)/(1−g(p)), extending multiplicatively.
For r≤z let G=∑_{r≤z,r|P} h(r) and set
  g(b) λ_b = μ(b) ∑_{r≤z, b|r, r|P} h(r)/G    (b|P, b≤z).
Then λ₁=1 and |λ_b|≤1/g(b)≤b. If n and n+d are both primes >z then
∑_{b≤z,b|P,b|n(n+d)} λ_b=1. Count these pairs by summing the square over
all n≤2N. The CRT gives 2N g([b,c])+O(2^{ω([b,c])}) for the simultaneous
count, [b,c] denoting lcm. Total error is O(z⁶), by |λ_b|≤b and
2^{ω([b,c])}≤bc. The main quadratic form is exactly
  ∑_{b,c} λ_b λ_c g([b,c])
  =∑_{r≤z,r|P} (1/h(r))(∑_{r|b} g(b)λ_b)² = 1/G,
since 1/g(gcd(b,c))=∑_{r|gcd(b,c)} 1/h(r) and divisor inversion gives
∑_{r|b}g(b)λ_b=μ(r)h(r)/G. Pairs with a prime ≤z cost O(z).

For a sufficiently small fixed δ>0 form the full product of 1+h(p)
over p|P, p≤z^δ. In its expansion, normalize terms by the product.
The mean log r is ∑_{p|P,p≤z^δ} 2 log(p)/p ≪1+δ log z by Chebyshev
and partial summation. Choose δ so this is ≤(log z)/2 for large N.
At least half the mass then lies at r≤z. The product itself is at least
  ∏_{p|P,p≤z^δ}(1−1/p)^{-2} ≫ (log z)² / A(d),
because the full reciprocal Euler product up to z^δ contains the harmonic
sum up to that point, and omitting 2 loses at most a constant. Thus
G≫(log N)²/A(d); multiplying the prime-pair count by O(log²N) proves
the claim. Also ∑_{d≤B} A(d) ≪ B: expand the product into nonnegative
squarefree divisor weights with prime increments O(1/p), count multiples,
and dominate by the convergent product ∏_p(1+O(1/p²)).

## 2. Local energy and arc removal
For 1≤B≤2λ²,
  ∫_{|v|≤1/B} |E(v)|² dv ≪ N + N log N/B
on the circle, where E is exactly the smooth extension of MicrolocalRH.
For B<8 use Parseval and Chebyshev. Otherwise choose m=⌊B/4⌋. On the arc
|∑_{j=1}^m e(jv)|≫m by the sine formula. Integrate the squared product
over the full circle and use Parseval. The diagonal is O(mN log N); the
absolute off-diagonal is O(m∑_{1≤d<m} N(A(d)+1))=O(m²N), by part 1,
|Λ−1|≤Λ+1, 0≤η≤1 and Chebyshev. Divide by m².

On |t|≥1/λ² discard |v|<1/(2λ²) in (2) of MicrolocalRH, since the
W tail bound still applies for large N. As in §3 there, the complement
costs at most a constant times
  ∫_{1/(2λ²)≤|v|≤1/2} |E(v)|²/|v| dv
after summing the dyadic scales with 1/h. Split into dyadic shells
1/(2B)<|v|≤1/B, B powers of two up to 2λ². Each costs O(NB+N log N).
The geometric sum and O(log λ) shells give O(Nλ²) in total. The same
Parseval estimates for the two deleted denominator strips apply without
change. This argument does not use cancellation in Λ(n)Λ(n+d) beyond an
upper sieve and does not prove the middle-frequency target.

