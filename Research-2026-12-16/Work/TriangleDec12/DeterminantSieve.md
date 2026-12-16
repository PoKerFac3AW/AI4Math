# Counting close rational centers by sieving two linear forms

Use the notation and assumptions of DirectTail.md. In particular L=log N,
N^ε ≤ H ≤ N^(1/6)/L^18 and P=floor(√N/(H L^16)).
For each smooth band one can absorb all distinct prime labels p,q>P satisfying
pq ≤ N/(1+log L) at cost O_ε(NL). The argument below is on paper. The Lean file TriangleSieve.lean proves algebraic parts of the line construction, local root count and quadratic majorant.

## Count at fixed determinant

Take p in [D,2D), q in [E,2E), p≠q, D,E≥P/2. For reduced centers α=a/p and β=b/q in [1/(8H),1/H] let h=aq−bp. For every real J≥1,
  Σ_{0<|h|≤J} Σ_{p,q,a,b : aq−bp=h} log p log q ≪_ε DE J/H.       (1)
No loss in log N appears. Write a=gA, b=gB, gcd(A,B)=1, h=gj. Then A≤2D/(Hg), B≤2E/(Hg), and 0<|j|≤J/g. For each A,B,j having a solution choose one (p₀,q₀); all solutions have p=p₀+Ak, q=q₀+Bk. Since A≥D/(8Hg), the admissible k lie in an interval of length ≤8Hg. Only k yielding two primes in the stated boxes count.

Put W(n)=∏_{l|n prime}(1+2/(l−2)), omitting l=2 and taking positive n. Sieve only at odd primes l not dividing ABj. Each such prime gives exactly two disjoint forbidden roots in k by the nonzero determinant. The number of surviving k is
  ≪_ε Hg W(AB|j|)/L².                                             (2)
Here is a derivation including uniformity in the slopes. Choose z=N^κ with 0<κ<ε/12 and let D₀ consist of squarefree d≤z composed of eligible primes. Write I_l(k) for the forbidden-event indicator. Define
  w_d=∏_{l|d} 2/(l−2),   v_d(k)=∏_{l|d}(1−l I_l(k)/2),   G=Σ_{d∈D₀} w_d.
For counted k, v_d=1 because p,q>z. The uniform residue mean of v_l is zero and of v_l² is (l−2)/2. CRT makes the mean of w_d v_d w_e v_e over lcm(d,e) equal to 1_{d=e} w_d. The summand has modulus ≤de, and an incomplete period costs ≤2z⁴. TriangleSieve.finite_upper thus gives at most (8Hg+2)/G + 2z^6/G² survivors.

To bound G below, form the unrestricted Euler product over eligible primes ≤y=z^c for fixed sufficiently small c>0. Under its normalized weights the expected log d is Σ_{l≤y eligible} 2 log l/l ≤ C log y by Chebyshev. Choose c so this is ≤(log z)/2. At least half the mass then lies on d≤z. The full odd product dominates ∏_{2<l≤y}(1−1/l)^(-2) ≫ log² y by the harmonic series. Deleting primes dividing ABj loses at most W(AB|j|). This proves (2), since z^6≪H/L² and G≥1.

The bound W(AB|j|)≤W(A)W(B)W(|j|) and Σ_{n≤x} W(n) ≪ x follow by expanding the squarefree divisor sum and using ∏_{l>2}(1+2/(l(l−2)))<∞. Multiplying by L² for the prime logs, summing the three independent upper ranges and then g, costs
  ≪ Σ_g Hg · D/(Hg) · E/(Hg) · J/g ≪ DE J/H.
This proves (1), including g large and both signs.

## The signed frequency pairing

Write Z=DE. Restrict henceforth to Z≤N/(1+log L). The individual primes are <N/L² and the singleton terms vanish. Poisson gives packets as in DirectTail.md. Truncate each packet at |Na/p−k/4|≤L^6 with negligible error by Gevrey decay. Only the centers in (1) occur, and overlapping truncated packets require |h|≤8ZL^6/N. Freeze V(k/K) at V(4Nα/K) on each pair. Per pair the error after removing log p log q is ≪ NH/Z · L^12/K by boundedness of the Fourier transforms and the number of k in the support. By (1) the box error is ≪ Z L^18/K (zero if the determinant range is empty). Restore the frozen tails with negligible error. The sum over k now gives the exact quarter-spacing convolution in SignedSelf.md:
  4 e(−Nβ) ∫₀¹ F(u)F(1−u)e(−Nu(α−β))du.
Its modulus is ≪ min(1,1/|y|,L²/|y|²) for y=N h/(pq), by integration by parts and the first and second derivative L¹ bounds. This is where the phase is retained before taking absolute values.

On a dyadic shell J≤|h|<2J, (1) costs after normalization
  ≪ NJ min(1,Z/(NJ), L² Z²/(NJ)²).
Summing shells costs ≪Z(1+log L) per box. The estimate holds for any restriction of the ordered label pairs, so product-cutoff boundary boxes cause no extra cost. For each D the geometric E sum of DE up to the cutoff costs O(N/(1+log L)); there are O(L) choices of D. Total cost is O_ε(NL) including the freezing errors. The residual region has pq>N/(1+log L), hence uv<(9/4)N(1+log L). On this region (1) alone loses the factor DE/N when DE≫N. A bound using cancellation between lines is still missing.

## Additional pruning at products above the cutoff

Further restrict to p,q≤N/L², so no singleton subtraction is needed. In a box Z=DE>N/(1+log L) put G₀=1+Z L (1+log L)/N. Among the retained rational packets remove all pairs with gcd(a,b)≥G₀. This is a restriction on numerator pairs in the packet expansion, not on integers u,v in the original convolution.

Indeed (1) acquires a factor O(1/G₀) by summing g^(-2) only on this tail. Keep the same cutoff in h imposed by overlapping packets. The freezing error in each box becomes O(Z L^18/(K G₀)), now negligible even at large Z. In the restored Fourier integral the dyadic shell estimate gains the identical factor, including the shells J≤Z/N whose costs grow geometrically. Hence the box costs O(Z(1+log L)/G₀)=O(N/L). Summing O(L²) boxes stays within O(NL). This leaves small gcd, including gcd one, at natural determinant length, and the p or q>N/L² singleton range. The local moment identities and product-space factorization in TriangleSieve.lean support the count. Applying the CRT bijection to an actual interval, estimating the Euler product, and the analytic kernel bounds are still paper steps.
