# All reduced hyperbolic ratios for the same Selberg contraction

Supplement to NearDilationSieve.md, under the same hypotheses. Let L=log R and write d=gu, e=gv, g=gcd(d,e). In addition to the near-diagonal strips of that note, one may discard at total absolute cost O(K L²) all 2≤d,e≤D with d≠e in the following union:
  (a) u,v≥2 and uv≤(L/log L)²;
  (b) all prime factors of uv belong to any one fixed finite set of primes.
The latter includes all powers of any fixed prime as exact ratios. The common divisor g can be arbitrarily large within the original summation. No assertion is made that all integer ratios v/1 are captured.

## Proof

Use the exact Fourier majorant (3) of NearDilationSieve with the same smooth H. For U≥1 put
   G(n)=∏_{p|n} min(2,U log p/L),       Z(n)=G(n) n/φ(n),       Z(1)=G(1)=1.
All bounds below may carry a factor C(1+U)^C, absorbed at the end by Schwartz decay. For coprime u,v, every prime dividing uv occurs at least once in gu or gv. If also p|g there is one additional factor ≤2. All other primes of g occur twice. Hence
   Σ_{g≤D} G(gu)G(gv)/g
   ≤G(u)G(v) ∏_{p|uv}(1+2/(p−1)) ∏_{p≤D,p∤uv}(1+G(p)²/(p−1))
   ≪ (1+U)^C Z₂(u)Z₂(v),                                                    (1)
where Z₂(n)=G(n)(n/φ(n))². Indeed 1+2/(p−1)≤(1−1/p)^{-2}, and the second product is polynomial in U: for p≤exp(L/U) use Σ_{p≤x} log²p/p≪log(2x)² and for the rest use Mertens and log D≪L. If exp(L/U)<2 the latter bound follows from L≪U directly. Using G(p) rather than G(p)² gives in the same way
   Σ_{n≤D} Z₂(n)/n ≪ (1+U)^C;                                               (2)
the extra (1−1/p)^{-2} changes the exponent sum by O(1) since G(p)≤2.

For all 2≤W≤D,
   Σ_{2≤n≤W} Z₂(n)/√n ≪ (1+U)^C √W/L,   Σ_{2≤n≤W} Z₂(n)/n ≪ (1+U)^C log W/L. (3)
To see the first bound, expand log n over exact prime powers p^k∥n. By multiplicativity and nonnegativity,
   Σ_{n≤W} Z₂(n) log n
    ≤ Σ_{m≤W} Z₂(m) Σ_{p^k≤W/m} Z₂(p) k log p.
The inner sum at x=W/m costs O((U/L)x log(2x)), since Z₂(p)≤4U log p/L and Σ_{p^k≤x} log p≪x, k log p≤log x. Apply (2), divide by log n on W/2<n≤W, and sum dyadic blocks geometrically with weight n^{-1/2}. The second bound follows by the same dyadic argument with n^{-1}.

For P=(L/log L)² apply (3) twice:
   Σ_{u,v≥2, uv≤P} Z₂(u) Z₂(v)/√(uv)
      ≪ (1+U)^C (√P/L) Σ_{2≤u≤P} Z₂(u)/u
      ≪ (1+U)^C √P log P/L² ≪ (1+U)^C/L.
For a fixed finite prime set S, Σ_{n≥2, p|n⇒p∈S} Z₂(n)/√n ≪_S (1+U)^C/L
by the finite product ∏_{p∈S}(1+Z₂(p)/(√p−1)) minus one. Thus case (b), including either u=1 or v=1 but excluding both equal to 1, has the same allowance. In (1) and the sums choose U=1+|u₁|+|u₂| for the two Fourier integration variables in the weight majorant. Integrate; this proves
   Σ_{(a) or (b)} |a_d a_e|/√(de) ≪ 1/L.
Finally apply |B(K/d,K/e)|≪K log³(2V)/√(de) from NearDilationSieve §4. This gives the stated cost and leaves the same signs in every remaining term.