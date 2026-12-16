# Primitive near modes with joint logarithmic gcd masks

Paper lemma for AH_SpectralPrimitive.md, NearFull and NearBC.
It concerns the full averaged U×U expansion with the SAME smooth Poisson
extension and the same order of limits (T first, all masks and δ fixed).
It needs no zero hypothesis. NearFull's transfer to the scalar product
of the actual prime colours still uses high-zero RH.

## Statement

Write n=pac k₃k₄, m=ra'c' k₁k₂, G=gcd(n,m), v=n/G, w=m/G.
In the retained Poisson sum let the fixed smooth logarithmic mask depend
jointly on all original log coordinates and on the four numbers

  log gcd(pac k_i,ra'c' k_j)/L,    i∈{3,4}, j∈{1,2}.

One can take smooth products, sums, or the complement of a smooth
partition over the four choices. These four gcds need not equal G.
Then for unequal n,m the same simultaneous bounds hold:

  min(v,w) ≤ N₀       costs O(N₀/(T L²)+T^(−1/2));
  0<|w−v|≤H₀≤L        costs O(H₀/L+T^(−1/2)).

The union costs their sum. Arbitrary bounded weights depending only on
n,m are allowed after folding. No sharp cutoff in the four new variables
is asserted. In particular, after removing a fixed smooth NearBC
component by its own proof one may apply these estimates to the
complement without reintroducing modes already removed. One must NOT
insert the primitive hard cutoff into NearBC's integral in h.

## Local lemma

Apply Near §2 Fourier inversion jointly in ten log coordinates and the
four additional logarithmic gcd coordinates. Compactification of the
new variables is harmless since all retained integers are ≤T^5. The
derivatives in t,z do not hit any gcd, which depends only on integer
labels. With D=2+the norm of the full Fourier parameter we retain
arbitrary powers of D decay as in (I). At fixed n,m the two arithmetic
sums need not factor separately, but after choosing the two prime
labels p,r (boundedly many choices) their coupled sum factors by primes.
Let ℓ≤Z=T^(c₀/D²), c₀ sufficiently small and fixed, so ℓ is neither
p nor r. The multiplicative phase at ℓ is

 exp(i log(ℓ)/L · Σ_{ij} η_ij min(a₁+a₂+b_i, c₁+c₂+d_j)),

where a₁,a₂ and c₁,c₂ are the two Möbius exponents on their
respective sides (each zero or one), b₃,b₄ and d₁,d₂ are the
nonnegative smooth-factor exponents, and |η_ij|≤D. The other phases
are the separated unit twists of Near §3. Let R,S be the exponents
of ℓ in n,m, respectively. Assume R≥S by symmetry.

If R>0 the absolute local sum is at most

       (S+1)^5 C D² log(ℓ)/L.                                   (1)

Indeed, hold one of the ≤(S+1)^3 ordered assignments of the m-side
fixed. Replace each minimum by c₁+c₂+d_j, so the new phase is
independent of the n-side. The signed n-side sum with that replacement
is the coefficient of degree R in

  (1−A₁z)(1−A₂z)/((1−A₃z)(1−A₄z)),    A_i=exp(i ξ_i log(ℓ)/L).

It is bounded by 2d+(R−1)d², d=2D log(ℓ)/L, by expanding the two
quotients. Since R log ℓ≤5L, this is O(D² log(ℓ)/L).
Now restore the phase. Whenever b₃,b₄≥S, every minimum already
equals the replacement. Otherwise at most 8S assignments remain:
for fixed a₁,a₂ the sum b₃+b₄ is fixed, and either b₃ or b₄ is <S.
For each, the phase difference has absolute value ≤4SD log(ℓ)/L.
These errors cost O(S²D log(ℓ)/L) per fixed m-assignment, proving (1).
This saturation argument handles all FOUR masks at once; no independence
of their gcds is required. If S=0 there is no error. If R=S=0 the
coefficient is one.

## No extra logarithm

Take c₀ so small that b_ℓ=(C D² log(ℓ)/L)^(1/2)≤1 for ℓ≤Z,
using the constant in (1). Put

 b(q)=∏_{3≤ℓ≤Z, ℓ|q} b_ℓ,    R₀(q)=∏_{ℓ>Z, ℓ^a∥q}(a+1)^3,
 J(q)=b(q)R₀(q).

At most two of G,v,w contain a given prime, so the factor b_ℓ²
in (1) pays for all the b-factors required there. The factor (S+1)^5
belongs entirely to G because S=min(R,S). If ℓ=2≤Z one may simply
drop b₂². Above Z use ordinary coefficient counts on both sides,
including p,r, and submultiplicativity. The folded coefficient
therefore satisfies

 |U_joint(Gv,Gw)| ≪ J(v)J(w) b(G) τ(G)^5 R₀(G)^2.              (2)

The price of summing the last three factors against 1/G up to T^5
is polynomial in D, uniformly in T. Indeed

  Σ_{3≤ℓ≤Z} b_ℓ/ℓ ≪ D (log Z/L)^(1/2) ≪ 1

by prime partial summation (empty if Z<3); the Euler factors for
small primes are ≤1+C' b_ℓ/ℓ except for the single prime 2, while
the factors above Z are ≤1+C''/ℓ. Mertens bounds the latter product
by a fixed power of D. Thus G summation creates no log T loss.

Finally the randomized two-class upper sieve in Near §3 uses only
0≤b_ℓ≤1 and Σ b_ℓ/ℓ=O(1), so the same shift bound D^C XH/L²
holds for J(v)J(w). Coprimality can be discarded only after (2).
The tiny range min(v,w)<T^.09 is negligible by the oscillatory
factor as in Primitive §3. All other summations and the arbitrary
fixed Fourier decay are exactly as there. This proves the claims.

