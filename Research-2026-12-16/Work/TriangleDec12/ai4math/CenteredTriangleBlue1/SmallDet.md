# A strict off-diagonal subrange via CRT and additive spacing

This note proves a partial estimate for the signed middle-band sum of Farey.md, not the complete frozen theorem. It uses no pair-correlation conjecture and does not require the Weil bound. The proof is mathematical, not a Lean verification.

## Region and assertion

Use N large, M=4N, L=log N, F and the rational packets P_{a/q} of Farey.md. Fix 0<ε≤1/10. Let w be fixed smooth with compact support in [1,2]. Consider the contribution of distinct reduced packets to

Σ_k w(k/K) i^(−k) YF(k)²/k,    N^(1−ε/4)≤K≤N/log²N.

The claim applies to smooth bands, not arbitrary sharp subintervals. Write q=g u, q′=g v with (u,v)=1; let U≤u<2U, V≤v<2V dyadic for each g. Keep exactly the following subregion and its transpose:

* U≥N^ε, V≥U N^ε, g U V≥N^(1+ε);
* a v−a′u=h, 0<|h|≤N^(ε/8).

All retained q,q′ are at most 3N/2. Summed over g, U,V,h, and even logarithmically many such K, the contribution is O(N^(1−ε/8+o(1))). This is a strict subrange estimate; g need not be bounded. All o(1) are as N→∞ at fixed ε.

## Freezing the angular weight

Expand each packet into its two components with S_j, j=0,1, and coefficients c_j(q) bounded by N^o(1)/q and supported on squarefree q. For α=a/q, β=a′/q′ one has |α−β|=|h|/(guv)≤N^(−1−7ε/8). Define the smooth periodic function W(x)=w(Mx/K)/(Mx/K) on 0≤x<1, zero at the origin. The original k weight is W(k/M)/K.

Parseval gives ‖S_j(k/M−α)‖₂≪N over one full period of k; differentiating in α costs at most O(N²) in this norm. Thus replacing β by α in the second factor costs O((N²/K)N^(−7ε/8)) before multiplying the c's, by Cauchy. Freeze W(k/M) to W(α): on M‖k/M−α‖≤L⁵ the error in W is O(L⁵/K), and elsewhere S_j is negligible to arbitrary powers by the Gevrey estimate of Farey.md. This gives a further O((N²/K)L⁵/K) cost per pair. One full period of k may now be summed exactly:

Σ_{k mod M} i^(−k) S_j(k/M−α) S_l(k/M−α)
= e(−Nα) M Σ_{1≤n<N} F(n/N) F(1−n/N) log^j(n/N) log^l(1−n/N).

Indeed n+n′<3N, so the sole possible residue N modulo M is N. The right-hand scalar apart from the phase is O(N²), by Cauchy or Parseval.

For fixed g,h,U,V there are O(gUV) choices of u,v and numerator shifts. Each coefficient product is ≪N^o(1)/(g²UV). Consequently the two preceding replacement errors total at most

N^o(1) (N²/K) N^(ε/8) (N^(−7ε/8)+L⁵/K) Σ_{g≤3N/2} 1/g ≪ N^(1−ε/2+o(1)),

including all dyadic boxes. One may use the exact count for the original pairs before dropping the numerator range restriction.

## Reduction to a periodic inverse sum

Since q,q′ are squarefree, g,u,v are pairwise coprime. For a residue s mod g, impose (s,g)=1. The numerator a mod gu is determined by a≡s (mod g), a≡h v⁻¹ (mod u). Then a′=(av−h)/u is an integer. The conditions (a,u)=(a′,v)=1 are equivalent to (h,uv)=1, and (a′,g)=1 means (sv−h,g)=1. These latter restrictions separate into the u and v coefficients for fixed g,h,s. On the support of W(α), α≥K/M and α≤2K/M; the small shift |h|/(guv) ensures 0<β<1. Therefore no numerator-range restriction is lost when extending to all the stated CRT classes after freezing. Write residues of inverses with an overbar. Then

α ≡ s ū/g + h ĝ v̄/u (mod 1),

where ū is taken modulo g and ĝ,v̄ modulo u, and a trivial modulus contributes zero.

For any fixed B the Fourier coefficients of W obey
|Ŵ(m)|≪_B (K/M)(1+|m|K/M)^(−B)
by scaling and integration by parts. Their ℓ¹ norm is O(1), and |m|≥N/2 contributes O_A(N^(−A)) for arbitrary A by taking B large, including m=N. For |m|<N/2 put t=(m−N)h≠0, |t|≤2N^(1+ε/8). Absorb e((m−N)s ū/g) into the u coefficients, which have modulus at most one after extracting the common N^o(1)/(g²UV). The remaining sum is

Σ_{v~V} b_v Σ_{u~U} a_u f_u(v),    f_u(v)=1_{(v,u)=1} e(t ĝ v̄/u),

with |a_u|,|b_v|≤1 and a_u supported on squarefree u coprime to g. The v-sum may be over all v~V by putting b_v=0 at excluded indices.

## The CRT spectral bound

Expand f_u(v) into characters e(bv/d) at reduced frequencies b/d with d|u (include 0/1), writing c_u(b/d) for the normalized Fourier coefficient. For a fixed d|u put r=u/d. Since u is squarefree, (d,r)=1. In the coefficient calculation via the Chinese remainder theorem, the r-coordinate is an untwisted inverse sum, of normalized magnitude |c_r(t)|/r where c_r(t) is a Ramanujan sum. It is ≤gcd(t,r)/r by the squarefree product formula. The d-coordinate varies over an ordinary normalized finite Fourier transform as b varies modulo d, with input modulus at most one. Parseval therefore gives

Σ_{b mod d,(b,d)=1}|c_u(b/d)|² ≤ (gcd(t,r)/r)².

Form C(b/d)=Σ_{u~U,d|u} a_u c_u(b/d). Cauchy costs O(U/d) repetitions for a fixed reduced frequency. Hence

Σ_{b/d}|C(b/d)|²
≪ Σ_{u~U} Σ_{d|u} (U/d) (gcd(t,u/d)/(u/d))²
≪ U Σ_{r≤2U} gcd(t,r)²/r²
≤ U Σ_{j| |t|} Σ_{m≥1} 1/m²
≪ U τ(|t|) = U N^o(1).

Here U/d≤r, there are O(U/r) choices of u divisible by r, and gcd(t,r)²≤Σ_{j|t,j|r} j². In particular there is no assumption that t is coprime to the moduli.

The distinct reduced frequencies have circular spacing at least 1/(4U²). Expanding the squared v norm and bounding the finite geometric sums by min(2V,1/‖α−β‖) gives row sums O(V+U² log(2U)); apply 2|xy|≤|x|²+|y|². It follows by Cauchy in v that the inverse sum is at most

N^o(1) √(V(V+U²)U) = N^o(1) U V √(1/U+U/V) ≪ N^(−ε/2+o(1)) U V.

## Summation and scope

Reinsert the factors N²/K and N^o(1)/(g²UV), sum over at most g choices of s, over |h|≤N^(ε/8), over g with harmonic weight 1/g, over the logarithmically many boxes and over the absolutely summable Fourier expansion. The result is

≪ N^(o(1)) (N²/K) N^(ε/8) N^(−ε/2) ≤ N^(1−ε/8+o(1)).

The argument does not handle comparable u,v, natural determinant length |h|≈guv/N, or the lower part of the middle band. At natural determinant length the packet shift is no longer negligible and a termwise sum over h is too costly. In particular q≈q′≈N, g=1, h≈N remains outside this result. This subrange does not suffice for a full submission.

