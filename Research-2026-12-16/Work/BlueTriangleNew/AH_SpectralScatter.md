# Unconditional removal of a whole coherent stationary family from the true microbox

Use either microbox of AH_RoughGap_MicroCross, more generally a fixed smooth box of AH_SpectralMicrobox satisfying .59≤x≤.72 and 0<η≤.006 with its stated conditions. Fix 0<δ<η/4. Write L=log T, E_w as there, and χ(t) the unit zeta functional-equation factor at 1/2+it. For every fixed J>0 and all complex coefficients |c_{ab}|≤1, with no smoothness or factorization assumptions, one has

 | E_w Y(t) conjugate(χ(t) R(t)) | ≪_J L^−J,
 R(t)=∑_{a,b≤T^.06} c_{ab} (a/b)^(-it)/√(ab).                      (1)

No RH, GRH, separation, or half-grid enters (1). Constants can depend on the fixed smooth tests. The same conclusion holds with fixed log powers multiplying the coefficient bound, and for the explicit stationary phase Ψ of MRCluster instead of χ. This excludes the common Ψ carrier of the countermodel there in the genuine first moment. It does not bound arbitrary ℓ²-normalized coefficients, or the full second moment of Y.

## 1. A signed transfer to small moduli

On support D≤T^.732, D≥T^.59, N≤T^.020, p≥T^.28, and D>N follows automatically; p is prime, D,N positive integers, (D,N)=1. Stirling gives χ(t)=Ψ(t)(1+O(1/T)) at these heights. Indeed, with t=2πTv and X=pDb/(Na), the product phase for Y conjugate(Ψ R) is
 exp(i[2πTv(log(Tv/X)−1)−π/4]).
Uniform stationary phase gives √X e(−X)w(X/T)/T with O(T^−3/2) error for X/T between 1/2 and 4, and arbitrary power error elsewhere. The uniform normalized absolute coefficient sum of YR is ≪L^C T^(.5+δ/2+.020+.06), using pD≤T^(1+δ)N, summing 1/√(pD) over products by the elementary divisor bound in mean, then N and the a,b weights. Thus even the preliminary Stirling error is negligible.

After removing harmless log factors, the resulting sum has weight

 conjugate(c_{ab}) k(D) (log p) · e(−pDb/(Na)) / (T a N),    k(D)=μ(D)D/φ(D),

times smooth functions of u_p,u_D,u_{pD/N} and X/T. The denominator follows from √X/√(pDNab)=1/(aN), not 1/(bN). First reduce a,b to coprime integers: grouping their common multiple replaces c by ∑_r c_{ra,rb}/r, of size O(L). Denote dyadic scales by A,B,R,D₀,P respectively for a,b,N,D,p. Only

                   D₀ P ≍ T R A/B                                   (2)

is needed. In each nonempty box let h=(b,N), l=(a,D). Then l is squarefree, (l,N)=1; write a=l a′, b=h b′, N=hN′, D=lD′. Now (D′,aN)=1, and conversely this condition along with the exterior restrictions exactly enforces the two D coprimalities including squarefreeness against l in k(D). The reduced phase is

              e(−p D′ b′/M),        M=a′ N′ ≤ T^.08.

Here b′ is a unit modulo M and p>M. Its expansion on units pD′ modulo M has for a primitive character of conductor q|M a coefficient of modulus ≤√q/φ(M). Indeed inclusion-exclusion over primes outside q in the unit Gauss sum leaves just the full complementary divisor when the numerator b′ is a unit (and zero if the lift is incompatible); see Unconditional (2). This includes q=1. The same χ_q multiplies D′ and p. Keep the full (D′,aN)=1 until the next step.

## 2. Removing variable coprimality from the long leaf

For any integer W=aN define the multiplicative function H_W by H_W(1)=1 and for prime powers r^e, e≥1,

 H_W(r^e)=1 if r|W,     H_W(r^e)=−1/(r−1) otherwise.

Then k(D′)1_{(D′,W)=1}=(μ*H_W)(D′) by subtracting consecutive prime-power values. Put D′=w₀ z. We may restrict w₀≤T^.20: the tail is charged against the full character coefficient cost as explained below. Its arithmetic weight obeys

 ∑_{w₀>T^.20}|H_W(w₀)|/w₀ ≤ T^−.15 ∑_{w₀}|H_W(w₀)|/w₀^.25
                             ≤ T^(−.15+o(1)).

The last Euler product converges off W since ∑_r r^−1.25 converges, and the factors at r|W have product T^o(1) by the divisor bound. To avoid reintroducing variable unit restrictions on z when using induced characters, the following order is essential. Expand the original unit coefficient using *primitive* χ_q(D′) rather than its lift with the unit indicator: this is exact on units, and the full coefficient k(D′)1_{(D′,W)=1} is already zero on nonunits. Now use its convolution identity. On nonunits the truncated tail must be charged against the sum of the absolute Gauss coefficients, at most √M by Parseval on units (or O(√M L^C) by summing divisors); this factor is harmless here. Thus we obtain the primitive twists χ_q(z), independent of W, with χ_q(w₀) outside. No claim is made that a truncated convolution vanishes on nonunits. The total absolute cost without character factors is O(L^C A) by (2), summing z trivially, so even with √M≤T^.04 the tail costs T^(−.05+o(1)).

## 3. The two large leaves and the true modulus count

For fixed dyadic scales, h,l,w₀ and q≈Q the z length Z≍D₀/(l w₀) is ≥T^(.33+o(1)), P≥T^(.28+o(1)). Both exceed Q² by fixed powers. Separate z and p on enlarged smooth scaled boxes by Fourier series as in Physical §3. All remaining factors have summable majorants uniform in the outer labels: (2) bounds the scaled derivatives of w(X/T), and the other tests are fixed smooth log masks. The leaf sequences μ(z) and log-weighted primes p with their scaled modulations are now independent of q,a,b,N. Take absolute values of their separated sums only at this point. Write U_χ,V_χ for those two sums divided by Z and P respectively.

For each q the number of outer triples a,b,N is at most

      O( (B/h)·(A/l)·(R/h)·τ(q)/q ).

Indeed q|a′N′, so distribute its prime powers into q₁|a′ and q₂|N′ with q₁q₂=q, and count positive multiples in the two boxes. This also covers q sharing primes with both factors; a claimed density 1/q for a fixed a would not suffice. For a single triple the size after extraction of ZP and the Gauss coefficient is

 ≪ L^C (ZP)/(T A R) · √q l h/(A R)
 ≪ L^C √q h/(A B R w₀),

using |H_W(w₀)|≤1 and k(l)≪L^C. Therefore at fixed h,l,w₀ the cost is bounded by

 (L^C/(l h w₀)) ∑_{q≈Q} τ(q)/√q ∑_{χ primitive mod q}|U_χ V_χ|.     (3)

The primitive multiplicative large sieve on each leaf and Cauchy give ∑_{q≈Q,χ} |U_χ V_χ|≪L^C since Q²≪min(Z,P); see the normalization in AH_SpectralPhysical §3. Thus Q>L^B₀ costs O(L^C Q^−1/3) apart from the outside reciprocal weights. For smaller q use the Siegel–Walfisz estimate for μ(z)χ(z), INCLUDING q=1, on the long z leaf, saving any log power by smooth partial summation. This is the usual reciprocal L-function form, not the prime sum with a principal pole. Modulation losses here are polynomial and absorbed by the rapidly summable Fourier coefficients. Choose B₀ large and then the small-modulus saving as large as needed. All h,l,w₀ sums are harmonic and the dyadic losses are fixed log powers. This proves (1).

In particular for R=1, if RH and strong AH hold, Microbox implies E_w Φ conjugate(χ²)→0 by taking T→∞ and then δ↓0. The same transfer works for families of R having uniformly bounded mean square on the tested heights. The signal Φ/χ² is not thereby proved zero: the tested short rational waves are not complete at height resolution 1/T, and no bound on the continuum of omitted modes is asserted. One cannot transfer this last limit through an arbitrary R of growing norm merely by citing (1). The proof keeps both actual long arithmetic leaves and the short denominator, instead of replacing their coefficients by a proxy random phase.
