# Volterra diagonalization and paired cancellation for the actual Euler statistic

Paper result under RH. In lane4/EulerModulus.md take K large, L=1+log K, Y=√K, T=K/L², z=b or b0. Use the same additive kernel and normalization:
   g(x)=(log x) G(log x),   F(x)=∫₀ˣ g(y)dy,
   Q(f,h)=∫_{x,y>0, x+y≤K} f(x)h(y)dx dy,   J(z)=Q(g,g).
The sign for the original triangle is positive here. The analysis below is of J itself. It avoids taking a separate bound for the possible large value F(K/2)².

## 1. Size checks for these two actual inputs

The needed estimates are
   ∫₀ᴷ |g|²≪K,    sup_{K/4≤x≤3K/4}|g(x)|≪L,
   ∫₀ᴷ |F|²≪K²,   sup_{0≤x≤K}|F(x)|≪√K L².                               (1)
Here and below constants can depend on the fixed smooth weight. We give details because the original cutoff is in log x, not x.

Write u=log x, and use the convolution in EulerModulus §2. The total variation of ν_e on any unit interval is O(1) by Chebyshev, for both inputs. Since φ_T(h)=Tφ(Th) is Schwartz at scale 1/T, the part with |h|>1 contributes O_A(|log x| T^{-A}) to g, for any fixed A. This is square integrable even at zero. For |h|≤1 the negative reflection is supported at x≤e/Y, where the crude bound |g|≪T|log x| would not suffice. Its sharper form is given below. The direct part is supported at x≥Y/e.

On each dyadic block x≈R of the direct part, put D=R/T. The absolutely continuous term is O(1) there and the discrete part is bounded by
   C D^{-1} Σ_{n≈R} Λ(n) (1+|x−n|/D)^{-6}.
Here n≈R uses a fixed enlargement, and |log x|/log n is bounded on the contributing triples. This gives O(L) in the central interval by summing the weights on the integer lattice, since D≫L² there. The integral of the product of two individual decay factors is ≪D(1+|n−m|/D)^{-6}. The diagonal sum is ≪R log(2R); for the off-diagonal use
   Σ_{1≤d≤H} Σ_{n,n+d≈R} Λ(n)Λ(n+d) ≪ RH   (1≤H≪R)
from the standard shifted upper sieve and average singular factor (MicrolocalHigh §1; the implied constants absorb the fixed enlargement). Splitting d into dyadic shells gives the weighted off-diagonal ≪RD even for D<1 (then use H starting at 1). Therefore the block power is O(R+T log(2R)). Sum up to K to obtain O(K+TL²)=O(K). For the reflected contribution substitute x=1/r; by evenness of φ the function is the negative of the corresponding direct one at r. Each block now carries the additional weight O(R^{-2}). Summing over all R≥Y/e costs O(Y^{-1}+T log(2Y)/Y²). Thus the singular-looking log endpoint in fact causes no divergence.

The reflected part also has negligible L¹ by the change x=1/r and Chebyshev (the direct L¹ mass on r≈R is O(R) by integrating the displayed majorant). For the direct primitive discard |h|>1 as above. By changing variables inside the convolution it is exactly
   ∫_{|h|≤1} φ_T(h)e^h ∫_{Y<r≤xe^{-h}}(1+h/log r)dM(r)dh
with M or M0 as appropriate. Empty ranges give zero. The h/log r term costs O(K/(TL)) by total variation. For the main inner primitive use the RH prefix supremum and the Cramér bound ∫₀^{eK}|ψ(x)−x|²dx≪K². The lower endpoint costs O(√Y L²) and missing prime powers O(√K), both harmless in L². For M0 the primitive is constant beyond K, a region of x-length O(K|h|) inside [0,K] at each fixed h; this extra L² norm costs O(KL²√|h|). Integrate against |φ_T(h)|, gaining T^{-1/2} on the latter term. This proves (1).

## 2. Exact diagonalization, including the treatment of the midpoint

Let ω_j=π(j+1/2)/K, c_j(f)=∫₀ᴷ cos(ω_j x) f(x)dx, j≥0. For U f(x)=∫₀^{K−x} f(y)dy,
   U cos(ω_j·)(x)=(−1)^j cos(ω_j x)/ω_j,  ∫₀ᴷ cos²(ω_j x)dx=K/2.
In particular
   J(z)=(2/π) Σ_{j≥0} (−1)^j c_j(g)²/(j+1/2).                              (2)
One can equally use the kernel expansion, which is needed for point masses below. Define S(r)=Σ_{j≥0}(−1)^j cos(ω_j r)/(j+1/2). By the odd-harmonic square wave, S(r)=π/2 for |r|<K, zero at |r|=K, and −π/2 for K<|r|<3K. Indeed write each term using sin((j+1/2)(π±πr/K)) and average. The partial sums are uniformly bounded by splitting near multiples of 2π at reciprocal distance and applying summation by parts to the rest. Therefore (S(x+y)+S(x−y))/π gives the triangle kernel at x,y in (0,K), taking value **1/2** on the boundary. Dominated convergence allows finite signed measures on (0,K), with c_j defined by integration against them. For g(x)dx the diagonal has zero product measure.

Write M=K/2, m=F(M). Introduce two signed measures
   μ=g(x)1_{0<x<M}dx−m δ_M,     ν=g(x)1_{M<x<K}dx+m δ_M.
Let l_j=c_j(μ), h_j=c_j(ν). In the half-boundary convention,
   Q(μ,μ)=m²−2m²+m²/2=−m²/2,    Q(ν,ν)=m²/2.
Thus their sum vanishes exactly, even when the individual expressions would exceed the budget. The mixed identity is
   J(z)=(4/π) Σ_{j≥0}(−1)^j l_j h_j/(j+1/2).
Integration by parts on the two intervals cancels the midpoint atoms:
   l_j=ω_j ∫₀ᴹ F(x)sin(ω_j x)dx,   h_j=ω_j ∫_M^K F(x)sin(ω_j x)dx.
At K the cosine is zero. By Bessel for the orthogonal half-integer sines and (1),
   Σ_{j≥0}(l_j²+h_j²)/(j+1/2)² ≪ K.                                         (3)
The proof never asserts an L² bound for either point mass.

## 3. Tail and fixed adjacent pairing

The full low range j≤2⌈L²⌉ costs O(KL²) by (3). For the upper tail take any integer Q₀ comparable to T. In the product l_j h_j of j≥Q₀, the ordinary density-density contribution costs O(K²/Q₀)=O(KL²) by cosine Bessel and (1). The atom-atom term costs O(m²/Q₀) since cos²(ω_j M)=1/2 and the harmonic weights alternate. For the mixed atom-density contributions the relevant kernel is the tail of (S(x+M)+S(x−M))/π, bounded by
   C min(1,K/(Q₀|x−M|))
using the same partial-sum argument, or Abel summation away from M. On the central interval use |g|≪L and elsewhere use ‖g‖₁≪K. Thus their cost is
   ≪ |m| (K/Q₀) (1+L log(2Q₀)) ≪ √K L⁶ ≪ KL².
These estimates justify dropping both ends of the mixed series.

For k from ⌈L²⌉ to ⌈T/2⌉−1 inclusive put
   Ω_k=(2k+1)π/K,    δ=π/(2K),
   C_k(σ)=∫ cos(Ω_k x)cos(δx)dσ(x),     D_k(σ)=∫ sin(Ω_k x)sin(δx)dσ(x).
Exactly c_{2k}(σ)=C_k(σ)+D_k(σ), c_{2k+1}(σ)=C_k(σ)−D_k(σ). Replacing each denominator j+1/2 in this pair by 2k+1 costs O(K) **over all pairs**, by (3) and 2|lh|≤l²+h². Therefore
   J(z)=(8/π) Σ_k [C_k(μ)D_k(ν)+D_k(μ)C_k(ν)]/(2k+1) + O(KL²).               (4)
The fixed pairing eliminates both C-C and D-D products irrespective of their signs. It does not bound the remaining cross-quadrature sum in (4). By EulerModulus the latter signed estimate of order KL² is equivalent to the target. No assumption of independence or of small values at the midpoint is hidden in the pairing.

## 4. Optional ordinary-function centering (independent of the atoms)

An alternative due to the coordinating lane is to put u=+1 below M and −1 above M, and v=0 below M and 1−3(K−x)/K above M. Then Q(u,u)=K²/4−2K²/8=0, Q(v,v)=0, and Q(u,v)=∫₀ᴹ r(1−3r/K)dr=0. Since ∫_M^K v=K/8, the function
   g̃=g−(2m/K)u−(8F(K)/K)v
has both half masses zero. Each Q(g,u), Q(g,v) is O(K^{3/2}) by Cauchy against F(K−x), so J=Q(g̃,g̃)+O(KL²), with no quadratic correction. Both pure half blocks of g̃ vanish. This ordinary-function alternative is useful for zero-frequency cancellation but one must not presume (3) for the modified primitive with the same cost. The atom approach in §§2–3 keeps the original primitive exactly.