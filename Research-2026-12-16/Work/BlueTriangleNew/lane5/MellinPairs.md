# A compact Mellin reduction for the actual centered triangle
## Eliminating opposite signs, low heights, high sums and imbalanced zero pairs

Paper result, not a Lean claim. The conclusion is a uniform pointwise reduction under ordinary RH, not GRH, pair correlation or an estimate for a smoothed sequence alone. The final middle range in (R) is still open here. All logarithms are natural. Write e^{it} with angles in radians, not cycles.

Let N be a sufficiently large integer, L=log N, H=L², Y=N/H. Fix any real even smooth function χ supported on [−1,1] with χ(0)=1, and put K(v)=(1/(2π))∫ χ(t)exp(−itv)dt. Thus K is Schwartz, ∫K=1 and ∫K(v)exp(itv)dv=χ(t). Let ρ=1/2+iγ run over the nontrivial zeta zeros under RH, with multiplicity. For positive ordinates use disjoint dyadic blocks [T,2T), T=1,2,4,..., including any finitely many smaller positive ordinates in the first block. For T≥U define

 B(T,U;N) = sum_{γ~T, γ'~U} Γ(ρ)Γ(ρ') N^{i(γ+γ')} χ((γ+γ')/Y) / Γ(2+i(γ+γ')).

Here and below a double sum is ordered; if T=U include all ordered pairs including equal ordinates. Put m(T,U)=2 for T>U and 1 for T=U. The centered triangle S(N)=sum_{a,b≥1,a+b≤N}(Λ(a)−1)(Λ(b)−1) satisfies

 S(N) = 2N Re sum_{exp(L^{2/3})<T≤Y, T/L²<U≤T} m(T,U) B(T,U;N)
           + O_χ(N L²).                                                    (R)

Thus under RH the original assertion is equivalent to an O(L²) bound on the **real part of this one signed sum** uniformly in all large N. The cutoff χ also removes γ+γ'>Y exactly. Do not read (R) as a requirement on each individual rectangle or on the sum of their absolute values.

### 1. Sharp to local: an elementary short average with no new hypothesis

Let r₂(n)=sum_{a+b=n} Λ(a)Λ(b). Uniformly for intervals I in [N/3,3N] of real length D,

 sum_{n in I} r₂(n) ≪ N(D+L).                                             (1)

For clarity here is an upper sieve proof, including the logarithmic cost in the interval average. Prime powers of degree ≥2 in either slot cost O(√N L³) per n by counting; primes ≤z=N^{1/20} in either slot cost O(z L²) per n. For odd n one slot must be even, already covered. For even n sift the integers 1≤a<n excluding 0,n modulo p at each prime p≤z. The number of forbidden residues is ν(p)=1 if p|n, otherwise 2. Let g(p)=ν(p)/p and h(p)=g(p)/(1−g(p)); extend multiplicatively on squarefree integers. Use squarefree d≤z and

 G=sum_{l≤z,squarefree} h(l),
 y_l=μ(l)h(l)/G,   λ_d=g(d)^{-1}sum_{d|l,l≤z,squarefree} μ(l/d)y_l.

Then λ_1=1, |λ_d|≤d, sum_{d:l|d} λ_d g(d)=y_l. Majorize survival by the square of the sum of λ_d over d all of whose prime factors forbid a. The CRT count for a common set of exclusions of modulus q=[d,e] is (n−1)g(q)+O(ν(q)). The main quadratic form is

 sum_{d,e} λ_d λ_e g([d,e]) = sum_l y_l²/h(l)=1/G

by 1/g((d,e))=sum_{l|(d,e)}1/h(l). The total rounding error is O(z^6), using ν([d,e])≤de. For y=z^c with c sufficiently small and fixed, weight squarefree divisors of the product of primes ≤y by h(l). Their normalized mean log l is sum_{p≤y} g(p)log p ≪ log y by Chebyshev. At least half this weight is on l≤z by Markov. Consequently

 G ≫ product_{p≤y}(1−g(p))^{-1} ≫ L² / A(n),
 A(n)=product_{p|n,p>2} (1+1/(p−2)).

Indeed compare with product (1−1/p)^{-2}, bounded below by the square of the harmonic sum to y; modifying ν at p|n introduces the reciprocal of A, and p=2 costs only an absolute constant. Thus r₂(n)≪N A(n) after multiplication by L² and absorption of the power-small errors. Expanding A, summing divisibility counts in I and using Mertens' elementary product upper bound gives
 sum_{n in I} A(n) ≤ D product_{p>2}(1+1/(p(p−2))) + product_{2<p≤3N}(1+1/(p−2)) ≪ D+L.
For the last upper bound one may compare each factor with (1−1/p)^{-1} at convergent product cost, then with its version at 1+1/log(3N); the log of their ratio is O(sum_{p≤3N} (log p)/(p log(3N)))=O(1), and ζ(1+1/log(3N))≪L. This proves (1).

### 2. Exact convolution, derivative, and logarithmic smoothing

For t>0 put E(t)=ψ(t)−t, F(x)=∫_0^x E(t)E(x−t)dt (zero extensions for negative arguments). F is locally absolutely continuous. Direct expansion gives the right derivative

 D(x)=sum_{n≤x} r₂(n) − 2 sum_{a≤x} Λ(a)(x−a) + x²/2.

At integer N this is S(N)+N/2, not S(N). Off the jumps it is the ordinary derivative. By (1) and Chebyshev, |D(x)−D(N)|≪N(|x−N|+L) on [N/e,eN]. We have |D(x)|≪x² for every x>0. Set A(y)=exp(−2y)F(exp y); by Cramér under RH, ∫_0^x E(t)²dt≪x², so A is bounded (the corresponding continuous RH_cramer is in the prior Lean stage). Then

 S(N)= N ∫ K(v) (∂_y+2)A(log N+v/Y) dv + O(N L²).                           (2)

Indeed (∂_y+2)A=D(exp y)/exp y almost everywhere. For |v|≤Y use the preceding local estimate, |exp(v/Y)−1|≪|v|/Y and D(N)≪N². After multiplying by N the error is O(N(H|v|+L)). For the tails, integrate ∂_y by parts in v, using boundedness of A and rapid decay, including the boundary at ±Y; this costs O_A(N(1+Y)Y^(−A)) for any fixed A. The integral with ∂_y on all of R is understood distributionally, i.e. with kernel 2K−Y K'. This matters because K need not have exponential decay.

### 3. Justified use of the real zeta zeros

Write Z(t)=−sum_ρ t^ρ/ρ. It is well defined as an L² limit on (0,x) for each x. Indeed for real frequencies γ in a unit-count bounded dyadic block T (meaning at most O(log(2T)) zeros in each unit interval by the Riemann–von Mangoldt formula), any interval J of length 1 satisfies

 ∫_J |sum_{γ~T} a_γ exp(iγu)|²du ≪ log(2T) sum |a_γ|².                     (3)

Use a translated nonnegative Schwartz majorant of J; after expansion the row sum of (1+|γ−γ'|)^(-2) is O(log(2T)). This argument handles multiplicities and either sign. With a_γ=1/ρ, u=log t, summing the integrals with the geometric weight exp(2u) from log x down shows that each block's L² norm on (0,x) is O(x log(2T)/√T). These norms are dyadically summable. The classical symmetric von Mangoldt explicit formula identifies the resulting limit almost everywhere on t>1:

 E(t)=Z(t)−log(2π)−(1/2) log(1−t^(-2)).

Thus B=E−Z is locally L², bounded on t≥2 with B'(t)=O(t^(-3)) there; no explicit formula on (0,1) has been presumed. We next show A can be replaced in (2) by A_Z(y)=exp(−2y)(Z*Z)(exp y) at cost O(N). Both are bounded globally by Cauchy and their L² bounds. On [N/e,eN] use

 F−Z*Z=2E*B−B*B.

Split B=B₀+B₁ by a smooth cutoff with B₀ supported on [0,3] and B₁ zero below 2, bounded with integrable bounded derivative. Then |E*B₀|≪N by Chebyshev and local integrability, so convolution with 2K−Y K' after normalization and multiplication by N costs O(1+Y)=O(N). The derivative of E*B₁ is O(N) by differentiating the smooth factor. For B*B the term B₀*B₀ vanishes at these x; each remaining derivative is O(1) by differentiating a B₁ factor. These derivative bounds apply in (2) directly, contributing O(N). Equivalently, first use 2K−Y K' on |v|≤Y and integrate by parts for the smooth pieces only; boundary terms are negligible by polynomial growth. The tails are harmless by the two global boundedness statements.

Convolving finite sums for Z by the beta integral and passing to the limit by L² convergence yields
 A_Z(y)=sum_{ρ,ρ'} Γ(ρ)Γ(ρ') exp(i(γ+γ')y) / Γ(3+i(γ+γ')).
The series is absolutely convergent: for same signs its dyadic T≥U contribution in absolute value is O(T U log²(2T) T^(−5/2)), summable; for opposite signs there is the extra factor exp(−π min(|γ|,|γ'|)), with the denominator's polynomial decay in 1+|γ+γ'|. These bounds follow by Stirling. Hence integration against 2K−Y K' is justified termwise. The multiplier (2+i(γ+γ'))χ((γ+γ')/Y) lowers Γ(3+i(γ+γ')) to Γ(2+i(γ+γ')). Opposite signs after lowering still contribute O(1) absolutely: for T≥4U use O(T U log²(2T) T^(−3/2)exp(−π U)) per block, and for comparable heights the exponential alone suffices. Any zero of ordinate zero, if present, would be covered by the same one-fixed-ordinate bound. Negative-negative pairs are conjugate to the positive-positive pairs. This proves the unsigned-range precursor to (R), retaining the sign within the sum.

### 4. Dyadic signed estimate without a pair-correlation hypothesis

We prove uniformly for 1≤U≤T≤Y

 |B(T,U;N)| ≪_χ sqrt(U/T) log(2T) log(2U).                                 (4)

Use a smooth cutoff η supported in (1/2,5) and equal to one on [1,4]. Separate the coefficients a_γ=Γ(1/2+iγ)exp(πγ/2), bounded by Stirling, and put
 W_T(s)=η(s/T)χ(s/Y)exp(−πs/2)/Γ(2+is).
On the indicated blocks the product of a_γ a_γ' W_T(γ+γ') is exactly the required gamma ratio with cutoff. For T bounded (4) follows by enlarging the constant. For other T define Ŵ_T(v)=∫ W_T(s)exp(−ivs)ds. We claim
 |Ŵ_T(v)| ≪ T^(−1) (1+|v+log T|)^(-2).                                   (5)

Indeed with s=T u, Stirling writes the integral as T^(−1/2) times a smooth amplitude supported on 1/2<u<5 with bounded derivatives through order two, against exp(iT[u−u log u−u(v+log T)]). The amplitude bounds are uniform since T/Y≤1; the normalized Stirling remainder may be differentiated by the standard sector expansion or Cauchy's formula on a smaller sector. For bounded |v+log T| the second derivative −1/u is separated from zero, giving another T^(−1/2) by the second derivative test for integrals. For |v+log T|≥4 two integrations by parts yield O(T^(−2)|v+log T|^(−2)) before the outer factor. This proves (5).

Now Fourier invert W_T. On every interval of v of length one the two zero polynomials sum a_γ exp(iγ(log N+v)) have L² norms ≪sqrt(T)log(2T), sqrt(U)log(2U), respectively, by (3). Cauchy on each such interval and the summable envelope (5) prove (4), uniformly in the shift log N. This is a signed estimate, not an absolute sum of gamma ratios.

Summing first in U≤T uses a convergent geometric series. Thus the part log T≤L^{2/3} costs O((1+L^{2/3})³)=O(L²). For U≤T/L² there is an extra factor 1/L in this geometric sum, giving O(L³/L)=O(L²) across all T≤Y. This proves (R). The remaining sum from (4) alone costs O(L³); the missing logarithm has not been silently discarded.

### Sources and distinction from earlier Cesàro results

The classical explicit formula for ψ is used with symmetric summation and only almost everywhere, as in https://wiki.math.ntnu.no/_media/ma3001/2014v/analytisktallteori/vonmangoldt.pdf . Compare Languasco–Zaccagnini, https://arxiv.org/pdf/1206.0251 Theorem 1: their Cesàro formula is stated for k>1, not a license to differentiate its error at k=1 or 0. The convolution derivation in §3 supplies its own k=1 centered identity and an explicit bounded-kernel differentiation step. Goldston–Yang https://arxiv.org/pdf/1601.06902 Theorems 1–2 and Billington–Cheng–Schettler–Suriajaya https://arxiv.org/pdf/2306.09102 Theorem 3 do not by themselves close (R). See Desmooth.md and CesaroExact.lean for the exact discrete derivative criterion.

