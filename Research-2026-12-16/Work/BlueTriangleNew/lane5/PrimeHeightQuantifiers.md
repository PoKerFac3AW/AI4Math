# Removing primes below √K: what can and cannot be forced on the 1-line

K here is the prime scale, not a zero height unless the relation is specified. These are deterministic statements about true prime phases. They do not assert that any large value of the signed Goldbach triangle occurs. Write y=√K and use s=1+it, with real t.

## 1. A universal separation at every independent height is false

Fix a finite K with at least one prime in (y,K]. For every choice of targets |z_p|=1 and every η>0, there exist arbitrarily large **actual positive zero ordinates** γ such that
  max_{y<p≤K} |p^(−iγ)−z_p| < η.
Indeed the scalar uniform distribution of αγ modulo one for each fixed α≠0 is recalled in Ford–Meng–Zaharescu, https://arxiv.org/pdf/1511.06814 §1. For an integer vector h≠0, α=Σ h_p log p/(2π) is nonzero by unique factorization. The scalar result for |α| and conjugation therefore annihilate every nonconstant Fourier mode of this finite torus in the limit. Approximating continuous functions by trigonometric polynomials proves joint equidistribution. In particular any open target box has positive limiting fraction for fixed K. Equivalently under RH the required scalar Weyl test follows from Landau's fixed-x formula Σ_{0<γ≤T} x^ρ=O_x(T) at x=exp(2π|α|)>1, dividing by √x N(T).

Consequently for every finite set of complex coefficients c_p supported there, sup_γ |Σ c_p p^(−iγ)| = Σ |c_p|. This rules out any fixed proportional separation from alignment at *all independent heights*, even after removal of small primes. No uniform rate in K is implied. In particular this does NOT give a counterexample on the moving range t≈K^A.

Even for the infinite prime tail the normalized quantity
  Z_y(s)=ζ(s)∏_{p≤y}(1−p^(−s))
has unbounded modulus at real heights for fixed y. Indeed |Z_y(1+it)|≥|ζ(1+it)|∏_{p≤y}(1−1/p), and Aistleitner–Mahatab–Munsch https://arxiv.org/pdf/1703.08315 prove |ζ(1+it)|≥e^γ_E(log log t + log log log t)−O(1) at arbitrarily large t. Mertens thus also gives growth on such a sequence for any log y=o(log log t), y→∞. This last result is for real t, not necessarily a zero ordinate.

## 2. Uniform cancellation if prime and height scales are coupled

For fixed A>0, uniformly for 1≤|t|≤K^A, unconditionally,
  Σ_{y<p≤K} p^(−1−it) ≪ 1/(|t| log K) + exp(−c_A (log K/log log K)^(1/3)),      (1)
and the same bound holds for Z_y(1+it)−1. In particular the finite block's normalized weighted phase sum tends to zero (its absolute mass tends to log 2). For log p/p weights the numerator is O(1/|t|) plus a decaying error, and the absolute mass is asymptotic to (log K)/2. This does not say that |ζ| itself decays: the small-prime product has deliberately been removed.

Here are details. The Vinogradov–Korobov zero-free region is given e.g. by Ford, https://arxiv.org/pdf/1910.08205 (1.1), and the direct size bound at σ=1 from (1.2) alone is only O((log |t|)^(2/3)). For x≥y use X=⌊x⌋+1/2 and H=X²(3+|t|). Truncated Perron at 1+1/log X for −ζ′/ζ(z+it) X^z/z gives
  Σ_{n≤x} Λ(n)n^(−it) = X^(1−it)/(1−it) + O_A(X exp(−c_A(log X/log log X)^(1/3))).    (2)
In detail the truncation is O(X² log²X/H) by absolute convergence and minimum log spacing ≫1/X. Shift to Re z=1−d, d=c(log H)^(−2/3)(log log H)^(−1/3), c sufficiently small. All nearby zeros up to 3H have real part ≤1−2d, using compactness at bounded height. On the new edges the local logarithmic derivative formula and unit zero counts give O(d⁻¹ log H), including the pole at distance ≥d. Only the pole z=1−it crosses. Horizontal errors are O(X d⁻¹ log H/H), vertical O(X^(1−d)d⁻¹ log² H). Since log H≪_A log X this proves (2). Replacing X by x costs O(1) by integration of u^(−it); higher powers cost O(√x log²x).

Partial summation with 1/(x log x) now gives the prime sum as the integral of x^(−1−it)/log x plus an error of the stated exponential type, also uniformly with upper endpoint infinity. Indeed in u=log x the error tails are bounded by an integral of exp(−c_A(u/log u)^(1/3)) du, absorbable by reducing c_A. Integration by parts in u bounds the oscillatory integral by 2/(|t| log y). Weight 1/x in (2) gives the log-weighted variant. For the infinite Euler tail add Σ_{p>y,m≥2} p^(−ms)/m=O(1/y) and pass to the line by Abel convergence of the log series from Re s>1, then exponentiate. All statements are pointwise throughout the specified t range. If t approaches zero faster than 1/log K the finite phases instead all approach 1.

On RH, the same contour at 3/4 (instead of 1−d) yields an error O(x^(3/4) log²(x(3+|t|))) in (2), and an error O(y^(−1/4)log²(y(3+|t|))) in (1). Thus even for log(3+|t|)=O((log K)^A) with any fixed A, the phase bound holds with o(1) error under ordinary RH. 

## 3. Limit of the argument

The fixed-scale resonance and coupled-scale upper bound concern different quantifiers. Neither substitutes a maximum for an average. The one-variable prime weight p^(−it) is essential in (2): after inserting arbitrary frequency-dependent coefficients or the true complementary stationary weight of the Goldbach kernel, the logarithmic derivative is no longer the same Dirichlet series. A further transfer estimate would be required before using this result to exclude a genuine triangle peak.

