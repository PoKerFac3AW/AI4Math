# Middle-band reduction to signed Type II squares

This is an analytic reduction, not a Lean proof of the unresolved signed estimate. It uses only RH and the standard theorems already identified in Ranges.md. All frequency sampling below uses the same global period M=4N; no local period substitution is made.

## Parameters, cutoff and the target

Use natural logarithms, e(x)=exp(2πix), E(t)=ψ(t)−t, z(a)=Λ(a)−1 for a≥1 and zero otherwise. Work for sufficiently large N; finitely many smaller N are harmless by increasing the target constant. Put

L=log N, δ=L⁻², Y=δN, K₀=exp(L^(2/3)), K₁=N/L².

Take fixed real smooth cutoffs 0≤φ,χ≤1 on the nonnegative half-line, with φ=1 on [0,1], φ=0 on [3/2,∞), χ=0 on [0,1], χ=1 on [2,∞), and derivative norms ≤ C^(r+1)(r!)². These can be constructed by translating and dilating the distribution function of the sum of independent uniforms on [0,c/j²], j≥1, c chosen so the total width is one. Indeed, differentiating the first r uniform measures once each costs total variation ∏_{j≤r}(2j²/c), with a continuous distribution function from the remaining independent tail. This bounds every derivative of the resulting distribution function; finite-difference convolution gives the same argument without probabilistic notation.

Define F(x)=φ(x)χ(x/δ), extended by 0 for x≤0. Write X(k)=Σ_{a≥1} z(a)φ(a/N)e(ka/M), YF(k)=Σ_{a≥1} z(a)F(a/N)e(ka/M), D(k)=X(k)−YF(k). Use disjoint blocks B_K={k: K≤k<2K, K₀<k<K₁}, K=2^j, ignoring empty blocks, so K>K₀/2 and K<K₁. The signed middle expression from Ranges.md is

Σ_K Σ_{k∈B_K} Im(i^(−k) X(k)²)/k.

## Removing the left endpoint at the target cost

The sequence for D has weight w(a)=φ(a/N)(1−χ(a/Y)), identically 1 up to Y, zero from 2Y onward, with |w(a+1)−w(a)|≪1/Y. For large N, 2Y≤N. Set h=⌊N/(2K)⌋. Then N/(4K)≤h≤Y, since K>K₀/2 and K₁=o(N). The sums S(t)=Σ_{j=1}^h w(t+j)z(t+j) are supported in 1−h≤t<2Y, so there is no collision modulo **4N**. Their Fourier multiplier for |k|≤2K has modulus ≥2h/π because |k|h≤N. Thus

Σ_{k∈B_K}|D(k)|² ≪ (4N/h²) Σ_t |S(t)|².

Negative t in the support give S(t)=E(t+h) exactly, since t+h≤h≤Y. Their total squared contribution is ≪h² by the RH Cramér integral, with the integer conversion E(u+s)=E(u)−s for 0≤s<1. For t≥0 put R=⌈2Y⌉ and use

S(t) = w(t+h)(E(t+h)−E(t)) + Σ_{j=1}^{h−1} (w(t+j)−w(t+j+1))(E(t+j)−E(t)).

The first part contributes at most J(R,h)≪Yh log²(2R/h) by the RH Selberg integral (Goldston–Yang, https://arxiv.org/pdf/1601.06902, Lemma 6). The discrete equality with the integral is exact since h is integral. The second part contributes ≪ (h²/Y²) Σ_{0≤u≤R+h}|E(u)|² ≪ h², by Cauchy and Cramér. Since R/h≪K and h≤Y, combining with the global bound in Ranges.md gives

Σ_{B_K}|D|² ≪ Y K log²(2K),   Σ_{B_K}|X|² ≪ N K log²(2K).

Consequently Σ_{B_K}|X²−YF²|/k ≪ √(NY) log²(2K) by Cauchy, including both the mixed term and D². Summing dyadically costs O(√δ N L³)=O(N L²), not O(N L³). This is why removing a small endpoint suffices even for the sharp original problem.

## Uniform Type I cancellation, including the entire smooth mean

For each B_K put U=V=⌊√(N/(2K))⌋, so U,V≥1 and UV≤N/(2K). In fact any integers U,V≥1 with this product bound work. For q≤N/(2K) and k∈B_K put θ=kq/(4N)∈(0,1/4]. Define g(t)=F(qt/N) or F(qt/N)log t for t>0, extended by 0 elsewhere. Its support is contained in [δN/q,3N/(2q)], with δN/q≥2δK→∞. In particular log t is nonsingular. Leibniz, the cutoff derivative estimate, and |(log t)^(j)|=(j−1)!t^(−j) for j≥1 give for r=⌈L⌉

‖g^(r)‖∞ ≪ L (C q/(δ N))^r (r!)².

The r-th forward difference has the integral formula Δ^r g(m)=∫_[0,1]^r g^(r)(m+t₁+⋯+tᵣ) dt. There are O(N/q+r+1)=O(N/q) potentially nonzero differences because N/q≥2K≫r. Thus

Σ_{m∈ℤ}|Δ^r g(m)| ≪ (N/q)L (C q/(δ N))^r (r!)².

Repeated discrete summation by parts, with |1−e(θ)|≥4θ=kq/N, yields

|Σ_{m≥1}g(m)e(kqm/M)| ≪ (N/q)L (C r²/(δ k))^r.

Since log k>L^(2/3), the logarithm of the last factor is at most −½ L^(5/3) for N sufficiently large. All these estimates are uniform in q,K,k. In particular they beat every fixed negative power of N. No use of a fixed-ε Mertens estimate is hidden here.

## Exact two-variable coefficients

With * denoting Dirichlet convolution, 1 the constant arithmetic function, and ε the unit, μ*1=ε and 1*Λ=log give

Λ = μ_{≤U}*log − μ_{≤U}*Λ_{≤V}*1 + Λ_{≤V} + μ_{>U}*Λ_{>V}*1.

Indeed expand μ*log and substitute μ_{>U}*1=ε−μ_{≤U}*1 where the Λ factor is short. The first Type I sum has q=d≤U and weight log m (equivalently log(a/d), not log a); the second has q=dℓ≤UV, with d≤U and ℓ≤V. Their exterior absolute coefficient sums are bounded by U and U ψ(V)≪UV respectively. The standalone Λ_{≤V} vanishes identically because V≤N/(2K)<δN. The centering −1 uses q=1 in the same discrete summation bound. Thus the entire smooth mean, its nonconstant part, and both Type I pieces have been handled together, not assumed away.

Put α_U(d)=μ(d)1_{d>U} and β_V(m)=Σ_{ℓ|m, ℓ>V}Λ(ℓ)=log m−Σ_{ℓ|m, ℓ≤V}Λ(ℓ). Then 0≤β_V(m)≤log m and β_V(m)=0 for m≤V. Define

B(k;K)=Σ_{d>U, m>V, δN<dm<3N/2} μ(d) β_V(m) F(dm/N) e(kdm/(4N)).

For every fixed A, YF(k)=B(k;K)+O_A(N^(−A)) uniformly in all blocks. In particular the mixed and squared errors are negligible after summing, e.g. use |YF|≪N by Chebyshev and A=10. The last sufficient estimate, with all signs still present, is

|Σ_K Σ_{k∈B_K} Im(i^(−k) B(k;K)²)/k| ≪ N(log N)².

This last inequality is NOT proved here. Taking absolute values block by block with RH Selberg alone gives only N(log N)³. All lower/upper cutoff errors and Type I costs above are already at or below the requested order.


## Why averaging the two cutoffs does not improve the estimate

For this check use real cutoffs R=N/(2K), L₀=log R, U=exp u, V=R/U with u∈[0,L₀]. Integer inequalities use the floors, so the bound UV≤R and all estimates above remain valid. Put a=log d, b=log ℓ. The length on which d>U and ℓ>V is exactly

(a+b−L₀)₊ − (a−L₀)₊ − (b−L₀)₊.

For all three terms replace the positive part by its linear argument, **only after passing to the smoothed frequency sum**. The first correction is supported on dℓ≤R, so after combining via μ*Λ=−μ log it is a Type I progression with modulus dℓ. The second correction d≤R multiplies log(n/d) after summing Λ over the remaining divisors, also Type I. The third correction ℓ≤R has the factor (μ*1)(n/ℓ)=ε(n/ℓ), so vanishes because n>δN>R. Polynomial factors in log N are absorbed by the uniform Gevrey decay.

Writing μ log and Λ log for pointwise products, (μ log)*log=−Λ*Λ and −(μ log²)*1=Λ log−Λ*Λ, by logarithmic differentiation of the convolution identities (or Leibniz for the arithmetic operator f↦f log). Therefore the three corresponding coefficients are, respectively,

1. Λ(n) log n − (Λ*Λ)(n) − L₀Λ(n);
2. −(Λ*Λ)(n) − L₀Λ(n);
3. Λ(n) log n − L₀Λ(n).

The first minus the next two is exactly L₀Λ(n). Dropping the clipping terms would have created a spurious improvement. Uniform averaging in u simply returns the starting sum up to the negligible centering. No new bound follows.

## Three levels of evidence and handoff

1. **Verified Lean components** (Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, see imports-and-hashes.txt). Transfer.lean has exact sharp diagonal expansion and a conditional implication from two analytical estimates with the same main correction. Finish.lean contains the exact finite sawtooth formula and a conditional implication from its three spectral bounds. Edge.lean proves the unconditional von Mangoldt boundary bound. They are independent modules/alternative routes, not a final proof. In particular the finite Fourier formula with period 2N in Finish.lean is not the period 4N smooth argument of this note.
2. **Mathematical reductions, not Lean-checked here.** Ranges.md and the present note prove on paper that, under RH, the frozen triangle T equals −(1/π) times the displayed signed Type II sum plus O(N log²N). The factor is from conjugate pairing and 1/(4N(1−e(k/(4N))))=i/(2πk)+O(1/N). These reductions invoke analytic results (including RH Cramér/Selberg integrals and an unconditional prime-pair sieve upper bound), not established as available in the frozen Lean import set.
3. **Outstanding before submission.** The signed Type II quadratic bound by C N log²N for a single uniform C is not proved. Neither RH mean-square alone nor uniform averaging over log U supplies that final cancellation. A formal submission would also need the analytic machinery justified in permitted Lean imports and connected to the exact frozen theorem. No final theorem, submission, or acceptance is claimed.

