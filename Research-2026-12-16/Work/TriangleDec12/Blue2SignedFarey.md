# Nonzero narrow major arcs for the centered Goldbach triangle

Status: paper argument only, not Lean-verified; not a proof of the frozen goal. No GRH. ν=1/10000, B=N^ν, T=N^(1/1000), L=log N; asymptotic statements are for sufficiently large N. e(x)=exp(2πix). Use W(x)=1 on [1,N], (2N−x)/N on [N,2N], zero for x>2N.

Let S(α)=∑_{n≥1}(Λ(n)−1)W(n)e(−nα). The desired triangle equals the unit-circle integral of S²D_N where D_N=[e((N+1)α)−e(−Nα)]/[e(α)−1]. The negative h terms in D_N have zero integral against S². This choice avoids a fictitious h=0 endpoint phase. On disjoint arcs α=a/q+β, 2≤q≤B, (a,q)=1, −q/2<a≤q/2, |β|≤B/N, replacing 1/(e(α)−1) by q/(2πia) costs O(1+q²B/N)=O(1) in the multiplier, so O(NL) in integral by Parseval and Chebyshev. Both endpoints h=N+1 and h=−N must be kept.

## Character envelope

Write Pχ(β)=∑ Λ(n)χ(n)W(n)e(−nβ) with χ primitive of conductor r, including r=1. Exactly on the units, expand e(−an/q) in characters mod q. Passing to primitive characters gives
S=∑_{r|q}∑_{χ primitive r} μ(q/r)χ̄(q/r)χ(−a)τ(χ̄)Pχ(β)/φ(q) + O(q+√q L²).
Indeed |τ(χ̄)|=√r and the formula for the induced Gauss sum follows by inclusion-exclusion on gcd(n,q/r). The difference on prime powers dividing q costs O(L²) for each character; the harmonic sum of W alone costs O(q). Degenerate and exceptional characters are included. Since S≪N, the replacement cost is o(N) even using O(B²) arcs of length 2B/N with O(B) kernel.

Put b_r=N^(−1/2)∑_{χ primitive r}‖Pχ‖_{L²(|β|≤B/N)}. We use ∑_{r≤B} b_r ≪ 1 via log-free zero density.
- Use the classical truncated explicit formula in *difference* form ψχ(x)−ψχ(1), keeping possible exceptional and reflected zeros together in the zero sum. Zero terms are (x^ρ−1)/ρ; this is important for real roots near 0. The usual truncation error O((N/T+1)log²(NT)) uniformly for 1≤x≤2N suffices (apply the formula at x and at a fixed starting point, e.g. 2, absorbing the fixed segment of each zero into O(T log T) if necessary). The pole for r=1 is retained separately. Partial summation against W e(−βx) loses O(B). Even counting O(B²) characters and the length of the frequency interval, the normalized total truncation cost is O(B^(7/2) L²/T + B^(7/2)T L²/N)=o(1).
- The zero densities W(x)x^(ρ−1) on [1,2N] have Fourier L² norm O(N^(σ−1/2)) for σ=Re ρ>39/40 by Plancherel; smaller σ cost O(N^(39/40−1/2)) uniformly. There are ≪T³log T zeros in the latter range even allowing all conductors ≤T. For the former, Thorner–Zaman, arXiv:2208.11123 Thm 1.2, counts all primitive zeros up to conductor T and height T by ≪T^{99(1−σ)}, including exceptional zeros. On strips j/L≤1−σ<(j+1)/L the normalized sum is ≪∑ e^(−j+.099(j+1))≪1. Thus the claimed envelope follows. Constants are not intended to be practical.

## Conductor pairs and the signed m sum

After expansion, the common-window integral ∫Pχ Pχ' e(hβ)dβ is independent of a,q. For every pair let ℓ=lcm(r,r'), q=ℓm. The primitive factors in q/r,q/r' depend only on m; those in −a depend only on a. Apart from unit constants and factors bounded by 1, it suffices to bound
√(rr')/ℓ · ∑_{ℓm≤B} V_m/m · (q/φ(q))² ∑_{1≤a≤q/2,(a,q)=1} U_a/a · e(ha/(ℓm))
by O(L²), with arbitrary |U|,|V|≤1. The negative a case is identical (endpoint q=2 handled directly). √(rr')/ℓ≤1. Cauchy in β and the envelope then give O(NL²) overall.

For m≤M₀=exp(100L/log L), inclusion-exclusion gives ∑_{a≤q/2,(a,q)=1}1/a≪(φ(q)/q)log(2q)+(log L)². Indeed ∑_{d|q}|μ(d)|/d≪log L and ∑_{p|q}log p/p≪log L by splitting at L and Chebyshev. Use q/φ(q)≪log L, so the cost is ≪(L log L+(log L)^4)log(2M₀)≪L². This avoids an extra log L.

For m>M₀ absorb (q/φ(q))²≪(log L)² in the m coefficient and (a,ℓ)=1 in the a coefficient. Insert ∑_{d|(a,m)} μ(d). The d>L^20 tail costs ≪(log L)²L²/L^20. In a=db,m=dn with d≤L^20, the weights give d^(−2)/(bn); b≤L^20 costs ≪(log L)^3 L. On remaining dyadic b≈A,n≈M, the phase is e(Xb/n), X=h/ℓ, with b≤ℓn/2. Cauchy in b, followed by a finite geometric sum over the common interval b≤ℓ min(n,n')/2, bounds the square of the unweighted block by
O(A∑_{n,n'≈M} min(A,1/‖X/n−X/n'‖)).
The row cutoff n≥M₀/d is harmless. It suffices for any interval of length L^{-10} mod 1 to contain ≪ML^{-10} points X/n. Then split at distance L^{-10}; A≥L^20 gives a relative O(L^{-5}) saving on each block. This absorbs all dyadic losses.

## Uniform reciprocal-argument concentration

Here log M≥90L/log L, Y=|X|/M, q≈ℓdM. For q≤B, Y is large. More generally the estimate below works for Y bounded below, so also q≲N in a separated bilinear form. If 1≲Y≤M^{1/2}, monotonicity bounds the count in a length ε interval by O((Y+1)(εM/Y+1)). For Y>M^{1/2}, use Erdős–Turán with frequencies 1≤v≤L^12. Put u=log_M Y. If u≤1.5 the second derivative of vX/x on [M,2M] has size between constants times M^(−3/2) and L^12 M^(−1/2), giving power saving. Otherwise take t=ceil(2(u−1)), H=floor(M^{1−(u−1)/t}). Apply t van der Corput differences in shifts ≤H. Here t≤2log L/90+O(1) and M^.5/2≤H≤M^.75. Apart from a proportion O(M^{-1/(8t)}) of shifts at each stage, each shift is ≥H M^{-1/(8t)}. By integrating the (t+2)nd derivative over the shift boxes, the absolute second derivative after differences lies between M^{−9/8−o(1)} and M^{−1+o(1)}; one can use the explicit ratio 3^{t+3} between bounds on [M,3M], not an uncontrolled k-dependent constant. The final normalized sum is ≪ M^{−.4} by the second derivative estimate. Recursing the normalized elementary van der Corput inequality with absolute constants gives ≪ exp(−c log M/(t 2^t)), smaller than every power of L^{-1}. This yields the required concentration and completes the nonzero major arcs estimate.

## Scope and limitations

No assertion here that local Lean has the explicit formula or log-free density theorem. This treats narrow nonzero rational arcs only, measure O(B³/N); it does not treat the whole band beyond the small-q range. In particular, the reciprocal argument requires separate numerator and multiplier weights and no determinant relation that locks a to a modular inverse. For the all-q decomposition q=gu, q'=gv, Δ=gh, such a lock a≡h v⁻¹ mod u persists. Nor does the concentration estimate help when m is short, unless that part has been independently bounded.

