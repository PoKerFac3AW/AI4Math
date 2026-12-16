# A triangular obstruction to exact coefficient cancellation, including all equal rational frequencies

This is a finite-coefficient obstruction, not an estimate of unequal near pairs. It applies to linear combinations of the rational microbox tests with general short Dirichlet leaves. Assume ordinary RH for the simple quantitative auxiliary-prime interpolation below; no half-grid assumption is needed. All exponents and the filter are fixed as T→∞.

## 1. Setup

Let σ<1/2, θ<1, L=log T, u_n=log n/L. Use a common smooth filter J which is nonzero in a neighbourhood of 0. For 1≤g≤T^σ let A_g(y) vanish outside [0,θ], be smooth, and satisfy sup_g (‖A_g‖∞+‖A_g′‖∞)≤T^o(1). A prototype is
 A_g(y)=∑_j P_j(g) [−f_j′(y)],
with a fixed finite list of tests and a short leaf P_j(g), e.g. u_g G_j(u_g) on primes or a divisor-bounded arithmetic coefficient. Write k(D)=μ(D)D/φ(D). Consider

 Y(t)=∑_{D>N≥1, (D,N)=1, g≤T^σ} k(D) A_g(u_D) J(u_{Dg}−u_N−1)
                       (Dg/N)^(-it) / (L√(DNg)).

For a reduced fraction n/m let C(n,m) be its FULL coefficient, grouping every representation. Set Δ equal to the supremum of L√(nm)|C(n,m)| over reduced ratios for which the argument u_n−u_m−1 is in a sufficiently small fixed interval around 0. Define the reflected arithmetic functional

 R=∑_{g≤T^σ} (1/g) ∑_{d|g} μ(d) ∫_{1−u_d}^∞ A_g(y)dy.

For the prototype this is precisely ∑_j∑_g P_j(g) b̃_{f_j}(g)/g, the opposite of the reflected main scalar in Microbox when the masks K are one on the chosen short bands. This identification of notation does not assert an analytic reflection for arbitrary rough P_j.

For every fixed ε>0 there is κ₀>0 such that

               |R| ≪ T^ε Δ + T^−κ₀.                    (1)

In particular if two such combinations have identical rational coefficients at the band centre and throughout a fixed open neighbourhood, their reflected scalars differ by o(1). No choice of the short coefficients in this class can turn an EXACT spectral cancellation into a fixed reflected discrepancy. The bound does not concern cancellation merely in a mean norm.

## 2. All equal ratios and one large prime

Extend A by zero in the g index beyond T^σ. Put
 B_g(y)=∑_{r≥1} A_{rg}(y)/r.
Fix z∈[1,1+θ], and for every integer g≤T^σ choose a prime P near T^z/g using the ordinary RH bound for primes in intervals of length O(√X log³X) starting at X. This is an immediate consequence of ψ(X)=X+O(√X log²X) and the prime-power bound in that interval. Thus P>T^σ for large T, and z′=u_{Pg} differs from z by at most T^(-(1−σ)/2+o(1)). Take n=Pg. Choose a prime m not dividing n, with u_m in (z−1+κ,z−1+2κ) for a sufficiently small fixed κ>0. The PNT supplies many choices uniformly since z≥1; omit the O(L) prime factors of n. Take κ so small that |J(z′−u_m−1)| is bounded below, lies within the specified central interval in the sense of its argument, and 1−3κ>σ.

Every representation of n/m in Y has N=rm and Dg_actual=rn. Coprimality (D,N)=1 implies r|g_actual and D|n. Writing g_actual=rj, necessarily j|g because P>T^σ. Conversely every j|g and r with rj≤T^σ and (D,r)=1 gives such a term, with D=P(g/j); the inequality D>N holds since u_n−u_m>σ. IMPORTANT: (D,r)=1 must not be dropped. Consequently with l=g/j, since r<P, the measured coefficient is

 L√(nm) C(n,m)/(J(z′−u_m−1)k(P))
    = ∑_{lj=g} k(l) ∑_{r≥1,(r,l)=1} A_{rj}(z′−u_j)/r.               (2)

This is not the naive convolution k*B. The unit condition on r is addressed next.

## 3. Local difference operators, including the prime 2

Replace z′ by z in the right side of (2) with uniform error T^(-(1−σ)/2+o(1)), by the derivative bound, harmonic summation, and τ(g)=T^o(1). Denote the result by F_g(z). Extend these functions to z≥1; all vanish for z>1+θ since u_g≤σ. Their sup norms are O(Δ+T^(-(1−σ)/2+o(1))). Write H_j(z)=B_j(z−u_j). By inclusion-exclusion on (r,l), writing l=ac where a is the divisor from that inclusion-exclusion, the exact expression is

 F_g(z)=∑_{c|g} k(c) ∑_{a|g/c,(a,c)=1} μ²(a) H_{g/c}(z+u_a)/φ(a).

Equivalently on the divisor lattice of a fixed g this is the commuting product of one operator per prime p|g. On the p-adic exponent e the operator is identity at e=0 and at e≥1 sends a vector h to

       (I+S_p/(p−1)) h_e − [p/(p−1)] h_{e−1},   S_p h(z)=h(z+u_p).

The different primes commute since all shifts commute and their index actions are independent. On z≥1 with upper support 1+θ the shifts are nilpotent. For odd p the norm of the inverse of the diagonal factor is ≤(p−1)/(p−2), by the geometric series. Iterating the lower-bidiagonal recurrence through e therefore costs at most (e+1)(p/(p−2))^e in sup norm. For p=2 the j-fold inverse diagonal is (I+S₂)^−j; the sum of its absolute coefficients is at most binom(M+j,j), where M=⌊θ L/log 2⌋+1, by the negative binomial series truncated at M. The full cost through e is ≤(e+1)2^e binom(M+e,e).

Discard temporarily indices g divisible by 2^⌊λL⌋ or 3^⌊λL⌋, with λ>0 small fixed. On the others the combined cost at 2,3 is ≤exp(O(λ log(2/λ))L+o(L)). For p≥5 one cannot uniformly bound (p/(p−2))^e by a log power at every g. Instead also discard indices divisible by p^⌊λL⌋ for the finitely many 5≤p≤P₀, paying exp(O_{P₀}(λ)L) on the retained indices from those primes. For p>P₀, ∏(p/(p−2))^e≤exp(O(L/P₀)), since ∑ e≪L. The factors ∏(e+1)=τ(g)=T^o(1) are harmless. Choose P₀ large, then λ small, to make the full cost ≤T^ν for any prescribed ν>0, uniformly on retained indices. No discarded index feeds a retained index because inversion only uses divisors. Thus

 ‖H_g‖∞ ≪ T^ν (Δ+T^(-(1−σ)/2+o(1)))

on retained indices. On the discarded ones the trivial bound is T^o(1); their total harmonic mass is O_{P₀}(L 2^(−⌊λL⌋)).

## 4. Undoing the equal multiples

Ordinary finite inversion gives A_g(y)=∑_{r≥1}μ(r) B_{rg}(y)/r. For y≥1−u_d, d|g, the point z=y+u_{rg} is at least 1, so only the half-line controlled above occurs. Summing these bounds in R costs at most a constant times

 ∑_{j≤T^σ} τ(j)^2 ‖H_j‖∞ /j.

By the previous bounds, choosing ν<min(ε/2,(1−σ)/8) proves (1) for some κ₀>0. The argument keeps the coprimality of every equal-frequency representation, uses no hypotheses on phases of distinct frequencies, and specifically does not convert a small smooth height correlation into small individual coefficients.
