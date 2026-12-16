# Arithmetic dual III: the resonant diagonal is O(δ) after signed Euler averaging

Paper argument for a genuine part of AH_SemiprimeAudit_TypeII, using the notation of AH_ArithmeticDual.TypeII. No AH, RH, GRH or prime-pair input. The order is T→∞ at fixed δ, then δ↓0. This time **allow** r|ac and r|k₃k₄, including the actual Poisson diagonal. No divisibility exclusion remains.

## 1. Precise scope

As before expand b(m)Λ(n) on both sides, with m=ax, n=cy, m'=a'x', n'=c'y'. Denote A=pac, B=ra'c'. Multiply this exact summand by any fixed smooth compact mask of the log coordinates u_p,u_r,u_a,u_c,u_{a'},u_{c'},u_x,u_y,u_{x'},u_{y'}, with u_n=log n/L. On its support require, for some fixed η>0,

    u_A+u_B ≤ 1−η,
    u_a≤.41, u_{a'}≤.28,
    u_{ax}, u_{cy}>.41,    u_{a'x'},u_{c'y'}>.28.

The mask is smooth across each displayed boundary; there is no assertion of uniformity when mask derivatives grow. One can equally cut away from the boundaries. The original f_i,f_j, both Dδ(v)=D(v/δ), and W are retained. For 0<δ<min(.01,η/4), the resulting component R satisfies

    limsup_{T→∞} |R| ≪_{mask,f,W,D,η} δ.                             (1)

Thus this whole smooth interior cannot contribute the required 1 in the iterated limit. It includes both the old nonresonant example and regions containing an actual r in a short Möbius label or a reflected smooth label. It does not remove components outside these inequalities, nonsmooth boundary layers, or the other terms of the expansion. A restriction depending arbitrarily on individual integers is not allowed.

## 2. The surviving Fourier modes

Before Poisson insert a fixed smooth ρ(x_j) equal to 1 above 1 (including 1), zero below 1/2. If any x_j≤T^.05 its same-side partner is at least T^(2−δ−.05)/max(A,B) ≥ T^(1.05+η−δ), since min(A,B)≥T^.10. This is much longer than the height and admits no good positive dual mode. Thus on the surviving supports and at their stationary points ρ is identically one; the only other appearances of ρ are on bounded dyadic scales with uniform derivative bounds.

Apply §2–3 of AH_ArithmeticDual.TypeII with the upper height cutoff T^(1+η/4) (one may reduce η to at most .04), lower T^.8. For fixed outer labels, Poisson in x,y,x',y' gives positive dual indices k₁,…,k₄ on the stationary ranges; all bad modes are rapidly negligible by the same nonstationary estimates. The extra smooth mask leaves these estimates intact. The joint field gives for nonidentical integers

    |VΨ| = t |log(B k₁k₂/(A k₃k₄))| ≫ T^(2−δ)/(AB t) ≫ T^(η/2).

Hence only B k₁k₂=A k₃k₄ remains. For these modes one must compute the leading stationary amplitude, not discard it.

For clarity let ξ=(a,c,k₃,k₄), υ=(a',c',k₁,k₂), with log coordinates X_i,Y_j respectively. Let α=u_p, β=u_r, λ_t=log(t/(2π))/L. The surviving phase after z_j=2πk_j x_j/t is t Σ ε_j h(z_j) with signs ++−− and h(z)=z−1−log z. Its critical point is (1,1,1,1). The Hessian has determinant 1 and signature 0. The leading contribution before integrating W(t/T)dt/T is therefore

    Σ_{p,r} (pr)^−1/2 Σ_{p∏ξ=r∏υ}
       μ(ξ₁)μ(ξ₂)μ(υ₁)μ(υ₂) G_{t,δ}(X,Y;α,β) / √(∏ξ∏υ).       (2)

Here G is the original smooth mask and all f,D factors evaluated with
    (u_x,u_y,u_{x'},u_{y'})=(λ_t−Y₃, λ_t−Y₄, λ_t−X₃, λ_t−X₄),
times αβ(λ_t−Y₄)(λ_t−X₄), accounting for all four log weights. In particular the two D factors have arguments

    g₁=α+X₁+X₂−Y₃−Y₄+2(λ_t−1),
    g₂=β+Y₁+Y₂−X₃−X₄+2(λ_t−1).

One may multiply by auxiliary smooth compact cutoffs in X,Y equal to one on all relevant nonnegative coordinates. They are independent of δ. The pre-existing colour supports bound α,β away from zero.

Here are details of the asymptotic error. Each dx_j/√x_j gives (t/(2π k_j))^1/2 dz_j/√z_j; the four factors together cancel the (2π/t)² Gaussian factor up to ∏ k_j^−1/2. The remainder is O_δ(t^−1) times the same inverse square-root scale, with fixed enlarged compact ranges. This follows directly by changing variables locally to w=sgn(z−1)√(2h(z)), a smooth chart of derivative one at 1. Fourier inversion of the resulting smooth compact amplitude against the quadratic oscillation gives the leading evaluation at zero, with error bounded by C/t times the integral of |ω|² times the absolute Fourier transform; the latter is uniformly bounded by fixed derivative bounds. The Gaussian identity follows also by inserting a positive Gaussian damping and letting it decrease to zero. Away from the chart integrate by parts. The smooth dyadic partition reassembles at the critical point, and each fixed t,k has bounded overlap. The absolute sum in (2) with bounded labels and no signs is O(L^16): insert (∏ξ∏υ)^−1/L at constant cost and majorize all local coefficients by 1 per tuple. At every prime other than p,r the local factor is 1+16ℓ^(−1−2/L)+O(ℓ^−2); at each forced prime ℓ=p,r it is O(ℓ^−1/2). Sum the remaining 1/(pr) using the bounded log bands. This proves the integrated remainder is o(1). Negative heights give the same leading expression by sign reversal.

## 3. Signed diagonal transfer for a smooth compact test

Write σ=(−1,−1,1,1). For complex s_i,w_j of real part 1 weight each ξ_i by exp(−s_i X_i) and each υ_j by exp(−w_j Y_j). For the unforced diagonal ∏ξ=∏υ the Euler product equals

    H_L(s,w) ∏_{i,j} ζ(1+(s_i+w_j)/L)^(σ_i σ_j).                  (3)

Indeed at each prime ℓ one first-order pairing contributes σ_i σ_j ℓ^(−1−(s_i+w_j)/L), all higher orders together O(ℓ^−2) uniformly. After extraction the local H factor is 1+O(ℓ^−2). At fixed s,w its limit is exactly 1: when shifts vanish each side has local generating function (1−z)²(1−z)^−2=1, and the extracted exponents sum to zero. Dominated convergence therefore gives H_L→1. This argument also applies with the p,r factors omitted from H and the corresponding inverse corrections to the extracted ζ factors, uniformly since both primes tend to infinity.

At ℓ=p the exponent on the right is one greater, giving leading factor p^−1/2 Σ_j σ_j exp(−w_j α) plus O(p^−3/2); at ℓ=r use r^−1/2 Σ_i σ_i exp(−s_i β) plus O(r^−3/2). The outside factor in (2) thus gives 1/(pr). After removing that scalar the limiting transform of the inner weighted expression is

    (Σ_j σ_j exp(−w_j α))(Σ_i σ_i exp(−s_i β))
        ∏_{σ_i σ_j=1}(s_i+w_j)^−1 ∏_{σ_i σ_j=−1}(s_i+w_j).          (4)

There are eight factors of each kind, so no L remains. Convergence after testing is uniform in α,β within the colour bands. Indeed for |Im(s,w)|≤√L the Laurent expansion at 1 bounds (3) by C(1+|Im(s,w)|)^8, using |s_i+w_j|≥2 and cancellation of L powers. For the tail use the O(L^16) absolute product bound after stripping 1/(pr). Fourier inversion of exp(ΣX+ΣY)G on real log coordinates supplies arbitrary polynomial decay at fixed δ, uniformly for λ_t in the truncated range. This proves the transfer to (4), including the interchange with the prime sums. It is unnecessary to assume an Euler product for a masked finite sum: only the exponential tests factor.

## 4. Tangency explains the saving

For a pair i,j let v_ij denote the unit step in both X_i and Y_j, and ∂_ij the corresponding directional derivative. In physical coordinates (4) acts on G by summing with signs σ_i σ_j over translations β e_{X_i}+α e_{Y_j}, then integrating the function

    [∏_{σ_l σ_m=−1}(−∂_lm)]G

at that translation plus Σ_{σ_l σ_m=1} t_lm v_lm, over the eight independent t_lm≥0 with Lebesgue measure. This is immediate on exponentials and follows on smooth tests by the preceding inversion, with the real shifts ensuring absolute convergence.

For every negative pairing (one Möbius and one dual label), both ∂_lm g₁ and ∂_lm g₂ are zero. Thus **no derivative ever hits either narrowing D factor**. For every positive pairing, ∂_lm g₁=∂_lm g₂=1 in the Möbius–Möbius block, and −1 in the dual–dual block. Hold seven variables fixed; the eighth must lie in an interval of length at most 2δ. The compact support bounds all the other variables because all ray coordinates and translations are nonnegative. The smooth differentiated factors outside D are bounded independently of δ and t. Each integral is O(δ), even on the true resonant arithmetic diagonal. Summing 1/(pr) over the fixed bands and integrating |W| proves (1).

Input references: Google DeepMind formal-papers 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275, PaperLib/Analysis/Asymptotics/StationaryPhase1D.lean (nonstationary integration by parts) and PaperLib/NumberTheory/EulerProduct/MertensFirst.lean (prime harmonic sums). The joint Poisson field, signed eight-ray transfer and mask tangency here are paper arguments, not Lean verified. No estimate for the entire unsmoothed remainder is inferred.

