# Arithmetic dual XIV — cancellation on the original product equality, before reflection

This is a different diagonal from AH_ArithmeticDual.FullEquality. Work with the two full fixed positive-width colour bands and the original smooth averaged four-label coefficients in AH_ArithmeticDual.EulerAppendix §C. Keep both Dδ, the colour profiles and W normalization. No hypotheses on ζ are needed. In the bΛ × bΛ product impose exactly
    p a c x y = r a' c' x' y'.                                        (P)
Let its signed contribution be E_phys. Allow any extra fixed smooth compact mask in the original log_T coordinates. Then for a finite, possibly signed constant C_phys independent of δ,
    lim_{T→∞} E_phys(T,δ) = δ C_phys + O(δ²).                          (1)
The same conclusion without the extra masks holds for the complete averaged Z × Z physical equality. The order of limits is fixed δ first, then δ→0. The distinction between a single selected Möbius label and the full sum is real: for suitable nonnegative colours and a=a'=1 alone, even the original physical equality contributes ≫δ log T in the full bands (§3).

## 1. Eight normal derivatives and a vanishing corner

In (P), F(0)=1. Take X=(u_a,u_c,u_x,u_y), Y=(u_a',u_c',u_x',u_y'), α=u_p, β=u_r, σ=(−1,−1,1,1) (primes on the Y coordinates mean primed labels). Let G(X,Y;α,β) include all smooth terms, the two signs from the outer minus factors multiplied together, the normalized weights αβ X₄Y₄ and the optional mask, but not the Dδ factors. Insert fixed compact cutoffs equal to one on [0,2.1] as needed. The remaining factors are
    Dδ(g₁) Dδ(g₂),   g₁=α+Σ X_i−2,    g₂=β+Σ Y_j−2.
By Euler §3, with no stationary calculation now required, the signed limiting measure at fixed α,β, after removing 1/(pr), acts as
    Σ_{i,j} σ_iσ_j ∫_{t∈[0,∞)^8} (∏_{n∈N} (−∂_n))(G Dδ(g₁)Dδ(g₂))
                                  (b_ij+Σ_{h∈P}t_h v_h) dt.          (2)
Here v_lm=e_{X_l}+e_{Y_m}, ∂_lm is its directional derivative, P,N are the eight positive and eight negative pairings by σ_l σ_m, and b_ij=β e_{X_i}+α e_{Y_j}. Indeed the multiplicative coefficients on both sides of (P) are precisely μ,μ,1,1. Their unforced local series at coincident shifts is 1, the first-order exponent at an unmarked prime is σ_l σ_m for each pairing, and the two forced primes give exactly the translations in (2). The Laurent expansion, absolute tail and uniformity in the colour exponents are those of Euler §3. Thus summing over p,r gives integration of (2) against dα/α dβ/β by prime harmonic convergence at fixed δ.

Here the original distinction from FullEquality matters: **every** ∂_n differentiates both g₁ and g₂ with value +1, not zero. Fix any bijection h:N→P. In (2) write each −∂_n as
    −(∂_n−∂_{h(n)}) − ∂_{h(n)}.
The first summand annihilates functions of g₁,g₂; the second is minus the derivative with respect to a distinct integration variable. Expand the product. For any subset S⊆N choosing the second term, integrate out those |S| distinct variables by the fundamental theorem of calculus. Upper endpoints vanish by compact support, lower endpoints have positive sign. All remaining tangential derivatives commute and hit only G. On each face the two arguments coincide:
    g₁=g₂=α+β−2+Σ_{h∈P \ h(S)} t_h.
The zero-dimensional face vanishes exactly since α+β≤.55. On each remaining face at least one integration variable survives, giving the factor O(δ). In particular the large factors from formally differentiating Dδ never enter.

Explicitly with k=8−|S|≥1, write t=R v on the k surviving axes, Σ v_h=1, v_h≥0. Use the ordinary first k−1 simplex coordinates (unit mass convention for k=1); dt=R^{k−1} dR dv. Let B_{ijS}(R) be the integral in v of R^{k−1} times the indicated product of the remaining negative tangential derivatives of G evaluated at b_ij+R Σ v_h v_h^{dir}, where v_h^{dir} means the pairing vector. This function and its first derivative are uniformly bounded near R₀=2−α−β≥1.45. The radial integral is
    δ B_{ijS}(R₀) ∫D(z)² dz + O(δ²).
Summing these expressions with signs and the stated prime harmonic measures gives C_phys in (1). For a complex non-real test with a conjugated second factor use |D|².

## 2. Prime powers and the two different remainders

For the full averaged Z replace either side by the prime-power subtraction in EulerAppendix §C. Its long argument q is a prime power ℓ^k with k≥2 and q≥T^1.85 on the first colour, ≥T^1.60 on the second. For fixed q,p,r the other argument is determined by (P); its total normalized coefficient is T^o(1) by the divisor bound. The denominator on equality is the common product. Hence when the first side is a prime power the absolute contribution is at most
    T^o(1) (Σ_p 1/p) T^.40 Σ_{ℓ^k≥T^1.85, k≥2, ℓ^k≤T^2.01} 1/ℓ^k
       ≪ T^(.40−.925+o(1)).
The reverse bound is T^(.15−.80+o(1)). The prime power tails follow by counting O(X^1/2 log X) powers up to X, then partial summation. This covers the common prime-power case as well.

For the bΛ × bΛ block only, let J be its entire signed statistic. Define R_phys=J−E_phys and R_ref=J−E_ref, where E_ref uses the four-Poisson equality p a c k₃k₄=r a' c' k₁k₂ of FullEquality under its specified common extension. Then exactly
    R_phys−R_ref=E_ref−E_phys.
In particular in the common full unmasked case their difference has iterated limsup O(δ) by (1) and FullEquality. These are two decompositions, not two disjoint sets of summands to subtract successively. Neither remainder is bounded by (1).

## 3. Why fixing a=a'=1 is not harmless

Take nonnegative colour bumps strictly positive near .11 and .36 and real D with D(0)=1. Do not impose an auxiliary mask. At a=a'=1, summing over cy=n and c'y'=n' recovers Λ(n),Λ(n') exactly. Thus every physical equality has nonnegative weight, since the tapers are nonnegative and both Dδ factors agree. Take n=n' a prime with .96<u_n<.98, x=r z, x'=p z and p,r in sufficiently small fixed log neighbourhoods of .11,.36. Let z range over the positive integers with
    |u_z−(2−α−β−u_n)|≤cδ,
choosing c>0 small so D²≥1/2 there. All lower gates on m,m',n,n' are one, both additional colours f_i(2−u_{xn}), f_j(2−u_{x'n}) stay bounded below for small δ, and both x,x' can be kept below T. Equality holds identically. The normalized denominator is prnz, while the log numerator αβ u_n² is bounded below. The p,r,n harmonic sums are each bounded below by a positive constant and Σ_z 1/z ≫ δ log T. These tuples give the claimed growth. In the aggregate (1) therefore proves genuine signed cancellation by the other a,a' labels, not negligibility of the individual piece.

The aggregate O(δ) here concerns only the exact original equality. To control the full nonzero shifts one still needs a signed argument beyond the absolute two-tilt bound for isolated a=a'=1 masks.
