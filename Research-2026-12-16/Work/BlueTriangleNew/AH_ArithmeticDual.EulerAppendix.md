# Appendix to AH_ArithmeticDual.Euler: remove the artificial Vaughan edges exactly

This appendix uses the same two colours and normalization as AH_SemiprimeAudit_TypeII. No RH or AH. It changes the decomposition, not the original prime statistic. The conclusion concerns a **smoothly selected** short-denominator region of the averaged identity; the complementary region remains to be estimated.

## A. Exact identity at every cutoff, including m=1

Use a separate parameter τ=.41 or .28 for each colour. Independently sample α,β from a fixed C∞ probability density supported strictly in (τ−.005,τ), and put V=T^α, U=T^β. This means integrating the algebraic identity against the two densities, not randomizing any arithmetic coefficient. Write μ_V=μ 1_{d≤V}, Λ_U=Λ 1_{n≤U}, and 1 for the constant arithmetic function. With e the Dirichlet identity at 1, set b_V=(μ−μ_V)*1=e−μ_V*1. Then

    Λ = Λ_U + μ_V*log − μ_V*Λ_U*1 + b_V*(Λ−Λ_U).

Indeed μ_V*log=μ_V*1*Λ. At q in the actual colour support, q>T^1.85 or q>T^1.60 respectively, so Λ_U(q)=0. At m=1, b_V(1)=1−μ(1)=0; identically b_V(m)=0 for m≤V. Only for m>1 can one write b_V(m)=−Σ_{a|m,a≤V} μ(a). For θ (primes only) the prime-power correction P of AH_SemiprimeAudit_TypeII is unchanged: the unique balanced factors of ℓ^k, k≥2, are both at least q^(1/3), larger than all cutoffs of the relevant colour. This subtraction is independent of the sampled V,U.

## B. Uniform Type I error

The long smooth variable lengths in the Type I sums are as before. Every d in μ_V or μ_V*Λ_U has d≤T^(2τ). Thus for Y the opposite product, K=Y/(pd) or Y/(rd), one still has K/T ≥ T^(.03−δ) or T^(.04−δ). The derivative bounds of the Poisson summand do not use the exact U,V since d and its coefficient are held fixed. Similarly Σ_{d≤UV}|(μ_V*Λ_U)(d)|/d ≪ L³ by independent summation, and all other divisor bounds are uniform. The same twelve vanishing moments at the zero mode and integration by parts at the nonzero modes therefore give O(T^−10) uniformly, including when the opposite colour uses its own different cutoffs. Average all four cutoff variables independently. By bilinearity the result is the original statistic equal to C[Z̄_.41,Z̄_.28]+O(T^−10), where each bar is its own averaged Type II expression.

## C. Smooth representation without an m=1 residue

Let χτ(v)=Pr(α≥v). Use the same density for β so that Pr(β<v)=1−χτ(v). Independence gives the exact product of these factors. Choose smooth ℓτ(v)=0 on v≤τ−.010 and 1 on v≥τ−.005. The averaged b is exactly

    b̄(m)=−ℓτ(u_m) Σ_{a|m} μ(a) χτ(u_a).

At m=1 both sides are zero. On 1<m≤T^(τ−.005) the inner sum is Σ_{a|m} μ(a)=0, so the lower taper changes nothing. Above this threshold the taper is identically one. Consequently, on the long support,

    Z̄τ(q)=−Σ_{acxy=q} μ(a)μ(c) log y · χτ(u_a) ℓτ(u_{ax})
                                   (1−χτ(u_{cy})) − Σ_{mn=q} P(m,n).

No cutoff has been attached to c except the actual factorization and smooth masks. In particular it is not justified to replace c by a short Möbius factor globally.

## D. Applying the diagonal transfer

In the product of the two displayed four-variable sums, select a fixed smooth mask in s=u_{pac}+u_{ra'c'}, equal to one for s≤1−2η and zero for s≥1−η, 0<η≤.04. Extra compact coordinate cutoffs may equal one on [0,2.1] and vanish outside (−.01,2.2); they do not change positive-integer sums. The lower endpoints on m,n in §1 of AH_ArithmeticDual.Euler were used solely to make the original hard indicators automatic. Here **there are no hard indicators**: the displayed smooth factors replace them exactly, so the same proof applies without those lower endpoint assumptions. The smooth variables x,y,x',y' may be extended by zero on the negative real axis. Dyadic pieces down to T^−.01 can be retained in Poisson; there are still O(L) pieces per coordinate, every good dual index is polynomially bounded and the bound k₁k₂≪Y²A/T^(2−δ) is unchanged. Alternatively blocks entirely below 1 give zero before Poisson. No truncation at an integer edge is required.

Thus this selected portion is O(δ) in limsup by AH_ArithmeticDual.Euler. The derivative constants may depend on η and the fixed probability densities but not on δ. This does **not** justify a sharp indicator in s, an exchange of limits η→0, or any bound on the complementary s>1−2η portion. Prime-power correction terms are retained separately unless removed by an independent argument. The joint four-Poisson and signed diagonal proof is on paper, not Lean verified.

