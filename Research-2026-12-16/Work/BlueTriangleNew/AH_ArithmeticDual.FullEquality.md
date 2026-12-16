# Arithmetic dual IV — the entire exact equality, without AB restriction

Paper result. Use AH_ArithmeticDual.EulerAppendix for the averaged true Vaughan identity and AH_NewObservable.NearFull for the companion nonzero modes. No AH, RH or prime-pair hypothesis. The **specific common Poisson extension** below is part of the statement: individual dual modes are not asserted invariant under arbitrary changes of the interpolation between integer sample points.

## 1. What is removed

In the bΛ × bΛ product of the two averaged Vaughan coefficients, retain both original colours, both Dδ and all log weights. There is no u_A+u_B restriction; allow all short, transition and long denominators. Use the common smooth extension and keep exactly the modes

    n=A k₃k₄ = B k₁k₂=m,     A=pac, B=ra'c'.

Write their signed contribution, including the physical W integration, as Eδ(T). Then

    lim_{T→∞} Eδ(T) = δ C + O(δ²),                                  (1)

with finite C independent of δ, given by (4) below. In particular no constant atom survives. This is for fixed smooth colour and cutoff profiles independent of δ apart from the displayed Dδ's. The diagonal here is not pq=rs in the original sum. We do not remove the nonzero near differences by (1), nor any separate prime-power correction.

## 2. Endpoints and the full Poisson extension

Use §C of AH_ArithmeticDual.EulerAppendix, with b̄(m)=−ℓτ(u_m)Σ_{a|m} μ(a)χτ(u_a) and upper Λ mask 1−χτ(u_n). In particular m=1 is killed exactly, not extrapolated by replacing the coefficient at 1. Multiply every smooth variable x,y,x',y' by a common smooth function ρ of its logarithmic coordinate equal to one on [0,2.1] and supported in (−.01,2.2). This changes no integer sample: a contributing positive integer has nonnegative log coordinate ≤2+δ. Extend by zero on the nonpositive real half-axis. There is deliberately no sharp boundary at x=1, and no deletion of a dyadic piece solely because it lies below 1. Such pieces may contribute to individual Poisson modes even though their original sample sum is zero.

For t>0 restrict smoothly to T^.8 through T^1.01 as in AH_NewObservable.Near; the omitted ends of the original integral cost O(T^−1/2). Use z_j=2π k_j x_j/t and a fixed smooth cutoff in (1/2,2) equal to one near 1 on each of the four positive Fourier modes; for t<0 reverse phase signs and use |t|. Nonstationary parts are rapidly negligible in aggregate: when a variable is at scale R≥cT^−.01 and t≈Y, integrating by parts costs arbitrary inverse powers of Y+|k|R; their sum over k is O_N(Y^−N(1+Y/R)) for N>1. Derivatives with respect to the scaled variables of the z cutoff in the transition zone are bounded. The other mode counts and volumes cost fixed powers only. All good k_j are ≪T^1.02. On support A,B≤T^(2+δ+.02), so n,m≤T^5, the same bounds as required for the companion near analysis. No long-variable lower bound is necessary. In particular, for a mode with n=m one need not estimate the phase derivative by an inverse power of AB.

## 3. Diagonal calculation and its first coefficient

Use exactly the zero-signature quadratic evaluation and error estimate of AH_ArithmeticDual.Euler §2 on this common extension. It is uniform on the compact z supports: all extra profiles are smooth in log coordinates and have bounded scaled derivatives at fixed δ. The stationary remainder summed on equality is O_δ(T^−.8 L^16), by the absolute shifted product bound there. There is no factor counting all near differences. In the leading term let X=(u_a,u_c,u_{k₃},u_{k₄}), Y=(u_{a'},u_{c'},u_{k₁},u_{k₂}), α=u_p, β=u_r. Write G₀ for the smooth weight G of Euler §2 with the two Dδ's **omitted**, λ_t=1, and including the averaged Vaughan masks and ρ. Include auxiliary compact log cutoffs identically one throughout the actually contributing nonnegative ranges. For fixed t/T>0, λ_t=log(t/(2π))/L tends to 1; the uniform tested bounds of Euler §3 allow dominated convergence against W(t/T)dt/T, total mass 1 including negative heights. At fixed δ this is a smooth-test limit; no claim of uniformity in δ before taking T→∞ is needed.

Let σ=(−1,−1,1,1), E₊={(l,m):σ_lσ_m=1}, E₋ its complement, v_lm=e_{X_l}+e_{Y_m}, and define

    Z=β e_{X_i}+α e_{Y_j}+Σ_{(l,m)∈E₊} s_lm v_lm,   s_lm≥0,
    H(Z;α,β)=[∏_{(l,m)∈E₋}(−∂_{v_lm})]G₀(Z;α,β),
    g(Z)=α+X₁+X₂−Y₃−Y₄.

The two arguments of Dδ coincide on Z, since α+ΣX=β+ΣY. Every derivative in H is tangent to both original arguments. The signed transfer of Euler §§3–4 therefore gives exactly

    lim_T Eδ(T)= ∫∫ Σ_{i,j} σ_iσ_j ∫_{[0,∞)^8}
        H(Z;α,β) D(g(Z)/δ)² ds  dα/α dβ/β.                         (2)

The outside integrals run over the two fixed short prime bands. Indeed the pair of forced prime factors yields 1/(pr), and prime harmonic summation gives dα/α dβ/β on these bands. Uniformity follows either by Fourier inversion with bounded real shifts as in Euler §3 or by smooth compact approximation at fixed δ. This calculation used only exact equality: the inequality AB<T^(1−η) in the previous result was invoked exclusively to bound *unequal* modes and to bypass the small real-variable endpoints now covered above.

For a direct regularity check choose s₁₁ as the first ray. Write g(Z)=s₁₁+b, with b independent of s₁₁. For v real put

    J_ij(v;α,β)=∫_{[0,∞)^7} 1_{b≤v} H(Z|_{s₁₁=v−b};α,β) ds_rest.    (3)

This is uniformly Lipschitz for |v|≤.01: nonnegative rays and compact log support restrict all contributing parameters to a common box. The integrand away from the indicator is smooth with bounded first derivative. The indicator changes on a slab of volume O(|Δv|), since b has coefficient +1 in the independent coordinate s₁₂. The estimate is uniform in both short prime bands and all sixteen translations. Now substitute v=δw in (2). This proves (1), with

    C=(∫ D(w)² dw) ∫∫ Σ_{i,j} σ_iσ_j J_ij(0;α,β) dα/α dβ/β.          (4)

For a complex test the products here are the same bilinear products as in the original C; with conjugate cutoffs replace D² by |D|². The constant depends on the smooth extension. No positivity or nonvanishing of C is required.

## 4. What is still missing

This removes exact integer equality over the full averaged bΛ × bΛ expansion, including its AB≥T region, in the iterated limit. Combined with the companion nonzero estimates under the same extension one must still bound large n,m and nonzero h=m−n beyond those estimates. No argument here replaces that correlation by the exact diagonal. The proof is analytic, not a Lean verification.

