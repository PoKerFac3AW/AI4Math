# The complete Λ witness through the moving 1+u_h boundary

Use AH_SemiprimeAudit_Long notation and ordinary **Dirichlet GRH** for conductors ≤T^θ, θ<1/2, without AH. Keep ψ supported in (1+η,3) and a C⁴ taper f as there. Replace the prime witness log p G(u_p) by Λ(l) over ALL positive integers l. Then

  L^−3 Re Σ_{g,l,d≥1} b(g) Λ(l) Λ(d) log d ψ(u_d) ŵ(T(gl/d−1))/d
      → ∫₀^∞ f(v) (1+v)ψ(1+v) dv.                                  (1)

The complete witness does not have the original upper gate. The right side is a genuine boundary evaluation, not a bound for that missing gate.

## 1. A physical Fourier inversion uniform through the boundary

Use g=jh and Σ_{jl=n} Λ(l)=log n. The inner sum for fixed h,d is

  Σ_{n≥1} log n ŵ(T(nh/d−1)).

Inserting χ(nh/d), where χ is smooth supported in (1/2,2) and one near 1, costs arbitrary power after summation, by Schwartz decay with polynomial counts. Poisson gives

  d/(Th) Σ_{m∈ℤ} e(md/h) ∫ ŵ(z)χ(1+z/T)
      [log(d/h)+log(1+z/T)] e(md z/(Th)) dz.

Write t_m=md/(Th). Expand the bracket inside χ as its constant log(d/h) plus the Taylor series of log through order 4. Against ŵ the remainder and every fixed number of its z derivatives have L¹ norm O(T^−5), by Taylor on |z|≤T/3 and Schwartz decay outside. Its Fourier sum costs O(T^−5(1+Th/d)), which suffices even after multiplying by 1/(Th) and summing d≤T³, h≤T^θ, with logarithms. Every positive Taylor order contributes a constant times T^−j w^(j)(t_m), j=1,…,4. Since m≥1 on support, m≪h and for each m the d count is O(Th/m); the total after division by Th is O(T^(θ−1) L^C). The constant term gives exactly w(t_m) log(d/h). In particular there is no sharp step imposed at d=Th; the full physical w remains and m=1 is included.

## 2. Replace the progression, then take the joint Euler derivative

The resulting complete sum is

  L^−3 Re Σ_{h,m,d} μ(h) f(u_h)/(Th) Λ(d) log d ψ(u_d)
                             w(md/(Th)) log(d/h) e(md/h) + o(1).

Apply Long §1 with modulus h in place of H. The extra smooth log(d/h) in the d test costs at most logarithms; H=1 contributes nothing by support. Therefore after dividing by Th the total error is O(T^(θ−1/2) L^C). Set h=ab, m=an in the Ramanujan sum, using squarefree h. With A(v)=(1+v)ψ(1+v), the answer is

  L^−1 Σ_{a,b,n} [μ(a) μ²(b) 1_{(a,b)=1}/φ(ab)] /n · f(u_a+u_b)
                 ∫ w(x) A(u_b−u_n+u_x) (1−u_a−u_n+u_x) dx + o(1).

The last factor is log(d/h)/L at d=Thx/m, so its −u_a must not be dropped. Apply Long (6), whose C⁴ Fourier bound also covers this extra affine factor on the compact support, and then harmonic integration in n. The limit equals

  ∫_{b,t≥0} A(b−t) [f(b)−(1−t)f′(b)] db dt.

At fixed v=b−t>η, b≥v, the bracket is −∂_b[(1−b+v) f(b)]. Its integral is exactly f(v). This proves (1). In particular for f supported on [.20,.30], every ψ supported strictly inside (1,1.20) gives zero but a ψ covering [1.20,1.30] gives 1.25 for the unit-mass spline centred at .25. This is why continuing the below-threshold estimate across 1+u_h without its boundary is incorrect.

## 3. How far the original low gate reaches

For the same spline with G supported inside (.10,.15), η=.04 and ψ equal to 1 throughout [1.20,1.45], the actual prime slice of Long gives −∫ y G(y)dy. The terms in the complete witness left over **after this one weighted slice is subtracted** therefore give 1.25+∫ y G(y)dy. This is not a determination of the original gate up to 1 or of the Nyquist target −3/4.

The earlier low-gate statement permits the endpoint θ+sup supp G=1/2 if G is fixed smooth, compact away from 0, and extended smoothly by zero. In Long §1 replace the crude count by T^θ Σ_{p≤P}|G(u_p)| with P=T^(1/2−θ). For each fixed B, |G(u_p)|≪_B (log(P/p)/L)^B. Summing over even all integers gives ≪_B P L^−B by dyadic ranges. This absorbs every fixed log loss by choosing B once large. No such extension to a sharp cutoff is asserted.

