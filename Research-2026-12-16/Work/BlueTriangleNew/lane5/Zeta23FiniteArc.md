# One finite zero list for every sharp zero-arc cutoff, via the zeta23 interfaces

Paper result using ordinary RH. This is not a new Lean build and not the missing pointwise bound. The zeta23 references below are source interfaces from anthropics/formal-math commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b, zeta23/Zeta23/, Lean 4.33.0-rc2, not imports into the pinned 4.36 project. We use their mathematical statements, with the test and estimates below supplied here.

## 1. A uniform signed formula

Write e(t)=exp(2πit), E(t)=Σ_{m≥1}(Λ(m)−1)η(m/(3X))e(tm), with the smooth real cutoff of AdaptiveSpectralPeak (one up to 1, zero from 2). Fix X large, X^.19≤P≤X^.26. In particular P=X^(1/4−ε), 0<ε<1/20, is allowed. Take χ smooth, zero up to 2 and one from 3 on. Set
  f_t(x)=χ(x)η(x/(3X)) e(tx),   k_t(u)=exp(u/2) f_t(exp u),
  Z(t)=Σ_{ρ: |Im ρ|≤100P} ∫₀^∞ f_t(x) x^{ρ−1} dx.
The finite list includes BOTH signs of the actual nontrivial zeros, counted with multiplicity. For all real |n|≤10X and all 0<U≤P, simultaneously,
  E(0)²/2 + PV ∫_{|t|≤U/X} e(−nt)E(t)²/(1−e(t)) dt
  = Z(0)²/2 + PV ∫_{|t|≤U/X} e(−nt)Z(t)²/(1−e(t)) dt
       + O(√X log²(2+U)).                                                   (1)
Thus a single list and the same modulation suffice for all these zero-arc tests. The square remains complex, not a modulus. The endpoint atom is included on both sides; for an annulus one subtracts two copies. The list size depends on P, not on n or U.

## 2. Explicit formula: the polar and gamma corrections

The unconditional Lean declaration Zeta23.zetaEF (Final.lean:288, from Zeta23.WeilEF.EF_lit_zetaZeroConfig, WeilEF/Main.lean:270) proves Zeta23.EF.EF_lit zetaZeroConfig. See ExplicitFormula.lean:69–84 and Defs.lean:44,105. Its positive-sign angular transform h(r)=∫ k(u) exp(iru) du gives h((ρ−1/2)/i)=∫ f_t(x)x^{ρ−1}dx. Our k_t is smooth compactly supported strictly on u>0, so there is no k_t(−log m) prime term and k_t(log m)/√m=f_t(m).

For clarity the gamma term (including −log π) is
  (2π)⁻¹∫ h(r)[Re ψ_Γ(1/4+ir/2)−log π] dr
   = −∫₀^∞ k_t(u) exp(−u/2)/(1−exp(−2u)) du
   = −∫₀^∞ f_t(x) x/(x²−1) dx
where ψ_Γ is the digamma function. Indeed subtract ψ_Γ(1/4), whose constant integrates to zero since k_t(0)=0; its standard difference integral has kernel exp(−v/4)(1−cos(rv/2))/(1−exp(−v)). This follows by summing the reciprocals in the digamma series. Fubini holds by Schwartz decay and |1−cos w|≤min(2,w²/2); Fourier inversion and v=2u give the display. The polar terms h(i/2)+h(−i/2) integrate f_t(x)(1/x+1). Consequently, without RH,
  Σ Λ(m) f_t(m)=∫ f_t(x) dx − Σ_ρ ∫ f_t(x)x^{ρ−1} dx
                                  − ∫ f_t(x)/[x(x²−1)] dx.                    (2)
The last integral is O(1). Poisson summation of f_t gives Σ f_t(m)=∫ f_t+O(1) for |t|≤1/2 by integrating twice against shifted nonzero integer frequencies: the cutoff without modulation has bounded L¹ second derivative. The omitted first integers have bounded cost. These errors remain O(1) after applying X⁻¹∂_t since this inserts 2πi x/X into the test with the same bounds.

Under RH the finite truncation in (1) gives, throughout |t|≤P/X,
  |E+Z| + X⁻¹ |E′+Z′| ≪ 1.                                                (3)
Indeed on x≈Y, Y dyadic from 1 to 12X, the zero integral has phase γ log x+2πtx. On the support x≤6X, |2πtx|≤12πP; for |γ|>100P integration by parts k times in log x gives O_k(√Y |γ|^(−k)), also with the derivative insertion. Use a smooth dyadic partition, whose normalized derivatives are bounded. By the unconditional unit count Zeta23.RvM.zeta_local_zero_count (RvM/LocalCount.lean:266; explicit version Zeta23.WeilEF.zeta_local_zero_count_explicit, WeilEF/Effective.lean:926), the tail is O_k(√X P^(1−k)log(2P))=O(1) for k=6. This is the count Ncount with multiplicities on (t,t+1], not Ndist (Statement.lean:49).

## 3. No zero separation hypothesis in the local mean bound

We spell out a direct use of Zeta23.MV.mv_hilbert (MV/Final.lean:30; the inequality is Hypotheses.lean:107). It requires injective separated frequencies. For any finite list of zeros |γ|≤H, give each copy in each unit bin (j,j+1] a distinct rank. Color by rank and parity of j. There are O(log(2+H)) colors by the preceding unit count. Each color has gaps ≥1. On any interval I of bounded length,
  ∫_I |Σ c_γ exp(iγu)|²du ≪ log(2+H) Σ |c_γ|².                           (4)
Within a color the diagonal is immediate. The two off-diagonal endpoint sums use MVHilbert with δ=1 and coefficients c_γ exp(iγ endpoint); Cauchy over colors completes (4), even for multiple zeros.

For 1≤V≤P and |t|≤V/X, on each block x≈Y set b=VY/X. Keep zeros |γ|≤100 max(1,b). For the rest of the finite list the nonstationary argument bounds their pointwise total on the block by O(√Y) using two integrations and the unit counts. Its squared integral in t is O(b). If b≤1 the retained bounded list has the same estimate by trivial integration. Otherwise apply Plancherel on the whole t line to the retained list on this one block. On RH the squared integral is at most a constant times
  ∫_{x≈Y} |Σ exp(iγ log x)|² dx/x ≪ b log²(2+b)
by (4) and the total zero count through 100b. The block support is inside [Y/2,2Y]. Summing square roots over Y geometrically yields
  ∫_{|t|≤V/X} (|Z(t)|²+|E(t)|²) dt ≪ V log²(2V)                            (5)
by (3). One may extend a retained height threshold beyond the list by intersecting with it. Applying global Plancherel before matching heights with Y would not give this argument.

On |t|≤1/X, Z and X⁻¹Z′ are O(√X) by the same block estimates with b≤12; likewise E by (3). Thus e(−nt)(E²−Z²) is O(√X) with derivative O(X√X). Subtract its value at zero against the odd singularity i/(2πt); the central PV difference and the half-atom difference are O(√X). On V/X≤|t|≤2V/X, 1≤V≤U (truncated at U/X as necessary), (3), (5) and Cauchy give
  ∫ |E²−Z²|/|t| dt ≪ (X/V) √(V/X) √V log(2V) = √X log(2V).
Summing proves (1). The error is considerably smaller than X log²X, but controlling the signed finite square itself is still required.

## 4. Interface boundaries

The verified local lane5/BlueRHBase.lean (adapted from the official RhShortIntervalLarge) already provides GoldbachShortInterval.critical_line_physical_energy_le (875; finite critical-line coefficients, Poisson row kernel) and riemannZeta_copies_poisson_row (3380; RH, U≥10^13, |t|≤U). The latter is an alternative local unit-count bound since 4/(4+Δ²)≥4/5 for |Δ|≤1. The derived RelativeRH.lean:220, GlobalAdd.lean:30, RHFar.lean:6,16 give RH_relative_moment → RH_all_D → TriangleSharp.RH_selbergInput → RH_far_exact, not a pair-correlation saving. In TriangleDec12/BlueCenteredPhysical.lean, budget_diag:196 and signed:219 already remove the physical diagonal for the ordered centered triangle. Its final_reduction:325 is sufficient only; signed_obstruction:441 shows it also forces an endpoint prime error squared O(N log³ N). None of those declarations asserts (1).

Goldston–Suriajaya https://arxiv.org/pdf/2110.14250 Theorem 5(B) additionally assumes F(x,T)≪T log x uniformly T≤x≤T^(log T). It gives the desired order via J(x,h)≪hx log x; this is NOT ordinary RH, nor the usual fixed-power conjecture alone. Part (A) yields little-o at the log³ level, not the target. Languasco–Zaccagnini https://arxiv.org/pdf/1606.00869 Theorem 2 (2) has an extra log(2H) for the partial tent; (3) saves it only for a full symmetric exponential tent. Neither supplies the unsigned-to-signed leap for the sharp endpoint. Here (2)–(5) instead keep the full complex amplitude through an explicit finite height cutoff without assuming pair correlation.

