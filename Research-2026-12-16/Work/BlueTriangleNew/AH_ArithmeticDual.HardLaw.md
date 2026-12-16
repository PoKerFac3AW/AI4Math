# Arithmetic dual XI — recovering the conductor law on the actual hard band

This is a signed-projection theorem for the *same* hard external labels and smooth weights as AH_SemiprimeAudit_HardBand §§1–2. The projection calculation itself is unconditional. The weighted estimate (2) uses high-zero RH as explicitly stated; the final O(δ) corollary also uses separation as in HardBand. No averaging over a fictitious independent N is used.

Write Q=T^1.10, N=pcl, M=rc'k, (M,N)=1, M,N∈(Q,2Q), 0<|N−M|≤T^κ, .30<κ<.37. As there, a=a'=1, p,r are the original two prime labels, the weights include μ(c)μ(c'), x,x' lie on the (.78,.82) log bands, y,y' on (.28,.32), and the smooth cutoffs in N/Q,M/Q and W,Dδ are retained. Write λ for a fixed outer tuple including k,l but not the last two free variables. Let S(λ) denote the whole first-two-Poisson contribution for it, and S_q(λ) the part of exact primitive conductor q|M in the projection of e(−hv N⁻¹/M). The sums are over the whole lattice as in CRT §1.

**Claim.** With φ*(q) the number of primitive characters and d₂ the divisor count, put
    π_M(q)=φ*(q)d₂(M/q)/M.
Then π_M is a probability measure and
    Σ_λ Σ_{q|M} |S_q(λ)−π_M(q) S(λ)| ≪_{δ,κ} T^−.005.              (1)

Further, assuming only that all but finitely many nontrivial ζ zeros lie on the critical line, for every fixed ρ>0,
    Σ_{b≥T^ρ} |Σ_{λ: b|M} S_{M/b}(λ)| ≪_{δ,ρ} T^−min(.004,ρ/3).        (2)
Thus on this actual hard band the primitive conductors within a factor T^ρ of M give precisely the whole statistic up to a power error. This is not a claim that their sum is large. In particular its limsup is O(δ) under the HardBand inputs. For arbitrary masks on individual q one must retain the coefficient π_M(q) inside the true signed outer sum.

## 1. Mixed samples and the finite mean

Use CRT (1) in the sign convention there. For fixed λ,
    S_q=Σ_{y,w∈ℤ} F(y,w) K_q(y,w),
    K_q=φ(M)^−1 Σ_{d|q} μ(q/d)φ(d) Σ_{t mod R,(N+dt,M)=1}
                                           e(−t y w/R),   R=M/d.   (3)
Here F is the mixed integral in CRT (not the initial test transform). In particular |K_q|≤d₂(q), since there are φ(M)/φ(d) unit lifts. Summing q gives kernel 1.

The complete y,w average mod M of e((N−u)yw/M) is (N−u,M)/M. Expand the gcd as Σ_{b|M,b|N−u}φ(b). A primitive character of conductor q induced to M averages on u≡N mod b to its value at N if q|b, and to zero otherwise. There are φ(M)/φ(b) lifts. Hence the complete mean of K_q is π_M(q), and summing proves normalization. The task is to realize this mean on the actual incomplete smooth sample, not on complete residue boxes.

## 2. Exact residual archimedean phase

It suffices to handle positive heights t≈τ between T^.8 and T^1.01 with smooth partitions. Reverse signs at negative heights. The mixed integral has leading evaluation
    F(y,w) = [2π/(TM)] e(−Nyw/M) A_τ(y,w) + error,                 (4)
where w>0, t₀=2π Nyw/M, y'₀=t₀/(2πw)=Ny/M, x₀=t₀/(2πk), x'₀=t₀/(2πl). The smooth A_τ contains W(t₀/T), the height cutoff, the normalized logarithms, the two colours, both Dδ, all real outer masks and the original arithmetic signs. On dyadic y≈Y, w≈Z, one has YZ≈τ, T^.28≪Y≪T^.32, and its fixed scaled derivatives in y,w are bounded by C_δ min((τ/T)^12,(τ/T)^−20).

Indeed the three spatial stationary variables have signs +,−,−, and the remaining phase t(log(t/t₀)−1) has positive second derivative. The signatures cancel, leaving e(−Nyw/M); the normalization is √(2πt₀)/(T√(ABkl yw))=2π/(TM). As in Principal §2 the scaled four-dimensional quadratic chart bounds the absolute remainder per sample by O_δ(τ^−1/(TM)) in the enlarged stationary ranges. Outside them, including w≤0, integrations by parts cost arbitrary inverse powers, summed before imposing a conductor restriction. The number of relevant samples at each such scale is O(τ). Therefore summing the errors with (3), over O_ε(Q T^(κ+ε)) external tuples and log powers of dyadic choices, costs O_{δ,ε}(T^(κ−1+ε)). The number of outer tuples follows from the true factorizations and the fixed divisor bounds. Height tails here are those of the retained representation in HardBand; no new low-height assertion is needed.

Put Δ=N−M. On integer samples the phase in (4) equals e(−Δyw/M). In all completions use this latter analytic continuation. Its scaled derivatives may cost powers of 1+|Δ|τ/M, not of τ.

## 3. Large residue periods cost little

First fix d|q and R=M/d>T^.39. In the inner sum of (3) expand the unit constraint by c|(N+dt,M), with (c,d)=1, c|R. The sum over t now has magnitude (R/c) 1_{R/c|yw}. For any positive integer b the number of positive samples in the indicated dyadic box with b|yw is ≪d₂(b) YZ/b: cover by b₁|y, b₂|w, b₁b₂=b and count multiples, with no +1 loss since positive multiples up to 2Y are at most 2Y/b₁. Since φ(d)/φ(M)≪_ε T^ε/R, the total absolute cost on the box is
    ≪_{δ,ε} [τ/(TM)] min((τ/T)^12,(τ/T)^−20) T^ε/R.
The same bound applies to the complete-mean replacement on this box, by averaging the identical divisibility conditions over complete residues. Thus the total contribution of the differences for these periods is O_{δ,ε}(T^(κ−.39+ε)). Fixed divisor powers for d,q and all partitions are absorbed here and below.

## 4. Complete the long coordinate first, then the short one

Suppose R≤T^.39. For fixed y and residue t in (3), Poisson in w against e(−tyw/R) replaces the sum of A_τ(y,w)e(−Δyw/M) by its integral times 1_{R|ty}, up to arbitrary inverse powers. In fact the available frequency gap Z/R dominates the derivative cost since
    R/Z ≪ T^(.39+.32−.8),    (R/Z)|Δ|τ/M ≪ T^(.39+.32+κ−1.10).
Both exponents are strictly negative. With the original normalization, powers may be taken large enough even after every outer sum. The same argument replaces the unweighted w sum by its integral.

Now the remaining multiplier for that d, before φ(d)/φ(M), is
    A_R(y)=Σ_{t mod R,(N+dt,M)=1} 1_{R|ty}
          =Σ_{s|R,s|y} c_s,    0≤c_s≤s,
where c_s counts the allowed residues of exact additive order s in ℤ/R. Its complete mean is Σ_{s|R} c_s/s. Thus on any interval of positive integers the discrepancy of the **normalized** multiplier from its mean is ≪_ε T^ε, because (φ(d)/φ(M)) Σ_{s|R}c_s ≪_ε T^ε. No averaging over N has entered this argument.

For the remaining real integral
    I(y)=∫A_τ(y,w)e(−Δyw/M)dw,
both its supremum and its total variation on the y block are bounded for any fixed J by
    C_{J,δ} Z min((τ/T)^12,(τ/T)^−20) (1+|Δ|τ/M)^−J.
Differentiate in y/Y-scaled coordinates, paying at most one oscillatory factor, then integrate further in w/Z-scaled coordinates. The smooth support and fixed y/Y bounded below justify the bound. Consequently the y discrepancy costs, by summation by parts, this same expression times T^ε/(TM). For each M the sum of (1+|Δ|τ/M)^−J over integer Δ is O(1+M/τ) for J>1. After labels and scales the cost is
    ≪_{δ,ε} T^ε Σ_{τ dyadic} [τ/(T·T^.28)] (1+Q/τ)
                              min((τ/T)^12,(τ/T)^−20)
    ≪_{δ,ε} T^(−.18+ε).
The resulting complete means are exactly those in §1. This proves (1).

## 5. Restoring the true signed Möbius weights, not a fictitious uniform N

The preceding completion by absolute values alone gives Σ_λ |S(λ)|≪T^(.10+ε), insufficient for (2) at small ρ. Instead assume all but finitely many nontrivial zeros lie on the critical line. For each integer b≥1 write the unprojected statistic with d|M as a common principal expression S⁰(d) plus a remainder. We show
    |S⁰(d)| ≪_{δ,ε} T^ε /√d.                                        (5)
The expression S⁰ is the equal-last-frequency term (2) of HardBand with the original real masks and 1_{d|M}, after extending its height-integrated main term to all outer pairs. It does not include the stationary remainder.

Indeed in the original four-frequency representation the support j,j'≪T^.73 and 0<|M−N|≤T^κ implies unequal frequencies have gap ≫Q, because κ+.73<1.10. The joint nonstationary field then saves arbitrary powers as in HardBand §2; the first neglected stationary term on j=j' costs O_δ(T^−.8 L/Q) per outer pair. After summing over the original hard window this costs O_{δ,ε}(T^(κ−.8+ε)). On the surviving expression one may extend the main term to all Δ since outside the window the phase derivative in t/τ is ≫T^(κ−.30). These arguments are unaffected by d|M, which is independent of the continuous variables. Crucially any family of d weights with Σ_{d|M} |weight(d)|≪T^ε can be charged to these errors together.

For (5), partition c,c',k,l smoothly into dyadic blocks. On the positive height side the separated phase is (M/N)^(it), and the scalar weight includes the sum over j with 1/j. All scaled derivatives in the outer six label coordinates are O_δ(L^C), since only the smooth masks vary and the harmonic mass is O(L); divisibility and primality remain outside the differentiation. Use an absolutely summable Fourier separation in the scaled real coordinates, with uniform rapid decay in the Fourier indices as in TrueMobius §4. The intervals for p,r may be hard. The k,l ranges obey k,l≪T^.23 by stationarity, so the short products rk,pl have length at most O(T^.59), less than τ. Möbius labels may use fixed slightly wider smooth dyadic cutoffs.

At height τ, the normalized L² norm of either separated side restricted to a multiple of any integer b is ≪_{δ,ε} T^ε/√b. To see this on M=rkc', partition by f=(c',b). The condition is f|c', (c'/f,b/f)=1, b/f|rk. Nonzero μ additionally requires f squarefree and (c'/f,f)=1. Write c'=f s; its Möbius sum carries f^−1/2 and (s,b)=1. The pointwise high-frequency bound of TrueMobius §3 gives O_ε(T^ε/√f) by shifting the smooth Mellin inversion for 1/ζ to 1/2+ε, retaining the finite Euler factors at b. For clarity this argument only needs t≍τ≥cT^.8: cut the auxiliary vertical integral at |t|/2, so all imaginary parts in the contour strip avoid the finitely many exceptional zeros. The usual log ζ bound stated and proved there gives |1/ζ|≪_ε T^ε; finite Euler factors cost T^o(1) for b polynomial. The same proof applies with the smooth scaled Fourier modulations at a fixed polynomial cost in their indices. The short-product mean square, grouping labels by product and using the ordinary Dirichlet mean value theorem, is O_ε(T^ε/(b/f)), since a dyadic block has at most its length divided by b/f many multiples up to a constant and divisor multiplicities T^o(1). Sum the divisor choices f. The N side is identical. Empty support for b≫Q is harmless.

Expand the real 1_{(N,M)=1} by squarefree g. The M side now has the multiple condition [d,g]|M, the N side g|N. Cauchy in t and summing over g cost
    T^ε Σ_{g≤2Q} 1/√(g[d,g]) = T^ε d^−1/2 Σ_{g≤2Q} √(g,d)/g
       ≪ T^(2ε) d^−1/2
using Σ_{f|d} f^−1/2≪T^ε and the harmonic sum, after rescaling ε. This proves (5). Frequency expansions and the number of dyadic intervals only cost fixed log powers.

Finally, for b|M,
    π_M(M/b)=d₂(b)/b · Σ_{a c|M/b} μ(a)μ(c)/(a c),
because φ*=μ*φ. The indices a,c here are dummy divisors, unrelated to the original c label. Thus by (5) the left side of (2) is bounded by the projection error (1), the combined stationary errors, and
    T^ε Σ_{b≥T^ρ} d₂(b)/b^(3/2) · Σ_{a,c≥1}(a c)^−3/2
       ≪_{ρ} T^(−ρ/3)
after choosing ε small. All discarded stationary errors above can be summed absolutely with the displayed expansion since at fixed M the sum of absolute divisor weights is ≪T^ε. This proves (2). In particular no assumption that π_M is independent of the actual μ labels was needed.

## 6. Boundary

For q>M/T^ρ summed at each M the difference from the original complete band is power small under the high-zero hypothesis. The original HardBand O(δ) then uses its additional separation input. On the selected band both full axes are absent up to nonstationary tails and their intersection is negligible by HardBand §2. Nonprincipal projections themselves have no axes. These statements apply only to this specified hard band. They do not add estimates over every dyadic outer block or bound arbitrary postselected conductor masks in the surviving range. All arguments here are on paper; the standard mean value and smooth Möbius inputs are exactly those in AH_SemiprimeAudit_TrueMobius §§3–4.

