# AH arithmetic dual: an ordered convolution null vector and its odd mirror

Paper proof, conditional on strong AH in the sense of Stage95 (positive half-integral gaps asymptotically, all sufficiently high gaps, multiplicities counted). Not a refutation. Use L, Dδ, Φ, u_n, A_f, Z_f, θ₀, Iδ, J, M, P, λ exactly as in Stages 101–102. T goes to infinity before δ goes to zero. Write ||f||_H=√J(f). Convolution * between integer functions is Dirichlet convolution. The normalization below counts **ordered** pairs.

**New necessary conditions**
   
    || θ₀ + (Λ*Λ)/L ||_H → 0,                                      (A)
    || M 1_{Ω odd ≥3} W₂ ||_H → 0,                                (B)
    W₂(m) = (2L)⁻¹ Σ_{ab=m} λ(a) (log b−log a)_+².

In particular the actual normalized ordered convolution has limiting energy 1, not just projection of magnitude 1. An independent positive limsup (outer limsup as δ↓0, inner limsup as T→∞) for either norm suffices to contradict strong AH. (B) uses neither an absolute majorant for all rough four-factor terms nor a rate in AH. No such lower bound is proved here. The energy of either expression cannot be inferred from fixed shifts or from isolated prefix tests.

## 1. Idempotence at a shrinking band

Let Kδ be the inverse transform with Dδ(v)=∫Kδ(h) exp(ihv)dh. For any fixed smooth compact f,g define

    Q(f,g)(t)=∫ Kδ(h) exp(−2ih) Z_f(t−h/L) Z_g(t−h/L) dh.

For fixed ε<.05 take χ=1_[0,2] convolved with a nonnegative even smooth probability bump of radius ε. Then χ(0)=χ(2)=1/2, and ∫χ(u) exp(iπku)du=2·1_{k=0}. Take smooth ψ=1 on [−.2,2.2], supported in (−.3,2.3). For δ<ε/8 one has, uniformly on [aT,bT] for fixed 0<a<b,

    Q(χ,ψ) = 2 Z_{Dδ(·−2)} + o_T(1).                               (1)

Indeed the contribution of the pair γ,γ' is exactly

    [∫χ(u) exp(iLu(γ−γ'))du] ·
    [∫Dδ(v−2) exp(iLv(γ'−t))dv].

Here ψ(v−u)=1 throughout. For |L(γ'−t)|, |L(γ−γ')|≤H the off-diagonal first bracket tends uniformly to zero at fixed H: there are boundedly many intervening gaps and L(γ−γ') approaches a nonzero multiple of π. The diagonal is exactly 2. Each bracket has arbitrary inverse-power decay in its own distance for fixed ε,δ. In the region where both ordinates are comparable to T, separation controls each unit shell; outside that region at least one distance is ≫ TL and the ordinary unit-height count O(log(2+|γ|)) suffices by summing the two decays. This justifies exchanges, then H→∞; no exact finite half lattice is assumed. By Stage102 (3)–(5), the right side is 2Φ+O_{L²}(δ)+o_{L²}(1).

Split χ into three pieces using smooth bump η at zero supported in (−3,3), equal to 1 on [−2,2]. Let χ_j(u)=χ(u)η((u−j)/ε), j=0,2, and χ_i=χ−χ₀−χ₂. For χ₀ one can replace ψ by a bump ψ₂ equal to one within 4ε of 2, zero beyond 5ε, and conversely for χ₂ by ψ₀. This is an exact frequency restriction. The low pieces of Z have L² distance O(ε)+o_T(1) from their value f(0) by the low-band formula in Stage102 §3, the high pieces have the same distance from Φ f(2) by reflection. Their sup norms are uniformly bounded independently of ε in the order of limits: scaled smooth profiles have transforms ≪_N ε(1+ε|x|)^−N, summed on separated ordinates. For fixed h the phase shifts by exp(2ih) in these approximations as in Stage102 (4), with negligible exceptions controlled by the same nearest-zero truncation. Truncating h first, then using Schwartz decay and ∥Kδ∥₁ constant gives

    Q(χ₀,ψ)+Q(χ₂,ψ) = Φ + O_{L²}(ε) + o_{L²}(1).

The factors 1/2 are necessary. For |h|>T^.1 the zero sums have at most logarithmic growth in T+|h| by the unit-height count, sufficient for the tail.

On the interior ψ may be cut smoothly inside (0,2), so replacing each Z by −A costs o_{L²}(1) at fixed ε,δ, by separation, the explicit formula and the prime-power mean square (Stage102 §2). Both signs cancel. Put

    Bδ(t)=Σ_{p,q} log p log q Dδ(u_p+u_q−2) (pq)^(−1/2−it)/L².

The interior expression is Bδ with extra χ_i(u_p). Removing this cutoff costs O_{L²}(ε)+o_{L²}(1): either u_p≤3ε or u_q≤4ε. On either end use a smooth low factor supported up to 5ε, of L² norm O(ε) by the short mean value theorem and Σ_{p≤X} log²p/p ≪ log² X, times a smooth high factor of bounded sup norm by the scaled-profile argument above and the absolute prime-power bound (squares cost O(1)). On the high p end absorb 1−χ_i into this high cutoff. Integrate against |Kδ|, controlling very large shifts by the trivial polynomial bound. Consequently

    lim_{δ↓0} limsup_T ∥Bδ−Φ∥₂=0.                                  (2)

This proves a vector identity, without assuming ergodicity of a local limiting zero process.
## 2. Physical measure and powers

For U(t)=Σ Λ(n)B(u_n)n^(−1/2−it)/L take B smooth equal to one on [0,2.02], supported in (−.01,2.2). On intervals of height and length ≍Y, T^.4≤Y≤T^4, its normalized eighth moment is O(1). Indeed combine both frequency signs by the explicit formula as in Stage100 §4. The negative side has fourth power length ≤T^.04, bounded coefficient square sum by grouping the four prime powers by base: for a base occurring k times at exponent j the ordered multiplicity is ≤j^(k−1), with factor (log p/L)^k p^(−j/2). For k=1 sum squares up to T^.01 using the prime harmonic bound, and for k≥2 sum the convergent j≥k series first. Only boundedly many groupings occur. The same argument applies with M since the removed primes have absolute cost O(log P/L). The polynomial consisting of prime powers k≥2 alone has bounded sup norm and vanishing mean square, by Stage102 §2 (for small powers below T^.1 use ordinary mean values and Σ_p log²p/p²<∞). Hence one can use actual Λ*Λ in (2), by writing its polynomial as the Kδ integral of U² and applying Hölder. One may equally use MΛ or keep only odd powers.

For f=θ₀+(Λ*Λ)/L, (2) and Stage102 (5) give vanishing normalized L² in the iterated limit on each fixed [aT,bT]. The preceding bounds give a uniform O(1) for all the stated Y, independent of δ after taking T large at fixed δ. Thus Stage97 §2–3 Plancherel applies: |f(n)|≪L in the relevant range since Σ_{d|n} Λ(d)=log n. On the low tail |t|≤T^.4 apply the ordinary integral mean value inequality as in Stage102 §6: the coefficient square sum is O(L) for N≤T^2.02, giving an unnormalized integral ≪(T^.4+T^2.02)L². Multiply by T^.8/T³ from |ĝ(t/T)|² dt/T to get O(T^−.18 L²)=o(1). On |t|>T^4 the trivial O(T^1.01) bound squared times ∫_{|v|>T³}|ĝ(v)|²dv≪T^−3 suffices. For hard Iδ use the wider D_{2δ} equal to one on the desired interval and positivity of the **combined** square. This proves (A), also with Λ replaced by its odd powers only and both factors screened by M.

## 3. Quadratic small-divisor annihilator

Unconditionally ||MW₂||_H→0. In the Stage101 §2 proof freeze log m at log n as before (the quadratic divided by 2L has bounded derivative). The unscreened-by-outer-M coefficient for q coprime to P now is

    2λ(q)/(qL) Σ_{k≤Y,(k,P)=1} λ(k) log²(Y/k)/k,    Y=√n/q.

This sum is twice the integral of the previous single-log sum against dy/y from 1 to Y. Hence |c_q|+X|c'_q|≪∏_{p|P}(1+1/p)/q, with no extra power of L. CRT, endpoint variation and the same dual large sieve as Stage101 give its bound (2) unchanged.

For λ(m)=1, the full square in the divisor sum contributes twice the positive-part square. Write V(p^j)=log p for odd j, zero otherwise, and C(p^{2k})=k log²p for k≥1, zero otherwise. Exactly

    1_{λ=1} W₂ = 1□ * (V*V+C)/L.                                 (3)

Indeed for a local variable x the generating function of λ(a)(b/a)^s on ab=p^j is 1/[(1+x p^(−s))(1−x p^s)]. At s=0 its value is (1−x²)^−1; the first and second logarithmic derivatives there are 2 log p x/(1−x²) and 4 log²p x²/(1−x²)². Multiply over primes and differentiate twice. For odd Ω the full square cancels by divisor pairing. This proves (3) for all multiplicities.

After screening, the contribution with square multiplier r², r>1, is negligible in ||·||_H. Indeed its polynomial is the K_{2δ} integral of the product of R_* from Stage101 §3 with U_{MV}² plus the corresponding C polynomial times R_*. Here U_{MV} uses MV instead of Λ, and C uses cutoff B and denominator L². The latter has bounded sup by Σ_{p≤T^1.1} log²p/p ≪ L² and vanishing mean square like the squares above (on a dyadic block [X,2X] of squares with X≥T^.1 use coefficient O(X^−1/2), hence mean square ≪X^−1/2+log X/Y by spacing; smaller terms by ordinary mean values). Use ∥R_*∥₄=o(1) from Stage101, the eighth moment above, and Hölder. The same C term for r=1 is negligible. For Plancherel the coefficients are O(L τ(m)) by (3), so the Stage97 endpoint and remote tail savings absorb m^.01 (the low-tail integral incurs at most an extra T^.041 by the coefficient square sum); there is no need for a uniform divisor bound by a constant. Thus

    ||M 1_{λ=1} W₂ − (MV*MV)/L||_H → 0.

By (A) the odd part of MW₂ therefore differs from θ₀ by a null vector. On primes W₂(p)=log²p/(2L); its difference from θ₀ has vanishing norm by Stage97 (4) with a smooth cutoff times v/2, followed by positivity on the hard interval. This proves (B).

## 4. Explicit test and scope

For squarefree p<q<r with r>pq one obtains W₂(pqr)=4 log p log q/L by expanding the four surviving divisors. For r≤pq the weight is [log²(pqr)−Σ_{s=p,q,r} log²(pqr/s²)]/(2L). These are nontrivial signed-window tests, not a density-model substitution. The new null vector does not give permission to discard Ω≥5, or to infer positive norm from the diagonal alone. Nor does it address a weaker density-only AH.

Sources: Lagarias–Rodgers, https://arxiv.org/abs/1905.12123 (AH context). Local google-deepmind/formal-papers snapshot 49b5d41e2a5d1ccbb67c171160a8a5edeb37b275, PaperLib/NumberTheory/EulerProduct/MertensFirst.lean, sum_primesLE_div_mul_log_sub_asymptotic, for a stronger prime harmonic input than needed. The arithmetic and spectral arguments above are on paper, not Lean-checked.

