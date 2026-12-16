# Unconditional upgrade of Long and Complete, including nonsquarefree H

Joint use of AH_SpectralPhysical §3 and AH_SemiprimeAudit_Long / Complete. **All Dirichlet GRH assumptions may be removed from the finite weighted sum estimates (1) of those two notes.** This does not remove the assumptions needed for their zero-moment interpretations. In Long one may take θ+sup supp G=1/2 with the fixed smooth endpoint convention of Complete §3. Neither improvement includes the original witness near u_p=1 at the crossing.

## 1. Reduction with all lifts retained

In Long (2) or Complete §2 group by H=hp or H=h, respectively. Write the exterior arithmetic coefficient as B_H (including μ, f, and any prime test but not the outside 1/(TH L³)). Then H≤√T and |B_H|≪L^C by ∑_{p|H}log p≤log H. The d test contains an additional log(d/H) for Complete, no problem for separation. The d and m ranges satisfy d>T^(1+η), m≤2H T^−η, so H≫T^η on nonempty blocks. On dyadic H≈R,d≈D,m≈M, D M≍TR. The nonunits (d,H)>1 cost O(L^C R/D) after summing H, by counting relevant prime powers; the same for the principal approximation. We prove that in this range replacing the exponential by the continuous principal density in Long §1 has negligible error without GRH.

Expand on the units d modulo H. For a character induced from primitive χ mod q, write H=qb, with NO coprimality between q and b. Its coefficient on χ(d)1_{(d,b)=1} is

    τ(barχ)/φ(H) ∑_{c|b, (c,q)=1, b/c|m} μ(c) barχ(c) (b/c) χ(m/(b/c)).      (2)

Indeed expand the unit condition on the summation variable z in ∑_{z mod H} barχ(z) e(mz/H) by divisors c of b. A factor (c,q)>1 kills the character. For z=cx the b/c shifts of x modulo q force b/c|m and the ordinary primitive Gauss transform gives (2). This deals in particular with p|h in Long; it is not discarded by its low density before the estimate. For q=1 the coefficient is exactly c_H(m)/φ(H). The ordinary PNT with arbitrary log saving and partial summation applies as in Physical §4, since ∑_{m≈M}|c_H(m)|≪ M τ(H); the remaining absolute cost summed over H is polynomial in L. Thus this contribution is precisely the continuous term of Long (4) or Complete §2.

## 2. Uniform nonprincipal error

Let q≈K>0 (q>1), t=b/c, m=tn and N=M/t, nonempty boxes having N≫1. Put Z=DN≍TR/t≥c₀ TK for an absolute constant c₀>0. The outside weight for fixed b,t and primitive character is at most L^C √K/(RZ), by (2). For K≤L^B, Siegel–Walfisz on the nonprincipal χ(d), for fixed m,H, gives arbitrary log saving after smooth partial summation, and primes dividing b remove at most O(L^C) per d sum. The aggregate multiplier before this saving is ≪L^C K^(3/2) by ∑_{b≍R/K}τ(b)≪(R/K)L and O(K²) moduli with primitive characters counted together. Thus B may be as large a fixed constant as needed.

For larger K use Physical §3 with v=μ 1_{n≤T^.20} and binomial order 16: the tail Λ*(ε_id−v*1)^{*16} begins beyond T^3.2. All factors of d inherit the unit condition against b, and both n and every d leaf carry χ. For fixed b,t apply dyadic separation of the smooth tests in the leaf variables as there. The outside B_H is never differentiated. The restrictions (b/t,q)=1 and the coefficient depending on q or χ are dropped only after absolute values of the separated products, not before expanding the Gauss coefficient. Each allowable n,d box has product of leaf scales comparable to Z, with absolute constants; lengths below one on a nonempty box may be reset to one. The fixed number of divisor-moment, box, and Fourier losses below is denoted by L^C, with C independent of the log thresholds.

Take Y=R√T. If a leaf is of length ≥Y, it is free or log-weighted. Pólya–Vinogradov and divisor inclusion-exclusion on b save a factor O(τ(b)√K L^C/Y), so the total is ≪L^C K²/Y ≤ L^C R/√T. Otherwise group into two products as in Physical §3, each ≫D_* = min(Z^(1/3),Z/Y) up to fixed constants. This follows by taking one leaf if already large enough (its complement has size ≫Z/Y), or by multiplying until crossing the threshold. Large-sieve Cauchy on both groups and summation over b,t then give

    ≪ L^C [1/K + K/D_* + K³/Z]^(1/2)
    ≪ L^C [1/K + (K²/T)^(1/3) + R/√T + K²/T]^(1/2).

Here the first bound applies to each b,t before extracting a uniform bound on the bracket and summing their outside weights. Indeed after dividing the two group norm product by Z, the large sieve costs at most L^C (1+K²/D_*+K⁴/Z)^(1/2); multiplying by √K/R and summing O((R/K)L) choices gives the stated bracket. All estimates therefore save for R≤√T/L^A with fixed A,B chosen sufficiently large.

Finally when √T/L^A<R≤√T, the same inequalities are at worst polylogarithmic, also by the direct no-saving treatment of K≤L^B. Complete has no such boxes when θ<1/2. In Long, every h≤T^θ on this support forces p≥T^(1/2−θ)/(2L^A); by the fixed smooth zero extension of G at 1/2−θ, its supremum there is O_{A,F}((log L/L)^F) for any fixed F. This extra factor in B_H pays all log costs. Nothing here licenses a sharp non-flat endpoint. The main terms, test limits, and signed examples are unchanged.

## 3. Exact total in the original common cutoff and the missing gate

Take the fixed ShortBias spline supported on [.20,.30], integral 1 and first moment .25. Write A_T(G) for the real part of AH_SpectralPhysical (1) **without** ψ (same d≤T³) and with G(u_p), over integer p weighted by Λ. Then A_T(1)→5/4 unconditionally.

Indeed at d≤T^.99 all nonzero gp−d have transformed distance ≥T^.01 and give arbitrary-power decay, summing the comparable polynomial range and taking the distant Schwartz tail separately. If gp=d and d is prime then b(1)=f(0)=0. Proper powers contribute O(L^−3), since their sum of d^(−1+ε)log³d converges for any fixed ε<1/2, absorbing all fixed divisor counts. At T^1.4≤d≤T³ the Taylor and Poisson step of Complete §1 does not differentiate the d weight, so also permits this hard cutoff. The total remainder is ≪L^C T^−5 (T² + T^.30) by summing (Th)^−1(1+Th/d) over h≤T^.30,d≤T³. All retained terms require m≥1 and md≤2Th≤2T^1.30, impossible. Smoothly partition the intervening u_d range with a test supported in (.99,1.18), one in (1.10,1.41), and low/high pieces in the already treated bands (transition to the first test strictly below .99 by using the low argument through .995 instead). In the first test G=1 is exactly the collapsed expression of Physical §2 up to Schwartz tails, so Physical §§3–4 give zero in the limit. The second is one on [1.20,1.30], so Complete (1) and §§1–2 here give ∫(1+v)f(v)dv=5/4.

Under ordinary RH plus strong AH only, Nyquist and Physical §1 give the gated target −3/4 in successive limits. Thus
   lim_{ε↓0} limsup_T |A_T(1−G_ε)−2| = 0.
The gate complement has u_p≥1−2ε, g≥T^.20, and u_d≥1.20−2ε−o(1) up to Schwartz tails. The full no-gate upper tail does NOT justify discarding that tail separately after the cut.

