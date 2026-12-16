# Arithmetic dual XX — a finite smooth-factor formula for both actual q=p gates

Use the even c leading form of SemiprimeAudit_PrimeLift (1),(2). Its isolation from the original q=p expression uses Dirichlet GRH as in that paper. Everything below **on that leading form** is independent of RH or a spacing hypothesis. No assertion about s>1 is made. Let 0<ε<.004 be fixed, C either C_hi or C_mid of GateConductor, L=log T, u_j=log j/L. In particular these are two distinct smooth gates, not interchangeable upper rays.

Write X=Tpc, .20≤u_c≤.30, .69≤u_p≤1−ε, p prime, c squarefree even. Put
   Z_p,c(N)=1_{p∤N} [ e(N inverse(c mod p)/p)+1/(p−1) ],
   K=Tc T^(−.04),   R=√(2X),    Y=T^(2−ε/2).
We have R<K<Y since K²/(2X)=T^.92 c/(2p)≥T^.12/2. Use the common functional
   A[H]=Re Σ_{c,p} μ²(c)(−C₀(c) f′(u_c)/L) · u_p G_ε(u_p)
               /(X φ(c)) · Σ_{N≥1} Z_p,c(N) w(N/X) H(N;p,c).
Here C₀ is exactly the Euler coefficient of LiftPrecision, zero on odd c. The p cutoff can be smoothly trimmed as in PrimeLift. The normalization is that of PrimeLift because X=Tpc and the remaining Λ(d)log d is divided by L². The p-unit indicator is legal: on the original support N=nd with d≥Y and n≤2X/Y<p; p|d only occurs among the exceptional prime powers below. Smoothly terminate C above 2.35 without changing any relevant argument, and put F(v)=v² C(v), extended by zero at v≤0.

## 1. An exact marked divisor identity

The q=p answer is A[H_C]+o_ε(1), where
   H_C(N)=Σ_{d|N} Λ(d)log d C(u_d)/L².
Replace this by F(u_{N_{>K}}), with N_{>K} the full part on primes >K. Indeed N≤2X<K² implies at most one such prime, with exponent one. All proper powers r^j≥Y, j≥2, cost absolutely
   ≪ T^{1−ε+o(1)} Σ_{r^j≥Y, r^j≤2T^2.30, j≥2} 1/r^j
   ≪ T^{−3ε/4+o(1)}.
For a given power, the number of its multiples is ≤2X/r^j; the exterior c harmonic factors cost T^o(1). There are O(log T) exponents, and the sum at each exponent is ≪Y^(−1+1/j), by dyadic counting even over integer bases.

Take F(v)=∫ F̂(ξ) exp(−iξv)dξ (normalizing the transform accordingly) and put β_ξ=μ * n^(iξ/L). For each N,
   Σ_{d|N, P⁺(d)≤K} β_ξ(d) N^(−iξ/L) = (N_{>K})^(−iξ/L).         (1)
Indeed the local sum through exponent a is r^(iaξ/L). The individual inverted coefficient is precisely
   W_C(d,N)=∑_{k|d} μ(k) F(u_{N/d}+u_k).                           (2)
In particular W_C is zero if d/rad(d)>2X/Y. This support test sees the actual upper boundary and allows non-squarefree d.

## 2. Two entire removable ranges

First, for any bounded mask depending on p,c,d only, the terms d≤K in (1),(2) cost O_{A,ε}(T^−A) in A for every A. This includes a hard arithmetic subfamily. Put N=dm. If p|d the weight is zero. Otherwise m↦Z_p,c(dm) is p-periodic with mean zero, since the exponential sums to −1 on the units. Each discrete Fourier coefficient has magnitude ≤2. For each k|d the weight w(m/(X/d))F(u_m+u_k) has bounded derivatives of every fixed order in m/(X/d). Poisson on each nonzero mode bounds the sum by
   O_{J,ε}((X/d) · ((X/d)/p)^−J);
indeed the translated modes are a subset of nonzero multiples of 1/p and ∑_{j≥1}j^−J is bounded. Now X/(dp)=Tc/d≥T^.04 and Σ_{d≤K} τ(d)/d≪L². This pays the full polynomial count of p before any limits. Even the exponential arm alone has zero-effective-frequency issue if retained on the units: **both arms** are included here.

Second, among the remaining d>K, delete all d with **any prime-power component >R**, up to the same rapidly decaying error. Before the first deletion, fix N and a prime r≤K whose power in N exceeds R. There is at most one such prime because N≤R², and no prime >K can then divide N. Let j be the first exponent with r^j>R and a=v_r(N). Sum (1) only for d divisible by r^j. The r-factor telescopes; all other factors are complete. After inversion the result is
   F(0)−F((a−j+1)u_r)=0.
For j=1 this follows from r≤K and a=1. For j≥2, a≤2j−1 and (a−j+1)/a≤j/(2j−1)≤2/3, hence r^(a−j+1)≤(2X)^(2/3)<Y. The omitted d≤K part of the same subfamily is covered uniformly by the first deletion. This proves a signed cancellation of this whole range, not an absolute estimate on each of its members.

## 3. What is left, and a factor grouping

The answer is thus A applied to
   Σ_{d|N, K<d≤N, r^{v_r(d)}≤R for every r|d} W_C(d,N),           (3)
up to o_ε(1). The bound d/rad(d)≤2X/Y may optionally be included. Neither the d of (3) nor its cofactor is the original prime label. Write N=dm; necessarily m≤2pT^.04. All phases are still exactly those of Z_p,c(dm), not phases averaged over independent pretended residues.

Order the exact prime-power components of d by decreasing size and greedily pack consecutive components into blocks of product ≤R, starting a new block only when necessary. There are at most three blocks: adjacent completed blocks have product >R, hence four would give d>R². There are at least two, since d>K. The prescription is unique even at the boundary. In the three-block case the product of blocks one and two, and the product of two and three, both exceed R. In either case each group contains whole prime powers, so the Mellin weight factors exactly as ∏_i β_ξ(b_i), with the single remaining modulation (m∏ b_i)^(−iξ/L). Ordering and greedy restrictions must be retained.

For a two-group version without a very small group, one can instead take the first component ≥d^(1/3) as one group, if present. Otherwise multiply successive components until reaching d^(1/3), giving a product below d^(2/3). The complement is the second group. Both groups then lie between min(d^(1/3),d/R) and max(d^(2/3),R), in particular both exceed T^.05 for large T by K/R≥T^.06/√2. No decorrelation of their β coefficients follows merely from these lengths. A direct character expansion on p with absolute Gauss costs still loses √p and neither (1) nor (3) supplies a bound for the balanced signed bilinear range. The smooth-factor formula and the two deletions are not a proof of vanishing of q=p.

