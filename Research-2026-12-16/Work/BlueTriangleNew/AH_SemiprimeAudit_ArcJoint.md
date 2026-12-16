# All conductors of the rational arcs at once in the actual q=p lift

Use AH_NewObservable.PrimeArcs §1 and assume Dirichlet GRH (including RH), not strong AH. Work on one smooth dyadic box with p∈[P,2P], c≈C, n≈N, d≈D, DN≍TPC. Here c is the primitive lift divisor, and the physical reduced denominator is B=c/(c,n). Keep only the actual p-only conductor, including its correction. Put
   W = μ²(c) D_c(u_c) log p G_ε(u_p) Λ(d) log d C_test(u_d)
                   w(nd/(Tpc))/(T L³ p c φ(c))
with the same dyadic weights as PrimeArcs. Keep d coprime to p; c,n are automatically units. Define for 1≤a<p the complex number
   Z(p,c,n;a) = e(a/p) Σ_{d unit mod p} W [1_{nd≡ac mod p}−1/(p−1)].
Thus summing over a first gives the actual two phases J₀+J₁; it does not give J₀ alone.

Let 1≤Q,R<P, and consider all 1≤b≤Q, 0≤h≤b, (h,b)=1 with 1≤|s|=|ba−hp|≤R. Then

  Σ_{p,c,n,b,h,s admissible} |Z(p,c,n;(hp+s)/b)|
     ≪ T^o(1) [P R Q/(T C²) · (1+R C Q N/P)]^(1/2).                 (1)

Here admissibility includes integrality of a and 1≤a<p. This is absolute even over p,c,n: only the actual d-progression discrepancy is retained inside the absolute value. All c, including even c, are allowed. Any cut on (c,n), B, their parities, or on the other exterior labels can be made simultaneously. If 2QR<P the peaks are disjoint for fixed p as in PrimeArcs; otherwise (1) bounds the sum with multiplicity, hence also the union. This is a bound on these selected peaks, not a small bound for all p−1 residues. No variable cutoff involving d is added after the characters are opened.

## 1. A common rational key

For fixed p, b, s there is at most one h, since h≡−s inverse(p) modulo b; when b=1 the sign of s selects h=0 or h=1. The key of the requested d class is
             d ≡ s c / (b n) mod p.                                   (2)
The denominator is invertible and the numerator nonzero. Thus no dyadic decomposition of an a endpoint or grouping by p mod b is needed. The denominator b need not divide c.

Dualize the absolute values at fixed p, so that any bounded complex multipliers depending on p,c,n,b,s (including e(a/p)) are allowed. The d-unit discrepancy expands exactly as
   (p−1)^−1 Σ_{χ≠1 mod p} χ(d) barχ(sc) χ(bn).
Separate the smooth d-dependent w from the exterior variables on scaled boxes by Fourier inversion as in PrimeArcs; derivatives have summable costs since DN≍TPC. The c weights C²/(cφ(c)), D_c and all log factors are T^o(1) by elementary absolute bounds, even without their cancellation. For each separated mode the d sum is bounded by T^o(1)√D, up to a fixed polynomial in the Fourier index, by GRH on each nonprincipal primitive character as in PrimeArcs §2. There is no principal d pole left.

At one mode the other sum is a character polynomial on ratios j/k, with
   1≤|j|=|s|c ≪ X=RC,    1≤k=bn ≪ Y=QN.
Every pair (j,k) admits at most τ(|j|) τ(k) decompositions, so the coefficients after grouping are ≪T^o(1) **even with arbitrary dual weights**. We do not conjugate a separate n sum inside a coupled mask.

## 2. Congruence energy of the rational keys

For any prime p and polynomial-size X,Y the number of pairs of unit keys
  j/k ≡ j′/k′ mod p,     1≤|j|,|j′|≪X,    1≤k,k′≪Y
is ≪T^o(1) XY(1+XY/p). Here is an elementary proof retaining unreduced multiplicities. Write j k′=u, j′ k=v as signed nonzero integers of absolute value O(XY). Each product has at most T^o(1) factor pairs. For each u, the progression v≡u mod p admits O(1+XY/p) choices, which proves the bound even for the true integer diagonal. This also handles negative offsets without a symmetry assumption.

By complete character orthogonality at this p the exterior second moment is ≪T^o(1) P X Y(1+XY/P). Cauchy over characters and the factor 1/(p−1) therefore cost at most T^o(1) √(D X Y(1+XY/P)), including the d estimate. Summing p and restoring the outside 1/(TPC²) gives
   T^o(1) √(D R C Q N (1+R C Q N/P))/(T C²),
which is (1). The entire argument uses one d leaf and does not require independence of responses at different p.

## 3. What this removes in the physical parity table

The given quantity has already contracted t. To retain the exact unit condition (d,pct)=1 of SpectralLiftCollapse, delete the remaining nonunit prime powers at cost o(1) in a disjoint family: the absolute discrepancy summed over all a is at most 2 label by label, so PrimeLift §1 pays the same negligible error. For the union of overlapping arcs first select a representative, then use this same bound. At fixed p,B,V the original q=p class is unchanged on replacing c=g B,n=g V: nd≡ac if and only if Vd≡aB. The physical cut B odd therefore includes the actual even c, even g terms with no change of centring. Formula (1) controls these as well as the even-B terms. It does not estimate the s>1 conductor sector (here the letter s within (1) denotes the displacement, not that conductor index).

For example take log scales P=.95, C=.25, N=.20, D=2 (meaning P=T^.95 etc.), Q=T^.10 and R=T^.41 rounded down. Then 2QR<P, R C Q N/P=T^.01 and P R Q/(T C²)=T^−.04. The right side is T^(−.015+o(1)); the previous separate denominator estimate with Q³ instead of Q would not save here. More generally (1) saves when RQ is below both T C²/P and √(TC/N) by a fixed power. These are power-sized families of the true centred classes, not a bound on the complementary classes or a contradiction.

