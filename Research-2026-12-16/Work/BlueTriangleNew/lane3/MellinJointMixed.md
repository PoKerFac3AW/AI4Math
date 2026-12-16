# Smooth full-coefficient deletion: three-quarter gain with derivative jumps

Independent paper supplement to GrowingFullMixed.md, not Lean. This strengthens its (5) in the norm actually needed for (9), and treats the m=2q complement exactly. No smoothness of the hard top-half cutoff is claimed: the transition below N/2 is part of the chosen exact splitting.

## 1. What is being bounded

Use N large, λ=1+log N, N/(8λ²)≤H≤N/(4λ²), 1≤h≤H, Y≥4H, M≤N. As usual H_h F(i)=Σ_{0≤k<h}(F(i−k)−F(i−h−k)), C_Y(A,B;M)=Σ_{Y<i<M−Y} H_h A(i) H_h B(M−i), f(n)=Λ(n)−1. Take
    0<δ<1/2, 0≤α<1/2, V=N^{1−δ}.
Include all j<N^δ and all positive d satisfying
    d≤j^α,               jd≤√N/λ⁴.                                      (A)
In particular when δ(1+α)<1/2 the second cut is automatic for large N. The conclusions hold for arbitrary further restrictions or scalar multipliers of modulus ≤1 at the (j,d) level, with each whole inner sum and density kept together.

Let χ(x) be 0 through 1/3, 6x−2 from 1/3 to 1/2 and 1 thereafter. For ℓ=1,2 set
    w_ℓ(x)=χ(x) max(0,log(1/(ℓ x))),    I_ℓ=∫₀^∞ w_ℓ(x) dx/x.
The exact selected full denominator coefficient is
    χ(q/N)b_q = μ(q)/q [w₁(q/N) − (1/2)1_{(q,2)=1} w₂(q/N)],               (B)
    b_q=Σ_{q|m,m≤N} μ(m)log(N/m)/m.
Indeed, on q>N/3 only m=q,2q can occur, with μ(2q)=−μ(q)1_{(q,2)=1}. Nothing is changed at q=N/3 or N/2. In particular this incorporates the full true coefficient above N/2 and smoothly apportions **both** contributions on N/3<q≤N/2.

For ℓ fixed, use w=w_ℓ, I=I_ℓ. Put
    ρ(k)=ζ(2)^{−1}∏_{p|k}p/(p+1),
    E(y;k)=Σ_{(a,k)=1} μ²(a)w(a/y)/a − Iρ(k).
The corresponding Ramanujan polynomial, before the outside multipliers 1 and −1/2, equals
    P_ℓ(B)=Σ_{jn=B,(n,ℓ)=1} μ(n)φ(n)/n [E(N/n;ℓB)+Iρ(ℓB)].               (C)
For squarefree q write n=gcd(q,B), a=q/n. Then (a,B)=1 and c_q(B)=μ(a)φ(n); conversely squarefree n|B, squarefree a coprime to B specify this q, with the additional restrictions (n,ℓ)=(a,ℓ)=1. The density term is
    D_ℓ(B)=Iρ(ℓB) ∏_{p|B,p∤ℓ}1/p.
Its ℓ¹ norm through N is O_ε(N^ε), by the Euler-product trick in GrowingFullMixed (powers of 2 are allowed for ℓ=2).

Let g_a and g′_j be completely multiplicative with prime values
    g_a(p)=(1−1/p)1_{p∤aℓ},
    g′_j(p)=(1−1/p)1_{p∤ℓ} · (1 if p|j, else p/(p+1)).
Define R_ℓ(B) by summing over jdv=B, dv>V, (A), the expression
    μ(d)/log(dv) · {− Σ_{(a,ℓj)=1} μ²(a) g_a(d) w(adv/N)/a · [Λ(v)g_a(v)−1]
                         + Iρ(ℓj)g′_j(d)[Λ(v)g′_j(v)−1]}.               (D)
The exact convolution identity μ(n)g(n)log n=−[(μg)*(Λg−1)](n)−[(μg)*1](n) realizes (D) inside the n>V discrepancy of (C). Its second convolution contributes the signed drift W_ℓ with the correct signs: for jn=B,n>V take
    [−Σ_{(a,ℓj)=1} μ²(a) w(an/N)/a · ∏_{p|n}(1−g_a(p))
      + Iρ(ℓj) ∏_{p|n}(1−g′_j(p))]/log n.
As in GrowingFullMixed §2 its total ℓ¹ norm is O_ε(N^{δ+ε}); the additional excluded prime 2 changes only a constant. Explicitly, after inserting (N/n)^r, primes p∤aℓ in the first product or p∤ℓ in the second have local increments O(p^{−1−r}), while the exceptional factors cost ∏_{p|aℓ}(1−p^{−r})^{−1}≪_{r,s}(aℓ)^s. Take r,s sufficiently small, sum a≤N harmonically with a^s, and count j<N^δ.

With R=R₁−R₂/2, we prove
    Σ_{Y<i≤N}|H_h R(i)|² ≪_{α,δ} Nh,                                  (E)
    |C_Y(f,f;M)−C_Y(f−R,f−R;M)| ≪_{α,δ} Nh λ.                         (F)
Either conclusion remains true after adding D₁−D₂/2 and W₁−W₂/2 to R, since their ℓ¹ norms are O(√N) and one point mass has Haar norm √(2h). The deleted quantity in (F) includes both true mixed terms against the **full** sequence, not just the selected polynomial alone.

## 2. Stronger averaged derivative bound via Mellin Plancherel

Both w are continuous with compact support in [1/3,1], piecewise smooth with one-sided derivatives of bounded variation. The derivative can jump at an endpoint; no new smoothing layer is introduced. Let ŵ(z)=∫₀^∞ w(x)x^z dx/x. Two integrations by parts in log x, the second against a finite signed measure, give |ŵ(σ+it)|≪(1+|t|)^{−2} uniformly on compact σ strips. Mellin inversion, initially on Re z=1, yields
    E(y;k)+Iρ(k) = (1/(2πi))∫ ŵ(z) y^z ζ(1+z)/ζ(2+2z)
                                      ∏_{p|k}(1+p^{−1−z})^{−1} dz.
Fix small ε>0, a₀=3/4−ε and move to Re z=−a₀. The only pole crossed is at zero, with residue Iρ(k); the pole of ζ(2+2z) gives a zero, and its nontrivial zeros lie to the left by RH. In the closed strip the local factors have product ≪_ε k^ε, since ∏_{p|k}(1−p^{−1/4})^{−1}≪_ε k^ε. The standard RH subpower bounds for ζ and 1/ζ on fixed strips right of 1/2, as in CompleteTopRH4H.md, and the functional equation give
    |ζ(1−a₀+it)/ζ(2−2a₀+2it)| ≪_ε (1+|t|)^{1/4+ε}
for sufficiently small ε (choose the subpower exponents below ε/2). Ordinary convexity on the intervening strip suffices to make the horizontal integrals vanish. Thus the new integrand without y^z, call it A_k(t), satisfies
    |A_k(t)|≪_ε k^ε(1+|t|)^{−7/4+ε}.
In particular A_k∈L¹, while A_k and (−a₀+it)A_k are in L², all with the indicated k^ε norm bound. Fourier inversion in log y gives, for all y>0 and all j≥1,
    |E(y;k)| ≪_ε k^ε y^{−a₀},
    ∫_j^∞ |y∂_y E(y;k)|² dy/y ≪_ε k^{2ε} j^{−2a₀}.                     (G)
Indeed y^{a₀}E is the inverse Fourier transform of A_k and y^{a₀}y∂_y E that of (−a₀+it)A_k in L². The weak derivative agrees a.e. with the ordinary one since E is a locally finite sum of locally absolutely continuous terms minus a constant. This is an **integrated**, not pointwise, three-quarter gain on the derivative.

## 3. Actual centered arithmetic and a curved count

First replace both square brackets in (D) by Λ(v)−1. At v=p^l the absolute deviations of g_a(v),g′_j(v) from 1 are respectively ≤l/p+1_{p|a}+1_{p|ℓ} and ≤2l/p+1_{p|ℓ}. For fixed j,d,v the a harmonic sum on N/(3dv)≤a≤N/(dv) is O(1), or O(1/p) when restricted to multiples of p. The extra p=2 powers contribute O(λ) in total for fixed j,d. The preceding bounds and Σ_{p^l≤N}(l+1)log p/p≪λ³ give an ℓ¹ cost O_δ(λ³) per j,d even without the saving from 1/log(dv). The number of pairs in (A) is ≤(√N/λ⁴) Σ_{j≤N}1/j ≤√N/λ³, so all these errors have ℓ¹ norm O_δ(√N), as needed for (E).

For μ(d)≠0, (d,ℓ)=1, the replaced terms recombine identically to
    −μ(d)φ(d)/d · 1_{B>jV} f_k(B) W(B),      k=jd,
    f_k(B)=1_{k|B}(Λ(B/k)−1),    W(B)=E(jN/B;ℓ k)/log(B/j).              (H)
This follows from ρ(ℓj)g′_j(d)=φ(d)ρ(ℓjd)/d and g_a(d)=(φ(d)/d)1_{(a,d)=1}. When (d,ℓ)>1 both contributions vanish. In particular j may be even in the ℓ=2 formula and must not be removed.

## 4. The exact norm needed for partial summation

Choose a fixed κ with (1+α)/2<κ<3/4. Pick ε small enough that a₀−(1+α)ε>κ. For 2H≤B≤N we have log(B/j)≫_δ λ and jN/B≥j. Using k≤j^{1+α}, (G) gives
    sup |W| ≪ j^{−κ}/λ,      ∫_{2H}^N |W′(B)|² dB ≪ j^{−2κ}/(H λ²).   (I)
For the differentiated E use dB/B=−dy/y and 1/B≤1/(2H); for the differentiated denominator use ∫_{2H}^N dB/B²≤1/(2H). Cauchy on each unit interval gives the same bound for the **sum of squares** of discrete successive differences. It does not require an ℓ∞ bound on the derivative.

The actual Selberg input for f=Λ−1 gives, uniformly in 1≤t≤h,
    Σ_{i=1}^N |Σ_{l<t} f_k(i−l)|² ≪ Nt λ²/k,                           (J)
where l starts at zero and all sequences are zero below 1. For t≥k group by the endpoint ⌊i/k⌋ (multiplicity ≤k) and the two possible interval lengths ⌊t/k⌋,⌈t/k⌉. For t<k each window has at most one nonzero entry and each entry occurs ≤t times, so the trivial individual bound |Λ(n)−1|≪λ suffices.

For i>Y temporarily ignore 1_{B>jV} in (H). In either length-h box of the Haar transform all integer inputs exceed 2H. Summation by parts writes the weighted box with endpoint i′=i or i−h as W(i′−h+1) times the unweighted box plus
    Σ_{1≤t<h} [W(i′−t+1)−W(i′−t)] · Σ_{0≤l<t} f_k(i′−l).
The first term has ℓ² norm O(j^{−κ}√(Nh/k)) by (I),(J). For the second term apply Cauchy **in t at each i**; the first factor squared is ≤ the global difference budget (I). Now sum i and apply (J) at each t. The squared norm is
    ≪ j^{−2κ}/(H λ²) · Σ_{1≤t<h} Nt λ²/k
    ≪ j^{−2κ} Nh/k,
since h≤H. This is the step permitting the stronger exponent with no derivative smoothing.

The cut B>jV matters only on the ≤2h rows straddling it (other rows are unchanged or vanish), and only for j>2H/V≥N^δ/(4λ²). The ordinary RH pointwise prime estimate gives O(√(N/k) λ²) for every subinterval sum of f_k. By (I) its weight on each straddling row has sup norm plus variation ≪j^{−κ}/λ, using √(2h) times the L² difference bound for the variation. Thus the additional ℓ² norm is ≪j^{−κ} √(Nh/k) λ. Choose any κ′ with (1+α)/2<κ′<κ. In the boundary range λ≪_{δ,κ−κ′}j^{κ−κ′}, so both estimates together cost O(j^{−κ′}√(Nh/k)).

Finally sum these norms over (A). They are bounded by a constant times
    √(Nh) Σ_{j≥1} j^{−κ′−1/2} Σ_{d≤j^α} d^{−1/2}
    ≪ √(Nh) Σ_{j≥1} j^{−κ′−1/2+α/2} ≪_{α,δ} √(Nh).
This proves (E). Selberg gives ‖H_h f‖₂≪√(Nh)λ. Expand (F) as C_Y(R,f)+C_Y(f,R)−C_Y(R,R) and apply Cauchy only now. With the genuine shifts M=N,N−h,N−2h and coefficients 11,8,2 divided by 12h, summing O(λ) dyadic scales costs O_{α,δ}(Nλ²). A common endpoint average is harmless.

This completes deletion of all interactions of the specified exact joint summand, not the whole original square. The remaining physical sequence includes the (1−χ)b_q coefficients, the discrepancies at n≤V, and the centered terms outside (A). The conclusion is not an estimate for arbitrary separate a terms, for a coprime-pair mask, or for a standalone sharp q>N/2 cutoff.
