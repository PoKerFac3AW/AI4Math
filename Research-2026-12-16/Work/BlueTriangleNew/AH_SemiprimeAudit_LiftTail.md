# Independent reciprocal estimate for the actual primitive lift tail

This note uses **Dirichlet GRH** (including ordinary RH); no spacing assumption or half-grid. Use AH_SemiprimeAudit_GateConductor and AH_SpectralHighLift with C_hi or C_mid, fixed ε. The variables are exactly their primitive lift variables
    q=p s,  H=q c t,  h=s c t,  m=t n.
In particular t is NOT assumed equal to gcd(h,m). Fix η>0 and multiply each lift term by a fixed smooth test J(u_t) supported in (η,.31). Then the normalized sum of all these weighted p-divisible lifts is
    O_{ε,η,J}(T^(−η/3)).                                              (1)
The same estimate holds for s=1 alone, or for s>1 alone. For a fixed smooth cutoff supported where u_s+u_c<.20−η one may instead use this cutoff alone: f enforces u_t≥η, so a smooth J equal to one there can be inserted, with e.g. η replaced by η/2. The estimate does not bound the t-small region, and cannot be subtracted from independently estimated overlapping sectors without checking the masks.

## 1. Sum primitive characters before applying reciprocity

Suppress 1/L³, f,G,C,w and the logarithms of p and d for notation, L=log T. In HighLift §1, sum over primitive χ mod q first. On d coprime to H and (n,q)=1 the resulting summand is exactly
    [μ(s) μ(t) μ²(c) Λ(d)]/[T q c φ(c) φ(t)]
       × Σ_{a|q} e(nd inverse(ac mod q/a)/(q/a))/φ(a).                  (2)
Indeed the normalized Gauss transform is 1/φ(q) times
    Σ_{z mod q, unit} e(z/q) Σ_{χ primitive} χ(nd) barχ(cz).
Use inclusion-exclusion on characters induced from q/a. The congruence z≡nd/c mod q/a contributes e(nd inverse(ac)/(q/a)) c_a(1) by CRT. Its Ramanujan sign μ(a) cancels the inclusion-exclusion sign. The phase at modulus one means 1. The condition (n,q)=1 is retained; in particular no coprimality between n and c is inserted.

Write dyadic sizes schematically as q≈Q,c≈R,t≈U,d≈D,n≈N. Then DN≍T Q R, D≫T^(2−ε/2), Q≤T^1.30, R≤T^.30. On the effective support p>T^.69 and n≪T^(.30+ε/2), and a prime p can be recovered from q. In (2), d not coprime to H contributes negligibly even if added: O(L²) prime powers per H, outside sums costing ≪T^o(1) Q/D per box by absolute values (sum t with 1/φ(t)). Thus imposing or removing d-unit conditions may be done where convenient.

The terms p|a have a factor ≪T^o(1)/p and modulus q/a≤T^.30. For fixed remaining variables, the d sum on a smooth dyadic box is bounded by
    T^o(1) [D/φ(q/a) + √(D q/a)]
by expansion in characters of the units and GRH for the nonprincipal smooth prime twists. Here the principal additive coefficient has modulus ≤1/φ(q/a) since nd's multiplier is a unit. The principal part needs cancellation too: summing 1/(p φ(q/a)) over a with p|a cannot alone give a power saving if q/a=1. We address it exactly below rather than discarding it.

## 2. The lower-modulus correction has a signed boundary

Put a=p a₀, q/a=s/a₀. In the sum over a₀|s the principal d coefficients together equal
     Σ_{a₀|s} μ(s/a₀)/[φ(p a₀) φ(s/a₀)] = 1_{s=1}/(p−1).
The nonprincipal error, including prime powers at nonunits, costs at most
    T^o(1) (Q/P) √(T^.30/D) ≪ T^(−.54+o(1))
per box with p≈P, since Q/P≪T^.30. One may use ordinary PNT for the remaining integral after this exact cancellation, or GRH for the principal error. Thus s=1 has a genuine residual which must be treated with μ(t). In this case the smooth d sum trivially costs D times log powers. For fixed p,c,n,d the only t dependence is
   Σ_{(t,c)=1} μ(t) J(u_t) f(u_c+u_t)/φ(t)
with a smooth dyadic cutoff at U (one may drop p∤t by sizes). By the reciprocal zeta bound detailed in §4 it is ≪ U^(−1/2) T^o(1). Consequently the residual costs ≪(Q/P)U^(−1/2)T^o(1) with Q/P=1. This proves (1) on the p|a terms. No high-conductor contribution is being replaced by its principal term in this step; it only applies after the exact inverse expansion (2).

## 3. Four leaves on a common small modulus

Now p∤a. Write s=a b; the squarefree factors a,b,c,t are pairwise coprime. For fixed a,c use
   e(nd inverse(ac)/(pb)) = e(nd/(p b a c)) e(−nd inverse(pb)/(ac)).
The inverses on each side refer to the corresponding denominator. Fix g=(n,ac), so g|c, write n=g n₁ and K=ac/g. The last twist on units is e(−d n₁ inverse(pb)/K). Its expansion into χ(d n₁) barχ(pb) over characters modulo K has total absolute coefficient ≤√K by Parseval on the unit group; this includes K=1. We may retain just d coprime to K by §1. Here (n₁,K)=1, (b,ac)=1, p>ac, and (n,q)=1 imposes additionally (n₁,b)=1. The condition (n₁,c/g)=1 is already present in χ. The dependence of the character coefficients on a,c,g only is essential.

Use smooth dyadic partitions of the variables p≈P,b≈B,t≈U,d≈D,n≈N. The common oscillation is w(x)e(Tx), x=nd/(Tp b a c). Its logarithmic Fourier transform is rapidly negligible outside a fixed positive interval of frequencies comparable to T (with the convention x^{iτ}), by repeated integration by parts, and has L¹ norm O(√T) by Plancherel and Cauchy. Independent log tests such as f, J and G may be separated as follows: leave J and G on t and p respectively and expand f(u_a+u_b+u_c+u_t) in its single Fourier variable ξ with decay O((1+|ξ|)^−4). Only the two Möbius leaves see ξ. All support inequalities used to drop redundant conditions are established on the original boxes, before separation. For example one can retain only boxes meeting the support, so p>ct and p>n on the full enlarged boxes at large T.

Expand (b,n₁)=1 and (b,t)=1 by divisors e|b,n₁ and k|b,t, respectively. Restrictions against fixed ac remain local to each leaf. Put l=lcm(e,k), with l squarefree since b is; cases incompatible with the other unit conditions are zero. For fixed χ,τ,ξ the four sums on p,d,n₁,b and the t sum, after extracting the outside size 1/(T P a² B c² U) up to T^o(1), have respective bounds
    √P,  √D,  √(N/(g e)),  √(B/l),  √(U/k),                       (3)
up to T^o(1)(1+|ξ|)^.1. The normalized weights on the Möbius variables are μ(b) and μ(t)t/φ(t) times bounded smooth factors after dyadic scaling. In particular b carries a 1/b, not 1/φ(b), before this scaling. For s=1 simply fix a=b=1; the corresponding estimate needs no b summation. All factors in (3) are justified below.

By ∑_{e,k≤T²}1/√(e k l) ≪ L² (write the summands as √gcd(e,k)/(ek) and sum by the gcd), we may sum the coprimality expansions. Since ND≍T P a B c, multiplying by the Fourier L¹ cost and the character cost yields
   T^o(1) √T √(ac/g) √(P D N B U/g)/(T P a² B c² U)
       ≪ T^o(1)/(a c g √U).
Sum first g|c and then a,c harmonically, and use U≫T^η. This proves (1).

## 4. Analytic inputs in the leaf bounds

For completeness, the GRH bounds used here are the following familiar Mellin estimates. For primitive nonprincipal Dirichlet L-functions and ζ on σ≥1/2+κ (fixed κ>0), the function and its reciprocal are ≪_{κ,ν}(r(2+|v|))^ν for every ν>0, away from the ζ pole; r denotes conductor. One proof is to take log L in a disk centred at 2+iv reaching σ=1/2+κ/4. There are no zeros. Polynomial growth from the functional equation and Borel–Carathéodory give O_κ(log(r(2+|v|))) on the smaller disk reaching 1/2+κ/2. On the disk reaching only 1+κ/4 the logarithm is O_κ(1) by its absolutely convergent series. Three circles gives O_κ(log(r(2+|v|))^λ) on the disk reaching 1/2+κ, with λ<1. For ζ at bounded heights use compactness on the relevant contours (the reciprocal is regular at its pole). Deleted Euler factors at primes dividing integers of polynomial size cost T^o(1) since their number is o(log T), each costing O_κ(1). For the coefficients μ(j)j/φ(j) the Dirichlet series is 1/L times an absolutely convergent Euler correction on the same half-plane: the local difference after the degree-one reciprocal factor is O_κ(r₀^(−1−σ)) at a prime r₀. A fixed divisor k of a squarefree Möbius leaf can be extracted by multiplicativity, leaving a unit restriction against k and costing at most k/φ(k)=T^o(1). The same applies to the plain μ leaf with divisor l.

For each smooth dyadic box Mellin inversion now allows the line 1/2+κ with κ arbitrarily small, giving the square root of its length up to arbitrarily small powers; the extra ξ translation on the two reciprocal leaves costs at most (1+|ξ|)^.1 by taking the exponent small. The n₁ leaf after removing e has length ≍N/(g e); any principal pole is rapidly negligible because |τ|≍T. For d and p use −L′/L on this line, bounded by logarithm powers by the local zero expansion, with the same high-frequency suppression of the principal pole. Removing proper powers on the prime p leaf costs O(√P L²). For the low-modulus calculation in §2 the untwisted principal pole is instead retained. These arguments use smooth dyadic cutoffs; no GRH bound for an isolated critical-line reciprocal, and no assumption on Dirichlet zero spacing, is used.

