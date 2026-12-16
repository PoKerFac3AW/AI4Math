# A power saving for a p-divisible conductor sector on the actual 2-axis

Use AH_SemiprimeAudit_GateConductor §1 with C_hi OR C_mid, fixed 0<ε<.004. This result for the normalized finite sum is unconditional. It concerns the original prime witness, not an extension of its upper gate. Let H=hp, e(md/H) on the units d, and use the exact character lift of AH_SemiprimeAudit_Unconditional (2). In the p-divisible sector write

 q=ps,   s|h,   H=qct,   h=sct,   m=tn.

Here c is the inclusion-exclusion divisor of H/q in that lift, t=(H/q)/c divides m. This split is by lift terms, NOT by gcd(m,H/q). For any fixed 0<η<.05 the total normalized contribution of

                     q ≤ T^(1/2−η) c                                 (1)

is O_{ε,η}(T^(−η/4)), including s=1 or restricting to s>1. One may also impose restrictions on q,p,s,t alone. The result does not treat the entire p-divisible sum. For a nonempty interior example use log scales u_p=.74, u_s=.01, u_c=.28, t=1, u_d near 2, u_n near .03, so u_h=.29, u_q=.75. This lies strictly above the ordinary square-root conductor barrier and inside (1) at η=.02. These are scales, not prescribed exact powers.

## 1. An independent signed label

The positive m support and common d cutoff of GateConductor give p>T^.69, h≤T^.30 and hence p∤h. The zero and negative m modes are absent by support of w. As h is squarefree the factors s,c,t are pairwise coprime. Conversely on this support p is determined by q (its unique prime above T^.69), s=q/p; all q restrictions of c are already expressed by the primitive character. The exact coefficient before the d,n sums, apart from 1/L³, is

 μ(s) μ(t) μ(c)² f(u_s+u_c+u_t) (log p) G_ε(u_p)
       · τ(barχ) barχ(c) / [T q c φ(q)φ(c)φ(t)].

It is multiplied by χ(d)χ(n) Λ(d) log d C(u_d) w(nd/(Tqc)) and the unit condition (d,ct)=1. Indeed the factor t in the lift cancels that in 1/(TH); μ(c) from the lift pairs with μ(c) from h. Keep (s,t)=1 outside, and (c,t)=1 on the c sequence. No condition (m/t,c)=1 is warranted. The nonunit restriction on d can now be removed at negligible cost as shown below. In particular the variables c and n remain independent of q once the smooth weights are separated; a shared h has not been counted twice.

On dyadic q≈Q,c≈R,n≈N,d≈D the product of leaf lengths is
 Z=RND ≍ T Q R²,     Q≫T^.69,     D≫T^(2−ε/2),    Q≪T^(.5−η)R.
For fixed t the outside coefficient is at most L^A/(t√Q Z) for an absolute A. Without cancellation this costs O(L^A Q^(3/2)/t) after all primitive characters, since there are O(Q²) moduli and characters together. The d terms not coprime to ct have at most O(L²) prime powers per c,t, hence cost O(L^A Q^(3/2)/(tD)), negligible since Q≪T^.80. This removal is done after the exact character expansion, not by assuming independent primality.

## 2. Rebalancing with the extra c

Use the order-16 truncated convolution of AH_SemiprimeAudit_Unconditional §2 on d. On these boxes separate w(nd/(Tqc)) and the smooth d weights by ordinary scaled Fourier series with rapidly summable majorants independent of q. The h spline f(u_s+u_t+u_c) need only be separated on c; its compact C⁴ extension gives summable coefficients uniformly in the shift. Individual arithmetic weights such as R²/(cφ(c))≪L^A and the restriction (c,t)=1 stay on c. All factors from p and s now stay outside. At each separated index take absolute values of the product for fixed q,χ and conjugate the entire c sum there. This turns barχ(c) into χ(c) and conjugates its coefficients, with no equality claimed before absolute values. All leaves are now in one direction.

For a hard (1) one c endpoint depends on q. On the dyadic c interval use the binary decomposition of the permitted suffix into at most two intervals at each of O(L) levels. At one level and one interval retain only those q assigned to it, with at most two assignments per q. In two-group Cauchy the group not containing c thus has its ordinary large-sieve bound with multiplicity at most two. On the group containing c, enlarge to all q separately for each interval and sum its coefficient square bounds over the disjoint intervals: at each product index this is bounded by the square of the sum of the absolute coefficient majorants over all factorizations, hence the usual fixed divisor moment. This costs only log powers. For pointwise bounds there is no interval loss. Alternatively retain whole dyadic boxes strictly inside (1).

Set Y=T^(1−η)R². If any leaf has length ≥Y it must be a free d leaf or the log leaf. Pólya–Vinogradov as in Physical §3 gives total O(L^A Q²/(tY)) ≪ L^A T^−η/t. Otherwise group the leaves with products X,X′ of product comparable to Z and minimum ≫min(Z^(1/3),Z/Y), by that same elementary balancing rule. The primitive multiplicative large sieve and Cauchy cost

 (L^A/t) [1/Q + (Q²/(TR²))^(1/3) + Y/(TR²) + Q²/(TR²)]^(1/2)
     ≪ (L^A/t) T^(−η/3).

Indeed the two group bounds before normalization give L^A √(XX′(X+Q²)(X′+Q²)). Here the extra factor R² in the denominator comes from the retained c length as well as DN≍TQR; paying an absolute sum over c first would lose that gain. Summing t harmonically and all box and Fourier losses proves (1)'s estimate. Large-sieve input and formal-papers reference are as in AH_SpectralPhysical §3. No zero hypothesis or Lean certification is used.

Consequently under RH plus strong AH, the signed −2 required in GateConductor on C_mid would have to occur outside (1). This does not itself violate that requirement.
