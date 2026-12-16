# The actual q=p parity split and the size of the second-order t error

Use AH_SemiprimeAudit_LiftTail, LiftPrecision and AH_SpectralLiftCollapse. Keep **only** q=p, with no extra conductor gate and no truncation on the lift t. Assume Dirichlet GRH including RH, not the half-grid, and take either C_hi or C_mid of GateConductor, for fixed ε>0. The parity below is that of the lift divisor c of h, not the parity of an independently sampled prime. It must not be applied to all q=ps after merging r=ac.

## 1. Exact two phases and replacement

Here s=1, h=ct, m=tn, (c,t)=1. Thus the real contribution from any choice of c's is, up to a power-small error,

  Σ_c μ²(c) D_c(u_c) [J₀(c)+J₁(c)],                                 (1)

  J_j(c) = Re Σ_{p,n,d} (log p)G_ε(u_p) Λ(d)log d C(u_d)
            · w(nd/(Tpc)) V_j /(T L³ p c φ(c)),
  V₀=e(nd inverse(c mod p)/p),    V₁=1/(p−1).

Here D_c(x)=Σ_{(t,c)=1} μ(t) f(x+u_t)/φ(t), as in LiftPrecision. Indeed n<p, h<p and d≥T^(2−ε/2); the original restriction (d,pct)=1 can be dropped by the nonunit bound of LiftTail §1 (and reinstated if needed). All p,d may be smoothly trimmed to .69<u_p<1 and 1.99<u_d<2.4 as in GateConductor. In the following J₀ one may require d odd and (d,c)=1 by the same negligible absolute cost.

Write C₀(c) for the Euler coefficient C(c) of LiftPrecision, to distinguish the d test. Then uniformly for all |λ_c|≤1 and either phase,

  Σ_{c≤T^.30} λ_c μ²(c) [D_c(u_c)+C₀(c) f′(u_c)/L] J_j(c)
                  ≪_ε (1+log L)^A / √L.                              (2)

Consequently the odd c part is o(1) even in total variation over c, separately on each branch. The entire leading term in (1) is carried by **even** c with .20≤u_c≤.30. This conclusion does not say that even c over all lift conductors has the same property.

## 2. Cost of the first branch

Write g=(n,c), n=g v, K=c/g. Since c is squarefree, (v,K)=1. Reciprocity gives

  V₀=e(vd/(pK)) e(−v d inverse(p mod K)/K).

Expand the last factor on units modulo K into χ(v)χ(d)barχ(p), with total absolute coefficient ≤√K. Include K=1 with its sole character. The support forces v≤2K T^(−ε/2)<K. At fixed K,χ use AH_SpectralPhysicalGCD (2) with X=vd/(pK), replacing D,N there by K,v. The normalization is
   √X/(T√(K v p d)) = 1/(TpK).
Thus besides K/(cφ(c)) the resulting polynomial factors are 1/√K, a sum over v<K with coefficients χ(v)/√v, a prime sum with log p G_ε(u_p) barχ(p)/(L√p) and a d sum with Λ(d)u_d C(u_d)χ(d)/(L√d), at the respective height signs. The phase J of that note has modulus one. The stationary correction costs only a bounded smooth height multiplier. Inserting the original physical-domain remainder before expanding in χ costs O(T^(−1+o(1))) in aggregate: the comparable d count is O(TpK/v), the error there is O(T^−2) times the summand normalization with w omitted, and the remaining sum over c,p,n costs at most T^(1+o(1)) by Σ_{c≤T^.30} τ(c)/φ(c)≪L^A. Off the comparable range rapid decay absorbs polynomial counts. Thus one can also take absolute values after summing each fixed c branch.

The v polynomial has normalized second moment O(L) by ordinary mean values (K≤T^.30). Each of the two prime polynomials has bounded fourth moment uniformly in χ under Dirichlet GRH. To spell out the input: for smooth scaled tests supported a fixed distance from frequency zero apply the shifted explicit formula for the primitive inducing character as in AH_RoughGap_DirichletRatio §1. The inverse test is Schwartz on the zero coordinate L(γ−t), and the normalized local counts in bounded scaled intervals have bounded fourth moments by (2) of that note. The identical explicit formula proof for the primitive principal function ζ includes a polar term rapidly small at proportional height, by compact smooth spectral support. Summing unit scaled cells by Minkowski for centres within distance T/2 of the height block uses the same uniform moment estimate on a fixed enlargement (or split into fixed proportional blocks). Beyond that, ordinary local zero counts and Schwartz decay suffice. Gamma terms are bounded by the smooth integral, and passing from the primitive character to the induced one deletes at most O(L²) prime powers of polynomial-size bad primes, each with a power-small coefficient on these supports. Proper powers of the p leaf cost O(1) pointwise by Σ_{l≤√T, l prime} log l/l≪L and the absolute higher-power sum after division by L. If requiring (d,c)=1 in addition to (d,K)=1, the additional deleted powers are likewise negligible. No negative L-function moment or spacing is used.

Hölder and the √K character cost therefore give, up to the summably small remainders,
   |J₀(c)| ≪_ε √L Σ_{g|c} 1/(g φ(c)).
The sum over c≤T^.30 is O_ε(L^1.5 (1+log L)^A) by ordinary harmonic bounds. LiftPrecision (1) proves (2). This log budget is why a pointwise T^o(1) bound would have been insufficient.

## 3. The entire second branch and its Euler residue

Trivial absolute harmonic summation with the ordinary PNT bound gives |J₁(c)|≪_ε 1/φ(c): the d sum at n costs ≪ (Tpc/n)L and Σ_{p≤T} log p/(p−1)≪L. This proves (2) for j=1 with 1/L in place of 1/√L up to log-log factors. Replacing Λ(d) by its continuous density via PNT gives, with A(v)=(1+v)C(1+v) smoothly terminated as above and A_T(v)=∫ w(x)A(v+u_x)dx,
   J₁(c)= [L²φ(c)]^−1 Σ_p log p G_ε(u_p)/(p−1) Σ_{n≥1} A_T(u_c+u_p−u_n)/n
          + O_{ε,B}(L^−B/φ(c))
for every fixed B. Here u_p is still away from zero on support.

The positive measure L^−1 Σ_c μ²(c) C₀(c) δ_{u_c}/φ(c) tends locally to Lebesgue measure. Its unscaled Dirichlet series at z, Re z>0, is
   2·2^−z ∏_{l>2, l prime} (1−1/(l−1)²)(1+l^−z/(l−2)).
After division by ζ(1+z), the residual product converges absolutely near z=0 and takes value 1 there, prime by prime including 2. This proves the assertion by the Laplace transform at z=a/L, a>0 (or convolution with the absolutely summable residual). In particular a density factor of 1/2 must not be inserted for even c.

Apply (2), prime harmonic summation, and ordinary harmonic summation. The limiting second branch from even c alone is
   −∫ f′(x) G_ε(y) ∫_{t≥0} A(x+y−t)dt dx dy
   = ∫ f(x)G_ε(y) A(x+y) dx dy.
This is the **entire** second-branch value for all q=ps in SpectralLiftCollapse §2 and GateConductor (1), so the aggregated s>1 second branch tends to zero. For C_mid the displayed value tends to zero as ε↓0; for C_hi it tends to ∫ (2x+x²/2) f(x)dx. None of this determines the first branch at even c.

## 4. Do not model the parity as a coin toss

For c=2c₀ squarefree, p,d odd and (p,c)=1, the exact first phase is
   e(nd/(2pc₀)) (−1)^n e(−nd inverse(2p mod c₀)/c₀).
Thus its n sum is twice the n=2m sum minus the whole sum with the alternating sign removed. The even subsum has exactly the c₀ phase and w(md/(Tpc₀)); the exterior c φ(c) is twice c₀φ(c₀). In particular the even subsum in this signed decomposition does not carry D_{c₀}(u_{c₀}). In fact for odd c₀,
   D_{c₀}(x)=D_{2c₀}(x)−D_{2c₀}(x+u_2)
by separating even t. This is the local difference that kills the odd c₀ leading coefficient; it is not an independent small factor for the even c arm.

