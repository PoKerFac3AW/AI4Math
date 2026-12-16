# A signed long-offset slice of the actual Nyquist kernel

Paper estimate; **additional hypothesis**: Dirichlet GRH including ζ, only needed through conductors ≤ T^(1/2−η). No half-grid, zero separation, or random-matrix identification. Use AH_SpectralShortBias (1), with w smooth real of integral one supported inside (1,2), L=log T, u_n=log n/L, ŵ(v)=∫w(x)e(−vx)dx, e(x)=exp(2πix).

Fix η>0, a real C⁴ taper f compactly supported on [0,θ] on the positive half-line (compact C⁴ extension on ℝ), G smooth compactly supported in (0,1/2−η−θ), and ψ smooth compactly supported in (1+η,3). This includes the narrow polynomial splines of ShortBias §5. The actual finite expression

  S = L^−3 Re Σ_{g≥1,p prime,d≥2} b(g) log p G(u_p) Λ(d) log d ψ(u_d) ŵ(T(gp/d−1))/d,
  b(g)=Σ_{h|g} μ(h) f(u_h)

has limit

  ∫₀^∞ ∫₀^∞ f′(b) G(y) [∫_b^{b+y} A(v) dv] dy db,       A(v)=(1+v)ψ(1+v).       (1)

For instance, if f is the unit-mass spline centred at .20, half-width .02, G≥0 supported in (.10,.15), η=.04 and ψ=1 on [1.18,1.37], this is −∫ y G(y)dy, by parts. These G's describe fixed smooth portions **inside** the near-flat part of Nyquist G_ε for all sufficiently small ε, by linearity, not the whole witness. On this slice g≫T^(1+η)/p in the effective band, and natural physical widths d/T are at least T^η. The result also applies with |d−gp|≤L^(1−c) removed, for any fixed 0<c<1, by ShortBias §§3–4 and boundedness of ψ (the exact-hit prime d=p is absent). It does not treat the main model distinction y>1−θ.

## 1. Restore the entire comb before estimating

Put H=hp. Invert the grouping g=jh, adding all j≤0 at arbitrary-power-small cost by Schwartz decay (d≤T³, spacing TH/d≥T^−2). Poisson in j, equivalently the inverse of SameDirection (3), gives

  S = L^−3 Re Σ_{h,p} μ(h) f(u_h) log p G(u_p) / (TH)
      × Σ_{m≥1,d≥2} Λ(d) log d ψ(u_d) w(md/(TH)) e(md/H) + o(1).         (2)

In particular m≤2H T^−η < H. For each H and m replace e(md/H) in the prime sum by

  C_H(m)=c_H(m)/φ(H)=Σ_{a|(m,H)} a μ(H/a)/φ(H).

Here Ramanujan's formula follows by expanding the unit indicator in the complete exponential sum. The replacement is for the main smooth **integral** in d, not for an unweighted short sample.

Here are details of the error in (2). On dyadic m≈M let D=TH/M; then d≈D. Insert a smooth cutoff in d/D equal to one through the relevant compact interval in (0,∞). Mellin separate w((m/M)(d/D)) with modulation τ∈ℝ, cost Schwartz in τ. For that fixed modulation let X_r be the sum of Λ(d) times the resulting d test on a unit residue class r modulo H, including log d,ψ, and subtract from X_r the integral of that test divided by φ(H). Then

  Σ_{r units}|X_r|² ≪ D L^C (1+|τ|)^C.                                (3)

Indeed on each character the corresponding smooth twisted prime sum minus the principal integral is ≪√D L^C(1+|τ|)^C. For a primitive character this follows directly by Mellin inversion of −L′/L, moving the line from 2 to 1/4 under GRH: the pole at one gives that integral, each zero at height γ costs ≪_A √D L(1+|γ+τ|)^−A, and the 1/4 line costs ≪D^.25 L^C(1+|τ|)^C. The usual local partial fraction expansion at 1/4, at distance ≥1/4 from every nontrivial zero, costs O(log²(2H(2+|t|))); the same estimate along horizontal edges avoiding zero heights by ≫1/log(2H(2+|t|)) suffices, using O(log(2H(2+|t|))) zeros in a unit interval. These are also the local estimates used in AH_RoughGap_DirichletRatio §2; holomorphic test decay follows by integration by parts in log(d/D). Deleted prime powers supported on H cost only L^C, since there are O(L) relevant primes with O(L) powers each. Multiplicative Parseval now gives (3) **without** a factor φ(H). The omitted nonunit classes contribute O(L^C) to each individual m sum.

By additive Parseval over all m modulo H, the squared additive errors sum to at most H times (3). Cauchy on the actual M integers, all distinct modulo H, bounds their signed sum by

  ≪ L^C (√(M H D)+M) ≪ H √T L^C

after integrating τ. Summing dyadic scales and dividing by TH costs O(T^−1/2 L^C) per h,p. The number of h,p is at most T^(1/2−η) L^C, proving o(1) in (2). This step uses cancellation in residue space, not a pointwise estimate for every additive twist. The argument estimates the original Λ including powers. Proper powers alone also have negligible contribution: their dyadic absolute mass is ≪√D L^C per m, so the same bound follows from M≤H.

## 2. Signed Euler contraction

The continuous main term after d=TH x/m is

  L^−2 Σ_{h,p,m} μ(h) f(u_h) log p G(u_p) C_H(m) A_T(u_H−u_m)/m,
  A_T(v)=∫w(x) A(v+u_x) dx.                                          (4)

It converges in the test sense A_T→A with all fixed derivatives on a common compact set. Do not take absolute values on the Möbius sum to make this replacement. Terms p|h in (4) are negligible: Σ_{m≤H}|C_H(m)|/m ≤(1+log H)τ(H)/φ(H); the sum over h multiples of p thus gains 1/p extra, and p≥T^c for some fixed c>0. Here and below fixed divisor losses on arguments ≤T³ are T^o(1).

For p∤h, h squarefree, the divisor in C_H is either a or ap with h=ab; write m=an or apn, respectively. Their signs after multiplying μ(h) are −μ(a)μ²(b) and +μ(a)μ²(b). The divisor cancels exactly from 1/m. Hence (4) is, up to o(1),

  L^−2 Σ_{p,a,b,n} [log p G(u_p)/(p−1)] [μ(a)μ²(b) 1_{(a,b)=1}/φ(ab)] /n
       × f(u_a+u_b) [A_T(u_b−u_n)−A_T(u_b+u_p−u_n)].                    (5)

Dropping p∤ab costs o(1) by the same extra 1/p estimate (use Σ_{n≤T³}1/n≪L). All variables in (5) are bounded on the original support. Crucially the common denominator is φ(ab), not ab at this step.

The signed a,b measure in (5), without normalization, acts on a compact test F(x,b) as

  Σ_{a,b} μ(a)μ²(b)1_{(a,b)=1} F(u_a,u_b)/φ(ab)
       → −∫₀^∞ ∂₁F(0,b) db.                                          (6)

For clarity, its Laplace transform at z,w with real parts 1 is

  ∏_ℓ [1+(ℓ^(−w/L)−ℓ^(−z/L))/(ℓ−1)]
      = ζ(1+w/L)/ζ(1+z/L) · H_T(z,w) → z/w.

The residual factors are 1+O(ℓ^−2) uniformly and tend to 1 at each prime; no local factor is inverted on a putative zero of the original product. A dominating bound is O((1+|z|)²): use the Laurent expansion of 1/ζ for |z|≤cL with c small, and the absolute series bound O(L) otherwise (in the latter range the pair bound O(L²) is O((1+|z|)²), which also suffices). More precisely O((1+|z|)²) uniformly follows from these two bounds, and is the bound used here. The test in (5) can be Fourier inverted in x+b and b separately after exponential damping of the measure, i.e. apply ordinary inversion to e^(x+b)F. With a fixed compact extension of f the first transform decays as (1+|ξ|)^−4, the second rapidly after an extra fixed cutoff in b, uniformly for bounded u_n,u_p. Thus dominated convergence gives (6) uniformly in the parameters, with z/w corresponding to minus the derivative in the first variable. This argument uses a common transform for a and b; replacing both by their absolute masses before taking limits would not give (6).

Finally Σ_n n^−1 δ_{u_n}/L and Σ_p log p δ_{u_p}/((p−1)L) converge on compact positive ranges to Lebesgue measure, also up to the n=1 endpoint by harmonic summation. These are bounded positive masses on the relevant compact sets, so (6) and A_T→A now apply. Integration in u_n≥0 gives −∫_b^{b+y} A(v)dv from the square bracket of (5), yielding (1). The endpoint b=0 is included in this formula; integrating by parts would retain its boundary value if f(0)≠0.

