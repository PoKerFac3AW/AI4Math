# Physical d band for the full von Mangoldt witness

This is a signed estimate on all offsets in an actual power-sized band, not a bound on each offset. It is not an evaluation of the whole marked moment.

## 1. Statement and witness

Notation is as in AH_SpectralShortBias, with the six-uniform spline f of §5, centre 1/4 and radius 1/20, supported on [.20,.30], and G=G_ε as in AH_SpectralNyquist with 0<ε<.004 fixed. L=log T, u_a=(log a)/L. For any fixed real smooth ψ compactly supported in (.99,1.18),

 (1/L³) ∑_{g,p≥1, 2≤d≤T³} b(g) Λ(p) G(u_p) Λ(d)(log d)/d
        · ψ(u_d) ŵ(T(gp/d−1)) = o(1).                                  (1)

Here p is an integer, not necessarily prime. The estimate is unconditional for this sum. In the FULL real mean, changing from log-weighted primes to Λ costs o(1) under RH and strong AH: the extra witness has coefficient square sum
 ∑_{r prime,j≥2} (log r)²/(L² r^j) ≪ L^−2.
Disjoint intervals of radius c/L at the sampled zeros, Sobolev on each, and the Dirichlet polynomial second moment up to length T^(1−ε) as in Nyquist §1 give E|ΔJ|²≪L^−2. Xu's bounded E|F|² for the finite linear combination of tapers gives E|FΔJ|≪1/L. The common contour and Poisson operations of SameDirection and ShortBias apply unchanged to these coefficients. This does NOT justify replacing p by Λ separately in an already cut d sum: use the replacement before cutting. In this convention the entire real mean required by RH plus strong AH is −3/4 in successive limits, not the −22/27 larger-offset value for the old linear taper.

## 2. The collapse and reverse Poisson

Outside gp/d∈[1/2,2] the absolute tail is negligible to every power, also with G replaced everywhere by 1, since the convolution coefficients have polynomial growth. Inside that interval g≥T^.20 whenever b(g)≠0, hence p≤2T^.98 and G=1. Exactly
 ∑_{gp=n} b(g)Λ(p) = ∑_{hj=n} μ(h) f(u_h) log j.
There is no p-dependent weight left: both log d and ψ are functions of d, and the transform uses n only. Replace log j by log(d/h). For fixed h,d the spacing Th/d≥T^.02 in the transform argument implies a cost O(1/T) before outer weights, by |log(jh/d)|≪|jh/d−1| in the comparable range and Schwartz decay. Summing h,d costs at most T^.30 times log powers. Include all j∈ℤ after this replacement; j≤0 is rapidly negligible. Poisson now gives, for e(x)=exp(2πix), up to o(1),
 
 1/(TL³) ∑_{h,d,m≥1} μ(h) f(u_h) Λ(d) log d ψ(u_d)
             · log(d/h) e(md/h) w(md/(Th))/h.                        (2)

Indeed the comb in x with phase e(Tx) samples x=m d/(Th)>0, with positive phase for ŵ(v)=∫w(x)e(−vx)dx.
Write h≈H,d≈D,m≈M on dyadic blocks; M≍TH/D≫T^.02. We may impose (d,h)=1: per h the excluded prime powers number O(L²) and the normalized cost per block is ≪L^C H/D. 

## 3. Nonprincipal characters

Expand e(md/h) in characters χ(d) of the units mod h. As μ(h) restricts h to squarefree integers, write h=qb with primitive character χ mod q, (q,b)=1. By CRT its coefficient is
 τ(conj χ) χ(m) conj χ(b) c_b(m)/φ(h),
where c_b is the Ramanujan sum (for the opposite phase multiply by χ(−1)). Indeed use x modulo q and y modulo b, summing conj χ(x)e(m x b^−1/q) and e(m y q^−1/b) separately. Thus BOTH factors carry χ, not opposite twists. Expand c_b(m)=∑_{t|b,t|m}tμ(b/t), put m=tn, and use χ(d) with the further fixed restriction (d,b)=1. All q-dependent restrictions on n and d are already imposed by χ. For q≈K, b≈H/K and fixed t|b the remaining leaf product has size
 Z=DN≍TH/t ≍ TK b/t ≥ c TK,   N=M/t
on any nonempty block. Up to log powers the outside coefficient is bounded by
 √K t/(T H²) ≍ √K/(H Z).
For q≤L^B nonprincipal, the Siegel–Walfisz theorem applied directly to Λ(d)χ(d) by partial summation saves arbitrary log powers; the excluded prime powers from b cost O(L³) per d sum. The remaining absolute cost is at most L^C K^(3/2), by summing b,t and at most O(K²) characters and moduli, so B may be fixed as large as needed.

For K≥L^B use the following details of the rebalancing argument in AH_ArithmeticDual.Rebalanced §§2–4. Let v=μ1_{n≤T^.20}. On d≤T^1.18 one has
 Λ = ∑_{j=1}^6 (−1)^(j−1) binom(6,j) v^{*j} * 1^{*(j−1)} * log,
since the omitted Λ*(ε_id−v*1)^{*6} has support beyond T^1.20. Each leaf of d inherits (leaf,b)=1, the n leaf is unrestricted, and all carry χ. On their dyadic boxes, separate w, ψ and log weights by Fourier series in scaled leaf coordinates. The derivatives are bounded by fixed log powers on an enlarged smooth box since md/(Th) is bounded, and h-dependent Fourier coefficients have a common rapidly summable majorant. Thus the leaf sequences at fixed Fourier index are independent of q. Hard endpoints on individual leaves and f(u_h) outside cause no loss. Box counts and fixed divisor moments cost only L^C.

For any leaf of length ≥T^.75, necessarily free or log-weighted, partial summation with Pólya–Vinogradov and inclusion-exclusion on b gain a factor ≪τ(b)√K L^C/T^.75 over trivial. The total is ≪L^C K²/T^.75=o(1) since K≤T^.30, using ∑_{b≤X}τ(b)²≪X log³(2X).
Otherwise group the dyadic leaves into X,Y with XY≍Z and
 min(X,Y) ≫ min(Z^(1/3), Z/T^.75)=D_*.
Take one leaf if it is already ≥D_* (using the exact product of box lengths in D_*); otherwise multiply until crossing D_*. Group coefficient square sums are ≪XL^C,YL^C by fixed divisor moments. Cauchy and the primitive multiplicative large sieve on each group yield L^C √(XY(X+K²)(Y+K²)). This is the classical input used in AH_SpectralConductors §3, cf. Google DeepMind formal-papers, PaperLib/NumberTheory/Sieve/BilinearLargeSieve.lean and the dyadic totient conversion there. Multiplying the outside coefficient and summing b,t, using ∑_{b≤X}τ(b)≪X log(2X), gives
 L^C [1/K + K/D_* + K³/Z]^(1/2)
 ≪ L^C [1/K + (K²/T)^(1/3) + T^−.25 + K²/T]^(1/2).
This tends to zero even after all box sums by choosing B sufficiently large. In particular a very short n is allowed; it is not taken as an entire large-sieve group by default.

## 4. Principal character: the two axes

The principal weight is c_h(m)/φ(h). Restore the missing nonunits of d at the same negligible cost as in §2. The ordinary PNT replaces Λ(d) by continuous density 1 with arbitrary log saving by partial summation. Indeed
 ∑_{m≍M}|c_h(m)| ≤ ∑_{t|h}t·O(M/t) ≪ M τ(h),
also when M<h; multiples of t>M times the upper support constant are absent. Thus after the φ(h) divisor the normalized absolute cost is only a log power. Substitute z=md/(Th), cancelling Th from the differential, to obtain
 ∫w(z) (1/L) ∑_{h,m≥1} μ(h)c_h(m)/(φ(h)m) F_z(u_h,u_m) dz,
 F_z(x,y)=f(x) ψ(1+x−y+u_z)(1+x−y+u_z)(1−y+u_z).
These tests have fixed compact support bounded away from x=0 and y=0, uniformly for z∈[1,2] and large T.

For Re s,Re t>0 the double series with additional h^−s m^−t has Euler product
 ∏_p (1−p^(−1−t))^−1 [1+p^−s(1−p^−t)/(p−1)]
 = ζ(1+t)ζ(1+s)/ζ(1+s+t) · E(s,t).
This follows from c_p(m)=p1_{p|m}−1. The residual local factor is 1+O(p^−2) uniformly on both closed right half-planes by expanding the displayed quotient, and E(0,0)=1. Fourier-invert exp(x+y)F_z(x,y) with frequencies U,V and negative phase, taking s=(1+iU)/L,t=(1+iV)/L. Absolute convergence justifies the interchange. After division by L the multiplier tends to
 1/(1+iU)+1/(1+iV).
For |U|+|V|≤L^.9 the Laurent expansion bounds it uniformly by a constant times |s+t|/(L|st|)≪1. Outside, the elementary bounds by ζ(1+1/L) on ζ and its reciprocal give O(L²), and Fourier tails O((1+|U|)^−4(1+|V|)^−A) suffice (four x derivatives and arbitrary y derivatives uniformly). The tests converge with the same bounds as u_z→0. Each limiting summand is independent of one frequency, evaluating the test on y=0 or x=0 by Fourier inversion in that coordinate. Both vanish. In particular no mixed positive-quadrant term remains: it is the reciprocal pole at s+t=0 that cancels it. This proves (1).

The proof also applies with a smooth joint weight ψ(u_h,u_d) supported in .99<u_d<1+u_h−.02 for h on the given support, inserted after opening b and before folding the Λ convolution for each h; then p≤2T^.98 and the same axis separation holds. Nothing here controls the crossing u_d≈1+u_h or the portion beyond it for the cutoff witness. No Lean verification is claimed.
