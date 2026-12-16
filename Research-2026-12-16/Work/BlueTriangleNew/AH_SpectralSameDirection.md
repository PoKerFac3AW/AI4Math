# A marked distinction beyond the Xu range, and its exact arithmetic kernel

The model calculation is unconditional. The arithmetic contour below
uses RH for the clean critical-line interpretation and a mean-error
bound; it gives a reduction, NOT the unknown asymptotic. Use the
notation of AH_SpectralXu. This tests the product F J without complex
conjugation. It is not the product F conjugate(J) in [Xu, §5](https://arxiv.org/pdf/2611.34546v3#page=14).

## 1. The first difference in a single same-direction witness

For 1≤k<N put J_k=−P_k w^k. In both ACUE and continuous CUE use
the actual characteristic polynomial mark F from AH_SpectralXu,
sampled at a uniformly selected root. If k/N tends to u∈(0,1), then

   E*_ACUE F J_k − E*_CUE F J_k  → I_f(1−u) − f(1−u)/2.             (1)

This vanishes for u<1−θ and is generally nonzero above it.
The continuous model itself gives −u I_f(0)−u(1−u/2) f(0)
in this limit. For a smooth test g, sum against g(k/N)/N
to get the corresponding integrals.

Here is the finite verification. Use the signed hook
(−1)^j H_{m,j} from AH_SpectralXu, degree l=m+j+1, with
b_{m,j}=(j+1)f_m−j f_{m+1}. In the alternating determinant its
occupied exponents come from the ground list 0,…,N−1 by moving
the entry b=N−1−j to a=N+m in place, without reordering.
The sign exactly cancels the sorting permutation. Multiplication by
P_k adds k to one occupied exponent and sums those determinants, by
expansion of the determinant. Sampling contributes the inner product
with P_{l+k}/N. The continuous determinant test is integer matching;
the discrete test is matching modulo 2N.

In the continuous case there are two possible matches. Moving the
particle a to a+k gives +1; moving the entry b−k into the hole b
gives −1 if b≥k (one exchanged pair). All other moves have either
a duplicate or two excitations and hence no match. In the discrete
case the first +1 is lost if a+k≥2N, since it wraps into the ground
interval. The exception is a+k=2N+b, i.e. l+k=2N: the entry returns
to its hole and the multiplier P_{2N} is N on the ground state.
The other possible move never wraps. Therefore the signed matching
numbers are

   CUE: 1−1_{b≥k},
   ACUE: 1_{m+k<N}−1_{b≥k}+N 1_{l+k=2N}.

Multiply by −b_{m,j}/N² and sum. With t=m/N,v=j/N,
b_{m,j} tends in the Riemann sums to f(t)−v f'(t).
The continuous integral uses v≥1−u. For the difference the remaining
integral over t≥1−u is
   ∫ [ (f(t)−f'(t)/2) − (f(t)−(2−u−t)f'(t)) ]dt
     = I_f(1−u) − f(1−u)/2.
The formula at a taper corner is by integration on the smooth pieces.
In particular this is a genuine distinction of two model predictions.
It does NOT assert that arithmetic AH forces the marked ACUE law.

## 2. No per-label stationary remainder: a matched analytic weight

Write χ(s)=2^s π^(s−1) sin(πs/2) Γ(1−s) for the zeta functional
equation factor; ζ(s)=χ(s)ζ(1−s). Put L=log T. Take real
w∈C_c^∞(1,2), and

   M(s)=Σ_h μ(h) f(log h/L) h^−s,
   J(s)=Σ_p (log p/L) g(log p/L) p^−s,

with g smooth supported inside (0,1), p prime and θ<1/2 fixed.
This is the prime witness, not an assertion of a prime-power identity.
Use fixed smooth tapers as in Xu (or finite linear combinations of his
admissible polynomial tapers for the moment bounds). Define

   W_T(s)=χ(s)^−1 ∫₀^∞ 2cos(2πx) w(x/T) x^−s dx.

Meromorphic poles near bounded heights cause only negligible residues
in the fixed strip −1/4≤Re s≤5/4: on compact sets the integral and
each fixed derivative decay faster than any power by parts in x/T.
On these vertical lines and the central line, W_T is negligible
outside πT≤|t|≤6πT: repeated integrations give arbitrary decay
in T+|t| after fixed polynomial factors from χ^−1, away from its
bounded-height poles. Inside, uniformly for fixed σ in that strip,

   W_T(σ+it)=w(|t|/(2πT))+O_w(T^−1).

Indeed for t>0 scale x=t z/(2π); only the positive exponential
has a saddle at z=1, phase t(z−log z), curvature t. Its contribution
is (t/(2π))^(1/2−σ) exp(i[t−t log(t/2π)+π/4])
times w(t/(2πT)) plus relative-scale O(T^−1). This is the leading
Stirling factor of χ(σ+it). Use smooth zero extension and a fixed
quadratic chart near 1. Negative t is conjugate.

Let S sum ζ'(ρ) M(ρ) J(ρ) W_T(ρ) over all nontrivial zeros.
The weight may be replaced on RH by w(|γ|/(2πT)) at cost o(T L²):
on the contributing positive-height block Cauchy with the
Xu detector and witness second moments gives
Σ |ζ'(ρ)M(ρ)J(ρ)|≪T L² on an interior enlargement of the weight's support.
Use the single
block [2πT,4πT] and Xu's log((2πT)/(2π))=L convention, with a
smooth majorant of supp w. Outside a fixed interior enlargement
of supp w the nonstationary estimate is arbitrary-power, paying
even polynomial trivial bounds and the zero count. The two signs
of height pair into twice the real part of the positive-height sum.
Thus the comparison does not identify a complex positive-height sum
with its real part.

## 3. Exact arithmetic reduction

Up to O(T) in the unnormalized S, one has

  S = Σ_{h,p} μ(h)f_h (log p/L)g_p
         H^−1 Σ_{d,m≥1} Λ(d)log d · 2cos(2πdm/H) w(dm/(TH)),   H=hp.     (2)

Here f_h=f(log h/L), g_p=g(log p/L). The formula is especially
useful for p>T^(1−θ) where p cannot divide h. There is one H^−1
outside the inner sum and the overall sign is positive.

Proof. Integrate ζ'²/ζ times MJW_T on the two lines above, using
upward integrals divided by 2πi. The right integral minus the left
is S up to negligible residues: at repeated zeros ζ' vanishes and
there is no pole, and all other poles lie at bounded height.
Horizontal sides may be taken at ordinates avoiding zeros by
≫1/log² t, using the usual local partial fractions for ζ'/ζ and
polynomial growth in a fixed strip. The right integral is O(T):
the leading smooth weight gives rapid decay in t integration as
the Dirichlet frequencies have product ≥2, and absolute convergence
on 5/4 pays for the O(1/T) weight error. On the left use

  ζ'²/ζ = ζ'' − ζ(χ'/χ)' − χ(s)ζ(1−s)(ζ'/ζ)'(1−s).

The first two integrals move back to 5/4 with only negligible bounded
residues. The derivative of χ'/χ is O(1/|t|) there at high t.
For the last term the minus sign cancels the contour orientation.
Expand ζ(1−s)(ζ'/ζ)'(1−s)=Σ_{d,m}Λ(d)log d (dm)^(s−1).
Now χ(s) W_T(s) is the Mellin transform of the cosine test at 1−s.
Multiplying by (dm)^(s−1) H^−s gives H^−1 (dm/H)^(s−1).
Consequently Mellin inversion gives exactly (2).

## 4. The high-product strip and its actual residual

With e(v)=exp(2πiv), ŵ(ξ)=∫ w(v)e(−ξv)dv, the d,m sum including
its multiplier is exactly

   2 Re Σ_d Λ(d)log d · (T/d) Σ_{j∈ℤ} ŵ(T(jH/d−1)).                 (3)

One must keep the d cutoff d≤2TH inherited from positive m before
applying Poisson. Beyond that range the COMPLETE j sum is zero;
do not separate its tails there. For any fixed ε>0 on H≥T^(1+2ε)
the whole strip d≤T^(1+ε), even with arbitrary outer selections,
is negligible to every power. Indeed j=0 gives ŵ(−T) and every
nonzero j has distance ≫T^(1+ε)|j|. This includes the region near
d=T without treating any congruence as random.

Throughout this high-product region only j≥1 with
   |d−jH|≤d T^(−1+κ),        j≤3T
need remain for any fixed small κ>0, modulo rapid errors. This
follows by Schwartz decay and polynomial counts (sum large j
by a further two powers). Exact hits H|d are included once only.
If h>1 and p>T^(1−θ) then H has two distinct prime divisors and
no such hit supports Λ. In this region h=1 is impossible.
Equation (3) leaves primes or prime powers close to jhp, not an
independent Hardy–Littlewood average.

## 5. Removing prime powers from the actual near strip under RH

Here impose a fixed smooth high-product selection in log_T h,log_T p
supported on H≥T^(1+2ε), and p>T^(1−θ). This selection is on (2);
no claim about replacing the same cut in a zero moment is required.
On RH the contribution from d=b^j, b prime, j≥2 in this entire
selected part of (3), with the outer weights restored, is O(T^.8).
This estimate is in the unnormalized scale of S. It does not require
a gap bound. We give details, relabelling the positive Poisson index
as l to avoid conflict with the power j.

Before dropping j≠1 prime powers or restricting the Poisson index,
place a smooth multiplier ψ(d/(TH)) equal to one through 2 and
zero above 3, legitimate since the original m test vanishes beyond 2.
Keep d≥T^(1+ε) dyadically using the preceding negligible strip
(with a smooth overlap at the bottom). Retain l>0, cutting smoothly
above 5T and equal to one through 4T. Insert a smooth cutoff χ₀(v)
near zero in v=log(lH/d), equal to one in a smaller fixed neighborhood.
The errors are negligible. Write the summand factor as

     T/d · ŵ(T(lH/d−1)) χ₀(v)
       = (d l H)^−1/2 G_T(v),
     G_T(v)=T e^(v/2) ŵ(T(e^v−1)) χ₀(v).

Fourier inversion in v has bounded transform supported to arbitrary
power accuracy in cT≤|t|≤CT, for suitable fixed c,C. Precisely,
for the transform against exp(−itv), change z=T(e^v−1) to integrate
ŵ(z)(1+z/T)^(−1/2−it)χ₀(log(1+z/T)). The absolute bound is immediate.
Alternatively substitute the defining integral of ŵ and integrate
in v: off the indicated height band the phase derivative
−2πTx e^v−t, x∈supp w, has size ≫T+|t|, so arbitrary decay follows
after paying the T prefactor. This uses no assumption about the
sign of the selected heights.

Separate all remaining smooth multipliers dyadically in h,p,d,l,
with Fourier series in scaled variables. Uniform rapid decay holds
for those multipliers, including ψ; keep f on the h leaf and g on
the p leaf. Each term after separation has denominator √(h p d l).
At heights ≍T the following estimates hold, up to T^o(1) and fixed
polynomials of the Fourier indices:

* The normalized L² norm of the h sum is O(L^C) by length ≤T^θ.
* The p sum is O(T^o(1)) pointwise by RH. For detail, insert a
  smooth dyadic cutoff at P, include prime powers first, and use
  Mellin inversion of −ζ'/ζ on a line where the total real part is
  1/2+ε' for arbitrarily small ε'>0. There it is O_{ε'}(log²(2+|t|))
  by the local zero expansion. The pole crossed at one contributes
  arbitrary power decay by the high imaginary shift and smoothness.
  The p^j, j≥2 corrections have trivial size O(L^C) on normalization.
* The free l sum is O(T^o(1)) pointwise by the identical Mellin
  shift with ζ itself and the classical RH implication of Lindelöf
  in Re s≥1/2+ε'. For both shifts one first takes Fourier indices
  ≤T^κ with κ sufficiently small; the remaining terms cost arbitrary
  powers by smoothness. Equivalently retain polynomial dependence
  on the indices in repeated integrations by parts.
* On a dyadic d≈D, the normalized L² norm squared for each j≥2 is
  ≪ T^o(1)(1+D^(1/j)/T) D^(1/j−1)
  by the ordinary integer mean value bound in the variable b,
  at heights jt. Since D≫T^(1+ε) and j≥2 this is O(T^(−.5+o(1))).

Cauchy between h and the powers, with the two other pointwise
bounds, gives T^(3/4+o(1)) including the Fourier integration length T.
Summation over j and dyadic pieces proves the asserted bound.
Thus on this smooth high-product strip the residual may be written
solely with actual primes d, weight log² d, d≠l hp and
0<|d−l hp|≤d T^(−1+κ). The estimate does not address that residual.

## 6. Normalization and what would distinguish models

For nonnegative w of integral one, the positive ordinate weight
has mass T L+O(T) by the zero counting formula (the height is
2πT times the integration variable). With F=ζ'M/L and the J in §2,
the real positive-height weighted mean of FJ is therefore

    [1/(L² (T L+O(T)))] Re Σ_{h,p} μ(h) f_h (log p) g_p
          Σ_{d≤2TH} Λ(d)log d · (T/d)
                 Σ_{l∈ℤ} ŵ(T(lH/d−1)) + o(1).

Indeed S contains both signs, hence division by 2, canceled exactly
by 2 Re in (3). The extra L from J was displayed separately.
No extra factor 1/2 remains. This formula also explains why an
arithmetic evaluation cannot be obtained by reversing the conjugate
witness for free. The main distinction (1) is real for real tests.
A comparison against either prediction would test the corresponding
marked model; to deduce a contradiction with strong AH alone one
would additionally have to prove a suitable arithmetic consequence
of that spacing hypothesis, not just a model prediction.

