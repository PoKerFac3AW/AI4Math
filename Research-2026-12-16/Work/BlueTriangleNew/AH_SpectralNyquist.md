# A genuine arithmetic same-side identity forced by the half-grid

This is a necessary condition, NOT an assumption that zeta has the
marked ACUE law. Assume ordinary RH and the uniform strong half-gap
hypothesis of Stage95 together. The extra RH is explicitly retained
to invoke Xu's arithmetic moment theorem. Choose a nonnegative
w∈C_c^∞(1,2) of integral one. Let E_T denote the average over positive
ordinates with weights w(γ/(2πT)) divided by their sum N_w.
Let L=log T. Use the actual detector F=ζ'(ρ) M(ρ)/L of
AH_SpectralSameDirection with a fixed Xu polynomial taper f on [0,θ],
0<θ<1/2, f(θ)=0. Write I=∫ f and I₁=∫ x f(x)dx.

Take even real smooth G_ε between 0 and 1, one on [−1+2ε,1−2ε],
zero on |u|≥1−ε, and define the actual prime witness

   J_ε(ρ)=Σ_p (log p/L) G_ε(log p/L) p^−ρ.

Then

  lim_{ε↓0} limsup_{T→∞}
    | E_T[F J_ε] − (−f(0)/3 − I + I₁) | = 0.                         (A)

The order of limits matters. For example take θ=1/3 and f(x)=1−3x
on [0,1/3]. The forced value is −13/27, whereas the continuous
unitary marked model gives −5/12, a difference −7/108.
This compares with the latter model; it is not a contradiction
until an independent arithmetic estimate separates the two.

## 1. A local sampling inequality at the edge of the band

Let x_γ=Lγ/(2π). For each fixed real even smooth H compactly
supported in (−1,1), let

   K_H(v)=∫ H(u)e^(2πiuv) du,
   Z_H(γ)=Σ_{γ'} K_H(x_{γ'}−x_γ).

For the admissible cutoffs below H(0)=1. The explicit formula of
[Xu, Lemma 3.1 and (1.1)](https://arxiv.org/pdf/2611.34546v3)
before its positivity inequality gives

   Z_H = H(0) − 2 Re J_H + o_{L²(E_T)}(1),                          (1)

where J_H is the corresponding prime sum. In detail one may use
the ordinary shifted Weil identity, retaining the smooth gamma
density H(0)log(γ/(2π))/L=H(0)+O(1/L). The two polar evaluations
are O_A(T^(.5) (1+T)^−A) by the smooth Fourier test. The prime
powers ≥2 in the witness cost o(1) in this norm: their diagonal
coefficient squares are O(L^−2), and the short polynomial at zeros
of length T^ψ, ψ<1, has normalized mean square ≪ the sum of
coefficient squares under the spacing lower bound. For the latter
claim use disjoint windows of radius c/L centred at ordinates,
integrate the elementary Sobolev inequality over each window,
then use the ordinary Dirichlet polynomial mean value bound for
the polynomial and its derivative (the latter costs at most L
in norm). This proves (1) with prime-only witnesses. The explicit
formula here does not require K_H to be nonnegative.

By the single-prime mean, equivalently Xu Proposition 6.1 with the
other letter 1,

   E_T Z_H → H(0)+2∫₀¹ u H(u)du.                                    (2)

In particular (2) applies to H=2G_ε−G_ε². The following is the
additional half-grid input:

  limsup_T E_T |2−Z_G|² ≤ 2 lim_T E_T [2−Z_{2G−G²}],               (3)

for G=G_ε fixed. To prove it on any finite occupied subset of
the lattice ½ℤ write its 0-1 sequence as a. The convolution
kernel K_H(n/2) on integer indices has multiplier 2H(u)
on the period-two frequency circle, by elementary Fourier
inversion with normalized measure du/2. Consequently the operator
R_G=2 Id−K_G* has square 2 R_{2G−G²}. At occupied indices
(R_G a)_n=2−Z_G(n/2) for the finite configuration. Hence

   Σ_{n:a_n=1} |(R_G a)_n|² ≤ ‖R_G a‖²
       = 2 ⟨a,R_{2G−G²}a⟩.

This extends the *output* to all slots, without counting an empty
slot as a zero.

For precision in passing to the true ordinates, partition the
positive height support in x-coordinates into intervals of length
B≫1, initially fixed. Use all zeros in each interval and freeze
the weight at its midpoint, extending w by zero. The total error
from weight freezing is o(1) after normalization, since its
variation is O_w(B/(TL)) and the convolutions at occupied points
are bounded for each fixed test by the uniform spacing lower
bound. The separation on the enlarged height interval is ≫1
in x and there are O(TL/B+1) blocks by length. Omitting interactions
between different blocks costs O_G(1/B)+o(1) in normalized sums:
for a point at distance d from its nearer boundary the omitted
Schwartz tail is O_G((1+d)^−3), with only O(1) points per unit
distance on either side. Outside the enlarged height interval
ordinary unit-height zero counts and Schwartz decay suffice.
Squared expressions obey the same bound by uniform boundedness.

At fixed B every block is within o_B(1) of a translate of an
occupied subset of ½ℤ, uniformly. Indeed consecutive gaps in
that block differ from positive half-integers by o_B(1), since
the derivative of γ log γ/(2π) differs from L/(2π) by O(1)
there and the actual gaps within the block are O(B/L). There
are O(B) gaps. Round the gaps and retain all original points;
there is no need to force rounded points back across block
boundaries. The two finite convolution sums change by o_B(1)
per point. Apply the finite inequality with the nonnegative
frozen weights, then let T→∞ followed by B→∞. This proves (3)
without a rate in AH.

Combining (2) and (3) yields

  limsup_T E_T |2−Z_G|² ≤ 4 ∫₀¹ u(1−G(u))²du ≤ 8ε.

By (1) this says J_ε+conjugate J_ε tends to −1 in the iterated
L² sense. No assertion of sine-kernel decay at individual zeros
or of a sharp Fourier cutoff is involved.

## 2. Using one known direction to determine the other

By [Xu v3, Lemma 2.3 and Theorem 5.1 (5.2)](https://arxiv.org/pdf/2611.34546v3#page=14),
E_T F→f(0)/2+I and E_T |F|² stays bounded. The known conjugated
prime witness satisfies

  lim_T E_T[F conjugate J_ε] = ∫₀¹ G_ε(u) [
    f(0)(1/2−u−u²/2)+(1−u)I−f(u)/2−∫_u^∞ f(v)dv ]du.

As ε↓0 this becomes −f(0)/6−I₁. Cauchy applied to
F (J_ε+conjugate J_ε+1) by the preceding section therefore proves
(A). This implication used no random-matrix identification.

## 3. A finite arithmetic target

In AH_SpectralSameDirection §6 take g=G_ε on positive frequencies
(the harmless value at zero is allowed: the contour only requires
a finite prime polynomial of length T^(1−ε)). Its explicit real
kernel with weight T/d must attain the real constant in (A) in
the same iterated sense. Thus proving for θ=1/3, f=1−3x a
limiting band separated from −13/27 would exclude the assumed
combination of RH and strong AH. A proof of the continuous prediction
is not logically required. The portion with hp>T^(1+2η) for fixed
η>0 permits the smooth true-prime reduction of that note. Smaller
hp and the transition zone are still part of this target; the
number −13/27 is NOT asserted for that selected portion alone.

