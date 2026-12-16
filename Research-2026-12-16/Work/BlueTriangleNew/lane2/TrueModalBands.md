# Removing selected coherent modes of the actual ordinates
Independent paper supplement to AdditiveSaddle.md. This addresses frequency
projections of the *zero counting measure*, not masks on individual
ordinates and not a claim that an angular strip has been deleted.

Let Z=∑_γ δ_γ for the full signed list of zero ordinates (both signs with
positive counting weights), under RH. Take √N≤V≤N/λ² dyadic. Choose any
finite centers x_j∈[N/3,2N/3], frequencies ω_j=log x_j separated by >4/V,
and a fixed β∈C∞_c((−1,1)), β=1 on [−1/2,1/2]. Let P_j be Z filtered by
the Fourier multiplier β(V(ξ−ω_j)) using the exp(−iξg) convention.
Set P=∑_j P_j and
  K = number of centers ≤ C₀ (V²/N) (log(N/V)/log N)².                   (1)
Uniformly for any such choice the actual B_V integral against Z⊗Z in
AdditiveSaddle can be replaced by the integral against
  (Z−P(g)dg) ⊗ (Z−P(g')dg')
at cost O_{C₀}(log(2V)) per V. Thus this costs O(λ²) over all V.
The remaining measure has zero Fourier transform on the stated half-width
bands as a distribution **before** applying the ordinate-side support cuts.
The formula does not assert disjoint frequencies after these cuts.

## 1. Explicit formula for one mode
The finite signed prime-side identity is
  2π P_j(g) = −∫ x^{-1/2} β(V(log x−ω_j)) exp(ig log x)
                     [dΨ(x)−dx+∑_{m≥1} x^{-2m−1}dx].
Indeed take this smooth compact test in the smoothed explicit formula;
the zero contribution, using γ↔−γ, integrates exactly
∫ β(V(ξ−ω_j)) exp(i(g−γ)ξ)dξ with ξ=log x. This also proves the
distributional multiplier statement and avoids endpoint regularity issues.
Therefore
  ∥P_j∥∞ ≪ (√N/V) log N / log(N/V).                                    (2)
To check it, the prime interval has length ≪H=N/V≥λ², at location ≍N.
An interval of length O(H) contains O(H/log H) primes by the single-class
upper sieve. Explicitly, repeat MicrolocalHigh §1 with sieve level
H^{1/12}, all odd primes up to that level, a single forbidden class 0,
g(p)=1/p, h(p)=1/(p−1). The same divisor inversion gives O(H/G+H^{1/2})
uniformly in the initial point, because the progression error is O(1)
for one class per prime; G≫log H follows from the same product truncation.
Higher powers in this interval number O(H/√N+log N): for exponent a≥2
successive integer a-th powers near N are separated by ≫N^{1−1/a}
by the mean-value theorem, and there are O(log N) exponents. This is
O(H/log H) for H≥λ², giving (2) after weighting by log N/√N. The
continuous and trivial-zero contributions obey the same bound.

## 2. Orthogonality and the cross terms
Use a nonnegative Schwartz weight w≥1 on [0,4π] whose Fourier transform
is supported in [−1,1]. For instance square the modulus of an inverse
transform of a smooth narrow bump at zero and rescale. Then
  ∫₀^{4πV}|P(g)|² dg ≤ ∫ w(g/V)|P(g)|² dg
   =∑_j ∫ w(g/V)|P_j(g)|² dg ≪ V K (N/V²)(log N/log(N/V))² ≪ V.
The off-diagonal is exactly zero by spectral separation: the Fourier
supports of the factors have half-width 1/V and the weight has half-width
1/V. The identity is valid also for finite-measure frequency transforms,
as is immediate from the compact prime-side identity above.

Write
  L_V(s)=ψ(s/(2πV))s^{-3/2} exp(i s log(s/N))
and restrict each input to [V/λ²,4πV], multiplying it by exp(−ig log g).
Their bilinear form against L_V(g+g') is exactly B_V when both are Z.
The Fourier transform satisfies
  |L̂_V(ξ)| ≪ V^{-1}(1+|ξ−log(V/N)|)^{-2}.
Scale s=Vy: the phase divided by V is y log y+y(log(V/N)−ξ).
On the support the second derivative is bounded below, so the second
derivative test gives the bound on the central fixed-width band; two
integrations by parts suffice outside it. The Fourier transform of the
restricted modulated Z has L² norm O(√V log(2V)) on every unit interval,
by inserting a smooth translated majorant and using the summable kernel
(1+|γ−γ'|)^{-2} and unit counts. The restricted modulated P has global
L² Fourier norm O(√V) by Plancherel and the previous estimate. Invert
L_V and apply Cauchy on unit intervals. Each mixed form P,Z or Z,P costs
O(log(2V)); the P,P term costs O(1). This proves the claimed replacement,
including all intersections, without an unsigned bound for individual
zero pairs. The same proof works with the smoothed lower cut in OneSideWeil.

## 3. Scope
In particular a coherent harmonic precisely at log(N/2), used by the
first-density diagnostic, lies in a removable narrow band on a high shell
when its center is selected. A fixed number of centers is possible with
a suitable fixed C₀ throughout the stated range. A full frequency interval
of fixed positive length would require ≍V bands, while (1) permits just
O((V²/N)(log(N/V)/log N)²). This is a strict fraction tending to zero.
There is no removal of all local coherences or of the lower-shell modes.

