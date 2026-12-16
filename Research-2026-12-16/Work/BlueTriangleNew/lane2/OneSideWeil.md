# A one-sided prime–zero identity for the true matched shell
Paper calculation under RH. Notation and normalization are exactly those
of AdditiveSaddle.md; Fourier convention f̂(ξ)=∫ f(g) exp(−igξ) dg here.
The prime measure below is dΨ=∑_{n≥1} Λ(n) δ_n and dμ=dΨ−dx on x>0.
Use λ=1+log N, exp((log N)^{2/3})≤V≤N/λ², and ψ supported on (1/2,2).

Choose a fixed smooth function κ, 0≤κ≤1, vanishing on (−∞,1] and
equal to 1 on [2,∞). Write k_V(g)=κ(λ²g/V). Replace both sharp lower
cuts in B_V by k_V(g) k_V(u), calling the resulting sum B*_V. This
is permitted in AdditiveSaddle (2)–(3): the same first-saddle L² bound
applies to the deleted polynomial with g≤2V/λ² and coefficients bounded
by 1, while the second saddle is unchanged because both k factors are
constant with respect to y. In particular the replacement costs
O(log²(2V)/λ+log³(2V)/√V) per normalized shell.

For 0<x<N, u>0, define
  s=uN/(N−x),   g*=ux/(N−x),   A_V(x,u)=ψ(s/(2πV)) k_V(g*) k_V(u).
Extend A_V by zero outside. Define the genuine mixed quantity
  C_V=∫_{(0,N)} ∑_{u>0} A_V(x,u) sin(u log(N−x))/(s√(N−x)) dμ(x).      (1)
Here u runs through positive zero ordinates with multiplicities. Both
x and N−x are ≫N/λ² on the support and all u≤4πV. This is a finite
prime-power sum minus a smooth real integral. Uniformly for some fixed C,
  √(2π) Re[exp(3πi/4) B*_V] = −C_V + O(λ^C/√V).                       (2)
Consequently, with precisely the dyadic V of AdditiveSaddle (3),
  tri = −2N ∑_V C_V + O(Nλ²).                                         (3)
In particular the target is now an O(λ²) **signed** sum of (1).
The estimate here does not establish that bound.

## 1. One-sided explicit formula without a pole loss
Fix u with V/λ²≤u≤4πV. Let
  f(g)=ψ((g+u)/(2πV)) k_V(g)k_V(u) (g+u)^{−3/2} exp(iΦ(g,u)),
  Φ=(g+u)log((g+u)/N)−g log g−u log u,
extended by zero outside g>0. Put z=log(x/N). Choose β(z)=β₀(z/log λ)
with β₀ smooth, supported on [−6,6] and equal to one on [−4,4].
Let
  p(z)=β(z)∫ f(g) exp(ig(log N+z)) dg,   F(x)=x^{-1/2}p(log(x/N)).
In particular F is smooth compactly supported in [N/λ⁶,Nλ⁶].
The smoothed explicit formula gives
  ∫ F dμ = −∑_γ N^{iγ} ∫ p(z) exp(iγz) dz
             − ∑_{m≥1} ∫ F(x)x^{-2m−1} dx.                          (4)
The first sum runs over all signed ordinates; RH is used. There is no
pole term: the continuous measure in μ subtracts it exactly. The trivial
zeros cost O(λ^C N^{-5/2}V^{-1/2}) since |p|≪V^{-1/2}.
In the first sum change γ to −γ. Without β, Fourier inversion gives
2π f(γ) in each summand including the factor N^{-iγ}. This step is inside
the zero integral only, not a removal of the cutoff in the prime sum.

Here is a precise tail estimate. On the support of f, write g=Va, u=Vb.
Then a,b≥λ^{-2}, π≤a+b≤4π. In the integral defining p before the β
cut, the phase divided by V has derivative in a equal to
  log((a+b)/a)+z.
On |z|≥4 log λ its magnitude is ≫1+|z| for large N. All higher
derivatives and all fixed-order derivatives of the scaled amplitude are
O_j(λ^{C_j}). Repeated integration by parts therefore bounds the j-th
z derivative, j=0,1,2, before cutoff by
  O_A(λ^{C_A} V^{j−1/2−A}(1+|z|)^{-A}).
After multiplying by 1−β, two z integrations by parts against exp(−iγz)
give a summable factor O((1+|γ|)^{-2}). Taking A=8 proves
  ∑_{g>0 zeros} f(g) = −(2π)^{-1}∫ F dμ + O(λ^C V^{-5/2}).             (5)
This argument avoids imposing analyticity on a sharp compact g cut.

## 2. The saddle and the error in the prime measure
For x=Ne^z the phase Φ+g log x has critical point g*=ux/(N−x) if
0<x<N. There its value is −u log(N−x), and its second derivative is
−u/(g*s), with s=g*+u. Thus
  p₀(z)=√(2π) exp(−iπ/4) A_V(x,u) √(x/(N−x)) exp(−iu log(N−x))/s
on 0<x<N, zero elsewhere. β equals one at every contributing saddle.
Indeed x/N=g*/s≥1/(4πλ²). The remainder r=p−p₀ satisfies, for j=0,1,2,
  ∥r^{(j)}∥∞ ≪ λ^C V^{j−2},   supp r⊆[−6 log λ,6 log λ].                (6)
For detail, in the scaled integral the outside amplitude factor is
V^{-1/2}, and second derivative of the scaled phase is −b/[a(a+b)].
On the amplitude support its modulus is bounded below by cλ^{-2}.
All fixed derivatives of phase (other than the undifferentiated constant),
amplitude and reciprocals of this curvature cost at most fixed powers
of λ. One can work on [λ^{-2}/2,20] in a. If a critical point lies
outside this enlarged interval or does not exist, the phase derivative
on the support is bounded away from zero by a fixed inverse power of λ,
by monotonicity and the margins. Two integrations by parts suffice.
Otherwise extend the interval again to [λ^{-2}/4,24] and use there the
coordinate sign(a−a*)√(2(phase(a*)−phase(a))) for the scaled phase.
Taylor's formula with integral remainder and the curvature bounds show
that this coordinate and its inverse have derivatives through every
fixed order bounded by powers of λ. The transformed amplitude vanishes
near the endpoints and extends smoothly by zero. The quadratic stationary
phase error is O(λ^C V^{-3/2}) before the outside factor, e.g. by Fourier
inversion of the transformed amplitude and |exp(iξ²/(2V))−1|≤ξ²/(2V).
For z derivatives insert (iVa)^j in the integral; differentiating the
main exponential produces exactly (ig*)^j since its phase derivative
is g*. All other terms have at least one fewer V and obey (6), including
derivatives of β, which are away from the saddle support.

It would be wrong to sum (6) absolutely over n: that would introduce a
factor of size √N. Instead apply (4) to x^{-1/2} r(log(x/N)). We show
  ∑_γ |r̂(γ)| ≪ λ^C V^{-3/2}.                                         (7)
For |γ|≤V partition into unit bins, each containing O(log(2V)) zeros.
The sum of the squared suprema of |r̂| on the bins is bounded by a
constant times ∫(|r̂|²+|(r̂)'|²), by the elementary one-dimensional
Sobolev inequality on each bin. Plancherel and (6) bound its square
root by O(λ^C V^{-2}), since differentiation in frequency inserts z.
Cauchy over the O(V) bins gives the claim there. For a dyadic shell
R≤|γ|<2R with R≥V apply the same argument to r'' and divide by R².
It gives O(λ^C log(2R) R^{-3/2}), summable as required. The trivial
zeros are negligible as before. Thus the signed prime-measure error
after (5), summed over O(V log(2V)) choices of u, is O(λ^C/√V).
Here the fixed exponent C is harmless since V≥exp((log N)^{2/3}).

Finally x^{-1/2}p₀(z) equals
  √(2π) exp(−iπ/4) A_V(x,u) exp(−iu log(N−x))/(s√(N−x)).
Together with −1/(2π) in (5) and √(2π)exp(3πi/4) in (2) the constant is
−i; its real part after multiplying by exp(−iu log(N−x)) is
−sin(u log(N−x)). This proves (2).

## 3. What the first large-sieve estimate actually gives
Even on the central block u≈V, x≈N, N−x≈N, the mixed sum is a long
prime polynomial sampled at zero ordinates u. Ignore only smooth
bounded factors by partitioning and Fourier expanding on this fixed
compact scaled box (fixed derivatives are bounded). For a test
polynomial P(t)=∑_{n≈N} a_n exp(−it log((N−n)/N)), the elementary
Dirichlet mean-value theorem, unit-bin Sobolev as in (7), and zero
counts give
  ∑_{u≈V} |P(u)|² ≪ log(2V)(N+V)∑|a_n|².
Indeed the frequencies have spacing ≫1/N and differentiating multiplies
coefficients by bounded factors. For prime weights the squared coefficient
sum is O(N log N). With the normalization 1/(V√N), Cauchy over u thus
gives only O(√(N/V) log(2V) √log N) for the discrete part, not a
logarithmic saving. Centering by dx is crucial to (4), but a second
application of the explicit formula with no new estimate simply
returns the original balanced gamma kernel. No independence or pair
correlation input has been assumed.

