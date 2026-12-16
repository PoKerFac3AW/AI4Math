# The exact odd deviation after removing the Goldbach singular series
Paper consequence of the untruncated additive arcs in AdditiveSaddle §1.
Assume ordinary RH for that reduction. The arithmetic discrepancy in §2
below is unconditional. Write λ=1+log N, T=exp((log N)^{2/3}),
R(k)=∑_{a+b=k,a,b≥1} Λ(a)Λ(b), Ψ(x)=∑_{n≤x} Λ(n), and
  L(k)=2Ψ(k−1)−(k−1).
Let
  C₂=∏_{p>2}(1−1/(p−1)²),
  S(k)=2C₂ 1_{2|k} ∑_{d|k, d odd squarefree} ∏_{p|d} 1/(p−2).
Let all V here be consecutive dyadic powers in [T,N/λ²]. Put H_V=N/V and
  W_V(k)=−(1/π) ∫₀^∞ ψ(w) sin(2π w(k−N)/H_V) dw/w,
  W(k)=∑_V W_V(k).
Then the original centered triangle satisfies
  tri = ∑_{1≤k≤2N, k even} W(k)[R(k)−S(k)L(k)] + O(Nλ²).       (1)
The part from changing L to S L for all shells combined is only O(Nλ).
For the contiguous **upper** shells V≥√N one may replace S(k)L(k)
in (1) by k S(k) at total cost O(Nλ²). For V<√N retain L(k).
Equivalently on the lower shells, in the even-only convention, the
template can be written as k S(k)+4(Ψ(k−1)−(k−1)) up to total
O(Nλ). The different all-integer normalization is given in §3.

## 1. Smoothness and exact cutoffs
Choose a nonincreasing Gevrey-2 function θ on [0,∞), one up to 1.1
and zero from 1.9 on. Use ψ(w)=θ(w)−θ(2w), supported in [0.55,1.9].
This is an admissible nonnegative smooth dyadic partition. In E of
MicrolocalRH take η identically one up to 1.1 and zero from 1.9 on.
For clarity such a θ is obtained by integrating and normalizing a bump
exp(−1/(w−1.1)−1/(1.9−w)) between the endpoints, zero elsewhere.
Cauchy's formula on disks of radius a fixed small multiple of the distance
r to the nearer endpoint bounds the j-th derivative of the bump by
j!(C/r)^j exp(−c/r) ≤ C₁^{j+1}(j!)². The same derivative control holds
for ψ(w)/w on its support. Integrating by parts j times with j comparable
to a sufficiently small multiple of √|v| thus gives
  |W_V(k)| ≪ exp(−c√(|k−N|/H_V)).
This choice matters at V as small as T; a fixed inverse power of V alone
does not warrant summing arbitrary O(N²) tails.

Use the original arcs in AdditiveSaddle (before either stationary phase).
The conjugate pair of integrals against i/(2πt) gives exactly the weight
W_V(k), by expanding E(t)². For k≤1.1N every summand with a+b=k sees
η(a/N)=η(b/N)=1 and gives the coefficient R(k)−L(k). Above 1.1N the
entire smooth extension through 4N and the corresponding unweighted
coefficients up to 2N together cost O(N²λ³ exp(−c√T))=o(1). Thus before
the singular-series substitution the sum uses **all** k=1,...,2N and
W(k)[R(k)−L(k)]. There is no artificial endpoint at N.

## 2. One discrepancy cost across *all* scales
For any contiguous subfamily V₀≤V≤V₁, the sum of the frequency bumps
ψ(y/V) telescopes to θ(y/V₁)−θ(2y/V₀). Differentiate the corresponding
combined weight W_* in the real variable k. This gives a difference of
two rescaled cosine transforms of θ, multiplied by their inverse length
scales. Since θ extends evenly and smoothly across zero, each transform
is integrable on the whole line. Consequently
  ∥W_*'∥₁≪1,    ∥W_*∥∞≪1
uniformly in the number of shells (use W_*(N)=0). Also
∑_{1≤k≤2N}|W_*(k)|≪∑_V H_V≪N/V₀ by the preceding decay.

Write w(d)=∏_{p|d}1/(p−2) on odd squarefree d and zero elsewhere.
One has ∑_{d≤X} w(d)≪log(2X): bound w(d) by d^{-1} times
∏_{p|d,p>2}(1+2/(p−2)), expand the positive divisor weights and use
the convergent product ∏_{p>2}(1+2/[p(p−2)]). Also
∑_{d≥1} w(d)/d=∏_{p>2}(1+1/[p(p−2)])=1/C₂.
The tail past X is O(log(2X)/X) by dyadic summation. Counting multiples
of 2d therefore gives
  ∑_{k≤X}(S(k)−1) = O(log(2X)).
Since L on [1,2N] has sup norm and total variation O(N) by Chebyshev
and monotonicity of Ψ, partial summation gives
  ∑_{k≤2N} W_*(k)(S(k)−1)L(k) ≪ Nλ.                         (2)
The same holds with L replaced by k or L−k. This is a single cost even
over the full dyadic family, and it retains the linear prime fluctuations.
For odd k, R(k)≪λ²: one summand must be a power of two and each such
term costs O(λ). As S(k)=0, all odd terms after (2) cost O(Nλ²/T).
This proves (1).

## 3. The linear correction and the large-V simplification
The normalization caveat is that S has mean **two** on even integers,
not one. On all integers one may substitute S(k)k+(L(k)−k) for S(k)L(k)
by (2). On even integers only the correct template is instead
  k S(k)+2(L(k)−k) = k S(k)+4(Ψ(k−1)−(k−1))−2.
Indeed ∑_{k≤X}(S(k)−2·1_{2|k})≪log(2X), and apply partial summation.
On either convention the constant term can be dropped at O(N/T).
One must not use the all-integer correction on the even-only range.

For V≥√N the classical RH estimate Ψ(x)−x≪√x log²(2x) bounds L(k)−k
by O(√N λ²). The absolute sum of the upper contiguous weight is
O(√N), so the corrected term costs O(Nλ²), as claimed. Below √N this
argument alone costs O(N^{3/2}λ²/T), too large. No omission of the
lower-shell prime term is claimed.

## 4. Comparison with published short-interval estimates
Languasco–Zaccagnini, https://arxiv.org/pdf/1606.00869, Theorem 2,
equations (2) and (3), bound the exponentially weighted centered
Goldbach sum for a triangular window. For the full symmetric window
of width H the error is O(N log²(2N/H)); for arbitrary partial windows
it is O(N log² N log(2H)). Their 2Ψ(k)−k differs from L(k) by
2Λ(k)−1; against our combined weight this distinction costs O(N)
by Chebyshev. The full-window result gives the right size for a single
scale, but summing N log²(2V) over all these dyadic V gives O(N log³N).
A symmetric tent centered at N is also not the odd kernel in (1).
The partial-window estimate does not remove this logarithm. The
paper of Chirre–Hagen, https://link.springer.com/article/10.1007/s40993-026-00767-6,
concerns existence of a Goldbach number in a short interval, not a
signed weighted discrepancy of the required order. Neither result is
invoked in (1). The remaining term is a real odd deviation, not a
claim of a pointwise Hardy–Littlewood formula.
