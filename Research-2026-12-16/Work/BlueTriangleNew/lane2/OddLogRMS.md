# A logarithmic RMS bound for the actual signed odd deviation
Paper theorem, assuming ordinary RH. This uses a proved consequence of
Montgomery's compact-Fourier-support theorem, not his conjecture. No
estimate uniform in a single N is deduced. The earlier papers here are
AdditiveSaddle.md and SeriesResidual.md.

Let A(N) denote the centered ordered triangle tri(N), and let D(N) denote
the even-k signed sum in SeriesResidual (1), with its actual N-dependent
scales and corrected template S(k)[2Ψ(k−1)−(k−1)]. Put L=log X. Then
  ∑_{√X≤N≤X} (|A(N)|²+|D(N)|²)/N³ ≪ L⁵.                       (1)
Equivalently the RMS of A(N)/N and D(N)/N with probability weights
proportional to 1/N on this interval is O(L²). The normalization matters:
the unnormalized log length is L/2+O(1). For any fixed c∈(0,1) the same
proof works on [X^c,X], with constants allowed to depend on c. In
particular, for B≥1 the relative logarithmic weight of N for which either
absolute value exceeds B N(log N)² is O(B^{-2}). This is not the same as
a density estimate in [X,2X] with no logarithmic loss.

## 1. Put every N on a fixed spectral list
Use the Gevrey choice ψ(w)=θ(w)−θ(2w) in SeriesResidual, where θ is 1
up to 1.1 and zero from 1.9 on, extended evenly. Take g,u positive
ordinates ≥1 with multiplicity, s=g+u, and
  a(g,u)=s^{-3/2} exp(i[s log s−g log g−u log u]).
In AdditiveSaddle (2) one can keep **all** g,u≥1: do not remove A_low
there. Both uniform saddle errors then cost O(log³(2V)/√V) per shell
after dividing by N; no other part of that proof depends on the lower
side cutoff. Thus with
  F_X(y)=∑_{g,u≥1, s≤32X} a(g,u) exp(−isy)
(sums over zero ordinates throughout), and the frequency multiplier
  P_R F_X(y)=∑_{g,u≥1, s≤32X} θ(s/(2πR)) a(g,u) exp(−isy),
we obtain
  A(N)/N = 2√(2π) Re[exp(3πi/4)
          (P_{R₁(N)}−P_{R₀(N)})F_X(log N)] + O(L²).          (2)
Here R₁(N) is the largest dyadic ≤N/(1+log N)² and R₀(N) is half the
smallest dyadic ≥exp((log N)^{2/3}). Indeed consecutive ψ terms telescope,
2π·1.9 R₁<32X, and both radii lie in [1,N] for large N. The remainder
includes the two deleted boundary arcs, the principal-value correction
and stationary errors; all were uniform per N. Exactly this formula also
holds for D(N)/N by SeriesResidual (1). In particular no fixed-height
bound is being sampled as though R₁ and R₀ were constant.

## 2. Short-bin energy of the pair spectrum
For Z sufficiently large RH implies
  # {0<g,u≤Z : |g−u|≤1/log Z} ≪ Z log Z.                      (3)
This is Montgomery, “The pair correlation of zeros of the zeta function”,
Corollary 1, formula (6), https://public.websites.umich.edu/hlm/paircor1.pdf .
Take any fixed Fourier parameter in (0,1), e.g. 1/2. The squared sinc
and 4/(4+(g−u)²) are nonnegative everywhere and bounded below by a
positive constant on this interval. No pair-correlation assertion beyond
the proved support is used.

Take frequency bins of width δ=1/(4L). For large X, δ≤1/log(64X).
For dyadic V=1,2,... up to 32X let b_j count g in [jδ,(j+1)δ) with
1≤g≤2V. By (3) and the ordinary counting law,
  ∥b∥₁ ≪ V log(2V),    ∥b∥₂² ≪ V log(2V).
Small V is covered by enlarging the constant. For s in [V,2V) the
number of ordered pairs in bin j is at most
  (b*b)_j + (b*b)_{j−1},
because a sum of two offsets can carry at most one bin. Thus the vector
of absolute coefficient masses per bin restricted to this shell has
squared ℓ² norm at most
  4 V^{-3}∥b*b∥₂² ≤ 4 V^{-3}∥b∥₁² ∥b∥₂² ≪ log³(2V).
Every bin meets at most two shells. Consequently if c_j is the total
mass ∑ |a(g,u)| for all s≤32X in the j-th bin, then
  ∑_j c_j² ≪ ∑_{V≤32X dyadic} log³(2V) ≪ L⁴.                (4)
The phases have not been used to improve this inequality.

It follows for every real y₀ that
  ∫_{y₀}^{y₀+L} |F_X(y)|² dy ≪ L⁵.                          (5)
Indeed majorize by a nonnegative smooth bump scaled to length L,
then the Fourier integral for two terms in bins j,k is bounded by
C L(1+|j−k|)^{-2} since Lδ=1/4. Sum with weights c_j c_k via (4)
and the summable kernel. The estimate is uniform in the translation.
It is an integral over length L, not a unit-length mean of order L⁴.

## 3. Variable smooth cutoffs and sampling the integers
Let K be the Schwartz inverse transform of θ(ξ/(2π)) in the angular
convention. Then P_R F_X is convolution on ℝ with R K(R·). Define
M_loc f(y)=sup_{0<r≤2} (2r)^{-1}∫_{y−r}^{y+r}|f(z)|dz.
For R≥1, |y−y'|≤1/R, Schwartz decay gives
  |P_R F_X(y')| ≪ M_loc F_X(y)
                      + ∫_{|z−y|>1}(1+|z−y|)^{-3}|F_X(z)|dz.        (6)
To see this, dominate the kernel by C R(1+R|z−y|)^{-3}, sum dyadic
annuli from 1/R to 1 using the local maximal function, and on distances
>1 use the displayed integrable tail since R≥1.
On y∈[L/2,L+1] the squared integral of the maximal term is O(L⁵):
restrict F_X to [L/2−2,L+3], apply the classical Hardy–Littlewood L²
maximal inequality, and use (5). For the tail term use Minkowski and
(5) on translated intervals, so its squared integral is O(L⁵) as well.
This avoids using the crude global supremum of a polynomial of height X.

For each integer N∈[√X,X] assign the disjoint half-open cell
[log N,log(N+1)). Its length is at least 1/(2N) and at most 1/N.
For each of the two variable radii in (2) we have R≤N, so (6) controls
the sample at y'=log N for **every** y in that cell, including at dyadic
cutoff jumps. Integrating (6) squared over the cells and using (2)
proves (1): the pointwise O(L²) error contributes O(L⁴∑ 1/N)=O(L⁵).

## 4. What is and is not gained
Using just O(log V) zeros per unit interval instead of (3) would give
∥b∥₂²≪V log²(2V) and hence O(L⁶) in (1). The gain is one logarithm in
the squared estimate on a long logarithmic interval. It is not obtained
by replacing the original real part by its absolute sum; the orthogonality
in (5) needs the full oscillation with log N.
The phase-free energy bound per shell cannot be improved to log²(2V)
merely by sharpening (3): there are ≫V² log² V ordered pairs with both
ordinates in [0.55V,0.8V] by the counting law. Their total absolute mass
is ≫√V log² V. They occupy O(VL) bins, so Cauchy from below gives
∑ c_j² ≫ log⁴ V/L on that shell, of order L³ when V is a fixed positive
power of X. This argument concerns absolute masses only. A shorter
averaging interval or uniform pointwise result would have to exploit
more structure, such as cancellation inside the pair-frequency bins.

