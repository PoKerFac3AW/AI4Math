# One actual peak forces many persistent same-sign prime–zero responses

Paper corollary of ActualPeakTree, AdditiveSaddle, OneSideWeil and
MixedZeroTrim under ordinary RH. Set λ=1+log N. Suppose
  |tri(N)| ≥ B N λ²,    σ=sgn tri(N),
with B above a fixed sufficiently large constant. The form B X(1+log X)²
on [X,2X] implies this one after changing B by an absolute factor.

In addition to the nested cell and hard shell conditions of ActualPeakTree,
there must be ≫ B distinct dyadic V with
  2 exp((log N)^{2/3}) ≤ V ≤ N/(2λ²),   l=log(2V),   l² ≫ B λ,
for which the normalized mixed shell satisfies
  σ V^{-1} ∑_u Im Z_N(u) ≥ c B λ.                                         (1)
Here Z_N is exactly the complex mixed integral of MixedZeroTrim. Moreover
each such V has a fixed submultiset U_V of actual positive zeta ordinates
with
  #U_V ≫ B² λ² V / l³,                                                      (2)
such that for every integer N' satisfying
  |N'−N| ≤ c₁ B λ N/(V l²)
we have simultaneously, for all u∈U_V,
  c₂ Bλ/l ≤ σ Im Z_{N'}(u) ≤ |Z_{N'}(u)| ≤ C l³/(Bλ).                       (3)
The shell itself retains (1) with a smaller constant on that window.
All weights at N' use its own λ'=1+log N'. The window varies with V;
membership in different shells is not independent or asserted disjoint.

## Proof

Use the smooth decomposition at N itself, not a termwise identification
of the hard-cutoff shells in ActualPeakTree with smooth saddle terms.
By OneSideWeil (3) and the sign in MixedZeroTrim,
  tri(N)/N = 2∑_V V^{-1}∑_u Im Z_N(u) + O(λ²).
Each inner normalized sum is O(l²) by MixedZeroTrim (1) and #J≪Vl.
We may drop the O(1) boundary scales at cost O(λ²). There are at most
C₀λ terms. Put b=c Bλ for fixed c>0 sufficiently small; the terms with
signed value below b contribute at most C₀λ b to the signed total.
Hence ≫ B terms remain, each with l²≫b. This proves (1). In particular
the shell threshold is of order Bλ, not Bλ².

Fix one such V. For N' in the larger range |N'−N|≤c₃ N/V keep the
fixed list of all positive ordinates ≤4πV, with multiplicities. Extend
Z by zero under its smooth lower cutoff; the endpoint margins above
ensure the shell is admissible. Write y=log N' and
  Z⁰_y=−√(2π) exp(iπ/4) V K_y 1
with the matrix in MixedZeroTrim (2) evaluated at exp(y). The entrywise
error against Z_{N'} is O(λ^C/√V), uniformly. The diagonal factors
κ((1+y)²g/V) have y-derivative O(1/λ), and differentiating the phase
multiplies it by −i(g+u), the sum of two diagonal multiplications of
norm ≤4πV. Hence by exactly the argument of MixedZeroTrim (3), also
valid without the diagonal cutoffs,
  ‖∂_y(VK_y)‖_{2→2} ≪ V l,   ∑_u |∂_y Z⁰_y(u)| ≪ V² l².
It follows by integrating the latter bound and including both endpoint
errors that
  V^{-1}∑_u sup_{|N'−N|≤c₁ Bλ N/(V l²)} |Z_{N'}(u)−Z_N(u)|
       ≪ c₁ Bλ + l λ^C/√V ≤ b/16.
Choose c₁ small using Bλ≪l². This proves the assertion about (1).

At N remove responses with σ Im Z_N < a b/l or |Z_N|>A l³/b.
The total lost signed upper contribution divided by V is at most b/4
for sufficiently small a and large A, by the count and the second
moment (1) of MixedZeroTrim. Among the remaining responses remove
those whose displayed supremum exceeds half of σ Im Z_N. These lose
at most another b/8. The survivors have signed mass ≫V b and obey
(3) throughout the stated window, with changed constants. Each has
modulus O(l³/b) at N, proving (2). A survivor cannot cross below the
smooth cutoff, where its response would vanish.

Thus the peak forces simultaneous signed alignment across many scales
and many true samples, even with limited perturbations of the center.
There is no estimate here excluding that alignment.
