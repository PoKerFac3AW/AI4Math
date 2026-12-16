# Whole zero arc: the precise aggregate form-factor input still missing

This is a conditional implication, not a proof of the input from RH.
It treats the entire mesoscopic gap sum at m=1 of MesoscopicGap and
hence the entire signed zero arc, not selected pairs or favorable boxes.
Throughout assume ordinary RH, let λ=1+log N and use the actual hard
list and signed B_V of SignedPhaseTable. Write F for the unnormalized
standard positive Montgomery form factor
  F(x,T)=∑_{0<g,u≤T} x^{i(g−u)} 4/(4+(g−u)²)
        =∫_ℝ e^{−2|z|} |∑_{0<g≤T} exp(ig(log x+z))|² dz.
Zeros include multiplicities. Here is one sufficient condition:
  for every real x≥3,   ∑_{T=4π·2^k, k≥0, T≤x^{1/3}} F(x,T)/T ≪ log²(2x).    (H)
The prefactor 4π only fixes the upper endpoint of the actual ordinate
list. This condition is summed in height, NOT averaged in x. It is not
claimed necessary for the original signed triangle.

## 1. Full implication

For dyadic exp((log N)^{2/3})≤V≤N^{1/4}, put l=log(2V), J=[V/λ²,4πV]
intersected with the ordinate multiset, p_g=exp(ig[1+log(2π)−log(Ng/V)]).
Then (H) implies
  ∑_V V^{-1} D_V(1) ≪ λ²,     D_V(1)=∑_{g,u∈J}(1−|g−u|)_+ Re(p_g conj p_u).   (1)
By MesoscopicGap (1) this gives ∑_V |B_V|≪λ². By AdditiveSaddle (2)
these shells in the actual triangle then cost O(Nλ²) in total; the
smaller frequencies are already within that budget. Sharp outer cuts
through a dyadic shell cost O(Nλ²) by MicrolocalRH (3) and the factor
1/|t|. The same conclusion holds at n≈X with the common smooth box
extension, since the first saddle then has η(g/(2πy)·n/(3X)) instead
of η(g/(2πy)) and at the second saddle g/(g+u)≤1, so η still equals
one when n≤3X. Here use the auxiliary first-saddle truncation at
400V instead of 100V, since 2π y x/n≤48πV on x≤6X, n≥X/2, y≤2V;
the final stationary restriction g+u≤4πV is unchanged. Fixed-factor changes of the top height cost only O(1)
shells. These statements do not bound the other arcs beyond this range.

To prove (1), by the Fejér identity of MesoscopicGap it suffices to
control the weighted squared norm of P(ξ)=∑_{g∈J} p_g exp(igξ), with
weight (1+ξ²)^{-1}. The portion |ξ|>l/2 costs O(Vl) by the unit-interval
large-sieve estimate MixedZeroTrim (4), since #J≪Vl. Partition the
ordinate list into full blocks T/2<g≤T with T=4πV·2^{−j}, j≥0.
A partial bottom block has g≪V/λ² and norm squared O(Vl²/λ²) by the
same estimate. In the following only full blocks are used.

For a full block put x₀=NT/V. The nonconstant multiplier left after
extracting x₀^{−ig} is
  m_T(g)=χ(g/T) exp(ig[1+log(2π)−log(g/T)]),
where χ is smooth compactly supported inside (1/4,2), equal to one on
[1/2,1]. Write U(z)=∑_{T/2<g≤T} exp(igz). The block in P is the
Fourier multiplier m_T applied to U, evaluated at ξ−log x₀.
On each unit interval h≤ξ≤h+1 its squared norm is
  ≪ F(x₀ e^{−h},T)+F(x₀ e^{−h},T/2)+O(T^{−2}).                           (2)
For detail, first localize U to |z−(h−log x₀)|≤20. Its squared norm
there is bounded by the two F terms by conjugation, the difference of
prefixes, and the fixed positive lower bound on the exponential weight.
Plancherel costs sup |m_T|². For the discarded part the convolution
kernel is O_A(T^{1−A}(1+|s|)^{−A}) for |s|≥19 by nonstationarity
(the multiplier phase derivative is log(2πT/g) on the support).
Use |U|≪T log(2T) and A=5. No log loss from an L¹ multiplier bound
is needed.

By Cauchy across j with summable weights 2^{−j/2}, the contribution to
(1) of all the full blocks with |ξ|≤l/2 is bounded, up to negligible
tails, by a constant times
  ∑_{j≥0} 2^{−j/2} ∑_{h∈ℤ} (1+h²)^{−1}
     ∑_{V eligible} [F(x,T)+F(x,T/2)]/T,    x=N·4π·2^{−j}e^{−h}.          (3)
Here eligibility includes |h|≤l/2+1 and the full-block condition.
The crucial fact is that x is independent of V at fixed j,h.
Also T/V≥λ^{−2}, and hence x≫N^{7/8}/λ² and x≪N^{9/8},
so T≤4πN^{1/4}≤x^{1/3} for large N. Each T and each T/2 runs over
a subset of the progression in (H) without repetition. Thus (H)
bounds the inside by O(λ²), proving (1). The same estimate bounds the
absolute value of the signed sum over just 1/log(4πV)<|g−u|<1 at each
V and then summed with weight 1/V: the removed shortest pairs cost Vl
by OddLogRMS (3), with total O(λ²).

## 2. Where the attempted finish stops

RH plus unit zero counts gives F(x,T)≪T log²(2T), yielding O(λ³), not
O(λ²), in the same argument. In Languasco–Perelli–Zaccagnini,
https://arxiv.org/pdf/1311.0597, Theorem 1 at τ=1, condition (1.2)
requires T S(x,1)/x→∞ with S(x,1)∼log x, impossible for T≤x^{1/3}.
In Carneiro et al., https://arxiv.org/pdf/2108.09258, Theorem 1 the
integration is in the normalized frequency α over long intervals, not
at a prescribed x and variable T. Here α=log x/log T≥3; the natural
unit translation in log x has width only 1/log T in α. Thus the cited
estimates do not give (H). Even a conjectural upper bound uniform on
each fixed compact α interval would require care as the lower retained
heights give α up to order λ^{1/3}. No implication from RH to (H) is
assumed, nor does failure to prove (H) show the signed target false.
