# Actual zeta pairs: a leakage obstruction for fixed-band pointwise majorants

Paper lemma, ordinary RH. This concerns a restricted proof method, not a counterexample to the proposed signed estimate. No substitute zero sequence is used.

Write L=log T, u=(γ−γ′)L/(2π), w(u)=(1+π²u²/L²)^(−1), and sum over all 0<γ,γ′≤T with multiplicity. Let α=log x/L≥3. Fix δ>0, δ<1, and C. For every real Schwartz function f (allowed to depend on T and x) with
  supp f̂ ⊆ [−1+δ,1−δ],   ∫ |f| ≤ C L,   f(u) ≥ w(u) cos(2παu) for ALL real u,
we have uniformly
  ∑_{γ,γ′} f(u) ≥ (1−o_{δ,C}(1)) T L²/(2π).                                  (1)
Here Fourier frequencies use exp(−2πiβu). In particular estimating each F(x,T) of WholeZeroArcCondition by such a pointwise envelope and summing these estimates on the indicated progression T≤x^(1/3) necessarily allows order at least log³ x after division by T: it cannot prove (H). This is neither a lower bound on F itself nor an obstruction to arithmetic methods or different classes of estimates.

## Proof

We use Montgomery's original pair-correlation theorem, https://public.websites.umich.edu/hlm/paircor1.pdf equations (1)–(3), Corollary 1 (6). With A=T L/(2π), uniformly for |β|≤1−δ/2,
  A^(−1)∑ w(u)e(βu) = L exp(−2L|β|)(1+o(1)) + |β| + o(1).
The Fourier inverse of L exp(−2L|β|) is w. The short-gap count in Corollary 1 implies every interval of length 1 in the u variable contains O(A) ordered pairs: bin ordinates in widths 1/(4L), the squared bin counts sum to O(A), and a translated unit window meets O(1) bin shifts, each bounded by Cauchy. On the coarser scale every unit interval in γ−γ′ contains O(AL) pairs by ordinary unit counts.

Fix a large constant R. Take a fixed even real Schwartz φ with compactly supported Fourier transform, 0≤φ≤1 and φ(0)=1, for example the squared modulus of the Fourier transform of a smooth nonnegative even bump of mass 1. Define
  J(u)=φ(u/(RL)) [1−sinc²(πu/√L)],   h(u)=J(u) f(u)/w(u),
where sinc(z)=sin(z)/z. For large T, h has spectral support in |β|≤1−δ/2: J adds bandwidth O_R(1/L)+1/√L, and division by w is polynomial multiplication. We have ∫|h|≪_R C L and ∫|ĥ|≪_R C L by compact frequency support and the sup bound on ĥ.

Apply Montgomery's theorem integrated against ĥ. The two uniform o(1) remainders contribute o_R(L) since the exponential term has unit integral. To handle |β| insert a smooth fixed cutoff equal to one on the support of ĥ and supported in (−1,1); its product with |β| has inverse transform O_δ((1+|u|)^(−2)) by two integrations by parts. As 1−sinc²(πu/√L)≪min(1,u²/L), this term contributes O_{δ,R}(∫|f|/L)=O_{δ,R,C}(1). Thus
  A^(−1)∑ J(u) f(u) = ∫ J(u) f(u) du + o_{δ,R,C}(L).                     (2)
Crucially this argument allows f to grow near zero; it does not presume that the |β| term is negligible for arbitrary unmodified tests.

By Poisson summation applied to Jf (bandwidth <1),
  ∫ Jf = α^(−1) ∑_{k∈ℤ} J(k/α)f(k/α) ≥ α^(−1)∑_k J(k/α)w(k/α).
The cosine is one on that lattice. The last expression equals ∫Jw+O_R(1) by a bounded-variation Riemann sum: φ, sinc² and w each have bounded variation invariant under dilation. It is ≥ L−O(L/R+√L), since ∫w=L, 1−φ(v)≪min(1,v²), and ∫sinc²(πu/√L)du=√L.

Lastly ∑(1−J)f ≥ −∑(1−J)w. For the φ tail, the coarse unit counts give an error after division by A of at most
  O(L ∑_{k≥0} min(1,(1+k)²/R²)/(1+k²)) = O(L/R).
For the sinc² hole use the fine unit counts to get O(∑_{k≥0} min(1,L/(1+k²)))=O(√L). Combining with (2), taking the lower limit as T→∞ and then R→∞ proves (1). No zero-separation or simplicity assumption was needed.

## Scope relative to XiPrime

At anthropics/formal-math commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b the six declarations of zeta23/Solution/XiPrime.lean concern ξ′ zeros in the strip, Re ξ′/ξ on Re s≥1, and dyadic/cumulative proportions of simple critical-line and distinct ξ′ zeros. In particular xiPrime_simple_zeros_on_critical_line_quartic reports 0.86864 and 0.93432 for ξ′, not ζ. Farmer–Gonek https://arxiv.org/pdf/0803.0425 Theorem 1.1 likewise concerns ξ′ and the low normalized-frequency range. No assertion about high-frequency cancellation of actual ζ zeros follows merely by identifying these count statements with spacing data. The obstruction (1) applies on the ζ side itself, even before attempting such a transfer. It does not rule out using new joint ζ–ξ′ phase information.

