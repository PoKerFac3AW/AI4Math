# AH arithmetic dual II: why a small-factor Haar detector cannot certify a positive constant

This is an unconditional exclusion of a class of dual tests, not a disproof of AH. It concerns actual signed windows, not interpolation of zero statistics. Use Stage101 notation and F=M 1_{Ω odd ≥3} W₂ of AH_ArithmeticDual.md. Keep λ, multiplicities, h_n=⌊n/T⌋ and both hard endpoints.

First, positivity of F is false even on the squarefree part. For repeated powers one must not use binomial multiplicities: p³ gives (9−1)log²p/(2L)=4 log²p/L, and p⁵ gives (25−9+1)log²p/(2L)=17 log²p/(2L) (p>z). For five distinct primes whose logs are each (1+o(1))ℓ, the binomial coefficient calculation is unchanged to leading order: 25−5·9+10·1=−10 in units ℓ²/(2L). Such primes can be taken in [T^.4,2T^.4] by PNT, hence within every fixed Iδ eventually. For three comparable primes of scale T^(2/3) the sign is positive. Thus retaining only Ω=3 does not produce a pointwise lower bound even before taking window differences.

**Uniform exclusion.** Partition Iδ into dyadic blocks X≤n<2X intersected with Iδ, and each block arbitrarily into consecutive cells of lengths at most C√H, H=X/T. The cells are disjoint but need not have equal lengths. Define x_n=√T D_n(F)/(√2 L n), and let Π be cellwise averaging (orthogonal projection). Then

    ∥(1−Π)x∥₂² ≪ (1+C²)(δ+1/L).                                   (1)

All ℓ² norms here are unnormalized sums. This holds even with different cells chosen after observing F. In particular for *any* test y of norm at most one whose sum is zero separately on every such cell,

    |Σ x_n conj(y_n)| ≪ (1+C)√(δ+1/L).

No independence from the data, sign restrictions, or bound on the number of tests is necessary; this includes choosing a detector to maximize the signed correlation. It includes arbitrary centered periodic weights of period q≤√H reset on complete periods, as well as centered small-factor divisibility tests reset on windows of this size. It does **not** cover an arbitrary superposition of different periods with uncontrolled low-frequency leakage.

**Proof.** One has Σ_{X≤m≤3X}|F(m)|² ≪ XL. Indeed remove the two indicator factors for the upper bound and use the unscreened W₂ estimate. Write W₂(m)=2/L Σ_{a|m,a≤√m}λ(a) log²(√m/a). As in Stage100 §3, expanding 1_{a|m} gives a coefficient at each reduced frequency of denominator q≤√(3X) bounded by O(1/q), with derivative in m of size O(1/(Xq)), by integrating the bounded single-log harmonic sum. This includes the constant term. The dual large sieve with minimum spacing ≥1/(3X) and summation of the coefficient variation as in Stage100 gives O(X Σ_{q≤√(3X)} φ(q)/q²)=O(XL). This argument also works for any restriction of the support.

Let S(j)=Σ_{m≤j}F(m). Then D_n=S(n+2h_n)−2S(n+h_n)+S(n). Each of the three endpoint maps is strictly increasing and moves by 1 to 3 each step; all increments for a given map use disjoint index intervals. Hence

    Σ_{n,n+1 in block}|D_{n+1}−D_n|² ≪ XL,
    Σ_{n in block}|D_n|² ≪ H² XL

by Cauchy and overlap ≤O(H) in the second line. Including the change of 1/n gives Σ|x_{n+1}−x_n|² ≪ 1/(HL). Discrete Poincaré on each cell of length r, obtained by telescoping and Cauchy, bounds its squared residual by r² times its interior squared differences. Summing gives O(C²/L) per block; there are O(1+δL) blocks. This proves (1).

**Frequency version with no endpoint jump.** On each exact block of length N use the orthonormal cosine basis proportional to cos(π k(j+1/2)/N), j=0,…,N−1, k=0,…,N−1. These diagonalize the path difference form with eigenvalues 4 sin²(πk/(2N)), by the elementary cosine addition formulas with reflected endpoints. Consequently the whole subspace k/N≥1/(C√H) captures at most O(C²(δ+1/L)) of the squared norm. This statement covers all mixtures in that subspace without a coefficient loss. In particular any successful dual detector must retain long-scale variation. The proof does not show that such a detector exists and does not discard cell means. In contrast to a fixed-shift diagonal estimate, it also excludes tests chosen on a growing physical length reaching √H.

The same exclusion holds for θ₀, or for any other weight satisfying the dyadic XL envelope, in particular the corrected B in AH_RoughGap §2. It cannot distinguish these weights at the excluded resolutions. Reference for the large sieve input: Stage100 §3, Google DeepMind formal-papers, PaperLib/NumberTheory/Analytic/LargeSieve/MontgomeryVaughan.lean. No new explicit formula is used here. Paper proof only.

