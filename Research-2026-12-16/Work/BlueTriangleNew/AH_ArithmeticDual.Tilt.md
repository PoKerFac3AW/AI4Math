# Arithmetic dual XIII — separation of two ζ² tilts on the original, unreflected product

Paper proof. The separation test (§1) is unconditional. The tilted ratio estimate and application assume high zeros on the critical line with successive gaps ≫1/log t, allowing finitely many exceptions as in AH_RoughGap_Ratio. No mirror equality or assertion about zero phases is used.

Use the exact averaged bΛ × bΛ representation in AH_ArithmeticDual.EulerAppendix §C. In both expansions select a=a'=1; thus m=x,n=cy and m'=x',n'=c'y'. Restrict p and r to any one dyadic interval each in their respective colour ranges (.10,.15), (.35,.40) on the log_T axis. Keep both Dδ, the given normalization, all arithmetic signs and the full W integral. One may also include any fixed smooth compact mask in the original log_T coordinates. Put no condition on the folded labels M,N or their difference; there is no requirement to isolate the physical diagonal. Denote the resulting scalar by Jδ(T). Then, uniformly in the two intervals,
    limsup_{T→∞} |Jδ(T)| ≪ [log(3+1/δ)]^(−1/16).                      (A)
Unlike an estimate on one frequency window this includes all frequency pairs simultaneously. It is not a sum over the full colour bands: the proof uses both dyadic prime masses. The cost of extension is specified in §4.

## 1. A test distinguishing the two measures

Write L=log T. Work on height scale T^.8≲Y≲T^1.01. On a positive dyadic interval with smooth nonnegative compact weight φ(t/Y), denote Z_α(t)=ζ(1/2+i(t+α/L)), and use
    dν_α = φ(t/Y) |Z_α(t)|² dt/(YL).
We may take φ majorizing an interval and supported at height ≍Y, by a finite partition into fixed-ratio subintervals. The masses are ≍1. Throughout, |α|,|β|≤3T^.1. Set D=2+|α−β|. For fixed α,β the following bound is uniform as T tends to infinity:
    ∫ φ(t/Y) |Z_α(t) Z_β(t)| dt/(YL) ≪ (log D)^(−1/2) + o(1).       (B)
Here and in taking limits with fixed shifts the implied constants are independent of the shifts. The left side is always O(1), including shifts growing with T. Negative heights follow by conjugation.

We use [Bettin–Chandee–Radziwiłł, Theorem 1](https://arxiv.org/abs/1411.7764), abbreviated BCR. For a polynomial Σ a_n n^(−1/2−it) of length ≤Y^.505, the mean square in dν_α has kernel
    (d/e)^(iα/L) / [d,e] · (C_α − cφ log(de/(d,e)²)/L)
on a_d conjugate(a_e), with total error ≪ Y^−.01 max|a_n|². Here C_α=∫φ(t/Y)(log((t+α/L)/(2π))+2γ)dt/(YL), cφ=∫φ, and brackets denote lcm. Indeed translate height and apply BCR to coefficients twisted by n^(iα/L), divided by their maximum. Its error after division by Y has exponent −.85+1.65·.505<−.016 before ε. Translated test weights have uniformly bounded fixed derivatives; one can instead use a fixed majorant after translation in upper bounds. The kernel also applies by polarization. In particular ν_α has mass C_α+O(Y^−.01).

Take the same statistic for both measures:
    P(t)=Σ_{p≤T^.01} w_p p^(−1/2−it),     w_p=e^(−iαu_p)−e^(−iβu_p),   u_p=log p/L.
Put m_γ=Σ w_p e^(iγu_p)/p for γ=α,β, and V=Σ |w_p|²/p. Then m_α−m_β=V. With fixed shifts, partial summation by the prime number theorem gives
    V→2∫₀^.01 (1−cos((α−β)u))du/u=2 log D+O(1).
Also Σ|w_p|/p≪1+log D, Σ |w_p|u_p/p≪1 by the elementary prime harmonic bounds. The kernel above gives
    ∫ |P−m_γ|² dν_γ ≪ 1+log D,    γ=α,β.
Indeed the constant C_γ term cancels off the diagonal against the centering, leaving C_γ Σ |w_p|²(1/p−1/p²); the logarithmic term on distinct primes is bounded by a constant times (Σ|w_p|/p)(Σ|w_p|u_p/p), and the terms involving m_γ obey the same bound. For D large the two balls of radius V/3 about the centers are disjoint. Chebyshev makes the complement of each own ball have mass O(1/log D). Split the affinity integral over the first ball and its complement, using Cauchy on each. This proves (B); bounded D needs just Cauchy. No singularity at a zero requires division by ζ.

## 2. Ratio moments remain bounded in either tilted measure

For real shifts β₁,β₂ of size ≤3T^.1 and any fixed p₀≥1,
    ‖ζ(σ+i(t+β₂/L))/ζ(σ+i(t+β₁/L))‖_{L^{p₀}(ν_α)}
       ≪ (2+|β₁−β₂|)^C,              σ=1/2+1/L.                    (C)
The shift α need not be close to either β_j.

Here are details for the change of measure in Ratio §1. Let D'=2+|β₁−β₂|, H=1+log D'. The explicit formula (S) of that note gives the pointwise upper bound for the logarithm of the absolute ratio
    |P_U|+C/U+C H,
where P_U=Σ_{p≤T^{2U}} b_p p^(−1/2−it), |b_p|≤min(2,D' u_p), 1/L≤U≤.01. In particular by using (S) individually at U=log L/(4L), and bounding the length L^(1/2) sum absolutely, the logarithm is ≤C₁ L/log L even for large D'. We have Σ|b_p|/p≪H and Σ|b_p|²/p≪H.

For λ≥C₂ H up to C₁ L/log L take U=B/λ, k=⌊1/(16U)⌋, with B a sufficiently large fixed constant and C₂≫B so U≤.01 and the tail above λ requires |P_U|>λ/2. The polynomial P_U^k has length ≤T^.125 and maximum coefficient ≤2^k k! ≤T^.001 by taking B sufficiently large in terms of C₁. Apply BCR. In the absolute lcm kernel write the gcd of two ordered products of k primes as bounded by the sum over partial matchings between the two lists, each match requiring equal primes and contributing that prime. Indeed a matching realizing the whole gcd exists even with repetitions. Thus
    ∫|P_U|^{2k}dν_α ≤ C Σ_{j=0}^k binom(k,j)² j! (C H)^j (C H)^{2k−2j} + o(1)
                    ≤ (C₃(kH+H²))^k + o(1).
The BCR error here is O(Y^−.01 T^.002), uniformly. The second inequality follows from binom(k,j) j!≤k^j. Markov at λ/2 divides *both* terms by (λ/2)^{2k}. Since k≍λ/B, taking the threshold constant C₂ sufficiently large in terms of p₀,B makes the probability ≪exp(−(p₀+1)λ). Integration gives (C). This argument does not infer a tilted bound from an unweighted moment by paying an extra log.

For the two bounded-coefficient prime polynomials P₁,P₂ on the short and long dyadic bands, respectively, with arbitrary coefficient phases, the same kernel gives
    ‖P₁‖_{L⁴(ν_α)}≪L^−1/2,       ‖P₂‖_{L²(ν_α)}≪L^−1/2.             (D)
Apply the partial matching bound with k=2 or 1 and H replaced in both prime sums by O(1/L). Their powers have length ≤T^.30 and ≤T^.40, both below Y^.505 for large T.

## 3. Inserting the actual smooth product

Use F as the Fourier transform of W in AH_NewObservable. At the positive heights the leading integrand before Mellin inversion is the product of a sum in p,x,c,y (factor (pxcy)^(−1/2−it) μ(c)) and a conjugate sum in r,x',c',y'. The remaining logarithms have become u_p u_r u_y u_y'. The common smooth factors include the lower taper on x, the averaged cutoff on cy, and the corresponding other-side factors, so no hard edge has been dropped. All variables may have fixed compact log_T cutoffs equal to one where needed since both products are ≤T^(2+.01). The region |t|≤T^.8 costs o(1): elementary absolute summation of the two normalized products costs ≪T^(2+.01+ε), and the integrated W mass is O(T^−2.6). The tail above T^1.01 is negligible by Schwartz decay.

Fourier-invert the two factors Dδ separately, obtaining real modulations v,v' with densities δ D̂(δv), δ D̂(δv') in the convention with phases exp(−ivu), suppressing harmless normalization constants. Each modulation acts as the same shift on all four variables on its side; the conjugate side uses opposite Fourier signs. Separate all remaining smooth templates in the log_T variables. For x use the Mellin line Re s=1/2 and for c,y use Re s=1/2+1/L. As in Ratio §2, start in absolute convergence, truncate the imaginary log_T modulations at T^.1 (one can reduce each to T^.1/10), then move to these lines. The pole of ζ and any exceptional denominator zeros are absent at those heights. Polynomial bounds on the connecting edges follow for 1/ζ from Ratio and for ζ from the ordinary polynomial bound there or its critical-strip continuation. The initial cutoff tails cost arbitrary inverse powers at fixed δ by smoothness, as do the connecting edges. Equivalently use compact log_T test transforms with real parts −L/2−1 initially, then 0 and −1 respectively. The residual transforms on the final lines have rapid decay in all independent modulation variables ξ, uniformly in δ because Dδ was separated first. The prime factors remain finite sums.

Consequently each integrand is a product of
    Z_α,  conjugate(Z_β),   P₁, conjugate(P₂),  R₁, conjugate(R₂),
up to smooth scalar coefficients, where α=v+ξ_x, β=v'+ξ_x', and R₁ is the ratio in (C) with shifts v+ξ_y,v+ξ_c; R₂ similarly uses v'. In particular (C) loses only a polynomial in ξ. This use of the original signs is essential.

Set ν=ν_α+ν_β and h=|Z_α Z_β|/(|Z_α|²+|Z_β|²), setting h=0 at common zeros. Then 0≤h≤1/2 and ∫h dν is (B). Apply Hölder in ν with exponents 4,2,16,16,8 for P₁,P₂,R₁,R₂,h respectively. By (C),(D) the integral with original normalized dt/Y costs
    ≪ L · L^−1 (2+|ξ|)^C (∫h dν)^(1/8).
The factor L restores the tilt normalization. Thus at fixed v,v',ξ the limsup is ≪(2+|ξ|)^C [log(2+|α−β|)]^(−1/16). At all permitted shifts the uniform bound without the logarithmic gain holds. Dyadic height pieces have summable prefactors from W. One can first restrict |t|/T to a fixed compact subinterval of (0,∞), use the bound on its finitely many dyadic pieces, then let the tails vanish by the uniform estimate.

## 4. The two shifts and scope

Integrate the last bound against rapid ξ decay and the absolute Fourier densities, using dominated limsup at fixed δ. In variables s=δv,s'=δv', the set |s−s'|≤2√δ costs O(√δ) by the bounded integrable densities. The tail |ξ|>δ^−1/2/4 is negligible to arbitrary powers. Elsewhere |α−β|≫δ^−1/2. This proves (A).

More generally for arbitrary subsets of the colour primes, harmonic masses m_i=Σ_{p in i}1/p, the same partial matching calculation gives a cost L√(m₁m₂) in place of the unit prefactor in §3, up to power-small BCR errors. For two full fixed positive-width log_T bands this costs L and cannot be inserted into the desired iterated limit. The statement also does not sum over the discarded a,a' labels. In particular this is a separation estimate for a specified component of the arithmetic expansion, not a proof against AH or a value for an individual primitive conductor.
