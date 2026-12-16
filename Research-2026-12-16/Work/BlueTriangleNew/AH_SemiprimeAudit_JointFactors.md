# A joint moving-factor law: all fixed orders on separated prime bands

Use AH_SemiprimeAudit_MovingPrime and the same smooth microbox under ordinary RH and strong AH. The conclusion concerns a signed linear functional of the true arithmetic labels, not a random factorization model. Let I(a)=∫G(u)f(1−u+a)du. Take finitely many fixed smooth tests B_i on pairwise disjoint compact subintervals of (0,∞), indexed by two disjoint lists P,Q. Require
       Σ_{i∈P} sup supp B_i < x−η.                                 (1)
Either list may be empty. For sufficiently small fixed δ>0, as T→∞,

  E_w [χ conjugate(Φ_T) Y[ ∏_{i∈P} Σ_{ℓ|D prime} u_ℓ B_i(u_ℓ)
                          ·∏_{j∈Q} Σ_{ℓ|N prime} u_ℓ B_j(u_ℓ) ]]
     → ∫ I(Σ_{j∈Q} a_j) ∏_i B_i(a_i) da_i.                           (2)

In particular every separated collection of D coordinates has constant density one in the stated simplex, independent of the N coordinates there. The N coordinates need not be independent. No assertion is made for coincident prime bands or for the full D simplex beyond (1).

## 1. Expansion in distinct local operators

Use MovingPrime's K with its κ sufficiently small to have Σ_{i∈P}sup supp B_i < x−η−κ. The marked statistic is bounded uniformly in T on the original labels, since each selected prime has u_ℓ bounded below. Thus the filtered pairing can be returned to its unfiltered form by exactly MovingPrime §2 before any expansion. Insert one further fixed smooth multiplier on the sum of Q log coordinates, one through 13η/4 and zero from 4η on: selected Q primes are distinct and their product divides N. On the right side it has no effect either, since I(a)=0 for a≥3η.

At each selected ℓ write z=ℓ^(−1/2−it), a=u_ℓ. A pair (b,h) denotes translation of the taper to f_b and translation of the rational frequency test to K(·+h). The translations add. At different primes the local equations of MovingPrime §1 commute exactly: extracting a prime or dividing by it leaves all other divisibility conditions unchanged. To second order their terms are

   D selection:   −z (a,a),    +ℓ^−1 (a,0),    −z² (2a,2a),
   N selection:   conj(z) (0,−a),    +ℓ^−1 (a,0).

As in MovingPrime, the errors consist of finitely many terms with coefficients O(ℓ^−3/2) multiplying translated rational sums possibly retaining divisibility conditions at that same ℓ. This follows by iterating the two exact local equations only through degree two, keeping the third substitutions unexpanded; the coefficients ℓ/(ℓ−1) may be replaced by 1 to this accuracy. All resulting shifts (b,h) have b≥0 and b≥h, so the same actual lengths D≤T^(x+2η), N≤T^(3η+κ) give bounded L² on proportional blocks also for every fixed number of parameter derivatives. Any remaining divisibility conditions are fixed before differentiating the other parameters.

## 2. Summability through all moving coordinates

Here are details to avoid multiplying several partial L² estimates as if the prime sums were independent. For a smooth compactly supported function H(a,t) of the finitely many log coordinates with all fixed parameter derivatives bounded in height L², its Fourier transform in a has L² norm ≪_j (1+|ξ|)^−j for every fixed j by integration by parts. Use smooth parameter cutoffs equal to one on the B_i supports, slightly enlarged so all strict margins still hold. For the sum-of-Q multiplier retain support below 4η. The rational H of §1 has the required estimates. Derivatives of the shifted tests introduce only bounded fixed test derivatives, not extra factors of L. For terms with remainders first fix the primes bearing those remainders; their arithmetic restrictions remain fixed and need no Fourier expansion in their own labels.

For each first-order z or conjugate(z) coordinate the remaining separated factor is
    Σ_ℓ u_ℓ B_i(u_ℓ) exp(iξ_i u_ℓ) ℓ^(−1/2±it).
It is bounded uniformly for |ξ_i|≤T^.1 on the proportional block by the smooth explicit formula and high zero separation: the modulation merely shifts the height by ±ξ_i/L. Every such band is bounded strictly below 1 by (1) or the Q cutoff (one can first smoothly trim each Q band below 4η). For larger frequencies polynomial trivial bounds are paid by taking j sufficiently large. The ℓ^−1 factors cost bounded absolute sums by Mertens. Every z² factor has bounded absolute mass and power-small L² by the short ordinary mean at twice the height; only one such factor needs L², paired with H by Cauchy. Hence all terms involving z² or a remainder disappear in first moment, using ∑_{u_ℓ≥c}ℓ^−3/2=o(1) for c>0. This also handles products with any number of other first-order prime factors.

For the remaining terms apply the translated reflection of MovingPrime §2. The shift h is a sum of some P coordinates minus some Q coordinates. Thus −4η<h<x−η−κ and the translated support of K is strictly inside (1,2) by 10η<1−x. The reflected n has u_n≤1−x+η+κ+h<1 and is bounded away from zero in log scale. The reflection errors after parameter Fourier transformation tend to zero in height L² for each fixed ξ by dominated convergence in the parameters: pointwise convergence holds for each fixed shifted template and the norms are uniformly bounded. Their Fourier tails obey the bounds just used by applying the same rational and reflected norm estimates to the differentiated templates. Thus the simultaneous separated prime factors preserve the first-moment replacement. No approximation rate in the half-grid is used.

## 3. The only matching monomials

Fix S⊂P and R⊂Q specifying which first-order terms were chosen. Write a_A=Σ_{i∈A}a_i, ℓ_A=∏_{i∈A}ℓ_i for any list A. The accumulated translations are
    b=a_P+a_{Q∖R},      h=a_S−a_R.
The height equality is n ℓ_R = p ℓ_S. Both sides have log scale at most 1−x+η+κ+a_P<1, so unequal terms vanish by the smooth height decay after all polynomial label counts. The selected ℓ_i are distinct, and each ℓ_j for j∈Q has a_j<4η<1−x. Thus no such ℓ_j equals p and R must be empty. Then n=p ℓ_S, and K(2−u_n+h)=1.

One must also account for possible p=ℓ_i for i∈P. For i∈S, exact matching gives weight containing p^−2 after the paired denominators. For i∈P∖S, the extra ℓ_i^−1 correction likewise gives p^−2. The reflected divisor sum at these labels is bounded by a fixed constant depending only on the number of coordinates and f, since the number of distinct primes is bounded. The harmonic masses of all other coordinates are bounded, hence all such repetitions vanish.

For distinct primes the divisor sum of the reflected n has no term from a divisor avoiding p: its f argument is at least 1 because b=a_P+a_Q≥a_S. The terms containing p give
   b̃_{f_b}(pℓ_S)=−Σ_{J⊂S} (−1)^|J| f(1−u_p+a_P+a_Q−a_J)
where ⊂ allows equality. The extra signs are minus from the reflection and (−1)^|S| from the first-order D choices. Summing first over S⊃J kills every J except J=P, by the ordinary binomial identity. The surviving sign is positive and the value is f(1−u_p+a_Q). All prime weights now have the form u_ℓ/ℓ times the fixed tests. Harmonic prime summation gives exactly (2).

