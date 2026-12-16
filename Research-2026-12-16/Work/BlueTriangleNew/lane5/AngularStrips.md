# A signed bound for many angular strips inside the actual same-sign zero sum

**Status.** Analytic proof under RH, not a new Lean verification. This uses the actual additive expansion of lane2/AdditiveSaddle.md, not a coprime denominator square or a model of the zeros. The finite arithmetic inequality used below is the precise shifted-prime interval inequality of lane3/BlueBrunTwo.lean. The complement of the strips is **not** estimated here.

## 1. Statement

Let λ=1+log N, T=exp((log N)^(2/3)), and let V be dyadic with T≤V≤N/λ². Write ψ for the fixed smooth dyadic cutoff supported inside (1/2,2), and γ,γ′ for the positive numbers such that 1/2−iγ,1/2−iγ′ are nontrivial zeta zeros, counted with multiplicity. Set
  s=γ+γ′,   Φ=s log(s/N)−γ log γ−γ′ log γ′.
For a fixed smooth φ supported on [−1,1] put
  B(V;c,D)=∑_{γ,γ′≥V/λ²} ψ(s/(2πV)) s^(−3/2) exp(iΦ)
                     φ((γ−γ′−cs)/D).
This is the actual B_V of AdditiveSaddle with a further smooth restriction; both orientations are retained, with their phases. For |c|≤1/2 and √V≤D≤V/10 we prove
  |B(V;c,D)| ≪ N D / V² + log³(2V)/√V.                                 (1)

Consequently at every V choose any finite family (c_j,D_j) in that range such that
  ∑_j D_j ≤ V² λ/N.
The centers, widths and numbers of intervals can change independently with the shell. We have
  ∑_V ∑_j |B(V;c_j,D_j)| ≪ λ².                                           (2)
Indeed the first term costs at most λ per shell. The number of intervals is at most V^(3/2) λ/N, so the second term summed over **all** shells costs at most
  (λ/N) ∑_V V log³(2V) ≪ λ²
by geometric summation. The same proof permits any family of profiles with uniformly bounded smooth seminorms and the same support.

Take for example c=0, φ even and equal to 1 on [−1/2,1/2], D=V²λ/N on each shell where V≥(N/λ)^(2/3). This removes a full smooth neighborhood of the diagonal |γ−γ′|≤D/2, not only equal ordinates. At V=N^a, 2/3<a<1, D/√V=N^(3a/2−1)λ grows by a power. Direct absolute counting of the zero pairs would give O(D log²(2V)/√V), far above (1) in this range. More generally (2) allows the same total width spread around many different interior ratios γ/s=(1+c_j)/2. The statement is linear in the masks: replace the original kernel by its product with 1−∑_j φ_j at each V. Disjoint supports and 0≤φ_j≤1 may be imposed to avoid overlap. We do not replace smooth tapers by sharp interval indicators without proof.

By AdditiveSaddle (3), the change costs O(N λ²) in the original centered triangle, including its conjugate half. The proof works for the full complex signed sum before taking the rotated real part.

## 2. A tilted version of the two saddles

Use e(x)=exp(2πix), and
  E(t)=∑_{n≥1} f(n)e(nt),     f(n)=(Λ(n)−1)η(n/N)
where η is smooth, identically one on [0,1] and zero on [2,∞). Use angular Fourier variables for φ:
  φ(x)=∫ φ̂(v) exp(ivx) dv,   φ̂(v)=(2π)^(−1)∫φ(x)exp(−ivx)dx.
Let κ be smooth, equal to one on [−1,1], supported on [−2,2]. Write
  A=1−c,   B=−1−c,   u=v/D,   p=exp(Au),   q=exp(Bu).
For |v|≤2√D, p,q=1+O(D^(−1/2)), uniformly in c. Consider
  I(v)= (i/(2π)) √(p q) ∫ ψ(y/V)e(−y) E(py/N) E(qy/N) dy/y
on y>0. We claim
  ∫ φ̂(v) κ(v/√D) I(v) dv
      = N√(2π) exp(3πi/4) B(V;c,D) + O(N log³(2V)/√V).                 (3)

It is essential **not** to pay the O(N log²(2V)/λ) cost of a small-side deletion separately in each strip. We keep all ordinates in this calculation until the ratio weight is recovered.

Here are the details. For y/V in the indicated compact support and either factor p, the first-saddle estimate of AdditiveSaddle §2 gives
  E(py/N) = −√(N/(py)) exp(iπ/4)
    ∑_{1≤γ≤100V} η(γ/(2πpy)) exp(iγ−iγ log(Nγ/(2πpy)))
    + O(√(N/V) log²(2V)).
The estimate is uniform in this tilt: py lies between V/3 and 3V, and on n≤2N the additive phase in the scaled logarithmic variable has derivative of absolute value at most 12πV. Hence the nonstationary tail above 100V remains separated; the first stationary phase on the negative ray has parameter γ and amplitude η(γz/(2πpy))z^(−1/2) with the same uniform derivative bounds. Bounded ordinates below 1 are included in the error. The L²(dy/y) norms of the two exact factors are O(√N log(2V)) by MicrolocalRH (3) at 3V, since 3V≤N/4 for large N; this estimate is not the desired triangle bound. Cauchy thus pays O(N log³(2V)/√V) for substituting both first saddles.

The multiplier √(pq) removes the two tilted amplitude factors. The phase acquires the exact additional factor exp(iv(Aγ+Bγ′)/D). The remaining y integral has phase s log y−2πy, as in AdditiveSaddle, but with amplitudes η(γ/(2πpy))η(γ′/(2πqy)). Their scaled derivatives are still bounded uniformly for 1≤γ,γ′≤100V. The second saddle at s/(2π) therefore gives the usual main factor N√(2π)exp(3πi/4) times
  ψ(s/(2πV))s^(−3/2) exp(iΦ) exp(iv(Aγ+Bγ′)/D)
       η(γ/(p s)) η(γ′/(q s)).
The per-pair remainder is O(N V^(−5/2)); outside a compact neighborhood of s/V∈[π,4π], two integrations by parts instead give O(N V^(−3)). There are O(V² log²(2V)) ordered pairs. No discontinuous frequency boundary has been inserted at the saddle.

For every p in this range and 0≤γ/s≤1, the last η differs from 1 by O_j(D^(−j/2)) for each fixed j: it is either exactly 1 or its argument is at most 1+O(D^(−1/2)), and η is flat at 1. The absolute mass of the leading terms before the factor N is O(√V log²(2V)), so taking j=8 suffices to replace both η factors by 1. Integrate in v. The tail lost by κ in recovering φ is O_j(D^(−j/2)) by Schwartz decay, again harmless with j=8. On the support of the recovered φ,
  |γ−γ′|≤s/2+D,      s≥πV,
whence both γ and γ′ exceed V/λ² for large N. Also s≤4πV<100V. Thus the exact retained domain is recovered, and all discarded terms are inside the error in (3).

## 3. Two-dimensional localization with no linearization loss

Write H₀=N/V (not the upper Haar scale) and W=N D/V. On expanding the two E factors in the left side of (3), the integral weight for n,m≤2N is bounded, for each fixed j, by
  C_j (1+|n+m−N|/H₀+|A n+B m|/W)^(−j).                                (4)
In fact put t=y/V and w=t v. The linear part of the additive phase in cycles is exactly
  t (n+m−N)/H₀ + w (A n+B m)/W.
The residual phase is
  (Vt/N)[n(exp(Aw/(tD))−1−Aw/(tD))
           +m(exp(Bw/(tD))−1−Bw/(tD))].
Here t belongs to a fixed compact subset of (1/2,2), and |w/t|≤2√D. Every fixed mixed derivative in t,w of this residual is O_j((1+|w|)²) since V/D²≤1: this follows also by writing exp(z)−1−z=z²∫₀¹(1−r)exp(rz)dr. The remaining amplitude contains φ̂(w/t)κ(w/(t√D)), √(pq), ψ(t), and the bounded Jacobian t^(−2). Together with the exponential of the residual its fixed derivatives have uniformly bounded L¹(dt dw) norms by Schwartz decay. Integrating by parts in either linear frequency proves (4); no assertion that the quadratic phase is pointwise negligible was used.

For |n+m−N|≤R H₀ and |A n+B m|≤R W one has
  |n−(1+c)N/2|≪ R W,   |m−(1−c)N/2|≪ R W,
because A−B=2 and W≥H₀. This is a genuine complementary physical window, not a pointwise Landau formula at its center.

## 4. Local arithmetic bound using the actual interval sieve

Put F(n)=|Λ(n)−1| on 1≤n≤2N and zero elsewhere. We use the exact statement of KcDev.IntervalSieve.shifted_prime_pairs_2d in lane3/BlueBrunTwo.lean, imported through BlueBrun from BluePair (see source note below). For an integer interval of length X sufficiently large and positive **even** shift d, it bounds the number of pairs n,n+d of primes by
  4114 X·singular(d)/log² X,
uniformly in the initial point and d. Here singular(d)=∏_{p|d,p>2}(p−1)/(p−2). For odd d there are at most two pairs. Moreover
  ∑_{d≤Q} singular(d) ≪ Q
by expanding the product as ∑_{r|d, r odd squarefree}∏_{p|r}1/(p−2), counting multiples and using ∏_{p>2}(1+1/(p(p−2)))<∞.

For an integer interval I of length X≥W and any integer block size Q with λ²≤Q≤X, partition the positive integers globally into disjoint consecutive blocks of length Q. The squared masses satisfy
  ∑_{blocks I_b} (∑_{n∈I_b∩I} F(n))² ≪ X Q.                            (5)
One can pad to a positive starting point and use an integer interval of comparable length at 1 or 2N. We have W≥N/√V≥√N λ, so log X≫log N. The diagonal is O(X log²(2N))=O(X Q). For the off-diagonal restrict first to the prime log weight. Sum over 1≤d<Q and apply the indicated theorem (and the odd-d observation) on I, multiplying by at most log²(2N) per pair; this costs O(XQ). Instead of bounding the unit terms by an unnecessary log, use F≤Λ+1 and the squared-mass triangle inequality: the constant sequence alone costs at most QX. Pairs in the Λ square with at least one higher prime power cost for each positive d at most
  2 log(2N) ∑_{p^a≤2N,a≥2} log p ≪ √N log(2N) ≪ X.
Indeed the squares cost O(√N) by Chebyshev and the higher exponents O(N^(1/3)log N). Thus (5) includes all powers and holds also for padded intervals. A possible rounding issue at the lower bound for Q is avoided by taking Q=ceil(R H₀), H₀≥λ².

Apply (5) to two intervals of length X=ceil(10 R W) covering the two windows in §3, for R≥1. For fixed block index b, the condition |n+m−N|≤R H₀ allows only O(1) blocks for m when n varies in I_b, and conversely, by the choice of Q. The inequality 2xy≤x²+y² for their nonnegative block masses gives
  ∑_{|n+m−N|≤R H₀, |A n+B m|≤R W} F(n) F(m) ≪ R² W H₀.
This argument does not apply the full-length Goldbach pair bound to a short interval, nor does it assume primes in arbitrary short intervals have the right density. Summing over R=1,2,4,... with weight O(R^(−6)) from (4) handles both tails, giving O(W H₀) for the left side of (3). Dividing by N proves (1) since W H₀/N=N D/V².

## 5. Provenance and limits

The signed reduction uses AdditiveSaddle.md and MicrolocalRH.md in lane2. The local sieve used exactly as stated in §4 is in lane3/BlueBrunTwo.lean (one-dimensional import BlueBrun.lean, two-dimensional interval result adapted from CGandGameEngineLearner/goldbach-proofs, KcDeviationComparisonEquivalence/IntervalSieve.lean, commit cbc50640996a5a6369f6559695539366ca8a0263), itself importing BluePair.lean from CentralSieveUpper.lean, which credits OpenAI openai/math revision 3344da59991ed94f9ba711217b29c1d760badfa6. The analytic transfer here is not itself formalized. In particular (2) is not a bound for the full collection of angular strips of total width comparable to V on every shell.
