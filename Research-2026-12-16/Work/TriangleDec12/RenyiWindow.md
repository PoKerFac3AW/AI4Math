# Prime window large sieve, 2026-12-12

Rebuild in this directory with `./check-renyi.ps1` and the module name, in order TriangleCRT (requires existing TriangleSwap), RenyiLib, TriangleRenyi, TriangleTail, TriangleBlock. RenyiLib is generated from the additive part of the local kc-cor127 snapshot of lixiang90/AnalyticNumberTheory-Lean, SieveMethods/LargeSieve.lean, replacing imports by Mathlib. The checked export is TrianglePrimitive.tail_window, using only propext, Classical.choice and Quot.sound.

For I=(M,M+B], M+B+H+Q<N, H≤P+1, 1≤Q≤2P, P≤Q, let R(x)=primeMass(P,x)−primeMass(Q,x). For arbitrary real A,w:

|Σ_{n∈I} A(n) Σ_{1≤j≤H} w(j−1)(R(N−n+j)−R(N−n−j))|²
 ≤ 8 log(4) log(Q) ||w||₂² (B−1+Q²) ||A||₂².

Proof: the cutoff makes divisibility proper. Within each sign the shifted residues are distinct, so Cauchy uses each residue's variance at most once per sign. The common mean cancels exactly. Cauchy with weights p and 1/p then uses Rényi variance and Chebyshev theta. This is a direct bound on the proper prime layer before any cofactor mask. For Q² around B and unit weights this removes a factor of order H in the previous CRT squared off-diagonal estimate (when total prime log mass is of order Q); the gain is not uniform for arbitrary weights.

For ||A||₂² ≤ B log N, ||w||₂² ≤ H and Q²≤B the result is O(B sqrt(H) log N), hence within N log N when B²H≤N². This condition on A is an input to this comparison, not a proved bound on every cofactor slice. In particular the full B≈N range still loses sqrt(H), with an extra Q/sqrt(B) for large Q. The obstruction is visible already in Cauchy against arbitrary A: choosing A equal to the window response attains equality. Further work should use the structure of A before taking absolute values. No result here covers the whole triangle.

## Two actual prime strips (2026-12-12)

Compile `./check-renyi.ps1 TriangleTwoSides` then `./check-renyi.ps1 TriangleLocal`. Both modules passed, including `TrianglePrimitive.local_budget` with only propext, Classical.choice and Quot.sound.

Write S(D,E;n)=primeMass D n − primeMass E n, with D≤E≤2D and E≥1, and likewise P≤Q≤2P with Q≥1. For M+B<(D+1)^3 each n in (M,M+B] has at most two first-side labels. Count multiples of p by the smaller of (M+B)/p and B/p+1. Therefore the actual first-side square mass is ≤4 log(4) log(E) (B+min(M,E)). This replaces the arbitrary-A assumption in the comparison above. The subtraction of singleton terms on this side is exact, even at n≤E.

With B≥1, M+B+H+Q<N, H≤P+1, the signed pairing of S(D,E;n) with the window of S(P,Q;N−n) has square at most

32 log²(4) log E log Q (B+min(M,E)) (B−1+Q²) Σ w_i².

If E≤N, Σ w_i²≤H and (B+min(M,E))(B+Q²)H≤N², local_budget gives 6 log(4) N log N. At M=0 this recovers paired_budget. As an example of exponent scope take M near N/2, B≈N^0.7, D≈N^0.6, Q≈N^0.55, H≈N^0.1. The size exponent is 1.9, even though DQ≫N. This is one box, not a bound summed over all intervals. For B proportional to N the condition fails at growing H; summing a short partition by absolute values alone loses the gain. A global argument must keep signs across intervals or use cancellation in the first-side distribution inside residue classes.

## Long intervals: reciprocal shifts (TriangleWave.lean)

Rebuild after TriangleLocal using `./check-renyi.ps1 TriangleWave`. Write F(t)=localPair(D,E,P,Q,N+t,M+t,B,H,v), interpreting negative shifts by subtraction. Assume H>0, B>0, H+E≤M, M+B+H+Q<N, 1≤E,1≤Q, D≤E≤2D, P≤Q≤2P, H≤min(D,P)+1, max(E²,Q²)≤N and Σv²≤H.

long_rms proves Σ_{j=1}^H |F(j)−F(−j)|²/H ≤ (16 log(4) N log N)². No short interval restriction. Transport shifts both endpoints and the target together, so the second factor is unchanged. Apply tail_window against its own response, reflect one interval, and use Cauchy on the two responses. Duality gives RMS, ruling out a loss hidden by cancellation between signs of different j. The observable still annihilates every even component of F, in particular constants. It cannot recover F(0) alone. Next candidate: use centered box averages via the same residue variance and estimate the mean contribution by telescoping; recovering an unsmoothed value requires an additional high frequency bound. The case max(E²,Q²)>N also remains.

## Unsubtracted one-sided mean and exact center correction

Compile TriangleBox then TriangleMean via check-renyi.ps1. The exported raw_mean and center_bound use only propext, Classical.choice and Quot.sound. Keep the preceding long_rms parameter hypotheses, relaxing H+E≤M to E≤M. For F(i)=localPair(D,E,P,Q,N+i,M+i,B,H,v),

|Σ_{0≤i<H}F(i)/H| ≤ 10 log(4) N log N.

The first side subtracts the block density Σ Λ(p)/p before the variance bound. The second side remains an odd ripple, so its total on an interval costs at most H Q log 4 by the unit discrepancy of two translated multiple counts. The first density is ≤2 log 4; H Q≤N when P<Q, and when P=Q the second strip vanishes. This pays for restoring the full mean. The target and left interval move together; the result is not a fixed-endpoint average.

The exact missing term at F(0) is Σ_{0≤j<H}(H−1−j)(F(j)−F(j+1))/H. This identity has no saving by itself. A possible next step is to transfer adjacent differences onto the smooth second weight with explicit endpoint terms and run multiscale box bounds. No pointwise estimate for that correction has been proved here.

## Pointwise recovery for smooth odd windows (2026-12-12)

Compile TriangleWeighted, TriangleSmooth, TriangleCaps, TriangleCenter, TrianglePoint in this order with check-renyi.ps1 after TriangleMean. `TrianglePrimitive.smooth_local` was checked with propext, Classical.choice, Quot.sound only.

Let B,H>0, E≤M, M+B+1+H+Q<N, 1≤E,1≤Q, D≤E≤2D, P≤Q≤2P, H≤min(D,P)+1, E²,Q²≤N−H. Suppose v(0)=v(H)=0, |v(i)|≤1 for 0≤i≤H, C≥0 and H Σ_{0≤i<H}|v(i+1)−v(i)|²≤C². Then for the actual proper-prime strips, at the specified center N,

|localPair D E P Q N M B H (fun i => v(i+1))| ≤ (7+2C)·4 log(4)·N log N.

No shift averaging on the left. No cubic condition or short B bound. Example: sampling a fixed Lipschitz profile on [0,1] with zero endpoints and sup norm ≤1 meets the energy condition with C its Lipschitz constant. This example is a paper observation.

The proof uses the identity f(n)=boxSum(f,H,n)/H+R(n)−R(n+1) with R a descending ramp applied to the centered first strip. Summation by parts puts one difference on the second window. The first ramp has squared norm ≤H, the differenced window ≤C²/H. Weighted Rényi bounds cancel these factors. At each endpoint, each prime hits at most once per window, giving a product O(EQ) absorbed by N. Reflection and the elementary density correction restore both signs and both uncentered strips.

Remaining work: the bound is per pair of prime blocks; summing all blocks absolutely introduces losses. Moduli above sqrt(N−H), unrestricted kernel tails/endpoint ranges and reconstruction of the official triangle are still open. For a sharp cutoff the derivative energy can grow with H; the constant C must be tracked when choosing the actual smooth partition.

## Asymmetric prime ranges (TriangleSplit, TriangleFamily)

Build after TrianglePoint via `./check-renyi.ps1 TriangleSplit` then `./check-renyi.ps1 TriangleFamily`. Inspiration: the separate two-factor Cauchy/large-sieve accounting in https://github.com/Visio-Vanitas/buchstab-switching (local kc-cor127 snapshot, k2/BuchstabSwitchingK2/External/SmoothedBilinearDispersion.lean). That result concerns primitive characters; here the additive residue-variance argument uses RenyiLib from https://github.com/lixiang90/AnalyticNumberTheory-Lean instead.

In the hypotheses of smooth_local replace the two square-root restrictions by X≥max(B,E²), Y≥max(B,Q²), T≥N and XY≤T². split_local gives (9+4C) scaleCost(T). The logarithms are controlled separately using X,Y≤T². Both edges use EQ≤T, and HQ≤2EQ controls the mean. T=N is permitted when the product of maxima is at most N²; T=O(N) is enough for the same order of magnitude.

power_family takes N=t^10, M=t^9, B=t^8, H=t, D=t^4, E=2D, P=t^6, Q=2P, X=4t^8, Y=4t^12 and T=4N for every integer t≥4. family_region proves pq>N for all ordered labels, Q²>N and failure of the old local_budget size hypothesis. arch_family specializes to v(i)=i(t−i)/t² with C=1. These are all checked without extra axioms. This is a pointwise estimate on one pair of blocks, not a uniform bound for their union. The same mechanism requires T≥EQ and T≥Q√B, so cannot absorb EQ/N growing without bound or Q≫√N when B is proportional to N. No inference to the full triangle or official verdict.

## Reversing the two prime blocks (TriangleFlip, TriangleFlipFamily, TriangleWide)

Build after TriangleSplit with check-renyi.ps1. Reflection across each shifted diagonal exchanges the two factors. Put L=N−M−B−1. Moving each reflected interval back to the common origin L costs at most j log²(N+H) per sign at shift j, by positivity and the log divisor identity. flip_error bounds the total by 2H² log²(N+H). switched_budget applies local_budget to the reversed order, with size test (B+min(L,Q))(B+E²)H ≤ N², so Q² is absent. See theorem for all support and cubic conditions. The sieve input comes through the existing RenyiLib; reflection and endpoint estimates are local proofs.

wide_family: t≥4 integer, N=t^20, M=B=t^18, H=t^3, (D,E]=(t^8,2t^8], (P,Q]=(t^16,2t^16]. Every pair has pq>t^24=N^1.2 and BH=tN. For arbitrary real weights bounded by 1, the checked bound is (6 log 4+1) N log N including both edges. Previous split_local would require T≥EQ=4t^24. This advances the individual oriented localPair estimate. It does not show that summing all translated intervals costs the same: when B is proportional to N the size test still fails for growing H. For a symmetric global sum swapping orientations alone cannot remove that barrier.

## Merging prime blocks (TriangleMerged, TriangleAll, TriangleAllFamily)

Compile in that order after TriangleFlip with check-renyi.ps1. The additive variance input is still RenyiLib (lixiang90/AnalyticNumberTheory-Lean); no new external assumption. Apply the sieve to all smaller labels simultaneously. all_cost bounds Σ Λ(p)²/p by 2 log² E via E/p ≤ 2 floor(E/p) and Σ_{d|n} Λ(d)=log n. The reversed larger strip is bounded pointwise by log N even when Q=N. total_abs retains the absolute value inside the n sum, outside the oscillating smaller strip. total_budget requires B(B+E²)H log² N ≤ N² plus the support conditions, and adds the two moving edges.

all_family: for t≥4, N=t^20, B=t^18, H=t^3 and any t^3+t^9≤M with M+B+t^3<N, the strips (t^7,t^9] and (t^13,t^20] together cost ≤161 N log N for |w|≤1. This includes all p q>N within this rectangle (indeed every pair there has product>N). No dyadic splitting is used. The spare power t absorbs the log² loss. The estimate is uniform in M, not simultaneous over a partition in M; B≈N and growing H still violate the size bound. No official submission.

## Long B with merged labels and a clipped extension

Build after TriangleAll in order TriangleFull, TriangleFullLocal, TriangleGeometric, TriangleClipped, TriangleCrossing. The Lean exports full_center, full_local, geometric_tail, beyond_root, clipped_bound and crossing passed with propext, Classical.choice and Quot.sound only.

For the smooth odd weights w(i)=v(i+1) of smooth_local, full_local removes BOTH dyadic restrictions E≤2D and Q≤2P at the cost of one log. It bounds the whole rectangle by 4(7+2C)N log²N when E²,Q²≤N−H. It uses all_cost in the two weighted energies and the divisor-sum bound ΣΛ(p)/p≤2 log E to put the mean back. B may be a fixed fraction of N subject to support.

With E≤2D restored on the first side, crossing allows a single continuous second strip (A,Q] with A≤P≤Q≤2^k P, 2^k≤log N, E²,P²≤N−H and H≤min(D,A)+1. Its bound is [4(7+2C)+24(9+4C)log 4] N log² N. For the top strip, split_local uses X=N, Y=N·(2^j)^2, T=N·2^j for the j-th doubling. Summing costs geometrically allows a truncated final strip. Taking P=floor sqrt(N−H) yields a logarithmic extension. For example B=floor(N/3), M=floor(N/3) works for large N and H=o(sqrt N) with appropriate labels. No claim for Q=N^0.8 at B proportional to N; the earlier wide and all_family results have shorter B. Summing the new bounds over all windows or first-side strips separately still risks log losses. The full centered triangle and RH reduction remain open.

## Long intervals: simultaneous elimination of higher powers (2026-12-12)

Build TrianglePowerTail, TrianglePowerCount, TrianglePowerPair in order with check-renyi.ps1 after TriangleCrossing. All three compiled, #print axioms for pp_series, higher_total, power_window, power_pair: propext, Classical.choice, Quot.sound. Input: Mathlib.NumberTheory.Chebyshev, Chebyshev.psi_sub_theta_le_mul_sqrt. No RH needed here.

pp_series sums Λ(d)/d for nonprime d in (R²,T] by induction R → 2R, costing ≤4C/R. higher_total counts multiples to get Σ_{n≤T} higher(P,n) ≤4CT/R for R²≤P. power_window transfers this to an arbitrary bounded test sequence, with loss H/R. power_pair uses R=H and reflection on one side. For 1≤H, H²≤min(D,P), arbitrary s⊆{n:H<n, n+H<N} and |w(i)|≤1 for i<H, the sum over s of tail D (N−n) times osc n H w (tail P) differs from its primeMass-only analogue by at most K N log N. No restriction on length or upper prime label. This error fits even O(log N) such windows with bounded coefficients. The prime-only analogue still needs signed cancellation across distinct large primes; the result does not bound it. No submission of the frozen theorem.

## Distinct prime labels close to a rational ratio (2026-12-12)

Build TriangleNear after TrianglePowerPair, TriangleNearRows after TriangleNear, TriangleNearWindow and TriangleRatio after TriangleNearRows with check-renyi.ps1. All passed. Checked axioms for slots_bound, gap_average, near_card, near_budget, ratio_card and ratio_budget: propext, Classical.choice, Quot.sound. Reuses multiples and Mathlib harmonic_le_one_add_log.

For M in a finite S of positive or zero integers ≤ T, count every (a,p,q) with p>P a prime proper divisor of a, q>P a prime proper divisor of M-a and 0<g=rq-bp≤G. Here r,b,G,T≥1. Set u=a/p, v=(M-a)/q, k=ru+bv. Then rM=kp+gv, v<k, k≤rM/(P+1), and (g,k,v) determines the row. The number of possible v is at most gcd(k,g); summing over k≤K,g≤G costs ≤KG(1+log G) by common divisor expansion. Therefore for any real weights of magnitude ≤1 on individual rows, the absolute sum weighted by log p log q is ≤ |S| rT G (1+log G) log² T /(P+1). In particular ratio_budget gives T log T when |S| r G (1+log G) log T ≤ P+1. near_budget gives the r=b=1 case. Reversing the roles treats the opposite side at interchanged cost. For a family of ratios charge the sum of their costs, not one bound for the whole family. Example: H≈N^0.15, P≈N^0.5, |S|≤2H, T=N+H, fixed r,b and G≈N^0.30 fit for sufficiently large N. This is a sparsity estimate, not signed cancellation for the far pairs. No full frozen theorem or submission.

## Averaging across shifts and rational slopes (2026-12-12)

Build TriangleDivWeight, TriangleDivMean, TriangleRatioFamily after TriangleRatio. Lean checks ratio_refined, dw_mul, dw_average, ratio_family, family_budget: standard axioms only. Write D_G(m)=Σ_{d≤G,d|m}1/d. Since gcd(k,g) divides rM whenever a slot occurs, ratio_refined replaces 1+log G in ratio_card by D_G(rM). Split d into gcd(d,r) and d/gcd(d,r) to obtain D_G(rM)≤D_G(r)D_G(M). On (A,A+H] the sum of D_G is at most 2H+1+log G via counting multiples and telescoping. Averaging over r as well removes the multiplicative harmonic loss for H,R≥1+log G.

family_budget: A+H≤T, G,T≥1, H,R≥1+log G and 9 R³ G H log T ≤ P+1 imply that the sum of absolute weighted ratio sums over ALL 1≤r,b≤R costs ≤T log T. Rows have 0<rq−bp≤G, p,q>P. Weights may vary by r,b,M,row with magnitude ≤1. For example H~T^0.15,R~T^0.05,G~T^0.15,P~T^0.5 give exponent 0.45 before log, so the test holds asymptotically. This only covers thin strips, not a Dirichlet covering of all pairs. No lower-bound sieve is used; cancellation away from these strips is unresolved. No official submission.

## Sharp cutoff, symmetric prime-only boundary (2026-12-12)

Compile after TriangleRatioFamily using check-renyi.ps1: TriangleSharpCore, TriangleSharpTransfer, TriangleSharpZone, TriangleSharpReduction, TriangleSharpPrime, TriangleSharpSym. Axiom checks for symmetric and paired_transfer: propext, Classical.choice, Quot.sound. No RH is needed for these two statements. Motivation: Goldston–Yang https://arxiv.org/abs/1601.06902 Lemma 3 uses Cesàro smoothing. Their global smoothing is not the local mean in paired_transfer. Local GoldstonShortIntervals.lean has a pointwise interval estimate, not the needed signed convolution bound.

Write A(n)=tri n raw raw (exact requested sum), T≥N+H, 0<H≤N, H,R≤√T, H |F|(2G+1)≤T with F a finite set of nonnegative pairs (r,b) with r+b>0. P(m) sums log p log q for ordered primes p,q>R with p+q=m outside all |rq−bp|≤G for (r,b) in F. Let D(i)=Σ_{N-i<m≤N}P(m)−Σ_{N<m≤N+i}P(m). Then 2A(N)−A(N−i)−A(N+i)−D(i)=O(T(1+log T)^2) uniformly for 0≤i≤H. paired_transfer averages the identity for 0≤i<H and divides by 2. Both prime-power and small-prime errors use the ψ−θ bound and Chebyshev; linear terms cancel to O(H²(1+log T)); each excluded slope costs at most 2G+1 positions per m. This counts actual summands, unlike the earlier proper-divisor ratio bounds. E.g. T=2N, H=R=floor sqrt N, F=[1,floor N^0.1]^2, G=floor N^0.25 fit eventually. The pointwise bound for the resulting local mean plus signed prime remainder is open; no claim that averaging at width √N is sufficient by itself.

Separately full_transfer replaces both factors on the entire triangle by primeW−1 with error (2CL+C²)N assuming sup_{m≤N}|ψ(m)−m|≤√N L. edge_transfer is unconditional for arbitrary bounded weights on ≤√N(1+log N) diagonals. No official submission.
