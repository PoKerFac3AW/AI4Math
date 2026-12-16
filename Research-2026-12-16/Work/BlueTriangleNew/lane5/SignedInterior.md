# Real signed interior phase sectors: cubic gain in the aperture

Paper proof under ordinary RH, not Lean. This is not an estimate for the remaining phases. It refers to the **true** prime powers, not a substitute coefficient sequence.

## 1. Direct connection to the unsmoothed triangle

Write f(n)=Λ(n)−1 for n≥1, zero for n≤0, L=log N and choose a smooth real φ on [0,∞) which is 1 on [0,1] and zero on [3/2,∞). Let g(n)=f(n)φ(n/N), X(θ)=∑g(n)exp(inθ), r=a+b−N. All assertions below are for sufficiently large N. For every integer r one has

  1_{r≤0} = (1+1_{r=0})/2 − (1/(2π)) ∫_0^π sin(rθ) cot(θ/2) dθ.

Indeed for positive r the integrand is 1+cos(rθ)+2∑_{j=1}^{r−1}cos(jθ); apply oddness for the other sign. The diagonal costs O(NL) by Cauchy and ∑g²≪NL (Chebyshev). The constant term costs O(N): writing E_n=∑_{1≤a≤n}f(a), partial summation against φ and the proven RH_discrete_cramer bound ∑_{0≤n≤2N} E_n²≪N² give |X(0)|≪√N. On [0,π] replacing cot(θ/2) by 2/θ costs O(NL) by Parseval. Thus

  S(N)=−(1/π) ∫_0^π Im[exp(−iNθ)X(θ)^2] dθ/θ + O(NL).                  (1)

A fixed smooth dyadic partition W with support in (1/2,2), ∑_{K dyadic}W(Nθ/K)=1, supplies the actual bands of (1). Such a partition can be obtained by normalizing a nonnegative smooth bump whose dilations overlap everywhere. For K<8 together, θ≤16/N. Partial summation as above gives |X(θ)|≪√N and |X'(θ)|≪N√N in this range (differentiate the summand). The imaginary part in (1) is zero at 0, with derivative O(N²), so these bands cost O(N). For K>N/2 together, θ≥1/4 and Parseval applies. We retain 8≤K≤N/2, H=N/K; all retained supports lie inside (0,π). The use of a continuous integral avoids any sampling convention. A separate discrete version follows below.

## 2. An interior estimate independent of the phase shape

If G is C² on the line, supported in [−6,6], and D=max_{j≤2} sup|G^(j)|, then for the above range

  |∑_{a,b}g(a)g(b) G((a+b−N)/H)| ≪ D N L².                             (2)

No positivity of the kernel is needed. To check the boundary and scale losses, use m=floor H≥H/2, F_j(n)=∑_{0≤l<j}f(n−l), P=F_m/m, Q=(1/m)∑_{j=0}^{m−1} F_j. With ∇Q(n)=Q(n)−Q(n−1), telescoping gives f=P+∇Q. On [1,2N], ∑ F_j²≪N j L², 1≤j≤m, exactly the box-energy estimate J_window using RH_selbergInput from RHFar.lean (including zero extension at the left). Thus ‖P‖₂≪√(N/m)L and ‖Q‖₂≪√(Nm)L by Cauchy. Expand f(a)f(b), leaving both smooth cutoffs inside the kernel. Transfer each difference to the kernel via ∑∇Q(a)A(a)=∑Q(a)(A(a)−A(a+1)); no end term since Q is zero at nonpositive arguments and φ vanishes before 2N. With j=0,1,2 transferred differences, the product rule via integral differences bounds the new kernel by O(D H^(−j)), supported in |a+b−N|≤6H+2. Its row and column absolute sums are O(D H^(1−j)); the corresponding ℓ² operator norm is bounded by this number via Cauchy. Multiplying by the two displayed ℓ² bounds proves (2) for all four terms. This step controls the **centered signed** sum, not the sum of the moduli of individual prime-pair terms.

The same proof permits φ(a/N)φ(b/N) to be multiplied by any smooth A_K(a/N,b/N) with uniformly bounded derivatives of total order ≤2; support is already compact. It also permits localisation of the a coordinate to arbitrary unions of disjoint smooth intervals at scale H (replace A_K by any bounded smooth weight whose derivatives in physical coordinates up to order 2 are O(H^(−j)), independently at every K). Thus the assertion need not average different complementary positions against one another.

## 3. Cubic gain at the shared half-turn

Take δ=L^(−1/3), any fixed positive integer l, and a real even bounded measurable aperture u supported on [−1,1], e.g. the hard indicator. In each retained band take either sign of r, and multiply the original summands by

  A_K(a/N,b/N) V_K(|r|/H) u((|r|θ−lπ)/δ),

where V_K is smooth supported in [1,6] and bounded in C², and A_K is as above. These tests may differ independently between scales and signs. Let R_K be the resulting contribution of the integral in (1) before multiplication by −1/π. Then

  ∑_{8≤K≤N/2 dyadic} |R_K| ≪ N L².                                      (3)

In particular l=1 and 2.2≤|r|/H≤3.5 place the central phase strictly inside the permitted frequency band, not on the boundary r=0. The physical cutoffs can equal 1 throughout that interval. One can restrict both a and b away from zero or keep them all. V_K may be arbitrary smooth as above, not a specially chosen cancellation weight.

Indeed put t=|r|/H. Integrating over θ first and changing variable v=|r|θ−lπ yields, up to the fixed sign factor (−1)^l sgn(r),

  V_K(t) ∫_{−δ}^δ u(v/δ) sin(v) W((lπ+v)/t) dv/(lπ+v).                   (4)

Each of the first two t derivatives and the function itself are O(δ³) uniformly: from W((lπ+v)/t)/(lπ+v) subtract its value at v=0, which integrates to zero against the odd factor; the difference with up to two t derivatives is O(|v|). Integrate |v|². This is the extra factor of δ over integrating the absolute sine. Multiplying by V_K and extending by zero preserves this bound on the full real line for the chosen sign. By (2), each R_K is O(δ³ N L²)=O(NL); there are O(L) bands. The hard phase aperture is allowed in this continuous version because differentiation takes place after the change of variable. The fixed-sign selection of r causes no loss because support is away from 0.

One may in fact take a different sign on each of ≍N/H interior position blocks per band when using smooth partitions with bounded overlap and derivatives O(H^(−j)); by testing the signs of block totals this also bounds the **sum of absolute block totals** in (3). This is not a scalar multiple argument obtained by merging all frequencies before analysis.

## 4. Discrete quarter-turn in BlueCenteredSignedBands

For the sum over integers k, use the original kernel
 ∑ W(k/K) sin(πkr/(2N))/k,
and aperture u((πk|r|/(2N)−lπ)/δ). Now take u smooth even, 8≤K≤N/2, and V_K supported in [1,6] as above. In particular l=1 and 1.2≤|r|/H≤1.8 put the central phase at k/K=2H/|r|, in (1,2), suitable also for W supported in (1,2). The same conclusion (3) holds. For K≥L², this follows from (4) with W(2(lπ+v)/(πt)) in the numerator, plus the Poisson error. Precisely, the kernel at positive t is the grid average with spacing 1/K of

  V_K(t) W(y) sin(πyt/2) u((πyt/2−lπ)/δ) / y.

After up to two t derivatives and four y derivatives the L¹(dy) norm is O(δ^(−6)) uniformly, by compact support away from y=0. Poisson and four integrations by parts make the C² error O(K^(−4)δ^(−6))≪L^(−6). This justifies (2) without any assumption on discretized sign symmetry. For smaller K the following variant is sufficient: for K<L² a C² bound O(δ^(−2)) follows by direct differentiation of the grid sum (absolute sum of weights O(1)). In (2) one may replace L² by (1+log(2K))², since the actual estimate for F_j on [1,2N] is O(N j (1+log(2N/j))²) from BlueGrid.RH_all_D in GlobalAdd.lean for j≤n and RH_discrete_cramer for the first j terms n<j. The latter cost O(j²). For j≤m one has j(1+log(2N/j))²≪m(1+log(2N/m))² by boundedness of s log²(1/s) on (0,1]. The total below L² is thus O(N L^(2/3)(1+log L)^3)≪N L². No sharp discrete aperture or sharp physical cutoff is claimed.

## 5. Scope

Neither argument estimates the complementary aperture. The proof genuinely uses the shared sine sign, in addition to the RH increment estimate. On a fixed interior interval where W(y)/y has nonzero derivative and for a nontrivial nonnegative even aperture, the first nonzero kernel Taylor term is generally of order δ³, not zero. There is no assertion that choosing a partition neutralizes the rest of (1). The only number-theoretic inputs are the already established real RH increment and Cramér estimates; no extended pair correlation or GRH is used.
