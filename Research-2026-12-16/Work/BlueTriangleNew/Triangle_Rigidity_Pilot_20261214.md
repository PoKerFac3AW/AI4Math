# Triangle rigidity pilot (2026-12-14)

Status: exact arithmetic lemma and an infinite falsification fixture; paper-level proofs only, no Lean validation. No claim of new asymptotic bound or literature novelty.

Let S(N)=sum_(a+b<=N)(Lambda(a)-1)(Lambda(b)-1), psi(x)=sum_(n<=x)Lambda(n).

## Actual arithmetic: parity bridge

For m>=1,
S(2m+1)-S(2m) = -2(psi(2m)-m) + 2 log(2) sum_(2^k<=2m, k>=1) Lambda(2m+1-2^k).

Proof: Every pair with a+b odd has one even coordinate e. Its contribution, summed over e and doubled, is
2 sum_(e even, e<=2m) [-1 + Lambda(e)] [Lambda(2m+1-e)-1].
The -1 part contributes -2(psi(2m)-m)+2 sum_(e even,e<=2m)Lambda(e). The second summand contributes the claimed power-of-two translate sum minus 2 sum_(e even,e<=2m)Lambda(e), since Lambda(e) is zero except on powers of two. This proves the formula.

Thus after subtraction of the explicit one-body term, the odd increment is nonnegative and O(log^2(2m+1)) unconditionally. Under RH the whole odd increment is O(sqrt(m) log^2(2m+1)). On the scale of the target bound it is enough to prove the corresponding bound for even N. This does not suppress even spikes; it is an exact bridge for the genuine Lambda sequence, not a new bound for S.

## Falsification fixture: infinitely many spikes despite parity and the RH-prefix envelope

Set b(n)=(-1)^(n+1), so 1+b is 2 on odds and 0 on evens. Select sufficiently large odd X_j with X_(j+1)>10 X_j, and put L_j=floor(sqrt(X_j) log^2 X_j). Increase X_1 if necessary so that each support ends below 2 X_j. On the first L_j successive odd integers starting at X_j let d=1, and on the next L_j let d=-1; elsewhere let d=0. Set lambda=1+b+d.

Then lambda is supported on odds, takes values in {0,1,2,3}, and its centered prefix is O(sqrt(x) log^2 x): the prefix of b is bounded by 1, each completed d-block sums to zero, and a current prefix is bounded by L_j. In particular the RH-scale prefix and positivity do not distinguish this surrogate from the hypotheses of a prefix-only rigidity argument.

Take N_j=2 X_j+2(L_j-1). Earlier d-block pairs, and earlier-current pairs, are fully included in the triangle, so their net d*d contribution vanishes. Future blocks are absent. In the current block only positive entries contribute, and writing a=X_j+2i,b=X_j+2k gives i+k<=L_j-1. The number is exactly L_j(L_j+1)/2. The b*b contribution is O(N_j) using its bounded prefix; the two mixed terms total O(sum_(i<=j) L_i)=O(L_j), again by that prefix. Therefore S_lambda(N_j) is asymptotic to (1/4) N_j log^4 N_j. Odd increments remain small: because all lambda are supported on odds, the convolution on any odd boundary equals -2 sum_(n<=N-1, n odd)lambda(n)+(N-1), controlled by the same prefix.

This construction does not refute any assertion about genuine primes. Its long block bias must be ruled out by a genuinely additional hypothesis. It does not model the known arithmetic progression distribution or short-interval mean-square laws. A next tool must either exclude synchronized even-block bias directly from multiplicative arithmetic, or combine a local bound with a second independent signed constraint; making the parity or prefix argument more elaborate is not enough.

## Stronger fixture: the sharp short-window second moment still permits N log^3 N

Proposition. There is 0<=lambda<=3 supported on odds, whose centered prefix A(x) is O(sqrt(x) log(x+2)), and for all integers X>=2, 1<=H<=X,
sum_(X<=x<=2X) |A(x+H)-A(x)|^2 = O(X H log^2 X).
Nevertheless S_lambda(N) >= c N log^3 N for arbitrarily large even N and an absolute c>0. This is not an arithmetic progression model and not a result about genuine primes.

Construction on one scale K. Write odd positive integers as 2u-1. Let M=floor(sqrt(K) log K), and let L_i be the geometric sequence 2^i M, for i>=0 and L_i<=K/1000. For sufficiently large K it has order log K terms. Set
u_i=floor(K/4)+8 sum_(k<=i)L_k,  v_i=K-(L_i-1)-u_i.
At each start s=u_i,v_i put d(2u-1)=M/L_i for s<=u<s+L_i and -M/L_i for s+L_i<=u<s+2L_i. Outside all blocks put d=0. Each block has sum zero and disjoint support (gaps of the u-starts are at least eight times the larger length; gaps of the v-starts are still larger). All u-blocks lie near K/4, and all v-blocks lie near 3K/4. Use copies of this construction on an infinite sequence of scales K_j with K_(j+1)>100 K_j; take lambda=1+b+d, with the same alternating b as above. The prefix of d is a sum of disjoint triangular tents of height M, immediately giving the pointwise prefix claim.

At the boundary N=2K_j-2, the original odd pairs obey u+v<=K_j. Left-left pairs within the current scale are fully included, right-right pairs excluded, and differently indexed left-right blocks are each either fully included or excluded: the starts differ from the corresponding matching diagonal by at least eight times the larger length, whereas the widths and matching offsets together are at most five times that length. Thus these contributions vanish. All previous-scale pairs and current-to-earlier pairs are fully included and vanish by the zero block sums; later scales are absent. A matched pair contributes (M/L_i)^2 L_i(L_i+1)/2 in each order (only the positive-positive part fits, exactly i'+j'<=L_i-1). Consequently total d*d is at least M^2 times the number of lengths. Also b*b=O(N) and b*d=O(N) by the bounded b prefix and |d|<=1. This proves the lower bound.

For the window law write the prefix of d as a sum of distinct tents T_i, counting the two tents at each length per scale separately. At most two contribute to any T_i(x+H)-T_i(x), since at most one is nonzero at each endpoint. For each tent supported on a block of length O(L),
sum_x |T_i(x+H)-T_i(x)|^2 <= C M^2 L min(1,H/L)^2:
one endpoint must lie in its support, giving O(L) choices for x, and the triangle has slope O(M/L) per integer step and height M. Only a single macro-scale (if any) can meet [X,3X], since every macro-scale support lies between K/3 and 2K, and successive K have ratio >100. This means its M^2 is O(X log^2 X). Geometric summation of L<=H and L>H yields sum_i L min(1,H/L)^2=O(H). Add the bounded prefix of b using |v+w|^2<=2|v|^2+2|w|^2. This completes the proof.

Consequence: even sharp unweighted Selberg-window energy for every H, together with improved prefix control, nonnegativity and parity, cannot by themselves remove one log or obtain o(N log^3 N). Each scale only fills its own short-window budget, but opposite locations can be paired at a common output N. A promising sufficient new input would be an arithmetic signed incompatibility between these matched locations across scales, not a sharpening of any one window norm. This proposition is a falsification test for any proposed rigidity theorem. It does not establish that such cross-location incompatibility holds for Lambda.

## Critical-scale quadrature fixture: even pointwise short-window control fails

The previous proposition can be strengthened from a second moment to a pointwise bound. There exists lambda supported on odds with 0<=lambda<=3 satisfying, for all integers x>=0,H>=1,
|sum_(x<n<=x+H)(lambda(n)-1)| <= C sqrt(H) log(x+H+2),
yet still S_lambda(N)>=c N log^3 N along arbitrarily large even N.

Proof. Pick arbitrarily sparse integer Q tending to infinity. On the odd-coordinate grid n=2u-1, place one Q-long block at start u=Q and one at u=4Q. Let frequencies m range over powers of two from 1 to Q/(C0 log^2 Q), with C0 a sufficiently large absolute constant. Take a_m=log Q sqrt(m/Q). Add d_left(i)=sum_m a_m cos(2*pi*m*i/Q) at the first start and d_right(i)=−sum_m a_m sin(2*pi*m*i/Q) at the second, for 0<=i<Q. Both blocks have total zero and |d|<=1 by geometric summation and the cutoff. Take lambda=1+b+d. Ratio >100 between successive Q suffices to make different macro-scales disjoint and ensure earlier pairings are complete at each selected output.

For consecutive H indices in one block, each frequency contributes at most C a_m min(H,Q/m) by the geometric-series formula. Splitting the geometric frequencies at m=Q/H gives total O(sqrt(H) log Q), including H>Q. Fully included blocks contribute exactly zero to the interval sum; at most two partial blocks are present, and their Q are O(x+H+2). The alternating b contributes at most 1. This proves the window bound.

At K=6Q-1 and N=2K-2, the odd-coordinate triangle is u+v<=K. Left-left is fully included, right-right absent. Earlier pairings are fully included and sum to zero; later ones are absent. The cross-block offset condition is i+j<=Q-1. Fix theta=2*pi*m/Q. The partial sine sum for the right block is
sum_(j=0)^(Q-1-i) sin(theta*j) = Im[(1-exp(-i theta i))/(1-exp(i theta))],
where the first i in 'i theta' denotes the imaginary unit and the final i is the index. Testing against left cosine modes kills the constant and every unmatched frequency by discrete orthogonality (m and m' are distinct and <Q/4). The matched mode yields −Q/4 cot(theta/2), before the negative sign of d_right. Thus the exact d*d contribution, counting both orders, is (Q/2) sum_m a_m^2 cot(pi*m/Q). Every summand multiplied by Q/2 is comparable to Q log^2 Q, and there are order log Q of them. The b-containing contributions are O(N) by the bounded b prefix and |d|<=1, completing the proof.

Interpretation. The obstruction is cross-location relative phase: a sine block and a cosine block at mirror locations have interval bounds at every scale, but their quarter-turn pairing gives same-sign contributions at every scale. A genuine arithmetic continuation tool needs to distinguish this possibility (or rule it out quantitatively for Lambda). More window norms or better marginal concentration alone do not fix that independent issue. No novelty relative to rough-path/multiscale literature is asserted, and no known distributional feature of real primes beyond the listed inequalities is modeled here.
