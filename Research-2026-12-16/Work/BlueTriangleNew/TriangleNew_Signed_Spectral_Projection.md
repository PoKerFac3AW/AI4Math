# Signed spectral projection and a true low-mode bound

Paper-level. Neither this nor the signed dilation identity proves the full centered triangle bound. All variables below are real except the usual zeta zeros in the explicit formula.

For integer N>=2 set m=N-1 and K_ij=1_{i+j<=m+1} for 1<=i,j<=m. Put theta_j=(2j-1)pi/(2m+1), and e_j(i)=2/sqrt(2m+1) cos((i-1/2)theta_j). The normalized e_j form an orthonormal eigenbasis of K, with lambda_j=(-1)^(j-1)/(2sin(theta_j/2)). Indeed the prefix cosine sum through m+1-i is sin((m+1-i)theta)/(2sin(theta/2)); (m+1/2)theta_j=(j-1/2)pi. Eigenvalues are distinct, giving orthogonality, and the cosine norm is (2m+1)/4 by the finite doubled-angle sum. In particular |lambda_j| is comparable to N/j.

For any array b, its exact divisor data D_b(q)=sum_{d|q}b(d) tests a vector u by the signed dual kernel Psi_u(q)=sum_{k<=m/q}mu(k)u(qk): pairing D_b with Psi_u equals pairing b with u by Mobius inversion. For an independently bounded centered proxy v, the increment of its triangle under correction b is 2<D_b,Psi_{Kv}>+sum lambda_j <D_b,Psi_ej>². This works on arbitrary composite supports. If only r modes are measured, the unmeasured quadratic is bounded by |lambda_{r+1}| ||b||². This rank-energy tradeoff cannot improve for unconstrained signed input: the kernel of any r linear tests intersects the span of the first r+1 positive eigenvectors, with quadratic at least cN/(r+1) times the squared norm, provided that span exists. No full reconstruction is needed for the measured substitute.

## Measured response from a known function
For the true centered a(n)=Lambda(n)-1, D_a(q)=log q-tau(q), known independently as a formula. Let alpha_j=<D_a,Psi_ej>. Then F_N=sum_j lambda_j alpha_j². Chebyshev gives ||a||²<<N log N; the first r comparable to N/log N projections therefore reproduce F_N with additive error O(N log²N), but do not yet bound the retained signed sum.

Pair consecutive odd/even modes. With s_j=|lambda_j|, their exact contribution is
(s_(2j-1)-s_(2j)) alpha_(2j-1)^2 + s_(2j) <D_a,Psi_(e_(2j-1)-e_(2j))> <D_a,Psi_(e_(2j-1)+e_(2j))>.
By the sine formula s_(2j-1)-s_(2j)<<N/j². Consequently the sum of the amplitude mismatches for j>=R is O(N² log N/R²); at R about sqrt(N/log N) this already meets the target. If m is odd the unpaired final term is O(N log N) since its eigenvalue has bounded magnitude. The second term, a product of two signed dilation projections, is the remaining paired imbalance, and taking absolute values independently is not justified as a saving.

## Independently controlled low modes for actual Lambda under RH
Set L=m+1 and f_j(x)=cos(L theta_j x-theta_j/2), so f_j(1)=0 and sum_{n<=L} a(n)f_j(n/L) is exactly the numerator of alpha_j with the chosen normalization. The usual integrated explicit formula for sum (y-n)Lambda(n), minus sum (y-n), reads
A1(y) = -sum_rho y^(rho+1)/(rho(rho+1)) + c y + O(1).
It is uniform for y>=2 by the integrated explicit formula and extends to y in [0,2] by boundedness; the zero sum is absolutely locally uniform under RH. Stieltjes integration twice, using f_j(1)=0, gives
sum_{n<=L} a(n) f_j(n/L) = -sum_rho L^rho M_j(rho)+O(1+j²/L),
where M_j(s)=integral_0^1 f_j(x)x^(s-1) dx. Namely the functional on A1 is -f_j'(1)A1(L)/L + integral_0^L f_j''(t/L)A1(t) dt/L². The linear term contributes O(1), the bounded term costs O(j²/L), and integrating each absolutely summable zero component by parts yields the displayed Mellin term.

On RH M_j(1/2+it) is the Fourier transform of g_j(u)=exp(-u/2)f_j(exp(-u)) on u>=0. Zero-extend g_j; its boundary vanishes. Uniformly ||g_j||_2+||u g_j||_2<<1 and ||g_j'||_2+||(u g_j)'||_2<<j. By Plancherel, the integrals of |M_j|²+|M'_j|² on a dyadic block |t| comparable to T are O(min(1,j²/T²)). To pass to zeros, use the elementary local H^1 inequality bounding squared supremum on a unit interval by integral of |M|²+|M'|² over an enlarged unit interval. There are O(log(2T)) zeros per unit interval with multiplicity and O(T log(2T)) zeros over the dyadic block. Cauchy therefore bounds the sum of |M_j(rho)| in the block by O(sqrt(T) log(2T) min(1,j/T)). Summing geometrically on both sides of T=j gives O(sqrt(j) log(2j)). Including the finitely many low heights into the constant yields
|alpha_j| << sqrt(j) log(2j) + (1+j²/L)/sqrt(L).
Hence the true spectral modes j<=R contribute O(N R log²(2R)) for R polylogarithmic. Taking R of order log²N/(log log N)² controls this low sector at O(N log²N) without any added prime-pair hypothesis. This does not close the intermediate modes or prove the signed paired tail estimate.


## Sharpened exact unknown: the entire amplitude mismatch is O(N)
Under ordinary RH one has sum_{n<=m}|A(n)|² << N² for A(n)=sum_{k<=n}(Lambda(k)-1). Here is a direct proof from the unsmoothed explicit formula outside its countable jump set. In each unit height bin k<=gamma<k+1, the sum of |1/rho| is O(log(2+|k|)/(1+|k|)); its sequence of bin masses is square summable. On u=log(x/X) in [0,log 2], insert a fixed nonnegative smooth compactly supported test eta>=1 there. The Fourier transform of eta gives a pairwise kernel bounded by C(1+|k-l|)^(-2) between bins k,l. Its row sums are uniformly bounded, so Cauchy (or Schur's inequality) gives for the truncated zero series an L² norm uniformly bounded by the squared bin norm; its tails converge by the same argument. Multiplication by x^(1/2), change of variables dx=x du, and the explicit formula imply integral_X^(2X)|psi(x)-x|² dx << X² for X>=2. Since A(n)=psi(x)-floor(x) when x is in [n,n+1), replacing x by floor(x) costs O(1) pointwise. Summing dyadic x ranges proves the desired discrete bound.

Now K a is just the reversed prefix vector A, so sum lambda_j² alpha_j² = ||Ka||² << N². Therefore sum alpha_j²/j² << 1, and sum(s_(2j-1)-s_(2j)) alpha_(2j-1)^2 << N across ALL modes. Also an unpaired final mode costs O(N) because its eigenvalue is bounded, the eigenvector is O(N^-1/2) pointwise and ||a||_1 << N. The exact remaining target under RH is precisely
|sum_{1<=j<=floor(m/2)} s_(2j) <log-tau,Psi_(e_(2j-1)-e_(2j))> <log-tau,Psi_(e_(2j-1)+e_(2j))>| << N log² N,
up to a known additive O(N). The low j sector is independently controlled as above. The elementary term c y in A1 contributes exactly c f_j(0) to its tested linear functional: integrate t f_j''(t/L)/L² once by parts and use f_j(1)=0 to cancel the endpoint against -c f_j'(1). It cannot cause a log loss.


## Independent bound for the difference-phase part of the paired imbalance
Put delta=pi/(2m+1), omega_j=(4j-2)delta and x_i=i-1/2. Replace each s_(2j) by w_j=1/[2 sin((2j-1)delta)]; the total change is O(N) since |w_j-s_(2j)|<<N/j² and sum alpha_j²/j²<<1. By trig products and symmetry in i,l, the adjacent coefficient product becomes
C² sum_{i,l} a_i a_l [sin(omega_j(x_i+x_l)) sin(delta(x_i+x_l)) + sin(omega_j(x_i-x_l)) sin(delta(x_i-x_l))],
where C=2/sqrt(2m+1). The second term has d=x_i-x_l=i-l.

For d!=0 set x=2delta d. The weights w_j differ from (2m+1)/[2pi(2j-1)] by a bounded-variation sequence of uniformly bounded total variation: half of csc z-1/z is C^1 on [0,pi/2] when extended by its limit at 0. The geometric sums of sin((2j-1)x) have absolute value O(1/|sin x|). By summation by parts, replacing the weights and extending the resulting odd-sine harmonic sum to infinity therefore incurs O(1/(N|sin x|)) after multiplying by C². For 0<x<pi the infinite odd-sine harmonic sum equals pi/4 (via the Abel limit of the odd logarithmic series), with negative counterpart for -pi<x<0. Multiplication by sin(delta d) yields a constant multiple of |sin(delta d)| plus error O(1/(m+1-|d|)) since sin(2delta d)=2sin(delta d)cos(delta d). For d=0 both sides vanish. Since |a_i a_l|<<log²N and there are m-|d| such ordered pairs, the error total is O(N log²N).

For the smooth main kernel H(i,l)=|sin(delta(i-l))|, summation by parts twice writes its paired a-sum using prefixes A(i). Mixed second differences are O(N^-2) whenever cells do not cross the diagonal and O(N^-1) in a band of bounded width at it; this follows by the smooth second derivative away from zero and the global first-derivative bound O(N^-1). Thus the interior is O(N^-2(sum |A|)^2+N^-1 sum A²)=O(N) by the RH prefix L² bound. Edge terms are O(|A(m)| sum |A|/N)=O(N log²N) by RH pointwise and L² bounds; the corner vanishes. Consequently the difference-phase part cannot by itself obstruct the triangle target.

The strictly remaining additive term in original signed paired response is
C² sum_{i,l<=m} a_i a_l sin(delta(i+l-1)) sum_{j<=floor(m/2)} w_j sin((4j-2)delta(i+l-1)).
Only this term crosses the sharp additive cutoff, so the difference-phase estimate and generic RH mean square are not estimates for it.

