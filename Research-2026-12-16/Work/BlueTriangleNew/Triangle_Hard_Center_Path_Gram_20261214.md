# Hard-center composite path calculus and true-weight Gram bound (2026-12-14)

Paper-level, unformalized. All center selection in this note is on exact integers, with no frequency or position smoothing. The Gram bound uses unconditional PNT and the standard upper-bound sieve, not RH. It bounds a specified signed multi-center observable, not the full Goldbach triangle or its genuine distinct-prime cumulative term.

## 1. Exact divisor-fiber lift

The base space is counting ell^2(Z). R_S f(n)=f(S-n) is the exact hard reflection on all integers. For n>=2, give n the finite fiber of divisors d with Lambda(d)>0 and probability pi_n(d)=Lambda(d)/log n, which sums to 1 by the true divisor identity. For n<=1, give it one dummy fiber of mass 1, never marked. No reflection is compressed to [X,2X], so reflected paths leaving this interval or crossing n=1 preserve their algebraic composition. Set Jf(n,d)=sqrt(pi_n(d))f(n); then J*J=I. Lifted reflections J R_S J* compose exactly as their base reflections and translations.

Fix X sufficiently large and 2<=M<=X^(1/3). Let P be the orthogonal coordinate projection onto n in the integer interval J0=[X,2X], marked divisor d=p prime, and n=mp with M<=m<=2M. Here p>=X/(2M)>sqrt(2X), so at most one mark per n. Let A=PJ and A*A=rho, the diagonal function rho(n)=log p/log n when this mark exists and 0 otherwise. For g(n)=log n on J0 and 0 elsewhere, define C_M=rho g, v=Ag. In particular C_M is the true composite weight log p when supported, and 0 elsewhere.

For any finitely supported real or complex center sequence eta, put U_eta=sum_S eta_S R_S and T=A U_eta A*. Then the signed hard-center statistic is exactly
<v,Tv> = sum_S eta_S sum_n C_M(n) C_M(S-n)
(using the inner product conjugate-linear in the first slot). Its naturally occurring second moment is the genuinely two-step marked path statistic
||Tv||^2 = sum_n rho(n) |sum_S eta_S C_M(S-n)|^2.
This is not a repetition of a factor at one selected step: the mark is attached to the actual intermediate vertex n of the two-step word. More generally powers T^k expand over real center words, multiplying a distinct mark factor rho at each interior visit (if a path returns to the same integer, the two visits are still distinct steps). For real eta, the spectral theorem gives
|<v,Tv>| <= ||v||^(2-1/k) <v,T^(2k)v>^(1/(2k)).
If all marked cofactors satisfy m>=X^delta, then rho<=1-delta/log_X(2X), so each traversal damps the unnormalized word. Taking a moment root returns only a fixed one-step factor, not a growing two-log saving. A signed estimate across real center words is necessary to use high powers on the scalar target.

## 2. True-weight approximate orthogonality of distinct centers

Uniformly for h an integer with 0<|h|<=X,
sum_n C_M(n) C_M(n+h) << X F(|h|),    F(h)=(h/phi(h)) sum_(d|h)1/d.
The diagonal is sum_n C_M(n)^2 asymptotic in order to X log X. The latter follows by summing over m in [M,2M] the PNT estimate sum_(X/m<=p<=2X/m)(log p)^2 comparable to (X/m) log(X/m); the unique largest prime makes this an exact disjoint bookkeeping of the squared norm. If |h|>X, the off-diagonal correlation vanishes except possibly at interval endpoints (with closed J0, equality |h|=X is included in the estimate).

Proof of off-diagonal estimate. Let n=mp, n+h=m'p'. For fixed m,m' and g=gcd(m,m'), the equation has no solution unless g|h; when it does, let u=m/g, v=m'/g and parametrize by
p=p0+v t,   p'=p0'+u t,   v p0'-u p0=h/g.
The sign of h is immaterial, and its nonvanishing gives a nonzero determinant for the two affine forms. If a form has a common divisor of its constant and slope, every prime value must be a prime divisor of the slope, hence <=max(u,v)<=2M; this is incompatible with p,p'>=X/(2M) for large X. Thus nonprimitive forms contribute nothing. The possibility p=p' and m!=m' can occur only at one t and does not make the forms proportional: it is still included in the same nondegenerate sieve. The case m=m' and p=p' would force h=0 and is not included.

The t-set is contained in an interval of length at most Xg/(mm')+1. Sieve an enlarged interval of length L comparable to Xg/(mm'), so L>>X^(1/3), L<<X, and every admissible prime exceeds the sieve threshold z=L^c for a sufficiently small absolute c>0. For each prime ell not dividing uv(h/g) the two forms exclude exactly two distinct residues. At exceptional ell at least one root exists (the slopes are coprime); the primitive forms ensure neither is identically zero and the root count is one unless both roots are distinct. At ell=2, exclusion of both residues makes the actual solution set empty since both prime values exceed 2; otherwise the single-root factor is harmless. This checks the dimensions without assuming uniform prime progression estimates.

Apply the standard dimension-two upper-bound sieve to the interval. The local divisibility counts for squarefree d are L omega(d)/d+O(omega(d)), omega(ell)<=2. For example, take level D=L^(1/4), z=L^(1/40), and the dimension condition holds uniformly by the product over ell>=3 of (1-2/ell)^(-1) over subintervals (the possibly exceptional local factors only decrease this inverse product). The weighted remainder O(sum_(d<=D) 6^omega(d)) is O(D log^5(2D)), negligible. This gives
# prime pairs << L/(log X)^2 times prod_(ell | uv(h/g), ell>=3) [(1-1/ell)/(1-2/ell)].
Here log z is comparable to log X in this range. The displayed product is at most a constant times (|h|/phi(|h|))(u/phi(u))(v/phi(v)): the ratio of each displayed factor to (1-1/ell)^(-1) is 1+O(ell^(-2)). This is the familiar interval upper-bound application of the fundamental lemma (see Friedlander--Iwaniec, Opera de Cribro, Ch. 6, particularly Corollary 6.10 / Lemma 6.11). The argument above spells out the uniformity needed here.

Each prime-log product is O((log X)^2). The weighted contribution at fixed g,u,v is at most O(X/g) (|h|/phi(|h|))/(phi(u)phi(v)). The elementary bound sum_(y<=u<=2y)1/phi(u)<<1 for y>=1/2 follows from the divisor expansion n/phi(n)=sum_(d|n)mu(d)^2/phi(d) and convergence of sum_d mu(d)^2/[d phi(d)]. Sum u,v on their dyadic intervals, dropping their coprimality for this positive upper bound, and then sum g|h. This proves the result. In particular F(h)<< (log log(3X))^2 pointwise.

## 3. Signed Gram theorem for a hard span of centers

For an arbitrary finite signed or complex weight eta supported in a span of L consecutive possible integral centers, we obtain
||sum_S eta_S R_S C_M||_2^2 << X(log X+L) ||eta||_2^2.
Indeed reflection at two distinct centers gives exactly translate difference h=S-T in the Gram entry; no fitted frequency is used. The multiplicative F has bounded average on initial intervals: F=1*g0 with g0(p)=2/(p-1) and g0(p^k)=(1-1/p)^(-1)p^(-k) for k>=2, all nonnegative, and sum_d g0(d)/d converges by its Euler factors. Thus sum_(1<=h<=L)F(h)<<L, and Schur's row-sum bound gives the claim including the diagonal X log X. Alternatively the pointwise bound gives an off-diagonal X(log log(3X))^2 ||eta||_1^2, which can be better for sparse separated centers.

Actual signed application, separate from the spectral statement: take a hard integer set I with S-I subset of J0 for every S in the support of eta, and assume sum eta=0. Then any constant per-point reference mu on the reflected arguments cancels exactly, so for any test a supported on I,
|sum_S eta_S sum_(n in I) a(n)(C_M(S-n)-mu)|
<< ||a||_2 sqrt(X(log X+L)) ||eta||_2.
If |eta_S|<=1/L this is <<||a||_2 sqrt(X(1+log X/L)); for genuine prime-weight-size ||a||_2<<sqrt(X log X) and L>=log X, the normalized signed statistic is O(X sqrt(log X)). This is real cancellation of the common constant, not replacing the signed sum by positive arc counts. The absolute-value Gram estimate does not cancel the full arithmetic off-diagonal, and eta for the original hard Heaviside triangle is unnormalized and not zero-sum. There is no reduction here that licenses the normalized estimate for that cumulative original, nor a bound after combining all dyadic cofactor bands.

## 4. Mixed cofactor bands at equal or distinct centers

For half-open disjoint dyadic cofactor bands M,M' in the same range, C_M and C_M' have disjoint supports at a common hard center, because the unique large prime determines the cofactor. The off-diagonal estimate also holds for sum_n C_M(n)C_M'(n+h) when h!=0: in the proof use m in [M,2M) and m' in [M',2M'); both reduced harmonic sums of 1/phi remain bounded, and the enlarged t-window length Xg/(mm') is still >>X^(1/3). Consequently, with K such cofactor bands and a length-L center span, the joint signed array obeys
||sum_(M,S) eta_(M,S) R_S C_M||_2^2 << X(log X+K L) sum_(M,S)|eta_(M,S)|^2.
Here the equal-center cross-band blocks vanish exactly, but absolute bounds on the distinct-center Gram entries still cost K; this does not remove the all-band obstruction.
