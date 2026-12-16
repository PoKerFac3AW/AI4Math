# Top Ramanujan Haar power would bound zeta-zero multiplicities

Independent paper argument, not Lean. No assertion that the power bound is false. The argument concerns a **positive power majorant**, not the original signed reflection. All reduced denominators in the top box are used, without a (q,r)=1 condition. The endpoint here is N; a shorter sharp top needs the tail comparison in §5.

## 1. Setup and claim

For real x≥1, n positive integral, put
    P_x(n) = Σ_{x/2<q≤x} μ(q) log(x/q) c_q(n)/q,
where c_q(n)=Σ_{d|q,d|n} d μ(q/d). For integer N extend by zero outside 1≤n≤N. Put
    A_h(i) = Σ_{0≤d<h} [P_N(i−d) − P_N(i−h−d)].
Suppose for all sufficiently large N a power of two H satisfies
    H ≍ N / log² N,
and on every fixed compact interval K⊂(0,1), for all dyadic 1≤h≤H,
    Σ_{i/N∈K} |A_h(i)|² ≪_K N h log² N.                           (1)
A positive bound for the sum of powers divided by h at order N log² N implies (1); clipping by o(N) at both ends does not change (1). Under (1), every zero of ζ(s) on Re s=1/2 has multiplicity at most **five**. With log N instead of log² N in (1), the bound is **four**. No RH assumption is needed for this implication; with RH it covers every nontrivial zero. In particular reducing the problem to (1) asks for something stronger than simply applying Selberg to Λ.

For clarity the full Ramanujan polynomial with coefficients
    β_N(q)=Σ_{q|d≤N} μ(d)log(N/d)/d
does equal Λ(n) for 2≤n≤N and log N for n=1, by Σ_{q|d} c_q(n)=d·1_{d|n}. In the top box β_N(q) reduces to the displayed coefficient of P_N. Thus the complementary lower box is exactly this full polynomial minus P_N; it is not the same as taking β_{N/2}. Also P_N=V_N−V_{N/2}−log(2) W_{N/2}, where V_x sums μ(q)c_q(n)log(x/q)/q over q≤x and W_x omits the logarithm. On any fixed interior interval the usual Selberg bound for the full polynomial transfers (1) both ways between P_N and the true complementary lower box, by |a−b|²≤2a²+2b². This does not apply to the much smaller q≤√N box alone.

## 2. The genuine Haar signs detect a smooth zero-mean test

Take f∈C_c^∞((0,1)) with ∫f=0 and let F be its compactly supported primitive. On ℤ write Sg(n)=g(n+1), D=S−1, G(n)=N F(n/N), f_N=DG. Uniformly f_N(n)=f(n/N)+O_f(1/N). For x≥1,
    Σ_{1≤n≤x}|P_x(n)| ≤ log 2 · x Σ_{x/2<q≤x} τ(q)/q ≪ x log(2x),  (2)
directly by counting multiples of each divisor. Thus replacing f(n/N) by f_N(n) costs O_f(log(2N)).

Write B_h=Σ_{0≤j<h} S^j, K_h=h^(-2) S^{1−h} B_h², U_h=(1−S^h) B_h. Then K_1=1,
    K_h D = −h^(-2) S^{1−h} U_h,
    K_h−K_{2h}=K_h(2−S^h−S^(−h))/4.
For the ordinary finite pairing, ⟨P_N,U_h g⟩=Σ_i A_h(i)g(i). All shifts used below are O(H)=o(N), so their supports lie in a single fixed interior K after increasing N. Applying (1) with log^{2λ}N in place of log² N gives
    |⟨P_N,K_H f_N⟩| ≪ H^(-2) √(NH) log^λ N · N√N
                         ≪ √N log^{3+λ} N.
For each h<H replace G by (2−S^h−S^(−h))G/4, whose sup norm is O_f(h²/N) by the second derivative bound. This gives
    |⟨P_N,(K_h−K_{2h}) f_N⟩| ≪ √h log^λ N.
Summing the geometric series yields
    A(N):=Σ_n P_N(n) f(n/N) ≪_f √N log^{3+λ} N.                     (3)
Here f is extended by zero. For real N≤x<N+1 the integer range x/2<q≤x is exactly the same as for N. The logarithm and f change by O_f(1/N); (2) without the log weight gives A(x)−A(N)≪_f log(2N). In particular (3) passes to real x.

## 3. Exact Mellin transform and analytic numerator

For Re s>1 take the transform ∫₁^∞ A(x)x^(−s) dx/x. Substitute q=md, n=bd, x=mdt in the Ramanujan divisor formula. Then μ(md)μ(m)=μ(d)μ²(m)1_{(d,m)=1}. Absolute convergence follows by the same majorant as (2). The d sum gives
    ∫₁^∞ A(x)x^(−s) dx/x = C_f(s) / ζ(s),                             (4)
    C_f(s) = Σ_{m≥1} a_m(s) ∫₁² log(t)t^(−s) Σ_{b≥1} f(b/(mt)) dt/t,
    a_m(s)=μ²(m)m^(−1−s) ∏_{p|m}(1−p^(−s))^(−1).

It matters that C_f does **not** automatically vanish at zeta zeros. Here is an explicit way to see it with a zero-mean test. Put w_s(t)=log(t)t^(−s) for 1≤t<2, zero otherwise, and
    J_{m,s}(y) = y^(−1) Σ_{b≥1} w_s(b/(my)) − m∫₁² w_s(t)dt.
Substitution y=b/(mt) and ∫f=0 show the integral in C_f is ∫₀¹ f(y)J_{m,s}(y)dy. For s on a compact set in Re s>0, w_s has bounded variation uniformly. Summing the Riemann-cell error for mesh 1/(my) gives |J_{m,s}(y)| ≤ Var(w_s)/y. For Re s≥σ>0,
    |a_m(s)| ≤ μ²(m)m^(−1−σ) ∏_{p|m}(1−p^(−σ))^(−1),
a summable sequence by the Euler product. Consequently J_s(y):=Σ_m a_m(s)J_{m,s}(y) converges uniformly on every closed interior y interval, locally uniformly in s; C_f is analytic on Re s>0.

Each J_{m,s} has finite one-sided limits at y=1/2. As y increases through 1/2, the term b=m enters at t=2 with jump 2 log(2)2^(−s); any departure at t=1 contributes zero. Uniform convergence permits summing the jumps:
    J_s(1/2+)−J_s(1/2−) =
      2 log(2)2^(−s) ∏_p (1+p^(−1−s)/(1−p^(−s))) ≠ 0.                (5)
Indeed the product is absolutely convergent in Re s>0 and each factor is
    [1−(1−1/p)p^(−s)] / [1−p^(−s)],
with neither numerator nor denominator zero. For any prescribed ρ with Re ρ>0 choose f to be the difference of two smooth unit-mass bumps, one just to the right and one just to the left of 1/2. Shrinking their supports to that point gives C_f(ρ) approaching the nonzero jump. One fixed such real f therefore has C_f(ρ)≠0.

## 4. Consequence for multiplicity

By (3) the left side of (4) is analytic for Re s>1/2. The identity extends there by uniqueness of meromorphic continuation. For a zero ρ on the critical line choose f as in (5). Along s=ρ+δ, real δ↓0, the left side is
    O_f(1+∫₁^∞ (log x)^{3+λ} x^(−δ) dx/x) = O_f(δ^(−4−λ)).
The right side has modulus asymptotic to a nonzero constant times δ^(−ord_ρ ζ), proving ord_ρ ζ≤⌊4+λ⌋. This gives 5 for λ=1 and 4 for λ=1/2. The same reasoning would exclude any zero strictly right of the line as well.

The jump actually shows why killing any **fixed** number of extra polynomial moments cannot by itself repair this approach: on an open interval containing 1/2, the kernel with unequal one-sided limits cannot equal a polynomial almost everywhere. If all compact smooth tests orthogonal to 1,y,…,y^j killed the kernel, the distribution would factor through those finitely many moment functionals, hence be polynomial, a contradiction. This is not a claim about two-sided sign cancellation in the original bilinear object.

## 5. The actual shortened cutoff

For 0≤D_top≤N^{3/4} replace the P_N in (1) by the sum over N/2<q≤N−D_top. All steps through (3) for this shortened polynomial still hold at integer N. Restore the omitted q only in the smooth test before passing to real x. By the divisor majorant and log(N/q)≤2D_top/N its cost is
    O_f((D_top/N) Σ_{N−D_top<q≤N} τ(q))
      ≪_f (D_top/N)(D_top log(2N)+√N) ≪_f √N log(2N).
The second inequality uses τ(q)≤2Σ_{d|q,d≤√N}1 and counts at most D_top/d+1 multiples. Thus the multiplicity obstruction also holds uniformly for the shortened endpoint relevant here. This comparison does not promote the small L¹ tail to a Haar energy bound.

## 6. A real large-prime subbranch is itself too large at long scales

For q=p>N/2 prime alone in the top polynomial, c_p(n)=p1_{p|n}−1 gives exactly, for 1≤n≤N,
    P_N^{prime}(n)=constant − 1_{n prime, N/2<n≤N−D_top} log(N/n).
The constant cancels on interior Haar windows. Let h≍N/log²N dyadic, R=⌊N/2⌋, i=R+j with ⌈h/2⌉≤j≤h. The earlier half-window has no prime in the displayed support, and the later one contains every prime in (R,R+⌊h/2⌋]. Their weights are bounded below by a positive constant and their number is ≫h/log N by the classical quantitative prime number theorem (alternatively by RH and ψ(x)=x+O(√x log²x), removing higher powers). All windows are interior and far below the upper truncation for D_top≤N^{3/4}. Hence the actual Haar power of this one prime-denominator branch is
    ≫ h³ / log² N,
well above N h log² N at this h. Subtracting a constant is insufficient. This is **not** a lower bound on the signed reflected sum: indeed for M≤N the reflected supports of these two step terms do not meet, since i>N/2 and M−i>N/2 are incompatible. So the prime-prime self term is identically zero in that signed channel when i and M−i exceed 2h. The phenomenon points to handling smooth/sparse drifts jointly or using the signs before squaring, not to bounding the full top polynomial by adding separate powers.
