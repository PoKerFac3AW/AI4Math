# Cardinal beta transfer of the sharp centered triangle

Paper theorem assuming RH. The locally compiled Lean inputs are named below. The transfer and cancellation estimates here are mathematics, not an assertion that the frozen theorem is proved in Lean.

Write e(x)=exp(2πix), X=N+1/2 for large integer N, λ=1+log X. Take a fixed smooth real even χ with compact support in (−3/4,3/4) such that Σ_{j∈ℤ}χ(t+j)=1. For example divide an even nonnegative bump positive on [−1/2,1/2] by its periodization. Set
    m(t)=χ(t)πt/sin(πt),   m(0)=1,
extended by zero away from the support. Let ρ=1/2+iγ range over all nontrivial zeta zeros counted with analytic multiplicity. Put τ=γ+γ′. For a smooth even weight w set
    B_X(w)=Σ_{|γ|,|γ′|≤100X} X^{iτ} Γ(ρ)Γ(ρ′)/Γ(2+iτ) · w(τ/(2πX)).
These are ordered sums over one finite list, including both signs and equal copies. The following formula is uniform in large N with constants depending on the fixed test:
    A(N):=Σ_{a,b≥1,a+b≤N}(Λ(a)−1)(Λ(b)−1)
         = X B_X(m) + O(√X λ³).                                             (1)
In particular there is no short-interval de-smoothing error. The sum is real by conjugate symmetry. The size O(λ²) of the remaining signed B_X(m) is not proved.

## 1. Exact cardinal step, with sign and atom

Use Φ(s)=1/2+PV∫_ℝ m(t)e(ts)/(2πit) dt, where the principal value is symmetric. Indeed m(t)=1+π²t²/6+O(t⁴) near 0 since χ=1 there. Subtracting m(0) from m(t)e(ts) leaves an integrable quotient locally. Φ′(s)=k(s)=∫m(t)e(ts)dt is even Schwartz of total mass 1 by Fourier inversion. Since Φ(0)=1/2, the limits at −∞ and +∞ are 0 and 1, respectively. Moreover
    Φ(j+1/2)−Φ(j−1/2)=∫χ(t)e(jt)dt=1_{j=0}
by periodization. Thus Φ(X−a−b)=1_{a+b≤N}, including the full boundary.

Use a smooth real cutoff η(x/X) equal to one through x=X and zero from x=2X, and
    E(t)=Σ_{n≥1}(Λ(n)−1)η(n/X)e(tn).
Exactly A(N)=E(0)²/2+PV∫ m(t)e(tX)E(−t)²/(2πit)dt. This sign corresponds to the above increasing step. Throughout, complex squares are retained.

## 2. One compact Mellin test for the whole frequency support

Let q(x) be smooth, zero through x=2, one from x=3. Set f_t(x)=q(x)η(x/X)e(tx), M_t(s)=∫₀^∞ f_t(x)x^{s−1}dx. Lean inputs in lane3 are GoldbachShortInterval.compact_mellin_explicit under RH, including the exact left integral and common safe heights, and critical_unit_copies, counting (t,t+1] with multiplicities. They use the official RhShortIntervalLarge adaptation BlueRHBase in lane5. For these tests the formula reads
    Σ Λ(n)f_t(n)=M_t(1)−Σ_ρ M_t(ρ)+L(t),
    L(t)=(2π)⁻¹ ∫ (−ζ′/ζ)(−1/2+iv) M_t(−1/2+iv) dv.
No formal assumption about a general explicit formula is needed. The following quantitative estimates go beyond the current Lean inputs. Each estimate also holds with the test replaced by X⁻¹∂_t f_t, which inserts the bounded factor 2πix/X; this is an application to another compact test, not unjustified differentiation of a conditionally convergent limit.

On a smooth partition into dyadic x≈Y, 1≲Y≲X, write u=log(x/Y) and U=1+|t|Y. After removing Y^{−1/2+iv} the left Mellin transform is an angular Fourier transform of a compactly supported function of u with L² norms of derivatives j=0,1,2 bounded by C_j U^j. Hence by Plancherel
    ∫ (1+(v/U)^4)|M_{t,Y}(−1/2+iv)|²dv ≪ Y⁻¹.
Using zeta_logDeriv_left_bound, namely 1000 log(2+|v|), Cauchy costs O(Y^{−1/2}√U log(2+U)) since ∫log²(2+|v|)/(1+(v/U)^4) dv ≪ U log²(2+U). Dyadic summation gives, for |t|≤3/4,
    |L(t)| ≪ 1+√|t| λ².                                                     (2)
In particular this is O(1) on every |t|≤X^{.26−1}; unlike the simpler pointwise two-derivative bound it also suffices on the entire fixed support.

For |γ|>100X the phase in u is γu+2πtY exp u, whose derivative has magnitude ≥|γ|−3πX≥0.9|γ| on x≤2X. All higher derivatives are O(|γ|), and the amplitude after extracting Y^{1/2+iγ} has uniformly bounded derivatives. Repeated integration by parts gives O_k(√Y |γ|^{−k}). Unit counts give total O_k(√X X^{1−k}λ) for this tail. This also justifies passing from the common safe heights to the absolutely convergent sum for fixed X. The omitted low integers cost O(1). Poisson summation gives Σ f_t(n)=M_t(1)+O(1) since the unmodulated cutoff has bounded L¹ second derivative and |j−t|≥|j|/4 for nonzero integer j. The same argument applies after the derivative insertion.

Now remove q inside the finite zero list: the difference near zero is a test in log x with exponentially decaying negative tail and uniformly integrable derivatives of every order after factoring x^{1/2}; each copy costs O_k((1+|γ|)^{−k}). Thus, putting
    Z(t)=Σ_{|γ|≤100X}∫₀^∞ η(x/X)e(tx)x^{ρ−1} dx,     R(t)=E(t)+Z(t),
we have
    |R(t)|+X⁻¹|R′(t)|≪1+√|t| λ².                                          (3)

## 3. The PV error in the complex square

For |t|≤1/X the same log-scale integration by parts outside bounded |γ| gives |Z|+X⁻¹|Z′|≪√X. The same follows for E. Therefore the difference e(tX)m(t)(E(−t)²−Z(−t)²) is O(√X) there and has derivative O(X√X) by (3). Subtract its constant at 0 before taking the PV, costing O(√X); the separate half atom has the same cost.

For 1≤V≤X we use ∫_{|t|≤V/X}|E(t)|² dt≪V log²(2V). Here is a direct justification. Apply the compact zero formula also on each x≈Y block with q retained. For |t|≤min(V/X,3/4), keep |γ|≤C(1+VY/X) in the list and bound the rest by O(√Y) pointwise via two nonstationary integrations and unit counts, as in Zeta23FiniteArc §3. For VY/X<1 use the same O(√Y) estimate for the bounded list. Otherwise Plancherel on the t line gives retained power ≪∫_{x≈Y}|Σ_{retained} x^{iγ}|²dx/x≪(VY/X)log²(2V), by unit counts and a smooth majorant in log x with Fourier decay (1+|γ−γ′|)⁻². The dyadic square roots sum geometrically. The error (3) has squared integral ≪ (V/X)+(V/X)²λ⁴≪V on the truncated interval. For V≥3X/4 one can instead use periodicity and Parseval, ∫_{−1}^1 |E|²≪Xλ by Chebyshev.

On |t|≥1/X inside the support use |E²−Z²|≤2|E||R|+|R|². The constant contribution to ∫ |E||R|/|t| is ≪√X λ² by summing the preceding dyadic bounds. The other term costs
    λ² ∫ |E(t)|/√|t| dt ≪ λ²√(Xλ)√λ = √X λ³
by global Parseval. The |R|² term costs O(λ+λ⁴), smaller. Thus E can be replaced by Z in the whole cardinal functional at cost O(√X λ³).

## 4. Exact beta kernel and the phase-preserving approximation

Interchange the finite list and the x,y integrations against the regularized PV by subtracting the value at 0, using compact support and integrable x^{−1/2}y^{−1/2}. This gives the integral against Φ(X−x−y). Removing the upper cutoffs η costs O(√X λ³) **only after choosing the plateau carefully**: in this section take η=1 through 3X/2, still zero from 2X (permitted throughout). Then the difference lies in r=x+y≥3X/2; for each pair its absolute size is O_A(X^{1−A}) by the rapid decay of Φ on the negative side and ∫₀^r x^{−1/2}(r−x)^{−1/2}dx=π. There are O(X²λ²) pairs, so this cost is in fact negligible.

With x=rs, y=r(1−s) the resulting kernel for one pair is exactly
    Γ(ρ)Γ(ρ′)/Γ(1+iτ) ∫₀^∞ r^{iτ}Φ(X−r)dr
    = Γ(ρ)Γ(ρ′)/Γ(2+iτ) ∫_{−∞}^X (X−u)^{1+iτ} k(u)du.                     (4)
The equality is integration by parts, with both endpoint terms zero. For |u|≤X/2 use
    |(1−u/X)^{1+iτ}−exp(−iτu/X)| ≪ |u|/X+|τ|u²/X².
The tails against k are rapidly small. Because |τ|≤200X, the last integral in (4) is X^{1+iτ}(m(τ/(2πX))+O(1/X)). To sum the absolute errors, Stirling gives
    |Γ(ρ)Γ(ρ′)/Γ(2+iτ)| ≪ (1+|τ|)^{−3/2} exp(−π(|γ|+|γ′|−|τ|)/2).
For same signs, pairs with 1+|τ|≈T cost ≪√T log²(2T) in this majorant by unit counts. For opposite signs the smaller ordinate is exponentially damped and summing the larger with weight (1+|τ|)^{−3/2} costs O(1) in total. Thus all Taylor errors cost O(√X λ²). This proves (1).

## 5. A genuine signed mirror cancellation, and its limit

For any fixed smooth g supported strictly in (1/4,3/4), put d(t)=g(|t|)−g(1−|t|) on |t|<1, zero otherwise. Periodization of d is identically zero. Subtract (1) for χ and χ+d to get
    |B_X(d(t)πt/sin(πt))| ≪_g X^{−1/2} λ³.                                (5)
This is a power-saving cancellation for a signed difference of two whole mirrored windows, not an absolute bound for either or the principal weight. Equivalently, its cardinal step has zero samples on all half-integers. The undetermined component is precisely the nonzero-periodization part, so (5) cannot by itself be added up to obtain (1)'s missing O(λ²) bound.

Relation to the prior work: MellinPairs used log-scale de-smoothing at width λ² and tolerated O(Nλ²); the present additive cardinal representation is exact on the lattice, retains the endpoint atom and transfers to a finite signed Hankel sum with a power-smaller error. The tested explicit formula is the local Lean chain, not a binary import of Anthropic's 4.33 Zeta23. The comparison and mathematical test choice follow lane5/Zeta23FiniteArc.md (anthropics/formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b). No phase independence, zero spacing, or stronger RH assumption is used.