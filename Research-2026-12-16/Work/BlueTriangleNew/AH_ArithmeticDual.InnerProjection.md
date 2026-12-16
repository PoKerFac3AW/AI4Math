# Supplement to Inner — a direct arithmetic projection against the common χ phase

This tests the completed ratio of Inner, not the original triangle or the four-prime observable. Assume only that all high ζ zeros lie on the critical line, separated as in Ratio, not that they lie on an approximate half-lattice. Take a>0 fixed and 0<θ<1/2. For any stationary limiting spectrum μ_aa of E_a on proportional heights,
    μ_aa((1,1+θ)) ≥ (1−exp(−2aθ))²/2.                              (1)
If one further assumes strong AH, Inner (1) predicts that the excess over this lower bound equals
    (1−z)(z−exp(−4a)/z)/2,      z=exp(−2aθ).
It is positive throughout this range. For example a=1, θ=.45 gives a lower bound about .176 and predicted mass about .283. This establishes no contradiction. The projection uses a single phase and a single signed square before optimizing.

## 1. Arithmetic model

Use smooth compactly supported probability weights in t/T at positive proportional heights; endpoint intervals follow by approximation for the bounded tested E_a. Put s=1/2+it, α=a/L, c=exp(−a), g(n)=∏_{p|n}(1−p^(−2α)). Choose a real smooth β compactly supported in (0,θ). Set
    B_D = μ(D) D β(u_D)/(φ(D)L),
    b_d = Σ_{k} μ(k) k^(−1−α) B_{dk},
    M=Σ_d b_d d^(−s),    F=c ζ(s−α) M.
All sums in d,D are bounded by T^θ. The exact inverse relation is B_D=Σ_k k^(−1−α)b_{Dk}. In particular only squarefree d occur, and |b_d|≪_β d/φ(d), since Σ_{k≤X}1/φ(k)≪log(2X) by the elementary divisor expansion of k/φ(k).

Write χ(t) for the unit-modulus factor in the functional equation ζ(s)=χ(t) ζ(1−s). The high model is
    G(t)=χ(t) Σ_{N<D,(N,D)=1} B_D (D/N)^(−it) N^(−α)/√(DN).
Distinct reduced log frequencies are separated by ≫T^(−2θ). By the elementary separated-frequency mean value theorem (or the row sum bound for the Gram matrix),
    ‖G‖² → ∫₀^θ β(u)² (1−e^(−2au))/(2a) du.                         (2)
Indeed the diagonal is Σ_D |B_D|²/D times the corresponding sum Σ_{N<D,(N,D)=1} N^(−1−2α). Replacing the latter by (φ(D)/D)L(1−e^(−2au_D))/(2a) has total error o(1): inclusion-exclusion gives error O(Σ_{k|D}(1+log k)/k) per D by integral comparison. The weighted total before division by L² is O(L) since Σ_{D≤X}(D/φ(D))² Σ_{k|D}(1+log k)/k ≪ X, by expanding the positive divisor weights (one may majorize the log by k^.25). Finally L^−1 Σ μ²(D)/φ(D) δ_{u_D} tends locally to du since the Dirichlet series divided by ζ(1+s) has an absolutely convergent Euler product near s=0 with value 1 at 0. The same calculation with N/D restricted to T^−ε≤N/D≤T^ε gives squared norm O(ε)+o(1), with fixed bounded smooth weights and either side of N=D included. The equality term D=N=1 has B₁=0.

## 2. Why this is the high part of F

Fix a small ε with 2(θ+3ε)<1. Use real smooth f=1 on [−1,1−2ε], zero outside (−2,1−ε), bounded between 0 and 1. Use frequency multipliers as in Inner §2. The low part f[D]F equals
    c Σ_{d,n} b_d n^α (dn)^−s f(u_{dn})
up to o(1) uniformly. This follows by shifting the ζ line as there, truncating scaled translations at T^.05 before shifting. For the high part one obtains
    (1−f[D])F = G + O_{L²}(√ε)+o_{ε}(1).                           (3)

Here are details justifying the noncompact high cutoff. Insert first a smooth frequency cutoff h equal to one on [−1,2] and vanishing outside (−2,3). Then h[D]F=F+o(1) in L²: the preceding direct expansion for h is exact up to negligible tails; for each d≤T^θ the smooth n-sum with cutoff h(u_n+u_d) agrees with ζ(s−α) to arbitrary power accuracy. To see this, the difference uses 1−h(u_n+u_d) on n≥T^{2−θ}, with derivative bounds O_j(n^−j). Apply Euler summation of sufficiently high fixed order initially in absolute convergence and then continue. Its remainder is ≪_j (1+|t|)^j(T^{2−θ})^{1/2+α−j}; the zero-frequency integral, continued by integrating in log n once to put the derivative on the cutoff, is arbitrary-power small by further integrations at |t|≍T. The upper scale T³ costs a fixed polynomial before these integrations.

For h−f use the functional equation inside the translated integral. Stirling for |v|≤T^.05 gives the factor of c ζ(s+iv/L−α) in front of ζ(1−s−iv/L+α) as
    χ(t) exp(a(λ−1)) exp(−ivλ) (1+O_a((1+v²)/T)),   λ=log_T(t/(2π)).
The error is o(1) uniformly after multiplication by M: the crude convexity bound T^(1/4+o(1)) and Σ|b_d|/√d≪T^(θ/2+o(1)) suffice. The far tail is negligible by the test decay. For the remaining conjugate ζ shift the translation contour upward to absolute convergence, giving the factor
    (h−f)(λ+u_d−u_n)
against b_d n^−α (d/n)^−it /√(dn). Thus n≤d T^{3ε} at large T. On reducing d/n=D/N the common factor sum is exactly B_D; no truncation in the common factor is added. In the resulting mean square one may replace λ by 1 and exp(a(λ−1)) by 1 at o_ε(1) cost: the difference has size and fixed-order t/T derivatives O_ε(1/L), and off-diagonal integrals are negligible by integration by parts since the reduced frequencies remain ≫T^−2(θ+3ε) apart. Away from |u_D−u_N|≤3ε this is the sharp high model; the strip costs O(√ε)+o(1) by §1. This proves (3).

## 3. Mixed term without estimating an unknown long correlation

No boundedness of the full F is presumed. Replace E_a in the mixed integral by U=c ζ(s−α)/ζ(s+α). The real-axis error O(1/L) need not multiply an uncontrolled norm: exactly E_a=J(t) U, where J(t)=1+O_a(1/L) with all positive-order scaled derivatives O_a(1/L). By the functional equation,
    E_a conjugate(F) = K(t) conjugate(ζ(s+α) M),    K=1+O_a(1/L),
with the same derivative bounds, since |E_a|=1. Its mean is b₁+o(1) by smooth summation on the long ζ series as above and integrations by parts at every integer ≥2. To avoid any need for an a priori bound on F in moving f[D] across the inner product, simply evaluate E_a against the displayed low polynomial by inserting a second test f₀ equal to 1 on the nonnegative support of f and supported strictly below 1. The heights are smoothly weighted. The test can be moved with error o(1) by Taylor expansion of the smooth height weight (or the polynomial length <T and the translation size O(1/L)); the untested E_a is bounded. In this second test keep J(t) outside the translated integral, costing O(T^−1) before pairing, so no uniform norm estimate on F is required. The resulting polynomial pairing is diagonal up to o(1): even after polynomial coefficient losses every nonzero log gap is ≫T^−1+ε/2 if f₀ has upper endpoint 1−ε/2. The diagonal is bounded absolutely by the estimates below, so J can now be replaced by 1. This argument uses the short contour calculation of Inner §2 only, not the half-lattice conclusion.

The low mixed value is therefore
    c² Σ_d b_d d^(−1+α) Σ_n n^(−1+2α) g(dn) f(u_{dn}) + o(1).
One may replace g(dn) by g(d)g(n) in the sum with error o(1). Indeed, if any prime is shared, g(dn)≤g(d) g(n_without_d), stripping from n the prime powers supported on d. The measure Σ_n n^(−1+2α)g(n) δ_{u_n} has bounded mass on compact intervals and tends there to δ₀+2a e^(2au)du by the Laplace ratio ζ(1+(s−2a)/L)/ζ(1+s/L). Thus the shared-prime error in absolute value is at most a constant times
    Σ_{d≤T^θ} g(d)/φ(d) · (∏_{p|d}(1−p^(−1+2α))^−1−1) = o(1)
with d squarefree. The Euler product for Σ g(d)/φ(d) is bounded because Σ_{p≤T^θ}g(p)/p=O_a(1); the extra factor costs O(Σ_{p≤T^θ} g(p) p^−2+2α)=o(1). This also proves the absolute diagonal bound used above. The Laplace limit applied uniformly for u_d∈[0,θ] now gives the inner sum after stripping g(d) as exp(2a(1−u_d))+O_a(ε)+o_ε(1), by the support of f. So the low mixed value is
    Σ_d b_d d^(−1−α) g(d) + O_a,β(ε)+o_ε(1).
Only this absolute mixed diagonal estimate is used.

Subtract before taking any square root, and use b₁=Σ_D μ(D)D^(−1−α) B_D. Since D is squarefree whenever B_D≠0,
    Σ_{d|D} μ(D/d)g(d) = μ(D)D^(−2α).
Consequently (3), followed by ε→0, yields
    lim ⟨E_a,G⟩ = ∫₀^θ β(u)e^(−au)(1−e^(−2au)) du.                  (4)
No independent phase has been used in the mixed term.

## 4. Projection and residual

G is asymptotically supported inside (1,1+θ), in the sense that smooth interior frequency tests recover it in L² as their lower endpoint decreases to 1. This follows from the same Stirling translation for χ and separated frequencies in §2, with the strip cost in §1 and compact upper support of β. Cauchy on these tests, then (2),(4), gives (1) on choosing smooth β approximating 2a exp(−au) on (0,θ) in the displayed weighted integrals. Equivalently the exact square ‖E_a−G‖² has limit 1−2 times (4) plus (2). Finally integrating Inner (1) on the open interval gives (1−z)(1−e^−4a/z)/2. The difference stated above is positive, so this particular estimator does not disprove AH.
