# Why the signed angular windows do not combine by geometry alone

This is an obstruction to a particular proof strategy, **not** a counterexample for the Riemann zeta function. It uses a positive, continuous product measure supported in the middle band, not actual zeta zeros. It shows why positivity, separability of the two measures, the exact Γ phase, local count upper bounds, and the smooth sector bounds alone fail to imply the missing logarithm. The construction depends on N and does not encode the prime explicit formula.

The sector result used for comparison is BlueCut-angle.md, SHA256 fddb423be2e96e5bb194dacccec910c832464e9c9864981926d8ab771cf58b8e. Its assumptions are RH for ζ with multiplicities, the classical von Mangoldt explicit formula and local zero count, a fixed smooth W supported on [−1,1], θ∈[1/3,2/3], w=N^(−1/3)log N, total-height smooth cutoff at T*=N^(2/3)/log N. The auxiliary prime-pair bound is obtained by the Selberg sieve. Here only the numerical consequences of these bounds are modelled.

## A positive product construction

Use the exact B and D of BlueCut-angle.md, X=N+1, H=⌊log N⌋+1. Let T run over powers of two between N^0.7 and N^0.8. Take a smooth nonnegative b supported in [1.4,1.6], positive near 1.5. Let 0<ε<1 be fixed and put
  F_T(t)=t(log(Xt/(3T))−1)+(3T−π)/2,
  μ(dt)=Σ_T (log T) b(t/T)(1+ε cos F_T(t)) dt.
In particular μ is positive, μ([t,t+1])≪log(2+t), and integration by parts using F_T′ ≍ log N bounds the oscillatory perturbation to the mass on any subinterval of one block by O(1).

For V=1 or V(r)=W((r−θ)/w), consider
  I(V)=∫∫ V(t/(t+t′)) D B_{1/2+it,1/2+it′} dμ(t)dμ(t′).
Here B denotes Γ(ρ)Γ(ρ′)x^(1+ρ+ρ′)/Γ(1+ρ+ρ′), as before. All pairs lie at heights where the angle theorem's high-pass weight is one and the all-angle high-pass weight from BlueCut-high.md is zero. We claim
  Re I(1) ≫ N log³N,      |I(V)| ≪_W w N log³N + o(N)   for the narrow windows.
In fact Re I(1) has this size even if only matching T blocks are included.

Write s=t+t′ and r=t/s. Evaluate the derivative kernel at x∈[X−H,X], then average in x. Uniform Stirling gives
  √(2π)x s^(−3/2) exp(i[s log x + t log t + t′ log t′ −s log s−3π/4])
with relative complex error O(1/min(t,t′)). Over scales T≥U, integrating this error absolutely costs O(x(log N)²/√T), so summing all such errors costs o(N).

Expand the two cosine factors into modes −1,0,+1. For mixed scales T>U differentiate the phase in the variable t of the larger scale. In modes 0,+1 its derivative has magnitude ≳log N. In mode −1 the derivative is log(3T x/(Xs)), bounded away from zero since s≤2.4T. For equal scales with a mode 0 or +1 differentiate in that variable instead. All second derivatives used here are O(1/T). One integration by parts bounds the contribution per block by O(x(log N)² U/T^(3/2)): the factor V(t/s) has bounded total variation as a function of t, uniformly in w and θ by monotonicity of t/s. Again this sums to o(N).

On equal scales in modes (−1,−1), the residual phase is **exactly independent of r**:
  s(1+log(3T x/(Xs)))−(3T−π)−3π/4.
Change variables s=Tq, t=s r, t′=s(1−r); the Jacobian is T²q. The integral in q has phase Tq(1+log(3x/(Xq))) and amplitude
  q^(−1/2) b(qr)b(q(1−r)).
The stationary point q₀=3x/X is interior to a common integration interval containing [2.8,3.2], with second derivative −1/q₀. One-dimensional stationary phase, uniformly in r (all required q derivatives are bounded), gives the block contribution
  (πε²/2) x(log T)² exp(i·3T(x/X−1)) ∫₀¹ V(r)b(q₀r)b(q₀(1−r)) dr
  + O(x(log T)²/T).
Here the stationary-phase factor exp(−iπ/4) combines with the Γ phase exp(−3πi/4) and the chosen phase constant. Since TH/X=o(1), the real part for V=1 is ≫N(log T)² uniformly over the averaging interval. For a narrow window, the r integral is O_W(w). Summing over T proves the claims. A smooth total-height band weight at the relevant scale can be included in the q amplitude with bounded q derivatives; it does not change the estimates.

Thus the contributions of adjacent angular windows need not alternate: the product of **one and the same** nonnegative density against itself can fully flatten the angular phase on the radial stationary line. Even restricting to comparable heights, no deterministic cancellation from reflection r↔1−r is available. Actual zeta zeros have additional arithmetic structure that this example does not address.

## Relation to the remaining Type II modes

In ai4math/CenteredTriangleBlue1/TypeII.md the physical phase is exp(iπka/(2N)). Pairing this with the negative-ordinate phase exp(−it log a) has the stationary relation t=πka/(2N); the second variable similarly gives t′=πkb/(2N). On the boundary a+b=N this yields s=πk/2 and r=a/N. Thus this obstruction corresponds to an interior, comparable-angle, middle-frequency configuration, not a low-frequency endpoint or a far-off-diagonal error. This is a phase correspondence only, not a claim that the model attains the same value for actual Vaughan Type II coefficients.
