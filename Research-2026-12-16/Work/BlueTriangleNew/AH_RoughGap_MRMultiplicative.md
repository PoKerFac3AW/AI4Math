# One genuinely multiplicative arm in MRCluster

This addendum assumes Dirichlet GRH. It tests ONLY the general hypotheses
on the two functions in the averaged Elliott estimate of Matomäki,
Radziwiłł and Tao, Theorem 1.6, https://arxiv.org/pdf/1503.05121 .
It does not challenge their theorem: the cluster target has a different
normalization and the required power savings are absent from that theorem.

Keep MRCluster (1), including its second arm. Put X_i=TA_i. Replace the
first coefficient by the completely multiplicative function given on
primes by
    a₁(p)=(log p)c₁(p) 1_{|(log p)c₁(p)|≤1} 1_{X₁≤p≤5X₁},
zero at all remaining primes. This is 1-bounded. In the entire first
support only primes can contribute. For every character, every real
twist and any cutoff Y, the pretentious distance squared is at least
Σ_{p<min(Y,X₁)}1/p=log log min(Y,X₁)+O(1) when the minimum tends to
infinity. Thus uniform nonpretentiousness holds also for the T-dependent
family, without a restriction on the conductor or twist. The short mean
bound (3) becomes O(L⁴/H₁) on this arm (on [X₁,5X₁]).
Then, at fixed δ, the full mixed mean tends to **1/ζ(2)**, with no
exact coincidence in the original reduced ratios.

To verify this, strengthen the clipping estimate in MRCluster to the
40th moment. Every zero-frequency product of 40 denominators is
powerful, and every nonzero frequency has distance ≫A_i^−40 from
integers. Thus the mean 40th moment of c_i (or L times c_i) is
O(A_i^{−20+o(1)}+T^{−1+o(1)}A_i^39)=O(A_i^{−20+o(1)}).
By the same ordinary mean-value estimate, the clipping errors in the
two Z_i norms are O(A_i^{−9+o(1)}). The first unclipped norm is crudely
O(A₁ L²) by triangle and that mean-value estimate, so even the error
from clipping the second arm after pairing is negligible since
A₂=A₁^{1/8+o(1)}. Use (4) for the second unclipped arm with its
O_δ(T^−1+o(1) A₂) stationary expansion error.

Write r=m₂/N₂, keep the first arm as a prime sum, and integrate in
τ=t/(2πT) against the conjugate of (4). The stationary phase is
2πTτ(log(τ/r₀)−1)−π/4 with r₀=p/(TN₁r); its second derivative
at τ=r₀ is 2πT/r₀. The signs of π/4 cancel. Including √r/√(pN₁)
gives exactly 1/(TN₁) times the stationary value. Thus the answer is,
up to o(1),

  (H₁H₂)^−1 Σ_{m_i,N_i∈J_i} [φ(N₂)/N₂]
       (TN₁)^−1 Σ_p (log p) W_r(p/(TN₁)) e(p α),
  α=1/m₁−N₂/(N₁m₂),
  W_r(v)=w(v/r) V(v) |D₀(log v/(δL))|².

Here the coprimality (p,N₁)=1 is automatic, and V(v)=1 on the support
of w(v/r) for large T. Smooth stationary phase is uniform since r₀
is in a fixed compact positive interval (extend w by zero); even after
trivial prime counts the total expansion error is O_δ(H₁H₂ L/T).

For α=0 the integral of W_r is r+o(1). The diagonal m_i=N_i gives
1/ζ(2); all other equal ratios contribute o(1) by exactly the mixed
count in MRCluster. For nonzero α write q for its reduced denominator.
GRH in progressions and partial summation evaluate the normalized prime
sum as
      μ(q)/φ(q) ∫ W_r(v)dv + O_δ(q (TN₁)^−1/2 L²).
Indeed the unit-class main terms sum to the Ramanujan sum μ(q);
q≤4² A₁² A₂ so all contributing primes are larger than q. The
summed error tends to zero even with factor H₁H₂.

Always q≫A₁ since |α|≪1/A₁. Moreover for d=(m₁,N₁),

      q ≥ m₁N₁/(d² m₂ N₂).

To see this multiply α by m₂ and write m₁=du,N₁=dv with (u,v)=1.
In the numerator m₂v−N₂u at most (u,m₂) of u and (v,N₂) of v can
cancel; multiplication by m₂ cannot increase q. For d≤A₁^.2 this
gives q≫A₁^1.35, more than enough against H₁H₂≤A₁^{1.125+o(1)}.
For d>A₁^.2 there are O(A₁^1.8) first-arm pairs by summing multiples.
Using only q≫A₁, their contribution is O(A₁^{−.075+o(1)}), as required.

Only one arm is multiplicative, exactly the function-class latitude
in that averaged Elliott bound; the other is merely 1-bounded. The
example is not a Möbius product with a prescribed prime factor. It
shows why one needs information exploiting the actual coefficients
beyond the ordinary one-arm nonpretentious short-mean input.

