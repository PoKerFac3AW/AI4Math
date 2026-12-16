# One prime-density difference against a single signed response

Supplement to ReflectionArea.md, paper proof under RH. The identity is for the whole original triangle, not a sufficient positive-variance test. Throughout h ranges over dyadic λ²<h<N/T as there, λ=1+log N, T=exp((log N)^{2/3}). All constants are uniform in the indicated scales.

Put θ(n)=log n at true primes and 0 otherwise, and z(n)=θ(n)−1 on 1≤n<N. For h≤i≤N−1 set
    X_i=Σ_{0≤k<h} z(i−k),       R i=N+h−1−i,      t_i=(i−(h−1)/2)/N.
Choose a fixed Lipschitz β:[0,1]→[0,1], 1 up to 1/4, 0 from 3/4, linear between. Define
    G_h(i)=β(t_i)X_i+(1−β(t_i))X_{R i}  for h≤i≤N−1,
    G_h(i)=0 otherwise.
This is an even box field: G_h(R i)=G_h(i) on all integers. Define the single response
    J(n)=Σ_h (1/h) Σ_{0≤k<h} [G_h(n+h+k)−G_h(n−h+k)].                 (1)
Then J(N−n)=−J(n), and
    tri(N)= (1/2) Σ_{1≤n<N/2} [θ(n)−θ(N−n)] J(n) + O(Nλ²)
          = (1/2) Σ_{p<N prime} log p · J(p) + O(Nλ²).                    (2)
Thus only one odd prime-density difference occurs outside the response. Within (1) all adjacent differences are signed and use a common field. In particular the desired estimate is equivalent to the upper and lower bounds of order Nλ² for the single real pairing in (2). This does not say the signs are independent.

## 1. Why it is safe to work entirely at true primes

For the initial triangle calculation extend θ and z through all positive integers. Write Λ−1=z+r, r supported on higher prime powers. Chebyshev gives Σ_{n≤Z}r(n)≪√Z: separate squares and bound the k≥3 part by O(Z^{1/3}log(2Z)). The ordinary RH prime number theorem gives both centered prefix suprema ≪√N λ² through N. Replacing one factor at a time in the original ordered triangle therefore costs O(Nλ²) in total. All estimates used in ReflectionArea hold also for z: its centered prefix square sum through Z is O(Z²) by Cramér for Λ and the bound on Σr. For each length h the removed atoms have box norm ≤√h Σ_{n≤Z}r(n)≪√(Zh), so the RH variance with factor (1+log(4N/h))² persists. For small shifts true prime pair products are nonnegative and at most the Λ products. No change is made to the positions of either index.

## 2. An endpoint-safe change of variables

Apply (1) of ReflectionArea with z before making any angular deletion. Thus at this stage P_i=(X_i+X_{R i})/2, Q_i=(X_i−X_{R i})/2, and the summand on I_h=[2h,N−h−1] is
    A_h(i)=Q_i P_{i+h}−P_i Q_{i+h}.
Extend the sum downwards to i=h. For h≤i<2h, the exact identity
    A_h(i)=[X_i X_{R(i+h)}−X_{R i} X_{i+h}]/2
has one short-end box in each product. Its cost is O(√(Nh) h (1+log(4N/h))) by the O(h²) short-end power from Cramér and the global variance. Summed after division by h this is O(N).

Now G_h(i)=P_i+α_i Q_i with α_i=2β(t_i)−1. Replacing P by G_h inside the area adds just (α_{i+h}−α_i) Q_i Q_{i+h}. The difference coefficient is O(h/N); summing the error over i after division by h costs
    O(h(1+log(4N/h))²),
whose dyadic sum is O(N). In particular one has not bounded artificial large endpoint terms individually after projecting onto reflection parity.

Extend Q_i by zero outside [h,N−1] too. Finite reindexing gives exactly
    Σ_{h≤i≤N−h−1} [Q_i G_h(i+h)−G_h(i)Q_{i+h}]
      = Σ_{h≤i≤N−1} Q_i [G_h(i+h)−G_h(i−h)].                           (3)
For i<h one could not simply have used the original unprojected box across the endpoint. However in (3) one can now extend Q_i instead as
    Σ_{0≤k<h} z_−(i−k),      z_−(n)=[θ(n)−θ(N−n)]/2 for 1≤n<N,
with z_− zero elsewhere. This inserts at most the rows 1≤i<h and N≤i≤N+h−2. A partial box at the high end can involve a fixed endpoint prime-count error; the bound used for the inserted Q is only O(√(Nh) λ²), by the RH prefix supremum at every endpoint and O(h) inserted rows. On these rows the neighboring nonzero G_h comes only from X_j at h≤j<2h or its exact reflection, by the plateau of β. Its norm is O(h) by Cramér. The resulting extra cost over all h is
    O(Σ_h √(Nh) λ²)=O(Nλ²/√T),
which is harmless. In this argument only the weaker bound is used.

## 3. A single signed difference

Interchange the finite sum over i in the extended (3) with the offsets in the new Q. With the coefficient 1/(2h) from ReflectionArea the resulting main term is exactly (1/2)Σ_{1≤n<N} z_−(n) J(n). Under n↦N−n, replacing k by h−1−k in (1) exchanges the two G_h terms by reflection. Hence J is odd, including a zero at n=N/2 if this is integral. Pairing n and N−n gives (2) with the stated factor 1/2.

The physical test now charges no same-parity product and has no positive autocorrelation diagonal. The missing input is a bound for the signed prime sampling of J, not an estimate for Σ|J| or for separate positive powers.

## 4. Bounds for the full response

Let L_h=1+log(4N/h), and let J_h denote the h summand of J on all integers. Since G_h is a convex combination of a box and its reflection,
    ‖G_h‖₂ ≪ √(Nh) L_h.
Hence ‖J_h‖₂≤2‖G_h‖₂. A unit first difference, denoted by ∂, satisfies exactly
    h ∂J_h(n)=G_h(n+2h)−G_h(n+h)−G_h(n)+G_h(n−h).
Thus ‖∂J_h‖₂≤4‖G_h‖₂/h. Summing the geometric tails at the two different ends of the scale range gives
    ‖J‖₂ ≪ (N/√T) (1+log T),        ‖∂J‖₂ ≪ √N,         TV(J) ≪ N.
Indeed the first sum is dominated by h near N/T; for the second sum h>λ² and L_h≪λ. The last bound uses Cauchy on the O(N) possible increments, including the two exterior edges of the support. Also ‖J_h‖∞≤2‖G_h‖₂/√h, hence ‖J‖∞≪√N λ². These are deterministic norm bounds on a response built from the very same primes on which it is sampled. For example the resulting Cauchy bound on the pairing is O(N^{3/2}√λ(1+log T)/√T), too large.

Cost ledger: the edge cut of ReflectionArea §2, the compensating extension of A_h, and the Lipschitz change of variables each cost O(N) after dyadic summation. The last extension of Q in (3) costs O(Nλ²/√T)=O(N) asymptotically. The higher-power replacement and the discarded high and low scale ranges cost O(Nλ²), not O(N).
