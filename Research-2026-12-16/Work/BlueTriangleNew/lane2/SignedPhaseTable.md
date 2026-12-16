# A signed finite zero-table certificate using local phase moments

Paper supplement to AdditiveSaddle §2, ChirpPulses and MixedZeroTrim.
Use the original hard list J={g: V/λ²≤g≤4πV} of positive zeta ordinates,
with multiplicity, under RH, T≤V≤N/λ² dyadic, λ=1+log N,
T=exp((log N)^{2/3}), l=log(2V). The original B_V includes the fixed
bump ψ((g+u)/(2πV)), ψ smooth supported inside (1/2,2). This is a
finite-table transformation and a proven sufficient test. No claim is
made that the sufficient test holds uniformly for these zeros.

## 1. Centering and a signed real table of O(V) modes

Put
  c=1+log(2π), p_g=exp(i g[c−log(Ng/V)]),
  H(s)=ψ(s/(2πV))s^{−3/2} exp(i s[log(s/V)−c])      (s>0),
and H=0 elsewhere. Then B_V=∑_{g,u∈J} p_g p_u H(g+u) exactly.
The derivative of the phase in H is log(s/(2πV)), between ±log 2.
Thus the unbalanced end needs no extra log λ in a phase estimate.
With M=40V, ξ_j=2πj/M, P_j=∑_{g∈J}p_g exp(iξ_j g), we have
  B_V=M^{-1}∑_{j∈ℤ} Ĥ(ξ_j) P_j².
Indeed periodizing H with period M introduces no nonzero replicas
on 0≤s≤8πV; use the angular Fourier convention.
For |ξ|>1 repeated integration by parts gives
|Ĥ(ξ)|≪_A V^{−1/2−A}(1+|ξ|)^{-A}, so those indices cost O(l²/V)
or less by #J≪Vl. For |ξ|≤1 scaled stationary phase gives
  Ĥ(ξ)=√(2π)exp(iπ/4) ψ(exp ξ) exp(−is₀)/s₀ + O(V^{-2}),
  s₀=2πV exp ξ.
Indeed the phase derivative after Fourier modulation vanishes at s₀,
the second derivative there is 1/s₀, and the stationary value is −s₀.
The stationary points lie in a fixed scaled compact subset of (0,∞);
extend the integration interval by a fixed margin beyond that set so
the expansion is uniform, including where ψ vanishes.

Write g=d_g+r_g with d_g a nearest integer (fixed tie rule), |r_g|≤1/2.
Let R=⌈4 log(2l)⌉. Compute the finite complex moments
  m_{d,r}=∑_{g∈J:d_g=d} p_g r_g^r,     0≤r≤R,
with zeroth powers equal to one. Define
  Q_j=∑_{r=0}^R (iξ_j)^r/r! ∑_d m_{d,r} exp(iξ_j d),
  A_j+iB_j=Q_j exp(−iπV exp ξ_j).
Here B_j is a real coordinate, not the shell B_V. Then
  √(2π) Re[exp(3πi/4) B_V]
     = −(MV)^{-1}∑_{|ξ_j|≤1} ψ(exp ξ_j) exp(−ξ_j)(A_j²−B_j²) + O(1).     (1)
This is the signed difference, not the sum, of real squares. The minus
sign comes from exp(3πi/4)exp(iπ/4)=−1.

To justify the errors, write ‖·‖_* for the ℓ² norm over |ξ_j|≤1 with
weight 1/M. The inner DFT at each r has norm at most (∑_d|m_{d,r}|²)^{1/2}
by orthogonality, as the indicated j are distinct modulo M and all d
are distinct modulo M. Put
  D_V=∑_{r=0}^R (1/r!)∑_d |m_{d,r}|².
Cauchy gives ‖Q‖_*²≤e D_V. At every order r including the infinite tail,
∑_d |m_{d,r}|²≪4^{−r}V l² by unit zero counts. Hence
  ‖P‖_* ≪ √V l,   ‖P−Q‖_* ≪ √V l ∑_{r>R} 2^{−r}/r! ≪ √V/l².
The stationary remainder in the averaged sum costs O(l²/V), and
replacing P² by Q² in the main term costs O(1/l), proving (1).
In particular the sum over all V of its absolute errors is O(λ).

## 2. A quantitative anti-phase rule on the actual finite table

Any disjoint matching of copies in J is allowed, with pair distances
|g−u|≤1; let D be the unmatched copies. Define the observed cost
  C_V=#D + ∑_{matched {g,u}} (|p_g+p_u|² + |g−u|²).
Then
  |B_V| ≪ (l/V) C_V + O(1).                                                (2)
The constant is independent of the matching. For each matched pair
group both elements into the bin of a nearest integer to its midpoint;
for unmatched copies use the original nearest integer. Now |r_g|≤1,
and each bin still has O(l) entries. This change is made only to bound P;
the actual signed formula (1) with its original bins remains valid.
For each pair the r-th bin contribution is bounded by
  |p_g+p_u| + r |g−u|
by the power difference formula, also valid at r=0. Cauchy within
each bin therefore gives ∑_d |m_{d,r}|² ≪ l(1+r²) C_V for all r.
Use the infinite DFT expansion above and sum (1+r)/r!; thus
‖P‖_*²≪l C_V. The bound |Ĥ(ξ)|≪1/V on |ξ|≤1 and the previous tail
prove (2). No arbitrary change of the partner kernel is being made:
both legs are compressed before taking absolute values.

In particular C_V=O(V) suffices to pay a whole shell at O(l), e.g.
O(V) unmatched copies and squared errors averaging O(1/l) over all
pairs. The exact phase derivative in p_g is −log(Ng/(2πV)).
An observed near-antiphase gap must be tested against this carrier
or the p_g directly, not merely against a conjectural mean spacing.
No assumption about typical gaps is needed for (2).

## 3. What is still required

Either ∑_V D_V/V≪λ² or ∑_V l C_V/V≪λ² suffices, by (1) or (2).
The signed sum in (1) is weaker and retains all cancellations. At an
actual peak of height b Nλ² with b sufficiently large, the argument of
MixedPeakPersistence applied directly to AdditiveSaddle (3) forces
≫b hard shells of the favorable sign and magnitude ≫bλ. On each
such shell D_V≫bλV and **every** allowed matching has C_V≫bλV/l.
This is not a proof that efficient matchings exist. The known short-gap
pair bound by itself does not give the phase matching asserted in that
hypothetical closing condition. These statements concern the original
signed finite zero table, not replacement zeros or a modified prime measure.
